import OMAStatements.S_mo_172516
import Mathlib

namespace Mo172516Disproof

open OMA.S_mo_172516 Polynomial
open scoped Classical

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Step 1: `ℚ_[2]` is a non-Archimedean local field with discrete valuation `vQ` -/

lemma padic2_isLocalField : IsLocalNonarchimedeanField ℚ_[2] := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro hdisc
  have hopen : IsOpen ({(0 : ℚ_[2])} : Set ℚ_[2]) := isOpen_discrete _
  rw [Metric.isOpen_singleton_iff] at hopen
  obtain ⟨ε, hε, hball⟩ := hopen
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  have hnorm : ‖((2 : ℚ_[2]) ^ k)‖ = (2⁻¹ : ℝ) ^ k := by
    rw [norm_pow]; simpa using congr_arg (· ^ k) (Padic.norm_p (p := 2))
  have h0 : (2 : ℚ_[2]) ^ k = 0 := by
    apply hball
    rw [dist_zero_right, hnorm]
    exact hk
  exact pow_ne_zero k (by norm_num : (2 : ℚ_[2]) ≠ 0) h0

noncomputable def vQ (x : ℚ_[2]) : WithTop ℤ :=
  if x = 0 then ⊤ else (x.valuation : WithTop ℤ)

lemma vQ_zero : vQ 0 = ⊤ := by simp [vQ]

lemma vQ_of_ne_zero {x : ℚ_[2]} (hx : x ≠ 0) : vQ x = (x.valuation : WithTop ℤ) := by simp [vQ, hx]

lemma vQ_eq_top_iff (x : ℚ_[2]) : vQ x = ⊤ ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx, vQ_zero]
  · simp [vQ_of_ne_zero hx, hx]

lemma vQ_mul (x y : ℚ_[2]) : vQ (x * y) = vQ x + vQ y := by
  by_cases hx : x = 0
  · simp [hx, vQ_zero]
  by_cases hy : y = 0
  · simp [hy, vQ_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  rw [vQ_of_ne_zero hxy, vQ_of_ne_zero hx, vQ_of_ne_zero hy, Padic.valuation_mul hx hy,
    WithTop.coe_add]

lemma vQ_one : vQ 1 = 0 := by
  rw [vQ_of_ne_zero one_ne_zero, Padic.valuation_one, WithTop.coe_zero]

lemma vQ_neg (x : ℚ_[2]) : vQ (-x) = vQ x := by
  have h1 : vQ (-1) = 0 := by
    have hne : (-1 : ℚ_[2]) ≠ 0 := by norm_num
    rw [vQ_of_ne_zero hne]
    have hnorm : ‖(-1 : ℚ_[2])‖ = 1 := by rw [norm_neg, norm_one]
    rw [Padic.norm_eq_zpow_neg_valuation hne] at hnorm
    have hv : (-1 : ℚ_[2]).valuation = 0 := by
      have : (2 : ℝ) ^ (-(-1 : ℚ_[2]).valuation) = (2 : ℝ) ^ (0 : ℤ) := by simpa using hnorm
      linarith [zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) this]
    simp [hv]
  calc vQ (-x) = vQ ((-1) * x) := by ring_nf
    _ = vQ (-1) + vQ x := vQ_mul (-1) x
    _ = vQ x := by rw [h1, zero_add]

lemma vQ_add (x y : ℚ_[2]) : min (vQ x) (vQ y) ≤ vQ (x + y) := by
  by_cases hx : x = 0
  · simp [hx, vQ_zero]
  by_cases hy : y = 0
  · simp [hy, vQ_zero]
  by_cases hxy : x + y = 0
  · simp [hxy, vQ_zero]
  rw [vQ_of_ne_zero hx, vQ_of_ne_zero hy, vQ_of_ne_zero hxy, ← WithTop.coe_min, WithTop.coe_le_coe]
  have hu : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y
  rw [Padic.norm_eq_zpow_neg_valuation hxy, Padic.norm_eq_zpow_neg_valuation hx,
    Padic.norm_eq_zpow_neg_valuation hy] at hu
  simp only [Nat.cast_ofNat] at hu
  rcases le_total x.valuation y.valuation with hle | hle
  · rw [min_eq_left hle]
    have hm : max ((2 : ℝ) ^ (-x.valuation)) ((2 : ℝ) ^ (-y.valuation)) =
        (2 : ℝ) ^ (-x.valuation) :=
      max_eq_left (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hle))
    rw [hm] at hu
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hu
    omega
  · rw [min_eq_right hle]
    have hm : max ((2 : ℝ) ^ (-x.valuation)) ((2 : ℝ) ^ (-y.valuation)) =
        (2 : ℝ) ^ (-y.valuation) :=
      max_eq_right (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hle))
    rw [hm] at hu
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hu
    omega

lemma vQ_sub (x y : ℚ_[2]) : min (vQ x) (vQ y) ≤ vQ (x - y) := by
  rw [sub_eq_add_neg, ← vQ_neg y]; exact vQ_add x (-y)

lemma vQ_two : vQ 2 = 1 := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  rw [vQ_of_ne_zero h2]
  have hnorm : ‖(2 : ℚ_[2])‖ = (2 : ℝ) ^ (-1 : ℤ) := by
    have hp := Padic.norm_p (p := 2); norm_num at hp ⊢; exact hp
  rw [Padic.norm_eq_zpow_neg_valuation h2, Nat.cast_ofNat] at hnorm
  have hv := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnorm
  exact WithTop.coe_eq_coe.mpr (by omega)

lemma vQ_zpow_two (k : ℤ) : vQ ((2 : ℚ_[2]) ^ k) = (k : WithTop ℤ) := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have hk : (2 : ℚ_[2]) ^ k ≠ 0 := zpow_ne_zero k h2
  rw [vQ_of_ne_zero hk]
  have hnorm : ‖(2 : ℚ_[2]) ^ k‖ = (2 : ℝ) ^ (-k) := by
    have hp : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
    rw [norm_zpow, hp, inv_zpow, ← zpow_neg]
  rw [Padic.norm_eq_zpow_neg_valuation hk, Nat.cast_ofNat] at hnorm
  have hv := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnorm
  exact WithTop.coe_eq_coe.mpr (by omega)

lemma norm_le_one_iff_vQ_nonneg (x : ℚ_[2]) : ‖x‖ ≤ 1 ↔ (0 : WithTop ℤ) ≤ vQ x := by
  by_cases hx : x = 0
  · simp [hx, vQ_zero]
  rw [vQ_of_ne_zero hx, Padic.norm_eq_zpow_neg_valuation hx]
  change (2 : ℝ) ^ (-x.valuation) ≤ 1 ↔ ((0 : ℤ) : WithTop ℤ) ≤ (x.valuation : WithTop ℤ)
  rw [WithTop.coe_le_coe]
  constructor
  · intro h
    have h' : (2 : ℝ) ^ (-x.valuation) ≤ (2 : ℝ) ^ (0 : ℤ) := by simpa using h
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h'
    omega
  · intro h
    have h' : (2 : ℝ) ^ (-x.valuation) ≤ (2 : ℝ) ^ (0 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using h'

lemma norm_lt_one_iff_one_le_vQ (x : ℚ_[2]) : ‖x‖ < 1 ↔ (1 : WithTop ℤ) ≤ vQ x := by
  by_cases hx : x = 0
  · simp [hx, vQ_zero]
  rw [vQ_of_ne_zero hx, Padic.norm_eq_zpow_neg_valuation hx]
  change (2 : ℝ) ^ (-x.valuation) < 1 ↔ ((1 : ℤ) : WithTop ℤ) ≤ (x.valuation : WithTop ℤ)
  rw [WithTop.coe_le_coe]
  constructor
  · intro h
    have h' : (2 : ℝ) ^ (-x.valuation) < (2 : ℝ) ^ (0 : ℤ) := by simpa using h
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h'
    omega
  · intro h
    have h' : (2 : ℝ) ^ (-x.valuation) < (2 : ℝ) ^ (0 : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    simpa using h'

lemma vQ_seven : vQ 7 = 0 := by
  have h1 : (0 : WithTop ℤ) ≤ vQ 7 := by
    rw [← norm_le_one_iff_vQ_nonneg]
    exact Padic.norm_int_le_one 7
  have hnot : ¬ ((1 : WithTop ℤ) ≤ vQ 7) := by
    rw [← norm_lt_one_iff_one_le_vQ]
    have hlt : ¬ (‖(7 : ℤ_[2])‖ < 1) := by
      rw [PadicInt.norm_lt_one_iff_dvd]
      rintro ⟨c, hc⟩
      have h7m := congr_arg PadicInt.toZMod hc
      have h20 : PadicInt.toZMod ((2 : ℕ) : ℤ_[2]) = 0 := by rw [map_natCast]; rfl
      have h71 : PadicInt.toZMod (7 : ℤ_[2]) = 1 := by
        change PadicInt.toZMod ((7 : ℕ) : ℤ_[2]) = 1
        rw [map_natCast]; rfl
      rw [map_mul, h20, zero_mul, h71] at h7m
      exact one_ne_zero h7m
    change ¬ (‖((7 : ℤ_[2]) : ℚ_[2])‖ < 1)
    rwa [← PadicInt.norm_def]
  have h7ne : (7 : ℚ_[2]) ≠ 0 := by norm_num
  rw [vQ_of_ne_zero h7ne] at h1 hnot ⊢
  change ((0 : ℤ) : WithTop ℤ) ≤ _ at h1
  change ¬ (((1 : ℤ) : WithTop ℤ) ≤ _) at hnot
  rw [WithTop.coe_le_coe] at h1 hnot
  exact WithTop.coe_eq_coe.mpr (by omega)

lemma isOpen_vQ_nonneg : IsOpen {x : ℚ_[2] | (0 : WithTop ℤ) ≤ vQ x} := by
  have heq : {x : ℚ_[2] | (0 : WithTop ℤ) ≤ vQ x} = Metric.ball 0 (3 / 2) := by
    ext x
    simp only [Set.mem_ofPred, ← norm_le_one_iff_vQ_nonneg, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h; linarith
    · intro h
      by_cases hx : x = 0
      · simp [hx]
      rw [Padic.norm_eq_zpow_neg_valuation hx] at h ⊢
      by_contra hgt
      push Not at hgt
      have hpos : 0 < -x.valuation := by
        have h' : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ (-x.valuation) := by simpa using hgt
        exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h'
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (-x.valuation) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by norm_num
          _ ≤ (2 : ℝ) ^ (-x.valuation) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
  rw [heq]; exact Metric.isOpen_ball

/-- Reduction modulo `2` from `{x : ℚ_[2] | 0 ≤ vQ x}` to `ZMod 2`. -/
noncomputable def redQ (x : ℚ_[2]) (hx : (0 : WithTop ℤ) ≤ vQ x) : ZMod 2 :=
  PadicInt.toZMod ⟨x, (norm_le_one_iff_vQ_nonneg x).mpr hx⟩

lemma redQ_zero : redQ 0 (by simp [vQ_zero]) = 0 := by
  change PadicInt.toZMod 0 = 0; exact map_zero _

lemma redQ_one : redQ 1 (by simp [vQ_one]) = 1 := by
  change PadicInt.toZMod 1 = 1; exact map_one _

lemma redQ_two : redQ 2 (by rw [vQ_two]; exact WithTop.coe_le_coe.mpr (by omega)) = 0 :=
  (by change PadicInt.toZMod ((2 : ℕ) : ℤ_[2]) = 0; rw [map_natCast]; rfl)

lemma redQ_add {x y : ℚ_[2]} (hx : (0 : WithTop ℤ) ≤ vQ x) (hy : (0 : WithTop ℤ) ≤ vQ y) :
    redQ (x + y) (le_trans (le_min hx hy) (vQ_add x y)) = redQ x hx + redQ y hy :=
  map_add PadicInt.toZMod ⟨x, _⟩ ⟨y, _⟩

lemma redQ_neg {x : ℚ_[2]} (hx : (0 : WithTop ℤ) ≤ vQ x) :
    redQ (-x) (by rwa [vQ_neg]) = -redQ x hx :=
  map_neg PadicInt.toZMod ⟨x, _⟩

lemma redQ_mul {x y : ℚ_[2]} (hx : (0 : WithTop ℤ) ≤ vQ x) (hy : (0 : WithTop ℤ) ≤ vQ y) :
    redQ (x * y) (by rw [vQ_mul]; exact add_nonneg hx hy) = redQ x hx * redQ y hy :=
  map_mul PadicInt.toZMod ⟨x, _⟩ ⟨y, _⟩

lemma redQ_eq_zero_iff {x : ℚ_[2]} (hx : (0 : WithTop ℤ) ≤ vQ x) :
    redQ x hx = 0 ↔ (1 : WithTop ℤ) ≤ vQ x := by
  rw [← norm_lt_one_iff_one_le_vQ]
  let z : ℤ_[2] := ⟨x, (norm_le_one_iff_vQ_nonneg x).mpr hx⟩
  change PadicInt.toZMod z = 0 ↔ ‖(z : ℚ_[2])‖ < 1
  rw [← PadicInt.norm_def]
  constructor
  · intro hz
    by_contra hge
    push Not at hge
    have h1 : ‖z‖ = 1 := le_antisymm (PadicInt.norm_le_one z) hge
    have hu : IsUnit z := PadicInt.isUnit_iff.mpr h1
    exact (hu.map PadicInt.toZMod).ne_zero hz
  · intro hlt
    rw [PadicInt.norm_lt_one_iff_dvd] at hlt
    rcases hlt with ⟨c, hc⟩
    rw [hc, map_mul, map_natCast]
    change (0 : ZMod 2) * _ = 0; rw [zero_mul]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Step 2: Explicit residue field `𝔽_8 = 𝔽_2[X]/(X^3 + X + 1)` -/

abbrev F8 := Fin 3 → ZMod 2

def f8One : F8 := ![1, 0, 0]

def f8Mul (u v : F8) : F8 :=
  ![u 0 * v 0 + u 1 * v 2 + u 2 * v 1,
    u 0 * v 1 + u 1 * v 0 + u 1 * v 2 + u 2 * v 1 + u 2 * v 2,
    u 0 * v 2 + u 1 * v 1 + u 2 * v 0 + u 2 * v 2]

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> rfl

lemma zmod2_sq (a : ZMod 2) : a * a = a := by
  rcases zmod2_cases a with rfl | rfl <;> rfl

lemma f8Mul_comm (u v : F8) : f8Mul u v = f8Mul v u := by
  ext i; fin_cases i <;> simp [f8Mul] <;> ring

lemma f8Mul_assoc (u v w : F8) : f8Mul (f8Mul u v) w = f8Mul u (f8Mul v w) := by
  ext i; fin_cases i <;> simp [f8Mul] <;> ring

lemma f8Mul_one (u : F8) : f8Mul u f8One = u := by
  ext i; fin_cases i <;> simp [f8Mul, f8One]

lemma f8One_mul (u : F8) : f8Mul f8One u = u := by
  rw [f8Mul_comm, f8Mul_one]

lemma f8Mul_add (u v w : F8) : f8Mul u (v + w) = f8Mul u v + f8Mul u w := by
  ext i; fin_cases i <;> simp [f8Mul] <;> ring

lemma f8Add_mul (u v w : F8) : f8Mul (u + v) w = f8Mul u w + f8Mul v w := by
  ext i; fin_cases i <;> simp [f8Mul] <;> ring

def f8Pow (u : F8) : ℕ → F8
  | 0 => f8One
  | k + 1 => f8Mul (f8Pow u k) u

lemma f8Pow_add (u : F8) (a b : ℕ) : f8Pow u (a + b) = f8Mul (f8Pow u a) (f8Pow u b) := by
  induction b with
  | zero => simp [f8Pow, f8Mul_one]
  | succ b ih => rw [Nat.add_succ, f8Pow, ih, f8Pow, f8Mul_assoc]

lemma f8Pow_mul (u : F8) (a b : ℕ) : f8Pow (f8Pow u a) b = f8Pow u (a * b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [f8Pow, ih, Nat.mul_succ, f8Pow_add]

lemma f8_eq_zero_or_pow7 (u : F8) : u = 0 ∨ f8Pow u 7 = f8One := by
  let g : F8 := ![0, 1, 0]
  have hg1 : f8Pow g 1 = ![0, 1, 0] := by ext i; fin_cases i <;> rfl
  have hg2 : f8Pow g 2 = ![0, 0, 1] := by
    change f8Mul (f8Pow g 1) g = _; rw [hg1]; ext i; fin_cases i <;> rfl
  have hg3 : f8Pow g 3 = ![1, 1, 0] := by
    change f8Mul (f8Pow g 2) g = _; rw [hg2]; ext i; fin_cases i <;> rfl
  have hg4 : f8Pow g 4 = ![0, 1, 1] := by
    change f8Mul (f8Pow g 3) g = _; rw [hg3]; ext i; fin_cases i <;> rfl
  have hg5 : f8Pow g 5 = ![1, 1, 1] := by
    change f8Mul (f8Pow g 4) g = _; rw [hg4]; ext i; fin_cases i <;> rfl
  have hg6 : f8Pow g 6 = ![1, 0, 1] := by
    change f8Mul (f8Pow g 5) g = _; rw [hg5]; ext i; fin_cases i <;> rfl
  have hg7 : f8Pow g 7 = f8One := by
    change f8Mul (f8Pow g 6) g = _; rw [hg6]; ext i; fin_cases i <;> rfl
  have hpow (k : ℕ) : f8Pow (f8Pow g k) 7 = f8One := by
    rw [f8Pow_mul, Nat.mul_comm, ← f8Pow_mul, hg7]
    clear hg1 hg2 hg3 hg4 hg5 hg6 hg7
    induction k with
    | zero => rfl
    | succ k ih => change f8Mul (f8Pow f8One k) f8One = f8One; rw [ih, f8Mul_one]
  have hu : u = ![u 0, u 1, u 2] := by ext i; fin_cases i <;> rfl
  rcases zmod2_cases (u 0) with h0 | h0 <;>
  rcases zmod2_cases (u 1) with h1 | h1 <;>
  rcases zmod2_cases (u 2) with h2 | h2
  · left; rw [hu, h0, h1, h2]; ext i; fin_cases i <;> rfl
  · right; rw [hu, h0, h1, h2, ← hg2]; exact hpow 2
  · right; rw [hu, h0, h1, h2, ← hg1]; exact hpow 1
  · right; rw [hu, h0, h1, h2, ← hg4]; exact hpow 4
  · right; rw [hu, h0, h1, h2]; exact hpow 0
  · right; rw [hu, h0, h1, h2, ← hg6]; exact hpow 6
  · right; rw [hu, h0, h1, h2, ← hg3]; exact hpow 3
  · right; rw [hu, h0, h1, h2, ← hg5]; exact hpow 5

lemma f8Mul_ne_zero {u v : F8} (hu : u ≠ 0) (hv : v ≠ 0) : f8Mul u v ≠ 0 := by
  have hu7 : f8Pow u 7 = f8One := (f8_eq_zero_or_pow7 u).resolve_left hu
  have hv7 : f8Pow v 7 = f8One := (f8_eq_zero_or_pow7 v).resolve_left hv
  intro h0
  have h1 : f8Mul (f8Mul u v) (f8Mul (f8Pow u 6) (f8Pow v 6)) = f8One := by
    calc f8Mul (f8Mul u v) (f8Mul (f8Pow u 6) (f8Pow v 6))
        = f8Mul (f8Mul (f8Pow u 6) u) (f8Mul (f8Pow v 6) v) := by
          rw [f8Mul_assoc, ← f8Mul_assoc v, f8Mul_comm v (f8Pow u 6), f8Mul_assoc (f8Pow u 6),
            ← f8Mul_assoc u, f8Mul_comm u (f8Pow u 6), f8Mul_comm v (f8Pow v 6)]
      _ = f8Mul (f8Pow u 7) (f8Pow v 7) := rfl
      _ = f8One := by rw [hu7, hv7, f8Mul_one]
  have hz : f8Mul (0 : F8) (f8Mul (f8Pow u 6) (f8Pow v 6)) = 0 := by
    ext i; fin_cases i <;> simp [f8Mul]
  rw [h0, hz] at h1
  have := congr_fun h1 0
  simp [f8One] at this

/-! ### Step 3: Gauss periods `e₁, e₂ ∈ ℤ_[2]` and the unramified cubic field `E = ℚ_[2](ζ_7)` -/

lemma exists_gauss_period :
    ∃ e₁ : ℚ_[2], e₁ ^ 2 + e₁ + 2 = 0 ∧ (1 : WithTop ℤ) ≤ vQ e₁ := by
  let P : Polynomial ℤ_[2] := X ^ 2 + X + C 2
  have hnorm : ‖P.eval 0‖ < ‖(Polynomial.derivative P).eval 0‖ ^ 2 := by
    have he : P.eval 0 = (2 : ℤ_[2]) := by simp [P]
    have hd : (Polynomial.derivative P).eval 0 = (1 : ℤ_[2]) := by simp [P]
    have hp2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 2)
    rw [he, hd, norm_one, hp2]; norm_num
  obtain ⟨z, hz, hlt, -⟩ := hensels_lemma hnorm
  refine ⟨(z : ℚ_[2]), ?_, ?_⟩
  · have h0 : z ^ 2 + z + 2 = 0 := by simpa [P] using hz
    have hcast : ((z ^ 2 + z + 2 : ℤ_[2]) : ℚ_[2]) = ((0 : ℤ_[2]) : ℚ_[2]) := congr_arg Subtype.val h0
    have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
    simpa only [PadicInt.coe_add, PadicInt.coe_pow, h2c, PadicInt.coe_zero] using hcast
  · rw [← norm_lt_one_iff_one_le_vQ]
    have hd : ‖(Polynomial.derivative P).eval 0‖ = 1 := by simp [P]
    have hlt' : ‖z‖ < 1 := by simpa [hd] using hlt
    rwa [PadicInt.norm_def] at hlt'

noncomputable def e1 : ℚ_[2] := exists_gauss_period.choose

lemma e1_sq : e1 ^ 2 + e1 + 2 = 0 := exists_gauss_period.choose_spec.1

lemma e1_val : (1 : WithTop ℤ) ≤ vQ e1 := exists_gauss_period.choose_spec.2

lemma e1_nonneg : (0 : WithTop ℤ) ≤ vQ e1 :=
  le_trans (show (0 : WithTop ℤ) ≤ 1 from WithTop.coe_le_coe.mpr (by omega)) e1_val

noncomputable def e2 : ℚ_[2] := -1 - e1

lemma e1_add_e2 : e1 + e2 = -1 := by unfold e2; ring

lemma e1_mul_e2 : e1 * e2 = 2 := by
  unfold e2; linear_combination -e1_sq

lemma e2_nonneg : (0 : WithTop ℤ) ≤ vQ e2 := by
  unfold e2
  refine le_trans ?_ (vQ_sub (-1) e1)
  rw [le_min_iff, vQ_neg, vQ_one]
  exact ⟨le_rfl, e1_nonneg⟩

lemma redQ_e1 : redQ e1 e1_nonneg = 0 := (redQ_eq_zero_iff e1_nonneg).mpr e1_val

lemma redQ_e2 : redQ e2 e2_nonneg = 1 := by
  have h : redQ (e1 + e2) (le_trans (le_min e1_nonneg e2_nonneg) (vQ_add e1 e2)) =
      redQ (-1) (by rw [vQ_neg, vQ_one]) := by simp only [e1_add_e2]
  rw [redQ_add e1_nonneg e2_nonneg, redQ_e1, zero_add, redQ_neg (by rw [vQ_one]), redQ_one] at h
  rw [h]; rfl

/-- Explicit unramified cubic extension `E = ℚ_[2][ζ]/(ζ^3 - e₁ ζ^2 + e₂ ζ - 1)` on `Fin 3 → ℚ_[2]`
with Frobenius automorphism `σ(ζ) = ζ^2` of order `3`. -/
structure ExtE where
  c0 : ℚ_[2]
  c1 : ℚ_[2]
  c2 : ℚ_[2]

lemma ExtE.ext {a b : ExtE} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; rfl

namespace ExtE

instance : Zero ExtE := ⟨⟨0, 0, 0⟩⟩
instance : One ExtE := ⟨⟨1, 0, 0⟩⟩
instance : Add ExtE := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg ExtE := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩
instance : Sub ExtE := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
instance : SMul ℚ_[2] ExtE := ⟨fun r a => ⟨r * a.c0, r * a.c1, r * a.c2⟩⟩

/-- Multiplication in `ℚ_[2][ζ]/(ζ^3 - e₁ ζ^2 + e₂ ζ - 1)`, using `ζ^3 = 1 - e₂ ζ + e₁ ζ^2`
and `ζ^4 = e₁ - ζ - ζ^2` (since `e₁^2 - e₂ = e₁^2 + e₁ + 1 = -1` and `1 - e₁ e₂ = -1`). -/
noncomputable instance : Mul ExtE := ⟨fun a b =>
  let s3 := a.c1 * b.c2 + a.c2 * b.c1
  let s4 := a.c2 * b.c2
  ⟨a.c0 * b.c0 + s3 + e1 * s4,
   a.c0 * b.c1 + a.c1 * b.c0 - e2 * s3 - s4,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + e1 * s3 - s4⟩⟩

lemma zero_c0 : (0 : ExtE).c0 = 0 := rfl
lemma zero_c1 : (0 : ExtE).c1 = 0 := rfl
lemma zero_c2 : (0 : ExtE).c2 = 0 := rfl
lemma one_c0 : (1 : ExtE).c0 = 1 := rfl
lemma one_c1 : (1 : ExtE).c1 = 0 := rfl
lemma one_c2 : (1 : ExtE).c2 = 0 := rfl
lemma add_c0 (a b : ExtE) : (a + b).c0 = a.c0 + b.c0 := rfl
lemma add_c1 (a b : ExtE) : (a + b).c1 = a.c1 + b.c1 := rfl
lemma add_c2 (a b : ExtE) : (a + b).c2 = a.c2 + b.c2 := rfl
lemma neg_c0 (a : ExtE) : (-a).c0 = -a.c0 := rfl
lemma neg_c1 (a : ExtE) : (-a).c1 = -a.c1 := rfl
lemma neg_c2 (a : ExtE) : (-a).c2 = -a.c2 := rfl
lemma sub_c0 (a b : ExtE) : (a - b).c0 = a.c0 - b.c0 := rfl
lemma sub_c1 (a b : ExtE) : (a - b).c1 = a.c1 - b.c1 := rfl
lemma sub_c2 (a b : ExtE) : (a - b).c2 = a.c2 - b.c2 := rfl
lemma smul_c0 (r : ℚ_[2]) (a : ExtE) : (r • a).c0 = r * a.c0 := rfl
lemma smul_c1 (r : ℚ_[2]) (a : ExtE) : (r • a).c1 = r * a.c1 := rfl
lemma smul_c2 (r : ℚ_[2]) (a : ExtE) : (r • a).c2 = r * a.c2 := rfl
lemma mul_c0 (a b : ExtE) :
    (a * b).c0 = a.c0 * b.c0 + (a.c1 * b.c2 + a.c2 * b.c1) + e1 * (a.c2 * b.c2) := rfl
lemma mul_c1 (a b : ExtE) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 - e2 * (a.c1 * b.c2 + a.c2 * b.c1) - a.c2 * b.c2 := rfl
lemma mul_c2 (a b : ExtE) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 +
      e1 * (a.c1 * b.c2 + a.c2 * b.c1) - a.c2 * b.c2 := rfl

noncomputable instance : CommRing ExtE where
  add := (· + ·)
  add_assoc a b c := by exact ExtE.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero := 0
  zero_add a := by exact ExtE.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := by exact ExtE.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by exact ExtE.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul := zsmulRec
  neg_add_cancel a := by exact ExtE.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := by exact ExtE.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  mul := (· * ·)
  left_distrib a b c := by
    refine ExtE.ext ?_ ?_ ?_ <;> simp only [mul_c0, mul_c1, mul_c2, add_c0, add_c1, add_c2] <;> ring
  right_distrib a b c := by
    refine ExtE.ext ?_ ?_ ?_ <;> simp only [mul_c0, mul_c1, mul_c2, add_c0, add_c1, add_c2] <;> ring
  zero_mul a := by
    refine ExtE.ext ?_ ?_ ?_ <;> simp only [mul_c0, mul_c1, mul_c2, zero_c0, zero_c1, zero_c2] <;> ring
  mul_zero a := by
    refine ExtE.ext ?_ ?_ ?_ <;> simp only [mul_c0, mul_c1, mul_c2, zero_c0, zero_c1, zero_c2] <;> ring
  mul_assoc a b c := by
    refine ExtE.ext ?_ ?_ ?_
    · simp only [mul_c0, mul_c1, mul_c2, e2]
      linear_combination (a.c1 * b.c2 * c.c2 - a.c2 * b.c2 * c.c1) * e1_sq
    · simp only [mul_c0, mul_c1, mul_c2, e2]
      linear_combination
        (a.c1 * b.c2 * c.c2 - a.c2 * b.c2 * c.c1 + a.c2 * b.c1 * c.c1 - a.c1 * b.c1 * c.c2) * e1_sq
    · simp only [mul_c0, mul_c1, mul_c2, e2]
      linear_combination
        (a.c1 * b.c2 * c.c2 - a.c2 * b.c2 * c.c1 + a.c2 * b.c1 * c.c1 - a.c1 * b.c1 * c.c2) * e1_sq
  one := 1
  one_mul a := by
    refine ExtE.ext ?_ ?_ ?_ <;> simp only [mul_c0, mul_c1, mul_c2, one_c0, one_c1, one_c2] <;> ring
  mul_one a := by
    refine ExtE.ext ?_ ?_ ?_ <;> simp only [mul_c0, mul_c1, mul_c2, one_c0, one_c1, one_c2] <;> ring
  mul_comm a b := by
    refine ExtE.ext ?_ ?_ ?_ <;> simp only [mul_c0, mul_c1, mul_c2] <;> ring

noncomputable instance : Module ℚ_[2] ExtE where
  smul := (· • ·)
  one_smul a := by refine ExtE.ext ?_ ?_ ?_ <;> exact one_mul _
  mul_smul r s a := by refine ExtE.ext ?_ ?_ ?_ <;> exact mul_assoc _ _ _
  smul_zero r := by refine ExtE.ext ?_ ?_ ?_ <;> exact mul_zero _
  smul_add r a b := by refine ExtE.ext ?_ ?_ ?_ <;> exact mul_add _ _ _
  add_smul r s a := by refine ExtE.ext ?_ ?_ ?_ <;> exact add_mul _ _ _
  zero_smul a := by refine ExtE.ext ?_ ?_ ?_ <;> exact zero_mul _

noncomputable instance : Algebra ℚ_[2] ExtE :=
  Algebra.ofModule
    (fun r a b => by
      refine ExtE.ext ?_ ?_ ?_ <;> simp only [mul_c0, mul_c1, mul_c2, smul_c0, smul_c1, smul_c2] <;> ring)
    (fun r a b => by
      refine ExtE.ext ?_ ?_ ?_ <;> simp only [mul_c0, mul_c1, mul_c2, smul_c0, smul_c1, smul_c2] <;> ring)

/-- Frobenius automorphism `σ : ExtE →ₐ[ℚ_[2]] ExtE` sending `ζ = ⟨0,1,0⟩` to `ζ^2 = ⟨0,0,1⟩`
and `ζ^2` to `ζ^4 = ⟨e₁, -1, -1⟩`. -/
noncomputable def sigma : ExtE →ₐ[ℚ_[2]] ExtE where
  toFun a := ⟨a.c0 + e1 * a.c2, -a.c2, a.c1 - a.c2⟩
  map_one' := by refine ExtE.ext ?_ ?_ ?_ <;> simp [one_c0, one_c1, one_c2]
  map_mul' a b := by
    refine ExtE.ext ?_ ?_ ?_
    · simp only [mul_c0, mul_c2]
      linear_combination (a.c1 * b.c2 + a.c2 * b.c1 - a.c2 * b.c2) * e1_sq
    · simp only [mul_c1, mul_c2, e2]; ring
    · simp only [mul_c1, mul_c2, e2]; ring
  map_zero' := by refine ExtE.ext ?_ ?_ ?_ <;> simp [zero_c0, zero_c1, zero_c2]
  map_add' a b := by
    refine ExtE.ext ?_ ?_ ?_ <;> simp only [add_c0, add_c1, add_c2] <;> ring
  commutes' r := by
    refine ExtE.ext ?_ ?_ ?_ <;>
      simp [Algebra.algebraMap_eq_smul_one, smul_c0, smul_c1, smul_c2, one_c0, one_c1, one_c2]

lemma sigma_three (a : ExtE) : sigma (sigma (sigma a)) = a := by
  refine ExtE.ext ?_ ?_ ?_ <;>
    simp only [sigma, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> ring

noncomputable def zeta : ExtE := ⟨0, 1, 0⟩

lemma sigma_zeta : sigma zeta = zeta * zeta := by
  refine ExtE.ext ?_ ?_ ?_ <;> simp [sigma, zeta, mul_c0, mul_c1, mul_c2]

lemma sigma_fixed_iff (a : ExtE) : sigma a = a ↔ a.c1 = 0 ∧ a.c2 = 0 := by
  constructor
  · intro h
    have h1 : -a.c2 = a.c1 := congr_arg ExtE.c1 h
    have h2 : a.c1 - a.c2 = a.c2 := congr_arg ExtE.c2 h
    have h3 : (3 : ℚ_[2]) * a.c2 = 0 := by linear_combination -h1 - h2
    have hc2 : a.c2 = 0 := (mul_eq_zero.mp h3).resolve_left (by norm_num)
    exact ⟨by rw [← h1, hc2, neg_zero], hc2⟩
  · rintro ⟨h1, h2⟩
    refine ExtE.ext ?_ ?_ ?_ <;> simp [sigma, h1, h2]

noncomputable def vE (a : ExtE) : WithTop ℤ :=
  min (vQ a.c0) (min (vQ a.c1) (vQ a.c2))

lemma vE_zero : vE 0 = ⊤ := by simp [vE, zero_c0, zero_c1, zero_c2, vQ_zero]

lemma vE_one : vE 1 = 0 := by simp [vE, one_c0, one_c1, one_c2, vQ_one, vQ_zero]

lemma vE_eq_top_iff (a : ExtE) : vE a = ⊤ ↔ a = 0 := by
  simp only [vE, min_eq_top, vQ_eq_top_iff]
  exact ⟨fun ⟨h0, h1, h2⟩ => ExtE.ext h0 h1 h2, fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩

lemma vE_neg (a : ExtE) : vE (-a) = vE a := by
  change min (vQ (-a.c0)) (min (vQ (-a.c1)) (vQ (-a.c2))) = _
  simp [vQ_neg, vE]

lemma vE_add (a b : ExtE) : min (vE a) (vE b) ≤ vE (a + b) := by
  simp only [vE, le_min_iff]
  refine ⟨le_trans ?_ (vQ_add a.c0 b.c0), le_trans ?_ (vQ_add a.c1 b.c1),
    le_trans ?_ (vQ_add a.c2 b.c2)⟩
  · exact min_le_min (min_le_left _ _) (min_le_left _ _)
  · exact min_le_min (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_left _ _))
  · exact min_le_min (le_trans (min_le_right _ _) (min_le_right _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))

lemma vE_smul (r : ℚ_[2]) (a : ExtE) : vE (r • a) = vQ r + vE a := by
  by_cases hr : r = 0
  · subst hr
    have h0 : (0 : ℚ_[2]) • a = 0 := zero_smul _ _
    rw [h0, vE_zero, vQ_zero, top_add]
  obtain ⟨rv, hrv⟩ : ∃ rv : ℤ, vQ r = rv := ⟨r.valuation, vQ_of_ne_zero hr⟩
  change min (vQ (r * a.c0)) (min (vQ (r * a.c1)) (vQ (r * a.c2))) = vQ r + vE a
  simp only [vQ_mul, vE, hrv]
  cases vQ a.c0 <;> cases vQ a.c1 <;> cases vQ a.c2 <;>
    simp only [min_top_left, min_top_right, add_top, ← WithTop.coe_min, ← WithTop.coe_add,
      WithTop.coe_eq_coe] <;> omega

lemma vE_nonneg_iff (a : ExtE) :
    (0 : WithTop ℤ) ≤ vE a ↔
      (0 : WithTop ℤ) ≤ vQ a.c0 ∧ (0 : WithTop ℤ) ≤ vQ a.c1 ∧ (0 : WithTop ℤ) ≤ vQ a.c2 := by
  simp [vE]

noncomputable def redE (a : ExtE) (ha : (0 : WithTop ℤ) ≤ vE a) : F8 :=
  let h := (vE_nonneg_iff a).mp ha
  ![redQ a.c0 h.1, redQ a.c1 h.2.1, redQ a.c2 h.2.2]

lemma redE_eq_zero_iff {a : ExtE} (ha : (0 : WithTop ℤ) ≤ vE a) :
    redE a ha = 0 ↔ (1 : WithTop ℤ) ≤ vE a := by
  simp only [vE, le_min_iff, ← redQ_eq_zero_iff ((vE_nonneg_iff a).mp ha).1,
    ← redQ_eq_zero_iff ((vE_nonneg_iff a).mp ha).2.1,
    ← redQ_eq_zero_iff ((vE_nonneg_iff a).mp ha).2.2]
  constructor
  · intro h; exact ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2⟩
  · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simpa [redE]

lemma vE_mul_nonneg {a b : ExtE} (ha : (0 : WithTop ℤ) ≤ vE a) (hb : (0 : WithTop ℤ) ≤ vE b) :
    (0 : WithTop ℤ) ≤ vE (a * b) := by
  obtain ⟨ha0, ha1, ha2⟩ := (vE_nonneg_iff a).mp ha
  obtain ⟨hb0, hb1, hb2⟩ := (vE_nonneg_iff b).mp hb
  have hs3 : (0 : WithTop ℤ) ≤ vQ (a.c1 * b.c2 + a.c2 * b.c1) :=
    le_trans (le_min (by rw [vQ_mul]; exact add_nonneg ha1 hb2)
      (by rw [vQ_mul]; exact add_nonneg ha2 hb1)) (vQ_add _ _)
  have hs4 : (0 : WithTop ℤ) ≤ vQ (a.c2 * b.c2) := by rw [vQ_mul]; exact add_nonneg ha2 hb2
  rw [vE_nonneg_iff]
  refine ⟨?_, ?_, ?_⟩
  · change (0 : WithTop ℤ) ≤ vQ (a.c0 * b.c0 + (a.c1 * b.c2 + a.c2 * b.c1) + e1 * (a.c2 * b.c2))
    refine le_trans (le_min ?_ (by rw [vQ_mul]; exact add_nonneg e1_nonneg hs4)) (vQ_add _ _)
    exact le_trans (le_min (by rw [vQ_mul]; exact add_nonneg ha0 hb0) hs3) (vQ_add _ _)
  · change (0 : WithTop ℤ) ≤ vQ (a.c0 * b.c1 + a.c1 * b.c0 - e2 * (a.c1 * b.c2 + a.c2 * b.c1) -
      a.c2 * b.c2)
    refine le_trans (le_min ?_ hs4) (vQ_sub _ _)
    refine le_trans (le_min ?_ (by rw [vQ_mul]; exact add_nonneg e2_nonneg hs3)) (vQ_sub _ _)
    exact le_trans (le_min (by rw [vQ_mul]; exact add_nonneg ha0 hb1)
      (by rw [vQ_mul]; exact add_nonneg ha1 hb0)) (vQ_add _ _)
  · change (0 : WithTop ℤ) ≤ vQ (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 +
      e1 * (a.c1 * b.c2 + a.c2 * b.c1) - a.c2 * b.c2)
    refine le_trans (le_min ?_ hs4) (vQ_sub _ _)
    refine le_trans (le_min ?_ (by rw [vQ_mul]; exact add_nonneg e1_nonneg hs3)) (vQ_add _ _)
    refine le_trans (le_min ?_ (by rw [vQ_mul]; exact add_nonneg ha2 hb0)) (vQ_add _ _)
    exact le_trans (le_min (by rw [vQ_mul]; exact add_nonneg ha0 hb2)
      (by rw [vQ_mul]; exact add_nonneg ha1 hb1)) (vQ_add _ _)

lemma redE_mul {a b : ExtE} (ha : (0 : WithTop ℤ) ≤ vE a) (hb : (0 : WithTop ℤ) ≤ vE b) :
    redE (a * b) (vE_mul_nonneg ha hb) = f8Mul (redE a ha) (redE b hb) := by
  have zmod2_neg (x : ZMod 2) : -x = x := by rcases zmod2_cases x with rfl | rfl <;> rfl
  ext i
  obtain ⟨ha0, ha1, ha2⟩ := (vE_nonneg_iff a).mp ha
  obtain ⟨hb0, hb1, hb2⟩ := (vE_nonneg_iff b).mp hb
  have hs3 : (0 : WithTop ℤ) ≤ vQ (a.c1 * b.c2 + a.c2 * b.c1) :=
    le_trans (le_min (by rw [vQ_mul]; exact add_nonneg ha1 hb2)
      (by rw [vQ_mul]; exact add_nonneg ha2 hb1)) (vQ_add _ _)
  have hs4 : (0 : WithTop ℤ) ≤ vQ (a.c2 * b.c2) := by rw [vQ_mul]; exact add_nonneg ha2 hb2
  have hsub {x y : ℚ_[2]} (hx : (0 : WithTop ℤ) ≤ vQ x) (hy : (0 : WithTop ℤ) ≤ vQ y) :
      redQ (x - y) (le_trans (le_min hx hy) (vQ_sub x y)) = redQ x hx + redQ y hy := by
    have : redQ (x + -y) (le_trans (le_min hx (by rwa [vQ_neg])) (vQ_add x (-y))) =
        redQ x hx + redQ (-y) (by rwa [vQ_neg]) := redQ_add hx _
    rw [redQ_neg hy, zmod2_neg] at this
    simpa only [sub_eq_add_neg] using this
  have h0_eq : redE (a * b) (vE_mul_nonneg ha hb) 0 =
      redQ a.c0 ha0 * redQ b.c0 hb0 + redQ a.c1 ha1 * redQ b.c2 hb2 + redQ a.c2 ha2 * redQ b.c1 hb1 := by
    change redQ (a * b).c0 ((vE_nonneg_iff (a * b)).mp (vE_mul_nonneg ha hb)).1 = _
    simp only [mul_c0]
    rw [redQ_add (le_trans (le_min (by rw [vQ_mul]; exact add_nonneg ha0 hb0) hs3) (vQ_add _ _))
        (by rw [vQ_mul]; exact add_nonneg e1_nonneg hs4),
      redQ_add (by rw [vQ_mul]; exact add_nonneg ha0 hb0) hs3,
      redQ_add (by rw [vQ_mul]; exact add_nonneg ha1 hb2) (by rw [vQ_mul]; exact add_nonneg ha2 hb1),
      redQ_mul ha0 hb0, redQ_mul ha1 hb2, redQ_mul ha2 hb1, redQ_mul e1_nonneg hs4, redQ_e1]
    ring
  have h1_eq : redE (a * b) (vE_mul_nonneg ha hb) 1 =
      redQ a.c0 ha0 * redQ b.c1 hb1 + redQ a.c1 ha1 * redQ b.c0 hb0 +
      redQ a.c1 ha1 * redQ b.c2 hb2 + redQ a.c2 ha2 * redQ b.c1 hb1 + redQ a.c2 ha2 * redQ b.c2 hb2 := by
    change redQ (a * b).c1 ((vE_nonneg_iff (a * b)).mp (vE_mul_nonneg ha hb)).2.1 = _
    simp only [mul_c1]
    have h01 : (0 : WithTop ℤ) ≤ vQ (a.c0 * b.c1 + a.c1 * b.c0) :=
      le_trans (le_min (by rw [vQ_mul]; exact add_nonneg ha0 hb1)
        (by rw [vQ_mul]; exact add_nonneg ha1 hb0)) (vQ_add _ _)
    rw [hsub (le_trans (le_min h01 (by rw [vQ_mul]; exact add_nonneg e2_nonneg hs3)) (vQ_sub _ _)) hs4,
      hsub h01 (by rw [vQ_mul]; exact add_nonneg e2_nonneg hs3),
      redQ_add (by rw [vQ_mul]; exact add_nonneg ha0 hb1) (by rw [vQ_mul]; exact add_nonneg ha1 hb0),
      redQ_mul e2_nonneg hs3,
      redQ_add (by rw [vQ_mul]; exact add_nonneg ha1 hb2) (by rw [vQ_mul]; exact add_nonneg ha2 hb1),
      redQ_mul ha0 hb1, redQ_mul ha1 hb0, redQ_mul ha1 hb2, redQ_mul ha2 hb1, redQ_mul ha2 hb2,
      redQ_e2]
    ring
  have h2_eq : redE (a * b) (vE_mul_nonneg ha hb) 2 =
      redQ a.c0 ha0 * redQ b.c2 hb2 + redQ a.c1 ha1 * redQ b.c1 hb1 +
      redQ a.c2 ha2 * redQ b.c0 hb0 + redQ a.c2 ha2 * redQ b.c2 hb2 := by
    change redQ (a * b).c2 ((vE_nonneg_iff (a * b)).mp (vE_mul_nonneg ha hb)).2.2 = _
    simp only [mul_c2]
    have h02 : (0 : WithTop ℤ) ≤ vQ (a.c0 * b.c2 + a.c1 * b.c1) :=
      le_trans (le_min (by rw [vQ_mul]; exact add_nonneg ha0 hb2)
        (by rw [vQ_mul]; exact add_nonneg ha1 hb1)) (vQ_add _ _)
    have h020 : (0 : WithTop ℤ) ≤ vQ (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) :=
      le_trans (le_min h02 (by rw [vQ_mul]; exact add_nonneg ha2 hb0)) (vQ_add _ _)
    rw [hsub (le_trans (le_min h020 (by rw [vQ_mul]; exact add_nonneg e1_nonneg hs3)) (vQ_add _ _)) hs4,
      redQ_add h020 (by rw [vQ_mul]; exact add_nonneg e1_nonneg hs3),
      redQ_add h02 (by rw [vQ_mul]; exact add_nonneg ha2 hb0),
      redQ_add (by rw [vQ_mul]; exact add_nonneg ha0 hb2) (by rw [vQ_mul]; exact add_nonneg ha1 hb1),
      redQ_mul e1_nonneg hs3, redQ_mul ha0 hb2, redQ_mul ha1 hb1, redQ_mul ha2 hb0,
      redQ_mul ha2 hb2, redQ_e1]
    ring
  fin_cases i
  · exact h0_eq
  · exact h1_eq
  · exact h2_eq

lemma vE_sigma_nonneg {a : ExtE} (ha : (0 : WithTop ℤ) ≤ vE a) :
    (0 : WithTop ℤ) ≤ vE (sigma a) := by
  obtain ⟨ha0, ha1, ha2⟩ := (vE_nonneg_iff a).mp ha
  rw [vE_nonneg_iff]
  refine ⟨le_trans (le_min ha0 (by rw [vQ_mul]; exact add_nonneg e1_nonneg ha2)) (vQ_add _ _),
    by change (0 : WithTop ℤ) ≤ vQ (-a.c2); rwa [vQ_neg],
    le_trans (le_min ha1 ha2) (vQ_sub _ _)⟩

lemma redE_sigma {a : ExtE} (ha : (0 : WithTop ℤ) ≤ vE a) :
    redE (sigma a) (vE_sigma_nonneg ha) = f8Mul (redE a ha) (redE a ha) := by
  have zmod2_neg (x : ZMod 2) : -x = x := by rcases zmod2_cases x with rfl | rfl <;> rfl
  obtain ⟨ha0, ha1, ha2⟩ := (vE_nonneg_iff a).mp ha
  have h0 : redE (sigma a) (vE_sigma_nonneg ha) 0 =
      redQ a.c0 ha0 * redQ a.c0 ha0 + redQ a.c1 ha1 * redQ a.c2 ha2 +
        redQ a.c2 ha2 * redQ a.c1 ha1 := by
    change redQ (a.c0 + e1 * a.c2) ((vE_nonneg_iff (sigma a)).mp (vE_sigma_nonneg ha)).1 = _
    rw [redQ_add ha0 (by rw [vQ_mul]; exact add_nonneg e1_nonneg ha2),
      redQ_mul e1_nonneg ha2, redQ_e1, zero_mul, add_zero,
      mul_comm (redQ a.c2 ha2) (redQ a.c1 ha1), add_assoc, zmod2_add_self, add_zero, zmod2_sq]
  have h1 : redE (sigma a) (vE_sigma_nonneg ha) 1 =
      redQ a.c0 ha0 * redQ a.c1 ha1 + redQ a.c1 ha1 * redQ a.c0 ha0 +
        redQ a.c1 ha1 * redQ a.c2 ha2 + redQ a.c2 ha2 * redQ a.c1 ha1 +
        redQ a.c2 ha2 * redQ a.c2 ha2 := by
    change redQ (-a.c2) ((vE_nonneg_iff (sigma a)).mp (vE_sigma_nonneg ha)).2.1 = _
    rw [redQ_neg ha2, zmod2_neg, mul_comm (redQ a.c1 ha1) (redQ a.c0 ha0), zmod2_add_self,
      zero_add, mul_comm (redQ a.c2 ha2) (redQ a.c1 ha1), zmod2_add_self, zero_add, zmod2_sq]
  have h2 : redE (sigma a) (vE_sigma_nonneg ha) 2 =
      redQ a.c0 ha0 * redQ a.c2 ha2 + redQ a.c1 ha1 * redQ a.c1 ha1 +
        redQ a.c2 ha2 * redQ a.c0 ha0 + redQ a.c2 ha2 * redQ a.c2 ha2 := by
    change redQ (a.c1 - a.c2) ((vE_nonneg_iff (sigma a)).mp (vE_sigma_nonneg ha)).2.2 = _
    have hsub : redQ (a.c1 - a.c2) (le_trans (le_min ha1 ha2) (vQ_sub _ _)) =
        redQ a.c1 ha1 + redQ a.c2 ha2 := by
      have := redQ_add ha1 (show (0 : WithTop ℤ) ≤ vQ (-a.c2) by rwa [vQ_neg])
      rw [redQ_neg ha2, zmod2_neg] at this; simpa only [sub_eq_add_neg] using this
    rw [hsub, zmod2_sq, zmod2_sq, mul_comm (redQ a.c2 ha2) (redQ a.c0 ha0)]
    have hc : redQ a.c0 ha0 * redQ a.c2 ha2 + redQ a.c1 ha1 + redQ a.c0 ha0 * redQ a.c2 ha2 =
        (redQ a.c0 ha0 * redQ a.c2 ha2 + redQ a.c0 ha0 * redQ a.c2 ha2) + redQ a.c1 ha1 := by ring
    rw [hc, zmod2_add_self, zero_add]
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma vE_eq_zero_iff_redE_ne_zero {a : ExtE} (ha : (0 : WithTop ℤ) ≤ vE a) :
    vE a = 0 ↔ redE a ha ≠ 0 := by
  rw [ne_eq, redE_eq_zero_iff]
  cases hv : vE a with
  | top => simp
  | coe k =>
    rw [hv] at ha
    change ((0 : ℤ) : WithTop ℤ) ≤ k at ha
    change (k : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) ↔ ¬ (((1 : ℤ) : WithTop ℤ) ≤ k)
    rw [WithTop.coe_le_coe] at ha
    rw [WithTop.coe_eq_coe, WithTop.coe_le_coe]
    omega

lemma vE_of_ne_zero {a : ExtE} (ha : a ≠ 0) : ∃ k : ℤ, vE a = k := by
  cases hv : vE a with
  | top => exact False.elim (ha ((vE_eq_top_iff a).mp hv))
  | coe k => exact ⟨k, rfl⟩

lemma vE_mul (a b : ExtE) : vE (a * b) = vE a + vE b := by
  by_cases ha : a = 0
  · simp [ha, vE_zero]
  by_cases hb : b = 0
  · simp [hb, vE_zero]
  obtain ⟨ka, hka⟩ := vE_of_ne_zero ha
  obtain ⟨kb, hkb⟩ := vE_of_ne_zero hb
  let a0 : ExtE := ((2 : ℚ_[2]) ^ (-ka)) • a
  let b0 : ExtE := ((2 : ℚ_[2]) ^ (-kb)) • b
  have ha0 : vE a0 = 0 := by
    rw [vE_smul, vQ_zpow_two, hka, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  have hb0 : vE b0 = 0 := by
    rw [vE_smul, vQ_zpow_two, hkb, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  have hab0 : vE (a0 * b0) = 0 := by
    have hnn := vE_mul_nonneg (le_of_eq ha0.symm) (le_of_eq hb0.symm)
    rw [vE_eq_zero_iff_redE_ne_zero hnn, redE_mul (le_of_eq ha0.symm) (le_of_eq hb0.symm)]
    exact f8Mul_ne_zero
      ((vE_eq_zero_iff_redE_ne_zero (le_of_eq ha0.symm)).mp ha0)
      ((vE_eq_zero_iff_redE_ne_zero (le_of_eq hb0.symm)).mp hb0)
  have hscale : a0 * b0 = ((2 : ℚ_[2]) ^ (-(ka + kb))) • (a * b) := by
    calc a0 * b0 = ((2 : ℚ_[2]) ^ (-ka) * (2 : ℚ_[2]) ^ (-kb)) • (a * b) :=
          smul_mul_smul_comm _ a _ b
      _ = ((2 : ℚ_[2]) ^ (-(ka + kb))) • (a * b) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), neg_add]
  rw [hscale, vE_smul, vQ_zpow_two] at hab0
  rw [hka, hkb, ← WithTop.coe_add]
  cases hv : vE (a * b) with
  | top => simp [hv] at hab0
  | coe k =>
    rw [hv, ← WithTop.coe_add] at hab0
    have hk : -(ka + kb) + k = 0 := WithTop.coe_eq_coe.mp hab0
    exact WithTop.coe_eq_coe.mpr (by omega)

lemma vE_sigma (a : ExtE) : vE (sigma a) = vE a := by
  by_cases ha : a = 0
  · simp [ha, map_zero, vE_zero]
  obtain ⟨ka, hka⟩ := vE_of_ne_zero ha
  let a0 : ExtE := ((2 : ℚ_[2]) ^ (-ka)) • a
  have ha0 : vE a0 = 0 := by
    rw [vE_smul, vQ_zpow_two, hka, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  have hs0 : vE (sigma a0) = 0 := by
    have hnn := vE_sigma_nonneg (le_of_eq ha0.symm)
    rw [vE_eq_zero_iff_redE_ne_zero hnn, redE_sigma (le_of_eq ha0.symm)]
    have hr := (vE_eq_zero_iff_redE_ne_zero (le_of_eq ha0.symm)).mp ha0
    exact f8Mul_ne_zero hr hr
  rw [sigma.map_smul_of_tower, vE_smul, vQ_zpow_two] at hs0
  rw [hka]
  cases hv : vE (sigma a) with
  | top => simp [hv] at hs0
  | coe k =>
    rw [hv, ← WithTop.coe_add] at hs0
    have hk : -ka + k = 0 := WithTop.coe_eq_coe.mp hs0
    exact WithTop.coe_eq_coe.mpr (by omega)

lemma mul_eq_zero_iff (a b : ExtE) : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  rw [← vE_eq_top_iff, vE_mul, WithTop.add_eq_top, vE_eq_top_iff, vE_eq_top_iff]

lemma vE_two_mul (a : ExtE) : vE ((2 : ℚ_[2]) • a) = 1 + vE a := by
  rw [vE_smul, vQ_two]

end ExtE

/-! ### Step 4: The degree-3 central division algebra `D = (ExtE / ℚ_[2], σ, 2)` -/

/-- The cyclic division algebra `D = ExtE ⊕ ExtE·ϖ ⊕ ExtE·ϖ²` over `ℚ_[2]` of dimension `9`
(index `3`), with `ϖ³ = 2` and `ϖ a = σ(a) ϖ`. -/
structure DivD where
  d0 : ExtE
  d1 : ExtE
  d2 : ExtE

lemma DivD.ext {x y : DivD} (h0 : x.d0 = y.d0) (h1 : x.d1 = y.d1) (h2 : x.d2 = y.d2) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; rfl

namespace DivD

open ExtE

noncomputable def sig2 : ExtE →ₐ[ℚ_[2]] ExtE := sigma.comp sigma

lemma sig2_sigma (a : ExtE) : sig2 (sigma a) = a := sigma_three a
lemma sigma_sig2 (a : ExtE) : sigma (sig2 a) = a := sigma_three a
lemma sig2_sig2 (a : ExtE) : sig2 (sig2 a) = sigma a := by
  change sigma (sigma (sigma (sigma a))) = sigma a; rw [sigma_three]

instance : Zero DivD := ⟨⟨0, 0, 0⟩⟩
instance : One DivD := ⟨⟨1, 0, 0⟩⟩
instance : Add DivD := ⟨fun x y => ⟨x.d0 + y.d0, x.d1 + y.d1, x.d2 + y.d2⟩⟩
instance : Neg DivD := ⟨fun x => ⟨-x.d0, -x.d1, -x.d2⟩⟩
instance : Sub DivD := ⟨fun x y => ⟨x.d0 - y.d0, x.d1 - y.d1, x.d2 - y.d2⟩⟩
instance : SMul ℚ_[2] DivD := ⟨fun r x => ⟨r • x.d0, r • x.d1, r • x.d2⟩⟩

/-- Multiplication `(d0 + d1 ϖ + d2 ϖ²)(e0 + e1 ϖ + e2 ϖ²)` using `a ϖ = ϖ σ²(a)`?
We put coefficients on the left: `ϖ a = σ(a) ϖ`, so `(a ϖ)(b ϖ) = a σ(b) ϖ²` and `ϖ³ = 2`. -/
noncomputable instance : Mul DivD := ⟨fun x y =>
  ⟨x.d0 * y.d0 + (2 : ℚ_[2]) • (x.d1 * sigma y.d2) + (2 : ℚ_[2]) • (x.d2 * sig2 y.d1),
   x.d0 * y.d1 + x.d1 * sigma y.d0 + (2 : ℚ_[2]) • (x.d2 * sig2 y.d2),
   x.d0 * y.d2 + x.d1 * sigma y.d1 + x.d2 * sig2 y.d0⟩⟩

lemma zero_d0 : (0 : DivD).d0 = 0 := rfl
lemma zero_d1 : (0 : DivD).d1 = 0 := rfl
lemma zero_d2 : (0 : DivD).d2 = 0 := rfl
lemma one_d0 : (1 : DivD).d0 = 1 := rfl
lemma one_d1 : (1 : DivD).d1 = 0 := rfl
lemma one_d2 : (1 : DivD).d2 = 0 := rfl
lemma add_d0 (x y : DivD) : (x + y).d0 = x.d0 + y.d0 := rfl
lemma add_d1 (x y : DivD) : (x + y).d1 = x.d1 + y.d1 := rfl
lemma add_d2 (x y : DivD) : (x + y).d2 = x.d2 + y.d2 := rfl
lemma neg_d0 (x : DivD) : (-x).d0 = -x.d0 := rfl
lemma neg_d1 (x : DivD) : (-x).d1 = -x.d1 := rfl
lemma neg_d2 (x : DivD) : (-x).d2 = -x.d2 := rfl
lemma sub_d0 (x y : DivD) : (x - y).d0 = x.d0 - y.d0 := rfl
lemma sub_d1 (x y : DivD) : (x - y).d1 = x.d1 - y.d1 := rfl
lemma sub_d2 (x y : DivD) : (x - y).d2 = x.d2 - y.d2 := rfl
lemma smul_d0 (r : ℚ_[2]) (x : DivD) : (r • x).d0 = r • x.d0 := rfl
lemma smul_d1 (r : ℚ_[2]) (x : DivD) : (r • x).d1 = r • x.d1 := rfl
lemma smul_d2 (r : ℚ_[2]) (x : DivD) : (r • x).d2 = r • x.d2 := rfl
lemma mul_d0 (x y : DivD) : (x * y).d0 =
    x.d0 * y.d0 + (2 : ℚ_[2]) • (x.d1 * sigma y.d2) + (2 : ℚ_[2]) • (x.d2 * sig2 y.d1) := rfl
lemma mul_d1 (x y : DivD) : (x * y).d1 =
    x.d0 * y.d1 + x.d1 * sigma y.d0 + (2 : ℚ_[2]) • (x.d2 * sig2 y.d2) := rfl
lemma mul_d2 (x y : DivD) : (x * y).d2 =
    x.d0 * y.d2 + x.d1 * sigma y.d1 + x.d2 * sig2 y.d0 := rfl

noncomputable instance : Ring DivD where
  add := (· + ·)
  add_assoc x y z := by exact DivD.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero := 0
  zero_add x := by exact DivD.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero x := by exact DivD.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg x y := by exact DivD.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul := zsmulRec
  neg_add_cancel x := by exact DivD.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := by exact DivD.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  mul := (· * ·)
  left_distrib x y z := by
    refine DivD.ext ?_ ?_ ?_ <;>
      simp only [mul_d0, mul_d1, mul_d2, add_d0, add_d1, add_d2, map_add, mul_add, smul_add] <;>
      abel
  right_distrib x y z := by
    refine DivD.ext ?_ ?_ ?_ <;>
      simp only [mul_d0, mul_d1, mul_d2, add_d0, add_d1, add_d2, add_mul, smul_add] <;>
      abel
  zero_mul x := by
    refine DivD.ext ?_ ?_ ?_ <;> simp [mul_d0, mul_d1, mul_d2, zero_d0, zero_d1, zero_d2]
  mul_zero x := by
    refine DivD.ext ?_ ?_ ?_ <;> simp [mul_d0, mul_d1, mul_d2, zero_d0, zero_d1, zero_d2]
  mul_assoc x y z := by
    have h2 : ∀ a : ExtE, (2 : ℚ_[2]) • a = algebraMap ℚ_[2] ExtE (2 : ℚ_[2]) * a :=
      fun a => Algebra.smul_def (2 : ℚ_[2]) a
    refine DivD.ext ?_ ?_ ?_
    · simp only [mul_d0, mul_d1, mul_d2, map_add, map_mul, show ∀ a, sig2 a = sigma (sigma a) from fun _ => rfl, sigma_three, h2, sigma.commutes (2 : ℚ_[2])]; ring
    · simp only [mul_d0, mul_d1, mul_d2, map_add, map_mul, show ∀ a, sig2 a = sigma (sigma a) from fun _ => rfl, sigma_three, h2, sigma.commutes (2 : ℚ_[2])]; ring
    · simp only [mul_d0, mul_d1, mul_d2, map_add, map_mul, show ∀ a, sig2 a = sigma (sigma a) from fun _ => rfl, sigma_three, h2, sigma.commutes (2 : ℚ_[2])]; ring
  one := 1
  one_mul x := by
    refine DivD.ext ?_ ?_ ?_ <;> simp [mul_d0, mul_d1, mul_d2, one_d0, one_d1, one_d2]
  mul_one x := by
    refine DivD.ext ?_ ?_ ?_ <;> simp [mul_d0, mul_d1, mul_d2, one_d0, one_d1, one_d2]

noncomputable instance : Module ℚ_[2] DivD where
  smul := (· • ·)
  one_smul x := by refine DivD.ext ?_ ?_ ?_ <;> exact one_smul _ _
  mul_smul r s x := by refine DivD.ext ?_ ?_ ?_ <;> exact mul_smul _ _ _
  smul_zero r := by refine DivD.ext ?_ ?_ ?_ <;> exact smul_zero _
  smul_add r x y := by refine DivD.ext ?_ ?_ ?_ <;> exact smul_add _ _ _
  add_smul r s x := by refine DivD.ext ?_ ?_ ?_ <;> exact add_smul _ _ _
  zero_smul x := by refine DivD.ext ?_ ?_ ?_ <;> exact zero_smul _ _

noncomputable instance : Algebra ℚ_[2] DivD :=
  Algebra.ofModule
    (fun r x y => by
      refine DivD.ext ?_ ?_ ?_
      · simp only [mul_d0, smul_d0, smul_d1, smul_d2, smul_mul_assoc, smul_add,
          smul_comm (2 : ℚ_[2]) r]
      · simp only [mul_d1, smul_d0, smul_d1, smul_d2, smul_mul_assoc, smul_add,
          smul_comm (2 : ℚ_[2]) r]
      · simp only [mul_d2, smul_d0, smul_d1, smul_d2, smul_mul_assoc, smul_add])
    (fun r x y => by
      have hs (a : ExtE) : sigma (r • a) = r • sigma a := sigma.map_smul_of_tower r a
      have ht (a : ExtE) : sig2 (r • a) = r • sig2 a := sig2.map_smul_of_tower r a
      refine DivD.ext ?_ ?_ ?_
      · simp only [mul_d0, smul_d0, smul_d1, smul_d2, hs, ht, mul_smul_comm, smul_add,
          smul_comm (2 : ℚ_[2]) r]
      · simp only [mul_d1, smul_d0, smul_d1, smul_d2, hs, ht, mul_smul_comm, smul_add,
          smul_comm (2 : ℚ_[2]) r]
      · simp only [mul_d2, smul_d0, smul_d1, smul_d2, hs, ht, mul_smul_comm, smul_add])

/-- Linear equivalence `DivD ≃ₗ[ℚ_[2]] (Fin 9 → ℚ_[2])`, giving `FiniteDimensional` and topology. -/
noncomputable def toCoords : DivD ≃ₗ[ℚ_[2]] (Fin 9 → ℚ_[2]) where
  toFun x := ![x.d0.c0, x.d0.c1, x.d0.c2, x.d1.c0, x.d1.c1, x.d1.c2, x.d2.c0, x.d2.c1, x.d2.c2]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl
  invFun f := ⟨⟨f 0, f 1, f 2⟩, ⟨f 3, f 4, f 5⟩, ⟨f 6, f 7, f 8⟩⟩
  left_inv x := by cases x; rfl
  right_inv f := by ext i; fin_cases i <;> rfl

instance : FiniteDimensional ℚ_[2] DivD :=
  Module.Finite.equiv toCoords.symm

/-! ### Discrete valuation `vD : DivD → WithTop ℤ` with `vD(x * y) = vD x + vD y` -/

def scale3 : WithTop ℤ → ℤ → WithTop ℤ
  | ⊤, _ => ⊤
  | (k : ℤ), r => ((3 * k + r : ℤ) : WithTop ℤ)

lemma scale3_top (r : ℤ) : scale3 ⊤ r = ⊤ := rfl
lemma scale3_coe (k r : ℤ) : scale3 (k : WithTop ℤ) r = ((3 * k + r : ℤ) : WithTop ℤ) := rfl

lemma scale3_eq_top (v : WithTop ℤ) (r : ℤ) : scale3 v r = ⊤ ↔ v = ⊤ := by
  cases v with
  | top => simp [scale3_top]
  | coe k => simp only [scale3_coe, WithTop.coe_ne_top]

lemma scale3_mono {v w : WithTop ℤ} (h : v ≤ w) (r : ℤ) : scale3 v r ≤ scale3 w r := by
  cases v with
  | top => simp [top_le_iff.mp h]
  | coe a =>
    cases w with
    | top => simp [scale3_top]
    | coe b =>
      simp only [scale3_coe, WithTop.coe_le_coe]
      have := WithTop.coe_le_coe.mp h; omega

lemma scale3_add_one (v : WithTop ℤ) (r : ℤ) : scale3 (1 + v) r = scale3 v (r + 3) := by
  cases v with
  | top => rfl
  | coe k =>
    change scale3 (((1 + k : ℤ) : WithTop ℤ)) r = _
    simp only [scale3_coe, WithTop.coe_eq_coe]; omega

lemma vE_add_eq_left {a b : ExtE} (h : vE a < vE b) : vE (a + b) = vE a := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have ha : min (vE (a + b)) (vE (-b)) ≤ vE a := by
      simpa using vE_add (a + b) (-b)
    rw [vE_neg, min_def] at ha
    split_ifs at ha with hle
    · exact not_lt_of_ge ha hlt
    · exact not_lt_of_ge ha h
  · exact (by exact le_trans (le_min le_rfl (le_of_lt h)) (vE_add a b))

lemma vE_sum3_eq_of_strict {a b c : ExtE} {m : WithTop ℤ}
    (hone : (vE a = m ∧ m < vE b ∧ m < vE c) ∨
            (m < vE a ∧ vE b = m ∧ m < vE c) ∨
            (m < vE a ∧ m < vE b ∧ vE c = m)) :
    vE (a + b + c) = m := by
  rcases hone with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · have hbc : m < vE (b + c) := lt_of_lt_of_le (lt_min hb hc) (vE_add b c)
    rw [add_assoc, vE_add_eq_left (ha.symm ▸ hbc), ha]
  · have hac : m < vE (a + c) := lt_of_lt_of_le (lt_min ha hc) (vE_add a c)
    have : a + b + c = b + (a + c) := by abel
    rw [this, vE_add_eq_left (hb.symm ▸ hac), hb]
  · have hab : m < vE (a + b) := lt_of_lt_of_le (lt_min ha hb) (vE_add a b)
    rw [add_comm (a + b) c, vE_add_eq_left (hc.symm ▸ hab), hc]

noncomputable def vD (x : DivD) : WithTop ℤ :=
  min (scale3 (vE x.d0) 0) (min (scale3 (vE x.d1) 1) (scale3 (vE x.d2) 2))

lemma vD_zero : vD 0 = ⊤ := by simp [vD, zero_d0, zero_d1, zero_d2, vE_zero, scale3]

lemma vD_one : vD 1 = 0 := by
  simp only [vD, one_d0, one_d1, one_d2, vE_one, vE_zero, scale3_top, min_top_right]
  rfl

lemma vD_eq_top_iff (x : DivD) : vD x = ⊤ ↔ x = 0 := by
  simp only [vD, min_eq_top, scale3_eq_top, vE_eq_top_iff]
  exact ⟨fun ⟨h0, h1, h2⟩ => DivD.ext h0 h1 h2, fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩

lemma vD_neg (x : DivD) : vD (-x) = vD x := by
  change min (scale3 (vE (-x.d0)) 0) (min (scale3 (vE (-x.d1)) 1) (scale3 (vE (-x.d2)) 2)) = _
  simp [vE_neg, vD]

lemma vD_add (x y : DivD) : min (vD x) (vD y) ≤ vD (x + y) := by
  have hm (v w : WithTop ℤ) (r : ℤ) : min (scale3 v r) (scale3 w r) = scale3 (min v w) r := by
    rcases le_total v w with h | h
    · rw [min_eq_left h, min_eq_left (scale3_mono h r)]
    · rw [min_eq_right h, min_eq_right (scale3_mono h r)]
  simp only [vD, le_min_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (scale3_mono (vE_add x.d0 y.d0) 0)
    rw [← hm]; exact min_le_min (min_le_left _ _) (min_le_left _ _)
  · refine le_trans ?_ (scale3_mono (vE_add x.d1 y.d1) 1)
    rw [← hm]; exact min_le_min (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_left _ _))
  · refine le_trans ?_ (scale3_mono (vE_add x.d2 y.d2) 2)
    rw [← hm]; exact min_le_min (le_trans (min_le_right _ _) (min_le_right _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))

lemma vE_sig2 (a : ExtE) : vE (sig2 a) = vE a := by
  change vE (sigma (sigma a)) = vE a; rw [vE_sigma, vE_sigma]

lemma scale3_ge_iff (v : WithTop ℤ) (r m : ℤ) :
    (m : WithTop ℤ) ≤ scale3 v r ↔ ∀ k : ℤ, v = k → m ≤ 3 * k + r := by
  cases v with
  | top => simp [scale3_top]
  | coe a => simp only [scale3_coe, WithTop.coe_eq_coe, WithTop.coe_le_coe]; exact ⟨fun h _ hk => hk ▸ h, fun h => h a rfl⟩

lemma scale3_gt_of_ne_mod (v : WithTop ℤ) {r m : ℤ} (hle : (m : WithTop ℤ) ≤ scale3 v r)
    (hmod : m % 3 ≠ r % 3) : ((m + 1 : ℤ) : WithTop ℤ) ≤ scale3 v r := by
  cases v with
  | top => simp [scale3_top]
  | coe a =>
    simp only [scale3_coe, WithTop.coe_le_coe] at hle ⊢
    omega

lemma vD_of_ne_zero {x : DivD} (hx : x ≠ 0) : ∃ m : ℤ, vD x = m := by
  cases hv : vD x with
  | top => exact False.elim (hx ((vD_eq_top_iff x).mp hv))
  | coe m => exact ⟨m, rfl⟩

lemma scale3_mul_ge {a b : ExtE} {ra rb mx my : ℤ}
    (ha : (mx : WithTop ℤ) ≤ scale3 (vE a) ra) (hb : (my : WithTop ℤ) ≤ scale3 (vE b) rb) :
    ((mx + my : ℤ) : WithTop ℤ) ≤ scale3 (vE (a * b)) (ra + rb) := by
  rw [vE_mul]
  cases hva : vE a with
  | top => simp [scale3_top]
  | coe ka =>
    cases hvb : vE b with
    | top => simp [scale3_top]
    | coe kb =>
      rw [hva, scale3_coe, WithTop.coe_le_coe] at ha
      rw [hvb, scale3_coe, WithTop.coe_le_coe] at hb
      rw [← WithTop.coe_add, scale3_coe, WithTop.coe_le_coe]
      omega

lemma scale3_mul_eq {a b : ExtE} {ra rb mx my : ℤ}
    (ha : scale3 (vE a) ra = mx) (hb : scale3 (vE b) rb = my) :
    scale3 (vE (a * b)) (ra + rb) = ((mx + my : ℤ) : WithTop ℤ) := by
  rw [vE_mul]
  cases hva : vE a with
  | top => rw [hva, scale3_top] at ha; exact nomatch ha
  | coe ka =>
    cases hvb : vE b with
    | top => rw [hvb, scale3_top] at hb; exact nomatch hb
    | coe kb =>
      rw [hva, scale3_coe, WithTop.coe_eq_coe] at ha
      rw [hvb, scale3_coe, WithTop.coe_eq_coe] at hb
      rw [← WithTop.coe_add, scale3_coe, WithTop.coe_eq_coe]
      omega

lemma scale3_sum3_ge {a b c : ExtE} {r m : ℤ}
    (ha : (m : WithTop ℤ) ≤ scale3 (vE a) r)
    (hb : (m : WithTop ℤ) ≤ scale3 (vE b) r)
    (hc : (m : WithTop ℤ) ≤ scale3 (vE c) r) :
    (m : WithTop ℤ) ≤ scale3 (vE (a + b + c)) r := by
  have hm (u w : ExtE) (hu : (m : WithTop ℤ) ≤ scale3 (vE u) r)
      (hw : (m : WithTop ℤ) ≤ scale3 (vE w) r) :
      (m : WithTop ℤ) ≤ scale3 (vE (u + w)) r := by
    refine le_trans ?_ (scale3_mono (vE_add u w) r)
    rcases le_total (vE u) (vE w) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  exact hm (a + b) c (hm a b ha hb) hc

lemma scale3_sum3_eq {a b c : ExtE} {r m : ℤ}
    (hone : (scale3 (vE a) r = m ∧ (m : WithTop ℤ) < scale3 (vE b) r ∧
              (m : WithTop ℤ) < scale3 (vE c) r) ∨
            ((m : WithTop ℤ) < scale3 (vE a) r ∧ scale3 (vE b) r = m ∧
              (m : WithTop ℤ) < scale3 (vE c) r) ∨
            ((m : WithTop ℤ) < scale3 (vE a) r ∧ (m : WithTop ℤ) < scale3 (vE b) r ∧
              scale3 (vE c) r = m)) :
    scale3 (vE (a + b + c)) r = m := by
  have hlt_iff (u w : ExtE) : scale3 (vE u) r < scale3 (vE w) r ↔ vE u < vE w := by
    cases vE u <;> cases vE w <;> simp only [scale3_top, scale3_coe, lt_self_iff_false, WithTop.coe_lt_top, WithTop.not_top_lt, WithTop.coe_lt_coe]; omega
  rcases hone with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, vE a = k := by
      cases hv : vE a with | top => simp [hv, scale3_top] at ha | coe k => exact ⟨k, rfl⟩
    have hb' : (k : WithTop ℤ) < vE b := hk ▸ (hlt_iff a b).mp (ha.symm ▸ hb)
    have hc' : (k : WithTop ℤ) < vE c := hk ▸ (hlt_iff a c).mp (ha.symm ▸ hc)
    rw [vE_sum3_eq_of_strict (Or.inl ⟨hk, hb', hc'⟩),
      ← hk, ha]
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, vE b = k := by
      cases hv : vE b with | top => simp [hv, scale3_top] at hb | coe k => exact ⟨k, rfl⟩
    have ha' : (k : WithTop ℤ) < vE a := hk ▸ (hlt_iff b a).mp (hb.symm ▸ ha)
    have hc' : (k : WithTop ℤ) < vE c := hk ▸ (hlt_iff b c).mp (hb.symm ▸ hc)
    rw [vE_sum3_eq_of_strict (Or.inr (Or.inl ⟨ha', hk, hc'⟩)),
      ← hk, hb]
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, vE c = k := by
      cases hv : vE c with | top => simp [hv, scale3_top] at hc | coe k => exact ⟨k, rfl⟩
    have ha' : (k : WithTop ℤ) < vE a := hk ▸ (hlt_iff c a).mp (hc.symm ▸ ha)
    have hb' : (k : WithTop ℤ) < vE b := hk ▸ (hlt_iff c b).mp (hc.symm ▸ hb)
    rw [vE_sum3_eq_of_strict (Or.inr (Or.inr ⟨ha', hb', hk⟩)), ← hk, hc]

lemma vD_components {x : DivD} {m : ℤ} (hx : vD x = m) :
    (scale3 (vE x.d0) 0 = m ∧ (m : WithTop ℤ) < scale3 (vE x.d1) 1 ∧
      (m : WithTop ℤ) < scale3 (vE x.d2) 2) ∨
    ((m : WithTop ℤ) < scale3 (vE x.d0) 0 ∧ scale3 (vE x.d1) 1 = m ∧
      (m : WithTop ℤ) < scale3 (vE x.d2) 2) ∨
    ((m : WithTop ℤ) < scale3 (vE x.d0) 0 ∧ (m : WithTop ℤ) < scale3 (vE x.d1) 1 ∧
      scale3 (vE x.d2) 2 = m) := by
  have h0 : (m : WithTop ℤ) ≤ scale3 (vE x.d0) 0 := hx ▸ min_le_left _ _
  have h1 : (m : WithTop ℤ) ≤ scale3 (vE x.d1) 1 :=
    hx ▸ le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : (m : WithTop ℤ) ≤ scale3 (vE x.d2) 2 :=
    hx ▸ le_trans (min_le_right _ _) (min_le_right _ _)
  have hlt_of_ne (v : WithTop ℤ) (r : ℤ) (hle : (m : WithTop ℤ) ≤ scale3 v r)
      (hmod : m % 3 ≠ r % 3) : (m : WithTop ℤ) < scale3 v r :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) (scale3_gt_of_ne_mod v hle hmod)
  have hrm : m % 3 = 0 % 3 ∨ m % 3 = 1 % 3 ∨ m % 3 = 2 % 3 := by omega
  rcases hrm with hr | hr | hr
  · left
    have h1' := hlt_of_ne _ 1 h1 (by omega)
    have h2' := hlt_of_ne _ 2 h2 (by omega)
    refine ⟨le_antisymm ?_ h0, h1', h2'⟩
    by_contra hgt; push Not at hgt
    exact ne_of_gt (show (m : WithTop ℤ) < vD x by simp [vD, hgt, h1', h2']) hx
  · right; left
    have h0' := hlt_of_ne _ 0 h0 (by omega)
    have h2' := hlt_of_ne _ 2 h2 (by omega)
    refine ⟨h0', le_antisymm ?_ h1, h2'⟩
    by_contra hgt; push Not at hgt
    exact ne_of_gt (show (m : WithTop ℤ) < vD x by simp [vD, h0', hgt, h2']) hx
  · right; right
    have h0' := hlt_of_ne _ 0 h0 (by omega)
    have h1' := hlt_of_ne _ 1 h1 (by omega)
    refine ⟨h0', h1', le_antisymm ?_ h2⟩
    by_contra hgt; push Not at hgt
    exact ne_of_gt (show (m : WithTop ℤ) < vD x by simp [vD, h0', h1', hgt]) hx

lemma vD_mul (x y : DivD) : vD (x * y) = vD x + vD y := by
  by_cases hx : x = 0
  · simp [hx, vD_zero]
  by_cases hy : y = 0
  · simp [hy, vD_zero]
  obtain ⟨mx, hmx⟩ := vD_of_ne_zero hx
  obtain ⟨my, hmy⟩ := vD_of_ne_zero hy
  rw [hmx, hmy, ← WithTop.coe_add]
  have hx0 : (mx : WithTop ℤ) ≤ scale3 (vE x.d0) 0 := hmx ▸ min_le_left _ _
  have hx1 : (mx : WithTop ℤ) ≤ scale3 (vE x.d1) 1 :=
    hmx ▸ le_trans (min_le_right _ _) (min_le_left _ _)
  have hx2 : (mx : WithTop ℤ) ≤ scale3 (vE x.d2) 2 :=
    hmx ▸ le_trans (min_le_right _ _) (min_le_right _ _)
  have hy0 : (my : WithTop ℤ) ≤ scale3 (vE y.d0) 0 := hmy ▸ min_le_left _ _
  have hy1 : (my : WithTop ℤ) ≤ scale3 (vE y.d1) 1 :=
    hmy ▸ le_trans (min_le_right _ _) (min_le_left _ _)
  have hy2 : (my : WithTop ℤ) ≤ scale3 (vE y.d2) 2 :=
    hmy ▸ le_trans (min_le_right _ _) (min_le_right _ _)
  have h2s12 (a b : ExtE) : scale3 (vE ((2 : ℚ_[2]) • (a * b))) 0 = scale3 (vE (a * b)) (1 + 2) := by
    rw [vE_two_mul, scale3_add_one]; rfl
  have h2s21 (a b : ExtE) : scale3 (vE ((2 : ℚ_[2]) • (a * b))) 0 = scale3 (vE (a * b)) (2 + 1) := by
    rw [vE_two_mul, scale3_add_one]; rfl
  have h2s22 (a b : ExtE) : scale3 (vE ((2 : ℚ_[2]) • (a * b))) 1 = scale3 (vE (a * b)) (2 + 2) := by
    rw [vE_two_mul, scale3_add_one]; rfl
  have hys0 : scale3 (vE (sigma y.d0)) 0 = scale3 (vE y.d0) 0 := by rw [vE_sigma]
  have hys1 : scale3 (vE (sigma y.d1)) 1 = scale3 (vE y.d1) 1 := by rw [vE_sigma]
  have hys2 : scale3 (vE (sigma y.d2)) 2 = scale3 (vE y.d2) 2 := by rw [vE_sigma]
  have hyt0 : scale3 (vE (sig2 y.d0)) 0 = scale3 (vE y.d0) 0 := by rw [vE_sig2]
  have hyt1 : scale3 (vE (sig2 y.d1)) 1 = scale3 (vE y.d1) 1 := by rw [vE_sig2]
  have hyt2 : scale3 (vE (sig2 y.d2)) 2 = scale3 (vE y.d2) 2 := by rw [vE_sig2]
  have hge : ((mx + my : ℤ) : WithTop ℤ) ≤ vD (x * y) := by
    simp only [vD, le_min_iff, mul_d0, mul_d1, mul_d2]
    refine ⟨?_, ?_, ?_⟩
    · exact scale3_sum3_ge (scale3_mul_ge hx0 hy0)
        (by rw [h2s12]; exact scale3_mul_ge hx1 (hys2.symm ▸ hy2))
        (by rw [h2s21]; exact scale3_mul_ge hx2 (hyt1.symm ▸ hy1))
    · exact scale3_sum3_ge (scale3_mul_ge hx0 hy1)
        (scale3_mul_ge hx1 (hys0.symm ▸ hy0))
        (by rw [h2s22]; exact scale3_mul_ge hx2 (hyt2.symm ▸ hy2))
    · exact scale3_sum3_ge (scale3_mul_ge hx0 hy2)
        (scale3_mul_ge hx1 (hys1.symm ▸ hy1))
        (scale3_mul_ge hx2 (hyt0.symm ▸ hy0))
  apply le_antisymm _ hge
  have mul_lt {a b : ExtE} {ra rb : ℤ}
      (ha : (mx : WithTop ℤ) < scale3 (vE a) ra) (hb : (my : WithTop ℤ) ≤ scale3 (vE b) rb) :
      ((mx + my : ℤ) : WithTop ℤ) < scale3 (vE (a * b)) (ra + rb) := by
    have ha1 : ((mx + 1 : ℤ) : WithTop ℤ) ≤ scale3 (vE a) ra := by
      cases hv : vE a with
      | top => simp [scale3_top]
      | coe k =>
        rw [hv, scale3_coe, WithTop.coe_lt_coe] at ha
        rw [scale3_coe, WithTop.coe_le_coe]; omega
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) (scale3_mul_ge ha1 hb)
  have mul_lt' {a b : ExtE} {ra rb : ℤ}
      (ha : (mx : WithTop ℤ) ≤ scale3 (vE a) ra) (hb : (my : WithTop ℤ) < scale3 (vE b) rb) :
      ((mx + my : ℤ) : WithTop ℤ) < scale3 (vE (a * b)) (ra + rb) := by
    have hb1 : ((my + 1 : ℤ) : WithTop ℤ) ≤ scale3 (vE b) rb := by
      cases hv : vE b with
      | top => simp [scale3_top]
      | coe k =>
        rw [hv, scale3_coe, WithTop.coe_lt_coe] at hb
        rw [scale3_coe, WithTop.coe_le_coe]; omega
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) (scale3_mul_ge ha hb1)
  have hc0 (h : scale3 (vE (x * y).d0) 0 = ((mx + my : ℤ) : WithTop ℤ)) :
      vD (x * y) ≤ ((mx + my : ℤ) : WithTop ℤ) := h ▸ min_le_left _ _
  have hc1 (h : scale3 (vE (x * y).d1) 1 = ((mx + my : ℤ) : WithTop ℤ)) :
      vD (x * y) ≤ ((mx + my : ℤ) : WithTop ℤ) :=
    h ▸ le_trans (min_le_right _ _) (min_le_left _ _)
  have hc2 (h : scale3 (vE (x * y).d2) 2 = ((mx + my : ℤ) : WithTop ℤ)) :
      vD (x * y) ≤ ((mx + my : ℤ) : WithTop ℤ) :=
    h ▸ le_trans (min_le_right _ _) (min_le_right _ _)
  rcases vD_components hmx with ⟨ex0, lx1, lx2⟩ | ⟨lx0, ex1, lx2⟩ | ⟨lx0, lx1, ex2⟩ <;>
  rcases vD_components hmy with ⟨ey0, ly1, ly2⟩ | ⟨ly0, ey1, ly2⟩ | ⟨ly0, ly1, ey2⟩
  · exact hc0 (by rw [mul_d0]; exact scale3_sum3_eq (Or.inl ⟨scale3_mul_eq ex0 ey0,
      by rw [h2s12]; exact mul_lt lx1 (hys2.symm ▸ hy2),
      by rw [h2s21]; exact mul_lt lx2 (hyt1.symm ▸ hy1)⟩))
  · exact hc1 (by rw [mul_d1]; exact scale3_sum3_eq (Or.inl ⟨scale3_mul_eq ex0 ey1,
      mul_lt lx1 (hys0.symm ▸ hy0),
      by rw [h2s22]; exact mul_lt lx2 (hyt2.symm ▸ hy2)⟩))
  · exact hc2 (by rw [mul_d2]; exact scale3_sum3_eq (Or.inl ⟨scale3_mul_eq ex0 ey2,
      mul_lt lx1 (hys1.symm ▸ hy1),
      mul_lt lx2 (hyt0.symm ▸ hy0)⟩))
  · exact hc1 (by rw [mul_d1]; exact scale3_sum3_eq (Or.inr (Or.inl ⟨mul_lt lx0 hy1,
      scale3_mul_eq ex1 (hys0.trans ey0),
      by rw [h2s22]; exact mul_lt lx2 (hyt2.symm ▸ hy2)⟩)))
  · exact hc2 (by rw [mul_d2]; exact scale3_sum3_eq (Or.inr (Or.inl ⟨mul_lt lx0 hy2,
      scale3_mul_eq ex1 (hys1.trans ey1),
      mul_lt lx2 (hyt0.symm ▸ hy0)⟩)))
  · exact hc0 (by rw [mul_d0]; exact scale3_sum3_eq (Or.inr (Or.inl ⟨mul_lt lx0 hy0,
      by rw [h2s12]; exact scale3_mul_eq ex1 (hys2.trans ey2),
      by rw [h2s21]; exact mul_lt lx2 (hyt1.symm ▸ hy1)⟩)))
  · exact hc2 (by rw [mul_d2]; exact scale3_sum3_eq (Or.inr (Or.inr ⟨mul_lt lx0 hy2,
      mul_lt lx1 (hys1.symm ▸ hy1),
      scale3_mul_eq ex2 (hyt0.trans ey0)⟩)))
  · exact hc0 (by rw [mul_d0]; exact scale3_sum3_eq (Or.inr (Or.inr ⟨mul_lt lx0 hy0,
      by rw [h2s12]; exact mul_lt lx1 (hys2.symm ▸ hy2),
      by rw [h2s21]; exact scale3_mul_eq ex2 (hyt1.trans ey1)⟩)))
  · exact hc1 (by rw [mul_d1]; exact scale3_sum3_eq (Or.inr (Or.inr ⟨mul_lt lx0 hy1,
      mul_lt' hx1 (hys0.symm ▸ ly0),
      by rw [h2s22]; exact scale3_mul_eq ex2 (hyt2.trans ey2)⟩)))

lemma mul_ne_zero_divD {x y : DivD} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  have := (vD_eq_top_iff (x * y)).mpr h
  rw [vD_mul, WithTop.add_eq_top, vD_eq_top_iff, vD_eq_top_iff] at this
  exact this.elim hx hy

lemma exists_right_inv {x : DivD} (hx : x ≠ 0) : ∃ y : DivD, x * y = 1 := by
  let L : DivD →ₗ[ℚ_[2]] DivD :=
    { toFun := fun y => x * y
      map_add' := mul_add x
      map_smul' := fun r y => mul_smul_comm r x y }
  have hinj : Function.Injective L := by
    intro y₁ y₂ h
    have h0 : x * (y₁ - y₂) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr h
    by_contra hne
    exact mul_ne_zero_divD hx (sub_ne_zero.mpr hne) h0
  exact (LinearMap.injective_iff_surjective.mp hinj) 1

lemma one_ne_zero_divD : (1 : DivD) ≠ 0 := by
  intro h; have := congr_arg (fun z : DivD => z.d0.c0) h; exact one_ne_zero this

noncomputable def invD (x : DivD) : DivD :=
  if hx : x = 0 then 0 else (exists_right_inv hx).choose

lemma mul_invD {x : DivD} (hx : x ≠ 0) : x * invD x = 1 := by
  simp only [invD, dif_neg hx]; exact (exists_right_inv hx).choose_spec

noncomputable instance : DivisionRing DivD where
  __ := (inferInstance : Ring DivD)
  inv := invD
  exists_pair_ne := ⟨0, 1, one_ne_zero_divD.symm⟩
  mul_inv_cancel x hx := mul_invD hx
  inv_zero := dif_pos rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance : Algebra.IsCentral ℚ_[2] DivD where
  out x hx := by
    rw [Algebra.mem_bot]
    rw [Subalgebra.mem_center_iff] at hx
    have hz := hx ⟨zeta, 0, 0⟩
    have hz1 : zeta * x.d1 = x.d1 * sigma zeta := by simpa [mul_d1] using congr_arg DivD.d1 hz
    have hz2 : zeta * x.d2 = x.d2 * sig2 zeta := by simpa [mul_d2] using congr_arg DivD.d2 hz
    have hne1 : sigma zeta ≠ zeta := by
      intro h
      have := congr_arg ExtE.c1 h
      simp [sigma, zeta] at this
    have hne2 : sig2 zeta ≠ zeta := by
      intro h
      have := congr_arg ExtE.c2 h
      simp [sig2, sigma, zeta] at this
    have hd1 : x.d1 = 0 := by
      have h0 : x.d1 * (sigma zeta - zeta) = 0 := by
        rw [mul_sub, ← hz1, mul_comm]; exact sub_self _
      exact (ExtE.mul_eq_zero_iff _ _).mp h0 |>.resolve_right (sub_ne_zero.mpr hne1)
    have hd2 : x.d2 = 0 := by
      have h0 : x.d2 * (sig2 zeta - zeta) = 0 := by
        rw [mul_sub, ← hz2, mul_comm]; exact sub_self _
      exact (ExtE.mul_eq_zero_iff _ _).mp h0 |>.resolve_right (sub_ne_zero.mpr hne2)
    have hw := congr_arg DivD.d1 (hx ⟨0, 1, 0⟩)
    have hs0 : sigma x.d0 = x.d0 := by
      simpa [mul_d1, hd1, hd2] using hw
    obtain ⟨hc1, hc2⟩ := (sigma_fixed_iff x.d0).mp hs0
    refine ⟨x.d0.c0, ?_⟩
    refine DivD.ext ?_ ?_ ?_
    · refine ExtE.ext ?_ ?_ ?_ <;>
        simp [Algebra.algebraMap_eq_smul_one, smul_d0, one_d0, smul_c0, smul_c1, smul_c2,
          one_c0, one_c1, one_c2, hc1, hc2]
    · simp [Algebra.algebraMap_eq_smul_one, smul_d1, one_d1, hd1]
    · simp [Algebra.algebraMap_eq_smul_one, smul_d2, one_d2, hd2]

/-! ### Step 5: Topological ring structure and completeness of `DivD` -/

instance : TopologicalSpace DivD := TopologicalSpace.induced toCoords inferInstance

lemma isInducing_toCoords : Topology.IsInducing (toCoords : DivD → Fin 9 → ℚ_[2]) := ⟨rfl⟩

lemma continuous_coord (i : Fin 9) : Continuous (fun x : DivD => toCoords x i) :=
  (continuous_apply i).comp isInducing_toCoords.continuous

instance : T2Space DivD := (Topology.IsEmbedding.mk isInducing_toCoords toCoords.injective).t2Space

instance : ContinuousSMul ℚ_[2] DivD where
  continuous_smul := by
    rw [isInducing_toCoords.continuous_iff]
    refine continuous_pi fun i => ?_
    change Continuous fun p : ℚ_[2] × DivD => toCoords (p.1 • p.2) i
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact continuous_fst.mul ((continuous_coord i).comp continuous_snd)

instance : IsTopologicalRing DivD where
  continuous_add := by
    rw [isInducing_toCoords.continuous_iff]
    refine continuous_pi fun i => ?_
    change Continuous fun p : DivD × DivD => toCoords (p.1 + p.2) i
    simp_rw [map_add, Pi.add_apply]
    exact ((continuous_coord i).comp continuous_fst).add ((continuous_coord i).comp continuous_snd)
  continuous_neg := by
    rw [isInducing_toCoords.continuous_iff]
    refine continuous_pi fun i => ?_
    change Continuous fun x : DivD => toCoords (-x) i
    simp_rw [map_neg, Pi.neg_apply]
    exact (continuous_coord i).neg
  continuous_mul := by
    rw [isInducing_toCoords.continuous_iff]
    have c00 : Continuous fun p : DivD × DivD => p.1.d0.c0 := (continuous_coord 0).comp continuous_fst
    have c01 : Continuous fun p : DivD × DivD => p.1.d0.c1 := (continuous_coord 1).comp continuous_fst
    have c02 : Continuous fun p : DivD × DivD => p.1.d0.c2 := (continuous_coord 2).comp continuous_fst
    have c10 : Continuous fun p : DivD × DivD => p.1.d1.c0 := (continuous_coord 3).comp continuous_fst
    have c11 : Continuous fun p : DivD × DivD => p.1.d1.c1 := (continuous_coord 4).comp continuous_fst
    have c12 : Continuous fun p : DivD × DivD => p.1.d1.c2 := (continuous_coord 5).comp continuous_fst
    have c20 : Continuous fun p : DivD × DivD => p.1.d2.c0 := (continuous_coord 6).comp continuous_fst
    have c21 : Continuous fun p : DivD × DivD => p.1.d2.c1 := (continuous_coord 7).comp continuous_fst
    have c22 : Continuous fun p : DivD × DivD => p.1.d2.c2 := (continuous_coord 8).comp continuous_fst
    have b00 : Continuous fun p : DivD × DivD => p.2.d0.c0 := (continuous_coord 0).comp continuous_snd
    have b01 : Continuous fun p : DivD × DivD => p.2.d0.c1 := (continuous_coord 1).comp continuous_snd
    have b02 : Continuous fun p : DivD × DivD => p.2.d0.c2 := (continuous_coord 2).comp continuous_snd
    have b10 : Continuous fun p : DivD × DivD => p.2.d1.c0 := (continuous_coord 3).comp continuous_snd
    have b11 : Continuous fun p : DivD × DivD => p.2.d1.c1 := (continuous_coord 4).comp continuous_snd
    have b12 : Continuous fun p : DivD × DivD => p.2.d1.c2 := (continuous_coord 5).comp continuous_snd
    have b20 : Continuous fun p : DivD × DivD => p.2.d2.c0 := (continuous_coord 6).comp continuous_snd
    have b21 : Continuous fun p : DivD × DivD => p.2.d2.c1 := (continuous_coord 7).comp continuous_snd
    have b22 : Continuous fun p : DivD × DivD => p.2.d2.c2 := (continuous_coord 8).comp continuous_snd
    refine continuous_pi fun i => ?_
    change Continuous fun p : DivD × DivD => toCoords (p.1 * p.2) i
    fin_cases i <;>
      dsimp only [toCoords, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      simp only [mul_d0, mul_d1, mul_d2, mul_c0, mul_c1, mul_c2, add_c0, add_c1, add_c2,
        smul_c0, smul_c1, smul_c2, sig2, sigma,
        AlgHom.comp_apply, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;>
      fun_prop (disch := assumption)

lemma vD_nonneg_iff_coords (x : DivD) :
    (0 : WithTop ℤ) ≤ vD x ↔ ∀ i : Fin 9, (0 : WithTop ℤ) ≤ vQ (toCoords x i) := by
  have hs (v : WithTop ℤ) (r : ℤ) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
      (0 : WithTop ℤ) ≤ scale3 v r ↔ (0 : WithTop ℤ) ≤ v := by
    cases v with
    | top => simp [scale3_top]
    | coe k =>
      change ((0 : ℤ) : WithTop ℤ) ≤ ((3 * k + r : ℤ) : WithTop ℤ) ↔ ((0 : ℤ) : WithTop ℤ) ≤ k
      simp only [WithTop.coe_le_coe]; omega
  simp only [vD, le_min_iff, hs _ 0 (by omega) (by omega), hs _ 1 (by omega) (by omega),
    hs _ 2 (by omega) (by omega), vE_nonneg_iff]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, ⟨h3, h4, h5⟩, ⟨h6, h7, h8⟩⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1, h 2⟩, ⟨h 3, h 4, h 5⟩, ⟨h 6, h 7, h 8⟩⟩

lemma isOpen_vD_nonneg : IsOpen {x : DivD | (0 : WithTop ℤ) ≤ vD x} := by
  have heq : {x : DivD | (0 : WithTop ℤ) ≤ vD x} =
      ⋂ i : Fin 9, (fun x : DivD => toCoords x i) ⁻¹' {c : ℚ_[2] | (0 : WithTop ℤ) ≤ vQ c} := by
    ext x; simp [vD_nonneg_iff_coords]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_vQ_nonneg.preimage (continuous_coord i)

lemma coord_vQ_ge_of_vD_ge {x : DivD} {k : ℤ} (hx : ((3 * k + 2 : ℤ) : WithTop ℤ) ≤ vD x)
    (i : Fin 9) : (k : WithTop ℤ) ≤ vQ (toCoords x i) := by
  have hs (v : WithTop ℤ) (r : ℤ) (hr : r ≤ 2) (h : ((3 * k + 2 : ℤ) : WithTop ℤ) ≤ scale3 v r) :
      (k : WithTop ℤ) ≤ v := by
    cases v with
    | top => simp
    | coe a => simp only [scale3_coe, WithTop.coe_le_coe] at h ⊢; omega
  have h0 := hs _ 0 (by omega) (le_trans hx (min_le_left _ _))
  have h1 := hs _ 1 (by omega) (le_trans hx (le_trans (min_le_right _ _) (min_le_left _ _)))
  have h2 := hs _ 2 (by omega) (le_trans hx (le_trans (min_le_right _ _) (min_le_right _ _)))
  simp only [vE, le_min_iff] at h0 h1 h2
  fin_cases i
  · exact h0.1
  · exact h0.2.1
  · exact h0.2.2
  · exact h1.1
  · exact h1.2.1
  · exact h1.2.2
  · exact h2.1
  · exact h2.2.1
  · exact h2.2.2

lemma tendsto_zero_of_vD (u : ℕ → DivD) (hu : ∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤ vD (u n)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  rw [isInducing_toCoords.tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  simp only [map_zero, Pi.zero_apply, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  refine ⟨3 * K + 2, fun n hn => ?_⟩
  have hv : ((K : ℤ) : WithTop ℤ) ≤ vQ (toCoords (u n) i) :=
    coord_vQ_ge_of_vD_ge (le_trans (WithTop.coe_le_coe.mpr (by omega)) (hu n)) i
  change dist (toCoords (u n) i) 0 < ε
  rw [dist_zero_right]
  by_cases hc : toCoords (u n) i = 0
  · simpa [hc] using hε
  rw [vQ_of_ne_zero hc, WithTop.coe_le_coe] at hv
  rw [Padic.norm_eq_zpow_neg_valuation hc]
  calc (2 : ℝ) ^ (-(toCoords (u n) i).valuation)
      ≤ (2 : ℝ) ^ (-(K : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = (2⁻¹ : ℝ) ^ K := by rw [zpow_neg, zpow_natCast, inv_pow]
    _ < ε := hK

lemma exists_limit_of_step_vD (w : ℕ → DivD)
    (hw : ∀ n : ℕ, (((n : ℤ) + 1) : WithTop ℤ) ≤ vD (w (n + 1) - w n)) :
    ∃ L : DivD, Filter.Tendsto w Filter.atTop (nhds L) := by
  have hcauchy : ∀ i : Fin 9, CauchySeq (fun n => toCoords (w n) i) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨3 * K + 2, fun a ha b hb => ?_⟩
    have hstep : ∀ m ≥ 3 * K + 2, dist (toCoords (w (m + 1)) i) (toCoords (w m) i) ≤ (2⁻¹ : ℝ) ^ K := by
      intro m hm
      rw [dist_eq_norm, ← Pi.sub_apply, ← map_sub]
      have hv : ((K : ℤ) : WithTop ℤ) ≤ vQ (toCoords (w (m + 1) - w m) i) :=
        coord_vQ_ge_of_vD_ge (le_trans (WithTop.coe_le_coe.mpr (by push_cast; omega)) (hw m)) i
      by_cases hc : toCoords (w (m + 1) - w m) i = 0
      · simp [hc]
      rw [vQ_of_ne_zero hc, WithTop.coe_le_coe] at hv
      rw [Padic.norm_eq_zpow_neg_valuation hc]
      calc (2 : ℝ) ^ (-(toCoords (w (m + 1) - w m) i).valuation)
          ≤ (2 : ℝ) ^ (-(K : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = (2⁻¹ : ℝ) ^ K := by rw [zpow_neg, zpow_natCast, inv_pow]
    have hchain : ∀ d : ℕ, ∀ m ≥ 3 * K + 2,
        dist (toCoords (w (m + d)) i) (toCoords (w m) i) ≤ (2⁻¹ : ℝ) ^ K := by
      intro d
      induction d with
      | zero => intro m _; simp
      | succ d ih =>
        intro m hm
        refine le_trans (IsUltrametricDist.dist_triangle_max _ (toCoords (w (m + d)) i) _) ?_
        exact max_le (hstep (m + d) (by omega)) (ih m hm)
    rcases le_total a b with hab | hba
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [dist_comm]; exact lt_of_le_of_lt (hchain d a ha) hK
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      exact lt_of_le_of_lt (hchain d b hb) hK
  have hconv : ∀ i : Fin 9, ∃ li : ℚ_[2],
      Filter.Tendsto (fun n => toCoords (w n) i) Filter.atTop (nhds li) :=
    fun i => cauchySeq_tendsto_of_complete (hcauchy i)
  choose f hf using hconv
  refine ⟨toCoords.symm f, ?_⟩
  rw [isInducing_toCoords.tendsto_nhds_iff, LinearEquiv.apply_symm_apply, tendsto_pi_nhds]
  exact hf

/-! ### Step 6: Seventh roots in the principal unit group `1 + 𝔪_D` -/

lemma vD_smul_seven_inv (x : DivD) : vD ((7 : ℚ_[2])⁻¹ • x) = vD x := by
  have hv7i : vQ (7 : ℚ_[2])⁻¹ = 0 := by
    have h := vQ_mul 7 (7 : ℚ_[2])⁻¹
    rw [mul_inv_cancel₀ (by norm_num), vQ_one, vQ_seven, zero_add] at h
    exact h.symm
  change min (scale3 (vE ((7 : ℚ_[2])⁻¹ • x.d0)) 0)
    (min (scale3 (vE ((7 : ℚ_[2])⁻¹ • x.d1)) 1) (scale3 (vE ((7 : ℚ_[2])⁻¹ • x.d2)) 2)) = vD x
  simp [vE_smul, hv7i, vD]

lemma vD_algebraMap_seven_inv : vD (algebraMap ℚ_[2] DivD (7 : ℚ_[2])⁻¹) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, vD_smul_seven_inv, vD_one]

lemma vD_natCast_nonneg (n : ℕ) : (0 : WithTop ℤ) ≤ vD (n : DivD) := by
  induction n with
  | zero => simp [vD_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (by rw [vD_one])) (vD_add _ _)

lemma vD_intCast_nonneg (z : ℤ) : (0 : WithTop ℤ) ≤ vD (z : DivD) := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · simpa using vD_natCast_nonneg n
  · rw [Int.cast_neg, vD_neg]; simpa using vD_natCast_nonneg n

lemma vD_newton_step {d : DivD} {m : ℤ} (hm : 1 ≤ m) (hd : (m : WithTop ℤ) ≤ vD d) :
    (((m + 1 : ℤ)) : WithTop ℤ) ≤
      vD ((1 + d) * (1 - (7 : ℚ_[2])⁻¹ • d) ^ 7 - 1) := by
  let y : DivD := -((7 : ℚ_[2])⁻¹ • d)
  have hvy : (m : WithTop ℤ) ≤ vD y := by rw [vD_neg, vD_smul_seven_inv]; exact hd
  have h7y : (7 : DivD) * y = -d := by
    have h7 : (7 : DivD) = algebraMap ℚ_[2] DivD 7 := (map_natCast (algebraMap ℚ_[2] DivD) 7).symm
    simp only [y, mul_neg, Algebra.smul_def, h7, ← mul_assoc, ← map_mul]
    rw [mul_inv_cancel₀ (by norm_num : (7 : ℚ_[2]) ≠ 0), map_one, one_mul]
  have hpow_ge : ∀ k : ℕ, (((k : ℤ) * m : ℤ) : WithTop ℤ) ≤ vD (y ^ k) := by
    intro k; induction k with
    | zero => simp [vD_one]
    | succ k ih =>
      rw [pow_succ, vD_mul]
      refine le_trans ?_ (add_le_add ih hvy)
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; push_cast; ring_nf; rfl
  let r : DivD := ∑ k ∈ (Finset.range 8).filter (fun k => 2 ≤ k),
      (Nat.choose 7 k : DivD) * y ^ k
  have hvr : (((2 * m : ℤ)) : WithTop ℤ) ≤ vD r := by
    have hfin : ∀ S : Finset ℕ, (∀ k ∈ S, 2 ≤ k) →
        (((2 * m : ℤ)) : WithTop ℤ) ≤ vD (∑ k ∈ S, (Nat.choose 7 k : DivD) * y ^ k) := by
      intro S; refine Finset.induction_on S (by simp [vD_zero]) fun a S ha ih hS => ?_
      rw [Finset.sum_insert ha]
      have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self a S)
      have hterm : (((2 * m : ℤ)) : WithTop ℤ) ≤ vD ((Nat.choose 7 a : DivD) * y ^ a) := by
        rw [vD_mul]
        refine le_trans ?_ (add_le_add (vD_natCast_nonneg _) (hpow_ge a))
        rw [zero_add, WithTop.coe_le_coe]
        nlinarith
      exact le_trans (le_min hterm (ih fun k hk => hS k (Finset.mem_insert_of_mem hk))) (vD_add _ _)
    exact hfin _ fun k hk => (Finset.mem_filter.mp hk).2
  have hbinom : (1 - (7 : ℚ_[2])⁻¹ • d) ^ 7 = 1 - d + r := by
    have heq : (1 : DivD) - (7 : ℚ_[2])⁻¹ • d = y + 1 := by simp [y, sub_eq_add_neg, add_comm]
    rw [heq, (Commute.one_right y).add_pow]
    have hsplit : ∑ k ∈ Finset.range 8, y ^ k * 1 ^ (7 - k) * (Nat.choose 7 k : DivD) =
        (Nat.choose 7 0 : DivD) * y ^ 0 + (Nat.choose 7 1 : DivD) * y ^ 1 + r := by
      have hcomm (k : ℕ) : y ^ k * 1 ^ (7 - k) * (Nat.choose 7 k : DivD) =
          (Nat.choose 7 k : DivD) * y ^ k := by
        rw [one_pow, mul_one, (Nat.cast_commute (Nat.choose 7 k) (y ^ k)).symm]
      simp_rw [hcomm]
      have hpart : (Finset.range 8).filter (fun k => 2 ≤ k) =
          ((Finset.range 8).erase 0).erase 1 := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]; omega
      change ∑ k ∈ Finset.range 8, (Nat.choose 7 k : DivD) * y ^ k = _
      rw [← Finset.add_sum_erase _ _ (show 0 ∈ Finset.range 8 by simp),
        ← Finset.add_sum_erase _ _ (show 1 ∈ (Finset.range 8).erase 0 by simp),
        ← hpart, add_assoc]
    rw [hsplit]
    have hc0 : (Nat.choose 7 0 : ℕ) = 1 := rfl
    have hc1 : (Nat.choose 7 1 : ℕ) = 7 := rfl
    rw [hc0, hc1, Nat.cast_one, pow_zero, mul_one, pow_one, Nat.cast_ofNat, h7y, ← sub_eq_add_neg]
  have hexp : (1 + d) * (1 - (7 : ℚ_[2])⁻¹ • d) ^ 7 - 1 = -(d * d) + (1 + d) * r := by
    rw [hbinom, mul_add, mul_sub, mul_one, add_mul, one_mul, add_sub_assoc]
    abel
  have h1d : (0 : WithTop ℤ) ≤ vD (1 + d) :=
    le_trans (le_min (by rw [vD_one]) (le_trans (WithTop.coe_le_coe.mpr (by omega)) hd))
      (vD_add 1 d)
  have hdd : (((2 * m : ℤ)) : WithTop ℤ) ≤ vD (-(d * d)) := by
    rw [vD_neg, vD_mul]
    refine le_trans ?_ (add_le_add hd hd)
    rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega
  have h1dr : (((2 * m : ℤ)) : WithTop ℤ) ≤ vD ((1 + d) * r) := by
    rw [vD_mul]; simpa using add_le_add h1d hvr
  rw [hexp]
  exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (le_trans (le_min hdd h1dr) (vD_add _ _))

noncomputable def newtonSeq (g : DivDˣ) : ℕ → DivD
  | 0 => 1
  | n + 1 =>
    let w := newtonSeq g n
    w * (1 - (7 : ℚ_[2])⁻¹ • (w ^ 7 * (g⁻¹ : DivDˣ).1 - 1))

lemma exists_pow7_of_principal_unit (g : DivDˣ) (hg : (1 : WithTop ℤ) ≤ vD (g.1 - 1)) :
    ∃ u : DivDˣ, vD u.1 = 0 ∧ u ^ 7 = g := by
  have hvg : vD g.1 = 0 := by
    have h1 : vD (1 : DivD) < vD (g.1 - 1) := by
      rw [vD_one]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hg
    have heq : g.1 = 1 + (g.1 - 1) := by abel
    rw [heq]
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      have h0 : min (vD (1 + (g.1 - 1))) (vD (-(g.1 - 1))) ≤ vD (1 : DivD) := by
        have := vD_add (1 + (g.1 - 1)) (-(g.1 - 1))
        rwa [add_neg_cancel_right] at this
      rw [vD_neg, vD_one] at h0
      rw [vD_one] at h1
      exact not_lt_of_ge h0 (lt_min hlt h1)
    · rw [vD_one] at h1
      exact le_trans (le_min (by rw [vD_one]) (le_of_lt h1)) (vD_add _ _)
  have hvgi : vD (g⁻¹ : DivDˣ).1 = 0 := by
    have h := vD_mul g.1 (g⁻¹ : DivDˣ).1
    rw [g.mul_inv, vD_one, hvg, zero_add] at h
    exact h.symm
  let d : ℕ → DivD := fun n => (newtonSeq g n) ^ 7 * (g⁻¹ : DivDˣ).1 - 1
  have hns : ∀ n : ℕ, newtonSeq g (n + 1) = newtonSeq g n * (1 - (7 : ℚ_[2])⁻¹ • d n) := fun _ => rfl
  have hcomm : ∀ n : ℕ, Commute (newtonSeq g n) (g⁻¹ : DivDˣ).1 := by
    intro n
    induction n with
    | zero => exact Commute.one_left _
    | succ n ih =>
      rw [hns n]
      have hd_comm : Commute (d n) (g⁻¹ : DivDˣ).1 :=
        ((ih.pow_left 7).mul_left (Commute.refl _)).sub_left (Commute.one_left _)
      exact ih.mul_left ((Commute.one_left _).sub_left (hd_comm.smul_left _))
  have hinv : ∀ n : ℕ,
      (((n : ℤ) + 1) : WithTop ℤ) ≤ vD (d n) ∧ (0 : WithTop ℤ) ≤ vD (newtonSeq g n) := by
    intro n
    induction n with
    | zero =>
      have hns0 : newtonSeq g 0 = 1 := rfl
      refine ⟨?_, by rw [hns0, vD_one]⟩
      have hd0 : d 0 = (g⁻¹ : DivDˣ).1 - 1 := by
        change (newtonSeq g 0) ^ 7 * (g⁻¹ : DivDˣ).1 - 1 = _
        rw [hns0, one_pow, one_mul]
      rw [hd0]; change (1 : WithTop ℤ) ≤ _
      have hfac : (g⁻¹ : DivDˣ).1 - 1 = -(g.1 - 1) * (g⁻¹ : DivDˣ).1 := by simp [sub_mul]
      rw [hfac, vD_mul, vD_neg, hvgi, add_zero]
      exact hg
    | succ n ih =>
      obtain ⟨hdn, hwn⟩ := ih
      have hfactor_nn : (0 : WithTop ℤ) ≤ vD (1 - (7 : ℚ_[2])⁻¹ • d n) := by
        rw [sub_eq_add_neg]
        refine le_trans (le_min (by rw [vD_one]) ?_) (vD_add _ _)
        rw [vD_neg, vD_smul_seven_inv]
        exact le_trans (WithTop.coe_le_coe.mpr (by change (0 : ℤ) ≤ (n : ℤ) + 1; omega)) hdn
      have hwn1 : (0 : WithTop ℤ) ≤ vD (newtonSeq g (n + 1)) := by
        rw [hns n, vD_mul]; exact add_nonneg hwn hfactor_nn
      have hd_wn : Commute (newtonSeq g n) (d n) :=
        ((Commute.pow_right (Commute.refl _) 7).mul_right (hcomm n)).sub_right (Commute.one_right _)
      have hwc : Commute (newtonSeq g n) (1 - (7 : ℚ_[2])⁻¹ • d n) :=
        (Commute.one_right _).sub_right (hd_wn.smul_right _)
      have hd_gi : Commute (d n) (g⁻¹ : DivDˣ).1 :=
        (((hcomm n).pow_left 7).mul_left (Commute.refl _)).sub_left (Commute.one_left _)
      have hfgi : Commute (1 - (7 : ℚ_[2])⁻¹ • d n) (g⁻¹ : DivDˣ).1 :=
        (Commute.one_left _).sub_left (hd_gi.smul_left _)
      have hdn1_eq : d (n + 1) = (1 + d n) * (1 - (7 : ℚ_[2])⁻¹ • d n) ^ 7 - 1 := by
        have h1d : 1 + d n = (newtonSeq g n) ^ 7 * (g⁻¹ : DivDˣ).1 := add_sub_cancel 1 _
        have hd_def : d (n + 1) = (newtonSeq g (n + 1)) ^ 7 * (g⁻¹ : DivDˣ).1 - 1 := rfl
        calc d (n + 1)
            = (newtonSeq g n * (1 - (7 : ℚ_[2])⁻¹ • d n)) ^ 7 * (g⁻¹ : DivDˣ).1 - 1 := by
                rw [hd_def, hns n]
          _ = (newtonSeq g n) ^ 7 * (1 - (7 : ℚ_[2])⁻¹ • d n) ^ 7 * (g⁻¹ : DivDˣ).1 - 1 := by
              rw [hwc.mul_pow]
          _ = (newtonSeq g n) ^ 7 * (g⁻¹ : DivDˣ).1 * (1 - (7 : ℚ_[2])⁻¹ • d n) ^ 7 - 1 := by
              rw [mul_assoc, (hfgi.pow_left 7).eq, ← mul_assoc]
          _ = (1 + d n) * (1 - (7 : ℚ_[2])⁻¹ • d n) ^ 7 - 1 := by rw [h1d]
      refine ⟨?_, hwn1⟩
      rw [hdn1_eq]
      have hstep := vD_newton_step (m := (n : ℤ) + 1) (by omega) hdn
      have hcast : ((((n + 1 : ℕ) : ℤ) + 1) : WithTop ℤ) = ((((n : ℤ) + 1 + 1 : ℤ)) : WithTop ℤ) :=
        WithTop.coe_eq_coe.mpr (by push_cast; ring)
      rwa [hcast]
  have hstep : ∀ n : ℕ,
      (((n : ℤ) + 1) : WithTop ℤ) ≤ vD (newtonSeq g (n + 1) - newtonSeq g n) := by
    intro n
    have hdiff : newtonSeq g (n + 1) - newtonSeq g n =
        -(newtonSeq g n * ((7 : ℚ_[2])⁻¹ • d n)) := by
      rw [hns n, mul_sub, mul_one]; abel
    rw [hdiff, vD_neg, vD_mul, vD_smul_seven_inv]
    calc (((n : ℤ) + 1) : WithTop ℤ) = 0 + (((n : ℤ) + 1) : WithTop ℤ) := (zero_add _).symm
      _ ≤ vD (newtonSeq g n) + vD (d n) := add_le_add (hinv n).2 (hinv n).1
  obtain ⟨L, hL⟩ := exists_limit_of_step_vD (newtonSeq g) hstep
  have hd_tend : Filter.Tendsto d Filter.atTop (nhds 0) :=
    tendsto_zero_of_vD d fun n =>
      le_trans (WithTop.coe_le_coe.mpr (by change (n : ℤ) ≤ (n : ℤ) + 1; omega)) (hinv n).1
  have hd_lim : Filter.Tendsto d Filter.atTop (nhds (L ^ 7 * (g⁻¹ : DivDˣ).1 - 1)) :=
    ((hL.pow 7).mul_const (g⁻¹ : DivDˣ).1).sub_const 1
  have hL7g : L ^ 7 * (g⁻¹ : DivDˣ).1 = 1 :=
    sub_eq_zero.mp (tendsto_nhds_unique hd_lim hd_tend)
  have hL7 : L ^ 7 = g.1 := by
    calc L ^ 7 = L ^ 7 * ((g⁻¹ : DivDˣ).1 * g.1) := by rw [g.inv_mul, mul_one]
      _ = (L ^ 7 * (g⁻¹ : DivDˣ).1) * g.1 := (mul_assoc _ _ _).symm
      _ = g.1 := by rw [hL7g, one_mul]
  have hLne : L ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hL7; exact g.ne_zero hL7.symm
  let u : DivDˣ := Units.mk0 L hLne
  have hu7 : u ^ 7 = g := Units.ext (by change L ^ 7 = g.1; exact hL7)
  have hvu : vD u.1 = 0 := by
    obtain ⟨m, hm⟩ := vD_of_ne_zero hLne
    have h7m : vD (L ^ 7) = ((7 * m : ℤ) : WithTop ℤ) := by
      have hp : ∀ k : ℕ, vD (L ^ k) = (((k : ℤ) * m : ℤ) : WithTop ℤ) := by
        intro k; induction k with
        | zero => simp [vD_one]
        | succ k ih =>
          rw [pow_succ, vD_mul, ih, hm, ← WithTop.coe_add, WithTop.coe_eq_coe]
          push_cast; ring
      exact hp 7
    rw [hL7, hvg] at h7m
    have hm0 : 7 * m = 0 := WithTop.coe_eq_coe.mp h7m.symm
    change vD L = 0; rw [hm]; exact WithTop.coe_eq_coe.mpr (by omega)
  exact ⟨u, hvu, hu7⟩

/-! ### Step 7: Residue homomorphism on `𝒪_Dˣ` and Frobenius conjugation -/

lemma vD_eq_zero_iff (x : DivD) :
    vD x = 0 ↔ vE x.d0 = 0 ∧ (0 : WithTop ℤ) ≤ vE x.d1 ∧ (0 : WithTop ℤ) ≤ vE x.d2 := by
  constructor
  · intro h
    obtain ⟨h0, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩ := vD_components (m := 0) h
    · refine ⟨?_, ?_, ?_⟩
      · cases hv : vE x.d0 with
        | top => rw [hv, scale3_top] at h0; exact nomatch h0
        | coe k =>
          rw [hv, scale3_coe] at h0
          have hk : 3 * k + 0 = 0 := WithTop.coe_eq_coe.mp h0
          exact WithTop.coe_eq_coe.mpr (by omega)
      · cases hv : vE x.d1 with
        | top => simp
        | coe k =>
          rw [hv, scale3_coe] at h1
          have hk : 0 < 3 * k + 1 := WithTop.coe_lt_coe.mp h1
          exact WithTop.coe_le_coe.mpr (by omega)
      · cases hv : vE x.d2 with
        | top => simp
        | coe k =>
          rw [hv, scale3_coe] at h2
          have hk : 0 < 3 * k + 2 := WithTop.coe_lt_coe.mp h2
          exact WithTop.coe_le_coe.mpr (by omega)
    · cases hv : vE x.d1 with
      | top => rw [hv, scale3_top] at h1; exact nomatch h1
      | coe k => rw [hv, scale3_coe] at h1; have := WithTop.coe_eq_coe.mp h1; omega
    · cases hv : vE x.d2 with
      | top => rw [hv, scale3_top] at h2; exact nomatch h2
      | coe k => rw [hv, scale3_coe] at h2; have := WithTop.coe_eq_coe.mp h2; omega
  · rintro ⟨h0, h1, h2⟩
    have hs0 : scale3 (vE x.d0) 0 = 0 := by rw [h0]; rfl
    have hs1 : (0 : WithTop ℤ) ≤ scale3 (vE x.d1) 1 := by
      cases hv : vE x.d1 with
      | top => simp [scale3_top]
      | coe k =>
        rw [hv] at h1; have := WithTop.coe_le_coe.mp h1
        exact WithTop.coe_le_coe.mpr (by omega)
    have hs2 : (0 : WithTop ℤ) ≤ scale3 (vE x.d2) 2 := by
      cases hv : vE x.d2 with
      | top => simp [scale3_top]
      | coe k =>
        rw [hv] at h2; have := WithTop.coe_le_coe.mp h2
        exact WithTop.coe_le_coe.mpr (by omega)
    simp only [vD, hs0]
    exact min_eq_left (le_min hs1 hs2)

noncomputable def redUnit (u : DivDˣ) (hu : vD u.1 = 0) : F8 :=
  redE u.1.d0 (le_of_eq ((vD_eq_zero_iff u.1).mp hu).1.symm)

lemma redUnit_congr {u w : DivDˣ} (h : u = w) (hu : vD u.1 = 0) (hw : vD w.1 = 0) :
    redUnit u hu = redUnit w hw := by subst h; rfl

lemma redUnit_ne_zero (u : DivDˣ) (hu : vD u.1 = 0) : redUnit u hu ≠ 0 :=
  (vE_eq_zero_iff_redE_ne_zero _).mp ((vD_eq_zero_iff u.1).mp hu).1

lemma redUnit_mul (u w : DivDˣ) (hu : vD u.1 = 0) (hw : vD w.1 = 0) :
    redUnit (u * w) (by change vD (u.1 * w.1) = 0; rw [vD_mul, hu, hw, add_zero]) =
      f8Mul (redUnit u hu) (redUnit w hw) := by
  obtain ⟨hu0, hu1, hu2⟩ := (vD_eq_zero_iff u.1).mp hu
  obtain ⟨hw0, hw1, hw2⟩ := (vD_eq_zero_iff w.1).mp hw
  have ht1 : (1 : WithTop ℤ) ≤ vE ((2 : ℚ_[2]) • (u.1.d1 * sigma w.1.d2)) := by
    rw [vE_two_mul, vE_mul, vE_sigma]
    calc (1 : WithTop ℤ) = 1 + (0 + 0) := by simp
      _ ≤ 1 + (vE u.1.d1 + vE w.1.d2) := add_le_add le_rfl (add_le_add hu1 hw2)
  have ht2 : (1 : WithTop ℤ) ≤ vE ((2 : ℚ_[2]) • (u.1.d2 * sig2 w.1.d1)) := by
    rw [vE_two_mul, vE_mul, vE_sig2]
    calc (1 : WithTop ℤ) = 1 + (0 + 0) := by simp
      _ ≤ 1 + (vE u.1.d2 + vE w.1.d1) := add_le_add le_rfl (add_le_add hu2 hw1)
  have hrem : (1 : WithTop ℤ) ≤
      vE ((2 : ℚ_[2]) • (u.1.d1 * sigma w.1.d2) + (2 : ℚ_[2]) • (u.1.d2 * sig2 w.1.d1)) :=
    le_trans (le_min ht1 ht2) (vE_add _ _)
  have hrem0 : (0 : WithTop ℤ) ≤
      vE ((2 : ℚ_[2]) • (u.1.d1 * sigma w.1.d2) + (2 : ℚ_[2]) • (u.1.d2 * sig2 w.1.d1)) :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) hrem
  have hredE_add {a b : ExtE} (ha : (0 : WithTop ℤ) ≤ vE a) (hb : (0 : WithTop ℤ) ≤ vE b) :
      redE (a + b) (le_trans (le_min ha hb) (vE_add a b)) = redE a ha + redE b hb := by
    obtain ⟨ha0, ha1, ha2⟩ := (vE_nonneg_iff a).mp ha
    obtain ⟨hb0, hb1, hb2⟩ := (vE_nonneg_iff b).mp hb
    ext i; fin_cases i
    · exact redQ_add ha0 hb0
    · exact redQ_add ha1 hb1
    · exact redQ_add ha2 hb2
  have hr0 : redE _ hrem0 = 0 := (redE_eq_zero_iff hrem0).mpr hrem
  have hmain0 : (0 : WithTop ℤ) ≤ vE (u.1.d0 * w.1.d0) :=
    vE_mul_nonneg (le_of_eq hu0.symm) (le_of_eq hw0.symm)
  have hd0_eq : (u * w).1.d0 = u.1.d0 * w.1.d0 +
      ((2 : ℚ_[2]) • (u.1.d1 * sigma w.1.d2) + (2 : ℚ_[2]) • (u.1.d2 * sig2 w.1.d1)) := by
    change (u.1 * w.1).d0 = _; change _ + _ + _ = _; rw [add_assoc]
  unfold redUnit
  have hsub : ∀ (a b : ExtE) (h : a = b) (ha : (0 : WithTop ℤ) ≤ vE a) (hb : (0 : WithTop ℤ) ≤ vE b),
      redE a ha = redE b hb := by rintro a _ rfl _ _; rfl
  rw [hsub _ _ hd0_eq _ (le_trans (le_min hmain0 hrem0) (vE_add _ _)),
    hredE_add hmain0 hrem0, hr0, add_zero, redE_mul]

lemma redUnit_one : redUnit 1 vD_one = f8One := by
  ext i; fin_cases i <;> simp [redUnit, redE, one_d0, one_c0, one_c1, one_c2, redQ_one, redQ_zero, f8One]

lemma redUnit_pow (u : DivDˣ) (hu : vD u.1 = 0) (k : ℕ) :
    redUnit (u ^ k) (by
      induction k with
      | zero => exact vD_one
      | succ k ih => change vD ((u ^ k).1 * u.1) = 0; rw [vD_mul, ih, hu, add_zero]) =
    f8Pow (redUnit u hu) k := by
  induction k with
  | zero => exact redUnit_one
  | succ k ih =>
    have hpow : vD (u ^ k).1 = 0 := by
      clear ih; induction k with
      | zero => exact vD_one
      | succ k ihk => change vD ((u ^ k).1 * u.1) = 0; rw [vD_mul, ihk, hu, add_zero]
    rw [redUnit_congr (pow_succ u k) _ (by change vD ((u ^ k).1 * u.1) = 0; rw [vD_mul, hpow, hu, add_zero]),
      redUnit_mul (u ^ k) u hpow hu, ih]; rfl

lemma redUnit_eq_one_iff (u : DivDˣ) (hu : vD u.1 = 0) :
    redUnit u hu = f8One ↔ (1 : WithTop ℤ) ≤ vD (u.1 - 1) := by
  obtain ⟨hu0, hu1, hu2⟩ := (vD_eq_zero_iff u.1).mp hu
  have hd0nn : (0 : WithTop ℤ) ≤ vE (u.1.d0 - 1) := by
    rw [sub_eq_add_neg]
    exact le_trans (le_min (le_of_eq hu0.symm) (by rw [vE_neg, vE_one])) (vE_add _ _)
  have hdiff : redE (u.1.d0 - 1) hd0nn = redUnit u hu + f8One := by
    have zmod2_neg (a : ZMod 2) : -a = a := by rcases zmod2_cases a with rfl | rfl <;> rfl
    obtain ⟨ha0, ha1, ha2⟩ := (vE_nonneg_iff u.1.d0).mp (le_of_eq hu0.symm)
    have hsub1 {x y : ℚ_[2]} (hx : (0 : WithTop ℤ) ≤ vQ x) (hy : (0 : WithTop ℤ) ≤ vQ y)
        (hxy : (0 : WithTop ℤ) ≤ vQ (x - y)) : redQ (x - y) hxy = redQ x hx + redQ y hy := by
      have := redQ_add hx (show (0 : WithTop ℤ) ≤ vQ (-y) by rwa [vQ_neg])
      rw [redQ_neg hy, zmod2_neg] at this
      simpa only [sub_eq_add_neg] using this
    ext i; fin_cases i
    · exact (hsub1 (y := 1) ha0 (by rw [vQ_one]) ((vE_nonneg_iff (u.1.d0 - 1)).mp hd0nn).1).trans
        (by rw [redQ_one]; rfl)
    · exact (hsub1 (y := 0) ha1 (by rw [vQ_zero]; exact le_top)
        ((vE_nonneg_iff (u.1.d0 - 1)).mp hd0nn).2.1).trans (by rw [redQ_zero]; rfl)
    · exact (hsub1 (y := 0) ha2 (by rw [vQ_zero]; exact le_top)
        ((vE_nonneg_iff (u.1.d0 - 1)).mp hd0nn).2.2).trans (by rw [redQ_zero]; rfl)
  have hadd_zero (v : F8) : v + f8One = 0 ↔ v = f8One := by
    constructor
    · intro h; ext i
      have hi := congr_fun h i
      rw [Pi.add_apply, Pi.zero_apply] at hi
      have := congr_arg (· + f8One i) hi
      simpa [add_assoc, zmod2_add_self] using this
    · rintro rfl; ext i; exact zmod2_add_self _
  rw [← hadd_zero, ← hdiff, redE_eq_zero_iff]
  have hs1 : (1 : WithTop ℤ) ≤ scale3 (vE u.1.d1) 1 := by
    cases hv : vE u.1.d1 with
    | top => simp [scale3_top]
    | coe k =>
      rw [hv] at hu1; have := WithTop.coe_le_coe.mp hu1
      exact WithTop.coe_le_coe.mpr (by omega)
  have hs2 : (1 : WithTop ℤ) ≤ scale3 (vE u.1.d2) 2 := by
    cases hv : vE u.1.d2 with
    | top => simp [scale3_top]
    | coe k =>
      rw [hv] at hu2; have := WithTop.coe_le_coe.mp hu2
      exact WithTop.coe_le_coe.mpr (by omega)
  have hs0 : (1 : WithTop ℤ) ≤ vE (u.1.d0 - 1) ↔ (1 : WithTop ℤ) ≤ scale3 (vE (u.1.d0 - 1)) 0 := by
    cases hv : vE (u.1.d0 - 1) with
    | top => simp [scale3_top]
    | coe k => change ((1 : ℤ) : WithTop ℤ) ≤ k ↔ ((1 : ℤ) : WithTop ℤ) ≤ scale3 k 0; simp only [scale3_coe, WithTop.coe_le_coe]; omega
  rw [hs0]
  change (1 : WithTop ℤ) ≤ scale3 (vE (u.1.d0 - 1)) 0 ↔
    (1 : WithTop ℤ) ≤ min (scale3 (vE (u.1.d0 - 1)) 0)
      (min (scale3 (vE (u.1.d1 - 0)) 1) (scale3 (vE (u.1.d2 - 0)) 2))
  simp [hs1, hs2]

noncomputable def varpi : DivDˣ where
  val := ⟨0, 1, 0⟩
  inv := ⟨0, 0, (2 : ℚ_[2])⁻¹ • (1 : ExtE)⟩
  val_inv := by
    refine DivD.ext ?_ ?_ ?_ <;>
      simp [mul_d0, mul_d1, mul_d2, one_d0, one_d1, one_d2, smul_smul]
  inv_val := by
    refine DivD.ext ?_ ?_ ?_ <;>
      simp [mul_d0, mul_d1, mul_d2, one_d0, one_d1, one_d2, smul_smul]

lemma vD_varpi : vD varpi.1 = 1 := by
  simp only [varpi, vD, vE_zero, vE_one, scale3_top, min_top_left, min_top_right]
  rfl

lemma redUnit_conj_varpi (u : DivDˣ) (hu : vD u.1 = 0) :
    redUnit (varpi * u * varpi⁻¹) (by
      change vD (varpi.1 * u.1 * (varpi⁻¹ : DivDˣ).1) = 0
      have hvi : vD (varpi⁻¹ : DivDˣ).1 = ((-1 : ℤ) : WithTop ℤ) := by
        have h := vD_mul varpi.1 (varpi⁻¹ : DivDˣ).1
        rw [varpi.mul_inv, vD_one, vD_varpi] at h
        cases hv : vD (varpi⁻¹ : DivDˣ).1 with
        | top => rw [hv] at h; exact nomatch h
        | coe k =>
          rw [hv] at h
          have hk : 1 + k = 0 := WithTop.coe_eq_coe.mp h.symm
          exact WithTop.coe_eq_coe.mpr (by omega)
      rw [vD_mul, vD_mul, vD_varpi, hu, add_zero, hvi]
      rfl) =
    f8Mul (redUnit u hu) (redUnit u hu) := by
  have hd0 : (varpi * u * varpi⁻¹).1.d0 = sigma u.1.d0 := by
    change (varpi.1 * u.1 * varpi.inv).d0 = sigma u.1.d0
    simp [varpi, mul_d0, mul_d1, mul_d2, smul_smul]
  have hu0 : (0 : WithTop ℤ) ≤ vE u.1.d0 := le_of_eq ((vD_eq_zero_iff u.1).mp hu).1.symm
  unfold redUnit
  have hsub : ∀ (a b : ExtE) (h : a = b) (ha : (0 : WithTop ℤ) ≤ vE a) (hb : (0 : WithTop ℤ) ≤ vE b),
      redE a ha = redE b hb := by rintro a _ rfl _ _; rfl
  rw [hsub _ _ hd0 _ (vE_sigma_nonneg hu0), redE_sigma]

noncomputable def zetaUnit : DivDˣ :=
  Units.mk0 ⟨zeta, 0, 0⟩ (by
    intro h; have := congr_arg (fun x : DivD => x.d0.c1) h; exact one_ne_zero this)

lemma vD_zetaUnit : vD zetaUnit.1 = 0 := by
  rw [vD_eq_zero_iff]
  refine ⟨?_, by simp [zetaUnit, vE_zero], by simp [zetaUnit, vE_zero]⟩
  simp [zetaUnit, zeta, vE, vQ_one, vQ_zero]

lemma redUnit_zetaUnit_ne_one : redUnit zetaUnit vD_zetaUnit ≠ f8One := by
  intro h
  have := congr_fun h 0
  simp [redUnit, zetaUnit, zeta, redE, redQ_zero, f8One] at this

lemma conj_varpi_zetaUnit : varpi * zetaUnit * varpi⁻¹ = zetaUnit ^ 2 := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, sq, Units.val_mul]
  change varpi.1 * zetaUnit.1 * varpi.inv = zetaUnit.1 * zetaUnit.1
  refine DivD.ext ?_ ?_ ?_ <;>
    simp [varpi, zetaUnit, mul_d0, mul_d1, mul_d2, sigma_zeta, smul_smul]

/-! ### Step 8: No involutive automorphism of `GL_1(DivD)` realizes the contragredient -/

noncomputable def unitToGL1 : DivDˣ ≃* GeneralLinear DivD 1 where
  toFun u :=
    { val := Matrix.of fun _ _ => u.1
      inv := Matrix.of fun _ _ => (u⁻¹ : DivDˣ).1
      val_inv := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply] }
  invFun g :=
    { val := g.1 0 0
      inv := (g⁻¹ : GeneralLinear DivD 1).1 0 0
      val_inv := by
        have := congr_fun (congr_fun g.val_inv 0) 0
        simpa [Matrix.mul_apply] using this
      inv_val := by
        have := congr_fun (congr_fun g.inv_val 0) 0
        simpa [Matrix.mul_apply] using this }
  left_inv u := by ext; rfl
  right_inv g := by ext i j; fin_cases i; fin_cases j; rfl
  map_mul' u w := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

noncomputable def valUnit (u : DivDˣ) : ℤ :=
  (vD_of_ne_zero u.ne_zero).choose

lemma valUnit_spec (u : DivDˣ) : vD u.1 = (valUnit u : WithTop ℤ) :=
  (vD_of_ne_zero u.ne_zero).choose_spec

lemma valUnit_mul (u w : DivDˣ) : valUnit (u * w) = valUnit u + valUnit w := by
  have h : ((valUnit (u * w) : ℤ) : WithTop ℤ) = ((valUnit u + valUnit w : ℤ) : WithTop ℤ) := by
    rw [← valUnit_spec, WithTop.coe_add, ← valUnit_spec, ← valUnit_spec]
    exact vD_mul u.1 w.1
  exact WithTop.coe_eq_coe.mp h

lemma valUnit_inv (u : DivDˣ) : valUnit u⁻¹ = -valUnit u := by
  have h := valUnit_mul u u⁻¹
  have h1 : valUnit 1 = 0 :=
    WithTop.coe_eq_coe.mp ((valUnit_spec 1).symm.trans vD_one)
  rw [mul_inv_cancel, h1] at h
  omega

/-- Unramified 1-dimensional smooth representation `g ↦ 2^{v_D(g₀₀)}` of `GL_1(DivD)` on `ℂ`. -/
noncomputable def unramRep : Representation ℂ (GeneralLinear DivD 1) ℂ where
  toFun g := ((2 : ℂ) ^ valUnit (unitToGL1.symm g)) • LinearMap.id
  map_one' := by
    have h1 : valUnit 1 = 0 :=
      WithTop.coe_eq_coe.mp ((valUnit_spec 1).symm.trans vD_one)
    ext; simp [map_one, h1]
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro z
    simp only [map_mul, valUnit_mul, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0),
      LinearMap.smul_apply, LinearMap.id_apply, Module.End.mul_apply, smul_eq_mul]
    ring

lemma unramRep_smooth : IsSmoothRep unramRep := by
  intro v
  let U : Set (GeneralLinear DivD 1) :=
    {g | (0 : WithTop ℤ) ≤ vD (g.1 0 0) ∧ (0 : WithTop ℤ) ≤ vD ((g⁻¹ : GeneralLinear DivD 1).1 0 0)}
  have hcont_m : Continuous (fun M : Matrix (Fin 1) (Fin 1) DivD => M 0 0) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
  have hcont_val : Continuous (fun g : GeneralLinear DivD 1 => g.1 0 0) :=
    hcont_m.comp Units.continuous_val
  have hcont_inv : Continuous (fun g : GeneralLinear DivD 1 => (g⁻¹ : GeneralLinear DivD 1).1 0 0) :=
    have hci : Continuous (fun g : GeneralLinear DivD 1 => g.inv) :=
      MulOpposite.continuous_unop.comp (continuous_snd.comp Units.continuous_embedProduct)
    hcont_m.comp hci
  have hU : IsOpen U :=
    (isOpen_vD_nonneg.preimage hcont_val).inter (isOpen_vD_nonneg.preimage hcont_inv)
  have h1 : (1 : GeneralLinear DivD 1) ∈ U := by
    simp [U, vD_one]
  refine ⟨U, hU, h1, fun g ⟨hg1, hg2⟩ => ?_⟩
  have hge : 0 ≤ valUnit (unitToGL1.symm g) := by
    have : ((0 : ℤ) : WithTop ℤ) ≤ (valUnit (unitToGL1.symm g) : WithTop ℤ) := by
      rw [← valUnit_spec]; exact hg1
    exact WithTop.coe_le_coe.mp this
  have hle : 0 ≤ -valUnit (unitToGL1.symm g) := by
    rw [← valUnit_inv]
    have : ((0 : ℤ) : WithTop ℤ) ≤ (valUnit (unitToGL1.symm g)⁻¹ : WithTop ℤ) := by
      rw [← valUnit_spec]; exact hg2
    exact WithTop.coe_le_coe.mp this
  have hz : valUnit (unitToGL1.symm g) = 0 := by omega
  simp [unramRep, hz]

lemma unramRep_irred : IsIrreducibleRep unramRep := by
  refine ⟨inferInstance, fun W _ => ?_⟩
  by_cases h : W = ⊥
  · exact Or.inl h
  · right
    rw [← ne_eq, Submodule.ne_bot_iff] at h
    obtain ⟨w, hw, hw0⟩ := h
    rw [eq_top_iff]
    intro z _
    have : z = (z * w⁻¹) • w := by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0]
    rw [this]; exact W.smul_mem _ hw

lemma no_dualizing_involution :
    ¬ ∃ θ : GeneralLinear DivD 1 →* GeneralLinear DivD 1,
        Continuous θ ∧ Function.Involutive θ ∧
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
          (π : Representation ℂ (GeneralLinear DivD 1) V),
          IsSmoothRep π → IsIrreducibleRep π →
            IsEquivRep (π.comp θ) (contragredient π) := by
  rintro ⟨θ, _hcont, hinv, hdual⟩
  obtain ⟨e, he⟩ := hdual ℂ unramRep unramRep_smooth unramRep_irred
  let φ : DivDˣ →* DivDˣ :=
    (unitToGL1.symm.toMonoidHom.comp θ).comp unitToGL1.toMonoidHom
  have hφ_inv : Function.Involutive φ := fun u => by
    simp [φ, hinv (unitToGL1 u)]
  have hval : ∀ u : DivDˣ, valUnit (φ u) = -valUnit u := by
    intro u
    have h1 : e 1 ≠ 0 := fun h0 => one_ne_zero (e.injective (h0.trans e.map_zero.symm))
    have hf1 : (e 1).1 1 ≠ 0 := by
      intro h0; apply h1; apply Subtype.ext; apply LinearMap.ext; intro z
      have hz : z = z • (1 : ℂ) := (mul_one z).symm
      rw [hz, map_smul, h0, smul_zero]; rfl
    have heq := congr_arg (fun s : smoothDualSubrep unramRep => s.1 1) (he (unitToGL1 u) 1)
    have hlhs : (e ((unramRep.comp θ) (unitToGL1 u) 1)).1 1 =
        (2 : ℂ) ^ valUnit (φ u) * (e 1).1 1 := by
      change (e (((2 : ℂ) ^ valUnit (φ u)) • (1 : ℂ))).1 1 = _
      rw [e.map_smul]; rfl
    have hrhs : (contragredient unramRep (unitToGL1 u) (e 1)).1 1 =
        (2 : ℂ) ^ (-valUnit u) * (e 1).1 1 := by
      change (e 1).1 (unramRep (unitToGL1 u)⁻¹ 1) = _
      have : unitToGL1.symm (unitToGL1 u)⁻¹ = u⁻¹ := by simp
      change (e 1).1 (((2 : ℂ) ^ valUnit (unitToGL1.symm (unitToGL1 u)⁻¹)) • (1 : ℂ)) = _
      rw [this, valUnit_inv, map_smul, smul_eq_mul]
    rw [hlhs, hrhs] at heq
    have hpow : (2 : ℂ) ^ valUnit (φ u) = (2 : ℂ) ^ (-valUnit u) := mul_right_cancel₀ hf1 heq
    have hnorm := congr_arg (‖·‖) hpow
    simp only [norm_zpow, Complex.norm_ofNat] at hnorm
    exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnorm
  have hvD_zero : ∀ {u : DivDˣ}, vD u.1 = 0 → vD (φ u).1 = 0 := by
    intro u hu
    have h0 : valUnit u = 0 := WithTop.coe_eq_coe.mp ((valUnit_spec u).symm.trans hu)
    rw [valUnit_spec, hval, h0, neg_zero, WithTop.coe_zero]
  have hpres_one : ∀ {u : DivDˣ} (hu : vD u.1 = 0),
      redUnit u hu = f8One → redUnit (φ u) (hvD_zero hu) = f8One := by
    intro u hu hru
    obtain ⟨w, hw, rfl⟩ := exists_pow7_of_principal_unit u ((redUnit_eq_one_iff u hu).mp hru)
    have hφw : vD (φ w).1 = 0 := hvD_zero hw
    have heq : redUnit (φ (w ^ 7)) (hvD_zero hu) = f8Pow (redUnit (φ w) hφw) 7 := by
      exact (redUnit_congr (map_pow φ w 7) _ _).trans (redUnit_pow (φ w) hφw 7)
    rw [heq]
    exact (f8_eq_zero_or_pow7 _).resolve_left (redUnit_ne_zero (φ w) hφw)
  let y : DivDˣ := φ zetaUnit
  have hy0 : vD y.1 = 0 := hvD_zero vD_zetaUnit
  have hy_ne_one : redUnit y hy0 ≠ f8One := by
    intro hy1
    have := hpres_one hy0 hy1
    have hback : φ y = zetaUnit := hφ_inv zetaUnit
    have hzeta1 : redUnit zetaUnit vD_zetaUnit = f8One :=
      (redUnit_congr hback.symm _ _).trans this
    exact redUnit_zetaUnit_ne_one hzeta1
  have hφp : vD (φ varpi).1 = ((-1 : ℤ) : WithTop ℤ) := by
    have hp1 : valUnit varpi = 1 :=
      WithTop.coe_eq_coe.mp ((valUnit_spec varpi).symm.trans vD_varpi)
    rw [valUnit_spec, hval, hp1]
  let u0 : DivDˣ := varpi * φ varpi
  have hu0 : vD u0.1 = 0 := by
    change vD (varpi.1 * (φ varpi).1) = 0
    rw [vD_mul, vD_varpi, hφp]; rfl
  have hu0i : vD (u0⁻¹ : DivDˣ).1 = 0 := by
    have h := vD_mul u0.1 (u0⁻¹ : DivDˣ).1
    rw [u0.mul_inv, vD_one, hu0, zero_add] at h
    exact h.symm
  let z : DivDˣ := y ^ 2
  have hz0 : vD z.1 = 0 := by
    change vD ((y ^ 2).1) = 0; rw [sq, Units.val_mul, vD_mul, hy0, add_zero]
  have hconj : varpi * z * varpi⁻¹ = u0 * y * u0⁻¹ := by
    have hz_eq : z = φ varpi * y * (φ varpi)⁻¹ := by
      calc z = φ zetaUnit ^ 2 := rfl
        _ = φ (zetaUnit ^ 2) := (map_pow φ zetaUnit 2).symm
        _ = φ (varpi * zetaUnit * varpi⁻¹) := by rw [← conj_varpi_zetaUnit]
        _ = φ varpi * y * (φ varpi)⁻¹ := by simp [y, map_mul, map_inv]
    have hφp_eq : φ varpi = varpi⁻¹ * u0 := by simp [u0]
    rw [hz_eq, hφp_eq]
    group
  have hlhs : redUnit (varpi * z * varpi⁻¹) (by
      rw [hconj]
      change vD (u0.1 * y.1 * (u0⁻¹ : DivDˣ).1) = 0
      rw [vD_mul, vD_mul, hu0, hy0, hu0i, add_zero, add_zero]) =
      f8Pow (redUnit y hy0) 4 := by
    rw [redUnit_conj_varpi z hz0]
    have hrz : redUnit z hz0 = f8Mul (redUnit y hy0) (redUnit y hy0) := by
      exact (redUnit_congr (sq y) _ (by change vD (y.1 * y.1) = 0; rw [vD_mul, hy0, add_zero])).trans (redUnit_mul y y hy0 hy0)
    rw [hrz]
    simp [f8Pow, f8One_mul, f8Mul_assoc]
  have hrhs : redUnit (u0 * y * u0⁻¹) (by
      change vD (u0.1 * y.1 * (u0⁻¹ : DivDˣ).1) = 0
      rw [vD_mul, vD_mul, hu0, hy0, hu0i, add_zero, add_zero]) =
      redUnit y hy0 := by
    have hmul : vD (u0 * y).1 = 0 := by change vD (u0.1 * y.1) = 0; rw [vD_mul, hu0, hy0, add_zero]
    rw [redUnit_mul (u0 * y) u0⁻¹ hmul hu0i, redUnit_mul u0 y hu0 hy0,
      f8Mul_comm (redUnit u0 hu0), f8Mul_assoc]
    have hinv_red : f8Mul (redUnit u0 hu0) (redUnit u0⁻¹ hu0i) = f8One := by
      rw [← redUnit_mul u0 u0⁻¹ hu0 hu0i]
      exact (redUnit_congr (mul_inv_cancel u0) _ vD_one).trans redUnit_one
    rw [hinv_red, f8Mul_one]
  have hr4 : f8Pow (redUnit y hy0) 4 = redUnit y hy0 := by
    calc f8Pow (redUnit y hy0) 4 = redUnit (varpi * z * varpi⁻¹) _ := hlhs.symm
      _ = redUnit (u0 * y * u0⁻¹) _ := by congr 1
      _ = redUnit y hy0 := hrhs
  have hr7 : f8Pow (redUnit y hy0) 7 = f8One :=
    (f8_eq_zero_or_pow7 _).resolve_left (redUnit_ne_zero y hy0)
  have hr8 : f8Pow (redUnit y hy0) 8 = redUnit y hy0 := by
    change f8Mul (f8Pow (redUnit y hy0) 7) (redUnit y hy0) = redUnit y hy0
    rw [hr7, f8One_mul]
  have hr8' : f8Pow (redUnit y hy0) 8 = f8Pow (redUnit y hy0) 2 := by
    calc f8Pow (redUnit y hy0) 8
        = f8Mul (f8Pow (redUnit y hy0) 4) (f8Pow (redUnit y hy0) 4) := f8Pow_add _ 4 4
      _ = f8Mul (redUnit y hy0) (redUnit y hy0) := by rw [hr4]
      _ = f8Pow (redUnit y hy0) 2 := by simp [f8Pow, f8One_mul]
  have hr2 : f8Pow (redUnit y hy0) 2 = redUnit y hy0 := hr8'.symm.trans hr8
  have hr1 : redUnit y hy0 = f8One := by
    have h7 : f8Pow (redUnit y hy0) 7 = redUnit y hy0 := by
      have step : ∀ k : ℕ, f8Pow (redUnit y hy0) (k + 1) = redUnit y hy0 := by
        intro k; induction k with
        | zero => simp [f8Pow, f8One_mul]
        | succ k ih =>
          change f8Mul (f8Pow (redUnit y hy0) (k + 1)) (redUnit y hy0) = redUnit y hy0
          rw [ih]
          simpa [f8Pow, f8One_mul] using hr2
      exact step 6
    exact h7.symm.trans hr7
  exact hy_ne_one hr1

end DivD

end

end Mo172516Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172516.main) := by
  intro hmain
  exact Mo172516Disproof.DivD.no_dualizing_involution
    (hmain ℚ_[2] Mo172516Disproof.padic2_isLocalField
      Mo172516Disproof.DivD 1 (le_refl 1))
