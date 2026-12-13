import OMAStatements.S_oeis_a245219
import Mathlib

open Filter hiding seq
open scoped Topology

namespace OMA_Helpers

open OMA.S_oeis_a245219

noncomputable def slope : ℝ := Real.sqrt 2 - 1

theorem sqrt_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem slope_bounds : 0 < slope ∧ slope < 1 / 2 := by
  unfold slope
  constructor <;> linarith [sqrt_bounds.1, sqrt_bounds.2]

theorem slope_poly : slope ^ 2 + 2 * slope = 1 := by
  unfold slope
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem slope_irr : Irrational slope := by
  simpa [slope] using irrational_sqrt_two.sub_intCast 1

noncomputable def lower (n : ℕ) : ℤ := ⌊(n : ℝ) * slope⌋
noncomputable def upper (n : ℕ) : ℤ := ⌈(n : ℝ) * slope⌉
noncomputable def frac (n : ℕ) : ℝ := (n : ℝ) * slope - (lower n : ℝ)

theorem frac_bounds (n : ℕ) : 0 ≤ frac n ∧ frac n < 1 := by
  unfold frac lower
  constructor
  · exact sub_nonneg.mpr (Int.floor_le _)
  · linarith [Int.lt_floor_add_one ((n : ℝ) * slope)]

theorem frac_pos {n : ℕ} (hn : 0 < n) : 0 < frac n := by
  apply lt_of_le_of_ne (frac_bounds n).1
  intro he
  apply (slope_irr.natCast_mul (Nat.ne_of_gt hn)).ne_int (lower n)
  unfold frac at he
  linarith

theorem lower_step (n : ℕ) : lower n ≤ lower (n + 1) ∧ lower (n + 1) ≤ lower n + 1 := by
  constructor
  · apply Int.floor_mono
    push_cast
    linarith [slope_bounds.1]
  · have h₀ := (frac_bounds n).2
    have h₁ := (frac_bounds (n + 1)).1
    unfold frac at h₀ h₁
    push_cast at h₁
    by_contra! h
    have hh : (lower n : ℝ) + 2 ≤ (lower (n + 1) : ℝ) := by
      exact_mod_cast (show lower n + 2 ≤ lower (n + 1) by omega)
    linarith [slope_bounds.2]

theorem ceil_step {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    ⌈(n : ℝ) * r⌉ ≤ ⌈((n : ℝ) + 1) * r⌉ ∧
      ⌈((n : ℝ) + 1) * r⌉ ≤ ⌈(n : ℝ) * r⌉ + 1 := by
  constructor
  · apply Int.ceil_mono
    linarith
  · apply Int.ceil_le.mpr
    push_cast
    linarith [Int.le_ceil ((n : ℝ) * r)]

theorem floor_mem {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (hbr : b * r = 1) (n : ℕ) :
    (∃ k : ℕ, Nat.floor ((k : ℝ) * b) = n) ↔
      ⌈(n : ℝ) * r⌉ < ⌈((n : ℝ) + 1) * r⌉ := by
  have bounds (k : ℕ) :
      Nat.floor ((k : ℝ) * b) = n ↔ (n : ℝ) * r ≤ (k : ℝ) ∧
        (k : ℝ) < ((n : ℝ) + 1) * r := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rintro ⟨hl, hh⟩
      exact ⟨by simpa [mul_assoc, hbr] using mul_le_mul_of_nonneg_right hl hr.le,
        by simpa [mul_assoc, hbr] using mul_lt_mul_of_pos_right hh hr⟩
    · rintro ⟨hl, hh⟩
      exact ⟨le_of_mul_le_mul_right (by simpa [mul_assoc, hbr] using hl) hr,
        lt_of_mul_lt_mul_right (by simpa [mul_assoc, hbr] using hh) hr.le⟩
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨hl, hh⟩ := (bounds k).1 hk
    exact (Int.ceil_le.mpr (by exact_mod_cast hl : (n : ℝ) * r ≤ ((k : ℤ) : ℝ))).trans_lt
      (Int.lt_ceil.mpr (by exact_mod_cast hh : ((k : ℤ) : ℝ) < ((n : ℝ) + 1) * r))
  · intro h
    let z := ⌈(n : ℝ) * r⌉
    have hz : 0 ≤ z := Int.ceil_nonneg (by positivity)
    have hcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz
    refine ⟨z.toNat, (bounds _).2 ⟨?_, ?_⟩⟩
    · have hreal : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast hcast
      rw [hreal]
      exact Int.le_ceil _
    · have hreal : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast hcast
      rw [hreal]
      exact Int.lt_ceil.mp h

theorem digits_spec (n : ℕ) :
    (a097509 n : ℤ) = 2 + upper (n + 1) - upper n := by
  have h := floor_mem slope_bounds.1
    (show 0 < Real.sqrt 2 + 1 by linarith [sqrt_bounds.1])
    (show (Real.sqrt 2 + 1) * slope = 1 by
      unfold slope
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]) n
  have hs := ceil_step slope_bounds.1 (by linarith [slope_bounds.2] : slope < 1) n
  unfold a097509 upper
  push_cast
  split_ifs with he
  · have hh := h.mp he
    omega
  · have hh : ¬ ⌈(n : ℝ) * slope⌉ < ⌈((n : ℝ) + 1) * slope⌉ := fun ht => he (h.mpr ht)
    omega

theorem digits_bounds (n : ℕ) : 2 ≤ a097509 n ∧ a097509 n ≤ 3 := by
  unfold a097509
  split <;> omega

noncomputable def cut (j : ℕ) : ℕ := Nat.floor ((j : ℝ) * (3 + slope))
noncomputable def digit (j : ℕ) : ℤ := 2 + lower (j + 1) - lower j

theorem cut_eq (j : ℕ) : (cut j : ℤ) = 3 * (j : ℤ) + lower j := by
  unfold cut lower
  rw [Int.natCast_floor_eq_floor (by have := slope_bounds.1; positivity)]
  have he : (j : ℝ) * (3 + slope) = (↑(3 * (j : ℤ)) : ℝ) + (j : ℝ) * slope := by push_cast; ring
  rw [he, Int.floor_intCast_add]

theorem digit_bounds (j : ℕ) : 2 ≤ digit j ∧ digit j ≤ 3 := by
  have h := lower_step j
  unfold digit
  omega

theorem cut_gap (j : ℕ) : (cut (j + 1) : ℤ) = (cut j : ℤ) + digit j + 1 := by
  rw [cut_eq, cut_eq]
  unfold digit
  push_cast
  ring

theorem cut_zero : cut 0 = 0 := by simp [cut]

theorem cut_mono : StrictMono cut := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := cut_gap j
  have h' := (digit_bounds j).1
  omega

theorem cut_ge (j : ℕ) : j ≤ cut j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h : cut j < cut (j + 1) := cut_mono (Nat.lt_succ_self j)
    change j + 1 ≤ cut (j + 1)
    omega

theorem ceil_compl {r : ℝ} (hr : Irrational r) {n : ℕ} (hn : 0 < n) :
    ⌈(n : ℝ) * (1 - r)⌉ = (n : ℤ) + 1 - ⌈(n : ℝ) * r⌉ := by
  have hl := Int.le_ceil ((n : ℝ) * r)
  have hne := (hr.natCast_mul (Nat.ne_of_gt hn)).ne_int ⌈(n : ℝ) * r⌉
  have hh := (Int.ceil_eq_iff.mp (rfl : ⌈(n : ℝ) * r⌉ = ⌈(n : ℝ) * r⌉)).1
  apply Int.ceil_eq_iff.mpr
  push_cast
  constructor <;> linarith [lt_of_le_of_ne hl hne]

theorem beatty_compl {n : ℕ} (hn : 0 < n) :
    (¬ ∃ k : ℕ, 1 ≤ k ∧ Nat.floor ((k : ℝ) * Real.sqrt 2) = n) ↔
      ∃ j : ℕ, cut j = n := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs : Real.sqrt 2 * s = 1 := by
    dsimp [s]
    field_simp [ne_of_gt (show 0 < Real.sqrt 2 by linarith [sqrt_bounds.1])]
  have hs₀ : 0 < s := inv_pos.mpr (by linarith [sqrt_bounds.1])
  have hs₁ : s < 1 := by nlinarith [mul_pos (sub_pos.mpr sqrt_bounds.1) hs₀]
  have hcut : (3 + slope) * (1 - s) = 1 := by
    have hh := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have he := congrArg (fun x : ℝ => x * Real.sqrt 2) hs
    dsimp [slope]
    nlinarith [show Real.sqrt 2 ^ 2 * s = Real.sqrt 2 by linear_combination he]
  have hirr : Irrational s := irrational_sqrt_two.inv
  have hm := floor_mem hs₀ (show 0 < Real.sqrt 2 by linarith [sqrt_bounds.1]) hs n
  have hc := floor_mem (sub_pos.mpr hs₁) (show 0 < 3 + slope by linarith [slope_bounds.1]) hcut n
  have hstep := ceil_step hs₀ hs₁ n
  have hcomp := ceil_compl hirr hn
  have hcomp' := ceil_compl hirr (Nat.succ_pos n)
  push_cast at hcomp'
  have hex : (∃ k : ℕ, 1 ≤ k ∧ Nat.floor ((k : ℝ) * Real.sqrt 2) = n) ↔
      (∃ k : ℕ, Nat.floor ((k : ℝ) * Real.sqrt 2) = n) := by
    constructor
    · rintro ⟨k, _, hk⟩
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_, hk⟩
      by_contra! hh
      have hk₀ : k = 0 := by omega
      simp [hk₀] at hk
      omega
  rw [hex, hm]
  unfold cut
  rw [hc, hcomp, hcomp']
  omega

-- The fractions b/a and d/c bracket the slope and have determinant one.
structure Bracket where
  a : ℕ
  b : ℤ
  c : ℕ
  d : ℤ

def advance (v : Bracket) : Bracket :=
  ⟨v.a + 2 * v.c, v.b + 2 * v.d, 2 * v.a + 5 * v.c, 2 * v.b + 5 * v.d⟩

def brackets : ℕ → Bracket
  | 0 => ⟨1, 0, 2, 1⟩
  | n + 1 => advance (brackets n)

noncomputable def err (a : ℕ) (b : ℤ) : ℝ := (a : ℝ) * slope - (b : ℝ)

structure Good (v : Bracket) : Prop where
  apos : 0 < v.a
  cpos : 0 < v.c
  apar : v.a % 2 = 1
  cpar : v.c % 2 = 0
  det : (v.a : ℤ) * v.d - (v.c : ℤ) * v.b = 1
  elo : 0 < err v.a v.b
  ehi : err v.a v.b < 1
  eup : err v.c v.d = -slope * err v.a v.b

theorem advance_err (v : Bracket) (hv : Good v) :
    err (advance v).a (advance v).b = slope ^ 2 * err v.a v.b := by
  have he : err (advance v).a (advance v).b = err v.a v.b + 2 * err v.c v.d := by
    simp [advance, err]
    ring
  rw [he, hv.eup]
  linear_combination -(err v.a v.b) * slope_poly

theorem good_bracket (n : ℕ) : Good (brackets n) := by
  induction n with
  | zero =>
    change Good ⟨1, 0, 2, 1⟩
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
    · simpa [err] using slope_bounds.1
    · simpa [err] using (show slope < 1 by linarith [slope_bounds.2])
    · simp [err]
      nlinarith [slope_poly]
  | succ n ih =>
    let v := brackets n
    change Good (advance v)
    have h := advance_err v ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : 0 < v.a := ih.apos
      change 0 < v.a + 2 * v.c
      omega
    · have : 0 < v.c := ih.cpos
      change 0 < 2 * v.a + 5 * v.c
      omega
    · have : v.a % 2 = 1 := ih.apar
      change (v.a + 2 * v.c) % 2 = 1
      omega
    · have : v.c % 2 = 0 := ih.cpar
      change (2 * v.a + 5 * v.c) % 2 = 0
      omega
    · simp only [advance]
      push_cast
      linear_combination ih.det
    · rw [h]
      exact mul_pos (sq_pos_of_pos slope_bounds.1) ih.elo
    · rw [h]
      have hsq : slope ^ 2 < 1 := by linarith [slope_poly, slope_bounds.1]
      nlinarith [mul_pos (sub_pos.mpr hsq) ih.elo, ih.ehi]
    · have he : err (advance v).c (advance v).d =
          2 * err (advance v).a (advance v).b + err v.c v.d := by
        simp [advance, err]
        ring
      rw [he, h, ih.eup]
      linear_combination (slope * err v.a v.b) * slope_poly

theorem err_eq_frac {a : ℕ} {b : ℤ} (h₀ : 0 ≤ err a b) (h₁ : err a b < 1) :
    err a b = frac a := by
  have hb : lower a = b := by
    unfold lower
    apply Int.floor_eq_iff.mpr
    unfold err at h₀ h₁
    constructor <;> linarith
  simp [frac, err, hb]

theorem basis_bound {a c n : ℕ} {b d m : ℤ}
    (hd : (a : ℤ) * d - (c : ℤ) * b = 1)
    (hel : 0 < err a b) (heu : err c d < 0)
    (hn : 0 < n) (hn' : n < a + c) (he : 0 < err n m) :
    err a b ≤ err n m := by
  -- Express the candidate in the integer basis given by the two fractions.
  let x : ℤ := (n : ℤ) * d - (c : ℤ) * m
  let y : ℤ := (a : ℤ) * m - (n : ℤ) * b
  have hnx : (a : ℤ) * x + (c : ℤ) * y = n := by
    dsimp [x, y]
    linear_combination (n : ℤ) * hd
  have hmx : b * x + d * y = m := by
    dsimp [x, y]
    linear_combination m * hd
  have hnr : (a : ℝ) * (x : ℝ) + (c : ℝ) * (y : ℝ) = n := by exact_mod_cast hnx
  have hmr : (b : ℝ) * (x : ℝ) + (d : ℝ) * (y : ℝ) = (m : ℝ) := by exact_mod_cast hmx
  have heq : (x : ℝ) * err a b + (y : ℝ) * err c d = err n m := by
    unfold err
    linear_combination slope * hnr - hmr
  have hx : 1 ≤ x := by
    by_contra! hx
    have hx₀ : (x : ℝ) ≤ 0 := by exact_mod_cast (show x ≤ 0 by omega)
    have hy : y < 0 := by
      by_contra! hy
      have hy₀ : 0 ≤ (y : ℝ) := by exact_mod_cast hy
      linarith [mul_nonpos_of_nonpos_of_nonneg hx₀ hel.le,
        mul_nonpos_of_nonneg_of_nonpos hy₀ heu.le]
    have hy₀ : (y : ℝ) ≤ 0 := by exact_mod_cast hy.le
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) hx₀,
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg c) hy₀]
  have hy : y ≤ 0 := by
    by_contra! hy
    have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have hy₁ : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
    have hn₁ : (n : ℝ) < (a : ℝ) + (c : ℝ) := by exact_mod_cast hn'
    linarith [mul_le_mul_of_nonneg_left hx₁ (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
      mul_le_mul_of_nonneg_left hy₁ (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy₀ : (y : ℝ) ≤ 0 := by exact_mod_cast hy
  linarith [mul_le_mul_of_nonneg_right hx₁ hel.le, mul_nonneg_of_nonpos_of_nonpos hy₀ heu.le]

theorem even_has_earlier_aux (j n : ℕ) (hn : 0 < n) (hp : n % 2 = 0)
    (hlt : n < (brackets j).a) :
    ∃ i : ℕ, 0 < i ∧ i < n ∧ frac i ≤ frac n := by
  induction j with
  | zero =>
    change n < 1 at hlt
    omega
  | succ j ih =>
    let v := brackets j
    have hv : Good v := good_bracket j
    change n < v.a + 2 * v.c at hlt
    by_cases h : n < v.a
    · exact ih h
    have ha := hv.apar
    have hc := hv.cpar
    have hl : v.a < n := by omega
    have hu : err v.c v.d < 0 := by
      rw [hv.eup]
      nlinarith [mul_pos slope_bounds.1 hv.elo]
    by_cases hnc : n < v.a + v.c
    · refine ⟨v.a, hv.apos, hl, ?_⟩
      rw [← err_eq_frac hv.elo.le hv.ehi]
      exact basis_bound hv.det hv.elo hu hn hnc (frac_pos hn)
    · have hlt' : v.a + v.c < n := by omega
      have he : err (v.a + v.c) (v.b + v.d) = err v.a v.b + err v.c v.d := by
        unfold err
        push_cast
        ring
      have he₀ : 0 < err (v.a + v.c) (v.b + v.d) := by
        rw [he, hv.eup]
        nlinarith [mul_pos (show 0 < 1 - slope by linarith [slope_bounds.2]) hv.elo]
      have he₁ : err (v.a + v.c) (v.b + v.d) < 1 := by linarith [hv.ehi]
      have hd : ((v.a + v.c : ℕ) : ℤ) * v.d - (v.c : ℤ) * (v.b + v.d) = 1 := by
        push_cast
        linear_combination hv.det
      refine ⟨v.a + v.c, by omega, hlt', ?_⟩
      rw [← err_eq_frac he₀.le he₁]
      exact basis_bound hd he₀ hu hn (by omega) (frac_pos hn)

theorem brackets_ge (j : ℕ) : j + 1 ≤ (brackets j).a := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h := (good_bracket j).cpos
    change j + 1 + 1 ≤ (brackets j).a + 2 * (brackets j).c
    omega

theorem first_odd {n : ℕ} {t : ℝ} (hn : 0 < n) (he : frac n ≤ t)
    (hmin : ∀ i : ℕ, 0 < i → i < n → t < frac i) :
    n % 2 = 1 := by
  by_contra! hp
  have hj := brackets_ge n
  obtain ⟨i, hi, hin, hf⟩ := even_has_earlier_aux n n hn (by omega) (by omega)
  linarith [hmin i hi hin]

theorem frac_bracket (j : ℕ) : frac (brackets j).a = slope * (slope ^ 2) ^ j := by
  induction j with
  | zero =>
    have h := good_bracket 0
    rw [← err_eq_frac h.elo.le h.ehi]
    simp [brackets, err]
  | succ j ih =>
    have h := good_bracket (j + 1)
    have h' := good_bracket j
    rw [← err_eq_frac h.elo.le h.ehi]
    change err (advance (brackets j)).a (advance (brackets j)).b = _
    rw [advance_err _ h', err_eq_frac h'.elo.le h'.ehi, ih, pow_succ]
    ring

theorem frac_bracket_limit :
    Tendsto (fun j => frac (brackets j).a) atTop (𝓝 0) := by
  simp only [frac_bracket]
  have hsq : slope ^ 2 < 1 := by linarith [slope_poly, slope_bounds.1]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg slope) hsq).const_mul slope

theorem inv_bounds {x : ℝ} (hx : 2 ≤ x) : 0 < x⁻¹ ∧ x⁻¹ ≤ 1 / 2 := by
  constructor
  · exact inv_pos.mpr (by linarith)
  · simpa using inv_anti₀ (show (0 : ℝ) < 2 by norm_num) hx

theorem inv_contract {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    |x⁻¹ - y⁻¹| ≤ (1 / 4) * |x - y| := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hxy : 0 < x * y := mul_pos hx' hy'
  have hfour : 4 ≤ x * y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have he : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by
    field_simp [hx'.ne', hy'.ne']
  rw [he, abs_div, abs_of_pos hxy, abs_sub_comm y x, div_le_iff₀ hxy]
  have hb := mul_le_mul_of_nonneg_right hfour (show 0 ≤ (1 / 4 : ℝ) * |x - y| by positivity)
  linarith

theorem prefix_bounds (n k : ℕ) :
    2 ≤ cfPrefix a097509 k n ∧ cfPrefix a097509 k n ≤ 4 := by
  induction n generalizing k with
  | zero =>
    rw [cfPrefix]
    have h₀ : (2 : ℝ) ≤ a097509 k := by exact_mod_cast (digits_bounds k).1
    have h₁ : (a097509 k : ℝ) ≤ 3 := by exact_mod_cast (digits_bounds k).2
    constructor <;> linarith
  | succ n ih =>
    rw [cfPrefix]
    have h := inv_bounds (ih (k + 1)).1
    have h₀ : (2 : ℝ) ≤ a097509 k := by exact_mod_cast (digits_bounds k).1
    have h₁ : (a097509 k : ℝ) ≤ 3 := by exact_mod_cast (digits_bounds k).2
    constructor <;> linarith [h.1, h.2]

theorem prefix_dist (n k : ℕ) :
    |cfPrefix a097509 k n - cfPrefix a097509 k (n + 1)| ≤ 2 * (1 / 4 : ℝ) ^ n := by
  induction n generalizing k with
  | zero =>
    have h₀ := prefix_bounds 0 k
    have h₁ := prefix_bounds 1 k
    simp only [pow_zero, mul_one, abs_le]
    constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2]
  | succ n ih =>
    change |(a097509 k : ℝ) + (cfPrefix a097509 (k + 1) n)⁻¹ -
      ((a097509 k : ℝ) + (cfPrefix a097509 (k + 1) (n + 1))⁻¹)| ≤ _
    rw [add_sub_add_left_eq_sub]
    calc
      _ ≤ (1 / 4) * |cfPrefix a097509 (k + 1) n - cfPrefix a097509 (k + 1) (n + 1)| :=
        inv_contract (prefix_bounds n (k + 1)).1 (prefix_bounds (n + 1) (k + 1)).1
      _ ≤ (1 / 4) * (2 * (1 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (ih (k + 1)) (by norm_num)
      _ = 2 * (1 / 4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

theorem exists_tails : ∃ C : ℕ → ℝ,
    (∀ k, Tendsto (cfPrefix a097509 k) atTop (𝓝 (C k))) ∧
    (∀ k, 2 ≤ C k ∧ C k ≤ 4) ∧
    (∀ k, C k = (a097509 k : ℝ) + (C (k + 1))⁻¹) := by
  classical
  have he (k : ℕ) : ∃ c : ℝ, Tendsto (cfPrefix a097509 k) atTop (𝓝 c) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_geometric (1 / 4 : ℝ) 2 (by norm_num)
    intro n
    simpa only [Real.dist_eq] using prefix_dist n k
  choose C hC using he
  have hB (k : ℕ) : 2 ≤ C k ∧ C k ≤ 4 :=
    ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (hC k) (fun n => (prefix_bounds n k).1),
      le_of_tendsto_of_tendsto' (hC k) tendsto_const_nhds (fun n => (prefix_bounds n k).2)⟩
  refine ⟨C, hC, hB, fun k => ?_⟩
  have hleft : Tendsto (fun n => cfPrefix a097509 k (n + 1)) atTop (𝓝 (C k)) :=
    (hC k).comp (tendsto_add_atTop_nat 1)
  have hne : C (k + 1) ≠ 0 := by linarith [(hB (k + 1)).1]
  have hright := ((hC (k + 1)).inv₀ hne).const_add (a097509 k : ℝ)
  exact tendsto_nhds_unique hleft (by simpa only [cfPrefix] using hright)

theorem agree_order (u v : ℕ → ℝ) (N : ℕ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hs : ∀ i < N, u i - (u (i + 1))⁻¹ = v i - (v (i + 1))⁻¹)
    (he : if N % 2 = 0 then u N ≤ v N else v N ≤ u N) : u 0 ≤ v 0 := by
  induction N generalizing u v with
  | zero => simpa using he
  | succ N ih =>
    have hn : v 1 ≤ u 1 := by
      apply ih (fun i => v (i + 1)) (fun i => u (i + 1)) (fun i => hv _) (fun i => hu _)
      · intro i hi
        exact (hs (i + 1) (by omega)).symm
      · change (if (N + 1) % 2 = 0 then u (N + 1) ≤ v (N + 1) else v (N + 1) ≤ u (N + 1)) at he
        by_cases hp : N % 2 = 0
        · rw [if_neg (show (N + 1) % 2 ≠ 0 by omega)] at he
          simpa only [if_pos hp] using he
        · rw [if_pos (show (N + 1) % 2 = 0 by omega)] at he
          simpa only [if_neg hp] using he
    linarith [(inv_le_inv₀ (hu 1) (hv 1)).2 hn, hs 0 (Nat.succ_pos N)]

theorem agree_dist (u v : ℕ → ℝ) (N : ℕ)
    (hu : ∀ i, 2 ≤ u i ∧ u i ≤ 4) (hv : ∀ i, 2 ≤ v i ∧ v i ≤ 4)
    (hs : ∀ i < N, u i - (u (i + 1))⁻¹ = v i - (v (i + 1))⁻¹) :
    |u 0 - v 0| ≤ 2 * (1 / 4 : ℝ) ^ N := by
  induction N generalizing u v with
  | zero =>
    simp only [pow_zero, mul_one, abs_le]
    constructor <;> linarith [(hu 0).1, (hu 0).2, (hv 0).1, (hv 0).2]
  | succ N ih =>
    have hd : |u 1 - v 1| ≤ 2 * (1 / 4 : ℝ) ^ N := by
      apply ih (fun i => u (i + 1)) (fun i => v (i + 1)) (fun i => hu _) (fun i => hv _)
      intro i hi
      exact hs (i + 1) (by omega)
    rw [show u 0 - v 0 = (u 1)⁻¹ - (v 1)⁻¹ by linarith [hs 0 (Nat.succ_pos N)]]
    calc
      _ ≤ (1 / 4) * |u 1 - v 1| := inv_contract (hu 1).1 (hv 1).1
      _ ≤ (1 / 4) * (2 * (1 / 4 : ℝ) ^ N) := mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = 2 * (1 / 4 : ℝ) ^ (N + 1) := by rw [pow_succ]; ring

noncomputable def peak : ℕ → ℝ
  | 0 => 3
  | j + 1 => (digit (j + 1) : ℝ) + (peak j)⁻¹

theorem peak_bounds (j : ℕ) : 2 ≤ peak j ∧ peak j ≤ 4 := by
  induction j with
  | zero => norm_num [peak]
  | succ j ih =>
    rw [peak]
    have h := inv_bounds ih.1
    have h₀ : (2 : ℝ) ≤ digit (j + 1) := by exact_mod_cast (digit_bounds (j + 1)).1
    have h₁ : (digit (j + 1) : ℝ) ≤ 3 := by exact_mod_cast (digit_bounds (j + 1)).2
    constructor <;> linarith [h.1, h.2]

theorem digit_at_zero : digit 0 = 2 := by
  have hl : lower 1 = 0 := by
    unfold lower
    apply Int.floor_eq_iff.mpr
    norm_num
    constructor <;> linarith [slope_bounds.1, slope_bounds.2]
  simp [digit, lower, show ⌊slope⌋ = 0 by simpa [lower] using hl]

theorem seq_run (j k : ℕ) (hk : cut j + k < cut (j + 1)) :
    seq (cut j + k) = seq (cut j) + (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < cut j + (k + 1) := by omega
    have hmem : ∃ a : ℕ, 1 ≤ a ∧ Nat.floor ((a : ℝ) * Real.sqrt 2) = cut j + (k + 1) := by
      by_contra h
      obtain ⟨b, hb⟩ := (beatty_compl hpos).1 h
      by_cases hj : b ≤ j
      · have hb' := cut_mono.monotone hj
        omega
      · have hb' : cut (j + 1) ≤ cut b := cut_mono.monotone (by omega)
        omega
    change seq ((cut j + k) + 1) = _
    have hmem' : ∃ a : ℕ, 1 ≤ a ∧ Nat.floor ((a : ℝ) * Real.sqrt 2) = cut j + k + 1 := by
      simpa only [Nat.add_assoc] using hmem
    rw [seq, if_pos hmem', ih (by omega)]
    push_cast
    ring

noncomputable def endpoint (j : ℕ) : ℕ := cut (j + 1) - 1

theorem endpoint_add (j : ℕ) : endpoint j + 1 = cut (j + 1) := by
  unfold endpoint
  have h := cut_ge (j + 1)
  omega

theorem seq_endpoint (j : ℕ) : seq (endpoint j) = seq (cut j) + (digit j : ℝ) := by
  let k := endpoint j - cut j
  have hh := endpoint_add j
  have hg := cut_gap j
  have hd := (digit_bounds j).1
  have hk : cut j + k = endpoint j := by dsimp [k]; omega
  have hk' : (k : ℤ) = digit j := by omega
  have hcast : (k : ℝ) = (digit j : ℝ) := by exact_mod_cast hk'
  have he := seq_run j k (by omega)
  rwa [hk, hcast] at he

theorem seq_cut_inv (j : ℕ) : seq (cut (j + 1)) = (seq (endpoint j))⁻¹ := by
  have hpos : 0 < cut (j + 1) := by have := cut_ge (j + 1); omega
  have hn := (beatty_compl hpos).2 ⟨j + 1, rfl⟩
  rw [← endpoint_add j] at hn ⊢
  rw [seq, if_neg hn]

theorem peak_at (j : ℕ) : seq (endpoint j) = peak j := by
  induction j with
  | zero => rw [seq_endpoint, digit_at_zero, cut_zero, seq, peak]; norm_num
  | succ j ih =>
    rw [seq_endpoint, seq_cut_inv, ih, peak, add_comm]

theorem some_run (n : ℕ) : ∃ j, cut j ≤ n ∧ n < cut (j + 1) := by
  classical
  have h : ∃ j, n < cut (j + 1) := ⟨n, by have := cut_ge (n + 1); omega⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  cases he : Nat.find h with
  | zero => simp [cut_zero]
  | succ j =>
    by_contra! hh
    have hj : Nat.find h ≤ j := Nat.find_min' h hh
    omega

theorem seq_le_peak (n : ℕ) : ∃ j, seq n ≤ peak j := by
  obtain ⟨j, hj, hj'⟩ := some_run n
  let k := n - cut j
  have hk : cut j + k = n := by dsimp [k]; omega
  have hseq := seq_run j k (by omega)
  rw [hk] at hseq
  have he := endpoint_add j
  have hg := cut_gap j
  have hk' : (k : ℤ) ≤ digit j := by omega
  have hk'' : (k : ℝ) ≤ (digit j : ℝ) := by exact_mod_cast hk'
  refine ⟨j, ?_⟩
  rw [← peak_at j, seq_endpoint, hseq]
  linarith

theorem shifted_ceil (n : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    ⌈(n : ℝ) * slope - t⌉ = lower n + if t < frac n then 1 else 0 := by
  have hf₀ := (frac_bounds n).1
  have hf₁ := (frac_bounds n).2
  by_cases h : t < frac n
  · rw [if_pos h]
    apply Int.ceil_eq_iff.mpr
    push_cast
    unfold frac at *
    constructor <;> linarith
  · rw [if_neg h, add_zero]
    apply Int.ceil_eq_iff.mpr
    unfold frac at *
    constructor <;> linarith

theorem upper_formula (n : ℕ) : upper n = lower n + if 0 < frac n then 1 else 0 := by
  simpa only [upper, sub_zero] using shifted_ceil n (t := 0) le_rfl (by norm_num)

theorem same_ceil (n : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (h : n = 0 ∨ t < frac n) : ⌈(n : ℝ) * slope - t⌉ = upper n := by
  rw [shifted_ceil n ht₀ ht₁, upper_formula]
  rcases h with rfl | h
  · have h' : frac 0 = 0 := by simp [frac, lower]
    simp [h', not_lt.mpr ht₀]
  · simp [h, lt_of_le_of_lt ht₀ h]

theorem drop_ceil {n : ℕ} (hn : 0 < n) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (h : frac n ≤ t) : ⌈(n : ℝ) * slope - t⌉ = upper n - 1 := by
  rw [shifted_ceil n ht₀ ht₁, upper_formula]
  simp [not_lt.mpr h, frac_pos hn]

theorem reverse_ceil (J i : ℕ) (hi : i ≤ J) :
    ⌈(i : ℝ) * slope - frac J⌉ = lower J - lower (J - i) := by
  have hc : ((J - i : ℕ) : ℝ) = (J : ℝ) - i := Nat.cast_sub hi
  have hb₀ := (frac_bounds (J - i)).1
  have hb₁ := (frac_bounds (J - i)).2
  unfold frac at *
  rw [hc] at hb₀ hb₁
  apply Int.ceil_eq_iff.mpr
  push_cast
  constructor <;> linarith

theorem reverse_digit {j i : ℕ} (hi : i ≤ j) :
    digit (j - i) =
      2 + ⌈((i + 1 : ℕ) : ℝ) * slope - frac (j + 1)⌉ - ⌈(i : ℝ) * slope - frac (j + 1)⌉ := by
  rw [reverse_ceil (j + 1) (i + 1) (by omega), reverse_ceil (j + 1) i (by omega)]
  have he : j + 1 - (i + 1) = j - i := by omega
  have he' : j + 1 - i = j - i + 1 := by omega
  rw [he, he']
  unfold digit
  omega

theorem match_digit {j i : ℕ} (hi : i ≤ j)
    (h₀ : i = 0 ∨ frac (j + 1) < frac i) (h₁ : frac (j + 1) < frac (i + 1)) :
    digit (j - i) = (a097509 i : ℤ) := by
  have hb := frac_bounds (j + 1)
  rw [reverse_digit hi, digits_spec, same_ceil _ hb.1 hb.2 h₀,
    same_ceil _ hb.1 hb.2 (Or.inr h₁)]

theorem drop_digit {j i : ℕ} (hi : i ≤ j)
    (h₀ : i = 0 ∨ frac (j + 1) < frac i) (h₁ : frac (i + 1) ≤ frac (j + 1)) :
    digit (j - i) + 1 = (a097509 i : ℤ) := by
  have hb := frac_bounds (j + 1)
  rw [reverse_digit hi, digits_spec, same_ceil _ hb.1 hb.2 h₀,
    drop_ceil (n := i + 1) (Nat.succ_pos i) hb.1 hb.2 h₁]
  omega

theorem peak_step {j i : ℕ} (hi : i < j) :
    peak (j - i) = (digit (j - i) : ℝ) + (peak (j - (i + 1)))⁻¹ := by
  have he : j - i = j - (i + 1) + 1 := by omega
  rw [he, peak]

theorem peak_agrees {C : ℕ → ℝ} (hC : ∀ i, C i = (a097509 i : ℝ) + (C (i + 1))⁻¹)
    {j N : ℕ} (hN : N ≤ j) (hm : ∀ i < N, digit (j - i) = (a097509 i : ℤ)) :
    ∀ i < N, peak (j - i) - (peak (j - (i + 1)))⁻¹ = C i - (C (i + 1))⁻¹ := by
  intro i hi
  have he : (digit (j - i) : ℝ) = (a097509 i : ℝ) := by exact_mod_cast hm i hi
  rw [peak_step (by omega : i < j), hC i, he]
  ring

theorem peak_le {C : ℕ → ℝ} (hB : ∀ i, 2 ≤ C i ∧ C i ≤ 4)
    (hC : ∀ i, C i = (a097509 i : ℝ) + (C (i + 1))⁻¹) (j : ℕ) : peak j ≤ C 0 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ frac n ≤ frac (j + 1) :=
    ⟨j + 1, Nat.succ_pos j, le_rfl⟩
  let n := Nat.find hex
  have hn : 0 < n ∧ frac n ≤ frac (j + 1) := Nat.find_spec hex
  have hn' : n ≤ j + 1 := Nat.find_min' hex ⟨Nat.succ_pos j, le_rfl⟩
  have hmin (i : ℕ) (hi : 0 < i) (hi' : i < n) : frac (j + 1) < frac i := by
    by_contra! h
    have hh : n ≤ i := Nat.find_min' hex ⟨hi, h⟩
    omega
  let k := n - 1
  have hk : k + 1 = n := by dsimp [k]; omega
  have hkj : k ≤ j := by omega
  have hp := first_odd hn.1 hn.2 hmin
  have hpar : k % 2 = 0 := by omega
  have hless (i : ℕ) (hi : i < n) : i = 0 ∨ frac (j + 1) < frac i := by
    by_cases h : i = 0
    · exact Or.inl h
    · exact Or.inr (hmin i (by omega) hi)
  have hmatch (i : ℕ) (hi : i < k) : digit (j - i) = (a097509 i : ℤ) :=
    match_digit (by omega) (hless i (by omega)) (hmin (i + 1) (Nat.succ_pos i) (by omega))
  have hc : frac (k + 1) ≤ frac (j + 1) := by rw [hk]; exact hn.2
  have hd := drop_digit hkj (hless k (by omega)) hc
  have hdr : (digit (j - k) : ℝ) + 1 = (a097509 k : ℝ) := by exact_mod_cast hd
  have hCge : (a097509 k : ℝ) ≤ C k := by
    rw [hC k]
    linarith [(inv_bounds (hB (k + 1)).1).1]
  have htop : peak (j - k) ≤ C k := by
    by_cases h : k < j
    · rw [peak_step h]
      linarith [(inv_bounds (peak_bounds (j - (k + 1))).1).2]
    · have hzero : j - k = 0 := by omega
      rw [hzero, peak]
      rw [hzero, digit_at_zero] at hdr
      norm_num at hdr
      linarith
  simpa only [Nat.sub_zero] using
    agree_order (fun i => peak (j - i)) C k
      (fun i => by linarith [(peak_bounds (j - i)).1])
      (fun i => by linarith [(hB i).1]) (peak_agrees hC hkj hmatch)
      (by simpa only [if_pos hpar] using htop)

theorem eventually_frac_lt (N : ℕ) :
    ∀ᶠ j in atTop, ∀ i : ℕ, 0 < i → i ≤ N → frac (brackets j).a < frac i := by
  induction N with
  | zero =>
    exact Eventually.of_forall (fun _ _ hp he => by omega)
  | succ N ih =>
    have hh : ∀ᶠ j in atTop, frac (brackets j).a < frac (N + 1) :=
      (tendsto_order.1 frac_bracket_limit).2 _ (frac_pos (Nat.succ_pos N))
    filter_upwards [ih, hh] with j hj hj'
    intro i hi hin
    by_cases h : i ≤ N
    · exact hj i hi h
    · have he : i = N + 1 := by omega
      simpa only [he] using hj'

theorem peak_limit {C : ℕ → ℝ} (hB : ∀ i, 2 ≤ C i ∧ C i ≤ 4)
    (hC : ∀ i, C i = (a097509 i : ℝ) + (C (i + 1))⁻¹) :
    Tendsto (fun j => peak ((brackets j).a - 1)) atTop (𝓝 (C 0)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hpow : Tendsto (fun n : ℕ => 2 * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      (by norm_num)).const_mul 2
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hpow).2 ε hε)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_frac_lt N)
  refine ⟨max N M, fun j hj => ?_⟩
  let p := (brackets j).a - 1
  have hbr := brackets_ge j
  have hp : p + 1 = (brackets j).a := by dsimp [p]; omega
  have hNp : N ≤ p := by
    have hn : N ≤ j := (le_max_left N M).trans hj
    dsimp [p]
    omega
  have hsmall := hM j ((le_max_right N M).trans hj)
  have hm (i : ℕ) (hi : i < N) : digit (p - i) = (a097509 i : ℤ) := by
    apply match_digit (by omega)
    · by_cases hi₀ : i = 0
      · exact Or.inl hi₀
      · exact Or.inr (by rw [hp]; exact hsmall i (by omega) (by omega))
    · rw [hp]
      exact hsmall (i + 1) (Nat.succ_pos i) (by omega)
  have hd := agree_dist (fun i => peak (p - i)) C N (fun i => peak_bounds _) hB
    (peak_agrees hC hNp hm)
  rw [Real.dist_eq]
  exact (by simpa only [Nat.sub_zero] using hd : |peak p - C 0| ≤ 2 * (1 / 4 : ℝ) ^ N).trans_lt
    (hN N le_rfl)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a245219.main := by
  open OMA_Helpers in
  obtain ⟨C, hC, hB, hR⟩ := exists_tails
  refine ⟨C 0, ⟨?_, ?_⟩, hC 0⟩
  · rintro _ ⟨n, rfl⟩
    obtain ⟨j, hj⟩ := seq_le_peak n
    exact hj.trans (peak_le hB hR j)
  · intro y hy
    apply le_of_tendsto' (peak_limit hB hR)
    intro j
    rw [← peak_at]
    exact hy ⟨_, rfl⟩
