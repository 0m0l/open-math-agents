import OMAReductions.R_OeisA287616_conjecture_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

-- Step OeisA287616.conjecture.R1.H1.R1.H1.R1.H1
-- Credit: @pankajarm

namespace OeisA287616H1

open Polynomial Finset
open scoped NumberTheorySymbols

section PadicHelpers

private lemma padicInt_toZMod_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private lemma padicInt_isUnit_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra h
  have hmem : x ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod]; exact h
  exact hx (RingHom.mem_ker.mp hmem)

private lemma padicInt_norm_eq_one_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 :=
  PadicInt.isUnit_iff.mp (padicInt_isUnit_of_toZMod_ne_zero hx)

private lemma padicInt_norm_int_lt_one_of_dvd {p : ℕ} [Fact p.Prime] {k : ℤ}
    (hk : (p : ℤ) ∣ k) : ‖(k : ℤ_[p])‖ < 1 := by
  have h : ‖(k : ℤ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) :=
    (PadicInt.norm_int_le_pow_iff_dvd (p := p) (n := 1)).mpr (by simpa using hk)
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : (p : ℝ) ^ (-1 : ℤ) < 1 := by
    rw [zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ hp
  exact lt_of_le_of_lt h hlt

private lemma padicInt_norm_int_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] {k : ℤ}
    (hk : ¬ (p : ℤ) ∣ k) : ‖(k : ℤ_[p])‖ = 1 := by
  apply padicInt_norm_eq_one_of_toZMod_ne_zero
  intro h0
  have hd : (p : ℤ_[p]) ∣ (k : ℤ_[p]) := (padicInt_toZMod_eq_zero_iff_dvd _).mp h0
  have hle : ‖(k : ℤ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    rcases hd with ⟨y, hy⟩
    rw [hy, norm_mul, PadicInt.norm_p, zpow_neg_one]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)
  have hd2 : ((p : ℤ) ^ 1) ∣ k :=
    (PadicInt.norm_int_le_pow_iff_dvd (p := p) (n := 1)).mp (by simpa using hle)
  exact hk (by simpa using hd2)

private lemma square_lift_padicInt {p : ℕ} [Fact p.Prime] (a b r : ℤ_[p])
    (h : ‖a * r ^ 2 + b‖ < ‖2 * a * r‖ ^ 2) :
    ∃ x : ℤ_[p], a * x ^ 2 + b = 0 ∧ ‖x - r‖ < ‖2 * a * r‖ := by
  let f : Polynomial ℤ_[p] := C a * X ^ 2 + C b
  have ev (x : ℤ_[p]) : f.aeval x = a * x ^ 2 + b := by simp [f]
  have fder : f.derivative = C a * (C (2 : ℤ_[p]) * X) := by
    dsimp [f]
    rw [derivative_add, derivative_C_mul, derivative_X_pow, derivative_C, add_zero]
    norm_num
  have der : f.derivative.aeval r = 2 * a * r := by
    rw [fder]; simp; ring
  have hf : ‖f.aeval r‖ < ‖f.derivative.aeval r‖ ^ 2 := by
    rw [ev, der]; exact h
  obtain ⟨x, hx, hclose, _, _⟩ := hensels_lemma (F := f) (a := r) hf
  exact ⟨x, ev x ▸ hx, der ▸ hclose⟩

private lemma square_lift_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a b r : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hr : ¬ (p : ℤ) ∣ r) (hdiv : (p : ℤ) ∣ a * r ^ 2 + b) :
    ∃ x : ℤ_[p], (a : ℤ_[p]) * x ^ 2 + (b : ℤ_[p]) = 0 ∧ x ≠ 0 := by
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have : p ∣ 2 := Int.ofNat_dvd.mp h
    have hprime := (Fact.out : p.Prime)
    rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h2'
    · exact hprime.ne_one h1
    · exact hp2 h2'
  have hder_int : ¬ (p : ℤ) ∣ (2 * a * r) := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
    intro h
    rcases hp_int.dvd_or_dvd h with h2a | hr'
    · rcases hp_int.dvd_or_dvd h2a with h2' | ha'
      · exact h2 h2'
      · exact ha ha'
    · exact hr hr'
  have hder : ‖(2 : ℤ_[p]) * (a : ℤ_[p]) * (r : ℤ_[p])‖ = 1 := by
    have hc : (2 : ℤ_[p]) * (a : ℤ_[p]) * (r : ℤ_[p]) = ((2 * a * r : ℤ) : ℤ_[p]) := by
      push_cast; rfl
    rw [hc]
    exact padicInt_norm_int_eq_one_of_not_dvd hder_int
  have hres : ‖(a : ℤ_[p]) * (r : ℤ_[p]) ^ 2 + (b : ℤ_[p])‖ < 1 := by
    have hc : (a : ℤ_[p]) * (r : ℤ_[p]) ^ 2 + (b : ℤ_[p]) = ((a * r ^ 2 + b : ℤ) : ℤ_[p]) := by
      push_cast; rfl
    rw [hc]
    exact padicInt_norm_int_lt_one_of_dvd hdiv
  obtain ⟨x, hx, hclose⟩ := square_lift_padicInt (a : ℤ_[p]) (b : ℤ_[p]) (r : ℤ_[p])
    (by rw [hder, one_pow]; exact hres)
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, hder] at hclose
    have hr1 : ‖(r : ℤ_[p])‖ = 1 := padicInt_norm_int_eq_one_of_not_dvd hr
    linarith
  exact ⟨x, hx, hx0⟩

private lemma square_lift_two (a b : ℤ) (ha : ¬ (2 : ℤ) ∣ a) (h8 : (8 : ℤ) ∣ a + b) :
    ∃ x : ℤ_[2], (a : ℤ_[2]) * x ^ 2 + (b : ℤ_[2]) = 0 := by
  have hres : ‖(a : ℤ_[2]) * (1 : ℤ_[2]) ^ 2 + (b : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-3 : ℤ) := by
    have hc : (a : ℤ_[2]) * (1 : ℤ_[2]) ^ 2 + (b : ℤ_[2]) = ((a + b : ℤ) : ℤ_[2]) := by
      push_cast; ring
    rw [hc]
    exact (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := 3)).mpr (by simpa using h8)
  have hder : ‖(2 : ℤ_[2]) * (a : ℤ_[2]) * (1 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 2)
    rw [mul_one, norm_mul, h2, padicInt_norm_int_eq_one_of_not_dvd ha, mul_one]
  have hsmall : ‖(a : ℤ_[2]) * (1 : ℤ_[2]) ^ 2 + (b : ℤ_[2])‖ <
      ‖(2 : ℤ_[2]) * (a : ℤ_[2]) * (1 : ℤ_[2])‖ ^ 2 := by
    rw [hder]
    exact lt_of_le_of_lt hres (by norm_num)
  obtain ⟨x, hx, _⟩ := square_lift_padicInt (a : ℤ_[2]) (b : ℤ_[2]) (1 : ℤ_[2]) hsmall
  exact ⟨x, hx⟩

private lemma exists_zmod_sq_add_sq {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : ZMod p, a * x ^ 2 + b * y ^ 2 = c := by
  classical
  let S₁ : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => a * x ^ 2)
  let S₂ : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => c - b * y ^ 2)
  have hcard_sq : p < 2 * (Finset.univ.image (fun x : ZMod p => x ^ 2)).card := by
    let T := Finset.univ.image (fun x : ZMod p => x ^ 2)
    have hbound : ∀ t ∈ T, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = t)).card ≤ 2 := by
      intro t ht
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp ht
      have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = x₀ ^ 2) ⊆
          ({x₀, -x₀} : Finset (ZMod p)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hmul : (x - x₀) * (x + x₀) = 0 := by linear_combination hx.2
        rcases mul_eq_zero.mp hmul with h1 | h2
        · simp [sub_eq_zero.mp h1]
        · simp [eq_neg_of_add_eq_zero_left h2]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have h0 : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = (0 : ZMod p))).card = 1 := by
      have heq : Finset.univ.filter (fun x : ZMod p => x ^ 2 = (0 : ZMod p)) = {0} := by
        ext x; simp
      rw [heq, Finset.card_singleton]
    have h0mem : (0 : ZMod p) ∈ T := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have hsum : Fintype.card (ZMod p) =
        ∑ t ∈ T, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = t)).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_image (fun x : ZMod p => x ^ 2) Finset.univ]
    have hle : Fintype.card (ZMod p) ≤ 1 + 2 * (T.card - 1) := by
      rw [hsum, ← Finset.add_sum_erase _ _ h0mem, h0]
      have hrest : ∑ t ∈ T.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = t)).card ≤
          ∑ _t ∈ T.erase 0, 2 :=
        Finset.sum_le_sum fun t ht => hbound t (Finset.mem_of_mem_erase ht)
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0mem] at hrest
      omega
    rw [ZMod.card] at hle
    have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨0, h0mem⟩
    dsimp only [T] at hle hTpos
    omega
  have hS₁ : S₁.card = (Finset.univ.image (fun x : ZMod p => x ^ 2)).card := by
    have : S₁ = (Finset.univ.image (fun x : ZMod p => x ^ 2)).image (fun z => a * z) := by
      ext z; simp [S₁]
    rw [this, Finset.card_image_of_injective _ (mul_right_injective₀ ha)]
  have hS₂ : S₂.card = (Finset.univ.image (fun x : ZMod p => x ^ 2)).card := by
    have : S₂ = (Finset.univ.image (fun y : ZMod p => y ^ 2)).image (fun z => c - b * z) := by
      ext z; simp [S₂]
    rw [this, Finset.card_image_of_injective _
      (fun u v huv => mul_right_injective₀ hb (by linear_combination -huv))]
  have hnonempty : (S₁ ∩ S₂).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, ZMod.card, hS₁, hS₂] at hle
    omega
  obtain ⟨z, hz⟩ := hnonempty
  rw [Finset.mem_inter] at hz
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hz.1
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hz.2
  refine ⟨x, y, ?_⟩
  linear_combination hx - hy

private lemma padic_ternary_of_odd_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a b c : ℕ)
    (hpa : p ∣ a → ¬ p ∣ b ∧ ¬ p ∣ c ∧ IsSquare ((b * c : ℕ) : ZMod p))
    (hpb : p ∣ b → ¬ p ∣ a ∧ ¬ p ∣ c ∧ IsSquare ((a * c : ℕ) : ZMod p))
    (hpc : p ∣ c → ¬ p ∣ a ∧ ¬ p ∣ b ∧ IsSquare (-(a * b : ℤ) : ZMod p)) :
    ∃ x y z : ℚ_[p], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * y ^ 2 = (c : ℚ_[p]) * z ^ 2 := by
  by_cases ha : p ∣ a
  · obtain ⟨hb, hc, ⟨r, hr⟩⟩ := hpa ha
    have hdiv : (p : ℤ) ∣ (b : ℤ) * (c : ℤ) ^ 2 + (-(c : ℤ) * (r.val : ℤ) ^ 2) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      have hr' : (r.val : ZMod p) = r := ZMod.natCast_zmod_val r
      rw [hr', show r ^ 2 = r * r from sq r, ← hr]
      push_cast; ring
    have hnb : ¬ (p : ℤ) ∣ (b : ℤ) := fun h => hb (Int.ofNat_dvd.mp h)
    have hnc : ¬ (p : ℤ) ∣ (c : ℤ) := fun h => hc (Int.ofNat_dvd.mp h)
    obtain ⟨y, hy, hy0⟩ :=
      square_lift_odd hp2 (b : ℤ) (-(c : ℤ) * (r.val : ℤ) ^ 2) (c : ℤ) hnb hnc hdiv
    refine ⟨0, (y : ℚ_[p]), ((r.val : ℕ) : ℚ_[p]), Or.inr (Or.inl (fun h => hy0 (Subtype.ext h))), ?_⟩
    have hyQ : ((b : ℚ_[p]) * (y : ℚ_[p]) ^ 2 + (-(c : ℚ_[p]) * ((r.val : ℕ) : ℚ_[p]) ^ 2)) = 0 := by
      have hcoe := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hy
      push_cast at hcoe
      exact hcoe
    linear_combination hyQ
  by_cases hb : p ∣ b
  · obtain ⟨_, hc, ⟨r, hr⟩⟩ := hpb hb
    have hdiv : (p : ℤ) ∣ (a : ℤ) * (c : ℤ) ^ 2 + (-(c : ℤ) * (r.val : ℤ) ^ 2) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      have hr' : (r.val : ZMod p) = r := ZMod.natCast_zmod_val r
      rw [hr', show r ^ 2 = r * r from sq r, ← hr]
      push_cast; ring
    have hna : ¬ (p : ℤ) ∣ (a : ℤ) := fun h => ha (Int.ofNat_dvd.mp h)
    have hnc : ¬ (p : ℤ) ∣ (c : ℤ) := fun h => hc (Int.ofNat_dvd.mp h)
    obtain ⟨x, hx, hx0⟩ :=
      square_lift_odd hp2 (a : ℤ) (-(c : ℤ) * (r.val : ℤ) ^ 2) (c : ℤ) hna hnc hdiv
    refine ⟨(x : ℚ_[p]), 0, ((r.val : ℕ) : ℚ_[p]), Or.inl (fun h => hx0 (Subtype.ext h)), ?_⟩
    have hxQ : ((a : ℚ_[p]) * (x : ℚ_[p]) ^ 2 + (-(c : ℚ_[p]) * ((r.val : ℕ) : ℚ_[p]) ^ 2)) = 0 := by
      have hcoe := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hx
      push_cast at hcoe
      exact hcoe
    linear_combination hxQ
  by_cases hc : p ∣ c
  · obtain ⟨_, _, ⟨r, hr⟩⟩ := hpc hc
    have hr0 : ¬ (p : ℤ) ∣ (r.val : ℤ) := by
      intro h0
      have hz : ((r.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h0
      rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
      rw [hz, mul_zero] at hr
      have hz2 : ((a * b : ℕ) : ZMod p) = 0 := by
        have : (-(a * b : ℤ) : ZMod p) = 0 := hr
        push_cast at this ⊢
        linear_combination -this
      have hd : p ∣ a * b := (ZMod.natCast_eq_zero_iff (a * b) p).mp hz2
      rcases (Fact.out : p.Prime).dvd_mul.mp hd with h1 | h2
      · exact ha h1
      · exact hb h2
    have hdiv : (p : ℤ) ∣ (a : ℤ) * (r.val : ℤ) ^ 2 + (b : ℤ) * (a : ℤ) ^ 2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      have hr' : (r.val : ZMod p) = r := ZMod.natCast_zmod_val r
      rw [hr', show r ^ 2 = r * r from sq r, ← hr]
      push_cast; ring
    have hna : ¬ (p : ℤ) ∣ (a : ℤ) := fun h => ha (Int.ofNat_dvd.mp h)
    obtain ⟨x, hx, hx0⟩ :=
      square_lift_odd hp2 (a : ℤ) ((b : ℤ) * (a : ℤ) ^ 2) (r.val : ℤ) hna hr0 hdiv
    refine ⟨(x : ℚ_[p]), (a : ℚ_[p]), 0, Or.inl (fun h => hx0 (Subtype.ext h)), ?_⟩
    have hxQ : ((a : ℚ_[p]) * (x : ℚ_[p]) ^ 2 + (b : ℚ_[p]) * (a : ℚ_[p]) ^ 2) = 0 := by
      have hcoe := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hx
      push_cast at hcoe
      exact hcoe
    linear_combination hxQ
  have haZ : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a p).mp h)
  have hbZ : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff b p).mp h)
  obtain ⟨x₀, y₀, hxy⟩ := exists_zmod_sq_add_sq (a : ZMod p) (b : ZMod p) (c : ZMod p) haZ hbZ
  have hdiv : (p : ℤ) ∣
      (c : ℤ) * (1 : ℤ) ^ 2 + (-((a : ℤ) * (x₀.val : ℤ) ^ 2 + (b : ℤ) * (y₀.val : ℤ) ^ 2)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination -hxy
  have hnc : ¬ (p : ℤ) ∣ (c : ℤ) := fun h => hc (Int.ofNat_dvd.mp h)
  have hn1 : ¬ (p : ℤ) ∣ (1 : ℤ) := fun h => (Fact.out : p.Prime).not_dvd_one (Int.ofNat_dvd.mp h)
  obtain ⟨z, hz, hz0⟩ := square_lift_odd hp2 (c : ℤ)
    (-((a : ℤ) * (x₀.val : ℤ) ^ 2 + (b : ℤ) * (y₀.val : ℤ) ^ 2)) 1 hnc hn1 hdiv
  refine ⟨((x₀.val : ℕ) : ℚ_[p]), ((y₀.val : ℕ) : ℚ_[p]), (z : ℚ_[p]),
    Or.inr (Or.inr (fun h => hz0 (Subtype.ext h))), ?_⟩
  have hzQ : ((c : ℚ_[p]) * (z : ℚ_[p]) ^ 2 +
      (-((a : ℚ_[p]) * ((x₀.val : ℕ) : ℚ_[p]) ^ 2 + (b : ℚ_[p]) * ((y₀.val : ℕ) : ℚ_[p]) ^ 2))) = 0 := by
    have hcoe := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hz
    push_cast at hcoe
    exact hcoe
  linear_combination -hzQ

private lemma exists_primitive_padicInt {p : ℕ} [Fact p.Prime] {A B : ℕ}
    {x y z : ℚ_[p]} (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (heq : (A : ℚ_[p]) * x ^ 2 + (B : ℚ_[p]) * y ^ 2 = z ^ 2) :
    ∃ x' y' z' : ℤ_[p],
      (PadicInt.toZMod x' ≠ 0 ∨ PadicInt.toZMod y' ≠ 0 ∨ PadicInt.toZMod z' ≠ 0) ∧
      (A : ℤ_[p]) * x' ^ 2 + (B : ℤ_[p]) * y' ^ 2 = z' ^ 2 := by
  have hmk : ∀ t : ℚ_[p], t ≠ 0 → ‖x‖ ≤ ‖t‖ → ‖y‖ ≤ ‖t‖ → ‖z‖ ≤ ‖t‖ →
      (t = x ∨ t = y ∨ t = z) →
      ∃ x' y' z' : ℤ_[p],
        (PadicInt.toZMod x' ≠ 0 ∨ PadicInt.toZMod y' ≠ 0 ∨ PadicInt.toZMod z' ≠ 0) ∧
        (A : ℤ_[p]) * x' ^ 2 + (B : ℤ_[p]) * y' ^ 2 = z' ^ 2 := by
    intro t ht hx hy hz hwhich
    have hxt : ‖x / t‖ ≤ 1 := by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ht)).mpr hx
    have hyt : ‖y / t‖ ≤ 1 := by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ht)).mpr hy
    have hzt : ‖z / t‖ ≤ 1 := by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ht)).mpr hz
    let x' : ℤ_[p] := ⟨x / t, hxt⟩
    let y' : ℤ_[p] := ⟨y / t, hyt⟩
    let z' : ℤ_[p] := ⟨z / t, hzt⟩
    have heq' : (A : ℤ_[p]) * x' ^ 2 + (B : ℤ_[p]) * y' ^ 2 = z' ^ 2 := by
      apply Subtype.ext
      change (A : ℚ_[p]) * (x / t) ^ 2 + (B : ℚ_[p]) * (y / t) ^ 2 = (z / t) ^ 2
      field_simp [ht]
      exact heq
    have hone : (1 : ZMod p) ≠ 0 := one_ne_zero
    refine ⟨x', y', z', ?_, heq'⟩
    rcases hwhich with rfl | rfl | rfl
    · left
      have : x' = 1 := Subtype.ext (div_self ht)
      rw [this, map_one]; exact hone
    · right; left
      have : y' = 1 := Subtype.ext (div_self ht)
      rw [this, map_one]; exact hone
    · right; right
      have : z' = 1 := Subtype.ext (div_self ht)
      rw [this, map_one]; exact hone
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · rcases le_total ‖y‖ ‖z‖ with hyz | hzy
    · have hz0 : z ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hyz
        have hy0 : y = 0 := norm_le_zero_iff.mp hyz
        rw [hy0, norm_zero] at hxy
        have hx0 : x = 0 := norm_le_zero_iff.mp hxy
        rcases hne with h | h | h <;> contradiction
      exact hmk z hz0 (hxy.trans hyz) hyz le_rfl (Or.inr (Or.inr rfl))
    · have hy0 : y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hxy hzy
        have hx0 : x = 0 := norm_le_zero_iff.mp hxy
        have hz0 : z = 0 := norm_le_zero_iff.mp hzy
        rcases hne with h | h | h <;> contradiction
      exact hmk y hy0 hxy le_rfl hzy (Or.inr (Or.inl rfl))
  · rcases le_total ‖x‖ ‖z‖ with hxz | hzx
    · have hz0 : z ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hxz
        have hx0 : x = 0 := norm_le_zero_iff.mp hxz
        rw [hx0, norm_zero] at hyx
        have hy0 : y = 0 := norm_le_zero_iff.mp hyx
        rcases hne with h | h | h <;> contradiction
      exact hmk z hz0 hxz (hyx.trans hxz) le_rfl (Or.inr (Or.inr rfl))
    · have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hyx hzx
        have hy0 : y = 0 := norm_le_zero_iff.mp hyx
        have hz0 : z = 0 := norm_le_zero_iff.mp hzx
        rcases hne with h | h | h <;> contradiction
      exact hmk x hx0 le_rfl hyx hzx (Or.inl rfl)

end PadicHelpers

section SquarefreeAndLegendre

private lemma exists_sq_mul_squarefree :
    ∀ n : ℕ, 0 < n → ∃ s k : ℕ, 0 < s ∧ 0 < k ∧ Squarefree k ∧ n = s ^ 2 * k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsq : Squarefree n
    · exact ⟨1, n, Nat.one_pos, hn, hsq, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push_neg at hsq
      obtain ⟨p, hp, hdvd⟩ := hsq
      have hp2 : 2 ≤ p := hp.two_le
      obtain ⟨m, hm⟩ := hdvd
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · simp at hm; omega
        · exact h
      have hmlt : m < n := by
        have : 4 ≤ p * p := by nlinarith
        nlinarith
      obtain ⟨s, k, hs, hk, hksq, hmeq⟩ := ih m hmlt hmpos
      refine ⟨p * s, k, Nat.mul_pos hp.pos hs, hk, hksq, ?_⟩
      rw [hm, hmeq]; ring

private lemma sum_two_sq_of_squarefree_primes (A : ℕ) (hA : 0 < A) (hsq : Squarefree A)
    (hmod : ∀ p : ℕ, p.Prime → p ∣ A → p % 4 ≠ 3) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = A := by
  have hprod : ∏ p ∈ A.primeFactors, p = A := Nat.prod_primeFactors_of_squarefree hsq
  suffices ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 ≠ 3) →
      ∃ x y : ℕ, x ^ 2 + y ^ 2 = ∏ p ∈ S, p by
    obtain ⟨x, y, hxy⟩ := this A.primeFactors (fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp,
        hmod p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩)
    exact ⟨x, y, hxy.trans hprod⟩
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨1, 0, by simp⟩
  | insert p s hp ih =>
    intro hS
    rw [Finset.prod_insert hp]
    have hpS := hS p (Finset.mem_insert_self p s)
    let : Fact p.Prime := ⟨hpS.1⟩
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq hpS.2
    obtain ⟨x, y, hxy⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    obtain ⟨r, t, hrt⟩ := Nat.sq_add_sq_mul huv.symm hxy.symm
    exact ⟨r, t, hrt.symm⟩

private lemma exists_sq_mod_of_padic {A B : ℕ} (hA : 0 < A) (hsqA : Squarefree A)
    (hloc : ∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p],
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (A : ℚ_[p]) * x ^ 2 + (B : ℚ_[p]) * y ^ 2 = z ^ 2) :
    ∃ r : ℤ, |r| ≤ (A : ℤ) / 2 ∧ (A : ℤ) ∣ r ^ 2 - (B : ℤ) := by
  classical
  have hprime_mod : ∀ p ∈ A.primeFactors, ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - (B : ℤ) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpA : p ∣ A := Nat.dvd_of_mem_primeFactors hp
    let : Fact p.Prime := ⟨hpp⟩
    by_cases hpB : p ∣ B
    · exact ⟨0, by simpa using Int.ofNat_dvd.mpr hpB⟩
    obtain ⟨x, y, z, hne, heq⟩ := hloc p
    obtain ⟨x', y', z', hprim, heq'⟩ := exists_primitive_padicInt hne heq
    have hy0 : PadicInt.toZMod y' ≠ 0 := by
      intro hyz
      have hA0 : PadicInt.toZMod (A : ℤ_[p]) = 0 := by
        rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hpA
      have hz2 : (PadicInt.toZMod z') ^ 2 = 0 := by
        have := congrArg PadicInt.toZMod heq'
        simp only [map_add, map_mul, map_pow, hA0, hyz, zero_mul, mul_zero,
          zero_pow two_ne_zero, add_zero] at this
        exact this.symm
      have hzz : PadicInt.toZMod z' = 0 := sq_eq_zero_iff.mp hz2
      rcases (padicInt_toZMod_eq_zero_iff_dvd y').mp hyz with ⟨y₁, rfl⟩
      rcases (padicInt_toZMod_eq_zero_iff_dvd z').mp hzz with ⟨z₁, rfl⟩
      rcases hpA with ⟨A₁, hA₁⟩
      have hpne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
      have heq1 : (A₁ : ℤ_[p]) * x' ^ 2 + (B : ℤ_[p]) * (p : ℤ_[p]) * y₁ ^ 2 =
          (p : ℤ_[p]) * z₁ ^ 2 := by
        apply mul_left_cancel₀ hpne
        have hcast : (A : ℤ_[p]) = (p : ℤ_[p]) * (A₁ : ℤ_[p]) := by rw [hA₁, Nat.cast_mul]
        rw [hcast] at heq'
        linear_combination heq'
      have hA₁_ndvd : ¬ p ∣ A₁ := by
        intro h
        rcases h with ⟨k, rfl⟩
        exact hpp.not_isUnit (hsqA p ⟨k, by rw [hA₁]; ring⟩)
      have hx2 : (A₁ : ZMod p) * (PadicInt.toZMod x') ^ 2 = 0 := by
        have := congrArg PadicInt.toZMod heq1
        simp only [map_add, map_mul, map_pow, map_natCast, CharP.cast_eq_zero,
          mul_zero, zero_mul, add_zero] at this
        exact this
      have hA₁_ne : (A₁ : ZMod p) ≠ 0 := fun h => hA₁_ndvd ((ZMod.natCast_eq_zero_iff A₁ p).mp h)
      have hxz : PadicInt.toZMod x' = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hx2).resolve_left hA₁_ne)
      rcases hprim with h | h | h
      · exact h hxz
      · exact h hyz
      · exact h hzz
    have hmod : (B : ZMod p) * (PadicInt.toZMod y') ^ 2 = (PadicInt.toZMod z') ^ 2 := by
      have := congrArg PadicInt.toZMod heq'
      have hA0 : (A : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff A p).mpr hpA
      simp only [map_add, map_mul, map_pow, map_natCast, hA0, zero_mul, zero_add] at this
      exact this
    let w : ZMod p := PadicInt.toZMod z' * (PadicInt.toZMod y')⁻¹
    have hw2 : w ^ 2 = (B : ZMod p) := by
      dsimp [w]
      rw [mul_pow, inv_pow, ← hmod]
      field_simp [hy0]
    refine ⟨(w.val : ℤ), ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val, hw2, sub_self]
  choose r_of hr_of using hprime_mod
  let I : A.primeFactors → Ideal ℤ := fun p => Ideal.span {(p.1 : ℤ)}
  have hcop : Pairwise (Function.onFun IsCoprime I) := by
    intro p₁ p₂ hne
    have hp1 : p₁.1.Prime := Nat.prime_of_mem_primeFactors p₁.2
    have hp2 : p₂.1.Prime := Nat.prime_of_mem_primeFactors p₂.2
    have hne' : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
    have hnat : p₁.1.Coprime p₂.1 := (Nat.coprime_primes hp1 hp2).mpr hne'
    have hint : IsCoprime (p₁.1 : ℤ) (p₂.1 : ℤ) := Nat.isCoprime_iff_coprime.mpr hnat
    rcases hint with ⟨u, v, huv⟩
    rw [Function.onFun, Ideal.isCoprime_iff_exists]
    exact ⟨u * (p₁.1 : ℤ), Ideal.mul_mem_left _ u (Ideal.subset_span rfl),
      v * (p₂.1 : ℤ), Ideal.mul_mem_left _ v (Ideal.subset_span rfl), huv⟩
  obtain ⟨r₀, hr₀⟩ := Ideal.exists_forall_sub_mem_ideal hcop (fun p => r_of p.1 p.2)
  have hAdvd : (A : ℤ) ∣ r₀ ^ 2 - (B : ℤ) := by
    have hprod : (∏ p ∈ A.primeFactors, (p : ℤ)) = (A : ℤ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsqA]
    rw [← hprod]
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hpq
      exact Nat.isCoprime_iff_coprime.mpr
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
    · intro p hp
      have hsub : (p : ℤ) ∣ r₀ - r_of p hp := Ideal.mem_span_singleton.mp (hr₀ ⟨p, hp⟩)
      have hsqdiff : (p : ℤ) ∣ r₀ ^ 2 - (r_of p hp) ^ 2 := by
        have : r₀ ^ 2 - (r_of p hp) ^ 2 = (r₀ - r_of p hp) * (r₀ + r_of p hp) := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hsub _
      have := dvd_add hsqdiff (hr_of p hp)
      simpa using this
  let q : ℤ := r₀ % (A : ℤ)
  have hApos : (0 : ℤ) < (A : ℤ) := by exact_mod_cast hA
  have hq0 : 0 ≤ q := Int.emod_nonneg r₀ hApos.ne'
  have hqA : q < (A : ℤ) := Int.emod_lt_of_pos r₀ hApos
  let r : ℤ := if 2 * q ≤ (A : ℤ) then q else q - (A : ℤ)
  have hr_abs : |r| ≤ (A : ℤ) / 2 := by
    dsimp [r]
    split_ifs with h <;> rw [abs_le] <;> omega
  have hr_mod : (A : ℤ) ∣ r - r₀ := by
    have hq_mod : (A : ℤ) ∣ q - r₀ := by
      refine ⟨-(r₀ / (A : ℤ)), ?_⟩
      have := Int.mul_ediv_add_emod r₀ (A : ℤ)
      dsimp [q]
      linarith
    dsimp [r]
    split_ifs
    · exact hq_mod
    · have : q - (A : ℤ) - r₀ = (q - r₀) - (A : ℤ) := by ring
      rw [this]
      exact dvd_sub hq_mod dvd_rfl
  have hr_dvd : (A : ℤ) ∣ r ^ 2 - (B : ℤ) := by
    have hsqdiff : (A : ℤ) ∣ r ^ 2 - r₀ ^ 2 := by
      have : r ^ 2 - r₀ ^ 2 = (r - r₀) * (r + r₀) := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hr_mod _
    have := dvd_add hsqdiff hAdvd
    simpa using this
  exact ⟨r, hr_abs, hr_dvd⟩

private lemma legendre_two_vars :
    ∀ S : ℕ, ∀ A B : ℕ, A + B = S → 0 < A → 0 < B → Squarefree A → Squarefree B →
      (∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p],
        (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (A : ℚ_[p]) * x ^ 2 + (B : ℚ_[p]) * y ^ 2 = z ^ 2) →
      ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (A : ℚ) * x ^ 2 + (B : ℚ) * y ^ 2 = z ^ 2 := by
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro A B hS hA hB hsqA hsqB hloc
    by_cases hA1 : A = 1
    · subst hA1; exact ⟨1, 0, 1, Or.inl one_ne_zero, by norm_num⟩
    by_cases hB1 : B = 1
    · subst hB1; exact ⟨0, 1, 1, Or.inr (Or.inl one_ne_zero), by norm_num⟩
    suffices hge : ∀ A' B' : ℕ, A' + B' = S → 2 ≤ B' → B' ≤ A' → Squarefree A' → Squarefree B' →
        (∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p],
          (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (A' : ℚ_[p]) * x ^ 2 + (B' : ℚ_[p]) * y ^ 2 = z ^ 2) →
        ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (A' : ℚ) * x ^ 2 + (B' : ℚ) * y ^ 2 = z ^ 2 by
      rcases le_total B A with hBA | hAB
      · exact hge A B hS (by omega) hBA hsqA hsqB hloc
      · obtain ⟨x, y, z, hne, heq⟩ := hge B A (by omega) (by omega) hAB hsqB hsqA (fun p _ => by
          obtain ⟨x, y, z, hne, heq⟩ := hloc p
          exact ⟨y, x, z, by tauto, by linear_combination heq⟩)
        exact ⟨y, x, z, by tauto, by linear_combination heq⟩
    clear hA hB hA1 hB1 hsqA hsqB hloc hS A B
    intro A B hS hB2 hBA hsqA hsqB hloc
    by_cases hAB : A = B
    · subst hAB
      have hmod : ∀ p : ℕ, p.Prime → p ∣ A → p % 4 ≠ 3 := by
        intro p hp hpA h3
        let : Fact p.Prime := ⟨hp⟩
        obtain ⟨x, y, z, hne, heq⟩ := hloc p
        obtain ⟨x', y', z', hprim, heq'⟩ := exists_primitive_padicInt hne heq
        have hA0 : (A : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff A p).mpr hpA
        have hz2 : (PadicInt.toZMod z') ^ 2 = 0 := by
          have := congrArg PadicInt.toZMod heq'
          simp only [map_add, map_mul, map_pow, map_natCast, hA0, zero_mul, add_zero] at this
          exact this.symm
        have hzz : PadicInt.toZMod z' = 0 := sq_eq_zero_iff.mp hz2
        rcases (padicInt_toZMod_eq_zero_iff_dvd z').mp hzz with ⟨z₁, rfl⟩
        rcases hpA with ⟨A₁, hA₁⟩
        have hpne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have heq1 : (A₁ : ℤ_[p]) * (x' ^ 2 + y' ^ 2) = (p : ℤ_[p]) * z₁ ^ 2 := by
          apply mul_left_cancel₀ hpne
          have hcast : (A : ℤ_[p]) = (p : ℤ_[p]) * (A₁ : ℤ_[p]) := by rw [hA₁, Nat.cast_mul]
          rw [hcast] at heq'
          linear_combination heq'
        have hA₁_ndvd : ¬ p ∣ A₁ := by
          intro h
          rcases h with ⟨k, rfl⟩
          exact hp.not_isUnit (hsqA p ⟨k, by rw [hA₁]; ring⟩)
        have hsum0 : (PadicInt.toZMod x') ^ 2 + (PadicInt.toZMod y') ^ 2 = 0 := by
          have := congrArg PadicInt.toZMod heq1
          simp only [map_add, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_mul] at this
          have hA₁_ne : (A₁ : ZMod p) ≠ 0 := fun h => hA₁_ndvd ((ZMod.natCast_eq_zero_iff A₁ p).mp h)
          exact (mul_eq_zero.mp this).resolve_left hA₁_ne
        have hne_xy : PadicInt.toZMod x' ≠ 0 ∨ PadicInt.toZMod y' ≠ 0 := by
          rcases hprim with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd hzz h
        have hex_neg1 : ∃ w : ZMod p, w ^ 2 = -1 := by
          rcases hne_xy with hx0 | hy0
          · refine ⟨PadicInt.toZMod y' * (PadicInt.toZMod x')⁻¹, ?_⟩
            have h1 : (PadicInt.toZMod y') ^ 2 = -(PadicInt.toZMod x') ^ 2 := by
              linear_combination hsum0
            rw [mul_pow, inv_pow, h1, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hx0)]
          · refine ⟨PadicInt.toZMod x' * (PadicInt.toZMod y')⁻¹, ?_⟩
            have h1 : (PadicInt.toZMod x') ^ 2 = -(PadicInt.toZMod y') ^ 2 := by
              linear_combination hsum0
            rw [mul_pow, inv_pow, h1, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hy0)]
        rcases hex_neg1 with ⟨w, hw⟩
        exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨w, by simpa [sq] using hw.symm⟩) h3
      obtain ⟨x, y, hxy⟩ := sum_two_sq_of_squarefree_primes A (by omega) hsqA hmod
      refine ⟨(x : ℚ), (y : ℚ), (A : ℚ), Or.inr (Or.inr (Nat.cast_ne_zero.mpr (by omega))), ?_⟩
      have hxyQ : (x : ℚ) ^ 2 + (y : ℚ) ^ 2 = (A : ℚ) := by exact_mod_cast hxy
      linear_combination (A : ℚ) * hxyQ
    have hBltA : B < A := lt_of_le_of_ne hBA (Ne.symm hAB)
    obtain ⟨r, hr_abs, hr_dvd⟩ := exists_sq_mod_of_padic (by omega) hsqA hloc
    obtain ⟨A'Z, hA'Z⟩ := hr_dvd
    have hA'Z_pos : 0 < A'Z := by
      have hnot_neg : ¬ r ^ 2 < (B : ℤ) := by
        intro hlt
        have hpos : 0 < (B : ℤ) - r ^ 2 := by nlinarith [sq_nonneg r]
        have hltA : (B : ℤ) - r ^ 2 < (A : ℤ) := by
          have : (B : ℤ) < (A : ℤ) := by exact_mod_cast hBltA
          nlinarith [sq_nonneg r]
        have hdiv : (A : ℤ) ∣ (B : ℤ) - r ^ 2 := ⟨-A'Z, by linarith⟩
        have hle := Int.le_of_dvd hpos hdiv
        omega
      have hne_zero : r ^ 2 ≠ (B : ℤ) := by
        intro heq
        have hnat : r.natAbs * r.natAbs = B := by
          have h1 : (r.natAbs : ℤ) ^ 2 = (B : ℤ) := by rw [Int.natAbs_sq]; exact heq
          have h2 : r.natAbs ^ 2 = B := by exact_mod_cast h1
          simpa [sq] using h2
        have hu : IsUnit r.natAbs := hsqB r.natAbs ⟨1, by rw [mul_one, hnat]⟩
        rw [Nat.isUnit_iff] at hu
        rw [hu] at hnat
        omega
      have hgt : 0 < r ^ 2 - (B : ℤ) := by omega
      nlinarith
    let A' : ℕ := A'Z.toNat
    have hA'_eq : (A' : ℤ) = A'Z := Int.toNat_of_nonneg hA'Z_pos.le
    have hA'_pos : 0 < A' := by omega
    have hA'_lt : A' < A := by
      have hr2 : r ^ 2 ≤ ((A : ℤ) / 2) ^ 2 := by nlinarith [abs_le.mp hr_abs]
      have h4 : 4 * ((A : ℤ) / 2) ^ 2 ≤ (A : ℤ) ^ 2 := by
        have h1 : 2 * ((A : ℤ) / 2) ≤ (A : ℤ) := by omega
        have h2 : 0 ≤ (A : ℤ) / 2 := by omega
        nlinarith
      have hB2Z : (2 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB2
      have hmul : (A : ℤ) * (A' : ℤ) < (A : ℤ) * (A : ℤ) := by
        have hEq : (A : ℤ) * (A' : ℤ) = r ^ 2 - (B : ℤ) := by rw [hA'_eq, ← hA'Z]
        nlinarith
      have : (A' : ℤ) < (A : ℤ) := lt_of_mul_lt_mul_left hmul (by omega)
      exact_mod_cast this
    obtain ⟨s, A₁, hs, hA₁_pos, hsqA₁, hA'fact⟩ := exists_sq_mul_squarefree A' hA'_pos
    have hA₁_le : A₁ ≤ A' := by
      have : 1 ≤ s ^ 2 := by nlinarith
      nlinarith
    have hA₁_lt : A₁ < A := lt_of_le_of_lt hA₁_le hA'_lt
    have hrel : (A : ℤ) * ((s : ℤ) ^ 2 * (A₁ : ℤ)) = r ^ 2 - (B : ℤ) := by
      rw [hA'Z, ← hA'_eq, hA'fact]; push_cast; rfl
    have hloc₁ : ∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p],
        (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (A₁ : ℚ_[p]) * x ^ 2 + (B : ℚ_[p]) * y ^ 2 = z ^ 2 := by
      intro p _
      obtain ⟨x, y, z, hne, heq⟩ := hloc p
      have hsQ : (s : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
      have hAQ : (A : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hA₁Q : (A₁ : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hA₁_pos.ne'
      have hrelQ : (A : ℚ_[p]) * ((s : ℚ_[p]) ^ 2 * (A₁ : ℚ_[p])) = (r : ℚ_[p]) ^ 2 - (B : ℚ_[p]) := by
        exact_mod_cast hrel
      refine ⟨(A : ℚ_[p]) * x * (s : ℚ_[p]), (r : ℚ_[p]) * y - z,
        (B : ℚ_[p]) * y - (r : ℚ_[p]) * z, ?_, ?_⟩
      · by_contra hall
        push_neg at hall
        obtain ⟨hx1, hy1, hz1⟩ := hall
        have hx0 : x = 0 := by
          rcases mul_eq_zero.mp hx1 with hAx | hs0
          · exact (mul_eq_zero.mp hAx).resolve_left hAQ
          · exact absurd hs0 hsQ
        have hzeq : z = (r : ℚ_[p]) * y := by linear_combination -hy1
        have hyeq : ((r : ℚ_[p]) ^ 2 - (B : ℚ_[p])) * y = 0 := by
          rw [hzeq] at hz1
          linear_combination -hz1
        have hdiff_ne : (r : ℚ_[p]) ^ 2 - (B : ℚ_[p]) ≠ 0 := by
          rw [← hrelQ]
          exact mul_ne_zero hAQ (mul_ne_zero (pow_ne_zero 2 hsQ) hA₁Q)
        have hy0 : y = 0 := (mul_eq_zero.mp hyeq).resolve_left hdiff_ne
        have hz0 : z = 0 := by rw [hzeq, hy0, mul_zero]
        rcases hne with h | h | h <;> contradiction
      · linear_combination
          (A : ℚ_[p]) * ((s : ℚ_[p]) ^ 2 * (A₁ : ℚ_[p])) * heq -
          ((B : ℚ_[p]) * y ^ 2 - z ^ 2) * hrelQ
    obtain ⟨x₁, y₁, z₁, hne₁, heq₁⟩ :=
      ih (A₁ + B) (by omega) A₁ B rfl hA₁_pos (by omega) hsqA₁ hsqB hloc₁
    have hsQ : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    have hAQ : (A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hA₁Q : (A₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hA₁_pos.ne'
    have hrelQ : (A : ℚ) * ((s : ℚ) ^ 2 * (A₁ : ℚ)) = (r : ℚ) ^ 2 - (B : ℚ) := by
      exact_mod_cast hrel
    refine ⟨(s : ℚ) * (A₁ : ℚ) * x₁, (r : ℚ) * y₁ + z₁, (B : ℚ) * y₁ + (r : ℚ) * z₁, ?_, ?_⟩
    · by_contra hall
      push_neg at hall
      obtain ⟨hx0, hy0, hz0⟩ := hall
      have hx₁0 : x₁ = 0 := by
        rcases mul_eq_zero.mp hx0 with hsA | hx1
        · exact absurd hsA (mul_ne_zero hsQ hA₁Q)
        · exact hx1
      have hz₁eq : z₁ = -(r : ℚ) * y₁ := by linear_combination hy0
      have hy₁eq : ((r : ℚ) ^ 2 - (B : ℚ)) * y₁ = 0 := by
        rw [hz₁eq] at hz0
        linear_combination -hz0
      have hdiff_ne : (r : ℚ) ^ 2 - (B : ℚ) ≠ 0 := by
        rw [← hrelQ]
        exact mul_ne_zero hAQ (mul_ne_zero (pow_ne_zero 2 hsQ) hA₁Q)
      have hy₁0 : y₁ = 0 := (mul_eq_zero.mp hy₁eq).resolve_left hdiff_ne
      have hz₁0 : z₁ = 0 := by rw [hz₁eq, hy₁0, mul_zero]
      rcases hne₁ with h | h | h <;> contradiction
    · linear_combination
        (A : ℚ) * ((s : ℚ) ^ 2 * (A₁ : ℚ)) * heq₁ -
        ((B : ℚ) * y₁ ^ 2 - z₁ ^ 2) * hrelQ

private lemma legendre_abc {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hloc : ∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p],
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * y ^ 2 = (c : ℚ_[p]) * z ^ 2) :
    ∃ x y : ℚ, (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 = (c : ℚ) := by
  obtain ⟨s₁, A, hs₁, hA, hsqA, hfacA⟩ := exists_sq_mul_squarefree (a * c) (Nat.mul_pos ha hc)
  obtain ⟨s₂, B, hs₂, hB, hsqB, hfacB⟩ := exists_sq_mul_squarefree (b * c) (Nat.mul_pos hb hc)
  have hlocAB : ∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p],
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (A : ℚ_[p]) * x ^ 2 + (B : ℚ_[p]) * y ^ 2 = z ^ 2 := by
    intro p _
    obtain ⟨x, y, z, hne, heq⟩ := hloc p
    have hs₁p : (s₁ : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hs₁.ne'
    have hs₂p : (s₂ : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hs₂.ne'
    have hcp : (c : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    have hAp : (a : ℚ_[p]) * (c : ℚ_[p]) = (s₁ : ℚ_[p]) ^ 2 * (A : ℚ_[p]) := by exact_mod_cast hfacA
    have hBp : (b : ℚ_[p]) * (c : ℚ_[p]) = (s₂ : ℚ_[p]) ^ 2 * (B : ℚ_[p]) := by exact_mod_cast hfacB
    refine ⟨(s₁ : ℚ_[p]) * x, (s₂ : ℚ_[p]) * y, (c : ℚ_[p]) * z, ?_, ?_⟩
    · rcases hne with hx | hy | hz
      · exact Or.inl (mul_ne_zero hs₁p hx)
      · exact Or.inr (Or.inl (mul_ne_zero hs₂p hy))
      · exact Or.inr (Or.inr (mul_ne_zero hcp hz))
    · linear_combination (c : ℚ_[p]) * heq - x ^ 2 * hAp - y ^ 2 * hBp
  obtain ⟨X, Y, Z, hne, heq⟩ := legendre_two_vars (A + B) A B rfl hA hB hsqA hsqB hlocAB
  have hZ0 : Z ≠ 0 := by
    intro h0
    rw [h0] at heq
    have hAQ : (0 : ℚ) < (A : ℚ) := by exact_mod_cast hA
    have hBQ : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
    have hX2 : X ^ 2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y]
    have hY2 : Y ^ 2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y]
    have hX0 : X = 0 := sq_eq_zero_iff.mp hX2
    have hY0 : Y = 0 := sq_eq_zero_iff.mp hY2
    rcases hne with h | h | h <;> contradiction
  have hs₁Q : (s₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs₁.ne'
  have hs₂Q : (s₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs₂.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hAQ : (a : ℚ) * (c : ℚ) = (s₁ : ℚ) ^ 2 * (A : ℚ) := by exact_mod_cast hfacA
  have hBQ : (b : ℚ) * (c : ℚ) = (s₂ : ℚ) ^ 2 * (B : ℚ) := by exact_mod_cast hfacB
  refine ⟨(c : ℚ) * X / ((s₁ : ℚ) * Z), (c : ℚ) * Y / ((s₂ : ℚ) * Z), ?_⟩
  have hden : (s₁ : ℚ) ^ 2 * (s₂ : ℚ) ^ 2 * Z ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs₁Q) (pow_ne_zero 2 hs₂Q)) (pow_ne_zero 2 hZ0)
  have hnum :
      (a : ℚ) * ((c : ℚ) * X) ^ 2 * (s₂ : ℚ) ^ 2 + (b : ℚ) * ((c : ℚ) * Y) ^ 2 * (s₁ : ℚ) ^ 2 =
      (c : ℚ) * ((s₁ : ℚ) ^ 2 * (s₂ : ℚ) ^ 2 * Z ^ 2) := by
    linear_combination
      (c : ℚ) * (s₂ : ℚ) ^ 2 * X ^ 2 * hAQ +
      (c : ℚ) * (s₁ : ℚ) ^ 2 * Y ^ 2 * hBQ +
      (c : ℚ) * (s₁ : ℚ) ^ 2 * (s₂ : ℚ) ^ 2 * heq
  apply mul_right_cancel₀ hden
  calc
    ((a : ℚ) * ((c : ℚ) * X / ((s₁ : ℚ) * Z)) ^ 2 +
        (b : ℚ) * ((c : ℚ) * Y / ((s₂ : ℚ) * Z)) ^ 2) *
      ((s₁ : ℚ) ^ 2 * (s₂ : ℚ) ^ 2 * Z ^ 2)
      = (a : ℚ) * ((c : ℚ) * X) ^ 2 * (s₂ : ℚ) ^ 2 +
        (b : ℚ) * ((c : ℚ) * Y) ^ 2 * (s₁ : ℚ) ^ 2 := by
          field_simp [hs₁Q, hs₂Q, hZ0]
    _ = (c : ℚ) * ((s₁ : ℚ) ^ 2 * (s₂ : ℚ) ^ 2 * Z ^ 2) := hnum

end SquarefreeAndLegendre

section LocalFive

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma zmod5_three_sq_ne_one (a : ZMod 5) : 3 * a ^ 2 ≠ 1 := by
  intro h
  have hv := congrArg ZMod.val h
  simp only [sq, ZMod.val_mul, ZMod.val_one] at hv
  have h3 : (3 : ZMod 5).val = 3 := rfl
  rw [h3] at hv
  have ha := a.val_lt
  generalize a.val = x at ha hv
  interval_cases x <;> omega

private lemma zmod5_three_sq_ne_four (a : ZMod 5) : 3 * a ^ 2 ≠ 4 := by
  intro h
  have hv := congrArg ZMod.val h
  simp only [sq, ZMod.val_mul] at hv
  have h3 : (3 : ZMod 5).val = 3 := rfl
  have h4 : (4 : ZMod 5).val = 4 := rfl
  rw [h3, h4] at hv
  have ha := a.val_lt
  generalize a.val = x at ha hv
  interval_cases x <;> omega

private lemma zmod5_three_sq_eq_zero (a : ZMod 5) (h : 3 * a ^ 2 = 0) : a = 0 := by
  rw [← ZMod.val_eq_zero]
  have hv := congrArg ZMod.val h
  simp only [sq, ZMod.val_mul, ZMod.val_zero] at hv
  have h3 : (3 : ZMod 5).val = 3 := rfl
  rw [h3] at hv
  have ha := a.val_lt
  generalize a.val = x at ha hv ⊢
  interval_cases x <;> omega

private lemma zmod5_three_sq_add_sq_eq_zero (a b : ZMod 5) (h : 3 * a ^ 2 + b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  rw [← ZMod.val_eq_zero, ← ZMod.val_eq_zero]
  have hv := congrArg ZMod.val h
  simp only [sq, ZMod.val_add, ZMod.val_mul, ZMod.val_zero] at hv
  have h3 : (3 : ZMod 5).val = 3 := rfl
  rw [h3] at hv
  have ha := a.val_lt
  have hb := b.val_lt
  generalize a.val = x at ha hv ⊢
  generalize b.val = y at hb hv ⊢
  interval_cases x <;> interval_cases y <;> omega

private lemma padic_five_obstruction :
    ∀ k : ℕ, ∀ n : ℕ, 0 < n → Squarefree n →
      (∃ u v w : ℤ_[5], 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = (((5 ^ k : ℕ) ^ 2 * n : ℕ) : ℤ_[5])) →
      n % 5 ≠ 1 ∧ n % 5 ≠ 4 := by
  have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
  have h15 : (15 : ZMod 5) = 0 := by
    rw [show (15 : ZMod 5) = 3 * 5 by norm_num, h5, mul_zero]
  intro k
  induction k with
  | zero =>
    intro n _ _ ⟨u, v, w, heq⟩
    have hz := congrArg PadicInt.toZMod heq
    simp only [pow_zero, one_pow, one_mul, map_add, map_mul, map_pow, map_natCast, map_ofNat] at hz
    simp only [h15, h5, zero_mul, zero_add] at hz
    constructor
    · intro hmod
      have hn : (n : ZMod 5) = 1 := by
        rw [← Nat.mod_add_div n 5, hmod]; push_cast; rw [h5, zero_mul, add_zero]
      rw [hn] at hz
      exact zmod5_three_sq_ne_one (PadicInt.toZMod w) hz
    · intro hmod
      have hn : (n : ZMod 5) = 4 := by
        rw [← Nat.mod_add_div n 5, hmod]; push_cast; rw [h5, zero_mul, add_zero]
      rw [hn] at hz
      exact zmod5_three_sq_ne_four (PadicInt.toZMod w) hz
  | succ k ih =>
    intro n hn hsq ⟨u, v, w, heq⟩
    have hw0 : PadicInt.toZMod w = 0 := by
      have hz := congrArg PadicInt.toZMod heq
      have hr0 : PadicInt.toZMod ((((5 ^ (k + 1) : ℕ) ^ 2 * n : ℕ)) : ℤ_[5]) = 0 := by
        rw [map_natCast, ZMod.natCast_eq_zero_iff]
        exact ⟨5 ^ (2 * k + 1) * n, by ring⟩
      rw [hr0] at hz
      simp only [map_add, map_mul, map_pow, map_ofNat] at hz
      simp only [h15, h5, zero_mul, zero_add] at hz
      exact zmod5_three_sq_eq_zero (PadicInt.toZMod w) hz
    rcases (padicInt_toZMod_eq_zero_iff_dvd w).mp hw0 with ⟨w₁, rfl⟩
    have h5ne : (5 : ℤ_[5]) ≠ 0 := by norm_num
    have heq1 : 3 * u ^ 2 + v ^ 2 + 15 * w₁ ^ 2 = (((5 ^ (2 * k + 1) * n : ℕ)) : ℤ_[5]) := by
      apply mul_left_cancel₀ h5ne
      have hcast : ((((5 ^ (k + 1) : ℕ) ^ 2 * n : ℕ)) : ℤ_[5]) =
          5 * (((5 ^ (2 * k + 1) * n : ℕ)) : ℤ_[5]) := by push_cast; ring
      rw [hcast] at heq
      linear_combination heq
    have h1 : PadicInt.toZMod u = 0 ∧ PadicInt.toZMod v = 0 := by
      have hz := congrArg PadicInt.toZMod heq1
      have hr0 : PadicInt.toZMod (((5 ^ (2 * k + 1) * n : ℕ)) : ℤ_[5]) = 0 := by
        rw [map_natCast, ZMod.natCast_eq_zero_iff]
        exact ⟨5 ^ (2 * k) * n, by ring⟩
      rw [hr0] at hz
      simp only [map_add, map_mul, map_pow, map_ofNat] at hz
      simp only [h15, zero_mul, add_zero] at hz
      exact zmod5_three_sq_add_sq_eq_zero (PadicInt.toZMod u) (PadicInt.toZMod v) hz
    rcases (padicInt_toZMod_eq_zero_iff_dvd u).mp h1.1 with ⟨u₁, rfl⟩
    rcases (padicInt_toZMod_eq_zero_iff_dvd v).mp h1.2 with ⟨v₁, rfl⟩
    apply ih n hn hsq
    refine ⟨u₁, v₁, w₁, ?_⟩
    apply mul_left_cancel₀ h5ne
    have hcast : (((5 ^ (2 * k + 1) * n : ℕ)) : ℤ_[5]) =
        5 * ((((5 ^ k : ℕ) ^ 2 * n : ℕ)) : ℤ_[5]) := by push_cast; ring
    rw [hcast] at heq1
    linear_combination heq1

private lemma padic_five_of_sq_mul {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (hsq : Squarefree n)
    (h : ∃ u v w : ℤ_[5], 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = (((s ^ 2 * n : ℕ)) : ℤ_[5])) :
    n % 5 ≠ 1 ∧ n % 5 ≠ 4 := by
  let k := s.factorization 5
  let s' := s / 5 ^ k
  have hdvd : 5 ^ k ∣ s := Nat.ordProj_dvd s 5
  have hs_eq : 5 ^ k * s' = s := Nat.mul_div_cancel' hdvd
  have hs'_ndvd : ¬ 5 ∣ s' := by
    intro h5
    have hpow : 5 ^ (k + 1) ∣ s := by
      rcases h5 with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [← hs_eq, ht]; ring
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_five hs.ne').mp hpow
    omega
  have hs'_unit : IsUnit (s' : ℤ_[5]) := by
    apply padicInt_isUnit_of_toZMod_ne_zero
    rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact hs'_ndvd
  obtain ⟨u, v, w, heq⟩ := h
  obtain ⟨uinv, huinv⟩ := hs'_unit.exists_left_inv
  apply padic_five_obstruction k n hn hsq
  refine ⟨uinv * u, uinv * v, uinv * w, ?_⟩
  have hcast : (((s ^ 2 * n : ℕ)) : ℤ_[5]) =
      (s' : ℤ_[5]) ^ 2 * ((((5 ^ k : ℕ) ^ 2 * n : ℕ)) : ℤ_[5]) := by
    have : s ^ 2 * n = s' ^ 2 * ((5 ^ k) ^ 2 * n) := by rw [← hs_eq]; ring
    exact_mod_cast this
  rw [hcast] at heq
  calc 15 * (uinv * u) ^ 2 + 5 * (uinv * v) ^ 2 + 3 * (uinv * w) ^ 2
      = uinv ^ 2 * (15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2) := by ring
    _ = (uinv * (s' : ℤ_[5])) ^ 2 * ((((5 ^ k : ℕ) ^ 2 * n : ℕ)) : ℤ_[5]) := by rw [heq]; ring
    _ = ((((5 ^ k : ℕ) ^ 2 * n : ℕ)) : ℤ_[5]) := by rw [huinv, one_pow, one_mul]

end LocalFive

section MainAssembly

private lemma jacobi_mod_sign_odd (e n_odd q : ℕ) (he : e % 2 = 1) (hn : n_odd % 2 = 1)
    (hq : q % 2 = 1) (hq8 : q % 8 = n_odd % 8) :
    (if e % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) *
    (if n_odd % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) *
    (if e % 4 = 3 ∧ n_odd % 4 = 3 then (-1 : ℤ) else 1) *
    (if n_odd % 4 = 3 then (-1 : ℤ) else 1) = 1 := by
  have h4 : q % 4 = n_odd % 4 := by omega
  have he4 : e % 4 = 1 ∨ e % 4 = 3 := by omega
  have hn4 : n_odd % 4 = 1 ∨ n_odd % 4 = 3 := by omega
  rw [h4]
  rcases he4 with h1 | h1 <;> rcases hn4 with h2 | h2 <;> simp [h1, h2]

private lemma jacobi_mod_sign_even (e n_odd q : ℕ) (he : e % 2 = 1) (hn : n_odd % 2 = 1)
    (hq : q % 2 = 1) (hq8 : (q + e) % 8 = (2 * n_odd) % 8) :
    (if e % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) *
    (if n_odd % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) *
    (if e % 4 = 3 ∧ n_odd % 4 = 3 then (-1 : ℤ) else 1) *
    (if n_odd % 4 = 3 then (-1 : ℤ) else 1) =
    (if q % 8 = 1 ∨ q % 8 = 7 then (1 : ℤ) else -1) *
    (if e % 8 = 1 ∨ e % 8 = 7 then (1 : ℤ) else -1) := by
  have he8 : e % 8 = 1 ∨ e % 8 = 3 ∨ e % 8 = 5 ∨ e % 8 = 7 := by omega
  have hn8 : n_odd % 8 = 1 ∨ n_odd % 8 = 3 ∨ n_odd % 8 = 5 ∨ n_odd % 8 = 7 := by omega
  have hq8' : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  have h4 (x : ℕ) : x % 4 = (x % 8) % 4 := by omega
  have h8add : (q + e) % 8 = (q % 8 + e % 8) % 8 := by omega
  have h8mul : (2 * n_odd) % 8 = (2 * (n_odd % 8)) % 8 := by omega
  rw [h8add, h8mul] at hq8
  rw [h4 e, h4 n_odd, h4 q]
  rcases he8 with h1 | h1 | h1 | h1 <;>
  rcases hn8 with h2 | h2 | h2 | h2 <;>
  rcases hq8' with h3 | h3 | h3 | h3 <;>
  simp [h1, h2, h3] at hq8 ⊢

private lemma chi4_eq_ite (n : ℕ) (hn : n % 2 = 1) :
    ZMod.χ₄ n = if n % 4 = 3 then (-1 : ℤ) else 1 := by
  rcases Nat.odd_mod_four_iff.mp hn with h1 | h3
  · rw [ZMod.χ₄_nat_one_mod_four h1]; simp [h1]
  · rw [ZMod.χ₄_nat_three_mod_four h3]; simp [h3]

private lemma chi8_eq_ite (n : ℕ) (hn : n % 2 = 1) :
    ZMod.χ₈ n = if n % 8 = 1 ∨ n % 8 = 7 then (1 : ℤ) else -1 := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega)]

private lemma jacobi_two_three : J((2 : ℤ) | 3) = -1 := by
  rw [jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]; decide

private lemma jacobi_two_five : J((2 : ℤ) | 5) = -1 := by
  rw [jacobiSym.at_two (by decide : Odd 5), ZMod.χ₈_nat_eq_if_mod_eight]; decide

private lemma jacobi_four_five : J((4 : ℤ) | 5) = 1 := by
  rw [show (4 : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left, jacobi_two_five]; norm_num

private lemma jacobi_neg15_eq_one {q : ℕ} (hq_odd : Odd q)
    (hq15 : q % 15 = 1 ∨ q % 15 = 2) : J((-15 : ℤ) | q) = 1 := by
  have h1 : J((-15 : ℤ) | q) = J((-1 : ℤ) | q) * J((3 : ℤ) | q) * J((5 : ℤ) | q) := by
    have : (-15 : ℤ) = (-1 : ℤ) * 3 * 5 := by norm_num
    rw [this, jacobiSym.mul_left, jacobiSym.mul_left]
  rw [h1, jacobiSym.at_neg_one hq_odd,
    show J((3 : ℤ) | q) = J((3 : ℕ) | q) from rfl,
    show J((5 : ℤ) | q) = J((5 : ℕ) | q) from rfl,
    ← jacobiSym.quadratic_reciprocity_if (by decide) (Nat.odd_iff.mp hq_odd),
    ← jacobiSym.quadratic_reciprocity_if (by decide) (Nat.odd_iff.mp hq_odd)]
  have hq3 : J((q : ℤ) | 3) = J(((q % 15 : ℕ) : ℤ) | 3) := by
    rw [jacobiSym.mod_left, jacobiSym.mod_left]; congr 1; omega
  have hq5 : J((q : ℤ) | 5) = J(((q % 15 : ℕ) : ℤ) | 5) := by
    rw [jacobiSym.mod_left, jacobiSym.mod_left]; congr 1; omega
  rw [hq3, hq5, chi4_eq_ite q (Nat.odd_iff.mp hq_odd)]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hq_odd) with hq4 | hq4 <;>
  rcases hq15 with h | h <;>
  simp [h, hq4, jacobiSym.one_left, jacobi_two_three, jacobi_two_five]

private lemma eq1_rat_sol {d q : ℕ} (hq_prime : q.Prime) (hq_gt : 30 < q)
    (hd : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15)
    (hq15 : q % 15 = if d = 1 ∨ d = 15 then 2 else 1) :
    ∃ y z : ℚ, 5 * y ^ 2 + 3 * z ^ 2 = ((d * q : ℕ) : ℚ) := by
  let : Fact q.Prime := ⟨hq_prime⟩
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  have hq15' : q % 15 = 1 ∨ q % 15 = 2 := by
    rw [hq15]; split_ifs <;> simp
  have hj_neg15 : J((-15 : ℤ) | q) = 1 := jacobi_neg15_eq_one hq_odd hq15'
  have hq_ndvd_3 : ¬ q ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hq_ndvd_5 : ¬ q ∣ 5 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hq_ndvd_15 : ¬ q ∣ 15 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hsq_neg15 : IsSquare ((-15 : ℤ) : ZMod q) := by
    have hleg : legendreSym q (-15 : ℤ) = 1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym]; exact hj_neg15
    have hne0 : ((-15 : ℤ) : ZMod q) ≠ 0 := by
      intro h0
      have : (q : ℤ) ∣ (-15 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
      exact hq_ndvd_15 (Int.ofNat_dvd.mp (dvd_neg.mp this))
    exact (legendreSym.eq_one_iff q hne0).mp hleg
  by_cases hd15 : d = 1 ∨ d = 15
  · have hq15_2 : q % 15 = 2 := by rwa [if_pos hd15] at hq15
    have hloc1 : ∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p],
        (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (5 : ℚ_[p]) * x ^ 2 + (3 : ℚ_[p]) * y ^ 2 = (q : ℚ_[p]) * z ^ 2 := by
      intro p _
      by_cases hp2 : p = 2
      · subst p
        obtain ⟨y, hy⟩ := square_lift_two 3 5 (by decide) (by decide)
        refine ⟨1, (y : ℚ_[2]), 0, Or.inl one_ne_zero, ?_⟩
        have hyQ : (3 : ℚ_[2]) * (y : ℚ_[2]) ^ 2 + 5 = 0 := by
          have hcoe := congrArg ((↑) : ℤ_[2] → ℚ_[2]) hy
          push_cast at hcoe; exact hcoe
        linear_combination hyQ
      · apply padic_ternary_of_odd_prime hp2 5 3 q
        · intro hp5
          have hp_eq : p = 5 :=
            (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_five).mp hp5
          subst hp_eq
          refine ⟨by decide, fun h => by have := Nat.le_of_dvd hq_prime.pos h; omega, ?_⟩
          have hm : (3 * q) % 5 = 1 := by omega
          have hcast : ((3 * q : ℕ) : ZMod 5) = ((3 * q % 5 : ℕ) : ZMod 5) := by
            rw [ZMod.natCast_mod]
          rw [hcast, hm]; exact ⟨1, by norm_num⟩
        · intro hp3
          have hp_eq : p = 3 :=
            (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp hp3
          subst hp_eq
          refine ⟨by decide, fun h => by have := Nat.le_of_dvd hq_prime.pos h; omega, ?_⟩
          have hm : (5 * q) % 3 = 1 := by omega
          have hcast : ((5 * q : ℕ) : ZMod 3) = ((5 * q % 3 : ℕ) : ZMod 3) := by
            rw [ZMod.natCast_mod]
          rw [hcast, hm]; exact ⟨1, by norm_num⟩
        · intro hpq
          have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq_prime).mp hpq
          subst hp_eq
          refine ⟨hq_ndvd_5, hq_ndvd_3, ?_⟩
          simpa using hsq_neg15
    obtain ⟨y, z, hyz⟩ := legendre_abc (by decide : 0 < 5) (by decide : 0 < 3) hq_prime.pos hloc1
    rcases hd15 with hd1 | hd15'
    · rw [hd1]; exact ⟨y, z, by simpa using hyz⟩
    · rw [hd15']; refine ⟨3 * z, 5 * y, ?_⟩; push_cast; linear_combination 15 * hyz
  · have hd35 : d = 3 ∨ d = 5 := by rcases hd with h | h | h | h <;> tauto
    have hq15_1 : q % 15 = 1 := by rwa [if_neg hd15] at hq15
    have hloc1 : ∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p],
        (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (15 : ℚ_[p]) * x ^ 2 + (1 : ℚ_[p]) * y ^ 2 = (q : ℚ_[p]) * z ^ 2 := by
      intro p _
      by_cases hp2 : p = 2
      · subst p
        obtain ⟨y, hy⟩ := square_lift_two 1 15 (by decide) (by decide)
        refine ⟨1, (y : ℚ_[2]), 0, Or.inl one_ne_zero, ?_⟩
        have hyQ : (1 : ℚ_[2]) * (y : ℚ_[2]) ^ 2 + 15 = 0 := by
          have hcoe := congrArg ((↑) : ℤ_[2] → ℚ_[2]) hy
          push_cast at hcoe; exact hcoe
        linear_combination hyQ
      · apply padic_ternary_of_odd_prime hp2 15 1 q
        · intro hp15
          have hp35 : p = 3 ∨ p = 5 := by
            have hprime := (Fact.out : p.Prime)
            rcases hprime.dvd_mul.mp (show p ∣ 3 * 5 from hp15) with h3' | h5'
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp h3')
            · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_five).mp h5')
          rcases hp35 with rfl | rfl
          · refine ⟨by decide, fun h => by have := Nat.le_of_dvd hq_prime.pos h; omega, ?_⟩
            have hm : q % 3 = 1 := by omega
            have hcast : ((1 * q : ℕ) : ZMod 3) = ((q % 3 : ℕ) : ZMod 3) := by
              rw [one_mul, ZMod.natCast_mod]
            rw [hcast, hm]; exact ⟨1, by norm_num⟩
          · refine ⟨by decide, fun h => by have := Nat.le_of_dvd hq_prime.pos h; omega, ?_⟩
            have hm : q % 5 = 1 := by omega
            have hcast : ((1 * q : ℕ) : ZMod 5) = ((q % 5 : ℕ) : ZMod 5) := by
              rw [one_mul, ZMod.natCast_mod]
            rw [hcast, hm]; exact ⟨1, by norm_num⟩
        · intro hp1
          exact absurd hp1 (Fact.out : p.Prime).not_dvd_one
        · intro hpq
          have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq_prime).mp hpq
          subst hp_eq
          refine ⟨hq_ndvd_15, hq_prime.not_dvd_one, ?_⟩
          simpa using hsq_neg15
    obtain ⟨x, y, hxy⟩ := legendre_abc (by decide : 0 < 15) Nat.one_pos hq_prime.pos hloc1
    rcases hd35 with hd3 | hd5
    · rw [hd3]; refine ⟨3 * x, y, ?_⟩; push_cast; linear_combination 3 * hxy
    · rw [hd5]; refine ⟨y, 5 * x, ?_⟩; push_cast; linear_combination 5 * hxy

private lemma jacobi_en_eq_one {e n_rhs n_odd q : ℕ}
    (he_odd : Odd e) (hn_odd_odd : Odd n_odd) (hq_odd : Odd q)
    (hcop_en : n_odd.Coprime e)
    (hJe_n : J((q : ℤ) | e) = J((n_rhs : ℤ) | e))
    (hq_mod_nodd : (q : ℤ) ≡ -(e : ℤ) [ZMOD (n_odd : ℤ)])
    (hcase : (n_rhs = n_odd ∧ q % 8 = n_odd % 8) ∨
      (n_rhs = 2 * n_odd ∧ (q + e) % 8 = (2 * n_odd) % 8)) :
    J(((e * n_rhs : ℕ) : ℤ) | q) = 1 := by
  have hJe_nodd_sq : J((n_odd : ℤ) | e) * J((n_odd : ℤ) | e) = 1 := by
    have hne0 : J((n_odd : ℤ) | e) ≠ 0 := by
      rw [Ne, jacobiSym.eq_zero_iff]
      rintro ⟨_, hncop⟩
      exact hncop (by simpa [Int.gcd] using hcop_en.gcd_eq_one)
    rcases jacobiSym.trichotomy (n_odd : ℤ) e with h | h | h
    · exact absurd h hne0
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hJq_nodd : J((q : ℤ) | n_odd) = ZMod.χ₄ n_odd * J((e : ℤ) | n_odd) := by
    rw [jacobiSym.mod_left' hq_mod_nodd, show (-(e : ℤ)) = (-1 : ℤ) * (e : ℤ) by ring,
      jacobiSym.mul_left, jacobiSym.at_neg_one hn_odd_odd]
  have hqr_eq : J((e : ℤ) | q) =
      (if e % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) * J((q : ℤ) | e) := by
    have := (jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp he_odd) (Nat.odd_iff.mp hq_odd)).symm
    split_ifs at this ⊢ <;> linarith
  have hqr_nq : J((n_odd : ℤ) | q) =
      (if n_odd % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) * J((q : ℤ) | n_odd) := by
    have := (jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hn_odd_odd) (Nat.odd_iff.mp hq_odd)).symm
    split_ifs at this ⊢ <;> linarith
  have hqr_en : J((e : ℤ) | n_odd) =
      (if e % 4 = 3 ∧ n_odd % 4 = 3 then (-1 : ℤ) else 1) * J((n_odd : ℤ) | e) := by
    have := (jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp he_odd) (Nat.odd_iff.mp hn_odd_odd)).symm
    split_ifs at this ⊢ <;> linarith
  rcases hcase with ⟨hn_eq, hq8⟩ | ⟨hn_eq, hq8⟩
  · have hsign := jacobi_mod_sign_odd e n_odd q
      (Nat.odd_iff.mp he_odd) (Nat.odd_iff.mp hn_odd_odd) (Nat.odd_iff.mp hq_odd) hq8
    rw [hn_eq] at hJe_n ⊢
    rw [Nat.cast_mul, jacobiSym.mul_left, hqr_eq, hqr_nq, hJq_nodd, hqr_en, hJe_n,
      chi4_eq_ite n_odd (Nat.odd_iff.mp hn_odd_odd)]
    calc
      (if e % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) * J((n_odd : ℤ) | e) *
        ((if n_odd % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) *
          ((if n_odd % 4 = 3 then (-1 : ℤ) else 1) *
            ((if e % 4 = 3 ∧ n_odd % 4 = 3 then (-1 : ℤ) else 1) * J((n_odd : ℤ) | e))))
          = ((if e % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) *
              (if n_odd % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) *
              (if e % 4 = 3 ∧ n_odd % 4 = 3 then (-1 : ℤ) else 1) *
              (if n_odd % 4 = 3 then (-1 : ℤ) else 1)) *
            (J((n_odd : ℤ) | e) * J((n_odd : ℤ) | e)) := by ring
      _ = 1 := by rw [hsign, hJe_nodd_sq, mul_one]
  · have hsign := jacobi_mod_sign_even e n_odd q
      (Nat.odd_iff.mp he_odd) (Nat.odd_iff.mp hn_odd_odd) (Nat.odd_iff.mp hq_odd) hq8
    have hcast : ((e * n_rhs : ℕ) : ℤ) = 2 * (e : ℤ) * (n_odd : ℤ) := by
      rw [hn_eq]; push_cast; ring
    rw [hcast, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_two hq_odd,
      hqr_eq, hqr_nq, hJq_nodd, hqr_en, hJe_n]
    have hJe_2 : J((n_rhs : ℤ) | e) = ZMod.χ₈ e * J((n_odd : ℤ) | e) := by
      rw [hn_eq, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.at_two he_odd]
    rw [hJe_2, chi4_eq_ite n_odd (Nat.odd_iff.mp hn_odd_odd),
      chi8_eq_ite q (Nat.odd_iff.mp hq_odd), chi8_eq_ite e (Nat.odd_iff.mp he_odd)]
    have hsq_if (P : Prop) [Decidable P] :
        (if P then (1 : ℤ) else -1) * (if P then (1 : ℤ) else -1) = 1 := by
      split_ifs <;> norm_num
    calc
      (if q % 8 = 1 ∨ q % 8 = 7 then (1 : ℤ) else -1) *
        ((if e % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) *
          ((if e % 8 = 1 ∨ e % 8 = 7 then (1 : ℤ) else -1) * J((n_odd : ℤ) | e))) *
        ((if n_odd % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) *
          ((if n_odd % 4 = 3 then (-1 : ℤ) else 1) *
            ((if e % 4 = 3 ∧ n_odd % 4 = 3 then (-1 : ℤ) else 1) * J((n_odd : ℤ) | e))))
          = ((if q % 8 = 1 ∨ q % 8 = 7 then (1 : ℤ) else -1) *
              (if e % 8 = 1 ∨ e % 8 = 7 then (1 : ℤ) else -1)) *
            ((if e % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) *
              (if n_odd % 4 = 3 ∧ q % 4 = 3 then (-1 : ℤ) else 1) *
              (if e % 4 = 3 ∧ n_odd % 4 = 3 then (-1 : ℤ) else 1) *
              (if n_odd % 4 = 3 then (-1 : ℤ) else 1)) *
            (J((n_odd : ℤ) | e) * J((n_odd : ℤ) | e)) := by ring
      _ = ((if q % 8 = 1 ∨ q % 8 = 7 then (1 : ℤ) else -1) *
            (if q % 8 = 1 ∨ q % 8 = 7 then (1 : ℤ) else -1)) *
          ((if e % 8 = 1 ∨ e % 8 = 7 then (1 : ℤ) else -1) *
            (if e % 8 = 1 ∨ e % 8 = 7 then (1 : ℤ) else -1)) * 1 := by
            rw [hsign, hJe_nodd_sq]; ring
      _ = 1 := by rw [hsq_if, hsq_if]; norm_num

private lemma eq2_rat_sol {e q n_rhs n_odd : ℕ}
    (he_pos : 0 < e) (he_odd : Odd e) (he_dvd15 : e ∣ 15)
    (hq_prime : q.Prime) (hq_gt : 30 * n_rhs < q)
    (hn_pos : 0 < n_rhs) (hcop_en : n_rhs.Coprime e)
    (hn_odd_def : n_rhs = n_odd ∨ n_rhs = 2 * n_odd)
    (hq_mod8 : (n_rhs % 2 = 1 ∧ q % 8 = n_rhs % 8) ∨
      (n_rhs % 2 = 0 ∧ (q + e) % 8 = n_rhs % 8))
    (hq_mod_e3 : 3 ∣ e → (q * n_rhs) % 3 = 1)
    (hq_mod_e5 : 5 ∣ e → (q * n_rhs) % 5 = 1 ∨ (q * n_rhs) % 5 = 4)
    (hq_mod_nodd : (q : ℤ) ≡ -(e : ℤ) [ZMOD (n_odd : ℤ)])
    (hj_en : J(((e * n_rhs : ℕ) : ℤ) | q) = 1) :
    ∃ x z : ℚ, (e : ℚ) * x ^ 2 + (q : ℚ) * z ^ 2 = (n_rhs : ℚ) := by
  let : Fact q.Prime := ⟨hq_prime⟩
  have hq_ndvd_e : ¬ q ∣ e := fun h => by
    have := Nat.le_of_dvd he_pos h
    have := Nat.le_of_dvd (by decide : 0 < 15) he_dvd15
    omega
  have hq_ndvd_n : ¬ q ∣ n_rhs := fun h => by
    have := Nat.le_of_dvd hn_pos h; omega
  have hsq_en : IsSquare ((e * n_rhs : ℕ) : ZMod q) := by
    have hleg : legendreSym q ((e * n_rhs : ℕ) : ℤ) = 1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym]; exact hj_en
    have hne0 : (((e * n_rhs : ℕ) : ℤ) : ZMod q) ≠ 0 := by
      intro h0
      have : q ∣ e * n_rhs := (ZMod.natCast_eq_zero_iff (e * n_rhs) q).mp (by simpa using h0)
      rcases hq_prime.dvd_mul.mp this with h1 | h2
      · exact hq_ndvd_e h1
      · exact hq_ndvd_n h2
    simpa using (legendreSym.eq_one_iff q hne0).mp hleg
  apply legendre_abc he_pos hq_prime.pos hn_pos
  intro p _
  by_cases hp2 : p = 2
  · subst p
    rcases hq_mod8 with ⟨h2odd, hmod8⟩ | ⟨h2even, hmod8⟩
    · have h8 : (8 : ℤ) ∣ (n_rhs : ℤ) + (-(q : ℤ)) := by omega
      obtain ⟨T, hT⟩ := square_lift_two (n_rhs : ℤ) (-(q : ℤ)) (by omega) h8
      refine ⟨0, 1, (T : ℚ_[2]), Or.inr (Or.inl one_ne_zero), ?_⟩
      have hTQ : (n_rhs : ℚ_[2]) * (T : ℚ_[2]) ^ 2 + (-(q : ℚ_[2])) = 0 := by
        have hcoe := congrArg ((↑) : ℤ_[2] → ℚ_[2]) hT
        push_cast at hcoe; exact hcoe
      linear_combination -hTQ
    · have h8 : (8 : ℤ) ∣ (e : ℤ) + ((q : ℤ) - (n_rhs : ℤ)) := by omega
      have he_ndvd2 : ¬ (2 : ℤ) ∣ (e : ℤ) := by
        have : e % 2 = 1 := Nat.odd_iff.mp he_odd; omega
      obtain ⟨X, hX⟩ := square_lift_two (e : ℤ) ((q : ℤ) - (n_rhs : ℤ)) he_ndvd2 h8
      refine ⟨(X : ℚ_[2]), 1, 1, Or.inr (Or.inl one_ne_zero), ?_⟩
      have hXQ : (e : ℚ_[2]) * (X : ℚ_[2]) ^ 2 + ((q : ℚ_[2]) - (n_rhs : ℚ_[2])) = 0 := by
        have hcoe := congrArg ((↑) : ℤ_[2] → ℚ_[2]) hX
        push_cast at hcoe; exact hcoe
      linear_combination hXQ
  · apply padic_ternary_of_odd_prime hp2 e q n_rhs
    · intro hpe
      have hp15 : p ∣ 15 := hpe.trans he_dvd15
      have hpn : ¬ p ∣ n_rhs := fun h => by
        have := Nat.dvd_gcd h hpe
        rw [hcop_en.gcd_eq_one] at this
        exact (Fact.out : p.Prime).not_dvd_one this
      have hpq : ¬ p ∣ q := fun h => by
        have hle : p ≤ 15 := Nat.le_of_dvd (by decide) hp15
        have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq_prime).mp h
        omega
      refine ⟨hpq, hpn, ?_⟩
      have hp35 : p = 3 ∨ p = 5 := by
        rcases (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 3 * 5 from hp15) with h1 | h2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp h1)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_five).mp h2)
      rcases hp35 with rfl | rfl
      · have hm := hq_mod_e3 hpe
        have hcast : ((q * n_rhs : ℕ) : ZMod 3) = (((q * n_rhs) % 3 : ℕ) : ZMod 3) := by
          rw [ZMod.natCast_mod]
        rw [hcast, hm]; exact ⟨1, by norm_num⟩
      · have hm := hq_mod_e5 hpe
        have hcast : ((q * n_rhs : ℕ) : ZMod 5) = (((q * n_rhs) % 5 : ℕ) : ZMod 5) := by
          rw [ZMod.natCast_mod]
        rw [hcast]
        rcases hm with h1 | h4
        · rw [h1]; exact ⟨1, by norm_num⟩
        · rw [h4]; exact ⟨2, by norm_num⟩
    · intro hpq
      have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq_prime).mp hpq
      subst hp_eq
      refine ⟨hq_ndvd_e, hq_ndvd_n, ?_⟩
      simpa using hsq_en
    · intro hpn
      have hpe : ¬ p ∣ e := fun h => by
        have := Nat.dvd_gcd hpn h
        rw [hcop_en.gcd_eq_one] at this
        exact (Fact.out : p.Prime).not_dvd_one this
      have hpq : ¬ p ∣ q := fun h => by
        have hle : p ≤ n_rhs := Nat.le_of_dvd hn_pos hpn
        have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq_prime).mp h
        omega
      refine ⟨hpe, hpq, ?_⟩
      have hp_nodd : p ∣ n_odd := by
        rcases hn_odd_def with h1 | h2
        · rwa [← h1]
        · have h2p : p.Coprime 2 :=
            (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hp2
          rw [h2] at hpn
          exact h2p.dvd_of_dvd_mul_left hpn
      refine ⟨(e : ZMod p), ?_⟩
      have hmodp : (q : ℤ) ≡ -(e : ℤ) [ZMOD (p : ℤ)] :=
        hq_mod_nodd.of_dvd (Int.ofNat_dvd.mpr hp_nodd)
      have hqZ : (q : ZMod p) = -(e : ZMod p) := by
        have := (ZMod.intCast_eq_intCast_iff (q : ℤ) (-(e : ℤ)) p).mpr hmodp
        simpa using this
      push_cast; rw [hqZ]; ring

private lemma exists_dirichlet_prime (e m_odd r8 r15 B : ℕ)
    (hm_pos : 0 < m_odd) (hm_cop8 : m_odd.Coprime 8) (hm_cop15 : m_odd.Coprime 15)
    (he_cop_m : e.Coprime m_odd) (hr8_odd : r8 % 2 = 1) (hr15 : r15 = 1 ∨ r15 = 2) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ q % 8 = r8 % 8 ∧ q % 15 = r15 ∧
      (q : ℤ) ≡ -(e : ℤ) [ZMOD (m_odd : ℤ)] := by
  have hcop_8_15 : Nat.Coprime 8 15 := by decide
  have hcop_120_m : Nat.Coprime (8 * 15) m_odd :=
    (hm_cop8.symm).mul_left (hm_cop15.symm)
  let c120 := Nat.chineseRemainder hcop_8_15 r8 r15
  let r_m : ℕ := (m_odd - e % m_odd) % m_odd
  let cAll := Nat.chineseRemainder hcop_120_m c120.1 r_m
  let M : ℕ := (8 * 15) * m_odd
  let r : ℕ := cAll.1 % M
  have hr_mod8 : r % 8 = r8 % 8 := by
    have h1 : cAll.1 ≡ c120.1 [MOD 8 * 15] := cAll.2.1
    have h2 : c120.1 ≡ r8 [MOD 8] := c120.2.1
    have h3 : cAll.1 ≡ c120.1 [MOD 8] := h1.of_dvd (by decide)
    have h4 : r ≡ cAll.1 [MOD 8] := (Nat.mod_modEq cAll.1 M).of_dvd ⟨15 * m_odd, by dsimp [M]; ring⟩
    exact h4.trans (h3.trans h2)
  have hr_mod15 : r % 15 = r15 := by
    have h1 : cAll.1 ≡ c120.1 [MOD 8 * 15] := cAll.2.1
    have h2 : c120.1 ≡ r15 [MOD 15] := c120.2.2
    have h3 : cAll.1 ≡ c120.1 [MOD 15] := h1.of_dvd (by decide)
    have h4 : r ≡ cAll.1 [MOD 15] := (Nat.mod_modEq cAll.1 M).of_dvd ⟨8 * m_odd, by dsimp [M]; ring⟩
    have h5 : r % 15 = r15 % 15 := h4.trans (h3.trans h2)
    rw [h5]; rcases hr15 with rfl | rfl <;> decide
  have hr_mod_m : (r : ℤ) ≡ -(e : ℤ) [ZMOD (m_odd : ℤ)] := by
    have h1 : cAll.1 ≡ r_m [MOD m_odd] := cAll.2.2
    have h2 : r ≡ cAll.1 [MOD m_odd] := (Nat.mod_modEq cAll.1 M).of_dvd ⟨8 * 15, by dsimp [M]; ring⟩
    have h3 : r % m_odd = r_m % m_odd := h2.trans h1
    have hrm_lt : r_m < m_odd := Nat.mod_lt _ hm_pos
    have hsum : (r + e) % m_odd = 0 := by
      have he_lt : e % m_odd < m_odd := Nat.mod_lt e hm_pos
      have he_le : e % m_odd ≤ e := Nat.mod_le e m_odd
      have h1' : (r_m + e) % m_odd = 0 := by
        dsimp [r_m]
        rw [Nat.mod_add_mod]
        have : m_odd - e % m_odd + e = m_odd + (e - e % m_odd) := by omega
        rw [this, Nat.add_mod, Nat.mod_self, zero_add]
        have : e - e % m_odd = m_odd * (e / m_odd) := by
          have := Nat.div_add_mod e m_odd; omega
        rw [this, Nat.mul_mod_right, Nat.zero_mod]
      rw [Nat.add_mod, h3, ← Nat.add_mod]
      exact h1'
    have hdvd : m_odd ∣ r + e := Nat.dvd_of_mod_eq_zero hsum
    have hdvdZ : (m_odd : ℤ) ∣ -(e : ℤ) - (r : ℤ) := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨-(t : ℤ), ?_⟩
      have : (r : ℤ) + (e : ℤ) = (m_odd : ℤ) * (t : ℤ) := by exact_mod_cast ht
      linarith
    exact Int.modEq_iff_dvd.mpr hdvdZ
  have hr_cop8 : r.Coprime 8 := by
    have hr_odd : r % 2 = 1 := by omega
    have h2 : r.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by omega)).symm
    exact h2.pow_right 3
  have hr_cop15 : r.Coprime 15 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hr_mod15]
    rcases hr15 with rfl | rfl <;> decide
  have hr_cop_m : r.Coprime m_odd := by
    rw [← Nat.isCoprime_iff_coprime]
    have hneg : IsCoprime (-(e : ℤ)) (m_odd : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr he_cop_m).neg_left
    rcases hr_mod_m.symm.dvd with ⟨t, ht⟩
    rcases hneg with ⟨u, v, huv⟩
    refine ⟨u, v - u * t, ?_⟩
    linear_combination huv + u * ht
  have hr_copM : r.Coprime M := (hr_cop8.mul_right hr_cop15).mul_right hr_cop_m
  have hM_ne : M ≠ 0 := by positivity
  obtain ⟨q, hq_gt, hq_prime, hq_modM⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B hM_ne hr_copM
  refine ⟨q, hq_gt, hq_prime, ?_, ?_, ?_⟩
  · exact (hq_modM.of_dvd ⟨15 * m_odd, by dsimp [M]; ring⟩).trans hr_mod8
  · have hq15 : q % 15 = r % 15 := hq_modM.of_dvd ⟨8 * m_odd, by dsimp [M]; ring⟩
    rw [hq15, hr_mod15]
  · have h1 : (q : ℤ) ≡ (r : ℤ) [ZMOD (m_odd : ℤ)] :=
      Int.natCast_modEq_iff.mpr (hq_modM.of_dvd ⟨8 * 15, by dsimp [M]; ring⟩)
    exact h1.trans hr_mod_m

private lemma rat_sol_of_squarefree {n : ℕ} (hn : 0 < n) (hsq : Squarefree n)
    (h5 : n % 5 ≠ 1 ∧ n % 5 ≠ 4) :
    ∃ u v w : ℚ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = (n : ℚ) := by
  -- Define unified parameters (d, e, n_rhs, scale) handling both n%3 != 1 and n%3 == 1
  let d : ℕ := if n % 3 = 1 then (if 5 ∣ n then 15 else 3) else n.gcd 15
  let scale : ℕ := if n % 3 = 1 then 3 else 1
  have hd_cases : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15 := by
    dsimp [d]
    split_ifs with h3 h5d
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
    · have hle : n.gcd 15 ≤ 15 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right n 15)
      have hdvd : n.gcd 15 ∣ 15 := Nat.gcd_dvd_right n 15
      generalize n.gcd 15 = g at hle hdvd
      interval_cases g <;> simp_all
  let e : ℕ := 15 / d
  have hde : d * e = 15 := Nat.mul_div_cancel' (by rcases hd_cases with h | h | h | h <;> rw [h] <;> decide)
  have he_pos : 0 < e := by rcases hd_cases with h | h | h | h <;> simp [e, h]
  have he_odd : Odd e := by rcases hd_cases with h | h | h | h <;> simp [e, h] <;> decide
  have he_dvd15 : e ∣ 15 := ⟨d, by rw [mul_comm, hde]⟩
  let n_rhs : ℕ := (scale ^ 2 * n) / d
  have hd_dvd_sn : d ∣ scale ^ 2 * n := by
    dsimp [d, scale]
    split_ifs with h3 h5d
    · rcases h5d with ⟨k, rfl⟩; exact ⟨3 * k, by ring⟩
    · exact ⟨3 * n, by ring⟩
    · exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left n 15) _
  have hdn : d * n_rhs = scale ^ 2 * n := Nat.mul_div_cancel' hd_dvd_sn
  have hn_rhs_pos : 0 < n_rhs := by
    have hd_pos : 0 < d := by rcases hd_cases with h | h | h | h <;> omega
    have hsn_pos : 0 < scale ^ 2 * n := by
      have : 0 < scale := by dsimp [scale]; split_ifs <;> omega
      exact Nat.mul_pos (pow_pos this 2) hn
    exact Nat.div_pos (Nat.le_of_dvd hsn_pos hd_dvd_sn) hd_pos
  have hcop_en : n_rhs.Coprime e := by
    by_cases h3 : n % 3 = 1
    · by_cases h5d : 5 ∣ n
      · have hd15 : d = 15 := by simp [d, h3, h5d]
        have he1 : e = 1 := by simp [e, hd15]
        rw [he1]; exact Nat.coprime_one_right _
      · have hd3 : d = 3 := by simp [d, h3, h5d]
        have he5 : e = 5 := by simp [e, hd3]
        have hnr : n_rhs = 3 * n := by
          have : 3 * n_rhs = 9 * n := by simpa [hd3, scale, h3] using hdn
          omega
        rw [he5, hnr]
        exact (Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => by
          rcases Nat.prime_five.dvd_mul.mp h with h53 | h5n
          · omega
          · exact h5d h5n)).symm
    · have hsc1 : scale = 1 := by simp [scale, h3]
      have hd_eq : d = n.gcd 15 := by simp [d, h3]
      have hnr : n_rhs = n / d := by simp [n_rhs, hsc1]
      have hg := Nat.gcd_div (Nat.gcd_dvd_left n 15) (Nat.gcd_dvd_right n 15)
      have hd_pos : 0 < d := by rcases hd_cases with h | h | h | h <;> omega
      simpa [hd_eq, hnr, e, Nat.div_self hd_pos] using hg
  have hn_rhs_sq : Squarefree n_rhs := by
    by_cases h3 : n % 3 = 1
    · by_cases h5d : 5 ∣ n
      · have hd15 : d = 15 := by simp [d, h3, h5d]
        have hnr : 5 * n_rhs = 3 * n := by
          have : 15 * n_rhs = 9 * n := by simpa [hd15, scale, h3] using hdn
          omega
        rcases h5d with ⟨k, hk⟩
        have hnr_eq : n_rhs = 3 * k := by omega
        have hk_sq : Squarefree k := hsq.squarefree_of_dvd ⟨5, by rw [mul_comm, hk]⟩
        have h3k : ¬ 3 ∣ k := fun h => by
          rcases h with ⟨t, rfl⟩; omega
        rw [hnr_eq, Nat.squarefree_mul_iff]
        refine ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr h3k), Nat.prime_three.squarefree, hk_sq⟩
      · have hd3 : d = 3 := by simp [d, h3, h5d]
        have hnr : n_rhs = 3 * n := by
          have : 3 * n_rhs = 9 * n := by simpa [hd3, scale, h3] using hdn
          omega
        have h3n : ¬ 3 ∣ n := fun h => by omega
        rw [hnr, Nat.squarefree_mul_iff]
        refine ⟨Nat.prime_three.coprime_iff_not_dvd.mpr h3n, Nat.prime_three.squarefree, hsq⟩
    · have hsc1 : scale = 1 := by simp [scale, h3]
      exact hsq.squarefree_of_dvd ⟨d, by simpa [hsc1, mul_comm] using hdn.symm⟩
  let n_odd : ℕ := if n_rhs % 2 = 0 then n_rhs / 2 else n_rhs
  have hn_odd_def : n_rhs = n_odd ∨ n_rhs = 2 * n_odd := by
    dsimp [n_odd]; split_ifs with h2
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  have hn_odd_odd : Odd n_odd := by
    dsimp [n_odd]
    split_ifs with h2
    · rw [Nat.odd_iff]
      by_contra h4
      have h2div : 2 ∣ n_rhs / 2 := Nat.dvd_of_mod_eq_zero (by omega)
      rcases h2div with ⟨k, hk⟩
      exact Nat.prime_two.not_isUnit (hn_rhs_sq 2 ⟨k, by omega⟩)
    · exact Nat.odd_iff.mpr (by omega)
  have hn_odd_pos : 0 < n_odd := by dsimp [n_odd]; split_ifs with h2 <;> omega
  let m_odd : ℕ := if 3 ∣ n_odd then n_odd / 3 else n_odd
  have hm_odd_def : n_odd = m_odd ∨ n_odd = 3 * m_odd := by
    dsimp [m_odd]; split_ifs with h3d
    · exact Or.inr (Nat.mul_div_cancel' h3d).symm
    · exact Or.inl rfl
  have hm_odd_pos : 0 < m_odd := by
    dsimp [m_odd]; split_ifs with h3d
    · exact Nat.div_pos (Nat.le_of_dvd hn_odd_pos h3d) (by decide)
    · exact hn_odd_pos
  have hm_odd_cop8 : m_odd.Coprime 8 := by
    have hm_odd : Odd m_odd := by
      rcases hm_odd_def with h | h
      · rwa [← h]
      · rw [Nat.odd_iff]; have := Nat.odd_iff.mp hn_odd_odd; omega
    have h2 : m_odd.Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by obtain ⟨k, hk⟩ := hm_odd; omega)).symm
    exact h2.pow_right 3
  have hm_odd_cop15 : m_odd.Coprime 15 := by
    have hnd3 : ¬ 3 ∣ m_odd := by
      dsimp [m_odd]
      split_ifs with h3d
      · intro h3'
        have h9 : 3 * 3 ∣ n_odd := by
          rcases h3' with ⟨t, ht⟩
          have hmul : 3 * (n_odd / 3) = n_odd := Nat.mul_div_cancel' h3d
          exact ⟨t, by rw [← hmul, ht]; ring⟩
        have h9r : 3 * 3 ∣ n_rhs := by
          rcases hn_odd_def with h | h
          · rwa [h]
          · rw [h]; exact dvd_mul_of_dvd_right h9 2
        exact Nat.prime_three.not_isUnit (hn_rhs_sq 3 h9r)
      · exact h3d
    have hnd5 : ¬ 5 ∣ m_odd := by
      intro h5m
      have h5nr : 5 ∣ n_rhs := by
        have h5no : 5 ∣ n_odd := by
          rcases hm_odd_def with h | h
          · rwa [h]
          · rw [h]; exact dvd_mul_of_dvd_right h5m 3
        rcases hn_odd_def with h | h
        · rwa [h]
        · rw [h]; exact dvd_mul_of_dvd_right h5no 2
      have h5n : 5 ∣ n := by
        have h5sn : 5 ∣ scale ^ 2 * n := hdn ▸ dvd_mul_of_dvd_right h5nr d
        have h5sc : ¬ 5 ∣ scale ^ 2 := by dsimp [scale]; split_ifs <;> decide
        exact (Nat.prime_five.dvd_mul.mp h5sn).resolve_left h5sc
      have h5d : 5 ∣ d := by
        dsimp [d]
        by_cases h3 : n % 3 = 1
        · rw [if_pos h3, if_pos h5n]; decide
        · rw [if_neg h3]; exact Nat.dvd_gcd h5n (by decide)
      have h25 : 5 * 5 ∣ scale ^ 2 * n := hdn ▸ mul_dvd_mul h5d h5nr
      have h5cop : Nat.Coprime (5 * 5) (scale ^ 2) := by dsimp [scale]; split_ifs <;> decide
      exact Nat.prime_five.not_isUnit (hsq 5 (h5cop.dvd_of_dvd_mul_left h25))
    have hc3 : m_odd.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hnd3).symm
    have hc5 : m_odd.Coprime 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr hnd5).symm
    exact hc3.mul_right hc5
  have he_cop_m : e.Coprime m_odd := (hm_odd_cop15.coprime_dvd_right he_dvd15).symm
  let r15 : ℕ := if d = 1 ∨ d = 15 then 2 else 1
  let r8 : ℕ := if n_rhs % 2 = 1 then n_rhs % 8 else (n_rhs + 8 - e % 8) % 8
  have hr8_odd : r8 % 2 = 1 := by
    have : e % 2 = 1 := Nat.odd_iff.mp he_odd
    dsimp [r8]; split_ifs <;> omega
  have hr15_12 : r15 = 1 ∨ r15 = 2 := by dsimp [r15]; split_ifs <;> simp
  obtain ⟨q, hq_gt, hq_prime, hq_mod8, hq_mod15, hq_mod_m⟩ :=
    exists_dirichlet_prime e m_odd r8 r15 (30 * n_rhs + 30)
      hm_odd_pos hm_odd_cop8 hm_odd_cop15 he_cop_m hr8_odd hr15_12
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  have hq_mod_nodd : (q : ℤ) ≡ -(e : ℤ) [ZMOD (n_odd : ℤ)] := by
    rcases hm_odd_def with h | h
    · rwa [h]
    · -- 3 ∣ n_odd, so n % 3 = 1, hence (d=3,e=5,r15=1) or (d=15,e=1,r15=2), both have q ≡ -e mod 3!
      have h3_nodd : 3 ∣ n_odd := ⟨m_odd, h⟩
      have h3_nr : 3 ∣ n_rhs := by
        rcases hn_odd_def with h1 | h2
        · rwa [h1]
        · rw [h2]; exact dvd_mul_of_dvd_right h3_nodd 2
      have h3_ndvd_e : ¬ 3 ∣ e := fun h3e => by
        have := Nat.dvd_gcd h3_nr h3e
        rw [hcop_en.gcd_eq_one] at this
        exact Nat.prime_three.not_dvd_one this
      have hd315 : d = 3 ∨ d = 15 := by
        rcases hd_cases with hd1 | hd3 | hd5 | hd15
        · exfalso; apply h3_ndvd_e; simp [e, hd1]
        · exact Or.inl hd3
        · exfalso; apply h3_ndvd_e; simp [e, hd5]
        · exact Or.inr hd15
      have hq_mod3 : (q : ℤ) ≡ -(e : ℤ) [ZMOD (3 : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        rcases hd315 with hd3 | hd15
        · have he5 : e = 5 := by simp [e, hd3]
          have hr1 : r15 = 1 := by simp [r15, hd3]
          rw [he5]; rw [hr1] at hq_mod15; omega
        · have he1 : e = 1 := by simp [e, hd15]
          have hr2 : r15 = 2 := by simp [r15, hd15]
          rw [he1]; rw [hr2] at hq_mod15; omega
      have hcop3m : IsCoprime (3 : ℤ) (m_odd : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (hm_odd_cop15.coprime_dvd_right (by decide)).symm
      rw [h, Int.modEq_iff_dvd] at *
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact hcop3m.mul_dvd hq_mod3 hq_mod_m
  -- Check mod 3 & mod 5 conditions for e and n_rhs
  have hq_mod_e3 : 3 ∣ e → (q * n_rhs) % 3 = 1 := by
    intro h3e
    have hd15' : d = 1 ∨ d = 5 := by
      rcases hd_cases with hd1 | hd3 | hd5 | hd15
      · exact Or.inl hd1
      · exfalso; simp [e, hd3] at h3e
      · exact Or.inr hd5
      · exfalso; simp [e, hd15] at h3e
    have hnot31 : n % 3 ≠ 1 := by
      intro h31
      dsimp [d] at hd15'
      rw [if_pos h31] at hd15'
      split_ifs at hd15' <;> omega
    rcases hd15' with hd1 | hd5
    · have hr2 : r15 = 2 := by simp [r15, hd1]
      have hsc1 : scale = 1 := by simp [scale, hnot31]
      have hnr : n_rhs = n := by simpa [hd1, hsc1] using hdn
      have h3nd : ¬ 3 ∣ n := fun h3n => by
        have : 3 ∣ n.gcd 15 := Nat.dvd_gcd h3n (by decide)
        have : d = n.gcd 15 := by simp [d, hnot31]
        omega
      rw [hr2] at hq_mod15
      have hq3 : q % 3 = 2 := by omega
      have hn3 : n % 3 = 2 := by omega
      rw [hnr, Nat.mul_mod, hq3, hn3]
    · have hr1 : r15 = 1 := by simp [r15, hd5]
      have hsc1 : scale = 1 := by simp [scale, hnot31]
      have hnr : 5 * n_rhs = n := by simpa [hd5, hsc1] using hdn
      have h3nd : ¬ 3 ∣ n := fun h3n => by
        have : 3 ∣ n.gcd 15 := Nat.dvd_gcd h3n (by decide)
        have : d = n.gcd 15 := by simp [d, hnot31]
        omega
      rw [hr1] at hq_mod15
      have hq3 : q % 3 = 1 := by omega
      have hnr3 : n_rhs % 3 = 1 := by omega
      rw [Nat.mul_mod, hq3, hnr3]
  have hq_mod_e5 : 5 ∣ e → (q * n_rhs) % 5 = 1 ∨ (q * n_rhs) % 5 = 4 := by
    intro h5e
    have hd13 : d = 1 ∨ d = 3 := by
      rcases hd_cases with hd1 | hd3 | hd5 | hd15
      · exact Or.inl hd1
      · exact Or.inr hd3
      · exfalso; simp [e, hd5] at h5e
      · exfalso; simp [e, hd15] at h5e
    rcases hd13 with hd1 | hd3
    · have hnot31 : n % 3 ≠ 1 := by
        intro h31; dsimp [d] at hd1; rw [if_pos h31] at hd1; split_ifs at hd1 <;> omega
      have hr2 : r15 = 2 := by simp [r15, hd1]
      have hsc1 : scale = 1 := by simp [scale, hnot31]
      have hnr : n_rhs = n := by simpa [hd1, hsc1] using hdn
      have h5nd : ¬ 5 ∣ n := fun h5n => by
        have : 5 ∣ n.gcd 15 := Nat.dvd_gcd h5n (by decide)
        have : d = n.gcd 15 := by simp [d, hnot31]
        omega
      rw [hr2] at hq_mod15
      have hq5 : q % 5 = 2 := by omega
      have hn5 : n % 5 = 2 ∨ n % 5 = 3 := by omega
      rw [hnr, Nat.mul_mod, hq5]
      rcases hn5 with h | h <;> rw [h] <;> decide
    · have hr1 : r15 = 1 := by simp [r15, hd3]
      have h5nd : ¬ 5 ∣ n := by
        intro h5n
        by_cases h31 : n % 3 = 1
        · simp [d, h31, h5n] at hd3
        · have : 5 ∣ n.gcd 15 := Nat.dvd_gcd h5n (by decide)
          simp [d, h31] at hd3
          omega
      have hn50 : n % 5 ≠ 0 := fun h => h5nd (Nat.dvd_of_mod_eq_zero h)
      have hn5 : n % 5 = 2 ∨ n % 5 = 3 := by omega
      rw [hr1] at hq_mod15
      have hq5 : q % 5 = 1 := by omega
      by_cases h31 : n % 3 = 1
      · have hnr : n_rhs = 3 * n := by
          have : 3 * n_rhs = 9 * n := by simpa [hd3, scale, h31] using hdn
          omega
        have hnr5 : n_rhs % 5 = 1 ∨ n_rhs % 5 = 4 := by
          rcases hn5 with h | h
          · left; omega
          · right; omega
        rw [Nat.mul_mod, hq5]
        rcases hnr5 with h | h <;> rw [h] <;> decide
      · have hnr : 3 * n_rhs = n := by simpa [hd3, scale, h31] using hdn
        have hnr5 : n_rhs % 5 = 1 ∨ n_rhs % 5 = 4 := by
          rcases hn5 with h | h
          · right; omega
          · left; omega
        rw [Nat.mul_mod, hq5]
        rcases hnr5 with h | h <;> rw [h] <;> decide
  -- Verify J(q | e) = J(n_rhs | e)
  have hJe_n : J((q : ℤ) | e) = J((n_rhs : ℤ) | e) := by
    have hJe_mul : J((q : ℤ) | e) * J((n_rhs : ℤ) | e) = 1 := by
      rw [← jacobiSym.mul_left, ← Nat.cast_mul]
      rcases hd_cases with hd1 | hd3 | hd5 | hd15
      · have he15 : e = 15 := by simp [e, hd1]
        rw [he15, show (15 : ℕ) = 3 * 5 by decide, jacobiSym.mul_right]
        have h3m := hq_mod_e3 (by rw [he15]; decide)
        have h5m := hq_mod_e5 (by rw [he15]; decide)
        rw [jacobiSym.mod_left _ 3, jacobiSym.mod_left _ 5]
        have hm3 : ((q * n_rhs : ℕ) : ℤ) % ((3 : ℕ) : ℤ) = 1 := by exact_mod_cast h3m
        rw [hm3, jacobiSym.one_left, one_mul]
        rcases h5m with h5a | h5b
        · have hm5 : ((q * n_rhs : ℕ) : ℤ) % ((5 : ℕ) : ℤ) = 1 := by exact_mod_cast h5a
          rw [hm5, jacobiSym.one_left]
        · have hm5 : ((q * n_rhs : ℕ) : ℤ) % ((5 : ℕ) : ℤ) = 4 := by exact_mod_cast h5b
          rw [hm5, jacobi_four_five]
      · have he5 : e = 5 := by simp [e, hd3]
        rw [he5, jacobiSym.mod_left _ 5]
        rcases hq_mod_e5 (by rw [he5]) with h5a | h5b
        · have hm5 : ((q * n_rhs : ℕ) : ℤ) % ((5 : ℕ) : ℤ) = 1 := by exact_mod_cast h5a
          rw [hm5, jacobiSym.one_left]
        · have hm5 : ((q * n_rhs : ℕ) : ℤ) % ((5 : ℕ) : ℤ) = 4 := by exact_mod_cast h5b
          rw [hm5, jacobi_four_five]
      · have he3 : e = 3 := by simp [e, hd5]
        rw [he3, jacobiSym.mod_left _ 3]
        have hm3 : ((q * n_rhs : ℕ) : ℤ) % ((3 : ℕ) : ℤ) = 1 := by
          exact_mod_cast hq_mod_e3 (by rw [he3])
        rw [hm3, jacobiSym.one_left]
      · have he1 : e = 1 := by simp [e, hd15]
        rw [he1]; simp
    rcases jacobiSym.trichotomy (q : ℤ) e with h | h | h <;>
    rcases jacobiSym.trichotomy (n_rhs : ℤ) e with h' | h' | h' <;>
    simp_all
  have hcase_jacobi : (n_rhs = n_odd ∧ q % 8 = n_odd % 8) ∨
      (n_rhs = 2 * n_odd ∧ (q + e) % 8 = (2 * n_odd) % 8) := by
    by_cases h2 : n_rhs % 2 = 1
    · left
      have hno : n_rhs = n_odd := by dsimp [n_odd]; rw [if_neg (by omega)]
      have hr8' : r8 = n_rhs % 8 := by dsimp [r8]; rw [if_pos h2]
      rw [hr8'] at hq_mod8
      exact ⟨hno, by omega⟩
    · right
      have hno : n_rhs = 2 * n_odd := by dsimp [n_odd]; rw [if_pos (by omega)]; omega
      have hr8' : r8 = (n_rhs + 8 - e % 8) % 8 := by dsimp [r8]; rw [if_neg h2]
      rw [hr8'] at hq_mod8
      exact ⟨hno, by omega⟩
  have hcop_nodd_e : n_odd.Coprime e := by
    apply hcop_en.coprime_dvd_left
    rcases hn_odd_def with h | h
    · rw [h]
    · exact ⟨2, by rw [mul_comm, h]⟩
  have hj_en : J(((e * n_rhs : ℕ) : ℤ) | q) = 1 :=
    jacobi_en_eq_one he_odd hn_odd_odd hq_odd hcop_nodd_e hJe_n hq_mod_nodd hcase_jacobi
  have hq_mod8_eq2 : (n_rhs % 2 = 1 ∧ q % 8 = n_rhs % 8) ∨
      (n_rhs % 2 = 0 ∧ (q + e) % 8 = n_rhs % 8) := by
    rcases hcase_jacobi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; have := Nat.odd_iff.mp hn_odd_odd; omega
    · right; omega
  obtain ⟨y₁, z₁, hyz₁⟩ := eq1_rat_sol hq_prime (by omega) hd_cases hq_mod15
  obtain ⟨x₂, z₂, hxz₂⟩ := eq2_rat_sol he_pos he_odd he_dvd15 hq_prime (by omega)
    hn_rhs_pos hcop_en hn_odd_def hq_mod8_eq2 hq_mod_e3 hq_mod_e5 hq_mod_nodd hj_en
  have hsc_ne : (scale : ℚ) ≠ 0 := by
    dsimp [scale]; split_ifs <;> norm_num
  refine ⟨x₂ / (scale : ℚ), y₁ * z₂ / (scale : ℚ), z₁ * z₂ / (scale : ℚ), ?_⟩
  have hdQ : (d : ℚ) * (e : ℚ) = 15 := by exact_mod_cast hde
  have hnQ : (d : ℚ) * (n_rhs : ℚ) = (scale : ℚ) ^ 2 * (n : ℚ) := by exact_mod_cast hdn
  have h1Q : 5 * y₁ ^ 2 + 3 * z₁ ^ 2 = (d : ℚ) * (q : ℚ) := by simpa using hyz₁
  field_simp [hsc_ne]
  linear_combination -x₂ ^ 2 * hdQ + z₂ ^ 2 * h1Q + (d : ℚ) * hxz₂ + hnQ

end MainAssembly

end OeisA287616H1

theorem OMA.solution : OMA.R_OeisA287616_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro m hreal hpadic
  have hm0 : 0 ≤ m := by
    obtain ⟨u, v, w, heq⟩ := hreal
    have : (0 : ℝ) ≤ (m : ℝ) := by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]
    exact_mod_cast this
  by_cases hm_eq0 : m = 0
  · subst hm_eq0
    exact ⟨0, 0, 0, by norm_num⟩
  have hm_pos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm_eq0)
  let mN : ℕ := m.toNat
  have hmN_eq : (mN : ℤ) = m := Int.toNat_of_nonneg hm0
  have hmN_pos : 0 < mN := by omega
  obtain ⟨s, n, hs, hn, hsq, hm_fact⟩ := OeisA287616H1.exists_sq_mul_squarefree mN hmN_pos
  have h5 : n % 5 ≠ 1 ∧ n % 5 ≠ 4 := by
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    apply OeisA287616H1.padic_five_of_sq_mul hs hn hsq
    obtain ⟨u, v, w, heq⟩ := hpadic 5
    refine ⟨u, v, w, ?_⟩
    have hm_cast : (m : ℤ_[5]) = (((s ^ 2 * n : ℕ)) : ℤ_[5]) := by
      rw [← hmN_eq, hm_fact]; push_cast; rfl
    rwa [← hm_cast]
  obtain ⟨u, v, w, huvw⟩ := OeisA287616H1.rat_sol_of_squarefree hn hsq h5
  refine ⟨(s : ℚ) * u, (s : ℚ) * v, (s : ℚ) * w, ?_⟩
  have hmQ : (m : ℚ) = (s : ℚ) ^ 2 * (n : ℚ) := by
    rw [← hmN_eq, hm_fact]; push_cast; rfl
  rw [hmQ]
  linear_combination (s : ℚ) ^ 2 * huvw
