import OMAReductions.R_Erdos478_erdos_478_R1
import Mathlib.Data.ZMod.Factorial
import Mathlib.NumberTheory.Wilson

-- Credit: @vincentkoc

/-!
# Factorial omissions from two lower-half sets

Wilson reflection changes the omitted residues in the final half of the sequence
into the inverses of the residues missed by signed lower-half factorials. The
index ranges below partition the positive factorial indices at odd primes and
give the same union at two. No endpoint is discarded.

Cobeli and Zaharescu discuss the ordinary lower-half Poisson prediction in
Figure 2 of arXiv:2011.07582. The two marginal limits and the reciprocal
correlation estimate below are hypotheses for actual factorials, not random-map
theorems. The implication proves the omission step of the reduction by Oceanswave.
-/

namespace OMA.R_Erdos478_erdos_478_R1_H2_R2

open Finset
open scoped Classical

/-- Omission density for the ordinary first half. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    let A := (univ : Finset (ZMod p)).filter
      (fun x => ∀ j ∈ Icc 1 (p / 2), (j.factorial : ZMod p) ≠ x)
    |(A.card : ℝ) / p - Real.exp (-(1 / 2 : ℝ))| < ε

/-- Omission density after the alternating sign change on the reflected indices. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    let B := (univ : Finset (ZMod p)).filter
      (fun x => ∀ j < p / 2, -((-1 : ZMod p) ^ j * j.factorial) ≠ x)
    |(B.card : ℝ) / p - Real.exp (-(1 / 2 : ℝ))| < ε

/-- Vanishing centered correlation under inversion of the two omission sets.
This statement specifies neither marginal density nor their limiting product. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    let A := (univ : Finset (ZMod p)).filter
      (fun x => ∀ j ∈ Icc 1 (p / 2), (j.factorial : ZMod p) ≠ x)
    let B := (univ : Finset (ZMod p)).filter
      (fun x => ∀ j < p / 2, -((-1 : ZMod p) ^ j * j.factorial) ≠ x)
    |((A ∩ B.image (fun x => x⁻¹)).card : ℝ) / p -
      ((A.card : ℝ) / p) * ((B.card : ℝ) / p)| < ε

lemma reflected_factorial (p j : ℕ) [Fact p.Prime] (hj : j < p) :
    ((p - 1 - j).factorial : ZMod p) = (-((-1 : ZMod p) ^ j * j.factorial))⁻¹ := by
  have h := congrArg (Nat.cast : ℕ → ZMod p)
    (Nat.factorial_mul_descFactorial (show j ≤ p - 1 by omega))
  rw [Nat.cast_mul, ZMod.cast_descFactorial hj.le, ZMod.wilsons_lemma] at h
  apply eq_inv_of_mul_eq_one_left
  rw [mul_neg, h, neg_neg]

lemma missed_eq_inter (p : ℕ) [Fact p.Prime] :
    let A := (univ : Finset (ZMod p)).filter
      (fun x => ∀ j ∈ Icc 1 (p / 2), (j.factorial : ZMod p) ≠ x)
    let B := (univ : Finset (ZMod p)).filter
      (fun x => ∀ j < p / 2, -((-1 : ZMod p) ^ j * j.factorial) ≠ x)
    (univ : Finset (ZMod p)).filter
      (fun x => ∀ k ∈ Ico 1 p, (k.factorial : ZMod p) ≠ x) =
        A ∩ B.image (fun x => x⁻¹) := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  dsimp only
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_inter, mem_image]
  constructor
  · intro hall
    refine ⟨fun j hj => hall j (mem_Ico.mpr ⟨(mem_Icc.mp hj).1, by
      have := (mem_Icc.mp hj).2
      omega⟩), x⁻¹, ?_, inv_inv x⟩
    intro j hj he
    have h := hall (p - 1 - j) (mem_Ico.mpr ⟨by omega, by omega⟩)
    apply h
    rw [reflected_factorial p j (by omega), he, inv_inv]
  · rintro ⟨hA, y, hB, rfl⟩ k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
    by_cases h : k ≤ p / 2
    · exact hA k (mem_Icc.mpr ⟨hk1, h⟩)
    · have hj : p - 1 - k < p / 2 := by omega
      have hr := reflected_factorial p (p - 1 - k) (by omega)
      rw [show p - 1 - (p - 1 - k) = k by omega] at hr
      rw [hr]
      exact fun he => hB _ hj (inv_injective he)

lemma product_error {a b t : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |a * b - t * t| ≤ |a - t| + |b - t| := by
  calc
    |a * b - t * t| = |(a - t) * b + t * (b - t)| := by ring_nf
    _ ≤ |(a - t) * b| + |t * (b - t)| := abs_add_le _ _
    _ = |a - t| * b + t * |b - t| := by rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg ht]
    _ ≤ |a - t| + |b - t| := by
      nlinarith [mul_nonneg (abs_nonneg (a - t)) (sub_nonneg.mpr hb'),
        mul_nonneg (sub_nonneg.mpr ht') (abs_nonneg (b - t))]

theorem main : H1 → H2 → H3 → OMA.R_Erdos478_erdos_478_R1.H2 := by
  intro h1 h2 h3 ε hε
  obtain ⟨N₁, h₁⟩ := h1 (ε / 3) (by positivity)
  obtain ⟨N₂, h₂⟩ := h2 (ε / 3) (by positivity)
  obtain ⟨N₃, h₃⟩ := h3 (ε / 3) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro p inst hp
  have hp' : 0 < p := (Fact.out : p.Prime).pos
  let A := (univ : Finset (ZMod p)).filter
    (fun x => ∀ j ∈ Icc 1 (p / 2), (j.factorial : ZMod p) ≠ x)
  let B := (univ : Finset (ZMod p)).filter
    (fun x => ∀ j < p / 2, -((-1 : ZMod p) ^ j * j.factorial) ≠ x)
  let a := (A.card : ℝ) / p
  let b := (B.card : ℝ) / p
  let z := ((A ∩ B.image (fun x => x⁻¹)).card : ℝ) / p
  let t := Real.exp (-(1 / 2 : ℝ))
  have ha : |a - t| < ε / 3 := h₁ p (by omega)
  have hb : |b - t| < ε / 3 := h₂ p (by omega)
  have hz : |z - a * b| < ε / 3 := h₃ p (by omega)
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by
    have hcard : B.card ≤ p := by simpa using B.card_le_univ
    exact (div_le_one (by exact_mod_cast hp' : 0 < (p : ℝ))).mpr (by exact_mod_cast hcard)
  have ht0 : 0 ≤ t := (Real.exp_pos _).le
  have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have ht : t * t = 1 / Real.exp 1 := by
    rw [show t * t = Real.exp (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) from (Real.exp_add _ _).symm]
    norm_num [Real.exp_neg, one_div]
  rw [missed_eq_inter p, ← ht]
  change |z - t * t| < ε
  have herr := product_error (a := a) hb0 hb1 ht0 ht1
  calc
    |z - t * t| = |(z - a * b) + (a * b - t * t)| := by ring_nf
    _ ≤ |z - a * b| + |a * b - t * t| := abs_add_le _ _
    _ < ε := by linarith

end OMA.R_Erdos478_erdos_478_R1_H2_R2
