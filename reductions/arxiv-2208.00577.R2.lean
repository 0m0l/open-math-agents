import OMAStatements.S_arxiv_2208_00577

-- Reduction arxiv-2208.00577.R2 of A conjectured formula for the rational $q,t$-Catalan polynomial
-- Credit: @brennanmceachran
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2208_00577_R2

open OMA.S_arxiv_2208_00577
open Finset

-- Two applications of Blasiak, Haiman, Morse, Pun and Seelinger,
-- https://arxiv.org/pdf/2102.07931 Corollary 5.5.5.
-- See desk notes 2558997 and 2558999 for the argument and hook count.

/-- Symmetry for the full triangle. -/
def H1 : Prop :=
  ∀ r s : ℕ, 1 ≤ r → 2 ≤ s → Nat.Coprime r s →
    (∑ x ∈ paths r s, qtMonomial (area x) (dinv x)) =
    ∑ x ∈ paths r s, qtMonomial (dinv x) (area x)

/-- Removing the unique cell nearest the diagonal gives the smaller
triangle. The remaining paths gain one area unit when read in the
original triangle, hence the extra variables on opposite sides. -/
def H2 : Prop :=
  ∀ r s : ℕ, 1 ≤ r → 2 ≤ s → Nat.Coprime r s →
    MvPolynomial.X 1 * (∑ x ∈ paths r s \ maximalPaths r s, qtMonomial (area x) (dinv x)) =
    MvPolynomial.X 0 * (∑ x ∈ paths r s \ maximalPaths r s, qtMonomial (dinv x) (area x))

lemma interval (d l h : ℕ) (hl : l ≤ h) (hh : h ≤ d + 1) :
    (MvPolynomial.X 1 - MvPolynomial.X 0) *
      (∑ k ∈ Ico l h, qtMonomial k (d - k)) =
      qtMonomial l (d + 1 - l) - qtMonomial h (d + 1 - h) := by
  induction h, hl using Nat.le_induction with
  | base => simp
  | succ h hl ih =>
    rw [sum_Ico_succ_top hl, mul_add, ih (by omega), show d + 1 - h = d - h + 1 by omega,
      show d + 1 - (h + 1) = d - h by omega]
    simp only [qtMonomial, pow_succ]
    ring

lemma telescope (a b : ℕ) :
    (MvPolynomial.X 1 - MvPolynomial.X 0) * symString a b =
      MvPolynomial.X 1 * qtMonomial a b - MvPolynomial.X 0 * qtMonomial b a := by
  unfold symString
  split
  · rename_i hab
    have eq : Icc a b = Ico a (b + 1) := by ext; simp
    rw [eq, interval (a + b) a (b+1) (by omega) (by omega),
      show a+b+1-a = b+1 by omega, show a+b+1-(b+1) = a by omega]
    simp only [qtMonomial, pow_succ]
    ring
  · rename_i hab
    have eq : Ioo b a = Ico (b + 1) a := by ext; simp
    rw [eq, mul_neg, interval (a+b) (b+1) a (by omega) (by omega),
      show a+b+1-(b+1) = a by omega, show a+b+1-a = b+1 by omega]
    simp only [qtMonomial, pow_succ]
    ring

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_00577.main := by
  classical
  intro h₁ h₂ r s hr hs hrs
  have h := h₂ r s hr hs hrs
  have sub : maximalPaths r s ⊆ paths r s := by
    unfold maximalPaths
    exact filter_subset _ _
  rw [sum_sdiff_eq_sub sub, sum_sdiff_eq_sub sub, ← h₁ r s hr hs hrs] at h
  have ne : (MvPolynomial.X 1 - MvPolynomial.X 0 : Bivariate) ≠ 0 :=
    sub_ne_zero.mpr (MvPolynomial.X_injective.ne (by decide))
  apply mul_left_cancel₀ ne
  rw [sub_mul, mul_sum, mul_sum, mul_sum]
  simp only [telescope, sum_sub_distrib, ← mul_sum]
  linear_combination h

end OMA.R_arxiv_2208_00577_R2
