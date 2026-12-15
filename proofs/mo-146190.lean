import OMAStatements.S_mo_146190
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_146190
open MvPolynomial

private theorem homogeneous_zero {R : Type*} [CommRing R] (roots : Fin 2 → R) :
    completeHomogeneous roots 0 = 1 := by
  simp [completeHomogeneous, Finset.Nat.antidiagonalTuple_zero_right]

private theorem homogeneous_one {R : Type*} [CommRing R] (roots : Fin 2 → R) :
    completeHomogeneous roots 1 = roots 0 + roots 1 := by
  rw [completeHomogeneous, show Finset.Nat.antidiagonalTuple 2 1 = {![0, 1], ![1, 0]} from
    by decide]
  simp [Fin.prod_univ_two, add_comm]

private theorem homogeneous_two {R : Type*} [CommRing R] (roots : Fin 2 → R) :
    completeHomogeneous roots 2 = roots 0 ^ 2 + roots 0 * roots 1 + roots 1 ^ 2 := by
  rw [completeHomogeneous,
    show Finset.Nat.antidiagonalTuple 2 2 = {![0, 2], ![1, 1], ![2, 0]} from by decide]
  simp [Fin.prod_univ_two]
  ring

private theorem vandermonde_one {R : Type*} [CommRing R] (roots : Fin 1 → R) :
    vandermonde roots = 1 := by
  simp [vandermonde, Finset.prod_filter]

private theorem vandermonde_two {R : Type*} [CommRing R] (roots : Fin 2 → R) :
    vandermonde roots = roots 0 - roots 1 := by
  simp [vandermonde, Finset.prod_filter, Fin.prod_univ_two]

private theorem cycle_four {R : Type*} [CommRing R] (x : Fin 1 → R) (y : Fin 2 → R) :
    cycleProduct x y 2 2 =
      let a := x 0
      let b := y 0 + y 1
      let c := y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2
      (a ^ 2 + a * b + c) * (a ^ 2 + 2 * a * b + 4 * c) *
        (2 * a - b) * (a ^ 2 - 6 * a * b + 8 * b ^ 2 + 4 * c) := by
  simp only [cycleProduct, Fin.sum_univ_one, Fin.prod_univ_one,
    Finset.sum_range_succ, Finset.sum_range_zero, homogeneous_zero, homogeneous_one,
    homogeneous_two]
  norm_num
  have h : (0 : Fin 1).succ = (1 : Fin 2) := rfl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, h]
  ring

private abbrev xIndex : Root 1 := Sum.inl 0
private abbrev yIndex : Root 1 := Sum.inr 0
private abbrev zIndex : Root 1 := Sum.inr 1

private theorem exponents_eq {s t : Root 1 →₀ ℕ} :
    s = t ↔ s xIndex = t xIndex ∧ s yIndex = t yIndex ∧ s zIndex = t zIndex := by
  rw [Finsupp.ext_iff, Sum.forall]
  simp [Fin.forall_fin_succ]

private theorem numeral_monomial (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : MvPolynomial (Root 1) ℤ) = monomial 0 (OfNat.ofNat n : ℤ) := by
  exact (C_eq_coe_nat (R := ℤ) (σ := Root 1) n).symm.trans C_apply

private theorem degree_four : intersectionDegree 4 1 2 = -124 := by
  simp only [intersectionDegree]
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [vandermonde_one, vandermonde_two, mul_one]
  norm_num
  rw [cycle_four]
  -- Expand the Chern polynomial and select the coefficient with exponents (3, 3, 2).
  ring_nf
  simp only [X_pow_eq_monomial]
  simp only [X, numeral_monomial, monomial_mul, coeff_add, coeff_sub,
    coeff_neg, coeff_monomial, exponents_eq, Finsupp.add_apply, Finsupp.zero_apply,
    Finsupp.single_apply]
  norm_num [xIndex, yIndex, zIndex, Sum.inl_ne_inr, Sum.inr_ne_inl]

private theorem conjectured_four_le : conjecturedDegree 4 1 2 ≤ 64 := by
  have h₀ : (2 : ℝ) ^ d 4 0 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [d])
  have h₁ : d 3 1 = 1 := by norm_num [d]
  norm_num [conjecturedDegree, Finset.sum_range_succ, gaussian, h₁]
  linarith

private theorem counterexample :
    |(intersectionDegree 4 1 2 : ℝ)| ≠ conjecturedDegree 4 1 2 ∧
    |intersectionDegree 4 1 2| ≠ 6 * (2 : ℤ) ^ 3 + 2 * (2 : ℤ) ^ 2 + 2 * 2 + 2 := by
  constructor
  · rw [degree_four]
    have h := conjectured_four_le
    norm_num
    linarith
  · norm_num [degree_four]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146190.main) := by
  intro h
  exact counterexample.1 (h.1 4 1 2 (by decide) (by decide) (by decide))
