import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-
For the remaining matrices over the five-element field, apply the
Combinatorial Nullstellensatz to the product of the row linear forms.
A nonzero coefficient at a monomial whose exponents are all at most three
gives a vector on the nonzero four-element grid. Check either the matrix
or its inverse, since a witness for the inverse also gives one for the matrix.
The residual even- and odd-dimensional cases assume that both products lack
such a coefficient.

The squarefree coefficient is the permanent from Alon and Tarsi,
"A nowhere-zero point in linear mappings", Combinatorica 9, 393–395
(1989), https://doi.org/10.1007/BF02125351. The Lean evaluation argument
follows @menelikbaye-digitalmethod's non-prime-field proof, commit
7691f730c7b63ea43a3c7cb67684df61abb79ffd.
-/

namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

open Finset MvPolynomial

private noncomputable def rowPolynomial {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i : Fin n) : MvPolynomial (Fin n) (ZMod 5) :=
  ∑ j, C (A i j) * X j

private noncomputable def matrixPolynomial {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 5)) :
    MvPolynomial (Fin n) (ZMod 5) :=
  ∏ i, rowPolynomial A i

private theorem bounded_coefficient_solution {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 5))
    (t : Fin n →₀ ℕ) (ht : ∀ i, t i ≤ 3) (hcoeff : (matrixPolynomial A).coeff t ≠ 0) :
    ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  classical
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hrow (i : Fin n) : (rowPolynomial A i).IsHomogeneous 1 := by
    unfold rowPolynomial
    exact IsHomogeneous.sum univ _ 1 (fun j _ => isHomogeneous_C_mul_X (A i j) j)
  have hhom : (matrixPolynomial A).IsHomogeneous n := by
    simpa [matrixPolynomial] using
      IsHomogeneous.prod (univ : Finset (Fin n)) (rowPolynomial A) (fun _ => 1)
        (fun i _ => hrow i)
  have hdegree : Finsupp.degree t = n := by
    by_contra hn
    exact hcoeff (hhom.coeff_eq_zero hn)
  have hne : matrixPolynomial A ≠ 0 := by
    intro he
    exact hcoeff (show (matrixPolynomial A).coeff t = 0 by rw [he]; simp)
  let S : Finset (ZMod 5) := univ.erase 0
  have hs : S.card = 4 := by simp [S, ZMod.card]
  have htS (i : Fin n) : t i < S.card := by
    rw [hs]
    exact Nat.lt_succ_of_le (ht i)
  obtain ⟨x, hx, he⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    (matrixPolynomial A) t hcoeff ((hhom.totalDegree hne).trans hdegree.symm) (fun _ => S) htS
  have hrowEval (i : Fin n) : eval x (rowPolynomial A i) = A.mulVec x i := by
    simp [rowPolynomial, Matrix.mulVec, dotProduct]
  have hEval : eval x (matrixPolynomial A) = ∏ i, A.mulVec x i := by
    simp only [matrixPolynomial, map_prod, hrowEval]
  refine ⟨x, A.mulVec x, fun i => (mem_erase.mp (hx i)).1, ?_, rfl⟩
  intro i hi
  exact he (hEval.trans (Finset.prod_eq_zero (mem_univ i) hi))

/-- Even dimension with all bounded-exponent coefficients zero for both matrices. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 < n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det →
    (∀ v : Fin n → ZMod 5, v ≠ 0 →
      7 ≤ (univ.filter (fun i => v i ≠ 0)).card +
        (univ.filter (fun i => A.mulVec v i ≠ 0)).card) →
    Even n →
    (∀ t : Fin n →₀ ℕ, (∀ i, t i ≤ 3) →
      (∏ i : Fin n, ∑ j : Fin n, C (A i j) * X j).coeff t = 0 ∧
      (∏ i : Fin n, ∑ j : Fin n, C (A⁻¹ i j) * X j).coeff t = 0) →
    ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- Odd dimension with all bounded-exponent coefficients zero for both matrices. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 < n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det →
    (∀ v : Fin n → ZMod 5, v ≠ 0 →
      7 ≤ (univ.filter (fun i => v i ≠ 0)).card +
        (univ.filter (fun i => A.mulVec v i ≠ 0)).card) →
    ¬ Even n →
    (∀ t : Fin n →₀ ℕ, (∀ i, t i ≤ 3) →
      (∏ i : Fin n, ∑ j : Fin n, C (A i j) * X j).coeff t = 0 ∧
      (∏ i : Fin n, ∑ j : Fin n, C (A⁻¹ i j) * X j).coeff t = 0) →
    ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

theorem main : H1 → H2 →
    OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  classical
  intro hEven hOdd n hn A hA hdist
  by_cases ha : ∃ t : Fin n →₀ ℕ, (∀ i, t i ≤ 3) ∧ (matrixPolynomial A).coeff t ≠ 0
  · obtain ⟨t, ht, hc⟩ := ha
    exact bounded_coefficient_solution A t ht hc
  by_cases hb : ∃ t : Fin n →₀ ℕ, (∀ i, t i ≤ 3) ∧ (matrixPolynomial A⁻¹).coeff t ≠ 0
  · obtain ⟨t, ht, hc⟩ := hb
    obtain ⟨x, y, hx, hy, hxy⟩ := bounded_coefficient_solution A⁻¹ t ht hc
    refine ⟨y, x, hy, hx, ?_⟩
    rw [← hxy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  have hz : ∀ t : Fin n →₀ ℕ, (∀ i, t i ≤ 3) →
      (matrixPolynomial A).coeff t = 0 ∧ (matrixPolynomial A⁻¹).coeff t = 0 := by
    intro t ht
    constructor
    · by_contra hc
      exact ha ⟨t, ht, hc⟩
    · by_contra hc
      exact hb ⟨t, ht, hc⟩
  by_cases h : Even n
  · exact hEven n hn A hA hdist h hz
  · exact hOdd n hn A hA hdist h hz

end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
