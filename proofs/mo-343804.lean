import OMAStatements.S_mo_343804
import Mathlib

open OMA.S_mo_343804 Finset

namespace QuaternionProof

variable {K : Type} [Field K]

private lemma center (h2 : (2 : K) ≠ 0) (x : Fin 4 → K) :
    (∀ y : Fin 4 → K, quatMul x y = quatMul y x) ↔
      x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro h
    have hi := congrFun (h (quatBasis 1)) 2
    have hj := congrFun (h (quatBasis 1)) 3
    have hk := congrFun (h (quatBasis 2)) 3
    simp +decide [quatMul, quatBasis] at hi hj hk
    have hz (a : K) (ha : a = -a) : a = 0 := by
      apply (mul_eq_zero.mp (show 2 * a = 0 by linear_combination ha)).resolve_left h2
    exact ⟨hz _ hk, hz _ hj.symm, hz _ hi⟩
  · rintro ⟨h₁, h₂, h₃⟩ y
    funext r
    fin_cases r <;> simp +decide [quatMul, h₁, h₂, h₃, mul_comm]

set_option maxHeartbeats 4000000 in
private lemma enveloping (h4 : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) = T ∧ quatEnvelInv (quatEnvel T) = T := by
  constructor
  · funext r c
    fin_cases r <;> fin_cases c <;>
      simp +decide [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis] <;>
      simp +decide [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis] <;>
      field_simp <;> ring
  · funext a b
    fin_cases a <;> fin_cases b <;>
      simp +decide [quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis] <;>
      simp +decide [quatEnvel, Fin.sum_univ_four, quatMul, quatBasis] <;>
      field_simp <;> ring

set_option maxHeartbeats 4000000 in
private lemma boundary (U : Fin 4 → Fin 4 → Fin 4 → K) :
    quatB1 (quatB2 U) = 0 := by
  funext r
  fin_cases r <;>
    simp +decide [quatB1, Fin.sum_univ_four, quatMul, quatBasis] <;>
    simp +decide [quatB2, Fin.sum_univ_four, quatMul, quatBasis] <;> ring

set_option maxHeartbeats 4000000 in
private lemma contract (h4 : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) + quatS0 (quatB1 T) = T := by
  funext p q
  fin_cases p <;> fin_cases q <;>
    simp +decide [quatB2, quatS0, Fin.sum_univ_four, quatMul, quatBasis, quatSepIdem] <;>
    simp +decide [quatS1, quatB1, Fin.sum_univ_four, quatMul, quatBasis, quatSepIdem] <;>
    field_simp <;> ring

set_option maxHeartbeats 1000000 in
private lemma splitting (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ x y : Fin 4 → Fin 2 → K,
      quatCplxToMat2 (quatCplxMul x y) = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y)) ∧
    (∀ x : Fin 4 → Fin 2 → K, mat2ToQuatCplx (quatCplxToMat2 x) = x) ∧
    (∀ A : Fin 2 → Fin 2 → Fin 2 → K, quatCplxToMat2 (mat2ToQuatCplx A) = A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    funext i j r
    fin_cases i <;> fin_cases j <;> fin_cases r <;>
      simp +decide [quatCplxToMat2, quatCplxMul, cplxMatMul, cplxMul] <;> ring
  · intro x
    funext i r
    fin_cases i <;> fin_cases r <;>
      simp +decide [mat2ToQuatCplx, quatCplxToMat2, cplxMul] <;>
      field_simp <;> ring
  · intro A
    funext i j r
    fin_cases i <;> fin_cases j <;> fin_cases r <;>
      simp +decide [quatCplxToMat2, mat2ToQuatCplx, cplxMul] <;>
      field_simp <;> ring

private lemma matrices (R : Type) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    (∀ U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R, matB1 (matB2 U) = 0) ∧
    (∀ T : Fin n → Fin n → Fin n → Fin n → R, matTr0 (matB1 T) = 0) ∧
    (∀ U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R, matTr1 (matB2 U) = matTr2 U) ∧
    (∀ r : R, matTr0 (matIota0 hn r) = r ∧ matTr1 (matIota1 hn r) = r) ∧
    (∀ A : Fin n → Fin n → R, matB1 (matH0 hn A) = A - matIota0 hn (matTr0 A)) ∧
    (∀ T : Fin n → Fin n → Fin n → Fin n → R,
      matB2 (matH1 hn T) + matH0 hn (matB1 T) = T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U
    funext a d
    simp only [matB1, matB2, Pi.zero_apply, sum_sub_distrib, sum_add_distrib]
    rw [sum_comm (f := fun b c => U a c c b b d),
        sum_comm (f := fun b c => U c b b d a c),
        sum_comm (f := fun b c => U c d a b b c)]
    abel
  · intro T
    simp only [matTr0, matB1, sum_sub_distrib]
    rw [sum_comm, sub_self]
  · intro U
    simp only [matTr1, matB2, matTr2, sum_sub_distrib, sum_add_distrib]
    have h12 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, U a c c b b a) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, U a b b c c a :=
      sum_congr rfl fun _ _ => sum_comm
    rw [h12, sub_self, zero_add, sum_comm]
    conv_lhs =>
      arg 2
      ext b
      rw [sum_comm]
    rw [sum_comm]
  · intro r
    simp [matTr0, matTr1, matIota0, matIota1, ite_and]
  · intro A
    funext a d
    by_cases ha : a = ⟨0, hn⟩ <;> by_cases hd : d = ⟨0, hn⟩ <;>
      simp [matB1, matH0, matIota0, matTr0, sum_sub_distrib, ha, hd]
  · intro T
    funext a d e f
    by_cases h : d = ⟨0, hn⟩ ∧ e = ⟨0, hn⟩ <;>
      simp [matB2, matH1, matH0, matB1, h, sum_sub_distrib, sum_add_distrib] <;> abel

end QuaternionProof

open QuaternionProof

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_343804.main := by
  refine ⟨?_, splitting, matrices⟩
  intro K inst h2
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  refine ⟨?_, ?_, center h2, enveloping h4, ?_, ?_, boundary, ?_, ?_, contract h4⟩
  · intro x y z
    funext r
    fin_cases r <;> simp +decide [quatMul] <;> ring
  · intro x
    constructor <;> funext r <;> fin_cases r <;> simp +decide [quatMul, quatOne]
  · funext r
    fin_cases r <;>
      simp +decide [Fin.sum_univ_four, quatSepIdem, quatMul, quatBasis, quatOne] <;>
      field_simp <;> ring
  · intro x p q
    fin_cases p <;> fin_cases q <;>
      simp +decide [Fin.sum_univ_four, quatSepIdem, quatMul, quatBasis] <;> ring
  · intro T
    simp +decide [quatTrd, quatB1, Fin.sum_univ_four, quatMul, quatBasis]
  · intro x
    funext r
    fin_cases r <;>
      simp +decide [quatB1, Fin.sum_univ_four, quatMul, quatBasis, quatOne] <;>
      simp +decide [quatS0, Fin.sum_univ_four, quatSepIdem, quatMul, quatBasis] <;>
      field_simp <;> ring
