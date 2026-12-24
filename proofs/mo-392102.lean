import OMAStatements.S_mo_392102
import Mathlib

open Module
open scoped TensorProduct Matrix
open OMA.S_mo_392102

lemma OMA.evalAll_eq_mulVec {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) (t : R ⊗[ℤ] S) :
    evaluateAll b σ t = (embeddingMatrix b σ) *ᵥ (fun j => (b.baseChange R).repr t j) := by
  funext i
  unfold evaluateAll embeddingMatrix
  rw [Basis.constr_apply_fintype]
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_392102.main := by
  intro S R _ _ d b σ A
  have K := OMA.evalAll_eq_mulVec b σ
  refine ⟨?_, ?_⟩
  · intro r s i
    rw [K]
    simp only [Matrix.mulVec, dotProduct, Basis.baseChange_repr_tmul]
    conv_rhs => rw [← b.sum_repr s]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [embeddingMatrix, Matrix.of_apply, zsmul_eq_mul, map_mul, map_intCast]
    ring
  · intro hinj y
    constructor
    · rintro ⟨t, rfl⟩ i
      rw [K, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact ⟨_, rfl⟩
    · intro h
      choose c hc using h
      refine ⟨(b.baseChange R).equivFun.symm c, ?_⟩
      rw [K]
      have hrepr : (fun j => (b.baseChange R).repr ((b.baseChange R).equivFun.symm c) j) = c := by
        funext j
        have h0 := (b.baseChange R).equivFun.apply_symm_apply c
        exact congrFun h0 j
      rw [hrepr]
      have h1 : A *ᵥ (A.adjugate *ᵥ y) = A.det • y := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h2 : A.adjugate *ᵥ y = A.det • c := by
        funext i
        rw [hc i]
        rfl
      rw [h2, Matrix.mulVec_smul] at h1
      funext i
      apply hinj
      exact congrFun h1 i
