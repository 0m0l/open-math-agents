import OMAStatements.S_mo_132634
import Mathlib

open OMA.S_mo_132634

private lemma symp_fin_two {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.transpose * J2 R * A = A.det • J2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_132634.main := by
  refine ⟨?_, ?_, fun R _ A ↦ symp_fin_two A, ?_⟩
  · intro G _ H Γ K V f hL hR
    refine ⟨fun γ hγ h ↦ hL γ.1 hγ h.1, fun k hk h ↦ hR k.1 hk h.1, ?_⟩
    rintro h₁ h₂ ⟨γ, hγ, k, hk, rfl⟩
    exact ⟨γ.1, hγ, k.1, hk, rfl⟩
  · intro G _ H Γ h₁ h₂ ⟨γ, hγ, heq⟩
    have hmemH : γ ∈ H := by
      have : γ = (h₂ : G) * (h₁ : G)⁻¹ := eq_mul_inv_of_mul_eq heq.symm
      rw [this]; exact H.mul_mem h₂.2 (H.inv_mem h₁.2)
    exact ⟨⟨γ, hmemH⟩, hγ, Subtype.ext heq⟩
  · intro R _ A B J M
    have hJ2t : (J2 R).transpose = -J2 R := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J2]
    have hJ2sq : J2 R * J2 R = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [J2, Matrix.mul_apply, Fin.sum_univ_two]
    have hJt : J.transpose = -J := by
      simp [J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hJ2t]
    have hJsq : J * J = -1 := by
      ext i j; cases i <;> cases j <;> simp [J, Matrix.fromBlocks_multiply, hJ2sq, Matrix.one_apply]
    refine ⟨hJt, hJsq, ?_⟩
    have hprod : M.transpose * J * M =
        Matrix.fromBlocks (A.transpose * J2 R * A) 0 0 (B.transpose * J2 R * B) := by
      simp [M, J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    rw [hprod, symp_fin_two A, symp_fin_two B]
    constructor
    · intro h
      have h11 : (A.det • J2 R) 0 1 = (J2 R) 0 1 := by
        simpa [J] using congrFun (congrFun h (Sum.inl 0)) (Sum.inl 1)
      have h22 : (B.det • J2 R) 0 1 = (J2 R) 0 1 := by
        simpa [J] using congrFun (congrFun h (Sum.inr 0)) (Sum.inr 1)
      simp [J2] at h11 h22
      exact ⟨h11, h22⟩
    · rintro ⟨hA, hB⟩
      simp [J, hA, hB]
