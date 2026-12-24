import OMAStatements.S_mo_134127
import Mathlib
open OMA.S_mo_134127 in
theorem OMA.solution : type_of% @OMA.S_mo_134127.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨c, hc⟩
      have h0 : x 1 = c * x 0 := by
        have := congrFun hc 0
        simpa [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      have h1 : x 2 = c * x 1 := by
        have := congrFun hc 1
        simpa [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      have h2 : 0 = c * x 2 := by
        have := congrFun hc 2
        simpa [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      show x 1 = 0 ∧ x 2 = 0
      by_cases hc0 : c = 0
      · subst hc0
        simp only [zero_mul] at h0 h1
        exact ⟨h0, h1⟩
      · have hx2 : x 2 = 0 := (mul_eq_zero.mp h2.symm).resolve_left hc0
        rw [hx2] at h1
        exact ⟨(mul_eq_zero.mp h1.symm).resolve_left hc0, hx2⟩
    · intro hx
      have hx1 : x 1 = 0 := hx.1
      have hx2 : x 2 = 0 := hx.2
      refine ⟨0, ?_⟩
      ext i
      fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx1, hx2]
  · intro T h1 h2
    refine ⟨T 0 0, ?_⟩
    have e : ∀ i j, (T * J) i j = (J * T) i j := fun i j => by rw [h1]
    have f : ∀ i j, (T * J.conjTranspose) i j = (J.conjTranspose * T) i j :=
      fun i j => by rw [h2]
    have a00 := e 0 0
    have a01 := e 0 1
    have a11 := e 1 1
    have a10 := e 1 0
    have a12 := e 1 2
    have a21 := e 2 1
    have a22 := e 2 2
    have b00 := f 0 0
    have b01 := f 0 1
    have b12 := f 1 2
    have b22 := f 2 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, J, Matrix.conjTranspose_apply] at a00 a01 a11 a10 a12 a21 a22 b00 b01 b12 b22
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> grind
  · refine ⟨LinearMap.ker (LinearMap.proj 2 : V →ₗ[ℂ] ℂ), ?_, ?_, ?_⟩
    · have hsub : axis ⊆ ((LinearMap.ker (LinearMap.proj 2 : V →ₗ[ℂ] ℂ) : Submodule ℂ V) : Set V) := by
        intro x hx
        have hx2 : x 2 = 0 := hx.2
        simp [hx2]
      refine (Set.ssubset_iff_of_subset hsub).2 ⟨![0, 1, 0], by simp, ?_⟩
      intro h
      have : (![0, 1, 0] : V) 1 = 0 := h.1
      simp at this
    · rw [Set.ssubset_univ_iff]
      intro h
      have : (![0, 0, 1] : V) ∈ ((LinearMap.ker (LinearMap.proj 2 : V →ₗ[ℂ] ℂ) : Submodule ℂ V) : Set V) := by
        rw [h]
        trivial
      simp at this
    · intro x _
      simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
