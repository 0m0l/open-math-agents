import OMAStatements.S_mo_482387
import Mathlib

theorem OMA.L482387.mem (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.trace = 0) :
    M ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := by
  simpa [LieAlgebra.SpecialLinear.sl] using h

theorem OMA.L482387.trace_of (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : A.val.trace = 0 := by
  have := A.2
  simpa [LieAlgebra.SpecialLinear.sl] using this

theorem OMA.solution : type_of% @OMA.S_mo_482387.main := by
  constructor
  · intro W hW
    by_cases h : W = ⊥
    · exact Or.inl h
    right
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    let E12 : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
      ⟨!![0, 1; 0, 0], OMA.L482387.mem _ (by simp [Matrix.trace_fin_two])⟩
    let E21 : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
      ⟨!![0, 0; 1, 0], OMA.L482387.mem _ (by simp [Matrix.trace_fin_two])⟩
    have m12 : ∀ x : Fin 2 → ℂ, E12.val.mulVec x = ![x 1, 0] := by
      intro x; ext i; fin_cases i <;> simp [E12, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have m21 : ∀ x : Fin 2 → ℂ, E21.val.mulVec x = ![0, x 0] := by
      intro x; ext i; fin_cases i <;> simp [E21, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have he : (![1, 0] : Fin 2 → ℂ) ∈ W ∧ (![0, 1] : Fin 2 → ℂ) ∈ W := by
      have hv : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hv0
        ext i; fin_cases i
        · exact hc.1
        · exact hc.2
      rcases hv with h0 | h1
      · have a1 : (![0, v 0] : Fin 2 → ℂ) ∈ W := by rw [← m21]; exact hW E21 v hvW
        have e2 : (![0, 1] : Fin 2 → ℂ) ∈ W := by
          have := W.smul_mem (v 0)⁻¹ a1
          convert this using 1
          ext i; fin_cases i <;> simp [h0]
        have e1 : (![1, 0] : Fin 2 → ℂ) ∈ W := by
          have := hW E12 _ e2
          rw [m12] at this
          simpa using this
        exact ⟨e1, e2⟩
      · have a1 : (![v 1, 0] : Fin 2 → ℂ) ∈ W := by rw [← m12]; exact hW E12 v hvW
        have e1 : (![1, 0] : Fin 2 → ℂ) ∈ W := by
          have := W.smul_mem (v 1)⁻¹ a1
          convert this using 1
          ext i; fin_cases i <;> simp [h1]
        have e2 : (![0, 1] : Fin 2 → ℂ) ∈ W := by
          have := hW E21 _ e1
          rw [m21] at this
          simpa using this
        exact ⟨e1, e2⟩
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • (![1, 0] : Fin 2 → ℂ) + x 1 • (![0, 1] : Fin 2 → ℂ) := by
      ext i; fin_cases i <;> simp
    rw [hx]
    exact W.add_mem (W.smul_mem _ he.1) (W.smul_mem _ he.2)
  · intro hsurj
    obtain ⟨A, hA⟩ := hsurj LinearMap.id
    have h1 : A.val = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_one]
      exact hA
    have htr := OMA.L482387.trace_of A
    rw [h1, Matrix.trace_one] at htr
    norm_num at htr
