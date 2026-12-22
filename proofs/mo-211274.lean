import OMAStatements.S_mo_211274
import Mathlib

open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_211274.main := by
  classical
  refine ⟨1, 2, fun A => if A = 0 then Matrix.diagonal ![1, 0] else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _
    dsimp only
    split_ifs
    · apply Matrix.PosSemidef.diagonal
      intro i; fin_cases i <;> simp
    · exact Matrix.PosSemidef.zero
  · intro A _
    dsimp only
    split_ifs
    · apply Matrix.isHermitian_diagonal_of_self_adjoint
      ext i; fin_cases i <;> simp
    · exact Matrix.isHermitian_zero
  · intro h
    have h2 := h 2 1 Matrix.PosSemidef.one
    have h3 := (h2.submatrix (fun i : Fin 2 => ((i, 0) : Fin 2 × Fin 2))).dotProduct_mulVec_nonneg
      ![1, -1]
    have e3 : ∀ p : Fin 2, (fun i j : Fin 1 => (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) (p, i) (p, j)) ≠ 0 := by
      intro p hh; have := congrFun (congrFun hh 0) 0; simp at this
    have key : ∀ p q : Fin 2, OMA.S_mo_211274.amplify (n := 1) (m := 2) (k := 2)
        (fun A => if A = 0 then Matrix.diagonal ![1, 0] else 0) 1 (p, 0) (q, 0)
        = if p = q then 0 else 1 := by
      intro p q
      unfold OMA.S_mo_211274.amplify
      by_cases hpq : p = q
      · subst hpq
        show (if (fun i j : Fin 1 => (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) (p, i) (p, j)) = 0
          then Matrix.diagonal ![(1 : ℂ), 0] else 0) 0 0 = _
        rw [if_neg (e3 p)]; simp
      · show (if (fun i j : Fin 1 => (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) (p, i) (q, j)) = 0
          then Matrix.diagonal ![(1 : ℂ), 0] else 0) 0 0 = _
        rw [if_pos (by ext i j; simp [hpq])]; simp [hpq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, key] at h3
    norm_num at h3
  · rintro ⟨L, hL⟩
    have := hL 0
    simp at this
    have := congrFun (congrFun this 0) 0
    simp at this
  · refine ⟨0, fun c h => ?_⟩
    simp at h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp at h0 h1
    rw [← h0] at h1
    simp at h1
