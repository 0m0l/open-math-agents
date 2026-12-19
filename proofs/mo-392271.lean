import OMAStatements.S_mo_392271
import Mathlib


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392271.main) := by
  rintro ⟨D, h⟩
  let e0 : EuclideanSpace ℝ (Fin (D + 2)) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin (D + 2)) := EuclideanSpace.single 1 1
  let P : ℝ → ℝ → EuclideanSpace ℝ (Fin (D + 2)) := fun α β => α • e0 + β • e1
  have h01 : (0 : Fin (D + 2)) ≠ 1 := by
    intro hh
    have := congrArg Fin.val hh
    simp at this
  have hn : ∀ α β : ℝ, ‖P α β‖ ^ 2 = α ^ 2 + β ^ 2 := by
    intro α β
    simp only [P]
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right]
    simp [e0, e1, EuclideanSpace.inner_single_left, h01, sq_abs, mul_pow]
  have hd : ∀ α β α' β' : ℝ, dist (P α β) (P α' β') ^ (16 : ℝ) =
      ((α - α') ^ 2 + (β - β') ^ 2) ^ 8 := by
    intro α β α' β'
    have hsub : P α β - P α' β' = P (α - α') (β - β') := by
      simp only [P, sub_smul]; abel
    rw [dist_eq_norm, hsub, ← hn]
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  let x : Fin 3 → EuclideanSpace ℝ (Fin (D + 2)) := ![P (3/5) (4/5), P 1 0, P (3/5) (-4/5)]
  let a : Fin 3 → ℝ := ![1, -1, 1]
  have hx : ∀ i, ‖x i‖ = 1 := by
    intro i
    have h1 : ∀ α β : ℝ, α ^ 2 + β ^ 2 = 1 → ‖P α β‖ = 1 := by
      intro α β hab
      have := hn α β
      rw [hab] at this
      have hnn := norm_nonneg (P α β)
      nlinarith
    fin_cases i
    · exact h1 _ _ (by norm_num)
    · exact h1 _ _ (by norm_num)
    · exact h1 _ _ (by norm_num)
  have key := h (D + 2) (by omega) 16 (by norm_num) 3 x hx a
  simp only [Fin.sum_univ_three, x, a, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd] at key
  norm_num at key
  have e1' := Real.add_one_le_exp (-(65536 / 390625 : ℝ))
  have e2 := Real.add_one_le_exp (281474976710656 / 152587890625 : ℝ)
  have e3 : Real.exp (-(281474976710656 / 152587890625 : ℝ)) ≤ 1 / 10 := by
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith
  linarith
