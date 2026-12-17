import OMAStatements.S_mo_61782
import Mathlib

private theorem rank_le_one_of_minors {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hM : ∀ i j, M i j = 1 ∨ M i j = -1)
    (h : ∀ i k j l, M i j * M k l = M i l * M k j) : M.rank ≤ 1 := by
  rcases m with _ | m
  · exact (M.rank_le_card_height).trans (by simp)
  rcases n with _ | n
  · exact (M.rank_le_card_width).trans (by simp)
  have hsq : M 0 0 * M 0 0 = 1 := by rcases hM 0 0 with h0 | h0 <;> rw [h0] <;> norm_num
  have : M = Matrix.vecMulVec (fun i => M i 0 * M 0 0) (fun j => M 0 j) := by
    ext i j
    simp only [Matrix.vecMulVec_apply]
    have := h i 0 j 0
    calc M i j = M i j * (M 0 0 * M 0 0) := by rw [hsq, mul_one]
      _ = (M i j * M 0 0) * M 0 0 := by ring
      _ = M i 0 * M 0 0 * M 0 j := by rw [this]; ring
  rw [this]
  exact Matrix.rank_vecMulVec_le _ _

theorem OMA.solution : type_of% @OMA.S_mo_61782.main := by
  intro m n M hM hr ε hε0 hε1
  refine ⟨fun A hA => ?_, M, fun i j => by simpa using hε0, hr⟩
  obtain ⟨i, k, j, l, hne⟩ : ∃ i k j l, M i j * M k l ≠ M i l * M k j := by
    by_contra hc
    push Not at hc
    have := rank_le_one_of_minors M hM hc
    omega
  have pos : ∀ x y, 0 < A x y * M x y := by
    intro x y
    have h1 := hA x y
    have h2 : M x y * M x y = 1 := by rcases hM x y with h0 | h0 <;> rw [h0] <;> norm_num
    have h3 : |(A x y - M x y) * M x y| ≤ ε := by
      rw [abs_mul]; rcases hM x y with h0 | h0 <;> rw [h0] at h1 ⊢ <;> simpa using h1
    have h4 := neg_abs_le ((A x y - M x y) * M x y)
    nlinarith
  have hopp : M i j * M k l = -(M i l * M k j) := by
    have sq : ∀ x y, M x y * M x y = 1 := fun x y => by
      rcases hM x y with h0 | h0 <;> rw [h0] <;> norm_num
    have e : (M i j * M k l - M i l * M k j) * (M i j * M k l + M i l * M k j) = 0 := by
      linear_combination (M k l * M k l) * sq i j + sq k l - (M k j * M k j) * sq i l - sq k j
    rcases mul_eq_zero.mp e with e1 | e1
    · exact absurd (sub_eq_zero.mp e1) hne
    · linarith
  have hdet : (A.submatrix ![i, k] ![j, l]).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro h0
    have p1 := mul_pos (pos i j) (pos k l)
    have p2 := mul_pos (pos i l) (pos k j)
    have e : A i j * A k l = A i l * A k j := by linarith
    have q1 : 0 < (A i j * A k l) * (M i j * M k l) := by nlinarith
    have q2 : 0 < (A i l * A k j) * (M i l * M k j) := by nlinarith
    rw [e, hopp] at q1
    nlinarith
  have := Matrix.rank_of_det_ne_zero hdet
  have h2 := Matrix.rank_submatrix_le A ![i, k] ![j, l]
  rw [Fintype.card_fin] at this
  omega
