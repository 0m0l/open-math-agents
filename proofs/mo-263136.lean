import OMAStatements.S_mo_263136
import Mathlib

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_263136.main := by
  let P : ℝ → Fin 3 → ℝ := fun x => ![cos x, sin x, 0]
  let R : Matrix (Fin 3) (Fin 3) ℝ := !![cos 1, sin 1, 0; -sin 1, cos 1, 0; 0, 0, 1]
  have hR (x : ℝ) : R.mulVec (P x) = P (x - 1) := by
    ext i
    fin_cases i <;> simp [R, P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cos_sub, sin_sub] <;> ring
  have c := cos_sq_add_sin_sq 1
  refine ⟨Set.range fun n : ℕ => P n, R, ⟨_, 0, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    simp [P, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  · simp [Matrix.det_fin_three, R]
    nlinarith
  · rintro _ ⟨n, rfl⟩
    exact ⟨P (n + 1), ⟨n + 1, by simp⟩, by rw [hR, add_sub_cancel_right]⟩
  · intro h
    obtain ⟨n, hn⟩ := h ⟨P 0, ⟨0, by simp⟩, rfl⟩
    rw [hR] at hn
    have h0 := congrFun hn 0
    have h1 := congrFun hn 1
    simp [P] at h0 h1
    obtain ⟨k, hk⟩ := (cos_eq_one_iff (n + 1)).1 (by rw [cos_add, h0, h1]; nlinarith)
    have hk0 : (k : ℝ) ≠ 0 := by
      rintro e
      rw [e] at hk
      linarith [n.cast_nonneg (α := ℝ)]
    refine irrational_pi ⟨(n + 1) / (2 * k), ?_⟩
    push_cast
    field_simp
    linarith
