import OMAStatements.S_mo_449320
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_449320.main := by
  refine ⟨fun n => Matrix.diagonal (fun _ => if Even n then (1 : ℝ) else 2), fun n => 1,
    ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, Matrix.PosDef.one, ?_⟩
    · rw [Matrix.posDef_diagonal_iff]
      intro i
      split_ifs <;> norm_num
    · intro i j hij
      exact ⟨Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij⟩
  · intro n F hF
    unfold OMA.S_mo_449320.statistic
    beta_reduce
    have hF' : IsUnit (F * (1 : Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ) *
        F.transpose).det := by
      rw [Matrix.mul_one]; exact hF
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_nonsing_inv _ hF', Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  · rintro ⟨l, hl⟩
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hl) (1 / 2) (by norm_num)
    have h1 := hN (2 * N) (by omega)
    have h2 := hN (2 * N + 1) (by omega)
    have e2 : ¬ Even (2 * N + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one N
    rw [if_pos (even_two_mul N), Real.dist_eq, abs_lt] at h1
    rw [if_neg e2, Real.dist_eq, abs_lt] at h2
    linarith [h1.1, h1.2, h2.1, h2.2]
