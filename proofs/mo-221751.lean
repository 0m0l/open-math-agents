import OMAStatements.S_mo_221751
import Mathlib

/-!
With M = S + diag(a,b) = [[1+a,1],[1,1+b]] and D = det M = a+b+ab, the residual is
[[1-b/D, -a/D], [-b/D, 1-a/D]]. If its entrywise norm were at most 1/2, then b/D = a/D = 1/2,
which forces ab = 0. For the infimum take a = b = ε: the norm is (1+ε)/(2+ε) < 1/2 + ε.
-/

open OMA.S_mo_221751 in
theorem OMA.solution : type_of% @OMA.S_mo_221751.main := by
  have hM : ∀ a b : ℝ, S + perturbation a b = !![1 + a, 1; 1, 1 + b] := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, perturbation]
  have hR : ∀ a b : ℝ, residual a b = !![1 - b / (a + b + a * b), -(a / (a + b + a * b));
      -(b / (a + b + a * b)), 1 - a / (a + b + a * b)] := by
    intro a b
    rw [OMA.S_mo_221751.residual, hM, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have e : ∀ a b : ℝ, entryNorm (residual a b) =
      max (max |1 - b / (a + b + a * b)| |-(a / (a + b + a * b))|)
        (max |-(b / (a + b + a * b))| |1 - a / (a + b + a * b)|) := by
    intro a b
    rw [hR]
    rfl
  refine ⟨?_, ?_⟩
  · rintro a b ⟨ha, hb, hpd⟩
    have hD : 0 < a + b + a * b := by
      have := hpd.det_pos
      rw [hM, Matrix.det_fin_two_of] at this
      nlinarith
    rw [e]
    by_contra hcon
    rw [not_lt] at hcon
    have h1 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hcon)
    have h2 := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hcon)
    have h3 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hcon)
    have h4 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hcon)
    have hx : b / (a + b + a * b) = 1 / 2 := by
      linarith [(abs_le.1 h1).2, (abs_le.1 h3).1]
    have hy : a / (a + b + a * b) = 1 / 2 := by
      linarith [(abs_le.1 h4).2, (abs_le.1 h2).1]
    rw [div_eq_iff hD.ne'] at hx hy
    have hab : a * b = 0 := by linarith
    rcases mul_eq_zero.1 hab with h | h
    · exact ha h
    · exact hb h
  · intro ε hε
    refine ⟨ε, ε, ⟨hε.ne', hε.ne', ?_⟩, ?_⟩
    · have hS : S = Matrix.vecMulVec (star (fun _ : Fin 2 => (1 : ℝ))) (fun _ => 1) := by
        ext i j
        simp [S, Matrix.vecMulVec_apply]
      rw [perturbation, hS]
      exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_vecMulVec_star_self _)
        (Matrix.PosDef.diagonal (fun i => by fin_cases i <;> simp [hε]))
    · rw [e]
      have hx : ε / (ε + ε + ε * ε) = 1 / (2 + ε) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [hx, abs_neg]
      have h0 : 0 < 1 / (2 + ε) := by positivity
      have h1 : 1 / (2 + ε) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h2 : 1 / 2 - ε < 1 / (2 + ε) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      rw [abs_of_pos h0, abs_of_pos (by linarith : (0 : ℝ) < 1 - 1 / (2 + ε))]
      simp only [max_lt_iff]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
