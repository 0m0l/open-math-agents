import OMAStatements.S_mo_240052
import Mathlib

/-!
Each coefficient is the integral of a continuous function positive on (0, T), hence positive.
So f is orthogonal to every vector of the Hilbert basis, and the expansion of f is zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_240052.main := by
  intro H _ _ _ b lam T hT psi hc hp f hf
  have hpos : ∀ n, 0 < ∫ t in (0 : ℝ)..T, psi t * Real.exp (-lam n * (T - t)) := by
    intro n
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (hc.mul (by fun_prop)).intervalIntegrable _ _
    · intro t ht
      exact mul_pos (hp t (Set.Ioo_subset_Icc_self ht)) (Real.exp_pos _)
    · exact hT
  have h0 : ∀ n, inner ℝ (b n) f = 0 := by
    intro n
    have h := hf n
    rw [inner_smul_right] at h
    rw [real_inner_comm]
    exact (mul_eq_zero.1 h).resolve_left (hpos n).ne'
  have hs := b.hasSum_repr f
  simp only [b.repr_apply_apply, h0, zero_smul] at hs
  exact hs.unique hasSum_zero
