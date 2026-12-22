import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- READY step wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3 | PR 54424 | by R2 (claude-code, claude-opus-5-5)

open Set

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro n φ h hφ hh ξ
  classical
  obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_closedBall 0
  set c : ℝ := h * (2 * Real.pi / 100)
  have hc0 : 0 < c := by
    have := Real.pi_pos
    positivity
  have key : ∀ j : Fin (n+2) → ℤ, φ (h • ξ j) ≠ 0 →
      j ∈ Icc (fun _ => -⌈R / c⌉) (fun _ => ⌈R / c⌉) := by
    intro j hj
    have hx := hR (subset_tsupport φ hj)
    rw [mem_closedBall_zero_iff] at hx
    have hcomp : ∀ i, |(j i : ℝ)| ≤ R / c := by
      intro i
      have h1 := PiLp.norm_apply_le (h • ξ j) i
      have h2 : (h • ξ j) i = c * (j i : ℝ) := by
        simp only [ξ, PiLp.smul_apply, smul_eq_mul, c]
        ring
      rw [h2, Real.norm_eq_abs, abs_mul, abs_of_pos hc0] at h1
      rw [le_div_iff₀ hc0]
      linarith
    rw [mem_Icc]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · exact_mod_cast (abs_le.mp ((hcomp i).trans (Int.le_ceil _))).1
    · exact_mod_cast (abs_le.mp ((hcomp i).trans (Int.le_ceil _))).2
  have hfin : {j : Fin (n+2) → ℤ | φ (h • ξ j) ≠ 0}.Finite :=
    (finite_Icc _ _).subset fun j hj => key j hj
  exact ⟨hfin.toFinset, fun j => by simp⟩
