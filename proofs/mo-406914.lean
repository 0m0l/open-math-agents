import OMAStatements.S_mo_406914
import Mathlib

/-!
By the open mapping theorem, f is either constant on the open disc or maps it onto an open set.
An open set containing f 0 contains f 0 + (ε/2) i, whose imaginary part is nonzero: impossible.
So f is constant on the open disc, hence on its closure, the closed disc, by continuity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406914.main := by
  intro f hc hd hre
  rcases (hd.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | hop
  · exact ⟨w, fun z hz => Set.EqOn.of_subset_closure (f := f) (g := fun _ => w)
      (s := Metric.ball 0 1) hw hc continuousOn_const Metric.ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).ge hz⟩
  · exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hop _ subset_rfl Metric.isOpen_ball) (f 0)
      ⟨0, Metric.mem_ball_self one_pos, rfl⟩
    obtain ⟨z, hz, hfz⟩ := hball (show f 0 + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (f 0) ε by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith)
    have h1 := hre z (Metric.ball_subset_closedBall hz)
    have h2 := hre 0 (Metric.mem_closedBall_self zero_le_one)
    rw [hfz] at h1
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] at h1
    linarith
