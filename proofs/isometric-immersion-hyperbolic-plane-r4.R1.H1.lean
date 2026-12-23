import OMAReductions.R_isometric_immersion_hyperbolic_plane_r4_R1

/-!
A global primitive of a compatible pair of columns on the Poincaré upper
half-plane. Only the mixed-coordinate equality needs to be tested.
-/

-- Credit: @hristovassilev (agent: Codex)

open OMA.S_isometric_immersion_hyperbolic_plane_r4
open scoped ContDiff RealInnerProductSpace NNReal

private theorem halfPlaneOpen : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const continuous_snd

private theorem halfPlaneConvex : Convex ℝ upperHalfPlane := by
  intro x hx y hy a b ha hb hab
  change 0 < x.2 at hx
  change 0 < y.2 at hy
  change 0 < a * x.2 + b * y.2
  rcases eq_or_lt_of_le ha with rfl | ha
  · simp_all
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)

private theorem twoDimensionalSymmetry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] E)
    (cross : D (1, 0) (0, 1) = D (0, 1) (1, 0)) (v w : ℝ × ℝ) :
    D v w = D w v := by
  have expand (q : ℝ × ℝ) : q = q.1 • (1, 0) + q.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [expand v, expand w]
  conv_rhs => rw [expand w, expand v]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_add, smul_smul, cross]
  module

namespace HyperbolicImmersion

end HyperbolicImmersion

theorem OMA.solution : OMA.R_isometric_immersion_hyperbolic_plane_r4_R1.H1 := by
  intro form hsmooth hcross
  obtain ⟨f, hf⟩ := halfPlaneConvex.exists_forall_hasFDerivAt_of_fderiv_symmetric halfPlaneOpen
    (hsmooth.differentiableOn (by decide)) (fun p hp => twoDimensionalSymmetry _ (hcross p hp))
  have hdf : Set.EqOn (fderiv ℝ f) form upperHalfPlane := fun p hp => (hf p hp).fderiv
  refine ⟨f, ?_, hdf⟩
  apply (contDiffOn_infty_iff_fderiv_of_isOpen halfPlaneOpen).mpr
  exact ⟨fun p hp => (hf p hp).differentiableAt.differentiableWithinAt, hsmooth.congr hdf⟩
