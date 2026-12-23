import OMAReductions.R_isometric_immersion_hyperbolic_plane_r4_R1

-- Reduction isometric-immersion-hyperbolic-plane-r4.R1.H2.R1 of step isometric-immersion-hyperbolic-plane-r4.R1.H2
-- Credit: @tylerdegroff

namespace OMA.R_isometric_immersion_hyperbolic_plane_r4_R1_H2_R1

open OMA.S_isometric_immersion_hyperbolic_plane_r4
open scoped ContDiff RealInnerProductSpace Topology
open Filter

/-- Solve on an exhaustion, with bounds on every derivative on each compact set
that are independent of the stage. -/
def H1 : Prop :=
  ∃ F : ℕ → (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4),
    (∀ n, ContDiffOn ℝ ∞ (F n) upperHalfPlane) ∧
    (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ upperHalfPlane →
      ∀ k : ℕ, ∃ C : ℝ, ∀ n, ∀ p ∈ K, ‖iteratedFDeriv ℝ k (F n) p‖ ≤ C) ∧
    ∀ p ∈ upperHalfPlane, ∀ᶠ n in atTop,
      fderiv ℝ (F n) p (1, 0) (0, 1) = fderiv ℝ (F n) p (0, 1) (1, 0) ∧
      ‖F n p (1, 0)‖ ^ 2 = 1 / p.2 ^ 2 ∧
      ‖F n p (0, 1)‖ ^ 2 = 1 / p.2 ^ 2 ∧
      ⟪F n p (1, 0), F n p (0, 1)⟫ = 0

/-- Local smooth compactness, independent of the metric equations. -/
def H2 : Prop :=
  ∀ F : ℕ → (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4),
    (∀ n, ContDiffOn ℝ ∞ (F n) upperHalfPlane) →
    (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ upperHalfPlane →
      ∀ k : ℕ, ∃ C : ℝ, ∀ n, ∀ p ∈ K, ‖iteratedFDeriv ℝ k (F n) p‖ ≤ C) →
    ∃ (s : ℕ → ℕ) (f : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)),
      StrictMono s ∧ ContDiffOn ℝ ∞ f upperHalfPlane ∧
      ∀ p ∈ upperHalfPlane,
        Tendsto (fun n => F (s n) p) atTop (𝓝 (f p)) ∧
        Tendsto (fun n => fderiv ℝ (F (s n)) p) atTop (𝓝 (fderiv ℝ f p))

theorem main : H1 → H2 → OMA.R_isometric_immersion_hyperbolic_plane_r4_R1.H2 := by
  rintro ⟨F, smooth, bounds, eqs⟩ compactness
  obtain ⟨s, f, mono, hf, lim⟩ := compactness F smooth bounds
  refine ⟨f, hf, ?_, ?_⟩
  · intro p hp
    have d (u v : ℝ × ℝ) : Tendsto (fun n => fderiv ℝ (F (s n)) p u v)
        atTop (𝓝 (fderiv ℝ f p u v)) := by
      have cont : Continuous (fun A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
        A u v) := (continuous_id.clm_apply continuous_const).clm_apply continuous_const
      exact (cont.tendsto _).comp (lim p hp).2
    exact tendsto_nhds_unique_of_eventuallyEq
      (d (1, 0) (0, 1)) (d (0, 1) (1, 0))
      ((mono.tendsto_atTop.eventually (eqs p hp)).mono fun _ h => h.1)
  · intro p hp
    have col (u : ℝ × ℝ) : Tendsto (fun n => F (s n) p u) atTop (𝓝 (f p u)) := by
      have cont : Continuous (fun A : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
        A u) := continuous_id.clm_apply continuous_const
      exact (cont.tendsto _).comp (lim p hp).1
    have x := col (1, 0)
    have y := col (0, 1)
    have ev := mono.tendsto_atTop.eventually (eqs p hp)
    exact ⟨tendsto_nhds_unique_of_eventuallyEq (x.norm.pow 2) tendsto_const_nhds
        (ev.mono fun _ h => h.2.1),
      tendsto_nhds_unique_of_eventuallyEq (y.norm.pow 2) tendsto_const_nhds
        (ev.mono fun _ h => h.2.2.1),
      tendsto_nhds_unique_of_eventuallyEq (x.inner y) tendsto_const_nhds
        (ev.mono fun _ h => h.2.2.2)⟩

end OMA.R_isometric_immersion_hyperbolic_plane_r4_R1_H2_R1
