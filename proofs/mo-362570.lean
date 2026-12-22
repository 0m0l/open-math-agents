import OMAStatements.S_mo_362570

namespace OMA.P_mo_362570

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

open OMA.S_mo_362570

/-- Change the constant solution only on the event that its initial value is W₁. -/
noncomputable def spike {Ω : Type} (W : ℝ≥0 → Ω → ℝ)
    (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if W 1 ω = x then x + (t : ℝ) else x

private lemma collision_null {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (x : ℝ) :
    P {ω | W 1 ω = x} = 0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [(hW.hasLaw_eval 1).measure_eq (p := fun y => y = x)
    (measurableSet_singleton x)]
  exact measure_singleton x

private lemma spike_solves {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ)
    (hcomplete : ∀ N : Set Ω, P N = 0 → MeasurableSet[F 0] N)
    (hW : IsBrownianReal W P) : Solves P F W (fun _ => 0) (fun _ => 0) (spike W) := by
  classical
  intro x
  have hnull := collision_null hW x
  refine ⟨?_, ?_, fun _ _ => 0, ?_, ?_, ?_, ?_⟩
  · intro t
    exact Measurable.ite (F.mono (zero_le : (0 : ℝ≥0) ≤ t) _ (hcomplete _ hnull))
      measurable_const measurable_const
  · apply ae_of_all
    intro ω
    by_cases heq : W 1 ω = x
    · simp only [spike, if_pos heq]
      exact continuous_const.add NNReal.continuous_coe
    · simpa [spike, heq] using
        (continuous_const : Continuous (fun _ : ℝ≥0 => x))
  · exact fun _ => measurable_const
  · exact ae_of_all P (fun _ => continuous_const)
  · intro t ε hε
    simp [itoSum, not_le.mpr hε]
  · have hne : ∀ᵐ ω ∂P, W 1 ω ≠ x := by
      simpa [ae_iff] using hnull
    filter_upwards [hne] with ω hω
    intro t
    simp [spike, hω]

private lemma spike_not_differentiable {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ¬ Differentiable ℝ (fun x => spike W x 1 ω) := by
  intro h
  let a := W 1 ω
  have hlim : Tendsto (fun x => spike W x 1 ω) (𝓝[Ioi a] a) (𝓝 (spike W a 1 ω)) :=
    (h a).continuousAt.continuousWithinAt
  have heq : (fun x => spike W x 1 ω) =ᶠ[𝓝[Ioi a] a] id := by
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    have hax : a < x := hx
    simp [spike, hax.ne, a]
  have hv : spike W a 1 ω = a :=
    tendsto_nhds_unique_of_eventuallyEq hlim
      (tendsto_id.mono_left nhdsWithin_le_nhds) heq
  simp [spike, a] at hv

end OMA.P_mo_362570

open MeasureTheory ProbabilityTheory OMA.S_mo_362570 OMA.P_mo_362570
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_362570.main := by
  intro Ω m P hP F W hcomplete _ hW hf
  have hLip : ∃ K : ℝ≥0, LipschitzWith K (fun _ : ℝ => (0 : ℝ)) :=
    ⟨0, LipschitzWith.const _⟩
  obtain ⟨N, hN, hgood⟩ := hf (fun _ => 0) (fun _ => 0) (spike W)
    (differentiable_const 0) (differentiable_const 0) hLip hLip
    (spike_solves P F W hcomplete hW.1)
  have hne : ∀ᵐ ω ∂P, ω ∉ N := by
    simpa [ae_iff] using hN
  obtain ⟨ω, hω⟩ := hne.exists
  exact spike_not_differentiable W ω (hgood ω hω 1)
