import OMAStatements.S_mo_426108

open OMA.S_mo_426108 Filter Topology
open scoped Distributions

namespace MO426108Proof

theorem unique_lemma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    {f : E → V} {x : E} {L L' : E →L[ℝ] V}
    (hL : HasVectorFrechetDerivativeAt f L x)
    (hL' : HasVectorFrechetDerivativeAt f L' x) : L = L' := by
  apply ContinuousLinearMap.ext
  intro h
  by_cases hh : h = 0
  · simp [hh]
  · have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
    have ray_lim : ∀ M : E →L[ℝ] V, HasVectorFrechetDerivativeAt f M x →
        Filter.Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • h) - f x)) (𝓝[>] 0) (𝓝 (M h)) := by
      intro M hM
      have hray : Filter.Tendsto (fun t : ℝ => x + t • h) (𝓝[>] (0 : ℝ)) (𝓝[≠] x) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · have hcont : Continuous fun t : ℝ => x + t • h := by fun_prop
          simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [Set.mem_Ioi] at ht
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro heq
          have hz : t • h = 0 := by
            have := add_left_cancel (a := x) (b := t • h) (c := (0 : E)) (by simpa using heq)
            simpa using this
          exact hh ((smul_eq_zero.mp hz).resolve_left ht.ne')
      have hcomp : Filter.Tendsto
          (fun t : ℝ => (‖(x + t • h) - x‖⁻¹ : ℝ) •
            (f (x + t • h) - f x - M ((x + t • h) - x))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        hM.comp hray
      have hscaled : Filter.Tendsto
          (fun t : ℝ => t⁻¹ • (f (x + t • h) - f x) - M h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h2 := hcomp.const_smul (‖h‖ : ℝ)
        refine Tendsto.congr' ?_ (by simpa using h2)
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Set.mem_Ioi] at ht
        have ht0 : t ≠ 0 := ht.ne'
        have e1 : ‖h‖ * (t * ‖h‖)⁻¹ = t⁻¹ := by
          field_simp
        have e2 : ‖h‖ * ((t * ‖h‖)⁻¹ * t) = 1 := by
          field_simp
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht,
          smul_sub, smul_smul, e1, e2, one_smul]
      have h3 := hscaled.add_const (M h)
      simpa [sub_add_cancel] using h3
    exact tendsto_nhds_unique (ray_lim L hL) (ray_lim L' hL')

theorem scalar_lemma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (φ : E → ℝ) (x : E) (hφ : DifferentiableAt ℝ φ x) (a : V) :
    ∃ L : E →L[ℝ] V, HasVectorFrechetDerivativeAt (fun y => φ y • a) L x := by
  refine ⟨(fderiv ℝ φ x).smulRight a, ?_⟩
  have hfd : HasFDerivAt φ (fderiv ℝ φ x) x := hφ.hasFDerivAt
  rw [hasFDerivAt_iff_tendsto] at hfd
  have hscaled : Filter.Tendsto
      (fun y => (‖y - x‖⁻¹ : ℝ) • (φ y - φ x - fderiv ℝ φ x (y - x)))
      (𝓝[≠] x) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine Tendsto.congr (fun y => ?_) (hfd.mono_left nhdsWithin_le_nhds)
    simp [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  have hvec : Filter.Tendsto
      (fun y => ((‖y - x‖⁻¹ : ℝ) • (φ y - φ x - fderiv ℝ φ x (y - x))) • a)
      (𝓝[≠] x) (𝓝 0) := by
    simpa using hscaled.smul_const a
  refine Tendsto.congr (fun y => ?_) hvec
  simp only [ContinuousLinearMap.smulRight_apply, map_sub, ← sub_smul, smul_smul, smul_eq_mul]

theorem dist_lemma {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (T : Distribution Ω V ⊤) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ T' : Distribution Ω V ⊤, ∀ φ : TestFunction Ω ℝ ⊤,
      T' φ = - T (TestFunction.lineDerivCLM ℝ v φ) := by
  exact ⟨Distribution.lineDerivCLM v T, fun φ => Distribution.lineDerivCLM_apply⟩

end MO426108Proof

theorem OMA.solution : type_of% @OMA.S_mo_426108.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n V _ _ _ _ _ _ f x L L' hL hL'
    exact MO426108Proof.unique_lemma hL hL'
  · intro n V _ _ _ _ _ φ x hφ a
    exact MO426108Proof.scalar_lemma φ x hφ a
  · intro n V _ _ _ _ _ _ Ω T v
    exact MO426108Proof.dist_lemma Ω T v
