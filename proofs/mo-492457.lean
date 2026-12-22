import OMAStatements.S_mo_492457

open Filter Set Topology
open OMA.S_mo_492457

namespace OMA.P_mo_492457

private lemma projection_rat (q : ℚ) : projection (q : ℝ) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨q, rfl⟩

private lemma projection_sqrt_two_ne_zero : projection (Real.sqrt 2) ≠ 0 := by
  intro h
  exact irrational_sqrt_two ((QuotientAddGroup.eq_zero_iff _).1 h)

private lemma projection_sqrt_two_mem_closure (τ : TopologicalSpace Character)
    (hc : @Continuous ℝ Character inferInstance τ projection) :
    projection (Real.sqrt 2) ∈ @closure Character τ {0} := by
  letI : TopologicalSpace Character := τ
  have hDense : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  apply hc.closure_preimage_subset ({0} : Set Character)
  refine closure_mono ?_ (hDense (Real.sqrt 2))
  rintro _ ⟨q, rfl⟩
  exact Set.mem_singleton_iff.mpr (projection_rat q)

private lemma zero_tendsto (l : Filter ℝ) :
    Tendsto (fun _ : ℝ => (0 : Character)) l (𝓝 (projection (Real.sqrt 2))) := by
  have hMem := projection_sqrt_two_mem_closure inferInstance QuotientAddGroup.continuous_mk
  exact tendsto_const_nhds.mono_right (specializes_iff_mem_closure.mpr hMem).nhds_le_nhds

private lemma not_hausdorff (τ : TopologicalSpace Character)
    (hc : @Continuous ℝ Character inferInstance τ projection) : ¬ @T2Space Character τ := by
  letI : TopologicalSpace Character := τ
  intro hT2
  letI : T2Space Character := hT2
  have hMem := projection_sqrt_two_mem_closure τ hc
  rw [isClosed_singleton.closure_eq] at hMem
  exact projection_sqrt_two_ne_zero (Set.mem_singleton_iff.mp hMem)

end OMA.P_mo_492457

open OMA.P_mo_492457

theorem OMA.solution : type_of% @OMA.S_mo_492457.main := by
  refine ⟨?_, not_hausdorff⟩
  exact ⟨0, 0, projection (Real.sqrt 2), projection (Real.sqrt 2), fun _ => 0, 0, fun _ => 0,
    contDiffOn_const, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩,
    zero_tendsto _, zero_tendsto _, projection_sqrt_two_ne_zero, projection_sqrt_two_ne_zero⟩
