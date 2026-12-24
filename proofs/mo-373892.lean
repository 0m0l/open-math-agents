import OMAStatements.S_mo_373892

open Filter Topology OMA.S_mo_373892
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373892.main) := by
  intro H
  let g : Fin 1 → P → ℝ := fun _ z => expNegInvGlue z.1
  let f : ℝ → P := fun t => (-(t * t), 0)
  let s : Fin 1 → ℝ → ℝ := fun _ t => t
  have h0 : GermZero g f s 0 := by
    refine H 1 g f s (fun _ => expNegInvGlue.contDiff.comp contDiff_fst)
      ((contDiff_id.mul contDiff_id).neg.prodMk contDiff_const) (fun _ => contDiff_id) (fun x => ?_) 0
    by_cases hx : x = 0
    · exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ => by simp [s, hx]⟩
    · refine ⟨1, fun _ => x, fun _ _ _ => 1, fun _ => ⟨fun _ => contDiffAt_const, ?_⟩,
        fun _ => by simp [s]⟩
      have hlt : (f x).1 < 0 := neg_lt_zero.mpr (mul_self_pos.mpr hx)
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hlt] with z hz
      simp [g, expNegInvGlue.zero_of_nonpos hz.le]
  rcases h0 with ⟨n, a, r, hr, hs⟩
  have hf : HasDerivAt f (0 : P) 0 := by
    change HasDerivAt (fun x : ℝ => (-(x * x), (0 : ℝ))) ((0 : ℝ), (0 : ℝ)) 0
    simpa using (((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id 0)).fun_neg).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hv : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝[>] 0) (𝓝 (f 0)) := by
    simpa [f] using
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hd : ∀ i : Fin n, HasDerivAt (fun t => a i t * r i 0 (f t)) 0 0 := by
    intro i
    have hEv : (fun t => r i 0 (t, 0)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
      filter_upwards [hv.eventually (hr i).2.2, self_mem_nhdsWithin] with t h1 h2
      exact (mul_eq_zero.mp (by simpa [g] using h1)).resolve_right
        (expNegInvGlue.pos_of_pos h2).ne'
    have hr0 : r i 0 (f 0) = 0 :=
      tendsto_nhds_unique ((((hr i).2.1 0).continuousAt.tendsto).comp hv)
        (tendsto_const_nhds.congr' hEv.symm)
    have hrf : HasDerivAt (fun t => r i 0 (f t)) 0 0 := by
      simpa [Function.comp_def] using
        (((hr i).2.1 0).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hf
    simpa [hr0] using ((hr i).1.differentiableAt (by simp)).hasDerivAt.fun_mul hrf
  have h1 := ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i).congr_of_eventuallyEq
    (hs 0)).unique (hasDerivAt_id (0 : ℝ))
  simp at h1
