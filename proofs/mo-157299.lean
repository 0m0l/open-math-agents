import OMAStatements.S_mo_157299
open OMA.S_mo_157299 Set Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_157299.main := by
  intro F p a b hab ha hb hF _ _
  let x := (a+b)/2
  have hx : x ∈ Ioo a b := by constructor <;> dsimp [x] <;> linarith
  let f := fun t => p.run t x
  have hi (t : ℝ) : f t ∈ Ioo a b := by
    constructor
    · simpa [f, ha] using p.ordered t hx.1
    · simpa [f, hb] using p.ordered t hx.2
  have hd (t : ℝ) := p.ode t x
  have hm : StrictMono f := strictMono_of_deriv_pos (fun t => by rw [(hd t).deriv]; exact hF _ (hi t))
  have hl : BddBelow (range f) := ⟨a, by rintro _ ⟨t,rfl⟩; exact (hi t).1.le⟩
  have hu : BddAbove (range f) := ⟨b, by rintro _ ⟨t,rfl⟩; exact (hi t).2.le⟩
  have L := tendsto_atBot_ciInf hm.monotone hl
  have R := tendsto_atTop_ciSup hm.monotone hu
  have stationary {l : Filter ℝ} [NeBot l] {c : ℝ} (lim : Tendsto f l (𝓝 c))
      (shift : ∀ s : ℝ, Tendsto (s + ·) l l) : F c = 0 := by
    have fix (s : ℝ) : p.run s c = c := by
      apply tendsto_nhds_unique ((p.space_cont s).continuousAt.tendsto.comp lim)
      simpa [Function.comp_def, f, ← p.add_time] using lim.comp (shift s)
    have h := p.ode 0 c
    simp only [fix] at h
    exact h.unique (hasDerivAt_const 0 c)
  have eL : (⨅ t, f t) = a := by
    apply le_antisymm _ (le_ciInf fun t => (hi t).1.le)
    by_contra! h
    exact (hF _ ⟨h, lt_of_le_of_lt (ciInf_le hl 0) (hi 0).2⟩).ne' (stationary L fun s => tendsto_atBot_add_const_left atBot s tendsto_id)
  have eR : (⨆ t, f t) = b := by
    apply le_antisymm (ciSup_le fun t => (hi t).2.le) _
    by_contra! h
    exact (hF _ ⟨lt_of_lt_of_le (hi 0).1 (le_ciSup hu 0),h⟩).ne' (stationary R fun s => tendsto_atTop_add_const_left atTop s tendsto_id)
  rw [eL] at L
  rw [eR] at R
  have basin (t : ℝ) : f t ∈ Basin p b := by
    change Tendsto (fun s => p.run s (p.run t x)) atTop (𝓝 b)
    simpa [f, ← p.add_time, Function.comp_def] using R.comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  constructor
  · rw [frontier, Set.mem_sdiff]
    refine ⟨mem_closure_of_tendsto L (Eventually.of_forall basin), fun h => hab.ne ?_⟩
    simpa [Basin, ha] using (interior_subset h : a ∈ Basin p b)
  · refine ⟨x, ⟨L,R⟩, ?_⟩
    intro y hy
    have h1 : a < y := by
      by_contra! h
      have he := le_of_tendsto hy.2 (Eventually.of_forall (fun t => (p.ordered t).monotone h |>.trans_eq (ha t)))
      exact hab.not_ge he
    have h2 : y < b := by
      by_contra! h
      have he := ge_of_tendsto hy.1 (Eventually.of_forall (fun t => (hb t).symm.le.trans ((p.ordered t).monotone h)))
      exact hab.not_ge he
    obtain ⟨s,hs⟩ := (L.eventually (gt_mem_nhds h1)).exists
    obtain ⟨t,ht⟩ := (R.eventually (lt_mem_nhds h2)).exists
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
    exact (isPreconnected_range hc).ordConnected.out (mem_range_self s) (mem_range_self t) ⟨hs.le,ht.le⟩
