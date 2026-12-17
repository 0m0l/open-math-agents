import OMAStatements.S_mo_476604

open OMA.S_mo_476604 Filter

theorem OMA.solution : type_of% @OMA.S_mo_476604.main := by
  intro h
  let f : (ℕ → Bool) × ℕ → (ℕ → Bool) × Bool := fun p => (p.1, p.1 p.2)
  have hc : Continuous f := continuous_prod_of_discrete_right.mpr fun i =>
    continuous_id.prodMk (continuous_apply i)
  let zeroSeq : ℕ → Bool := fun _ => false
  let spike (n i : ℕ) := decide (i = n)
  have hlim : Tendsto spike atTop (nhds zeroSeq) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine Tendsto.congr' ?_ (tendsto_const_nhds (x := false))
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [spike, hn.ne]
  have hpair := hlim.prodMk_nhds (tendsto_const_nhds (x := true))
  obtain ⟨_, V, hbV, hV, _, H, _⟩ := h _ _ _ f hc (fun _ => rfl) (zeroSeq, true)
  have hev : ∀ᶠ n in atTop, (spike n, true) ∈ V := hpair (hV.mem_nhds hbV)
  obtain ⟨n, hn⟩ := hev.exists
  have hmem : f (spike n, n) ∈ V := by simpa [f, spike] using hn
  obtain ⟨⟨u,i⟩, he⟩ := (H ⟨(spike n,n), hmem⟩).2
  change (u, u i) = (zeroSeq, true) at he
  have hu := congrArg Prod.fst he
  have hi := congrArg Prod.snd he
  change u = zeroSeq at hu
  change u i = true at hi
  simp [hu, zeroSeq] at hi


