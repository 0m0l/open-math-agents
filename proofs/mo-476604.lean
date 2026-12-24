import OMAStatements.S_mo_476604

theorem OMA.solution : type_of% @OMA.S_mo_476604.main := by
  intro h
  let f : (ℕ → Bool) × ℕ → (ℕ → Bool) × Bool := fun p => (p.1, p.1 p.2)
  have hc : Continuous f := continuous_prod_of_discrete_right.mpr fun i =>
    continuous_id.prodMk (continuous_apply i)
  let zeroSeq : ℕ → Bool := fun _ => false
  let spike (n i : ℕ) := decide (i = n)
  have hlim : Filter.Tendsto spike Filter.atTop (nhds zeroSeq) := by
    refine tendsto_pi_nhds.mpr fun i => Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop i] with n hn
    simp [spike, zeroSeq, ne_of_lt hn]
  obtain ⟨_, V, hbV, hV, _, H, _⟩ := h _ _ _ f hc (fun _ => rfl) (zeroSeq, true)
  have hv : ∀ᶠ n in Filter.atTop, (spike n, true) ∈ V :=
    hlim.prodMk_nhds tendsto_const_nhds (hV.mem_nhds hbV)
  obtain ⟨n, hn⟩ := hv.exists
  obtain ⟨⟨u,i⟩,he⟩ := (H ⟨(spike n,n), by simpa [f, spike] using hn⟩).2
  change (u, u i) = (zeroSeq, true) at he
  obtain ⟨rfl, hfalse⟩ := Prod.mk.inj he
  cases hfalse
