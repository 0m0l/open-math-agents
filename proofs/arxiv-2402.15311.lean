import OMAStatements.S_arxiv_2402_15311

open Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0 T hT
  have hw : ∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s => u s i - v s i) (du t i - dv t i) (Ici 0) t :=
    fun t ht i => (hu t ht i).sub (hv t ht i)
  let s : Set ℝ := {t | ∀ i, 0 ≤ u t i - v t i}
  have hcl : IsClosed (s ∩ Icc 0 T) := by
    have heq : s ∩ Icc 0 T = Icc 0 T ∩ ⋂ i, Icc 0 T ∩ (fun t => u t i - v t i) ⁻¹' Ici 0 := by
      ext t; simp [s]; exact ⟨fun h => ⟨h.2, fun i => ⟨h.2, h.1 i⟩⟩, fun h => ⟨fun i => (h.2 i).2, h.1⟩⟩
    rw [heq]
    exact isClosed_Icc.inter (isClosed_iInter fun i =>
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun t ht => (hw t ht.1 i).continuousWithinAt.mono Icc_subset_Ici_self)
        isClosed_Icc isClosed_Ici)
  have hgt : ∀ x ∈ s ∩ Ico 0 T, s ∈ 𝓝[>] x := by
    rintro x ⟨hxs, hx0, _⟩
    have hsub : Ioi x ⊆ Ici 0 := fun _ ht => hx0.trans ht.le
    rw [show (s ∈ 𝓝[>] x) ↔ ∀ᶠ t in 𝓝[>] x, ∀ i, 0 ≤ u t i - v t i from Iff.rfl, eventually_all]
    intro i
    rcases (hxs i).lt_or_eq with hpos | hzero
    · exact (((hw x hx0 i).continuousWithinAt.mono hsub).eventually_const_lt hpos).mono fun _ h =>
        h.le
    · have hsum : ∑ j ∈ N i, a x i j * (v x j - v x i) ≤
          ∑ j ∈ N i, a x i j * (u x j - u x i) :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (by linarith [hxs j]) (ha x hx0 i j hj)
      have hdpos : 0 < du x i - dv x i := by linarith [hineq x hx0 i]
      have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp ((hw x hx0 i).mono hsub)
      filter_upwards [ht.eventually_const_lt hdpos, self_mem_nhdsWithin] with t hslope htx
      rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr htx)] at hslope
      linarith
  have hTmem := hcl.Icc_subset_of_forall_mem_nhdsWithin (fun i => sub_nonneg.mpr (h0 i)) hgt
    ⟨hT, le_rfl⟩
  intro i
  linarith [hTmem i]
