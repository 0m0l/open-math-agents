import OMAStatements.S_mo_432960

open Filter Set Topology Ordinal
open scoped Ordinal Filter

theorem OMA.solution : type_of% @OMA.S_mo_432960.main := by
  classical
  intro U f hf
  have hinj : Function.Injective f := by
    intro a b he
    by_contra hne
    obtain hab | hba := lt_or_gt_of_ne hne
    · have h := hf a b hab
      simp [he] at h
    · have h := hf b a hba
      simp [he] at h
  obtain ⟨T, hT, hTc, hTd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (range f)).exists_countable_dense_subset
  let D := f ⁻¹' T
  have hDc : D.Countable := hTc.preimage hinj
  have himage : f '' D = T := image_preimage_eq_of_subset hT
  -- The indices of the dense subset are bounded strictly below some b < ω₁.
  let rank := (Ordinal.ToType.mk (o := (Cardinal.aleph.{0} 1).ord)).symm
  let : Countable D := hDc
  let s : Ordinal := ⨆ a : D, (rank a.1 : Ordinal)
  have hs : s < (Cardinal.aleph.{0} 1).ord := by
    rw [Cardinal.ord_aleph]
    refine Ordinal.iSup_lt_omega_one (f := fun a : D => (rank a.1 : Ordinal)) ?_
    intro a
    simpa only [← Cardinal.ord_aleph] using (show (rank a.1 : Ordinal) < _ from (rank a.1).2)
  have hs' : Order.succ s < (Cardinal.aleph.{0} 1).ord := by
    rw [Cardinal.ord_aleph]
    exact (Cardinal.isSuccLimit_omega 1).succ_lt (by simpa only [Cardinal.ord_aleph] using hs)
  let b := rank.symm ⟨Order.succ s, hs'⟩
  have hb (a : D) : a.1 < b := by
    apply rank.lt_iff_lt.mp
    change rank a.1 < rank (rank.symm _)
    rw [rank.apply_symm_apply]
    exact (Ordinal.le_iSup (fun a : D => (rank a.1 : Ordinal)) a).trans_lt
      (Order.lt_succ s)
  have hclose : f b ∈ closure (f '' D) := by
    rw [himage]
    exact hTd (mem_range_self b)
  -- Extend the pullback of the neighborhoods of f b restricted to D.
  let G := comap f (𝓝 (f b)) ⊓ 𝓟 D
  have : NeBot G := by
    change NeBot (comap f (𝓝 (f b)) ⊓ 𝓟 D)
    rw [neBot_inf_comap_iff_map', map_principal]
    exact mem_closure_iff_nhdsWithin_neBot.mp hclose
  let F := Ultrafilter.of G
  have hFG : (F : Filter _) ≤ G := Ultrafilter.of_le G
  refine ⟨F, mem_of_superset ((hFG.trans inf_le_right) (mem_principal_self D)) ?_⟩
  intro a ha
  exact mem_of_superset (hf a b (hb ⟨a, ha⟩)) fun n hn => by
    -- A strict comparison at coordinate n persists on a neighborhood of f b.
    have hop : IsOpen {g : ℕ → ℝ | f a n < g n} :=
      isOpen_lt continuous_const (continuous_apply n)
    exact (hFG.trans inf_le_left) (preimage_mem_comap (hop.mem_nhds hn))
