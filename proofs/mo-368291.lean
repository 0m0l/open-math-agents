import OMAStatements.S_mo_368291

open Filter Set OMA.S_mo_368291

-- Build the uniformity from the clopen-class setoids and install the given topology with
-- UniformSpace.ofCoreEq (topology equality via HasBasis.ext), so the nhds agree definitionally;
-- completeness then reduces to Cauchy iff PartitionPrime via HasBasis.cauchy_iff.
theorem OMA.solution : type_of% @OMA.S_mo_368291.main := by
  intro X t _ hbase
  let F : Filter (X × X) := {
    sets := {s | ∃ r, ClopenClasses r ∧ relation r ⊆ s}
    univ_sets := ⟨⊤, fun _ => isClopen_univ, subset_univ _⟩
    sets_of_superset := fun ⟨r, hr, h⟩ hv => ⟨r, hr, h.trans hv⟩
    inter_sets := fun ⟨r, hr, h⟩ ⟨q, hq, g⟩ => ⟨r ⊓ q, fun x => (hr x).inter (hq x), fun p hp => ⟨h hp.1, g hp.2⟩⟩ }
  have hb : F.HasBasis ClopenClasses relation := ⟨fun _ => Iff.rfl⟩
  let c : UniformSpace.Core X := .mk' F (fun _ ⟨r, _, h⟩ x => h (r.refl x)) (fun _ ⟨r, hr, h⟩ => ⟨r, hr, fun p hp => h (r.symm hp)⟩)
    fun _ ⟨r, hr, h⟩ => ⟨_, ⟨r, hr, subset_rfl⟩, fun p ⟨y, hxy, hyz⟩ => h (r.trans hxy hyz)⟩
  let u := UniformSpace.ofCoreEq c t (TopologicalSpace.ext_nhds fun x => (hbase.nhds_hasBasis.ext (hb.comap _)
    (fun v ⟨hv, hx⟩ => ⟨Setoid.ker (· ∈ v), fun z => by by_cases hz : z ∈ v <;> simp [hz]; exacts [hv, IsClopen.compl hv], fun y hy => cast hy hx⟩)
    fun r hr => ⟨_, ⟨hr x, r.refl x⟩, subset_rfl⟩).trans (c.nhds_toTopologicalSpace x).symm)
  exact ⟨u, rfl, hb, completeSpace_iff_ultrafilter.trans (forall_congr' fun l => imp_congr_left (hb.cauchy_iff.trans
      ⟨fun ⟨_, h⟩ r hr => let ⟨s, hs, hh⟩ := h r hr; let ⟨x, hx⟩ := l.nonempty_of_mem hs; ⟨x, mem_of_superset hs (hh x hx)⟩,
       fun h => ⟨inferInstance, fun r hr => let ⟨x, hx⟩ := h r hr; ⟨_, hx, fun a ha b hb => r.trans (r.symm ha) hb⟩⟩⟩))⟩
