import OMAStatements.S_mo_236468
import Mathlib
open Set Filter Topology OMA.S_mo_236468
theorem OMA.solution : type_of% @OMA.S_mo_236468.main := by
  intro X t
  refine ⟨?_, ?_, ?_⟩
  · intro h
    refine ⟨fun _ => 0, continuous_const, fun n => ?_⟩
    by_cases hn : n = 0 <;> simp [hn, eq_comm (a := 0), isCompact_univ]
  · rintro ⟨f,hf,hc⟩ ⟨u,rfl⟩
    let v := u ⊓ UniformSpace.comap f inferInstance
    have he : v.toTopologicalSpace = u.toTopologicalSpace := inf_eq_left.mpr hf.le_induced
    refine ⟨v, he, ?_⟩
    · constructor
      intro F hF
      have hmap := hF.map (show @UniformContinuous X ℕ v _ f from uniformContinuous_iff_le_comap.mpr inf_le_right)
      obtain ⟨n, hn⟩ := CompleteSpace.complete hmap
      have hs : f ⁻¹' {n} ∈ F := hn (isOpen_discrete _ |>.mem_nhds (mem_singleton n))
      haveI : F.NeBot := hF.1
      have hk : @IsCompact X v.toTopologicalSpace (f ⁻¹' {n}) := he.symm ▸ hc n
      obtain ⟨x,_,hcl⟩ := hk (le_principal_iff.mpr hs)
      exact ⟨x, le_nhds_of_cauchy_adhp hF hcl⟩
  · rintro ⟨f,hf,hc⟩ hT
    haveI : WeaklyLocallyCompactSpace X := ⟨fun x => ⟨_, hc (f x), ((isOpen_discrete _).preimage hf).mem_nhds (mem_singleton _)⟩⟩
    by_cases h : IsCompact (univ : Set X)
    · haveI : CompactSpace X := ⟨h⟩
      refine ⟨X,t,inferInstance,inferInstance,id, IsEmbedding.id, denseRange_id, ?_⟩
      rw [range_id]
      exact isOpen_univ.isGδ
    · haveI : NoncompactSpace X := ⟨h⟩
      exact ⟨OnePoint X, inferInstance, inferInstance, inferInstance, OnePoint.some, OnePoint.isOpenEmbedding_coe.isEmbedding, OnePoint.denseRange_coe, OnePoint.isOpenEmbedding_coe.isOpen_range.isGδ⟩
