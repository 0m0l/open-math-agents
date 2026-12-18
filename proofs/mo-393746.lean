import OMAStatements.S_mo_393746
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_393746.main := by
  intro J R _ _ _ M N h _ _ hc hsurj hcpt y hy
  have hmem : ∀ {j k : J} (f : j ⟶ k) (x : {x : M.obj j // h.app j x = y j}),
      h.app k (M.map f x.1) = y k := by
    intro j k f x
    rw [← hy f]
    exact (NatTrans.naturality_apply h f x.1).trans (congrArg (fun z => N.map f z) x.2)
  let F : J ⥤ TopCat :=
    { obj := fun j => TopCat.of {x : M.obj j // h.app j x = y j}
      map := fun {j k} f => TopCat.ofHom
        { toFun := fun x => ⟨M.map f x.1, hmem f x⟩
          continuous_toFun := ((hc f).comp continuous_subtype_val).subtype_mk (fun x => hmem f x) }
      map_id := fun j => by
        ext x
        simp
      map_comp := fun f g => by
        ext x
        simp }
  have hne : ∀ j, Nonempty (F.obj j) := fun j => by
    obtain ⟨x, hx⟩ := hsurj j (y j)
    exact ⟨⟨x, hx⟩⟩
  have hcs : ∀ j, CompactSpace (F.obj j) := fun j =>
    isCompact_iff_compactSpace.mp (hcpt j (y j))
  have ht2 : ∀ j, T2Space (F.obj j) := fun j => by
    change T2Space {x : M.obj j // h.app j x = y j}
    infer_instance
  obtain ⟨⟨u, hu⟩⟩ := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system.{0} F
  refine ⟨fun j => (u j).1, fun {j k} f => ?_, fun j => (u j).2⟩
  have := congrArg Subtype.val (hu f)
  exact this
