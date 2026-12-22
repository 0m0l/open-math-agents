import OMAStatements.S_mo_393746

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_393746.main := by
  intro J R _ _ _ M N h _ _ hcont hsurj hcomp y hy
  let F : J ⥤ TopCat :=
    { obj := fun j => TopCat.of {x : M.obj j // h.app j x = y j}
      map := fun {j k} f =>
        TopCat.ofHom
          ⟨fun x =>
            ⟨M.map f x.1, by
              have hnat : h.app k (M.map f x.1) = N.map f (h.app j x.1) := by simp
              rw [hnat, x.2, hy f]⟩,
            continuous_induced_rng.mpr ((hcont f).comp continuous_subtype_val)⟩
      map_id := fun j => by
        ext x
        simp
      map_comp := fun {j k l} f g => by
        ext x
        simp }
  have : ∀ j, Nonempty (F.obj j) := by
    intro j
    obtain ⟨x, hx⟩ := hsurj j (y j)
    exact ⟨⟨x, hx⟩⟩
  have : ∀ j, CompactSpace (F.obj j) := by
    intro j
    exact isCompact_iff_compactSpace.mp (hcomp j (y j))
  have : ∀ j, T2Space (F.obj j) := by
    intro j
    change T2Space {x : M.obj j // h.app j x = y j}
    infer_instance
  obtain ⟨⟨x, hx⟩⟩ := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system.{0} F
  exact ⟨fun j => (x j).1, fun {j k} f => congr_arg Subtype.val (hx f), fun j => (x j).2⟩
