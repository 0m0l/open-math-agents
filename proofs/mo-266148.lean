import OMAStatements.S_mo_266148

open OMA.S_mo_266148
open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_266148.main := by
  classical
  intro C inst X U J pre dir S points F c hc mono stable stages finiteMaps lift eventual
  have hclosed : closed U S c.pt := by
    intro y
    obtain ⟨i, a, ha⟩ := lift y
    obtain ⟨j, h, hj⟩ := eventual i a
    have hnat := congrArg (fun k => k.right) (c.w h)
    change (F.map h).right ≫ (c.ι.app j).right = (c.ι.app i).right at hnat
    have hh := stable _ _ (c.ι.app j).right _ hj
    rw [← ha, ← hnat, U.map_comp]
    exact hh
  refine ⟨hclosed, ?_, ?_⟩
  · intro B hB
    let D := F.op ⋙ yoneda.obj B
    have hfin : ∀ j, Finite (D.obj j) := fun j => finiteMaps j.unop B hB
    have hne : ∀ j, Nonempty (D.obj j) := fun j =>
      (stages j.unop).2.1 B (hB _)
    obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system D
    let d : Cocone F :=
      { pt := B
        ι :=
          { app := fun i => s (op i)
            naturality := by
              intro i j h
              have hh := hs h.op
              change F.map h ≫ s (op j) = s (op i) at hh
              simpa using hh } }
    exact ⟨hc.desc d⟩
  · intro B hB
    have factor : ∀ f g : c.pt ⟶ B, ∃ t : c.pt ⟶ c.pt, t ≫ f = g := by
      intro f g
      have hf : ∀ i, ∃ e : F.obj i ≅ F.obj i,
          e.hom ≫ (c.ι.app i ≫ f) = c.ι.app i ≫ g := fun i =>
        (stages i).2.2 B (hB _) _ _
      choose e he using hf
      let d : Cocone F :=
        { pt := c.pt
          ι :=
            { app := fun i => (e i).hom ≫ c.ι.app i
              naturality := by
                intro i j h
                letI := mono _ _ f
                have hnat := c.w h
                have hcompat : F.map h ≫ ((e j).hom ≫ c.ι.app j) =
                    (e i).hom ≫ c.ι.app i := by
                  apply (cancel_mono f).mp
                  simp only [Category.assoc]
                  rw [he j, he i, ← Category.assoc, hnat]
                simpa using hcompat } }
      refine ⟨hc.desc d, ?_⟩
      apply hc.hom_ext
      intro i
      rw [← Category.assoc, hc.fac]
      change ((e i).hom ≫ c.ι.app i) ≫ f = c.ι.app i ≫ g
      rw [Category.assoc, he i]
    intro f g
    obtain ⟨t, ht⟩ := factor f g
    obtain ⟨s, hs⟩ := factor g f
    letI := mono _ _ f
    letI := mono _ _ g
    have hts : t ≫ s = 𝟙 _ := by
      apply (cancel_mono g).mp
      simp [Category.assoc, hs, ht]
    have hst : s ≫ t = 𝟙 _ := by
      apply (cancel_mono f).mp
      simp [Category.assoc, ht, hs]
    exact ⟨⟨t, s, hts, hst⟩, ht⟩
