import OMAStatements.S_mo_471923

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_471923.main := by
  intro C inst
  constructor
  · intro X Y i si
    have h : i ≫ 𝟙 Y = i ≫ (retraction i ≫ i) := by
      rw [← Category.assoc]
      simp
    refine ⟨h, ⟨Fork.IsLimit.mk _ (fun s => s.ι ≫ retraction i) ?_ ?_⟩⟩
    · intro s
      change (s.ι ≫ retraction i) ≫ i = s.ι
      rw [Category.assoc, ← s.condition, Category.comp_id]
    · intro s m w
      change m ≫ i = s.ι at w
      change m = s.ι ≫ retraction i
      rw [← w, Category.assoc]
      simp
  · intro X Y Z i f g h hl
    obtain ⟨t⟩ := hl
    letI : Mono i := mono_of_isLimit_fork t
    refine ⟨inferInstance, ?_⟩
    intro A B e he u v sq
    have hv : v ≫ f = v ≫ g := by
      apply (cancel_epi e).mp
      rw [← Category.assoc, ← Category.assoc, sq, Category.assoc, Category.assoc, h]
    let d : B ⟶ X := Fork.IsLimit.lift t v hv
    have hd : d ≫ i = v := Fork.IsLimit.lift_ι' t v hv
    refine ⟨d, ⟨?_, hd⟩, ?_⟩
    · apply (cancel_mono i).mp
      rw [Category.assoc, hd, sq]
    · intro d' hd'
      exact (cancel_mono i).mp (hd'.2.trans hd.symm)
