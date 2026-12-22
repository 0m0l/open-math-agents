import OMAStatements.S_mo_471923

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_471923.main := by
  intro C _
  refine ⟨?_, ?_⟩
  · intro X Y i _
    have h : i ≫ 𝟙 Y = i ≫ (retraction i ≫ i) := by
      rw [Category.comp_id, ← Category.assoc, IsSplitMono.id, Category.id_comp]
    refine ⟨h, ⟨Fork.IsLimit.mk _ (fun s => s.ι ≫ retraction i) (fun s => ?_) (fun s m hm => ?_)⟩⟩
    · have hcond : s.ι ≫ 𝟙 Y = s.ι ≫ (retraction i ≫ i) := s.condition
      rw [Category.comp_id, ← Category.assoc] at hcond
      exact hcond.symm
    · calc
        m = m ≫ (i ≫ retraction i) := by rw [IsSplitMono.id, Category.comp_id]
        _ = (m ≫ i) ≫ retraction i := (Category.assoc m i (retraction i)).symm
        _ = s.ι ≫ retraction i := by change (m ≫ i) ≫ retraction i = _; rw [show m ≫ i = s.ι from hm]
  · intro X Y Z i f g h ⟨hlim⟩
    have hmono : Mono i := mono_of_isLimit_fork hlim
    refine ⟨hmono, ?_⟩
    intro A B e _ u v hsq
    have hvf : v ≫ f = v ≫ g := by
      rw [← cancel_epi e]
      calc
        e ≫ (v ≫ f) = (e ≫ v) ≫ f := (Category.assoc e v f).symm
        _ = (u ≫ i) ≫ f := by rw [hsq]
        _ = u ≫ (i ≫ f) := Category.assoc u i f
        _ = u ≫ (i ≫ g) := by rw [h]
        _ = (u ≫ i) ≫ g := (Category.assoc u i g).symm
        _ = (e ≫ v) ≫ g := by rw [← hsq]
        _ = e ≫ (v ≫ g) := Category.assoc e v g
    let d : B ⟶ X := Fork.IsLimit.lift hlim v hvf
    have hdi : d ≫ i = v := Fork.IsLimit.lift_ι hlim
    have hed : e ≫ d = u := by
      rw [← cancel_mono i, Category.assoc, hdi, hsq]
    refine ⟨d, ⟨hed, hdi⟩, fun d' ⟨_, hd'i⟩ => ?_⟩
    rw [← cancel_mono i, hd'i, hdi]
