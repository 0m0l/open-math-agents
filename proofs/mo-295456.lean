import OMAStatements.S_mo_295456

open OMA.S_mo_295456

theorem OMA.solution : type_of% @OMA.S_mo_295456.main := by
  classical
  intro X _ I F hI hF hlocal
  let U := interior (F ∪ Iᶜ)
  have hU : IsOpen U := isOpen_interior
  have hinside {x : X} (hxI : x ∈ I) (hxF : x ∈ F) : x ∈ U := by
    obtain ⟨δ, hδ, hball⟩ := hlocal x hxI
    refine interior_maximal (t := Metric.ball x δ) ?_ Metric.isOpen_ball
      (Metric.mem_ball_self hδ)
    intro y hy
    by_cases hyI : y ∈ I
    · exact Or.inl (not_not.mp (fun hyF => hball y hyI (Metric.mem_ball.mp hy) hyF hxF))
    · exact Or.inr hyI
  have houtside {x : X} (hxI : x ∈ I) (hxU : x ∈ U) : x ∈ F :=
    (interior_subset hxU).resolve_right (fun hx => hx hxI)
  have hcover : I ⊆ U ∪ Fᶜ := by
    intro x hxI
    by_cases hxF : x ∈ F
    · exact Or.inl (hinside hxI hxF)
    · exact Or.inr hxF
  have hdichotomy : F ∩ I = ∅ ∨ I ⊆ F := by
    by_cases h : I ⊆ F
    · exact Or.inr h
    · left
      obtain ⟨y, hyI, hyF⟩ := Set.not_subset.mp h
      refine Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
      obtain ⟨z, hzI, hzU, hzF⟩ :=
        hI U Fᶜ hU hF.isOpen_compl hcover ⟨x, hx.2, hinside hx.2 hx.1⟩ ⟨y, hyI, hyF⟩
      exact hzF (houtside hzI hzU)
  refine ⟨⟨U, hU, ?_⟩, hdichotomy, ?_, ?_⟩
  · ext x
    exact ⟨fun hx => ⟨hinside hx.2 hx.1, hx.2⟩, fun hx => ⟨houtside hx.2 hx.1, hx.2⟩⟩
  · rintro ⟨x, hxI, hxF⟩
    exact Set.disjoint_iff_inter_eq_empty.mpr (hdichotomy.resolve_right (fun h => hxF (h hxI)))
  · rintro ⟨x, hxI, hxF⟩
    exact hdichotomy.resolve_left (fun h => Set.eq_empty_iff_forall_notMem.mp h x ⟨hxF, hxI⟩)
