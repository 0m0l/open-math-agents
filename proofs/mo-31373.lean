import OMAStatements.S_mo_31373

theorem OMA.solution : type_of% @OMA.S_mo_31373.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _ f
    constructor
    · rintro ⟨hc, hs, h⟩
      refine ⟨hc, hs, fun s hsf => ?_⟩
      have h1 : closure (Set.range s) = Set.univ := by
        apply h _ isClosed_closure
        apply Set.eq_univ_of_forall
        intro y
        exact ⟨s y, subset_closure ⟨y, rfl⟩, hsf y⟩
      exact dense_iff_closure_eq.2 h1
    · rintro ⟨hc, hs, h⟩
      refine ⟨hc, hs, fun C hC hCu => ?_⟩
      have hex : ∀ y : Y, ∃ x, x ∈ C ∧ f x = y := by
        intro y
        have : y ∈ f '' C := by rw [hCu]; exact Set.mem_univ y
        exact this
      choose s hsC hsf using hex
      have hd : DenseRange s := h s hsf
      have hsub : Set.range s ⊆ C := by
        rintro _ ⟨y, rfl⟩
        exact hsC y
      have h2 : closure (Set.range s) ⊆ C := hC.closure_subset_iff.2 hsub
      rw [dense_iff_closure_eq.1 hd] at h2
      exact Set.eq_univ_of_univ_subset h2
  · intro X Y _ _ _ f s hq hs hsf
    obtain ⟨hc, _, h⟩ := hq
    have hcl : IsClosed {x : X | s (f x) = x} := isClosed_eq (hs.comp hc) continuous_id
    have himg : f '' {x : X | s (f x) = x} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      refine ⟨s y, ?_, hsf y⟩
      show s (f (s y)) = s y
      rw [hsf y]
    have hu := h _ hcl himg
    intro x
    have : x ∈ {x : X | s (f x) = x} := by rw [hu]; exact Set.mem_univ x
    exact this
  · refine ⟨Bool, Bool, ⊥, ⊤, id, ⟨?_, Function.surjective_id, ?_⟩, ?_⟩
    · exact continuous_top
    · intro C _ hC
      rw [Set.image_id] at hC
      exact hC
    · intro hcm
      have h1 : @IsClosed Bool ⊥ {true} := ⟨trivial⟩
      have h2 := hcm {true} h1
      rw [Set.image_id] at h2
      have h3 : @IsOpen Bool ⊤ ({true}ᶜ : Set Bool) := h2.1
      rcases (TopologicalSpace.isOpen_top_iff _).1 h3 with h4 | h4
      · have : false ∈ ({true}ᶜ : Set Bool) := by simp
        rw [h4] at this
        exact this
      · have : true ∈ ({true}ᶜ : Set Bool) := by rw [h4]; exact Set.mem_univ _
        exact this rfl
