import OMAStatements.S_mo_402557
import Mathlib

open CategoryTheory FirstOrder FirstOrder.Language

theorem OMA.solution : type_of% @OMA.S_mo_402557.main := by
  intro σ τ S T C D F
  constructor
  · rintro ⟨Γ, hΓ⟩ U M hM
    rw [hΓ]
    show (M.model : Type _) ⊨ Γ
    refine ⟨fun φ hφ => ?_⟩
    rw [elementarilyEquivalent_iff] at hM
    rw [← hM φ, Ultraproduct.sentence_realize]
    refine Filter.Eventually.of_forall fun A => ?_
    have h1 : F.obj A ∈ Set.range F.obj := ⟨A, rfl⟩
    rw [hΓ] at h1
    exact h1.realize_of_mem φ hφ
  · intro h
    refine ⟨{φ | ∀ A, ((F.obj A).model : Type _) ⊨ φ}, ?_⟩
    ext M
    constructor
    · rintro ⟨A, rfl⟩
      exact ⟨fun φ hφ => hφ A⟩
    · intro hM
      have hM' : ∀ φ : τ.Sentence, (∀ A, ((F.obj A).model : Type _) ⊨ φ) →
          (M.model : Type _) ⊨ φ := fun φ hφ => hM.realize_of_mem φ hφ
      let f : Filter (OMA.S_mo_402557.Models S C) :=
        { sets := {X | ∃ φ : τ.Sentence, (M.model : Type _) ⊨ φ ∧
              {A | ((F.obj A).model : Type _) ⊨ φ} ⊆ X}
          univ_sets := ⟨⊤, by simp [Sentence.Realize], Set.subset_univ _⟩
          sets_of_superset := fun ⟨φ, h1, h2⟩ hxy => ⟨φ, h1, h2.trans hxy⟩
          inter_sets := fun ⟨φ, h1, h2⟩ ⟨ψ, h3, h4⟩ =>
            ⟨φ ⊓ ψ, by simp only [Sentence.Realize, Formula.realize_inf] at h1 h3 ⊢; exact ⟨h1, h3⟩,
              fun A hA => by
                simp only [Set.mem_ofPred_eq, Sentence.Realize, Formula.realize_inf] at hA
                exact ⟨h2 hA.1, h4 hA.2⟩⟩ }
      have hmem : ∀ φ : τ.Sentence, (M.model : Type _) ⊨ φ →
          {A | ((F.obj A).model : Type _) ⊨ φ} ∈ f := fun φ hφ => ⟨φ, hφ, subset_rfl⟩
      have hne : f.NeBot := by
        refine ⟨fun hbot => ?_⟩
        have h0 : (∅ : Set (OMA.S_mo_402557.Models S C)) ∈ f := hbot ▸ Filter.mem_bot
        obtain ⟨φ, h1, h2⟩ := h0
        have h3 : (M.model : Type _) ⊨ φ.not := hM' _ fun A => by
          rw [Sentence.realize_not]
          exact fun hA => h2 hA
        rw [Sentence.realize_not] at h3
        exact h3 h1
      refine h (Ultrafilter.of f) M ?_
      rw [elementarilyEquivalent_iff]
      intro φ
      rw [Ultraproduct.sentence_realize]
      constructor
      · intro hev
        by_contra hn
        have h3 : (M.model : Type _) ⊨ φ.not := by rw [Sentence.realize_not]; exact hn
        have h4 := Ultrafilter.of_le f (hmem _ h3)
        obtain ⟨A, hA1, hA2⟩ := (hev.and h4).exists
        rw [Sentence.realize_not] at hA2
        exact hA2 hA1
      · intro hφ
        exact Ultrafilter.of_le f (hmem _ hφ)
