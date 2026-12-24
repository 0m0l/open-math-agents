import OMAStatements.S_mo_137527
import Mathlib
namespace OMA_H_O
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_137527
lemma ex {X Y W : Scheme.{0}} (f : X ⟶ Y) [Flat f] [QuasiCompact f] [Surjective f] (k : X ⟶ W)
    (h : pullback.fst f f ≫ k = pullback.snd f f ≫ k) : ∃ d : Y ⟶ W, f ≫ d = k := by
  have hh : ∀ {Z : Scheme.{0}} (g₁ g₂ : Z ⟶ X), g₁ ≫ f = g₂ ≫ f → g₁ ≫ k = g₂ ≫ k := by
    intro Z g₁ g₂ h'
    have := congrArg (fun t => pullback.lift g₁ g₂ h' ≫ t) h
    rw [← Category.assoc, ← Category.assoc] at this
    erw [pullback.lift_fst, pullback.lift_snd] at this
    exact this
  exact ⟨EffectiveEpi.desc f k hh, EffectiveEpi.fac f k hh⟩
lemma bwd {X Y Z T : Scheme.{0}} (f : X ⟶ Y) [Flat f] [QuasiCompact f] [Surjective f]
    (g : X ⟶ Z) (q : Z ⟶ T) (h : QuotientMap f g q) : ∃ u : Y ⟶ T, IsPushout f g u q := by
  have : Epi f := inferInstance
  obtain ⟨h1, h2⟩ := h
  obtain ⟨u, hu⟩ := ex f (g ≫ q) h1
  have key : ∀ s : PushoutCocone f g, ∃! d : T ⟶ s.pt, q ≫ d = s.inr := by
    intro s
    apply h2
    unfold Equalizes
    rw [← s.condition, pullback.condition_assoc]
  refine ⟨u, ⟨⟨hu⟩, ⟨PushoutCocone.IsColimit.mk hu (fun s => (key s).choose) ?_ ?_ ?_⟩⟩⟩
  · intro s
    rw [← cancel_epi f, reassoc_of% hu, (key s).choose_spec.1, s.condition]
  · intro s
    exact (key s).choose_spec.1
  · intro s m _ hm
    exact (key s).choose_spec.2 m hm
end OMA_H_O
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_137527 in
theorem OMA.solution : type_of% @OMA.S_mo_137527.main := by
  intro X Y Z T f _ _ _ g q
  refine ⟨⟨?_, OMA_H_O.bwd f g q⟩, ?_⟩
  · rintro ⟨u, hu⟩
    have : Epi f := inferInstance
    refine ⟨?_, ?_⟩
    · unfold Equalizes
      rw [← hu.w, pullback.condition_assoc]
    · intro W v hv
      obtain ⟨d, hd⟩ := OMA_H_O.ex f (g ≫ v) hv
      refine ⟨hu.desc d v hd, hu.inr_desc _ _ _, ?_⟩
      intro m hm
      apply hu.hom_ext
      · rw [hu.inl_desc, ← cancel_epi f, hu.w_assoc, hm, hd]
      · rw [hu.inr_desc]; exact hm
  · intro _ _ _ e he h1 h2
    have : Epi q := inferInstance
    apply OMA_H_O.bwd
    refine ⟨?_, ?_⟩
    · unfold Equalizes
      rw [← reassoc_of% h1, ← reassoc_of% h2, pullback.condition]
    · intro W v hv
      unfold Equalizes at hv
      rw [← reassoc_of% h1, ← reassoc_of% h2, cancel_epi] at hv
      obtain ⟨d, hd⟩ := OMA_H_O.ex q v hv
      refine ⟨d, hd, ?_⟩
      intro m hm
      rw [← cancel_epi q, hd]; exact hm
