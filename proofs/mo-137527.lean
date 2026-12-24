import OMAStatements.S_mo_137527

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_137527

namespace OMA_Helpers

lemma descend {X Y W : Scheme.{0}} (f : X ⟶ Y) [EffectiveEpi f] (v : X ⟶ W)
    (h : pullback.fst f f ≫ v = pullback.snd f f ≫ v) :
    ∃! d : Y ⟶ W, f ≫ d = v := by
  have H : ∀ {A : Scheme.{0}} (a b : A ⟶ X), a ≫ f = b ≫ f → a ≫ v = b ≫ v := by
    intro A a b hab
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
      congrArg (fun k => pullback.lift a b hab ≫ k) h
  exact ⟨EffectiveEpi.desc f v H, EffectiveEpi.fac f v H, EffectiveEpi.uniq f v H⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_137527.main := by
  intro X Y Z T f _ _ _ g q
  have compat {W : Scheme.{0}} {a : Y ⟶ W} {b : Z ⟶ W}
      (w : f ≫ a = g ≫ b) : Equalizes f g b := by
    unfold Equalizes
    rw [← w, pullback.condition_assoc]
  have back : OMA.S_mo_137527.QuotientMap f g q → ∃ u : Y ⟶ T, IsPushout f g u q := by
    rintro ⟨hq, H⟩
    obtain ⟨u, hu, _⟩ := OMA_Helpers.descend f (g ≫ q) hq
    have D (s : PushoutCocone f g) := H s.pt s.inr (compat s.condition)
    refine ⟨u, IsPushout.of_isColimit' ⟨hu⟩ ?_⟩
    refine PushoutCocone.IsColimit.mk hu (fun s => (D s).exists.choose) ?_
      (fun s => (D s).exists.choose_spec) ?_
    · intro s
      apply (cancel_epi f).mp
      rw [← Category.assoc, hu, Category.assoc, (D s).exists.choose_spec, s.condition]
    · intro s m _ hm
      exact (D s).unique hm (D s).exists.choose_spec
  refine ⟨⟨?_, back⟩, ?_⟩
  · rintro ⟨u, p⟩
    refine ⟨compat p.w, ?_⟩
    intro W v hv
    obtain ⟨a, ha, _⟩ := OMA_Helpers.descend f (g ≫ v) hv
    obtain ⟨d, _, hd⟩ := p.exists_desc a v ha
    refine ⟨d, hd, ?_⟩
    intro m hm
    apply p.hom_ext _ (hm.trans hd.symm)
    apply (cancel_epi f).mp
    rw [← Category.assoc, ← Category.assoc, p.w, Category.assoc, Category.assoc, hm, hd]
  · intro _ _ _ e he h₁ h₂
    apply back
    constructor
    · unfold Equalizes
      rw [← Category.assoc, ← Category.assoc, ← h₁, ← h₂, Category.assoc,
        Category.assoc, pullback.condition]
    · intro W v hv
      apply OMA_Helpers.descend q v
      apply (cancel_epi e).mp
      rw [← Category.assoc, ← Category.assoc, h₁, h₂, Category.assoc, Category.assoc]
      exact hv
