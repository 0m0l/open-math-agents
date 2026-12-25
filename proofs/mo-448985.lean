import OMAStatements.S_mo_448985

open OMA.S_mo_448985

theorem OMA.solution : type_of% @OMA.S_mo_448985.main := by
  intro X Y Z _ _ _ x f g _ hg
  have extend (k : X → Y) (H : unitInterval × X → Z) (hc : Continuous H)
      (h0 : ∀ a, H (0,a) = g (k a)) (h1 : ∀ a, H (1,a) = g (k x))
      (hx : ∀ t, H (t,x) = g (k x)) : Extends x k g := by
    have respect : ∀ a b, Glue x k a b → Sum.elim g H a = Sum.elim g H b := by
      intro a b hab
      cases hab with
      | attach u => exact h0 u
      | tip u => exact h1 u
      | axis t => exact hx t
    exact ⟨Quot.lift (Sum.elim g H) respect, continuous_quot_lift respect (hg.sumElim hc),
      fun _ => rfl⟩
  refine ⟨⟨?_, ?_⟩, extend (fun _ => f x) (fun _ => g (f x)) continuous_const
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  · rintro ⟨F, hF, he⟩
    refine ⟨fun p => F (Quot.mk (Glue x f) (.inr p)),
      hF.comp (continuous_quot_mk.comp continuous_inr), ?_, ?_, ?_⟩
    · exact fun a => (congrArg F (Quot.sound (Glue.attach a))).trans (he (f a))
    · exact fun a => (congrArg F (Quot.sound (Glue.tip a))).trans (he (f x))
    · exact fun t => (congrArg F (Quot.sound (Glue.axis t))).trans (he (f x))
  · rintro ⟨H, hc, h0, h1, hx⟩
    exact extend f H hc h0 h1 hx
