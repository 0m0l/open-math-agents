import OMAStatements.S_mo_448985

/-!
Source: https://mathoverflow.net/questions/448985
Credit: @Kay0k1

An exact extension criterion for the composite, not a computation
of the 3-primary stem. Take X and Y to be the 24- and 21-spheres, f the
first based map and theta a representative in the 3-local target Z.
The composite is based null exactly when theta extends over the reduced
mapping cone of f. In particular no choice of theta forces nontriviality
for an unspecified f: a constant f always gives an extension. No assertion
is made that the extension fails for a chosen nonzero stem generator.
-/

open OMA.S_mo_448985

theorem OMA.solution : type_of% @OMA.S_mo_448985.main := by
  intro X Y Z _ _ _ x f g _ hg
  have liftCone (u : X → Y) (H : unitInterval × X → Z) (hc : Continuous H)
      (h0 : ∀ a, H (0,a) = g (u a)) (h1 : ∀ a, H (1,a) = g (u x))
      (hx : ∀ t, H (t,x) = g (u x)) : Extends x u g := by
    let k : Y ⊕ (unitInterval × X) → Z := Sum.elim g H
    have hk : Continuous k := continuous_sum_dom.mpr ⟨hg,hc⟩
    have eq : ∀ a b, Glue x u a b → k a = k b := by
      intro a b h
      cases h with
      | attach a => exact h0 a
      | tip a => exact h1 a
      | axis t => exact hx t
    exact ⟨Quot.lift k eq, continuous_quot_lift eq hk, fun _ => rfl⟩
  refine ⟨⟨?_, ?_⟩, liftCone _ (fun _ => g (f x)) continuous_const
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  · rintro ⟨F,hF,he⟩
    refine ⟨fun p => F (Quot.mk (Glue x f) (.inr p)),
      hF.comp (continuous_quot_mk.comp continuous_inr), ?_, ?_, ?_⟩
    · exact fun a => (congrArg F (Quot.sound (Glue.attach (x := x) (f := f) (a := a)))).trans (he _)
    · exact fun a => (congrArg F (Quot.sound (Glue.tip (x := x) (f := f) (a := a)))).trans (he _)
    · exact fun t => (congrArg F (Quot.sound (Glue.axis (x := x) (f := f) (t := t)))).trans (he _)
  · rintro ⟨H,hc,h0,h1,hx⟩
    exact liftCone f H hc h0 h1 hx
