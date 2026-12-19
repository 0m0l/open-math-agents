import OMAStatements.S_mo_433971
-- Forward: limit.post is an iso, so composing with it is the bijection Iso.homToEquiv.
-- Backward: the presentable objects form a strong generator, so injectivity gives Mono and surjectivity then IsIso.
open CategoryTheory Limits
theorem OMA.solution : type_of% @OMA.S_mo_433971.main := fun _ D _ _ _ κ _ _ _ _ F =>
  ⟨fun _ _ _ K _ _ => (asIso (limit.post K F)).homToEquiv.bijective, fun h => ⟨⟨fun {K} =>
    have g := (isCardinalFilteredGenerator_isCardinalPresentable D κ).isStrongGenerator
    have := (g.1.mono_iff _).2 (h _ K · · |>.1)
    have := g.isIso_of_mono _ (h _ K · · |>.2)
    preservesLimit_of_isIso_post _ _⟩⟩⟩
