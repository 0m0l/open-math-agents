import OMAStatements.S_mo_198037

/-!
Proof for MathOverflow 198037: any cone over `f0, f1 : OneCat ⟶ TwoCat` in `Cat.{0, 0}` must
have an empty apex (otherwise evaluating `s.ι ≫ f0 = s.ι ≫ f1` on an object gives `f = t`),
so `EmptyCat` is the equalizer of `f0` and `f1`.
Credit: @yhay81
-/

open CategoryTheory CategoryTheory.Limits OMA.S_mo_198037 in
theorem OMA.solution : type_of% @OMA.S_mo_198037.main := by
  refine ⟨Fork.IsLimit.mk _ ?_ ?_ ?_⟩
  · intro s
    have hempty : ∀ x : s.pt, False := by
      intro x
      have h := congrArg (fun m : s.pt ⟶ TwoCat => m.toFunctor.obj x) s.condition
      change IndiscreteBool.f = IndiscreteBool.t at h
      exact IndiscreteBool.noConfusion h
    exact
      { toFunctor :=
          { obj := fun x => False.elim (hempty x)
            map := fun {x _} _ => False.elim (hempty x)
            map_id := fun x => False.elim (hempty x)
            map_comp := fun {x _ _} _ _ => False.elim (hempty x) } }
  · intro s
    have hempty : ∀ x : s.pt, False := by
      intro x
      have h := congrArg (fun m : s.pt ⟶ TwoCat => m.toFunctor.obj x) s.condition
      change IndiscreteBool.f = IndiscreteBool.t at h
      exact IndiscreteBool.noConfusion h
    apply Cat.ext
    apply Functor.ext
    · intro x; exact False.elim (hempty x)
    · intro x; exact False.elim (hempty x)
  · intro s m _
    have hempty : ∀ x : s.pt, False := by
      intro x
      have h := congrArg (fun m : s.pt ⟶ TwoCat => m.toFunctor.obj x) s.condition
      change IndiscreteBool.f = IndiscreteBool.t at h
      exact IndiscreteBool.noConfusion h
    apply Cat.ext
    apply Functor.ext
    · intro x; exact False.elim (hempty x)
    · intro x; exact False.elim (hempty x)
