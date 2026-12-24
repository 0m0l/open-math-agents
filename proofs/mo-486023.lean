import OMAStatements.S_mo_486023
import Mathlib

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_486023.main := by
  intro T _
  constructor
  · intro hbal A B f hinj hns
    by_contra hcon
    push_neg at hcon
    have heq : pushout.inl f f = pushout.inr f f := by
      apply Monad.Algebra.Hom.ext
      exact ConcreteCategory.hom_ext _ _ hcon
    haveI : Epi f := ⟨fun g h w => by
      have h1 : pushout.inl f f ≫ pushout.desc g h w = g := pushout.inl_desc _ _ _
      have h2 : pushout.inr f f ≫ pushout.desc g h w = h := pushout.inr_desc _ _ _
      exact h1.symm.trans ((congrArg (fun k => k ≫ pushout.desc g h w) heq).trans h2)⟩
    haveI hm : Mono (T.forget.map f) := (mono_iff_injective (T.forget.map f)).mpr hinj
    haveI : Mono f := T.forget.mono_of_mono_map hm
    haveI := hbal.isIso_of_mono_of_epi f
    have hiso : IsIso (T.forget.map f) := inferInstance
    exact hns ((isIso_iff_bijective (T.forget.map f)).mp hiso).2
  · intro hcond
    refine ⟨fun {A B} f _ _ => ?_⟩
    have hmono : Mono (T.forget.map f) := inferInstance
    have hinj : Function.Injective f.f := (mono_iff_injective (T.forget.map f)).mp hmono
    have hsurj : Function.Surjective f.f := by
      by_contra hns
      obtain ⟨b, hb⟩ := hcond f hinj hns
      have heq : pushout.inl f f = pushout.inr f f := (cancel_epi f).mp pushout.condition
      exact hb (by rw [heq])
    haveI : IsIso (T.forget.map f) := (isIso_iff_bijective (T.forget.map f)).mpr ⟨hinj, hsurj⟩
    exact isIso_of_reflects_iso f T.forget
