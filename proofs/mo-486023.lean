import OMAStatements.S_mo_486023
import Mathlib

open CategoryTheory Limits

theorem OMA.epi_of_inl_eq_inr {C : Type*} [Category C] {A B : C} (f : A ⟶ B) [HasPushout f f]
    (h : pushout.inl f f = pushout.inr f f) : Epi f := by
  constructor
  intro Z g k hgk
  have e1 : pushout.inl f f ≫ pushout.desc g k hgk = g := pushout.inl_desc _ _ _
  have e2 : pushout.inr f f ≫ pushout.desc g k hgk = k := pushout.inr_desc _ _ _
  calc g = pushout.inl f f ≫ pushout.desc g k hgk := e1.symm
    _ = pushout.inr f f ≫ pushout.desc g k hgk := by rw [h]
    _ = k := e2

theorem OMA.solution : type_of% @OMA.S_mo_486023.main := by
  intro T _
  constructor
  · intro hB A B f hinj hsurj
    by_contra hall
    push Not at hall
    have hmono : Mono f := by
      apply Functor.mono_of_mono_map T.forget
      exact (CategoryTheory.mono_iff_injective _).2 hinj
    have heq : pushout.inl f f = pushout.inr f f := by
      apply Monad.Algebra.Hom.ext
      ext b
      exact hall b
    have hepi : Epi f := OMA.epi_of_inl_eq_inr f heq
    have hiso : IsIso f := Balanced.isIso_of_mono_of_epi f
    have : IsIso (T.forget.map f) := inferInstance
    exact hsurj ((CategoryTheory.isIso_iff_bijective (T.forget.map f)).1 this).2
  · intro H
    constructor
    intro A B f hmono hepi
    have hm : Mono (T.forget.map f) := inferInstance
    have hinj : Function.Injective f.f := (CategoryTheory.mono_iff_injective _).1 hm
    have heq : pushout.inl f f = pushout.inr f f := by
      rw [← cancel_epi f]
      exact pushout.condition
    have hsurj : Function.Surjective f.f := by
      by_contra hns
      obtain ⟨b, hb⟩ := H f hinj hns
      exact hb (by rw [heq])
    have : IsIso (T.forget.map f) :=
      (CategoryTheory.isIso_iff_bijective (T.forget.map f)).2 ⟨hinj, hsurj⟩
    exact isIso_of_reflects_iso f T.forget
