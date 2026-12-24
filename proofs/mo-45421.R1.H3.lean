import OMAReductions.R_mo_45421_R1
import Mathlib

-- Step mo-45421.R1.H3: hypothesis H3 of reduction mo-45421.R1
-- Credit: @timlantin (AI-assisted: Claude Code)
-- H3 := on a one-point ringed space with global sections ℤ, the endomorphism 𝟙 + 𝟙 of the
-- free module F on one generator is a monomorphism and not an isomorphism.
--
-- Proof. F is a coproduct over a one-element type, so the inclusion ι : unit ⟶ F and the
-- projection pr : F ⟶ unit are inverse. Every ring of sections is additively torsion-free:
-- over the whole space it is ℤ, and over the empty open set it is the zero ring by the sheaf
-- condition. Mono: f ≫ (𝟙 + 𝟙) = 0 gives f ≫ pr + f ≫ pr = 0, so f ≫ pr = 0 sectionwise, so
-- f = 0. Not iso: an inverse g gives h = ι ≫ g ≫ pr with h + h = 𝟙 on the unit module;
-- evaluating at 1 over the whole space gives 2a = 1 in ℤ.

namespace OMA.P_mo_45421_R1_H3

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open OMA.S_mo_45421 (ringCatSheaf)

variable (X : SheafedSpace.{1, 0, 0} CommRingCat.{0})

/-- The projection of the free module on one generator onto the unit module. -/
noncomputable def pr :
    SheafOfModules.free (R := ringCatSheaf X) Unit ⟶ SheafOfModules.unit (ringCatSheaf X) :=
  Sigma.desc (fun _ => 𝟙 _)

theorem ι_pr : SheafOfModules.ιFree (R := ringCatSheaf X) () ≫ pr X = 𝟙 _ :=
  Sigma.ι_desc (fun _ : Unit => 𝟙 (SheafOfModules.unit (ringCatSheaf X))) ()

theorem pr_ι : pr X ≫ SheafOfModules.ιFree (R := ringCatSheaf X) () = 𝟙 _ :=
  Sigma.hom_ext _ _ fun ⟨⟩ => (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (ι_pr X)).trans <|
    (Category.id_comp _).trans (Category.comp_id _).symm

/-- Additive torsion-freeness of every ring of sections. -/
theorem ring_tf [Nonempty X] [Subsingleton X] (e : X.presheaf.obj (Opposite.op ⊤) ≃+* ℤ)
    (U : (Opens X)ᵒᵖ) (a : X.presheaf.obj U) (h : a + a = 0) : a = 0 := by
  induction U using Opposite.rec with
  | op U =>
    by_cases hU : U = ⊥
    · subst hU
      have : Subsingleton (X.presheaf.obj (Opposite.op ⊥)) :=
        CommRingCat.subsingleton_of_isTerminal X.sheaf.isTerminalOfEmpty
      exact Subsingleton.elim _ _
    · obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty U).1 hU
      obtain rfl : U = ⊤ := Opens.ext (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
      refine (map_eq_zero_iff e e.injective).1 ?_
      have := congrArg e h
      rw [map_add, map_zero] at this
      omega

end OMA.P_mo_45421_R1_H3

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry in
open OMA.S_mo_45421 (ringCatSheaf) in
open OMA.P_mo_45421_R1_H3 in
theorem OMA.solution : OMA.R_mo_45421_R1.H3 := by
  intro X hne hss e F
  have := hne
  have := hss
  constructor
  · -- injectivity
    apply Preadditive.mono_of_cancel_zero
    intro Z f hf
    have hff : f + f = 0 := by simpa using hf
    have hg : f ≫ pr X = 0 := by
      have hgg : f ≫ pr X + f ≫ pr X = 0 := by
        rw [← Preadditive.add_comp, hff, zero_comp]
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro U
      ext z
      have hz := congrArg (fun k => (k.val.app U) z) hgg
      exact ring_tf X e U _ hz
    rw [← Category.comp_id f, ← pr_ι X, ← Category.assoc, hg, zero_comp]
  · -- not invertible
    intro hiso
    let g := inv (𝟙 F + 𝟙 F)
    have hg : g + g = 𝟙 F := by simpa using IsIso.inv_hom_id (𝟙 F + 𝟙 F)
    let h : SheafOfModules.unit (ringCatSheaf X) ⟶ SheafOfModules.unit (ringCatSheaf X) :=
      SheafOfModules.ιFree (R := ringCatSheaf X) () ≫ g ≫ pr X
    have hh : h + h = 𝟙 _ := by
      show SheafOfModules.ιFree (R := ringCatSheaf X) () ≫ g ≫ pr X +
        SheafOfModules.ιFree (R := ringCatSheaf X) () ≫ g ≫ pr X = 𝟙 _
      rw [← Preadditive.comp_add, ← Preadditive.add_comp, hg, Category.id_comp, ι_pr]
    have h1 := congrArg (fun k => (k.val.app (Opposite.op ⊤))
      (1 : (ringCatSheaf X).obj.obj (Opposite.op ⊤))) hh
    let a : X.presheaf.obj (Opposite.op ⊤) :=
      (h.val.app (Opposite.op ⊤)) (1 : (ringCatSheaf X).obj.obj (Opposite.op ⊤))
    have h3 : e a + e a = 1 := by rw [← map_add, show a + a = 1 from h1, map_one]
    omega
