import OMAStatements.S_mo_404902
import Mathlib.Order.Minimal
import Mathlib.Order.GaloisConnection.Basic

open OMA.S_mo_404902
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_404902

lemma epi_iff_image_top {C : Type*} [Category C] [Abelian C]
    {X Y : C} (f : X ⟶ Y) (P : Subobject X) :
    Epi (P.arrow ≫ f) ↔ (Subobject.«exists» f).obj P = ⊤ := by
  let F := Subobject.imageFactorisation f P
  have hm : F.F.m = ((Subobject.«exists» f).obj P).arrow := by
    rfl
  have he : Epi F.F.e := by
    rw [← IsImage.e_isoExt_hom (Image.isImage (P.arrow ≫ f)) F.isImage]
    change Epi (factorThruImage (P.arrow ≫ f) ≫ _)
    infer_instance
  let e : (P : C) ⟶ ((Subobject.«exists» f).obj P : C) := F.F.e
  haveI : Epi e := he
  have hfac : e ≫ ((Subobject.«exists» f).obj P).arrow = P.arrow ≫ f := F.F.fac
  rw [← hfac]
  constructor
  · intro h
    letI : Epi (e ≫ ((Subobject.«exists» f).obj P).arrow) := h
    letI : Epi ((Subobject.«exists» f).obj P).arrow :=
      epi_of_epi e ((Subobject.«exists» f).obj P).arrow
    haveI := isIso_of_mono_of_epi ((Subobject.«exists» f).obj P).arrow
    exact Subobject.eq_top_of_isIso_arrow _
  · intro h
    haveI : IsIso ((Subobject.«exists» f).obj P).arrow :=
      (Subobject.isIso_arrow_iff_eq_top _).2 h
    infer_instance

end OMA.P_mo_404902

open OMA.P_mo_404902

theorem OMA.solution : type_of% @OMA.S_mo_404902.main := by
  classical
  intro C _ _ _ h X Y _ f _
  obtain ⟨A, hne, hdir, hnoeth, hsup⟩ := h X
  let l := (Subobject.«exists» f).obj
  have gc : GaloisConnection l (Subobject.pullback f).obj :=
    (Subobject.existsPullbackAdj f).gc
  obtain ⟨P, hp⟩ := exists_maximalFor_of_wellFoundedGT (· ∈ A) l hne
  have hbound : ∀ Q ∈ A, l Q ≤ l P := by
    intro Q hQ
    obtain ⟨R, hR, hPR, hQR⟩ := hdir P hp.prop Q hQ
    exact (gc.monotone_l hQR).trans (hp.2 hR (gc.monotone_l hPR))
  have ht : l ⊤ = ⊤ :=
    (epi_iff_image_top f ⊤).1 inferInstance
  have hPt : l P = ⊤ := by
    apply top_unique
    rw [← ht, ← hsup, gc.l_sSup]
    exact iSup_le fun Q => iSup_le (hbound Q)
  exact ⟨P, hnoeth P hp.prop, (epi_iff_image_top f P).2 hPt⟩
