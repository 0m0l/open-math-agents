import OMAStatements.S_mo_282136

open OMA.S_mo_282136
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open scoped MonoidalClosed

noncomputable section

private def rep {V M : Type*} [Category* V] [MonoidalCategory V] [MonoidalClosed V]
    [Category* M] [EnrichedOrdinaryCategory V M] (P : M) : EnrichedFunctor V M V where
  obj X := P ⟶[V] X
  map X Y := MonoidalClosed.curry (eComp V P X Y)
  map_id X := by
    change eId V X ≫ MonoidalClosed.curry (eComp V P X X) = MonoidalClosed.id _
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, MonoidalClosed.id_eq, uncurry_curry]
    simpa only [Category.comp_id] using (Iso.inv_comp_eq (ρ_ (P ⟶[V] X))).mp (e_comp_id V P X)
  map_comp X Y Z := by
    change eComp V X Y Z ≫ MonoidalClosed.curry (eComp V P X Z) =
      (MonoidalClosed.curry (eComp V P X Y) ⊗ₘ MonoidalClosed.curry (eComp V P Y Z)) ≫
        MonoidalClosed.comp _ _ _
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, comp_eq, uncurry_curry,
      compTranspose_eq, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq, uncurry_curry]
    simp only [Functor.id_obj]
    rw [← uncurry_eq, uncurry_curry]
    exact (e_assoc V P X Y Z).symm

theorem OMA.solution : type_of% @OMA.S_mo_282136.main := by
  classical
  intro V₀ cV₀ mV₀ monV₀ M₀ cM₀ mM₀ eM₀ V cV monV clV M cM eM zM LV hLV LM hLM ι G hG detects
  let P := ∐ G
  let F := rep (V := V) P
  refine ⟨F, ⟨?_⟩⟩
  intro X Y f hf
  let E := (ForgetEnrichment.equiv (V := V) (D := M)).functor
  let H := (ForgetEnrichment.equiv (V := V) (D := V)).functor
  let g := E.map f
  have hg : IsIso (H.map (F.forget.map f)) := inferInstance
  have he : H.map (F.forget.map f) = eHomWhiskerLeft V P g := by
    change uncurry' (ForgetEnrichment.homTo V f ≫ MonoidalClosed.curry
      (eComp V P (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y))) = _
    rw [uncurry', uncurry_natural_left, uncurry_curry]
    have hh : eHomEquiv V g = ForgetEnrichment.homTo V f := by
      change (eHomEquiv V (X := ForgetEnrichment.to V X) (Y := ForgetEnrichment.to V Y))
        ((eHomEquiv V).symm (ForgetEnrichment.homTo V f)) = _
      exact Equiv.apply_symm_apply _ _
    rw [eHomWhiskerLeft, hh]
    rfl
  rw [he] at hg
  letI : IsIso (eHomWhiskerLeft V P g) := hg
  have hcomp (a : P ⟶ E.obj X) :
      eHomEquiv V (a ≫ g) = eHomEquiv V a ≫ eHomWhiskerLeft V P g := by
    rw [eHomEquiv_comp, eHomWhiskerLeft, unitors_inv_equal,
      rightUnitor_inv_comp_tensorHom_assoc]
  have hj : Function.Bijective (fun a : P ⟶ E.obj X => a ≫ g) := by
    constructor
    · intro a b hab
      apply (eHomEquiv V).injective
      apply (cancel_mono (eHomWhiskerLeft V P g)).mp
      change a ≫ g = b ≫ g at hab
      rw [← hcomp, ← hcomp, hab]
    · intro b
      let a := (eHomEquiv V).symm (eHomEquiv V b ≫ inv (eHomWhiskerLeft V P g))
      refine ⟨a, (eHomEquiv V).injective ?_⟩
      rw [hcomp]
      simp [a]
  haveI : IsIso g := detects g (fun j => by
    constructor
    · intro a b hab
      have hh : Sigma.π G j ≫ a = Sigma.π G j ≫ b := hj.1 (by
        simp only [Category.assoc, hab])
      have hh' := congrArg (fun k => Sigma.ι G j ≫ k) hh
      simpa [← Category.assoc] using hh'
    · intro b
      obtain ⟨a, ha⟩ := hj.2 (Sigma.π G j ≫ b)
      refine ⟨Sigma.ι G j ≫ a, ?_⟩
      simp only [Category.assoc, ha, Sigma.ι_π_eq_id_assoc])
  exact isIso_of_reflects_iso f E
