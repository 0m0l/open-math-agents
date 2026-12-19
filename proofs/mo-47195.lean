import OMAStatements.S_mo_47195
import Mathlib

namespace OMA.Aux47195
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped nonZeroDivisors
variable {R : Type} [CommRing R] [IsDomain R]
abbrev Idx (R : Type) [CommRing R] := Finset R⁰
def den (i : Idx R) : R := ∏ a ∈ i, (a : R)
lemma den_ne (i : Idx R) : den i ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun a _ => nonZeroDivisors.ne_zero a.2)
abbrev At (i : Idx R) := Localization.Away (den i)
noncomputable def trans {i j : Idx R} (h : i ≤ j) : At i →+* At j :=
  IsLocalization.Away.lift (den i) (g := algebraMap R (At j))
    (IsLocalization.Away.isUnit_of_dvd (den j) (Finset.prod_dvd_prod_of_subset i j _ h))
@[simp] lemma trans_base {i j : Idx R} (h : i ≤ j) (a : R) :
    trans h (algebraMap R (At i) a) = algebraMap R (At j) a :=
  IsLocalization.Away.lift_eq _ _ _
noncomputable abbrev rings (R : Type) [CommRing R] [IsDomain R] : Idx R ⥤ CommRingCat where
  obj i := .of (At i)
  map f := CommRingCat.ofHom (trans (leOfHom f))
  map_id i := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (den i))
    ext a
    exact trans_base (i := i) (j := i) le_rfl a
  map_comp {i j k} f g := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (den i))
    apply RingHom.ext
    intro a
    change trans (leOfHom (f ≫ g)) (algebraMap R (At i) a) = trans (leOfHom g) (trans (leOfHom f) (algebraMap R (At i) a))
    simp
noncomputable def intoFrac (i : Idx R) : At i →+* FractionRing R :=
  IsLocalization.Away.lift (den i) (g := algebraMap R (FractionRing R))
    (isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_eq_zero_iff.not.mpr (den_ne i)))
@[simp] lemma frac_base (i : Idx R) (a : R) :
    intoFrac i (algebraMap R (At i) a) = algebraMap R (FractionRing R) a :=
  IsLocalization.Away.lift_eq _ _ _
noncomputable abbrev fractions (R : Type) [CommRing R] [IsDomain R] : Cocone (rings R) where
  pt := .of (FractionRing R)
  ι := { app := fun i => CommRingCat.ofHom (intoFrac i)
         naturality := by
           intro i j h
           apply CommRingCat.hom_ext
           apply IsLocalization.ringHom_ext (Submonoid.powers (den i))
           apply RingHom.ext
           intro a
           change intoFrac j (trans (leOfHom h) (algebraMap R (At i) a)) = intoFrac i (algebraMap R (At i) a)
           simp }
noncomputable def atBase (c : Cocone (rings R)) (i : Idx R) : R →+* c.pt :=
  (c.ι.app i).hom.comp (algebraMap R (At i))
lemma bases_eq (c : Cocone (rings R)) (i : Idx R) : atBase c i = atBase c ∅ := by
  apply RingHom.ext
  intro a
  have hh := congrArg (fun g => (g : (rings R).obj ∅ ⟶ c.pt).hom (algebraMap R (At ∅) a))
    (c.w (homOfLE (show (∅ : Idx R) ≤ i from Finset.empty_subset i)))
  simpa [atBase, rings, CommRingCat.comp_apply] using hh
lemma units_atBase (c : Cocone (rings R)) (a : R⁰) : IsUnit (atBase c ∅ a) := by
  classical
  rw [← bases_eq c {a}]
  apply IsUnit.map (c.ι.app {a}).hom
  have hd : den ({a} : Idx R) = (a : R) := by simp [den]
  exact IsLocalization.Away.isUnit_of_dvd (den ({a} : Idx R)) (by rw [hd])
noncomputable def fractionColimit (R : Type) [CommRing R] [IsDomain R] :
    IsColimit (fractions R) where
  desc c := CommRingCat.ofHom (IsLocalization.lift (S := FractionRing R) (units_atBase c))
  fac c i := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (den i))
    apply RingHom.ext
    intro a
    change IsLocalization.lift (S := FractionRing R) _ (intoFrac i _) = atBase c i a
    rw [frac_base, IsLocalization.lift_eq, bases_eq c i]
  uniq c f hf := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext R⁰
    apply RingHom.ext
    intro a
    have he := congrArg (fun g => (g : (rings R).obj ∅ ⟶ c.pt).hom (algebraMap R (At ∅) a)) (hf ∅)
    change f.hom (intoFrac ∅ (algebraMap R (At ∅) a)) = atBase c ∅ a at he
    rw [frac_base] at he
    change f.hom (algebraMap R (FractionRing R) a) = IsLocalization.lift _ _
    rw [IsLocalization.lift_eq]
    exact he
noncomputable abbrev spaces (R : Type) [CommRing R] [IsDomain R] :=
  (rings R).op ⋙ Scheme.Spec
noncomputable abbrev baseScheme (R : Type) [CommRing R] := Scheme.Spec.obj (Opposite.op (CommRingCat.of R))
noncomputable abbrev projection (i : Idx R) := Spec.map (CommRingCat.ofHom (algebraMap R (At i)))
noncomputable abbrev genericMap (R : Type) [CommRing R] [IsDomain R] :=
  Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))
noncomputable def spaceMaps (R : Type) [CommRing R] [IsDomain R] :
    spaces R ⟶ (Functor.const _).obj (baseScheme R) where
  app i := projection i.unop
  naturality {i j} h := by
    change Spec.map _ ≫ Spec.map _ = _ ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact trans_base (leOfHom h.unop)
noncomputable abbrev genericCone (R : Type) [CommRing R] [IsDomain R] :=
  Scheme.Spec.mapCone (fractions R).op
lemma generic_over (i : (Idx R)ᵒᵖ) :
    (genericCone R).π.app i ≫ (spaceMaps R).app i = genericMap R := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (frac_base i.unop)
noncomputable def genericLimit (R : Type) [CommRing R] [IsDomain R] :
    IsLimit (genericCone R) := isLimitOfPreserves _ (fractionColimit R).op
variable {X Y : Scheme} (x : X ⟶ baseScheme R) (y : Y ⟶ baseScheme R)
noncomputable abbrev overD :=
  Over.lift (spaces R) (spaceMaps R)
noncomputable abbrev overC :=
  Over.liftCone (spaces R) (spaceMaps R) (genericCone R) (genericMap R) generic_over
noncomputable abbrev geomD (x : X ⟶ baseScheme R) :=
  (overD (R := R) ⋙ Over.pullback x) ⋙ Over.forget X
noncomputable abbrev geomC (x : X ⟶ baseScheme R) :=
  (Over.forget X).mapCone ((Over.pullback x).mapCone (overC (R := R)))
noncomputable abbrev geomLimit (x : X ⟶ baseScheme R) : IsLimit (geomC x) := by
  classical
  apply isLimitOfPreserves
  apply isLimitOfPreserves
  exact Over.isLimitLiftCone _ _ _ _ _ (genericLimit R)
lemma transition_snd (x : X ⟶ baseScheme R) {i j : (Idx R)ᵒᵖ} (h : i ⟶ j) :
    (geomD x).map h ≫ pullback.snd (projection j.unop) x = pullback.snd (projection i.unop) x :=
  Over.w ((Over.pullback x).map ((overD (R := R)).map h))
lemma cone_snd (x : X ⟶ baseScheme R) (i : (Idx R)ᵒᵖ) :
    (geomC x).π.app i ≫ pullback.snd (projection i.unop) x = pullback.snd (genericMap R) x :=
  Over.w ((Over.pullback x).map ((overC (R := R)).π.app i))
lemma cone_fst (x : X ⟶ baseScheme R) (i : (Idx R)ᵒᵖ) :
    (geomC x).π.app i ≫ pullback.fst (projection i.unop) x =
      pullback.fst (genericMap R) x ≫ Spec.map (CommRingCat.ofHom (intoFrac i.unop)) :=
  pullback.lift_fst _ _ _
noncomputable def toGround (x : X ⟶ baseScheme R) :
    geomD x ⟶ (Functor.const _).obj (baseScheme R) where
  app i := pullback.snd (projection i.unop) x ≫ x
  naturality {i j} f := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x) (transition_snd x f)).trans (Category.comp_id _).symm)
lemma affine_snd {A B S : Scheme} (u : A ⟶ S) (v : B ⟶ S) [IsAffineHom u] :
    IsAffineHom (pullback.snd u v) := @MorphismProperty.IsStableUnderBaseChange.of_isPullback _ _ _ isAffineHom_isStableUnderBaseChange _ _ _ _ _ _ _ _ (IsPullback.of_hasPullback u v) ‹IsAffineHom u›
lemma affine_cancel {A B S : Scheme} (u : A ⟶ B) (v : B ⟶ S) (h₁ : IsAffineHom v)
    (h₂ : IsAffineHom (u ≫ v)) : IsAffineHom u := IsAffineHom.of_comp u v
lemma qs_pull {A B S : Scheme} (u : A ⟶ S) (v : B ⟶ S) [QuasiSeparatedSpace A] [QuasiSeparated v] :
    QuasiSeparatedSpace (pullback u v : Scheme) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.fst u v)
noncomputable def coneMap (x : X ⟶ baseScheme R) (i : (Idx R)ᵒᵖ) :
    pullback (genericMap R) x ⟶ pullback (projection i.unop) x := (geomC x).π.app i
lemma geomTransition (x : X ⟶ baseScheme R) {i j : (Idx R)ᵒᵖ} (h : i ⟶ j) :
    IsAffineHom ((geomD x).map h) := by
  let β := pullback.snd (projection j.unop) x
  have hβ (z : (Idx R)ᵒᵖ) : IsAffineHom (pullback.snd (projection z.unop) x) :=
    affine_snd (projection z.unop) x
  exact affine_cancel _ β (hβ j) ((transition_snd x h).symm ▸ hβ i)
lemma spread [QuasiCompact x] [QuasiSeparated x] [LocallyOfFinitePresentation y]
    (a : pullback (genericMap R) x ⟶ Y)
    (ha : a ≫ y = pullback.snd (genericMap R) x ≫ x) :
    ∃ (i : (Idx R)ᵒᵖ) (b : pullback (projection i.unop) x ⟶ Y),
      coneMap x i ≫ b = a ∧ b ≫ y = pullback.snd (projection i.unop) x ≫ x := by
  classical
  letI {i j : (Idx R)ᵒᵖ} (h : i ⟶ j) : IsAffineHom ((geomD x).map h) := geomTransition x h
  letI (i : (Idx R)ᵒᵖ) : CompactSpace ((geomD x).obj i) := by
    change CompactSpace (pullback (projection i.unop) x : Scheme)
    infer_instance
  letI (i : (Idx R)ᵒᵖ) : QuasiSeparatedSpace ((geomD x).obj i) := qs_pull (projection i.unop) x
  apply Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation (geomD x) (toGround x) y
    (geomC x) (geomLimit x) a
  ext i
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x) (cone_snd x i)).trans ha.symm)
noncomputable abbrev swap (x : X ⟶ baseScheme R) (p : Y ⟶ baseScheme R) := pullbackSymmetry x p
noncomputable def toStage (x : X ⟶ baseScheme R) (i : (Idx R)ᵒᵖ) :
    pullback x (genericMap R) ⟶ pullback x (projection i.unop) :=
  (swap x (genericMap R)).hom ≫ coneMap x i ≫ (swap x (projection i.unop)).inv
lemma toStage_fst (x : X ⟶ baseScheme R) (i : (Idx R)ᵒᵖ) :
    toStage x i ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp only [toStage, Category.assoc, swap, pullbackSymmetry_inv_comp_fst]
  rw [show coneMap x i ≫ pullback.snd _ _ = _ from cone_snd x i,
    pullbackSymmetry_hom_comp_snd]
lemma toStage_snd (x : X ⟶ baseScheme R) (i : (Idx R)ᵒᵖ) :
    toStage x i ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (intoFrac i.unop)) := by
  simp only [toStage, Category.assoc, swap, pullbackSymmetry_inv_comp_snd]
  rw [show coneMap x i ≫ pullback.fst _ _ = _ from cone_fst x i,
    pullbackSymmetry_hom_comp_fst_assoc]

lemma finish [QuasiCompact x] [QuasiSeparated x] [LocallyOfFinitePresentation y]
    (f : pullback x (genericMap R) ⟶ pullback y (genericMap R))
    (hf : f ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ (i : (Idx R)ᵒᵖ) (g : pullback x (projection i.unop) ⟶ pullback y (projection i.unop)),
      g ≫ pullback.snd _ _ = pullback.snd _ _ ∧ toStage x i ≫ g = f ≫ toStage y i := by
  let a := (swap x (genericMap R)).inv ≫ f ≫ pullback.fst _ _
  have ha : a ≫ y = pullback.snd (genericMap R) x ≫ x := by
    dsimp only [a]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc f, hf,
      pullbackSymmetry_inv_comp_snd_assoc, pullback.condition]
  obtain ⟨i, b, hb, hby⟩ := spread x y a ha
  let g : pullback x (projection i.unop) ⟶ pullback y (projection i.unop) :=
    pullback.lift ((swap x (projection i.unop)).hom ≫ b) (pullback.snd _ _) (by
      rw [Category.assoc, hby, pullbackSymmetry_hom_comp_snd_assoc, pullback.condition])
  refine ⟨i, g, pullback.lift_snd _ _ _, pullback.hom_ext ?_ ?_⟩
  · simp only [Category.assoc, g, pullback.lift_fst, toStage_fst]
    simp only [toStage, Category.assoc, Iso.inv_hom_id_assoc, hb, a, Iso.hom_inv_id_assoc]
  · simp only [Category.assoc, g, pullback.lift_snd, toStage_snd, reassoc_of% hf]
end OMA.Aux47195

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.Aux47195
theorem OMA.solution : type_of% @OMA.S_mo_47195.main := by
  intro R _ _ _ X Y x y _ _ _ _ _ _ K toBase f hf
  obtain ⟨i, g, hg, hfg⟩ := finish x y f hf
  refine ⟨den i.unop, den_ne _, intoFrac i.unop, RingHom.ext (frac_base _), ?_⟩
  exact ⟨toStage x i, toStage y i, g, toStage_fst x i, toStage_snd x i,
    toStage_fst y i, toStage_snd y i, hg, hfg⟩
