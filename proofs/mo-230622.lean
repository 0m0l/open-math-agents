import OMAStatements.S_mo_230622
import Mathlib
-- Credit: @pankajarm
-- Counterexample: the trivial action of Z/2 on P^1 with the sign character on O (HYL's example, MO comment 573672).

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace X218


noncomputable def mulSec {X : Scheme.{u}} (M : X.Modules) (r : Γ(X, ⊤)) : M ⟶ M :=
  ⟨{ app := fun U => ModuleCat.ofHom
        ((X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op r) •
          (LinearMap.id : Γ(M, U.unop) →ₗ[Γ(X, U.unop)] Γ(M, U.unop)))
     naturality := by
       intro U V i
       ext x
       have := Scheme.Modules.map_smul M i.unop
         (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op r) x
       refine Eq.trans ?_ (this.symm.trans ?_)
       · rw [← ConcreteCategory.comp_apply (X.presheaf.map _) (X.presheaf.map i.unop.op),
           ← Functor.map_comp]
         rfl
       · rfl }⟩


theorem mulSec_app {X : Scheme.{u}} (M : X.Modules) (r : Γ(X, ⊤)) (U : X.Opens) (x : Γ(M, U)) :
    (mulSec M r).app U x = (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op r) • x := rfl

theorem comp_mulSec {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) (r : Γ(X, ⊤)) :
    φ ≫ mulSec N r = mulSec M r ≫ φ := by
  ext U x
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, mulSec_app,
    Scheme.Modules.Hom.app_smul]

theorem mulSec_comp {X : Scheme.{u}} (M : X.Modules) (r s : Γ(X, ⊤)) :
    mulSec M r ≫ mulSec M s = mulSec M (r * s) := by
  ext U x
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, mulSec_app, smul_smul,
    map_mul]
  rw [mul_comm]

theorem pullback_map_mulSec {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules) (r : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback f).map (mulSec N r) = mulSec _ (f.appTop r) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.unit_naturality]
  ext W x
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, mulSec_app,
    Scheme.Modules.Hom.app_smul, Scheme.Modules.pushforward_map_app]
  change (f.app W (Y.presheaf.map (homOfLE le_top : W ⟶ ⊤).op r)) •
      (show Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ W) from
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W x) =
    (X.presheaf.map (homOfLE le_top : f ⁻¹ᵁ W ⟶ ⊤).op (f.appTop r)) •
      (show Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ W) from
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W x)
  congr 1
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.naturality, ConcreteCategory.comp_apply]
  rfl



abbrev Z0 : Type u := ULift.{u} ℤ
abbrev A2 : Type u := Fin 2 → Z0.{u}

theorem isIdem_sq {B : Type*} [CommRing B] {e : B} (he : IsIdempotentElem e) : e * e = e := he

noncomputable def idemHom {B : Type u} [CommRing B] (e : B) (he : IsIdempotentElem e) :
    A2.{u} →+* B where
  toFun p := ((p 0).down : B) * (1 - e) + ((p 1).down : B) * e
  map_one' := by simp
  map_mul' p q := by
    have h : e * e = e := he
    simp only [Pi.mul_apply, ULift.mul_down, Int.cast_mul]
    linear_combination (-1 : B) * (((p 0).down : B) * (q 0).down - (p 0).down * (q 1).down -
      (p 1).down * (q 0).down + (p 1).down * (q 1).down) * h
  map_zero' := by simp
  map_add' p q := by
    simp only [Pi.add_apply, ULift.add_down, Int.cast_add]
    ring

/-- the idempotent `(0,1)` of `A2` -/
def d1 : A2.{u} := fun i => if i = 0 then 0 else 1

theorem d1_idem : IsIdempotentElem (d1 : A2.{u}) := by
  funext i
  fin_cases i <;> simp [d1]

theorem idemHom_d1 {B : Type u} [CommRing B] (e : B) (he : IsIdempotentElem e) :
    idemHom e he d1 = e := by
  simp [idemHom, d1]

theorem ringHom_A2_ext {B : Type u} [CommRing B] (φ ψ : A2.{u} →+* B) (h : φ d1 = ψ d1) :
    φ = ψ := by
  have key : ∀ p : A2.{u}, p = ((p 0).down : A2.{u}) * (1 - d1) + ((p 1).down : A2.{u}) * d1 := by
    intro p
    funext i
    fin_cases i <;> simp [d1] <;> rfl
  refine RingHom.ext fun p => ?_
  rw [key p]
  simp only [map_add, map_mul, map_sub, map_one, map_intCast, h]


noncomputable abbrev S2 : Scheme.{u} := Spec (CommRingCat.of A2.{u})

noncomputable def idem {T : Scheme.{u}} (f : T ⟶ S2.{u}) : Γ(T, ⊤) :=
  f.appTop ((Scheme.ΓSpecIso (CommRingCat.of A2.{u})).inv d1)

theorem idem_isIdem {T : Scheme.{u}} (f : T ⟶ S2.{u}) : IsIdempotentElem (idem f) := by
  unfold idem
  exact (d1_idem.map ((Scheme.ΓSpecIso (CommRingCat.of A2.{u})).inv ≫ f.appTop).hom)

theorem idem_comp {T T' : Scheme.{u}} (g : T' ⟶ T) (f : T ⟶ S2.{u}) :
    idem (g ≫ f) = g.appTop (idem f) := rfl

noncomputable def pointOf {T : Scheme.{u}} (e : Γ(T, ⊤)) (he : IsIdempotentElem e) : T ⟶ S2.{u} :=
  T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (idemHom e he))

theorem idem_pointOf {T : Scheme.{u}} (e : Γ(T, ⊤)) (he : IsIdempotentElem e) :
    idem (pointOf e he) = e := by
  simp [idem, pointOf, idemHom_d1]

theorem S2_ext {T : Scheme.{u}} (f g : T ⟶ S2.{u}) (h : idem f = idem g) : f = g := by
  apply (ΓSpec.adjunction.homEquiv _ _).symm.injective
  apply Quiver.Hom.unop_inj
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]
  dsimp
  ext1
  exact ringHom_A2_ext _ _ h


noncomputable def toZ (U : Scheme.{u}) : U ⟶ Spec (CommRingCat.of Z0.{u}) :=
  specULiftZIsTerminal.from U

noncomputable def S2map : S2.{u} ⟶ Spec (CommRingCat.of Z0.{u}) :=
  Spec.map (CommRingCat.ofHom (algebraMap Z0.{u} A2.{u}))

noncomputable abbrev RR (U : Scheme.{u}) : Scheme.{u} := pullback (toZ U) S2map

noncomputable abbrev sig (U : Scheme.{u}) : RR U ⟶ U := pullback.fst _ _

noncomputable abbrev sn (U : Scheme.{u}) : RR U ⟶ S2.{u} := pullback.snd _ _

noncomputable def ptR {U T : Scheme.{u}} (a : T ⟶ U) (e : Γ(T, ⊤)) (he : IsIdempotentElem e) :
    T ⟶ RR U :=
  pullback.lift a (pointOf e he) (specULiftZIsTerminal.hom_ext _ _)

@[simp] theorem ptR_sig {U T : Scheme.{u}} (a : T ⟶ U) (e : Γ(T, ⊤)) (he : IsIdempotentElem e) :
    ptR a e he ≫ sig U = a := pullback.lift_fst _ _ _

theorem idem_ptR {U T T' : Scheme.{u}} (g : T' ⟶ T) (a : T ⟶ U) (e : Γ(T, ⊤))
    (he : IsIdempotentElem e) : idem ((g ≫ ptR a e he) ≫ sn U) = g.appTop e := by
  rw [Category.assoc, ptR, pullback.lift_snd, idem_comp, idem_pointOf]

theorem idem_ptR' {U T : Scheme.{u}} (a : T ⟶ U) (e : Γ(T, ⊤))
    (he : IsIdempotentElem e) : idem (ptR a e he ≫ sn U) = e := by
  rw [ptR, pullback.lift_snd, idem_pointOf]

theorem RR_ext {U T : Scheme.{u}} (x y : T ⟶ RR U) (h1 : x ≫ sig U = y ≫ sig U)
    (h2 : idem (x ≫ sn U) = idem (y ≫ sn U)) : x = y :=
  pullback.hom_ext h1 (S2_ext _ _ h2)

def xr {B : Type*} [CommRing B] (e f : B) : B := e + f - 2 * e * f

theorem xr_idem {B : Type*} [CommRing B] {e f : B} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) : IsIdempotentElem (xr e f) := by
  have h1 : e * e = e := he
  have h2 : f * f = f := hf
  show xr e f * xr e f = xr e f
  unfold xr
  linear_combination (1 + 4 * f * f - 4 * f) * h1 + h2


theorem map_xr {B C : Type*} [CommRing B] [CommRing C] (φ : B →+* C) (e f : B) :
    φ (xr e f) = xr (φ e) (φ f) := by
  simp [xr, map_sub, map_add, map_mul, map_ofNat]

noncomputable def ee (U : Scheme.{u}) : U ⟶ RR U := ptR (𝟙 U) 0 IsIdempotentElem.zero

noncomputable def mm (U : Scheme.{u}) : pullback (sig U) (sig U) ⟶ RR U :=
  ptR (pullback.fst (sig U) (sig U) ≫ sig U)
    (xr (idem (pullback.fst (sig U) (sig U) ≫ sn U)) (idem (pullback.snd (sig U) (sig U) ≫ sn U)))
    (xr_idem (idem_isIdem _) (idem_isIdem _))

theorem comp_sig {U T : Scheme.{u}} (a b : T ⟶ RR U) (h : a ≫ sig U = b ≫ sig U) :
    OMA.S_mo_230622.composeArrows (mm U) a b h ≫ sig U = a ≫ sig U := by
  simp only [OMA.S_mo_230622.composeArrows, mm, Category.assoc, ptR_sig]
  rw [← Category.assoc, pullback.lift_fst]

theorem comp_idem {U T : Scheme.{u}} (a b : T ⟶ RR U) (h : a ≫ sig U = b ≫ sig U) :
    idem (OMA.S_mo_230622.composeArrows (mm U) a b h ≫ sn U) =
      xr (idem (a ≫ sn U)) (idem (b ≫ sn U)) := by
  unfold OMA.S_mo_230622.composeArrows mm
  rw [idem_ptR, map_xr, ← idem_comp, ← idem_comp, ← Category.assoc, ← Category.assoc,
    pullback.lift_fst, pullback.lift_snd]

theorem ee_sig (U : Scheme.{u}) : ee U ≫ sig U = 𝟙 U := ptR_sig _ _ _

theorem idem_ee {U T : Scheme.{u}} (g : T ⟶ U) : idem ((g ≫ ee U) ≫ sn U) = 0 := by
  rw [ee, idem_ptR, map_zero]

instance : Etale S2map.{u} := by
  unfold S2map
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  change (algebraMap Z0.{u} A2.{u}).Etale
  rw [RingHom.etale_algebraMap]
  infer_instance


theorem idem_ee1 {U T : Scheme.{u}} (g : T ⟶ U) : idem (g ≫ ee U ≫ sn U) = 0 := by
  rw [← Category.assoc, idem_ee]

theorem idem_ee2 {U T T' : Scheme.{u}} (a : T' ⟶ T) (g : T ⟶ U) :
    idem (a ≫ g ≫ ee U ≫ sn U) = 0 := by
  rw [← Category.assoc, idem_ee1]

theorem xr_zero_left {B : Type*} [CommRing B] (f : B) : xr 0 f = f := by simp [xr]
theorem xr_zero_right {B : Type*} [CommRing B] (f : B) : xr f 0 = f := by simp [xr]
theorem xr_assoc {B : Type*} [CommRing B] (e f g : B) : xr (xr e f) g = xr e (xr f g) := by
  simp only [xr]; ring
theorem xr_self {B : Type*} [CommRing B] {e : B} (he : IsIdempotentElem e) : xr e e = 0 := by
  have h : e * e = e := he
  simp only [xr]; linear_combination (-2 : B) * h

noncomputable def pres {U B : Scheme.{u}} (base : U ⟶ B) : OMA.S_mo_230622.EtalePresentation B where
  U := U
  R := RR U
  base := base
  s := sig U
  t := sig U
  overBase := rfl
  sourceEtale := inferInstance
  targetEtale := inferInstance
  e := ee U
  es := ee_sig U
  et := ee_sig U
  m := mm U
  ms := ptR_sig _ _ _
  mt := (ptR_sig _ _ _).trans pullback.condition
  unitLeft := by
    intro T a
    apply RR_ext
    · rw [comp_sig]; simp [ee_sig]
    · simp only [comp_idem, Category.assoc, idem_ee2, xr_zero_left]
  unitRight := by
    intro T a
    apply RR_ext
    · rw [comp_sig]
    · simp only [comp_idem, Category.assoc, idem_ee2, xr_zero_right]
  assoc := by
    intro T a b c hab hbc
    apply RR_ext
    · rw [comp_sig, comp_sig, comp_sig]
    · rw [comp_idem, comp_idem, comp_idem, comp_idem, xr_assoc]
  inverse := 𝟙 _
  inverseSource := Category.id_comp _
  inverseTarget := Category.id_comp _
  leftInverse := by
    apply RR_ext
    · rw [comp_sig, Category.assoc, ee_sig]; simp
    · rw [comp_idem, idem_ee, Category.id_comp, xr_self (idem_isIdem _)]
  rightInverse := by
    apply RR_ext
    · rw [comp_sig, Category.assoc, ee_sig]; simp
    · rw [comp_idem, idem_ee, Category.id_comp, xr_self (idem_isIdem _)]


noncomputable def mulSecIso {X : Scheme.{u}} (M : X.Modules) (r : (Γ(X, ⊤))ˣ) : M ≅ M where
  hom := mulSec M r
  inv := mulSec M ↑r⁻¹
  hom_inv_id := by rw [mulSec_comp, Units.mul_inv]; ext U x; simp [mulSec_app]
  inv_hom_id := by rw [mulSec_comp, Units.inv_mul]; ext U x; simp [mulSec_app]

theorem conj_mulSec {X : Scheme.{u}} {M N : X.Modules} (I : M ≅ N) (r : Γ(X, ⊤)) :
    I.inv ≫ mulSec M r ≫ I.hom = mulSec N r := by
  rw [← comp_mulSec, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem pullIso_mulSec {U R T : Scheme.{u}} {s : R ⟶ U} (a : T ⟶ R) (L : U.Modules)
    (r : (Γ(R, ⊤))ˣ) :
    (OMA.S_mo_230622.pullIso (s := s) (t := s) a L (mulSecIso _ r)).hom =
      mulSec _ (a.appTop r) := by
  simp only [OMA.S_mo_230622.pullIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    mulSecIso, pullback_map_mulSec]
  exact conj_mulSec _ _

theorem pullbackCongr_trans {X Y : Scheme.{u}} {f g h : X ⟶ Y} (h1 : f = g) (h2 : g = h)
    (h3 : f = h) (L : Y.Modules) :
    ((Scheme.Modules.pullbackCongr h1).app L).hom ≫ ((Scheme.Modules.pullbackCongr h2).app L).hom =
      ((Scheme.Modules.pullbackCongr h3).app L).hom := by
  subst h1 h2
  simp [Scheme.Modules.pullbackCongr]


theorem eps_sq {B : Type*} [CommRing B] {e : B} (he : IsIdempotentElem e) :
    (1 - 2 * e) * (1 - 2 * e) = 1 := by
  have h : e * e = e := he
  linear_combination (4 : B) * h

noncomputable def epsU (U : Scheme.{u}) : (Γ(RR U, ⊤))ˣ where
  val := 1 - 2 * idem (sn U)
  inv := 1 - 2 * idem (sn U)
  val_inv := eps_sq (idem_isIdem _)
  inv_val := eps_sq (idem_isIdem _)

theorem eps_cocycle (U : Scheme.{u}) :
    (pullback.fst (sig U) (sig U)).appTop (epsU U : Γ(RR U, ⊤)) *
      (pullback.snd (sig U) (sig U)).appTop (epsU U : Γ(RR U, ⊤)) =
    (mm U).appTop (epsU U : Γ(RR U, ⊤)) := by
  simp only [epsU, map_sub, map_one, map_mul, map_ofNat]
  rw [← idem_comp, ← idem_comp, ← idem_comp, mm, idem_ptR', xr]
  ring

theorem cocycle_lemma (U : Scheme.{u}) (L : U.Modules)
    (hms : mm U ≫ sig U = pullback.fst (sig U) (sig U) ≫ sig U)
    (hmt : mm U ≫ sig U = pullback.snd (sig U) (sig U) ≫ sig U) :
    OMA.S_mo_230622.pullIso (pullback.fst (sig U) (sig U)) L (mulSecIso _ (epsU U)) ≪≫
      (Scheme.Modules.pullbackCongr (pullback.condition (f := sig U) (g := sig U))).app L ≪≫
      OMA.S_mo_230622.pullIso (pullback.snd (sig U) (sig U)) L (mulSecIso _ (epsU U)) =
    (Scheme.Modules.pullbackCongr hms.symm).app L ≪≫
      OMA.S_mo_230622.pullIso (mm U) L (mulSecIso _ (epsU U)) ≪≫
      (Scheme.Modules.pullbackCongr hmt).app L := by
  apply Iso.ext
  simp only [Iso.trans_hom]
  rw [pullIso_mulSec, pullIso_mulSec, pullIso_mulSec, comp_mulSec, ← Category.assoc,
    mulSec_comp, ← Category.assoc, comp_mulSec, Category.assoc, pullbackCongr_trans,
    eps_cocycle]

noncomputable def lineB {B : Scheme.{u}} {U : Scheme.{u}} (base : U ⟶ B) :
    OMA.S_mo_230622.DescendingLineBundle (pres base) where
  L := SheafOfModules.unit U.ringCatSheaf
  isLine := by
    intro x
    exact ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩
  α := mulSecIso _ (epsU U)
  cocycle := cocycle_lemma U _ (ptR_sig _ _ _) ((ptR_sig _ _ _).trans pullback.condition)

theorem unitId_inj {X : Scheme.{u}} (L : X.Modules) (V : X.Opens) (a : Γ(L, V))
    (h : ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app L).app V a = 0) :
    a = 0 := by
  have key := CategoryTheory.unit_conjugateEquiv Adjunction.id
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)) (Scheme.Modules.pullbackId X).hom L
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at key
  have := congrArg (fun φ => (Scheme.Modules.Hom.app φ V) a) key
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at this
  rw [h, map_zero] at this
  exact this

theorem iso_app_inv_eq_zero {X : Scheme.{u}} {M N : X.Modules} (φ : M ≅ N) (W : X.Opens)
    (z : Γ(N, W)) (h : φ.inv.app W z = 0) : z = 0 := by
  have : φ.hom.app W (φ.inv.app W z) = z := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, φ.inv_hom_id]
    rfl
  rw [← this, h, map_zero]

theorem unitEq_inj {X : Scheme.{u}} (f : X ⟶ X) (hf : f = 𝟙 X) (L : X.Modules) (V : X.Opens)
    (a : Γ(L, V))
    (h : ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app V a = 0) :
    a = 0 := by
  subst hf
  exact unitId_inj L V a h

theorem unitComp_inj {X Y : Scheme.{u}} (j : X ⟶ Y) (σ : Y ⟶ X) (hj : j ≫ σ = 𝟙 X)
    (L : X.Modules) (V : X.Opens) (a : Γ(L, V))
    (h : ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
      ((Scheme.Modules.pullback σ).obj L)).app (σ ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction σ).unit.app L).app V a) = 0) :
    a = 0 := by
  have key := CategoryTheory.unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction σ).comp
      (Scheme.Modules.pullbackPushforwardAdjunction j))
    (Scheme.Modules.pullbackPushforwardAdjunction (j ≫ σ)) (Scheme.Modules.pullbackComp j σ).inv L
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at key
  have := congrArg (fun φ => (Scheme.Modules.Hom.app φ V) a) key
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforward_map_app] at this
  erw [h] at this
  apply unitEq_inj (j ≫ σ) hj L V a
  exact iso_app_inv_eq_zero ((Scheme.Modules.pullbackComp j σ).app L) ((j ≫ σ) ⁻¹ᵁ V) _
    this.symm

noncomputable def jj (U : Scheme.{u}) : U ⟶ RR U := ptR (𝟙 U) 1 IsIdempotentElem.one

theorem jj_eps (U : Scheme.{u}) : (jj U).appTop (epsU U : Γ(RR U, ⊤)) = -1 := by
  simp only [epsU, map_sub, map_one, map_mul, map_ofNat]
  rw [← idem_comp, jj, idem_ptR']
  ring

theorem unit_smul_global {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules) (r : Γ(Y, ⊤))
    (W : Y.Opens) (x : Γ(N, W)) :
    (show Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ W) from
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W
        (Y.presheaf.map (homOfLE le_top : W ⟶ ⊤).op r • x)) =
    (X.presheaf.map (homOfLE le_top : f ⁻¹ᵁ W ⟶ ⊤).op (f.appTop r)) •
      (show Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ W) from
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W x) := by
  have e1 := Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N)
    (Y.presheaf.map (homOfLE le_top : W ⟶ ⊤).op r) x
  refine e1.trans ?_
  change (f.app W (Y.presheaf.map (homOfLE le_top : W ⟶ ⊤).op r)) •
      (show Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ W) from
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W x) = _
  congr 1
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.naturality, ConcreteCategory.comp_apply]
  rfl

theorem presheaf_map_id {X : Scheme.{u}} (M : X.Modules) (W : X.Opens) (z : Γ(M, W)) :
    M.presheaf.map (𝟙 (Opposite.op W)) z = z := by
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem alg_two {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (h2 : IsUnit (2 : R))
    (y : M) (hy' : y = (-1 : R) • y) : y = 0 := by
  have hy : y = -y := by rw [neg_one_smul] at hy'; exact hy'
  have h : (2 : R) • y = 0 := by rw [two_smul]; nth_rewrite 2 [hy]; exact add_neg_cancel y
  obtain ⟨u, hu⟩ := h2
  have : ((u⁻¹ : Rˣ) : R) • ((2 : R) • y) = y := by
    rw [smul_smul, ← hu, Units.inv_mul, one_smul]
  rw [← this, h, smul_zero]

theorem noPush {B U : Scheme.{u}} (base : U ⟶ B) (h2 : IsUnit (2 : Γ(U, ⊤))) :
    ¬ OMA.S_mo_230622.HasNonzeroCoarsePushforward (pres base) (lineB base) := by
  rintro ⟨V, h, a, ha, heq⟩
  apply ha
  change (mulSec ((Scheme.Modules.pullback (sig U)).obj (SheafOfModules.unit U.ringCatSheaf))
      (epsU U)).app (sig U ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction (sig U)).unit.app _).app V a) =
    (((Scheme.Modules.pullback (sig U)).obj (SheafOfModules.unit U.ringCatSheaf)).presheaf.map
      (eqToHom h).op) (((Scheme.Modules.pullbackPushforwardAdjunction (sig U)).unit.app _).app V a)
    at heq
  have hop : (eqToHom h).op = 𝟙 (Opposite.op (sig U ⁻¹ᵁ V)) :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hop] at heq
  erw [presheaf_map_id] at heq
  have heq2 : ((RR U).presheaf.map (homOfLE le_top : sig U ⁻¹ᵁ V ⟶ ⊤).op
      (epsU U : Γ(RR U, ⊤))) •
      (show Γ((Scheme.Modules.pullback (sig U)).obj (SheafOfModules.unit U.ringCatSheaf),
        sig U ⁻¹ᵁ V) from ((Scheme.Modules.pullbackPushforwardAdjunction (sig U)).unit.app
          (SheafOfModules.unit U.ringCatSheaf)).app V a) =
      (show Γ((Scheme.Modules.pullback (sig U)).obj (SheafOfModules.unit U.ringCatSheaf),
        sig U ⁻¹ᵁ V) from ((Scheme.Modules.pullbackPushforwardAdjunction (sig U)).unit.app
          (SheafOfModules.unit U.ringCatSheaf)).app V a) := heq
  apply unitComp_inj (jj U) (sig U) (ptR_sig _ _ _) _ V a
  have hy := unit_smul_global (jj U) _ (epsU U) (sig U ⁻¹ᵁ V)
    (((Scheme.Modules.pullbackPushforwardAdjunction (sig U)).unit.app _).app V a)
  rw [jj_eps] at hy
  erw [heq2] at hy
  simp only [map_neg, map_one] at hy
  have h2' : IsUnit (2 : Γ(U, (jj U) ⁻¹ᵁ (sig U ⁻¹ᵁ V))) := by
    have := h2.map (U.presheaf.map (homOfLE le_top : (jj U) ⁻¹ᵁ (sig U ⁻¹ᵁ V) ⟶ ⊤).op).hom
    rwa [map_ofNat] at this
  exact alg_two (R := Γ(U, (jj U) ⁻¹ᵁ (sig U ⁻¹ᵁ V)))
    (M := Γ((Scheme.Modules.pullback (jj U)).obj ((Scheme.Modules.pullback (sig U)).obj
      (SheafOfModules.unit U.ringCatSheaf)), (jj U) ⁻¹ᵁ (sig U ⁻¹ᵁ V))) h2' _ hy



noncomputable instance gaInst (k : Type u) [Field k] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) k) := MvPolynomial.gradedAlgebra

abbrev PA (k : Type u) [Field k] := MvPolynomial.homogeneousSubmodule (Fin 2) k

noncomputable def P1 (k : Type u) [Field k] : Scheme.{u} := Proj (PA k)

open Classical in
instance (k : Type u) [Field k] : Algebra.FiniteType (PA k 0) (MvPolynomial (Fin 2) k) := by
  refine ⟨⟨{MvPolynomial.X 0, MvPolynomial.X 1}, eq_top_iff.2 fun p _ => ?_⟩⟩
  clear ‹p ∈ ⊤›
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact Subalgebra.algebraMap_mem _
      (⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩ : PA k 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp =>
    refine mul_mem hp (Algebra.subset_adjoin ?_)
    fin_cases i <;> simp

example (k : Type u) [Field k] : IsProper (Proj.toSpecZero (PA k)) := inferInstance


noncomputable def deg0Equiv (k : Type u) [Field k] : k ≃+* PA k 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
  invFun p := MvPolynomial.coeff 0 p.1
  left_inv c := by simp
  right_inv p := by
    apply Subtype.ext
    have hp : (p.1 : MvPolynomial (Fin 2) k).IsHomogeneous 0 := p.2
    simp only
    exact ((MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp
      (Nat.le_zero.mp hp.totalDegree_le)).symm
  map_mul' a b := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

noncomputable def P1base (k : Type u) [Field k] : P1 k ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (PA k) ≫ Spec.map (deg0Equiv k).toCommRingCatIso.hom

instance (k : Type u) [Field k] : IsProper (P1base k) := by
  unfold P1base
  have : IsProper (Proj.toSpecZero (PA k)) := inferInstance
  have : IsProper (Spec.map (deg0Equiv k).toCommRingCatIso.hom) := inferInstance
  exact MorphismProperty.comp_mem @IsProper _ _ ‹_› ‹_›


instance : IsFinite S2map.{u} := by
  unfold S2map
  rw [IsFinite.SpecMap_iff]
  change (algebraMap Z0.{u} A2.{u}).Finite
  rw [RingHom.finite_algebraMap]
  infer_instance

theorem proper_pres {U B : Scheme.{u}} (base : U ⟶ B) [IsProper base] :
    OMA.S_mo_230622.ProperPresentation (pres base) := by
  refine ⟨(inferInstance : LocallyOfFiniteType base), (inferInstance : QuasiCompact base), ?_, ?_⟩
  · have e : pullback.lift (sig U) (sig U) (rfl : sig U ≫ base = sig U ≫ base) =
        sig U ≫ pullback.diagonal base := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
        exact pullback.lift_fst _ _ _
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
        exact pullback.lift_snd _ _ _
    change IsProper (pullback.lift (sig U) (sig U) (rfl : sig U ≫ base = sig U ≫ base))
    rw [e]
    infer_instance
  · intro T q C hC _
    exact (pullback.snd base q).isClosedMap C hC


abbrev PS (k : Type u) [Field k] := ProjectiveSpectrum (PA k)

theorem X_mem_irrelevant (k : Type u) [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ HomogeneousIdeal.irrelevant (PA k) := by
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne (ℳ := PA k) (MvPolynomial.isHomogeneous_X k i) (by decide)]

noncomputable def etaPt (k : Type u) [Field k] : PS k where
  asHomogeneousIdeal := ⊥
  isPrime := by
    change (⊥ : Ideal (MvPolynomial (Fin 2) k)).IsPrime
    exact Ideal.isPrime_bot
  not_irrelevant_le := by
    intro h
    have := h (X_mem_irrelevant k 0)
    change (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∈ (⊥ : Ideal _) at this
    simp at this

theorem X1_not_mem (k : Type u) [Field k] :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∉ Ideal.span {MvPolynomial.X 0} := by
  rw [← Set.image_singleton, MvPolynomial.mem_ideal_span_X_image]
  intro h
  obtain ⟨i, hi, hne⟩ := h (Finsupp.single 1 1) (by simp [MvPolynomial.support_X])
  simp only [Set.mem_singleton_iff] at hi
  subst hi
  simp at hne

noncomputable def x0Pt (k : Type u) [Field k] : PS k where
  asHomogeneousIdeal :=
    { toSubmodule := Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) k)}
      is_homogeneous' := Ideal.homogeneous_span (PA k) _ (by
        rintro x rfl
        exact ⟨1, MvPolynomial.isHomogeneous_X k 0⟩) }
  isPrime := by
    change (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) k)}).IsPrime
    exact (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)).mpr MvPolynomial.X_prime
  not_irrelevant_le := by
    intro h
    exact X1_not_mem k (h (X_mem_irrelevant k 1))

example (k : Type u) [Field k] : (↥(P1 k)) = PS k := rfl

theorem eta_le (k : Type u) [Field k] (x : PS k) : etaPt k ≤ x := by
  rw [← ProjectiveSpectrum.as_ideal_le_as_ideal]
  exact bot_le

theorem not_x0_le_eta (k : Type u) [Field k] : ¬ x0Pt k ≤ etaPt k := by
  rw [← ProjectiveSpectrum.as_ideal_le_as_ideal]
  intro h
  have : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∈ (⊥ : Ideal (MvPolynomial (Fin 2) k)) :=
    h (Ideal.subset_span rfl)
  simp at this

theorem pt_le_ker (k : Type u) [Field k] (x : PS k) :
    x.asHomogeneousIdeal.toIdeal ≤ RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 2) (R := k)) := by
  intro f hf
  rw [RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
  by_contra hne
  have h0 : MvPolynomial.homogeneousComponent 0 f ∈ x.asHomogeneousIdeal.toIdeal :=
    MvPolynomial.homogeneousComponent_mem_of_mem x.asHomogeneousIdeal.isHomogeneous hf 0
  rw [MvPolynomial.homogeneousComponent_zero] at h0
  have hu : IsUnit (MvPolynomial.C (MvPolynomial.coeff 0 f) : MvPolynomial (Fin 2) k) :=
    (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h0 hu)

theorem irr_le_ker (k : Type u) [Field k] :
    (HomogeneousIdeal.irrelevant (PA k)).toIdeal ≤
      RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 2) (R := k)) := by
  intro f hf
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hf
  rw [RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
  have : MvPolynomial.homogeneousComponent 0 f = 0 := by
    rw [← MvPolynomial.decomposition.decompose'_apply]
    exact hf
  rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.C_eq_zero] at this
  exact this

theorem pt_lt_ker (k : Type u) [Field k] (x : PS k) :
    x.asHomogeneousIdeal.toIdeal < RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 2) (R := k)) := by
  refine lt_of_le_of_ne (pt_le_ker k x) ?_
  intro h
  apply x.not_irrelevant_le
  intro f hf
  have := irr_le_ker k hf
  rw [← h] at this
  exact this

open TopologicalSpace in
noncomputable def genP {k : Type u} [Field k] (Z : IrreducibleCloseds (P1 k)) : PS k :=
  Z.isIrreducible.genericPoint

open TopologicalSpace in
theorem closure_genP {k : Type u} [Field k] (Z : IrreducibleCloseds (P1 k)) :
    closure ({genP Z} : Set (P1 k)) = (Z : Set (P1 k)) :=
  (Z.isIrreducible.isGenericPoint_genericPoint Z.isClosed).def

open TopologicalSpace in
theorem genP_le_iff {k : Type u} [Field k] (Z Z' : IrreducibleCloseds (P1 k)) :
    genP Z ≤ genP Z' ↔ Z' ≤ Z := by
  rw [ProjectiveSpectrum.le_iff_mem_closure]
  change genP Z' ∈ closure ({genP Z} : Set (P1 k)) ↔ (Z' : Set (P1 k)) ⊆ Z
  rw [closure_genP]
  constructor
  · intro h
    rw [← closure_genP Z', ← closure_genP Z]
    exact closure_minimal (Set.singleton_subset_iff.mpr (by rw [closure_genP]; exact h))
      isClosed_closure
  · intro h
    apply h
    rw [← closure_genP Z']
    exact subset_closure rfl

noncomputable def mPt (k : Type u) [Field k] : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
  ⟨RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 2) (R := k)), RingHom.ker_isPrime _⟩

open TopologicalSpace in
noncomputable def fIdeal {k : Type u} [Field k] (Z : (IrreducibleCloseds (P1 k))ᵒᵈ) :
    PrimeSpectrum (MvPolynomial (Fin 2) k) :=
  ⟨(genP (OrderDual.ofDual Z)).asHomogeneousIdeal.toIdeal, (genP (OrderDual.ofDual Z)).isPrime⟩

open TopologicalSpace in
theorem fIdeal_strictMono (k : Type u) [Field k] :
    StrictMono (fIdeal (k := k)) := by
  intro Z1 Z2 h
  have h' : OrderDual.ofDual Z2 < OrderDual.ofDual Z1 := h
  have hle : genP (OrderDual.ofDual Z1) ≤ genP (OrderDual.ofDual Z2) :=
    (genP_le_iff _ _).mpr h'.le
  refine lt_of_le_of_ne (show (genP (OrderDual.ofDual Z1)).asHomogeneousIdeal.toIdeal ≤
    (genP (OrderDual.ofDual Z2)).asHomogeneousIdeal.toIdeal from hle) ?_
  intro heq
  have : genP (OrderDual.ofDual Z2) ≤ genP (OrderDual.ofDual Z1) := by
    change (genP (OrderDual.ofDual Z2)).asHomogeneousIdeal.toIdeal ≤
      (genP (OrderDual.ofDual Z1)).asHomogeneousIdeal.toIdeal
    have := congrArg PrimeSpectrum.asIdeal heq
    exact this.symm.le
  exact h'.not_ge ((genP_le_iff _ _).mp this)

theorem fIdeal_lt {k : Type u} [Field k] (Z) : fIdeal (k := k) Z < mPt k :=
  pt_lt_ker k _

theorem dim_le (k : Type u) [Field k] : topologicalKrullDim (P1 k) ≤ 1 := by
  unfold topologicalKrullDim
  rw [← Order.krullDim_orderDual, Order.krullDim_eq_iSup_height]
  refine iSup_le fun Z => ?_
  have h1 := Order.height_le_height_apply_of_strictMono _ (fIdeal_strictMono k) Z
  have hm : Order.height (mPt k) ≤ 2 := by
    have := Order.height_le_krullDim (mPt k)
    have hd : Order.krullDim (PrimeSpectrum (MvPolynomial (Fin 2) k)) = 2 := by
      change ringKrullDim _ = 2
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
      simp
    rw [hd] at this
    have h' : ((Order.height (mPt k) : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := this
    exact WithBot.coe_le_coe.mp h'
  have h2 := Order.height_strictMono (fIdeal_lt Z)
    (lt_of_le_of_lt (le_trans (Order.height_mono (fIdeal_lt Z).le) hm) (by decide))
  have h3 : Order.height Z < 1 + 1 := lt_of_lt_of_le (lt_of_le_of_lt h1 h2) hm
  have h4 : Order.height Z ≤ 1 := (ENat.lt_add_one_iff (by simp)).mp h3
  exact_mod_cast h4

open TopologicalSpace in
theorem one_le_dim (k : Type u) [Field k] : 1 ≤ topologicalKrullDim (P1 k) := by
  unfold topologicalKrullDim
  let a : IrreducibleCloseds (P1 k) :=
    ⟨closure {(x0Pt k : P1 k)}, isIrreducible_singleton.closure, isClosed_closure⟩
  let b : IrreducibleCloseds (P1 k) :=
    ⟨closure {(etaPt k : P1 k)}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hab : a < b := by
    refine lt_of_le_of_ne ?_ ?_
    · change closure {(x0Pt k : P1 k)} ⊆ closure {(etaPt k : P1 k)}
      refine closure_minimal ?_ isClosed_closure
      rw [Set.singleton_subset_iff]
      exact (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mp (eta_le k _)
    · intro h
      have : (etaPt k : P1 k) ∈ closure {(x0Pt k : P1 k)} := by
        have h' := congrArg IrreducibleCloseds.carrier h
        change closure {(x0Pt k : P1 k)} = closure {(etaPt k : P1 k)} at h'
        rw [h']
        exact subset_closure rfl
      exact not_x0_le_eta k ((ProjectiveSpectrum.le_iff_mem_closure _ _ _).mpr this)
  exact Order.le_krullDim_iff.mpr ⟨(RelSeries.singleton _ a).snoc b hab, rfl⟩

theorem closure_eta (k : Type u) [Field k] : closure {(etaPt k : P1 k)} = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  exact (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mp (eta_le k x)

theorem univ_irred (k : Type u) [Field k] : IsIrreducible (Set.univ : Set (P1 k)) := by
  have := (isIrreducible_singleton (x := (etaPt k : P1 k))).closure
  rw [closure_eta] at this
  exact this

theorem dim_eq (k : Type u) [Field k] : topologicalKrullDim (P1 k) = 1 :=
  le_antisymm (dim_le k) (one_le_dim k)

theorem comp_dim (k : Type u) [Field k] :
    ∀ Z ∈ irreducibleComponents (P1 k), topologicalKrullDim Z = 1 := by
  intro Z hZ
  have hZu : Z = Set.univ :=
    Set.eq_univ_of_univ_subset (hZ.2 (univ_irred k) (Set.subset_univ Z))
  subst hZu
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ (P1 k)).isHomeomorph, dim_eq]

theorem x0_ne_eta (k : Type u) [Field k] : x0Pt k ≠ etaPt k := by
  intro h
  exact not_x0_le_eta k (h ▸ le_refl _)

theorem closed_ne_eta {k : Type u} [Field k] (x : P1 k) (hx : IsClosed ({x} : Set (P1 k))) :
    (x : PS k) ≠ etaPt k := by
  intro h
  have h1 : closure ({x} : Set (P1 k)) = Set.univ := by
    rw [show x = (etaPt k : P1 k) from h]; exact closure_eta k
  rw [hx.closure_eq] at h1
  have : (x0Pt k : P1 k) ∈ ({x} : Set (P1 k)) := h1 ▸ Set.mem_univ _
  exact x0_ne_eta k ((Set.mem_singleton_iff.mp this).trans h)

theorem exists_homog_mem {k : Type u} [Field k] (x : PS k) (hx : x ≠ etaPt k) :
    ∃ n : ℕ, ∃ f : MvPolynomial (Fin 2) k, f ≠ 0 ∧ f.IsHomogeneous n ∧
      f ∈ x.asHomogeneousIdeal.toIdeal := by
  by_contra hcon
  push Not at hcon
  apply hx
  have hbot : x.asHomogeneousIdeal.toIdeal = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Ideal.mem_bot, ← MvPolynomial.sum_homogeneousComponent f]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_contra hne
    exact hcon n _ hne (MvPolynomial.homogeneousComponent_isHomogeneous n f) |>.elim
      (MvPolynomial.homogeneousComponent_mem_of_mem x.asHomogeneousIdeal.isHomogeneous hf n)
  cases x with
  | mk I hp hirr =>
    simp only [etaPt, ProjectiveSpectrum.mk.injEq]
    exact HomogeneousIdeal.toIdeal_injective hbot

theorem exists_X_not_mem {k : Type u} [Field k] (x : PS k) :
    ∃ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∉ x.asHomogeneousIdeal.toIdeal := by
  by_contra hcon
  push Not at hcon
  apply x.not_irrelevant_le
  intro f hf
  have hk := irr_le_ker k hf
  rw [RingHom.mem_ker, MvPolynomial.constantCoeff_eq] at hk
  have hspan : f ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin 2))) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    by_contra hall
    push Not at hall
    have : m = 0 := by
      ext i
      exact hall i (Set.mem_univ i)
    subst this
    exact (MvPolynomial.mem_support_iff.mp hm) hk
  have hle : Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin 2))) ≤
      x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨i, _, rfl⟩
    exact hcon i
  exact hle hspan

theorem cm_P1 (k : Type u) [Field k] : ∀ x : P1 k, IsClosed ({x} : Set (P1 k)) →
    ∃ a : (P1 k).presheaf.stalk x, ¬ IsUnit a ∧ a ∈ nonZeroDivisors ((P1 k).presheaf.stalk x) := by
  intro x hx
  have hpr : (x : PS k).asHomogeneousIdeal.toIdeal.IsPrime := ProjectiveSpectrum.isPrime _
  obtain ⟨n, f, hf0, hfh, hfx⟩ := exists_homog_mem (x : PS k) (closed_ne_eta x hx)
  obtain ⟨i, hi⟩ := exists_X_not_mem (x : PS k)
  have hgn : (MvPolynomial.X i : MvPolynomial (Fin 2) k) ^ n ∈ PA k n := by
    have := (MvPolynomial.isHomogeneous_X k i).pow n
    rw [one_mul] at this
    exact this
  have hgnot : (MvPolynomial.X i : MvPolynomial (Fin 2) k) ^ n ∈
      (x : PS k).asHomogeneousIdeal.toIdeal.primeCompl :=
    fun h => hi ((x : PS k).isPrime.mem_of_pow_mem n h)
  let a : HomogeneousLocalization.AtPrime (PA k) (x : PS k).asHomogeneousIdeal.toIdeal :=
    HomogeneousLocalization.mk ⟨n, ⟨f, hfh⟩, ⟨_, hgn⟩, hgnot⟩
  have hval : a.val = Localization.mk f ⟨_, hgnot⟩ := HomogeneousLocalization.val_mk _
  have hvne : a.val ≠ 0 := by
    rw [hval, Localization.mk_eq_mk', ne_eq, IsLocalization.mk'_eq_zero_iff]
    rintro ⟨⟨m, hm⟩, hm0⟩
    rcases mul_eq_zero.mp hm0 with h | h
    · apply hm
      have h' : m = 0 := h
      rw [h']
      exact Ideal.zero_mem _
    · exact hf0 h
  have hnu : ¬ IsUnit a := by
    rw [← HomogeneousLocalization.isUnit_iff_isUnit_val, hval, Localization.mk_eq_mk',
      IsLocalization.AtPrime.isUnit_mk'_iff]
    exact fun h => h hfx
  have hnzd : NoZeroDivisors
      (HomogeneousLocalization.AtPrime (PA k) (x : PS k).asHomogeneousIdeal.toIdeal) :=
    Function.Injective.noZeroDivisors _ (HomogeneousLocalization.val_injective _)
      (HomogeneousLocalization.val_zero) (HomogeneousLocalization.val_mul)
  have ha : a ∈ nonZeroDivisors _ := mem_nonZeroDivisors_of_ne_zero (fun h => hvne (by
    rw [h, HomogeneousLocalization.val_zero]))
  let e := (Proj.stalkIso' (PA k) (x : PS k)).symm
  refine ⟨e a, ?_, ?_⟩
  · intro hu
    apply hnu
    have := hu.map (Proj.stalkIso' (PA k) (x : PS k))
    convert this using 1
    exact ((Proj.stalkIso' (PA k) (x : PS k)).apply_symm_apply a).symm
  · have := MulEquivClass.map_nonZeroDivisors e
    change e a ∈ nonZeroDivisors ((ProjectiveSpectrum.Proj.structureSheaf (PA k)).presheaf.stalk
      (x : PS k))
    rw [← this]
    exact ⟨a, ha, rfl⟩


abbrev KK : Type u := AlgebraicClosure (ULift.{u} ℚ)

theorem two_ne_zero_KK : (2 : KK.{u}) ≠ 0 := by
  intro h
  have h' : algebraMap (ULift.{u} ℚ) KK.{u} 2 = algebraMap (ULift.{u} ℚ) KK.{u} 0 := by
    rw [map_ofNat, map_zero]; exact h
  have := (algebraMap (ULift.{u} ℚ) KK.{u}).injective h'
  have h3 := congrArg ULift.down this
  norm_num at h3

theorem two_unit_P1 : IsUnit (2 : Γ(P1 KK.{u}, ⊤)) := by
  have h1 : IsUnit (2 : KK.{u}) := isUnit_iff_ne_zero.mpr two_ne_zero_KK
  have h2 := (h1.map (Scheme.ΓSpecIso (CommRingCat.of KK.{u})).inv.hom).map
    (P1base KK.{u}).appTop.hom
  rwa [map_ofNat, map_ofNat] at h2

theorem refuteStmt : ¬ (∀ (k : Type u) [Field k] [IsAlgClosed k]
      (G : OMA.S_mo_230622.EtalePresentation (Spec (CommRingCat.of k))),
      OMA.S_mo_230622.ProperPresentation G → OMA.S_mo_230622.CohenMacaulayPureCurve G.U →
        ∀ L : OMA.S_mo_230622.DescendingLineBundle G,
          OMA.S_mo_230622.HasNonzeroCoarsePushforward G L) := by
  intro h
  have hP := proper_pres (P1base KK.{u})
  have hC : OMA.S_mo_230622.CohenMacaulayPureCurve (pres (P1base KK.{u})).U :=
    ⟨⟨etaPt KK.{u}⟩, comp_dim KK.{u}, cm_P1 KK.{u}⟩
  exact noPush (P1base KK.{u}) two_unit_P1 (h KK.{u} _ hP hC (lineB (P1base KK.{u})))

end X218

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230622.main) := X218.refuteStmt
