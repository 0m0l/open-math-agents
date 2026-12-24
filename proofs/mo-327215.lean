import OMAStatements.S_mo_327215

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open OMA.S_mo_327215

namespace OMA.P_mo_327215

noncomputable section

abbrev I := Fin 2
abbrev P := MvPolynomial I ℂ
abbrev H := MvPolynomial (Option I) ℂ
abbrev gr := MvPolynomial.homogeneousSubmodule (Option I) ℂ

local instance homogeneousGrading : GradedAlgebra gr := MvPolynomial.gradedAlgebra

abbrev z : H := MvPolynomial.X none
lemma hz : z ∈ gr 1 := MvPolynomial.isHomogeneous_X _ _
abbrev ChartRing := HomogeneousLocalization.Away gr z
abbrev L := Localization.Away z

def constants : ℂ →+* gr 0 :=
  MvPolynomial.C.codRestrict (SetLike.GradeZero.subring gr)
    (MvPolynomial.isHomogeneous_C (Option I))

abbrev projectivePlane : VarietyOver :=
  Over.mk (Proj.toSpecZero gr ≫ Spec.map (CommRingCat.ofHom constants))

abbrev affinePlane : VarietyOver :=
  Over.mk (𝔸(I; Base) ↘ Base)

abbrev affineSpec : VarietyOver :=
  Over.mk (Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* P)))

def affineIso : affinePlane ≅ affineSpec :=
  Over.isoMk (AffineSpace.SpecIso I (CommRingCat.of ℂ))
    (by
      change _ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* P)) =
        𝔸(I; Base) ↘ Base
      rw [← cancel_epi (AffineSpace.SpecIso I (CommRingCat.of ℂ)).inv,
        Iso.inv_hom_id_assoc]
      exact (AffineSpace.SpecIso_inv_over (n := I) (CommRingCat.of ℂ)).symm)

def coord {T : VarietyOver} (f : T ⟶ affinePlane) (i : I) : Γ(T.left, ⊤) :=
  f.left.appTop (AffineSpace.coord Base i)

def vector {T : VarietyOver} (v : I → Γ(T.left, ⊤)) : T ⟶ affinePlane :=
  Over.homMk (AffineSpace.homOfVector T.hom v) (AffineSpace.homOfVector_over _ _)

@[simp] lemma coord_vector {T : VarietyOver} (v : I → Γ(T.left, ⊤)) (i : I) :
    coord (vector v) i = v i :=
  AffineSpace.homOfVector_appTop_coord _ _ _

@[simp] lemma coord_id (i : I) :
    coord (𝟙 affinePlane) i = AffineSpace.coord Base i := by
  unfold coord
  rw [Over.id_left, Scheme.Hom.id_appTop]
  rfl

lemma coord_comp {T V : VarietyOver} (f : T ⟶ V) (g : V ⟶ affinePlane) (i : I) :
    coord (f ≫ g) i = f.left.appTop (coord g i) := by
  unfold coord
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

lemma affine_ext {T : VarietyOver} {f g : T ⟶ affinePlane}
    (h : ∀ i, coord f i = coord g i) : f = g :=
  Over.OverMorphism.ext (AffineSpace.hom_ext ((Over.w f).trans (Over.w g).symm) h)

def addPlane : affinePlane ⊗ affinePlane ⟶ affinePlane :=
  vector (fun i => coord (fst _ _) i + coord (snd _ _) i)

def zeroPlane : 𝟙_ VarietyOver ⟶ affinePlane := vector (fun _ => 0)

def negPlane : affinePlane ⟶ affinePlane :=
  vector (fun i => -coord (𝟙 affinePlane) i)

lemma plane_add {T : VarietyOver} (f g : T ⟶ affinePlane) (i : I) :
    coord (lift f g ≫ addPlane) i = coord f i + coord g i := by
  rw [coord_comp, addPlane, coord_vector, map_add, ← coord_comp, ← coord_comp]
  simp

lemma plane_neg {T : VarietyOver} (f : T ⟶ affinePlane) (i : I) :
    coord (f ≫ negPlane) i = -coord f i := by
  rw [coord_comp, negPlane, coord_vector, map_neg, ← coord_comp, Category.comp_id]

lemma plane_zero {T : VarietyOver} (g : T ⟶ 𝟙_ VarietyOver) (i : I) :
    coord (g ≫ zeroPlane) i = 0 := by rw [coord_comp, zeroPlane, coord_vector, map_zero]

lemma plane_add_comp {T : VarietyOver} (f : T ⟶ affinePlane ⊗ affinePlane) (i : I) :
    coord (f ≫ addPlane) i = coord (f ≫ fst _ _) i + coord (f ≫ snd _ _) i := by
  conv_lhs => rw [← lift_comp_fst_snd f, plane_add]

local instance affineGroup : GrpObj affinePlane where
  one := zeroPlane
  mul := addPlane
  inv := negPlane
  one_mul := by
    apply affine_ext
    intro i
    simp [plane_add_comp, plane_zero, leftUnitor_hom]
  mul_one := by
    apply affine_ext
    intro i
    simp [plane_add_comp, plane_zero, rightUnitor_hom]
  mul_assoc := by
    apply affine_ext
    intro i
    rw [← Category.assoc ((α_ affinePlane affinePlane affinePlane).hom)]
    simp only [plane_add_comp, Category.assoc, whiskerLeft_fst, whiskerRight_fst, whiskerRight_snd,
      associator_hom_fst, whiskerLeft_snd]
    rw [← Category.assoc ((α_ affinePlane affinePlane affinePlane).hom), plane_add_comp]
    simp [Category.assoc, add_assoc]
    rw [← Category.assoc, plane_add_comp]
    simp [Category.assoc]
  left_inv := by
    apply affine_ext
    intro i
    rw [plane_add, plane_zero, ← Category.id_comp negPlane, plane_neg]
    exact neg_add_cancel _
  right_inv := by
    apply affine_ext
    intro i
    rw [plane_add, plane_zero, ← Category.id_comp negPlane, plane_neg]
    exact add_neg_cancel _

@[simp] lemma add_coord {T : VarietyOver} (f g : T ⟶ affinePlane) (i : I) :
    coord (f * g) i = coord f i + coord g i := plane_add f g i

@[simp] lemma neg_coord {T : VarietyOver} (f : T ⟶ affinePlane) (i : I) :
    coord f⁻¹ i = -coord f i := plane_neg f i

@[simp] lemma zero_coord {T : VarietyOver} (i : I) :
    coord (1 : T ⟶ affinePlane) i = 0 := plane_zero _ i

def chartVal : ChartRing →+* L where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

def dehom : H →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim' 1 MvPolynomial.X)

@[simp] lemma dehom_z : dehom z = 1 := by simp [dehom]

lemma dehom_unit : IsUnit (dehom z) := dehom_z.symm ▸ isUnit_one

def chartRead : ChartRing →+* P :=
  (IsLocalization.Away.lift z dehom_unit).comp chartVal

lemma chartRead_mk (n : ℕ) (a : H) (ha : a ∈ gr (n • 1)) :
    chartRead (HomogeneousLocalization.Away.mk gr hz n a ha) = dehom a := by
  change IsLocalization.Away.lift z dehom_unit (chartVal _) = _
  rw [show chartVal (HomogeneousLocalization.Away.mk gr hz n a ha) =
      Localization.mk a ⟨z ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers _) n⟩
    from HomogeneousLocalization.Away.val_mk gr n hz a ha, Localization.mk_eq_mk']
  exact (IsLocalization.lift_mk'_spec (S := L) (M := Submonoid.powers z)
    (g := dehom) _ _ _ _).mpr (by simp)

def chartVar (i : I) : ChartRing :=
  HomogeneousLocalization.Away.mk gr hz 1 (MvPolynomial.X (some i))
    (by simpa using MvPolynomial.isHomogeneous_X ℂ (some i))

def chartConst : ℂ →+* ChartRing :=
  (algebraMap (gr 0) ChartRing).comp constants

lemma chartConst_mk (c : ℂ) :
    chartConst c =
      HomogeneousLocalization.Away.mk gr hz 0 (MvPolynomial.C c)
        (by simpa using MvPolynomial.isHomogeneous_C (Option I) c) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk]
  simp [chartConst, HomogeneousLocalization.fromZeroRingHom, Localization.mk_one_eq_algebraMap,
    constants]
  rfl

def chartWrite : P →+* ChartRing := MvPolynomial.eval₂Hom chartConst chartVar

lemma chartRead_write : chartRead.comp chartWrite = RingHom.id P := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [chartWrite, chartConst_mk, chartRead_mk, dehom]
  · intro i
    simp [chartWrite, chartVar, chartRead_mk, dehom]

lemma chartVal_const (c : ℂ) :
    chartVal (chartConst c) = algebraMap H L (MvPolynomial.C c) := by
  rw [chartConst_mk]
  change (HomogeneousLocalization.Away.mk gr hz 0 (MvPolynomial.C c) _).val = _
  rw [HomogeneousLocalization.Away.val_mk]
  exact Localization.mk_one_eq_algebraMap _

lemma chartVal_var (i : I) :
    algebraMap H L z * chartVal (chartVar i) = algebraMap H L (MvPolynomial.X (some i)) := by
  change algebraMap H L z * (HomogeneousLocalization.Away.mk gr hz 1 _ _).val = _
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
  simpa [mul_comm] using
    (IsLocalization.mk'_spec' L (MvPolynomial.X (R := ℂ) (some i))
      ⟨z, Submonoid.mem_powers _⟩)

/-- Clearing powers of the chart coordinate recovers the homogeneous numerator. -/
lemma chartWrite_surj : Function.Surjective chartWrite := by
  intro w
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective gr hz w
  refine ⟨dehom p, ?_⟩
  apply HomogeneousLocalization.val_injective
  change chartVal (chartWrite (dehom p)) = _
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
    eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
  simp only [Subtype.coe_mk, map_pow]
  rw [mul_comm]
  symm
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m none + (m (some 0) + m (some 1)) = n := by
    have hh := hp (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_two] using hh
  have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
      MvPolynomial.C (MvPolynomial.coeff m p) *
        (z ^ m none * ((MvPolynomial.X (some 0)) ^ m (some 0) *
          (MvPolynomial.X (some 1)) ^ m (some 1))) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_option, Fin.prod_univ_two]
  rw [hmon, ← hdeg]
  simp only [map_mul, map_pow, dehom_z, one_pow, one_mul,
    dehom, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    Option.elim'_some, Option.elim'_none, map_one, one_pow, one_mul, chartWrite, chartVal_const, pow_add]
  rw [← chartVal_var 0, ← chartVal_var 1, mul_pow, mul_pow]
  ring

def chartEquiv : P ≃+* ChartRing :=
  RingEquiv.ofBijective chartWrite
    ⟨Function.LeftInverse.injective (g := chartRead) (fun p => RingHom.congr_fun chartRead_write p), chartWrite_surj⟩

def chartSpecIso : Spec (CommRingCat.of P) ≅ Spec (CommRingCat.of ChartRing) :=
  Scheme.Spec.mapIso chartEquiv.symm.toCommRingCatIso.op

instance overIsoLeft {T V : VarietyOver} (f : T ⟶ V) [IsIso f] : IsIso f.left :=
  inferInstanceAs (IsIso ((Over.forget Base).map f))

instance overOpenId (T : VarietyOver) :
    IsOpenImmersion (Over.Hom.left (𝟙 T : T ⟶ T)) := by
  change IsOpenImmersion (𝟙 T.left)
  infer_instance

def chart : affinePlane ⟶ projectivePlane :=
  affineIso.hom ≫ Over.homMk
    (chartSpecIso.hom ≫
      Proj.awayι gr z hz Nat.zero_lt_one)
    (by
      change _ ≫ Proj.toSpecZero gr ≫ Spec.map (CommRingCat.ofHom constants) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* P))
      change (_ ≫ _) ≫ _ = _
      rw [Category.assoc, Proj.awayι_toSpecZero_assoc]
      change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      change chartEquiv.symm (chartConst c) = MvPolynomial.C c
      apply chartEquiv.injective
      simp [chartEquiv, chartWrite])

instance chart_open : IsOpenImmersion chart.left := by
  change IsOpenImmersion (affineIso.hom.left ≫ chartSpecIso.hom ≫
    Proj.awayι gr z hz Nat.zero_lt_one)
  infer_instance

lemma constants_surj : Function.Surjective constants := by
  intro a
  refine ⟨MvPolynomial.coeff 0 (a : H), Subtype.ext ?_⟩
  change MvPolynomial.C (MvPolynomial.coeff 0 (a : H)) = (a : H)
  exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := (a : H))).mpr a.2)).symm

def constantsEquiv : ℂ ≃+* gr 0 :=
  RingEquiv.ofBijective constants ⟨fun _ _ h =>
    MvPolynomial.C_injective (Option I) ℂ (congrArg Subtype.val h), constants_surj⟩

lemma graded_finite : Algebra.FiniteType (gr 0) H := by
  classical
  refine ⟨⟨Finset.univ.image MvPolynomial.X, ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c =>
      exact (Algebra.adjoin (gr 0) (Set.range (MvPolynomial.X : Option I → H))).algebraMap_mem
        (constants c)
  | add a b ha hb => exact add_mem ha hb
  | mul_X a i ha => exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)

lemma plane_proper : IsProper projectivePlane.hom := by
  letI : Algebra.FiniteType (gr 0) H := graded_finite
  change IsProper (Proj.toSpecZero gr ≫ Spec.map (CommRingCat.ofHom constants))
  letI : IsIso (CommRingCat.ofHom constants) :=
    (constantsEquiv.toCommRingCatIso).isIso_hom
  infer_instance

def planeGeneric : ProjectiveSpectrum gr where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.bot_prime
  not_irrelevant_le := by
    intro h
    have hm := h (show z ∈ HomogeneousIdeal.irrelevant gr from
      HomogeneousIdeal.mem_irrelevant_of_mem gr Nat.zero_lt_one hz)
    change z ∈ (⊥ : Ideal H) at hm
    exact MvPolynomial.X_ne_zero none (Ideal.mem_bot.mp hm)

lemma plane_irred : IrreducibleSpace projectivePlane.left := by
  change IrreducibleSpace (ProjectiveSpectrum gr)
  have hc : closure ({planeGeneric} : Set (ProjectiveSpectrum gr)) = Set.univ := by
    obtain ⟨s, hs⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus gr _).mp
      (isClosed_closure (s := ({planeGeneric} : Set (ProjectiveSpectrum gr))))
    have hmem : planeGeneric ∈ ProjectiveSpectrum.zeroLocus gr s := by
      rw [← hs]
      exact subset_closure (Set.mem_singleton _)
    rw [hs, Set.eq_univ_iff_forall]
    intro x a ha
    have hzero : a = 0 := by
      have := hmem ha
      simpa [planeGeneric] using this
    simpa [hzero] using x.asHomogeneousIdeal.toIdeal.zero_mem
  have hu : IsIrreducible (Set.univ : Set (ProjectiveSpectrum gr)) :=
    hc ▸ (isIrreducible_singleton (x := planeGeneric)).closure
  exact (irreducibleSpace_def _).mpr hu

lemma plane_reduced : IsReduced projectivePlane.left := by
  change IsReduced (Proj gr)
  refine (IsReduced.iff_of_openCover _ (Proj.affineOpenCover gr).openCover).mpr ?_
  intro i
  change IsReduced (Spec (CommRingCat.of (HomogeneousLocalization.Away gr _)))
  letI : _root_.IsReduced (HomogeneousLocalization.Away gr (i.2 : H)) :=
    isReduced_of_injective (algebraMap _ (Localization.Away (i.2 : H)))
      (HomogeneousLocalization.val_injective _)
  infer_instance

lemma plane_integral : IsIntegral projectivePlane.left :=
  (isIntegral_iff_irreducibleSpace_and_isReduced projectivePlane.left).mpr ⟨plane_irred, plane_reduced⟩

abbrev openOver (T : VarietyOver) (V : T.left.Opens) : VarietyOver :=
  Over.mk (V.ι ≫ T.hom)

def openInclusion (T : VarietyOver) (V : T.left.Opens) : openOver T V ⟶ T :=
  Over.homMk V.ι

instance openInclusion_open (T : VarietyOver) (V : T.left.Opens) :
    IsOpenImmersion (openInclusion T V).left := inferInstanceAs (IsOpenImmersion V.ι)

def overLift {T V W : VarietyOver} (j : V ⟶ W) [IsOpenImmersion j.left]
    (f : T ⟶ W) (hf : Set.range f.left ⊆ Set.range j.left) : T ⟶ V :=
  Over.homMk (IsOpenImmersion.lift j.left f.left hf) (by
    rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w])

@[simp] lemma overLift_fac {T V W : VarietyOver} (j : V ⟶ W)
    [IsOpenImmersion j.left] (f : T ⟶ W) (hf) : overLift j f hf ≫ j = f :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)

instance overMono {T V : VarietyOver} (f : T ⟶ V) [IsOpenImmersion f.left] : Mono f := by
  constructor
  intro W g h e
  apply Over.OverMorphism.ext
  apply (cancel_mono f.left).mp
  exact congrArg (fun k : W ⟶ V => k.left) e

lemma unit_on_open (T : VarietyOver) (r : Γ(T.left, ⊤)) :
    IsUnit ((openInclusion T (T.left.basicOpen r)).left.appTop r) := by
  let U := T.left.basicOpen r
  change IsUnit (U.ι.appTop r)
  refine U.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ (U.ι.appTop r) ?_
  intro x hx
  have h : x ∈ U.toScheme.basicOpen (U.ι.appTop r) := by
    erw [← Scheme.preimage_basicOpen_top]
    exact x.2
  exact (Scheme.mem_basicOpen U.toScheme (U.ι.appTop r) x hx).mp h

lemma range_basicOpen {T V : VarietyOver} (f : T ⟶ V) (r : Γ(V.left, ⊤))
    (h : IsUnit (f.left.appTop r)) :
    Set.range f.left ⊆ Set.range (openInclusion V (V.left.basicOpen r)).left := by
  rw [show Set.range (openInclusion V (V.left.basicOpen r)).left =
      (V.left.basicOpen r : Set V.left) from Scheme.Opens.range_ι _]
  rintro _ ⟨q, rfl⟩
  change q ∈ f.left ⁻¹ᵁ V.left.basicOpen r
  rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ h]
  exact trivial

abbrev xcoord := AffineSpace.coord Base (0 : I)
abbrev torusOpen := affinePlane.left.basicOpen xcoord
abbrev W := openOver affinePlane torusOpen
abbrev incl : W ⟶ affinePlane := openInclusion affinePlane torusOpen

/-- The coordinates (x, t) map to the translation coordinates (x, x t). -/
def twist : affinePlane ⟶ affinePlane :=
  vector (fun i => if i = 0 then xcoord else xcoord * AffineSpace.coord Base 1)

lemma twist_zero {T : VarietyOver} (f : T ⟶ affinePlane) :
    coord (f ≫ twist) 0 = coord f 0 := by rw [coord_comp, twist, coord_vector]; rfl

lemma twist_one {T : VarietyOver} (f : T ⟶ affinePlane) :
    coord (f ≫ twist) 1 = coord f 0 * coord f 1 := by
  rw [coord_comp, twist, coord_vector, if_neg (by decide : (1 : I) ≠ 0), map_mul]
  rfl

def xunit : Γ(W.left, ⊤)ˣ := (unit_on_open affinePlane xcoord).unit

lemma xunit_val : (xunit : Γ(W.left, ⊤)) = coord incl 0 :=
  (unit_on_open affinePlane xcoord).unit_spec

def twistDown : W ⟶ affinePlane :=
  vector (fun i => if i = 0 then coord incl 0 else
    (↑xunit⁻¹ : Γ(W.left, ⊤)) * coord incl 1)

def twistUpOpen : W ⟶ W :=
  overLift incl (incl ≫ twist) <| range_basicOpen _ _ (by
    change IsUnit (coord (incl ≫ twist) 0)
    rw [twist_zero, ← xunit_val]
    exact xunit.isUnit)

def twistDownOpen : W ⟶ W :=
  overLift incl twistDown <| range_basicOpen _ _ (by
    change IsUnit (coord twistDown 0)
    simp only [twistDown, coord_vector, if_pos rfl, ← xunit_val]
    exact xunit.isUnit)

lemma twistDown_zero : coord twistDown 0 = coord incl 0 := coord_vector .. 
lemma twistDown_one : coord twistDown 1 = (↑xunit⁻¹ : Γ(W.left, ⊤)) * coord incl 1 := by
  rw [twistDown, coord_vector, if_neg (by decide : (1 : I) ≠ 0)]

lemma twistDown_eq (f : W ⟶ W) (hf : f ≫ incl = incl ≫ twist) :
    f ≫ twistDown = incl := by
  apply affine_ext
  intro i
  fin_cases i
  · change coord (f ≫ twistDown) 0 = _
    rw [coord_comp, twistDown_zero, ← coord_comp, hf, twist_zero]
    rfl
  · change coord (f ≫ twistDown) 1 = _
    have h₀ : f.left.appTop (xunit : Γ(W.left, ⊤)) = (xunit : Γ(W.left, ⊤)) := by
      rw [xunit_val, ← coord_comp, hf, twist_zero]
    have h₁ := congrArg (fun r : Γ(W.left, ⊤) => f.left.appTop r) (xunit.inv_mul)
    rw [map_mul, map_one, h₀] at h₁
    rw [coord_comp, twistDown_one, map_mul, ← coord_comp, hf, twist_one,
      ← xunit_val, ← mul_assoc, h₁, one_mul]
    rfl

def twistIso : W ≅ W where
  hom := twistUpOpen
  inv := twistDownOpen
  hom_inv_id := by
    apply (cancel_mono incl).mp
    rw [Category.assoc, show twistDownOpen ≫ incl = twistDown from overLift_fac .., Category.id_comp]
    exact twistDown_eq _ (overLift_fac ..)
  inv_hom_id := by
    apply (cancel_mono incl).mp
    rw [Category.assoc, show twistUpOpen ≫ incl = incl ≫ twist from overLift_fac ..,
      ← Category.assoc, show twistDownOpen ≫ incl = twistDown from overLift_fac .., Category.id_comp]
    apply affine_ext
    intro i
    fin_cases i
    · change coord (twistDown ≫ twist) 0 = _
      rw [twist_zero, twistDown_zero]
      rfl
    · change coord (twistDown ≫ twist) 1 = _
      rw [twist_one, twistDown_zero, twistDown_one, ← xunit_val, ← mul_assoc, xunit.mul_inv, one_mul]
      rfl

def iOpen : W ⟶ affinePlane := twistIso.hom ≫ incl
def jOpen : W ⟶ projectivePlane := incl ≫ chart

lemma iOpen_eq : iOpen = incl ≫ twist := overLift_fac ..

instance : IsOpenImmersion iOpen.left := by
  dsimp [iOpen]
  infer_instance

instance : IsOpenImmersion jOpen.left := by
  dsimp [jOpen]
  infer_instance

lemma nonempty_open : Nonempty W.left := by
  let p : 𝟙_ VarietyOver ⟶ affinePlane := vector (fun _ => 1)
  let p' := overLift incl p (range_basicOpen _ _ (by
    change IsUnit (coord p 0)
    simp [p]))
  exact Nonempty.map p'.left (inferInstanceAs (Nonempty Base))

lemma nonempty_product {T R : VarietyOver} [Nonempty T.left] [Nonempty R.left] :
    Nonempty (T ⊗ R).left := by
  letI : Surjective R.hom := ⟨fun x => ⟨Classical.choice ‹Nonempty R.left›,
    Subsingleton.elim _ _⟩⟩
  exact (pullback.fst T.hom R.hom).surjective.nonempty

lemma tensor_plane_irred {T : VarietyOver} [IrreducibleSpace T.left] :
    IrreducibleSpace (affinePlane ⊗ T).left := by
  let e := (AffineSpace.isPullback_map (n := I) T.hom).isoPullback
  exact e.hom.homeomorph.irreducibleSpace_iff.mp inferInstance

lemma tensor_open {X Y X' Y' : VarietyOver} (f : X ⟶ X') (g : Y ⟶ Y')
    [IsOpenImmersion f.left] [IsOpenImmersion g.left] :
    IsOpenImmersion (f ⊗ₘ g).left := by
  have h : (f ⊗ₘ g).left =
      pullback.map X.hom Y.hom X'.hom Y'.hom f.left g.left (𝟙 Base)
        (by simp) (by simp) := by
    apply pullback.hom_ext
    · rw [← Over.fst_left, ← Over.comp_left, tensorHom_fst, Over.comp_left, Over.fst_left]
      exact (pullback.lift_fst _ _ _).symm
    · rw [← Over.snd_left, ← Over.comp_left, tensorHom_snd, Over.comp_left, Over.snd_left]
      exact (pullback.lift_snd _ _ _).symm
  rw [h]
  infer_instance


def subtractIso : W ⊗ affinePlane ≅ affinePlane ⊗ W where
  hom := lift (snd W affinePlane * (fst W affinePlane ≫ iOpen)⁻¹) (fst W affinePlane)
  inv := lift (snd affinePlane W) (fst affinePlane W * (snd affinePlane W ≫ iOpen))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv]

def domainMap : W ⊗ W ⟶ affinePlane ⊗ projectivePlane :=
  (𝟙 W ⊗ₘ iOpen) ≫ subtractIso.hom ≫ (𝟙 affinePlane ⊗ₘ jOpen)

lemma open_domainMap : IsOpenImmersion domainMap.left := by
  have := tensor_open (𝟙 W) iOpen
  have := tensor_open (𝟙 affinePlane) jOpen
  dsimp [domainMap]
  infer_instance

def actionMap : W ⊗ W ⟶ projectivePlane := snd W W ≫ jOpen

lemma domain_lift {T : VarietyOver} (p q : T ⟶ W) :
    lift p q ≫ domainMap = lift ((q ≫ iOpen) * (p ≫ iOpen)⁻¹) (p ≫ jOpen) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [domainMap, subtractIso, MonObj.comp_mul, GrpObj.comp_inv]

lemma domain_fst :
    domainMap ≫ fst _ _ = (snd W W ≫ iOpen) * (fst W W ≫ iOpen)⁻¹ := by
  have e := domain_lift (fst W W) (snd W W)
  rw [lift_fst_snd, Category.id_comp] at e
  rw [e, lift_fst]

lemma domain_snd : domainMap ≫ snd _ _ = fst W W ≫ jOpen := by
  have e := domain_lift (fst W W) (snd W W)
  rw [lift_fst_snd, Category.id_comp] at e
  rw [e, lift_snd]

lemma domain_fst_assoc {T : VarietyOver} (f : affinePlane ⟶ T) :
    domainMap ≫ fst affinePlane projectivePlane ≫ f =
      ((snd W W ≫ iOpen) * (fst W W ≫ iOpen)⁻¹) ≫ f := by
  rw [← Category.assoc, domain_fst]

lemma graph_eq : lift (domainMap ≫ fst _ _) actionMap =
    (β_ W W).hom ≫ domainMap ≫ (GrpObj.inv (X := affinePlane) ⊗ₘ 𝟙 projectivePlane) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst, Category.assoc, tensorHom_fst, domain_fst_assoc, domain_fst]
    rw [← Hom.inv_def, GrpObj.comp_inv, MonObj.comp_mul, GrpObj.comp_inv]
    simp [Category.assoc]
  · simp only [lift_snd, Category.assoc, tensorHom_snd, Category.comp_id, domain_snd,
      braiding_hom_fst_assoc, actionMap]

lemma group_inv_isIso : IsIso (GrpObj.inv (X := affinePlane)) := by
  refine ⟨⟨GrpObj.inv (X := affinePlane), ?_, ?_⟩⟩ <;>
    apply affine_ext <;> intro i <;>
    change coord (negPlane ≫ negPlane) i = coord (𝟙 affinePlane) i <;>
    rw [plane_neg, ← Category.id_comp negPlane, plane_neg, neg_neg]

lemma action_chart {T : VarietyOver} {g : T ⟶ affinePlane} {x : T ⟶ projectivePlane}
    {u : T ⟶ W ⊗ W} (hu : u ≫ domainMap = lift g x) :
    (u ≫ fst W W ≫ jOpen = x) ∧
      (u ≫ snd W W ≫ iOpen = g * (u ≫ fst W W ≫ iOpen)) := by
  rw [← lift_comp_fst_snd u, domain_lift] at hu
  obtain ⟨h₁, h₂⟩ := CartesianMonoidalCategory.hom_ext_iff.mp hu
  simp only [lift_fst, lift_snd] at h₁ h₂
  exact ⟨by simpa [Category.assoc] using h₂,
    by simpa [Category.assoc] using congrArg (· * ((u ≫ fst W W) ≫ iOpen)) h₁⟩

/-- A pair of chart points gives a translation by their difference. -/
def translationAction : RationalAction affinePlane projectivePlane := by
  letI := nonempty_open
  letI := nonempty_product (T := W) (R := W)
  letI := plane_irred
  letI := tensor_plane_irred (T := projectivePlane)
  letI := open_domainMap
  refine
    { U := W ⊗ W
      domain := domainMap
      act := actionMap
      open_domain := inferInstance
      dense_domain := ⟨domainMap.left.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
      dominant_graph := ?_
      dense_identity := ?_
      identity := ?_
      associative := ?_ }
  · letI := group_inv_isIso
    have := tensor_open (GrpObj.inv (X := affinePlane)) (𝟙 projectivePlane)
    rw [graph_eq]
    letI : IsOpenImmersion
        ((β_ W W).hom ≫ domainMap ≫ (GrpObj.inv (X := affinePlane) ⊗ₘ 𝟙 projectivePlane)).left := by
      simp only [Over.comp_left]
      infer_instance
    exact ⟨Scheme.Hom.isOpenEmbedding _ |>.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  · have hd : DenseRange jOpen.left := jOpen.left.isOpenEmbedding.isOpenMap
      |>.denseRange_of_isPreirreducibleSpace _
    apply hd.mono
    rintro _ ⟨p, rfl⟩
    have hdg : lift (𝟙 W) (𝟙 W) ≫ domainMap =
        jOpen ≫ lift (toUnit projectivePlane ≫ η[affinePlane]) (𝟙 projectivePlane) := by
      simp [domain_lift, comp_lift, ← Hom.one_def]
    refine ⟨(lift (𝟙 W) (𝟙 W)).left p, ?_⟩
    exact congrArg (fun k : W ⟶ affinePlane ⊗ projectivePlane => k.left p) hdg
  · intro T x u hu
    obtain ⟨he, hi⟩ := action_chart hu
    rw [← Hom.one_def, one_mul] at hi
    have e : u ≫ snd W W = u ≫ fst W W :=
      (cancel_mono iOpen).mp (by simpa only [Category.assoc] using hi)
    unfold actionMap
    rw [← Category.assoc, e, Category.assoc]
    exact he
  · intro T g h x u v w hu hv hw
    obtain ⟨he, hi⟩ := action_chart hu
    obtain ⟨he', hi'⟩ := action_chart hv
    obtain ⟨he'', hi''⟩ := action_chart hw
    have hp : w ≫ fst W W = u ≫ fst W W :=
      (cancel_mono jOpen).mp (by simpa [Category.assoc] using he''.trans he.symm)
    have hq : v ≫ fst W W = u ≫ snd W W :=
      (cancel_mono jOpen).mp (by simpa [actionMap, Category.assoc] using he')
    change (v ≫ snd W W) ≫ jOpen = (w ≫ snd W W) ≫ jOpen
    congr 1
    apply (cancel_mono iOpen).mp
    rw [Category.assoc, Category.assoc, hi', hi'', ← Category.assoc, hq, Category.assoc, hi,
      ← Category.assoc w, hp, Category.assoc, ← Hom.mul_def, mul_assoc]

lemma affine_ft : LocallyOfFiniteType affinePlane.hom := by
  change LocallyOfFiniteType (𝔸(I; Base) ↘ Base)
  infer_instance

lemma find_point {Y : VarietyOver} (f : Y ⟶ projectivePlane)
    [IsDominant f.left] [LocallyOfFiniteType Y.hom] :
    ∃ (y : 𝟙_ VarietyOver ⟶ Y) (q : 𝟙_ VarietyOver ⟶ W), y ≫ f = q ≫ jOpen := by
  letI := nonempty_open
  letI : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  let V := f.left ⁻¹ᵁ jOpen.left.opensRange
  have hV : (V : Set Y.left).Nonempty := by
    change (f.left ⁻¹' Set.range jOpen.left).Nonempty
    rw [Set.nonempty_preimage_iff]
    exact f.left.denseRange.inter_open_nonempty _ jOpen.left.opensRange.2 (Set.range_nonempty _)
  have hc : ((V : Set Y.left) ∩ closedPoints Y.left).Nonempty := by
    have e := JacobsonSpace.closure_inter_closedPoints_eq_closure
      (show IsLocallyClosed (V : Set Y.left) from V.2.isLocallyClosed)
    exact closure_nonempty_iff.mp (e.symm ▸ hV.closure)
  obtain ⟨p, hp, hp'⟩ := hc
  have hclosed : IsClosed ({p} : Set Y.left) := hp'
  let y : 𝟙_ VarietyOver ⟶ Y :=
    Over.homMk (pointOfClosedPoint Y.hom p hclosed) (pointOfClosedPoint_comp _ _ _)
  have hr : Set.range (y ≫ f).left ⊆ Set.range jOpen.left := by
    rintro _ ⟨t, rfl⟩
    change (pointOfClosedPoint Y.hom p hclosed ≫ f.left) (show Base from t) ∈ Set.range jOpen.left
    rw [Scheme.Hom.comp_apply]
    have ht := pointOfClosedPoint_apply Y.hom p hclosed (show Base from t)
    erw [ht]
    exact hp
  exact ⟨y, overLift jOpen (y ≫ f) hr, (overLift_fac ..).symm⟩

abbrev line : VarietyOver := Over.mk (𝔸(Unit; Base) ↘ Base)
abbrev parameter : Γ(line.left, ⊤) := AffineSpace.coord Base ()

def axis (c : Γ(line.left, ⊤)) : line ⟶ affinePlane :=
  vector (fun i => if i = 0 then parameter else c)

def linePoint (c : Γ((𝟙_ VarietyOver).left, ⊤)) : 𝟙_ VarietyOver ⟶ line :=
  Over.homMk (AffineSpace.homOfVector (𝟙 Base) (fun _ : Unit => c)) (AffineSpace.homOfVector_over _ _)

lemma linePoint_param (c : Γ((𝟙_ VarietyOver).left, ⊤)) :
    (linePoint c).left.appTop parameter = c :=
  AffineSpace.homOfVector_appTop_coord _ _ _

abbrev lineOpen := openOver line (line.left.basicOpen parameter)
abbrev lineInclusion : lineOpen ⟶ line := openInclusion line _

lemma line_open_dominant : IsDominant lineInclusion.left := by
  let p := linePoint 1
  have hu := range_basicOpen p parameter (by rw [linePoint_param]; exact isUnit_one)
  have : Nonempty lineOpen.left := by
    obtain ⟨q, _⟩ := hu (Set.mem_range_self (IsLocalRing.closedPoint ℂ))
    exact ⟨q⟩
  have : IrreducibleSpace line.left := inferInstanceAs (IrreducibleSpace 𝔸(Unit; Base))
  exact ⟨lineInclusion.left.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩

lemma open_eq {T V X : VarietyOver} [IsReduced T.left] [IsSeparated X.hom]
    (o : V ⟶ T) [IsDominant o.left] (f g : T ⟶ X) (h : o ≫ f = o ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated X.hom ((Over.w f).trans (Over.w g).symm) o.left
    (congrArg (fun m : V ⟶ X => m.left) h)

/-- An orbit through the chart forces the two lines to agree at the origin. -/
lemma orbit_impossible {Y : VarietyOver} [ModObj affinePlane Y] (f : Y ⟶ projectivePlane)
    (y : 𝟙_ VarietyOver ⟶ Y) (q : 𝟙_ VarietyOver ⟶ W) (hq : y ≫ f = q ≫ jOpen)
    (he : Equivariant translationAction f) : False := by
  let orbit : affinePlane ⟶ projectivePlane :=
    lift ((𝟙 affinePlane) * (toUnit affinePlane ≫ q ≫ iOpen)⁻¹)
      (toUnit affinePlane ≫ y) ≫ γ[affinePlane, Y] ≫ f
  letI := plane_proper
  letI := line_open_dominant
  letI : IsReduced line.left := inferInstanceAs (IsReduced 𝔸(Unit; Base))
  have hcurve (c : Γ(line.left, ⊤)) : axis c ≫ twist ≫ orbit = axis c ≫ chart := by
    apply open_eq lineInclusion
    let s : lineOpen ⟶ W := overLift incl (lineInclusion ≫ axis c) <|
      range_basicOpen _ _ (by
        change IsUnit (coord (lineInclusion ≫ axis c) 0)
        rw [coord_comp, axis, coord_vector, if_pos rfl]
        exact unit_on_open line parameter)
    have hs : s ≫ incl = lineInclusion ≫ axis c := overLift_fac ..
    have hu :
        lift (toUnit lineOpen ≫ q) s ≫ translationAction.domain =
          lift ((s ≫ iOpen) * (toUnit lineOpen ≫ q ≫ iOpen)⁻¹)
            ((toUnit lineOpen ≫ y) ≫ f) := by
      change lift _ _ ≫ domainMap = _
      rw [domain_lift]
      simp [Category.assoc, hq]
    have hsi : s ≫ iOpen = lineInclusion ≫ axis c ≫ twist := by
      rw [iOpen_eq, ← Category.assoc, hs, Category.assoc]
    have ht : (s ≫ iOpen) ≫ toUnit affinePlane = toUnit lineOpen := toUnit_unique _ _
    have ht' : s ≫ iOpen ≫ toUnit affinePlane ≫ y = toUnit lineOpen ≫ y := by
      rw [← Category.assoc s iOpen, ← Category.assoc, ht]
    calc
      lineInclusion ≫ axis c ≫ twist ≫ orbit = (s ≫ iOpen) ≫ orbit := by
        rw [hsi]
        simp only [Category.assoc]
      _ = lift ((s ≫ iOpen) * (toUnit lineOpen ≫ q ≫ iOpen)⁻¹)
            (toUnit lineOpen ≫ y) ≫ γ[affinePlane, Y] ≫ f := by
        unfold orbit
        rw [comp_lift_assoc, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id,
          ← Category.assoc (s ≫ iOpen) (toUnit affinePlane), ht, Category.assoc, ht']
      _ = lift (toUnit lineOpen ≫ q) s ≫ actionMap := he _ _ _ hu
      _ = lineInclusion ≫ axis c ≫ chart := by
        rw [actionMap, lift_snd_assoc, jOpen, ← Category.assoc, hs, Category.assoc]
  have axisAtZero (c : Γ(line.left, ⊤)) : coord (linePoint 0 ≫ axis c) 0 = 0 := by
    rw [coord_comp, axis, coord_vector, if_pos rfl, linePoint_param]
  have htw : (linePoint 0 ≫ axis 0) ≫ twist = (linePoint 0 ≫ axis 1) ≫ twist := by
    apply affine_ext
    intro i
    fin_cases i
    · change coord ((linePoint 0 ≫ axis 0) ≫ twist) 0 = coord ((linePoint 0 ≫ axis 1) ≫ twist) 0
      simp only [twist_zero, axisAtZero]
    · change coord ((linePoint 0 ≫ axis 0) ≫ twist) 1 = coord ((linePoint 0 ≫ axis 1) ≫ twist) 1
      simp only [twist_one, axisAtZero, zero_mul]
  have hc := congrArg (· ≫ orbit) htw
  simp only [Category.assoc, hcurve] at hc
  have ha : linePoint 0 ≫ axis 0 = linePoint 0 ≫ axis 1 :=
    (cancel_mono chart).mp (by simpa only [Category.assoc] using hc)
  have h01 := congrArg (fun k : 𝟙_ VarietyOver ⟶ affinePlane => coord k 1) ha
  letI : Nontrivial Γ((𝟙_ VarietyOver).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have e : (0 : Γ((𝟙_ VarietyOver).left, ⊤)) = 1 := by
    simpa only [coord_comp, axis, coord_vector, if_neg (by decide : (1 : I) ≠ 0),
      map_zero, map_one] using h01
  exact zero_ne_one e

lemma contradictionToExistence (h : type_of% @OMA.S_mo_327215.main) : False := by
  have hred : IsReduced affinePlane.left :=
    inferInstanceAs (IsReduced 𝔸(I; Base))
  have : IsAffine affineSpec.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of P)))
  have haff : IsAffine affinePlane.left := IsAffine.of_isIso affineIso.hom.left
  obtain ⟨Y, a, f, hY, hsep, hft, hqc, hb, he⟩ :=
    h affinePlane projectivePlane haff affine_ft hred plane_integral plane_proper translationAction
  letI := a
  letI := hft
  obtain ⟨e, e_eq⟩ := hb
  have hdom : IsDominant f.left := by
    have : IsDominant e.target.ι := by
      constructor
      change Dense (Set.range e.target.ι)
      rw [Scheme.Opens.range_ι]
      exact e.dense_target
    have : IsDominant (e.source.ι ≫ f.left) := by rw [e_eq]; infer_instance
    exact IsDominant.of_comp e.source.ι f.left
  obtain ⟨y, q, hy⟩ := find_point f
  exact orbit_impossible f y q hy he

end

end OMA.P_mo_327215

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327215.main) :=
  OMA.P_mo_327215.contradictionToExistence
