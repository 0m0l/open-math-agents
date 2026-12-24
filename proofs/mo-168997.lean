import OMAStatements.S_mo_168997

open AlgebraicGeometry CategoryTheory
open OMA.S_mo_168997

namespace OMA.P_mo_168997

noncomputable section

abbrev H := MvPolynomial Bool ℂ
abbrev P := MvPolynomial Unit ℂ
abbrev gr := MvPolynomial.homogeneousSubmodule Bool ℂ
local instance : GradedAlgebra gr := MvPolynomial.gradedAlgebra
abbrev z (i : Bool) : H := MvPolynomial.X i
lemma hz (i : Bool) : z i ∈ gr 1 := MvPolynomial.isHomogeneous_X _ _
abbrev ChartRing (i : Bool) := HomogeneousLocalization.Away gr (z i)
abbrev L (i : Bool) := Localization.Away (z i)

def constants : ℂ →+* gr 0 :=
  MvPolynomial.C.codRestrict (SetLike.GradeZero.subring gr) (MvPolynomial.isHomogeneous_C Bool)

variable (i : Bool)

def chartVal : (ChartRing i) →+* (L i) where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

def dehom : H →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = i then 1 else MvPolynomial.X ())

@[simp] lemma dehom_z : dehom i (z i) = 1 := by simp [dehom, z]

lemma dehom_unit : IsUnit ((dehom i) (z i)) := (dehom_z i).symm ▸ isUnit_one

def chartRead : (ChartRing i) →+* P :=
  (IsLocalization.Away.lift (z i) (dehom_unit i)).comp (chartVal i)

lemma chartRead_mk (n : ℕ) (a : H) (ha : a ∈ gr (n • 1)) :
    (chartRead i) (HomogeneousLocalization.Away.mk gr (hz i) n a ha) = (dehom i) a := by
  change IsLocalization.Away.lift (z i) (dehom_unit i) ((chartVal i) _) = _
  rw [show chartVal i (HomogeneousLocalization.Away.mk gr (hz i) n a ha) =
      Localization.mk a ⟨(z i) ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers _) n⟩
    from HomogeneousLocalization.Away.val_mk gr n (hz i) a ha, Localization.mk_eq_mk']
  exact (IsLocalization.lift_mk'_spec (S := (L i)) (M := Submonoid.powers (z i))
    (g := (dehom i)) _ _ _ _).mpr (by simp)

def chartVar (_ : Unit) : (ChartRing i) :=
  HomogeneousLocalization.Away.mk gr (hz i) 1 (z (!i))
    (by simpa using hz (!i))

def chartConst : ℂ →+* (ChartRing i) :=
  (algebraMap (gr 0) (ChartRing i)).comp constants

lemma chartConst_mk (c : ℂ) :
    (chartConst i) c =
      HomogeneousLocalization.Away.mk gr (hz i) 0 (MvPolynomial.C c)
        (by simpa using MvPolynomial.isHomogeneous_C Bool c) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk]
  simp [chartConst, HomogeneousLocalization.fromZeroRingHom, Localization.mk_one_eq_algebraMap,
    constants]
  rfl

def chartWrite : P →+* (ChartRing i) := MvPolynomial.eval₂Hom (chartConst i) (chartVar i)

lemma chartRead_write : (chartRead i).comp (chartWrite i) = RingHom.id P := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [chartWrite, chartConst_mk, chartRead_mk, dehom]
  · intro u
    cases i <;> cases u <;> simp [chartWrite, chartVar, chartRead_mk, dehom, z]

lemma chartVal_const (c : ℂ) :
    (chartVal i) ((chartConst i) c) = algebraMap H (L i) (MvPolynomial.C c) := by
  rw [chartConst_mk]
  change (HomogeneousLocalization.Away.mk gr (hz i) 0 (MvPolynomial.C c) _).val = _
  rw [HomogeneousLocalization.Away.val_mk]
  exact Localization.mk_one_eq_algebraMap _

lemma chartVal_var :
    algebraMap H (L i) (z i) * (chartVal i) ((chartVar i) ()) = algebraMap H (L i) (z (!i)) := by
  change algebraMap H (L i) (z i) * (HomogeneousLocalization.Away.mk gr (hz i) 1 _ _).val = _
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
  simpa [mul_comm] using
    (IsLocalization.mk'_spec' (L i) (z (!i))
      ⟨(z i), Submonoid.mem_powers _⟩)

/-- Clearing powers of the chart coordinate recovers the homogeneous numerator. -/
lemma chartWrite_surj : Function.Surjective (chartWrite i) := by
  intro w
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective gr (hz i) w
  refine ⟨(dehom i) p, ?_⟩
  apply HomogeneousLocalization.val_injective
  change (chartVal i) ((chartWrite i) ((dehom i) p)) = _
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
    eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
  simp only [Subtype.coe_mk, map_pow]
  rw [mul_comm]
  symm
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m i + m (!i) = n := by
    have hh := hp (MvPolynomial.mem_support_iff.mp hm)
    cases i <;> simpa [Finsupp.weight_apply, Finsupp.sum_fintype,
      Fintype.sum_bool, add_comm] using hh
  have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
      MvPolynomial.C (MvPolynomial.coeff m p) * (z i ^ m i * z (!i) ^ m (!i)) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    cases i <;> simp [z, Fintype.prod_bool, mul_comm]
  have hother : (dehom i) (z (!i)) = MvPolynomial.X () := by cases i <;> simp [dehom, z]
  rw [hmon, ← hdeg]
  have hc (c : ℂ) : dehom i (MvPolynomial.C c) = MvPolynomial.C c :=
    MvPolynomial.eval₂Hom_C _ _ _
  have hwc (c : ℂ) : chartWrite i (MvPolynomial.C c) = chartConst i c :=
    MvPolynomial.eval₂Hom_C _ _ _
  have hwx : chartWrite i (MvPolynomial.X ()) = chartVar i () :=
    MvPolynomial.eval₂Hom_X' _ _ _
  simp only [map_mul, map_pow, dehom_z, hother, hc, hwc, hwx, map_one, one_pow, one_mul,
    chartVal_const, pow_add]
  rw [← chartVal_var, mul_pow]
  ring

def chartEquiv : P ≃+* (ChartRing i) :=
  RingEquiv.ofBijective (chartWrite i)
    ⟨Function.LeftInverse.injective (g := (chartRead i)) (fun p => RingHom.congr_fun (chartRead_write i) p), (chartWrite_surj i)⟩


lemma constants_surj : Function.Surjective constants := by
  rintro ⟨x, hx⟩
  have hx' : x ∈ (1 : Submodule ℂ H) := by
    simpa only [MvPolynomial.homogeneousSubmodule_zero] using hx
  obtain ⟨c, hc⟩ := Submodule.mem_one.mp hx'
  exact ⟨c, Subtype.ext hc⟩

lemma adjoin_vars : Algebra.adjoin (gr 0) (Set.range z) = ⊤ := by
  rw [eq_top_iff]
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => exact (Algebra.adjoin (gr 0) (Set.range z)).algebraMap_mem (constants c)
  | add a b ha hb => exact add_mem ha hb
  | mul_X a j ha => exact mul_mem ha (Algebra.subset_adjoin ⟨j, rfl⟩)

abbrev Base := Spec (CommRingCat.of ℂ)
abbrev B := Proj gr

def structureMap : B ⟶ Base := Proj.toSpecZero gr ≫ Spec.map (CommRingCat.ofHom constants)

lemma proper : IsProper structureMap := by
  letI : Algebra.FiniteType (gr 0) H :=
    ⟨⟨Finset.univ.image z, by simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using adjoin_vars⟩⟩
  let e : ℂ ≃+* gr 0 := RingEquiv.ofBijective constants
    ⟨fun _ _ h => MvPolynomial.C_injective Bool ℂ (congrArg Subtype.val h), constants_surj⟩
  letI : IsIso (CommRingCat.ofHom constants) := e.toCommRingCatIso.isIso_hom
  unfold structureMap
  infer_instance

def chart : Spec (CommRingCat.of P) ⟶ B :=
  Spec.map (CommRingCat.ofHom (chartEquiv i).symm.toRingHom) ≫ Proj.awayι gr (z i) (hz i) Nat.zero_lt_one

lemma chart_over : Proj.awayι gr (z i) (hz i) Nat.zero_lt_one ≫ structureMap =
    Spec.map (CommRingCat.ofHom (chartConst i)) := by
  simp only [structureMap, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

lemma smooth : Smooth structureMap := by
  let cover := B.openCoverOfIsOpenCover (fun j : Bool => Proj.basicOpen gr (z j))
    (Proj.iSup_basicOpen_eq_top' gr z (fun j => ⟨1, hz j⟩) adjoin_vars)
  letI : ∀ j : cover.I₀, IsAffine (cover.X j) := fun j =>
    Proj.isAffineOpen_basicOpen gr (z j) (hz j) Nat.zero_lt_one
  apply HasRingHomProperty.of_source_openCover (P := @Smooth.{0}) cover
  intro j
  apply HasRingHomProperty.appTop (P := @Smooth.{0})
  change Bool at j
  change Smooth ((Proj.basicOpen gr (z j)).ι ≫ structureMap)
  letI : MorphismProperty.RespectsIso (@Smooth.{0}) := by
    rw [HasRingHomProperty.eq_affineLocally (@Smooth.{0})]
    exact affineLocally_respectsIso _ RingHom.Smooth.propertyIsLocal.respectsIso
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Smooth.{0})
    (Proj.basicOpenIsoSpec gr (z j) (hz j) Nat.zero_lt_one).inv, ← Category.assoc,
    ← Proj.awayι, chart_over, HasRingHomProperty.Spec_iff (P := @Smooth.{0})]
  have hp : (MvPolynomial.C : ℂ →+* P).Smooth := by
    rw [show (MvPolynomial.C : ℂ →+* P) = algebraMap ℂ P from rfl, RingHom.smooth_algebraMap]
    exact ⟨inferInstance, inferInstance⟩
  have he : (chartEquiv j).toRingHom.Smooth := RingHom.Smooth.of_bijective (chartEquiv j).bijective
  have heq : (chartEquiv j).toRingHom.comp MvPolynomial.C = chartConst j := by
    apply RingHom.ext
    intro c
    exact MvPolynomial.eval₂Hom_C (chartConst j) (chartVar j) c
  change (chartConst j).Smooth
  rw [← heq]
  exact hp.comp he

lemma chart_over_base : chart i ≫ structureMap =
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* P)) := by
  rw [chart, Category.assoc, chart_over, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change (chartEquiv i).symm (chartConst i c) = MvPolynomial.C c
  apply (chartEquiv i).injective
  simp [chartEquiv, chartWrite]

def pointMap (n : ℕ) : Base ⟶ B :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Unit => (n : ℂ)))) ≫ chart false

def point (n : ℕ) : B := pointMap n (IsLocalRing.closedPoint ℂ)

lemma point_closed (n : ℕ) : IsClosed ({point n} : Set B) := by
  have h : pointMap n ≫ structureMap = 𝟙 Base := by
    rw [pointMap, Category.assoc, chart_over_base, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact MvPolynomial.eval_C (f := fun _ : Unit => (n : ℂ)) c
  letI : IsClosedImmersion (pointMap n) := isClosedImmersion_of_comp_eq_id _ _ h
  let p : Base := IsLocalRing.closedPoint ℂ
  have hc : IsClosed ((pointMap n) '' ({p} : Set Base)) :=
    (pointMap n).isClosedEmbedding.isClosedMap _ isClosed_singleton
  rw [Set.image_singleton] at hc
  exact hc

lemma point_injective : Function.Injective point := by
  intro m n he
  have hi : Function.Injective (chart false) := by
    letI : IsIso (CommRingCat.ofHom (chartEquiv false).symm.toRingHom) :=
      (chartEquiv false).symm.toCommRingCatIso.isIso_hom
    have : IsOpenImmersion (chart false) := by unfold chart; infer_instance
    exact (chart false).isOpenEmbedding.injective
  change chart false (PrimeSpectrum.comap (MvPolynomial.eval (fun _ : Unit => (m : ℂ)))
    (IsLocalRing.closedPoint ℂ)) =
    chart false (PrimeSpectrum.comap (MvPolynomial.eval (fun _ : Unit => (n : ℂ)))
      (IsLocalRing.closedPoint ℂ)) at he
  have h := congrArg PrimeSpectrum.asIdeal (hi he)
  have hm : MvPolynomial.X () - MvPolynomial.C (m : ℂ) ∈
      (PrimeSpectrum.comap (MvPolynomial.eval (fun _ : Unit => (m : ℂ))) (IsLocalRing.closedPoint ℂ)).asIdeal := by
    simp
  rw [h] at hm
  have hn : (n : ℂ) - (m : ℂ) = 0 := by simpa [IsLocalRing.closedPoint, IsLocalRing.maximalIdeal_eq_bot] using hm
  exact_mod_cast (sub_eq_zero.mp hn).symm

end

end OMA.P_mo_168997

open OMA.P_mo_168997 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168997.main) := by
  classical
  intro h
  let k (x : B) : ℕ := if hx : ∃ n, point n = x then Nat.succ hx.choose else 1
  have hk (x : B) : k x ≠ 0 := by
    dsimp only [k]
    split <;> simp
  have hpoint (n : ℕ) : k (point n) = n + 1 := by
    have hx : ∃ j, point j = point n := ⟨n, rfl⟩
    simp only [k, dif_pos hx, point_injective hx.choose_spec, Nat.succ_eq_add_one]
  let D : HodgeFamilyData 0 B B (fun _ => ℤ) :=
    { toSpecB := structureMap
      smoothB := smooth
      properB := proper
      toSpecX := structureMap
      smoothX := smooth
      properX := proper
      pi := 𝟙 B
      pi_smooth := inferInstance
      pi_proper := inferInstance
      Alg := fun x => AddSubgroup.zmultiples (k x : ℤ)
      rational_hodge := fun x _ h => ⟨k x, hk x, h, by simp [zsmul_eq_mul, mul_comm]⟩ }
  obtain ⟨d, hd, hD⟩ := h D
  have hm := hD (point d) (point_closed d) 1
  change (d : ℤ) • (1 : ℤ) ∈ AddSubgroup.zmultiples (k (point d) : ℤ) at hm
  rw [hpoint, zsmul_eq_mul, mul_one, AddSubgroup.mem_zmultiples_iff] at hm
  obtain ⟨a, ha⟩ := hm
  rw [zsmul_eq_mul] at ha
  have ha' : (↑(d + 1) : ℤ) ∣ d := ⟨a, by simpa [mul_comm] using ha.symm⟩
  have hn : d + 1 ∣ d := by exact_mod_cast ha'
  exact (Nat.not_succ_le_self d) (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hn)
