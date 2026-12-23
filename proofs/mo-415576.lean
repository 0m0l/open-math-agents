import OMAStatements.S_mo_415576

-- Problem: Smooth fibers in Stein factorization
-- Upstream: formal-conjectures statements/mo-415576.lean:0
-- Credit: @mrcoven94

/-!
The graded coordinate rings use additive monoid algebras. An exponent consists of
a homogeneous degree and two lattice coordinates. In a degree-zero localization,
the chart shift subtracts the homogeneous degree times the denominator's exponent.

This file establishes the coordinate rings, affine charts, and maps of the
counterexample. The Stein condition on all opens and the scheme-theoretic fibers
are still needed to refute the statement.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators
open HomogeneousLocalization

noncomputable section

namespace SteinCounterexample

universe u

private abbrev K := ULift.{u} ℂ
private abbrev X2 := ℤ × ℤ
private abbrev Exponent := ℕ × X2

private def X52 {ι : Type*} (p : ι → X2) : ι → Exponent :=
  fun i => (1, p i)

private def X6 {ι : Type*} (p : ι → X2) : AddSubmonoid Exponent :=
  AddSubmonoid.closure (Set.range (X52 p))

private def X27 {ι : Type*} (p : ι → X2) (i : ι) : X6 p :=
  ⟨X52 p i, AddSubmonoid.subset_closure ⟨i, rfl⟩⟩

private abbrev Coord {ι : Type*} (p : ι → X2) :=
  AddMonoidAlgebra K.{u} (X6 p)

private abbrev degree {ι : Type*} (p : ι → X2) : X6 p →+ ℕ where
  toFun m := m.val.1
  map_zero' := rfl
  map_add' _ _ := rfl

private abbrev X10 {ι : Type*} (p : ι → X2) :=
  AddMonoidAlgebra.gradeBy K.{u} (degree p)

private abbrev X9 {ι : Type*} (p : ι → X2) (i : ι) : Coord.{u} p :=
  AddMonoidAlgebra.single (X27 p i) 1

private theorem coordinate_homogeneous {ι : Type*} (p : ι → X2) (i : ι) :
    X9.{u} p i ∈ X10 p 1 :=
  AddMonoidAlgebra.single_mem_gradeBy (degree p) (X27 p i) 1

private theorem degree_zero {ι : Type*} (p : ι → X2) (m : X6 p)
    (hm : degree p m = 0) : m = 0 := by
  suffices ∀ m ∈ X6 p, (m : Exponent).1 = 0 → m = 0 by
    exact Subtype.ext (this _ m.property hm)
  intro m hm
  induction hm using AddSubmonoid.closure_induction with
  | mem m hm =>
    obtain ⟨i, rfl⟩ := hm
    simp [X52]
  | zero => simp
  | add m n _ _ ih₁ ih₂ =>
    change m.1 + n.1 = 0 → m + n = 0
    intro h
    rw [ih₁ (by omega), ih₂ (by omega), add_zero]

private theorem adjoin_coordinates {ι : Type*} (p : ι → X2) :
    Algebra.adjoin K.{u} (Set.range (X9.{u} p)) = ⊤ := by
  classical
  let A := Algebra.adjoin K.{u} (Set.range (X9.{u} p))
  have hmono : ∀ m : X6 p, AddMonoidAlgebra.single m (1 : K.{u}) ∈ A := by
    let S : AddSubmonoid (X6 p) :=
      { carrier := {m | AddMonoidAlgebra.single m (1 : K.{u}) ∈ A}
        zero_mem' := by
          change AddMonoidAlgebra.single 0 (1 : K.{u}) ∈ A
          rw [← AddMonoidAlgebra.one_def]
          exact A.one_mem
        add_mem' := by
          intro a b ha hb
          change AddMonoidAlgebra.single (a + b) (1 : K.{u}) ∈ A
          rw [← mul_one (1 : K.{u}), ← AddMonoidAlgebra.single_mul_single]
          exact A.mul_mem ha hb }
    have hin : X6 p ≤ S.map (X6 p).subtype := by
      apply AddSubmonoid.closure_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨X27 p i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩
    intro m
    obtain ⟨r, hr, he⟩ := hin m.property
    rwa [show r = m from Subtype.ext he] at hr
  rw [← top_le_iff]
  intro f _
  change f ∈ A
  refine AddMonoidAlgebra.induction f A.zero_mem ?_
  intro m c f _ _ hf
  apply A.add_mem _ hf
  have he : AddMonoidAlgebra.single m c =
      AddMonoidAlgebra.single m (1 : K.{u}) * algebraMap K.{u} (Coord.{u} p) c := by
    change _ = AddMonoidAlgebra.single m 1 * AddMonoidAlgebra.single 0 c
    rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [he]
  exact A.mul_mem (hmono m) (A.algebraMap_mem c)

private def X47 {ι : Type*} (p : ι → X2) :
    (ι →₀ ℕ) →+ X6 p :=
  Finsupp.liftAddHom (fun i => multiplesHom _ (X27 p i))

@[simp] private theorem exponentMap_single {ι : Type*} (p : ι → X2) (i : ι) :
    X47 p (Finsupp.single i 1) = X27 p i := by
  simp [X47]

private theorem exponentMap_degree {ι : Type*} (p : ι → X2) :
    (degree p).comp (X47 p) = Finsupp.degree := by
  ext i
  simp [degree, X27, X52]

private def X36 {ι : Type*} (p : ι → X2) :
    MvPolynomial ι K.{u} →ₐ[K.{u}] Coord.{u} p :=
  MvPolynomial.aeval (X9 p)

private theorem evalCoordinates_eq_mapDomain {ι : Type*} (p : ι → X2) :
    X36.{u} p =
      AddMonoidAlgebra.mapDomainAlgHom K.{u} K.{u} (X47 p) := by
  ext i : 1
  rw [X36, MvPolynomial.aeval_X]
  change X9 p i =
    AddMonoidAlgebra.mapDomain (X47 p) (AddMonoidAlgebra.single _ _)
  rw [AddMonoidAlgebra.mapDomain_single, exponentMap_single]

private def X17 {ι : Type*} (p : ι → X2) :
    MvPolynomial.homogeneousSubmodule ι K.{u} →+*ᵍ X10.{u} p where
  toRingHom := (X36 p).toRingHom
  map_mem := by
    classical
    intro i a ha
    rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported] at ha
    change ∀ m, m ∈ ((X36.{u} p) a).coeff.support → degree p m = i
    rw [evalCoordinates_eq_mapDomain]
    intro m hm
    change m ∈ (Finsupp.mapDomain (X47 p) (AddMonoidAlgebra.coeff a)).support at hm
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
    have hdi : d.degree = i := ha hd
    exact (DFunLike.congr_fun (exponentMap_degree p) d).trans hdi

private theorem evalCoordinates_surjective {ι : Type*} (p : ι → X2) :
    Function.Surjective (X36.{u} p) := by
  rw [← AlgHom.range_eq_top]
  refine top_unique ?_
  rw [← adjoin_coordinates p, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩

section ProjectivePresentation

open HomogeneousIdeal

local instance (ι : Type) : GradedAlgebra (MvPolynomial.homogeneousSubmodule ι K.{u}) :=
  MvPolynomial.gradedAlgebra

private theorem vars_span_irrelevant (ι : Type) :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι K.{u})).toIdeal ≤
      Ideal.span (Set.range MvPolynomial.X) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro d hd a ha
  change a ∈ MvPolynomial.idealOfVars ι K.{u}
  rw [← pow_one (MvPolynomial.idealOfVars ι K.{u}), MvPolynomial.mem_pow_idealOfVars_iff]
  intro m hm
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported] at ha
  exact (show 1 ≤ d by omega).trans_eq (ha hm).symm

private theorem lift_coordinate_grade {ι : Type} (p : ι → X2) {b : Coord.{u} p} {n : ℕ}
    (hb : b ∈ X10 p n) :
    ∃ a ∈ MvPolynomial.homogeneousSubmodule ι K.{u} n, X17 p a = b := by
  obtain ⟨a, ha⟩ := evalCoordinates_surjective p b
  refine ⟨(DirectSum.decompose (MvPolynomial.homogeneousSubmodule ι K.{u}) a n).val,
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule ι K.{u}) a n).property, ?_⟩
  have he : X17 p a = b := ha
  rw [(X17 p).map_directSumDecompose, he, DirectSum.decompose_of_mem _ hb,
    DirectSum.of_eq_same]

private theorem gradedEval_irrelevant {ι : Type} (p : ι → X2) :
    HomogeneousIdeal.irrelevant (X10.{u} p) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι K.{u})).map
        (X17 p) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn b hb
  obtain ⟨a, ha, rfl⟩ := lift_coordinate_grade p hb
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ hn ha)

private theorem coords_span_irrelevant {ι : Type} (p : ι → X2) :
    (HomogeneousIdeal.irrelevant (X10.{u} p)).toIdeal ≤
      Ideal.span (Set.range (X9.{u} p)) := by
  have hi : (HomogeneousIdeal.irrelevant (X10.{u} p)).toIdeal ≤
      ((HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι K.{u})).map
        (X17 p)).toIdeal := gradedEval_irrelevant p
  refine hi.trans ?_
  rw [HomogeneousIdeal.toIdeal_map]
  refine (Ideal.map_mono (vars_span_irrelevant ι)).trans ?_
  rw [Ideal.map_span, ← Set.range_comp]
  apply le_of_eq
  congr 1
  ext r
  simp only [Set.mem_range, Function.comp_apply]
  have h (i : ι) : X17.{u} p (MvPolynomial.X i) = X9 p i :=
    MvPolynomial.aeval_X _ _
  simp only [h]

private abbrev X11 {ι : Type} (p : ι → X2) : Scheme.{u} :=
  Proj (X10.{u} p)

private def X13 {ι : Type} (p : ι → X2) :
    X11.{u} p ⟶ OMA.S_mo_415576.complexBase.{u} :=
  Proj.toSpecZero (X10.{u} p) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K.{u} (X10.{u} p 0)))

private def X46 {ι : Type} (p : ι → X2) (i : ι) :
    Spec (CommRingCat.of (Away (X10.{u} p) (X9 p i))) ⟶ X11.{u} p :=
  Proj.awayι _ _ (coordinate_homogeneous p i) Nat.one_pos

private def allChartCover {ι : Type} (p : ι → X2) :
    (X11.{u} p).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan _ _ (coordinate_homogeneous p) (fun _ => Nat.one_pos)
    (coords_span_irrelevant p)

private def X12 {n : ℕ} (p : Fin (n + 1) → X2) :
    X11.{u} p ⟶ Proj (OMA.S_mo_415576.complexProjectiveGrading.{u} n) :=
  Proj.map (X17 p) (gradedEval_irrelevant p)

private theorem awayMap_gradedEval_surjective {ι : Type} (p : ι → X2) (i : ι) :
    Function.Surjective (Away.map (X17.{u} p) (MvPolynomial.X i)) := by
  intro b
  have hi : MvPolynomial.X i ∈ MvPolynomial.homogeneousSubmodule ι K.{u} 1 :=
    MvPolynomial.isHomogeneous_X _ _
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ ((X17 p).map_mem hi) b
  obtain ⟨c, hc, rfl⟩ := lift_coordinate_grade p ha
  exact ⟨Away.mk _ hi n c hc, by rw [Away.map_mk]⟩

private theorem projectiveEmbedding_closed {n : ℕ} (p : Fin (n + 1) → X2) :
    IsClosedImmersion (X12.{u} p) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K.{u}
  let C := Proj.affineOpenCoverOfIrrelevantLESpan 𝒜 MvPolynomial.X
    (fun i => MvPolynomial.isHomogeneous_X K.{u} i) (fun _ => Nat.one_pos)
    (vars_span_irrelevant (Fin (n + 1)))
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) C.openCover).mpr
  intro i
  change Fin (n + 1) at i
  let hi : MvPolynomial.X i ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K.{u} 1 :=
    MvPolynomial.isHomogeneous_X _ _
  let d := Spec.map (CommRingCat.ofHom (Away.map (X17.{u} p) (MvPolynomial.X i)))
  let j := Proj.awayι (X10.{u} p) (X17 p (MvPolynomial.X i))
    ((X17 p).map_mem hi) Nat.one_pos
  let k := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K.{u})
    (MvPolynomial.X i) hi Nat.one_pos
  have hs : IsPullback d j k (X12 p) := by
    have : IsOpenImmersion k := inferInstanceAs (IsOpenImmersion
      (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K.{u}) _ hi Nat.one_pos))
    refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
    · exact Proj.awayι_comp_map (X17 p) (gradedEval_irrelevant p) Nat.one_pos _ hi
    · change X12 p ⁻¹ᵁ (Proj.awayι
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K.{u}) _ hi Nat.one_pos).opensRange =
          j.opensRange
      rw [Proj.opensRange_awayι, X12, Proj.map_preimage_basicOpen]
      exact (Proj.opensRange_awayι _ _ _ _).symm
  show IsClosedImmersion (pullback.snd (X12 p) k)
  have hd : IsClosedImmersion d :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom
      (Away.map (X17.{u} p) (MvPolynomial.X i))) (awayMap_gradedEval_surjective p i)
  exact (MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion)
    (Arrow.isoMk hs.flip.isoPullback (Iso.refl _) (by
      change hs.flip.isoPullback.hom ≫ _ = d ≫ 𝟙 _
      rw [Category.comp_id]
      exact hs.flip.isoPullback_hom_snd))).mp hd

end ProjectivePresentation

private def shift (v : X2) : Exponent →+ X2 where
  toFun a := a.2 - a.1 • v
  map_zero' := by simp
  map_add' a b := by
    change a.2 + b.2 - (a.1 + b.1) • v = _
    rw [add_nsmul]
    abel

private def X1 {ι : Type*} (p : ι → X2) (i : ι) : AddSubmonoid X2 :=
  (X6 p).map (shift (p i))

private theorem chartMonoid_eq_closure {ι : Type*} (p : ι → X2) (i : ι) :
    X1 p i = AddSubmonoid.closure (Set.range fun j => p j - p i) := by
  rw [X1, X6, AddMonoidHom.map_mclosure, ← Set.range_comp]
  congr 1
  ext x
  simp [shift, X52, Function.comp_def]

private def X30 {ι : Type*} (p : ι → X2) (i : ι) :
    X6 p →+ X1 p i where
  toFun a := ⟨shift (p i) a.val, ⟨a.val, a.property, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add (shift (p i)) a.val b.val)

@[simp] private theorem chartShift_generator {ι : Type*} (p : ι → X2) (i : ι) :
    X30 p i (X27 p i) = 0 := by
  apply Subtype.ext
  change p i - (1 : ℕ) • p i = 0
  rw [one_nsmul, sub_self]

private abbrev Chart {ι : Type*} (p : ι → X2) (i : ι) :=
  AddMonoidAlgebra K.{u} (X1 p i)

private def shiftAlg {ι : Type*} (p : ι → X2) (i : ι) :
    Coord.{u} p →ₐ[K.{u}] Chart.{u} p i :=
  AddMonoidAlgebra.mapDomainAlgHom K.{u} K.{u} (X30 p i)

@[simp] private theorem shiftAlg_coordinate {ι : Type*} (p : ι → X2) (i : ι) :
    shiftAlg.{u} p i (X9 p i) = 1 := by
  change AddMonoidAlgebra.mapDomain (X30 p i) (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single, chartShift_generator, ← AddMonoidAlgebra.one_def]

private def X19 {ι : Type*} (p : ι → X2) (i : ι) :
    Away (X10.{u} p) (X9 p i) →+* Chart.{u} p i :=
  (Localization.awayLift (shiftAlg p i).toRingHom (X9 p i)
    (by simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, shiftAlg_coordinate]
      using (isUnit_one : IsUnit (1 : Chart.{u} p i)))).comp (algebraMap _ _)

@[simp] private theorem awayToChart_mk {ι : Type*} (p : ι → X2) (i : ι)
    (n : ℕ) (a : Coord.{u} p) (ha : a ∈ X10 p (n • (1 : ℕ))) :
    X19 p i (Away.mk (X10 p) (coordinate_homogeneous p i) n a ha) =
      shiftAlg p i a := by
  unfold X19
  simp only [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  rw [Away.val_mk, Localization.awayLift_mk (v := 1) (hv := by simp), one_pow, mul_one]
  rfl

private theorem awayToChart_injective {ι : Type*} (p : ι → X2) (i : ι) :
    Function.Injective (X19.{u} p i) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective _ (coordinate_homogeneous p i) a
  rw [awayToChart_mk] at ha
  suffices b = 0 by
    apply mk_eq_zero_of_num
    exact Subtype.ext this
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro d
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hd : d ∈ b.coeff.support
  · let S : Set (X6 p) := {m | degree p m = n}
    have hS : (b.coeff.support : Set (X6 p)) ⊆ S := by
      intro m hm
      exact (hb m hm).trans (by simp)
    have hshift : Set.InjOn (X30 p i) S := by
      intro x hx y hy he
      apply Subtype.ext
      change x.val.1 = n at hx
      change y.val.1 = n at hy
      have he' := congrArg Subtype.val he
      change x.val.2 - x.val.1 • p i = y.val.2 - y.val.1 • p i at he'
      rw [hx, hy] at he'
      exact Prod.ext (hx.trans hy.symm) (sub_left_injective he')
    have h := Finsupp.mapDomain_apply' S b.coeff hS hshift (hS hd)
    change AddMonoidAlgebra.mapDomain (X30 p i) b = 0 at ha
    have ha' := congrArg AddMonoidAlgebra.coeff ha
    change Finsupp.mapDomain (X30 p i) b.coeff = (0 : Chart.{u} p i).coeff at ha'
    rw [ha', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    exact h.symm
  · exact Finsupp.notMem_support_iff.mp hd

private theorem awayToChart_surjective {ι : Type*} (p : ι → X2) (i : ι) :
    Function.Surjective (X19.{u} p i) := by
  intro b
  refine AddMonoidAlgebra.induction b ⟨0, map_zero _⟩ ?_
  intro m c f _ _ hf
  obtain ⟨a, ha, he⟩ := m.property
  let r : X6 p := ⟨a, ha⟩
  have hmem : AddMonoidAlgebra.single r c ∈ X10.{u} p (a.1 • (1 : ℕ)) := by
    have he' : a.1 • (1 : ℕ) = degree p r := by change a.1 • (1 : ℕ) = a.1; simp
    rw [he']
    exact AddMonoidAlgebra.single_mem_gradeBy (degree p) r c
  obtain ⟨q, rfl⟩ := hf
  refine ⟨Away.mk _ (coordinate_homogeneous p i) a.1 _ hmem + q, ?_⟩
  rw [map_add, awayToChart_mk]
  congr 1
  change AddMonoidAlgebra.mapDomain (X30 p i) (AddMonoidAlgebra.single r c) = _
  rw [AddMonoidAlgebra.mapDomain_single, show X30 p i r = m from Subtype.ext he]

private def awayEquivChart {ι : Type*} (p : ι → X2) (i : ι) :
    Away (X10.{u} p) (X9 p i) ≃+* Chart.{u} p i :=
  RingEquiv.ofBijective (X19 p i) ⟨awayToChart_injective p i, awayToChart_surjective p i⟩

private abbrev X53 := AddMonoidAlgebra K.{u} X2

private instance (S : AddSubmonoid X2) : UniqueSums S :=
  UniqueSums.of_injective_addHom
    ({ toFun := Subtype.val, map_add' := fun _ _ => rfl } : S →ₙ+ X2)
    Subtype.val_injective inferInstance

private def X16 (S : AddSubmonoid X2) :
    AddMonoidAlgebra K.{u} S →ₐ[K.{u}] X53.{u} :=
  AddMonoidAlgebra.mapDomainAlgHom _ _ S.subtype

private def X0 {ι : Type} (p : ι → X2) (i : ι) :
    Spec (CommRingCat.of (Chart.{u} p i)) ⟶ X11.{u} p :=
  Spec.map (CommRingCat.ofHom (X19 p i)) ≫ X46 p i

private instance {ι : Type} (p : ι → X2) (i : ι) :
    IsOpenImmersion (X0.{u} p i) := by
  have hr : IsIso (CommRingCat.ofHom (X19.{u} p i)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (awayEquivChart p i).bijective
  have hs : IsIso (Spec.map (CommRingCat.ofHom (X19.{u} p i))) :=
    inferInstanceAs (IsIso (Scheme.Spec.map (CommRingCat.ofHom (X19.{u} p i)).op))
  have ht : IsOpenImmersion (X46.{u} p i) :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι (X10 p) (X9 p i)
      (coordinate_homogeneous p i) Nat.one_pos))
  exact IsOpenImmersion.comp _ _

private theorem useChart_range {ι : Type} (p : ι → X2) (i : ι) :
    (X0.{u} p i).opensRange = Proj.basicOpen (X10 p) (X9 p i) := by
  have hr : IsIso (CommRingCat.ofHom (X19.{u} p i)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (awayEquivChart p i).bijective
  have hs : IsIso (Spec.map (CommRingCat.ofHom (X19.{u} p i))) :=
    inferInstanceAs (IsIso (Scheme.Spec.map (CommRingCat.ofHom (X19.{u} p i)).op))
  have ht : IsOpenImmersion (X46.{u} p i) :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι (X10 p) (X9 p i)
      (coordinate_homogeneous p i) Nat.one_pos))
  change (Spec.map (CommRingCat.ofHom (X19 p i)) ≫
    X46 p i).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact Proj.opensRange_awayι _ _ _ _

private abbrev X28 {ι : Type*} (p : ι → X2) (a : X6 p) : Coord.{u} p :=
  AddMonoidAlgebra.single a 1

private def X43 {ι : Type*} (p : ι → X2) : Coord.{u} p →+* X53.{u} :=
  (AddMonoidAlgebra.mapDomainAlgHom K.{u} K.{u}
    ((AddMonoidHom.snd ℕ X2).comp (X6 p).subtype)).toRingHom

@[simp] private theorem forgetDegree_monomial {ι : Type*} (p : ι → X2)
    (a : X6 p) :
    X43.{u} p (X28 p a) = AddMonoidAlgebra.single a.val.2 1 :=
  AddMonoidAlgebra.mapDomain_single

private theorem monomial_mul {ι : Type*} (p : ι → X2) (a b : X6 p) :
    X28.{u} p (a + b) = X28 p a * X28 p b := by
  simp [X28, AddMonoidAlgebra.single_mul_single]

private def X21 (v : X2) : X53.{u} :=
  AddMonoidAlgebra.single (-v) 1

private theorem inverseMonomial_mul (a b : X2) :
    X21.{u} (a + b) = X21 a * X21 b := by
  simp [X21, AddMonoidAlgebra.single_mul_single, add_comm]

private theorem forgetDegree_mul_inv {ι : Type*} (p : ι → X2) (a : X6 p) :
    X43.{u} p (X28 p a) * X21 a.val.2 = 1 := by
  rw [forgetDegree_monomial, X21, AddMonoidAlgebra.single_mul_single, add_neg_cancel,
    mul_one, ← AddMonoidAlgebra.one_def]

private def X37 {ι : Type*} (p : ι → X2) (a : X6 p) :
    Away (X10.{u} p) (X28 p a) →+* X53.{u} :=
  (Localization.awayLift (X43 p) (X28 p a)
    (IsUnit.of_mul_eq_one _ (forgetDegree_mul_inv p a))).comp (algebraMap _ _)

private theorem awayToLaurent_mk {ι : Type*} (p : ι → X2) (a : X6 p)
    {d : ℕ} (h : X28.{u} p a ∈ X10 p d) (n : ℕ) (b : Coord.{u} p)
    (hb : b ∈ X10 p (n • d)) :
    X37 p a (Away.mk (X10 p) h n b hb) =
      X43 p b * X21 a.val.2 ^ n := by
  simp only [X37, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk]
  exact Localization.awayLift_mk _ _ _ _ (forgetDegree_mul_inv p a) n

private theorem awayToLaurent_transition {ι : Type*} (p : ι → X2)
    (a b : X6 p) {d e : ℕ}
    (ha : X28.{u} p a ∈ X10 p d) (hb : X28.{u} p b ∈ X10 p e) :
    (X37 p (a + b)).comp (awayMap (X10 p) hb (monomial_mul p a b)) =
      X37 p a := by
  ext z : 1
  obtain ⟨n, c, hc, rfl⟩ := Away.mk_surjective _ ha z
  rw [RingHom.comp_apply, awayMap_mk, awayToLaurent_mk, awayToLaurent_mk, map_mul, map_pow]
  rw [show (a + b).val.2 = a.val.2 + b.val.2 from rfl, inverseMonomial_mul, mul_pow]
  rw [mul_assoc, mul_left_comm ((X43 p (X28 p b)) ^ n), ← mul_assoc _ _,
    ← mul_pow, forgetDegree_mul_inv, one_pow, mul_one]

private theorem awayToLaurent_coordinate {ι : Type*} (p : ι → X2) (i : ι) :
    X37.{u} p (X27 p i) =
      (X16 (X1 p i)).toRingHom.comp (X19 p i) := by
  ext z : 1
  obtain ⟨n, c, hc, rfl⟩ := Away.mk_surjective _ (coordinate_homogeneous p i) z
  change X37 p (X27 p i) (Away.mk _ (coordinate_homogeneous p i) n c hc) =
    X16 _ (X19 p i (Away.mk _ (coordinate_homogeneous p i) n c hc))
  rw [awayToChart_mk, awayToLaurent_mk]
  have hcoeff : ∀ m ∈ c.coeff.support, m.val.1 = n := by
    intro m hm
    have hh := hc m hm
    change m.val.1 = n • (1 : ℕ) at hh
    simpa using hh
  classical
  let F : Coord.{u} p →+ X53.{u} :=
    (AddMonoidAlgebra.mapDomainAlgHom K.{u} K.{u} (X30 p i)).toAddMonoidHom
      |> (X16 (X1 p i)).toAddMonoidHom.comp
  have hl : ∀ m ∈ c.coeff.support,
      X43 p (AddMonoidAlgebra.single m (c.coeff m)) * X21 (p i) ^ n =
        F (AddMonoidAlgebra.single m (c.coeff m)) := by
    intro m hm
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m (c.coeff m)) * _ =
      AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m _))
    simp only [AddMonoidAlgebra.mapDomain_single]
    have hpow (v : X2) (k : ℕ) :
        (X21.{u} v) ^ k = AddMonoidAlgebra.single (k • -v) 1 := by
      induction k with
      | zero => rw [pow_zero, zero_nsmul, ← AddMonoidAlgebra.one_def]
      | succ k ih =>
        rw [pow_succ, ih, X21, AddMonoidAlgebra.single_mul_single, mul_one, succ_nsmul]
    rw [hpow, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    change m.val.2 + n • -(p i) = m.val.2 - m.val.1 • p i
    rw [hcoeff m hm, smul_neg, sub_eq_add_neg]
  change X43 p c * X21 (p i) ^ n = F c
  conv => enter [1, 1, 2]; rw [← c.sum_coeff_single]
  conv => enter [2, 2]; rw [← c.sum_coeff_single]
  simp only [Finsupp.sum, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl hl

private def X24 {ι : Type} (p : ι → X2) (i : ι) :
    Spec (CommRingCat.of X53.{u}) ⟶ Spec (CommRingCat.of (Chart.{u} p i)) :=
  Spec.map (CommRingCat.ofHom (X16 _).toRingHom)

private theorem torusChart_agrees {ι : Type} (p : ι → X2) (i j : ι) :
    X24.{u} p i ≫ X0 p i = X24 p j ≫ X0 p j := by
  let F (a : {m : X6 p // degree p m = 2}) :
      Spec (CommRingCat.of X53.{u}) ⟶ X11.{u} p :=
    Spec.map (CommRingCat.ofHom (X37 p a.val)) ≫
      Proj.awayι (X10 p) (X28 p a.val)
        (by
          have h : X28.{u} p a.val ∈ X10 p (degree p a.val) :=
            AddMonoidAlgebra.single_mem_gradeBy (degree p) a.val 1
          exact Eq.mp (congrArg (fun n => X28.{u} p a.val ∈ X10 p n) a.property) h) (by decide : 0 < 2)
  have eq (a b : ι) :
      X24.{u} p a ≫ X0 p a =
        F ⟨X27 p a + X27 p b, rfl⟩ := by
    unfold F
    rw [X24, X0, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom
      ((X16 (X1 p a)).toRingHom.comp (X19 p a))) ≫ _ = _
    rw [← awayToLaurent_coordinate]
    rw [← Proj.SpecMap_awayMap_awayι (X10 p) (coordinate_homogeneous p a) Nat.one_pos
      (coordinate_homogeneous p b) (monomial_mul p _ _)]
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    exact congrArg CommRingCat.ofHom
      (awayToLaurent_transition p _ _ (coordinate_homogeneous p a)
        (coordinate_homogeneous p b)).symm
  rw [eq i j, eq j i]
  exact congrArg F (Subtype.ext (add_comm _ _))

private def X3 : Fin 6 → X2 := ![(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3)]
private def X7 : Fin 9 → X2 :=
  ![(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4)]
private def X4 : Fin 8 → X2 :=
  ![(0, 0), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4)]

private def X23 (slope : ℤ) (reverseX reverseT : Bool) : AddSubmonoid X2 where
  carrier := {w | (if reverseX then w.1 ≤ 0 else 0 ≤ w.1) ∧
    (if reverseT then w.2 ≤ slope * w.1 else slope * w.1 ≤ w.2)}
  zero_mem' := by cases reverseX <;> cases reverseT <;> simp
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h₁ h₂
    change (if reverseX then a ≤ 0 else 0 ≤ a) ∧
      (if reverseT then b ≤ slope * a else slope * a ≤ b) at h₁
    change (if reverseX then c ≤ 0 else 0 ≤ c) ∧
      (if reverseT then d ≤ slope * c else slope * c ≤ d) at h₂
    change (if reverseX then a + c ≤ 0 else 0 ≤ a + c) ∧
      (if reverseT then b + d ≤ slope * (a + c) else slope * (a + c) ≤ b + d)
    cases reverseX <;> cases reverseT <;> simp only [Bool.false_eq_true, if_false, if_true,
      mul_add] at h₁ h₂ ⊢ <;> omega

private instance (w : X2) (slope : ℤ) (sx st : Bool) :
    Decidable (w ∈ X23 slope sx st) := by
  change Decidable ((if sx then w.1 ≤ 0 else 0 ≤ w.1) ∧
    (if st then w.2 ≤ slope * w.1 else slope * w.1 ≤ w.2))
  cases sx <;> cases st <;> infer_instance

private def X48 (slope : ℤ) (reverseX : Bool) : X2 :=
  if reverseX then (-1, -slope) else (1, slope)

private def X49 (reverseT : Bool) : X2 :=
  if reverseT then (0, -1) else (0, 1)

private theorem quadrant_le (slope : ℤ) (reverseX reverseT : Bool) (S : AddSubmonoid X2)
    (hx : X48 slope reverseX ∈ S) (ht : X49 reverseT ∈ S) :
    X23 slope reverseX reverseT ≤ S := by
  rintro ⟨a, b⟩ hm
  let n := (if reverseX then -a else a).toNat
  let m := (if reverseT then slope * a - b else b - slope * a).toNat
  have h := S.add_mem (S.nsmul_mem hx n) (S.nsmul_mem ht m)
  convert h using 1
  change (a, b) = n • X48 slope reverseX + m • X49 reverseT
  change (if reverseX then a ≤ 0 else 0 ≤ a) ∧
    (if reverseT then b ≤ slope * a else slope * a ≤ b) at hm
  have hm₁ : 0 ≤ (if reverseX then -a else a) := by cases reverseX <;> simp_all
  have hm₂ : 0 ≤ (if reverseT then slope * a - b else b - slope * a) := by
    cases reverseT <;> simp_all
  have hn : (n : ℤ) = (if reverseX then -a else a) := Int.toNat_of_nonneg hm₁
  have hd : (m : ℤ) = (if reverseT then slope * a - b else b - slope * a) :=
    Int.toNat_of_nonneg hm₂
  cases reverseX <;> cases reverseT <;>
    apply Prod.ext <;>
    simp [X48, X49, hn, hd, mul_comm]

private theorem chart_eq_quadrant {ι : Type} (p : ι → X2) (i : ι)
    (slope : ℤ) (sx st : Bool)
    (h : ∀ j, p j - p i ∈ X23 slope sx st)
    (a b : ι) (ha : p a - p i = X48 slope sx) (hb : p b - p i = X49 st) :
    X1 p i = X23 slope sx st := by
  rw [chartMonoid_eq_closure]
  apply le_antisymm
  · exact AddSubmonoid.closure_le.mpr (Set.range_subset_iff.mpr h)
  · apply quadrant_le
    · exact AddSubmonoid.subset_closure ⟨a, ha⟩
    · exact AddSubmonoid.subset_closure ⟨b, hb⟩

private theorem chartX0 : X1 X3 0 = X23 0 false false := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 2 1 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartX1 : X1 X3 1 = X23 2 false true := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 5 0 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartX2 : X1 X3 2 = X23 0 true false := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 0 3 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartX5 : X1 X3 5 = X23 2 true true := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 1 4 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartZ4 : X1 X7 4 = X23 0 true false := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 1 5 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartZ8 : X1 X7 8 = X23 2 true true := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 3 7 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartY3 : X1 X4 3 = X23 0 true false := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 1 4 (by decide) (by decide)
  fin_cases j <;> decide

private theorem chartY7 : X1 X4 7 = X23 2 true true := by
  refine chart_eq_quadrant _ _ _ _ _ (fun j => ?_) 2 6 (by decide) (by decide)
  fin_cases j <;> decide

private def X40 (pinched : Bool) : AddSubmonoid X2 where
  carrier := {w | 0 ≤ w.2 ∧ w.2 ≤ 2 * w.1 ∧ (pinched = true → w ≠ (1, 1))}
  zero_mem' := by
    change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ 2 * 0 ∧ (pinched = true → ((0, 0) : X2) ≠ (1, 1))
    cases pinched <;> decide
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨hb, hab, hp⟩ ⟨hd, hcd, hq⟩
    change 0 ≤ b + d ∧ b + d ≤ 2 * (a + c) ∧
      (pinched = true → (a + c, b + d) ≠ (1, 1))
    refine ⟨by omega, by omega, fun hpinch he => ?_⟩
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change a + c = 1 at h₁
    change b + d = 1 at h₂
    by_cases ha : a = 0
    · exact hq hpinch (Prod.ext (by omega) (by omega))
    · exact hp hpinch (Prod.ext (by omega) (by omega))

private instance (w : X2) (pinched : Bool) : Decidable (w ∈ X40 pinched) :=
  inferInstanceAs (Decidable (0 ≤ w.2 ∧ w.2 ≤ 2 * w.1 ∧ (pinched = true → w ≠ (1, 1))))

private theorem vertexMonoid_le (pinched : Bool) (S : AddSubmonoid X2)
    (h10 : (1, 0) ∈ S) (h12 : (1, 2) ∈ S)
    (h11 : pinched = false → (1, 1) ∈ S) (h2 : ∀ b : ℤ, 0 ≤ b → b ≤ 4 → (2, b) ∈ S) :
    X40 pinched ≤ S := by
  rintro ⟨a, b⟩ h
  change 0 ≤ b ∧ b ≤ 2 * a ∧ (pinched = true → (a, b) ≠ (1, 1)) at h
  obtain ⟨hb, hab, hmiss⟩ := h
  lift a to ℕ using (by omega : 0 ≤ a)
  induction a generalizing b with
  | zero =>
      obtain rfl : b = 0 := by omega
      exact S.zero_mem
  | succ a ih =>
      by_cases ha : a = 0
      · subst a
        obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
        · exact h10
        · exact h11 (by cases pinched <;> simp_all)
        · exact h12
      by_cases ha' : a = 1
      · subst a
        exact h2 b hb (by omega)
      have ha2 : 2 ≤ a := by omega
      by_cases hs : b ≤ 2 * (a : ℤ)
      · have hb' := ih b hb hs (fun _ he => by
          have h := congrArg Prod.fst he
          change (a : ℤ) = 1 at h
          omega)
        convert S.add_mem hb' h10 using 1
        simp [Prod.mk_add_mk]
      · have hb' := ih (b - 2) (by omega) (by omega) (fun _ he => by
          have h := congrArg Prod.fst he
          change (a : ℤ) = 1 at h
          omega)
        convert S.add_mem hb' h12 using 1
        simp [Prod.mk_add_mk]

private theorem chartZ0 : X1 X7 0 = X40 false := by
  rw [chartMonoid_eq_closure]
  have mem (i : Fin 9) :
      X7 i - X7 0 ∈ AddSubmonoid.closure (Set.range fun j => X7 j - X7 0) :=
    AddSubmonoid.subset_closure ⟨i, rfl⟩
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    change X7 i - X7 0 ∈ X40 false
    fin_cases i <;> decide
  · refine vertexMonoid_le _ _ (mem 1) (mem 3) (fun _ => mem 2) ?_
    intro b h₁ h₂
    obtain rfl | rfl | rfl | rfl | rfl :
        b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    exacts [mem 4, mem 5, mem 6, mem 7, mem 8]

private theorem chartY0 : X1 X4 0 = X40 true := by
  rw [chartMonoid_eq_closure]
  have mem (i : Fin 8) :
      X4 i - X4 0 ∈ AddSubmonoid.closure (Set.range fun j => X4 j - X4 0) :=
    AddSubmonoid.subset_closure ⟨i, rfl⟩
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    change X4 i - X4 0 ∈ X40 true
    fin_cases i <;> decide
  · refine vertexMonoid_le _ _ (mem 1) (mem 2) (fun he => Bool.noConfusion he) ?_
    intro b h₁ h₂
    obtain rfl | rfl | rfl | rfl | rfl :
        b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    exacts [mem 3, mem 4, mem 5, mem 6, mem 7]

private abbrev X20 : Fin 4 → Fin 6 := ![0, 1, 2, 5]
private abbrev X31 : Fin 3 → Fin 9 := ![0, 4, 8]
private abbrev X35 : Fin 3 → Fin 8 := ![0, 3, 7]

private theorem coordinate_sq {ι : Type*} (p : ι → X2) (i j k : ι)
    (h : p i + p i = p j + p k) :
    X9.{u} p i ^ 2 = X9 p j * X9 p k := by
  rw [pow_two, ← monomial_mul p, ← monomial_mul p]
  congr 1
  exact Subtype.ext (Prod.ext rfl h)

private theorem chartCover_eq_top {ι κ : Type} (p : ι → X2) (s : κ → ι)
    (hs : ∀ i, ∃ j k, p i + p i = p (s j) + p k) :
    (⨆ i, Proj.basicOpen (X10.{u} p) (X9 p (s i))) = ⊤ := by
  apply top_unique
  rw [← Proj.iSup_basicOpen_eq_top _ (X9 p) (coords_span_irrelevant p)]
  refine iSup_le fun i => ?_
  obtain ⟨j, k, h⟩ := hs i
  apply le_iSup_of_le j
  rw [← Proj.basicOpen_pow _ (f := X9 p i) 2 (by decide), coordinate_sq p i (s j) k h,
    Proj.basicOpen_mul]
  exact inf_le_left

private def X29 {ι κ : Type} (p : ι → X2) (s : κ → ι)
    (hs : ∀ i, ∃ j k, p i + p i = p (s j) + p k) : (X11.{u} p).OpenCover :=
  Scheme.Cover.mkOfCovers κ (fun i => Spec (CommRingCat.of (Chart.{u} p (s i))))
    (fun i => X0 p (s i)) (by
      intro x
      have h : x ∈ (⨆ i, Proj.basicOpen (X10.{u} p) (X9 p (s i))) := by
        rw [chartCover_eq_top p s hs]
        trivial
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
      rw [← useChart_range] at hj
      obtain ⟨y, hy⟩ := hj
      exact ⟨j, y, hy⟩)
    (fun i => inferInstanceAs (IsOpenImmersion (X0 p (s i))))

private theorem coverDataX (i : Fin 6) :
    ∃ j k, X3 i + X3 i = X3 (X20 j) + X3 k := by
  let j : Fin 6 → Fin 4 := ![0, 1, 2, 2, 3, 3]
  let k : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  refine ⟨j i, k i, ?_⟩
  fin_cases i <;> decide
private def coverX : (X11.{u} X3).OpenCover :=
  X29 X3 X20 coverDataX

private theorem coverDataZ (i : Fin 9) :
    ∃ j k, X7 i + X7 i = X7 (X31 j) + X7 k := by
  let j : Fin 9 → Fin 3 := ![0, 0, 0, 0, 1, 1, 1, 2, 2]
  let k : Fin 9 → Fin 9 := ![0, 4, 6, 8, 4, 6, 8, 6, 8]
  refine ⟨j i, k i, ?_⟩
  fin_cases i <;> decide
private def coverZ : (X11.{u} X7).OpenCover :=
  X29 X7 X31 coverDataZ

private theorem coverDataY (i : Fin 8) :
    ∃ j k, X4 i + X4 i = X4 (X35 j) + X4 k := by
  let j : Fin 8 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2]
  let k : Fin 8 → Fin 8 := ![0, 3, 7, 3, 5, 7, 5, 7]
  refine ⟨j i, k i, ?_⟩
  fin_cases i <;> decide
private def coverY : (X11.{u} X4).OpenCover :=
  X29 X4 X35 coverDataY

private def X18 {S T : AddSubmonoid X2} (h : S ≤ T) :
    AddMonoidAlgebra K.{u} S →ₐ[K.{u}] AddMonoidAlgebra K.{u} T :=
  AddMonoidAlgebra.mapDomainAlgHom _ _ (AddSubmonoid.inclusion h)

private theorem chartMap_comp {S T U : AddSubmonoid X2} (h : S ≤ T) (k : T ≤ U) :
    (X18.{u} k).comp (X18.{u} h) = X18.{u} (h.trans k) := by
  apply AddMonoidAlgebra.algHom_ext
  intro m
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain _
    (AddMonoidAlgebra.single m 1)) = AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m 1)
  simp only [AddMonoidAlgebra.mapDomain_single]
  · rfl
  · apply Subsingleton.elim

private theorem includeChart_comp {S T : AddSubmonoid X2} (h : S ≤ T) :
    (X16.{u} T).comp (X18.{u} h) = X16 S := by
  apply AddMonoidAlgebra.algHom_ext
  intro m
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain _
    (AddMonoidAlgebra.single m 1)) = AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m 1)
  simp only [AddMonoidAlgebra.mapDomain_single]
  · rfl
  · apply Subsingleton.elim

private def X5 {S T : AddSubmonoid X2} (h : S ≤ T) :
    Spec (CommRingCat.of (AddMonoidAlgebra K.{u} T)) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra K.{u} S)) :=
  Spec.map (CommRingCat.ofHom (X18.{u} h).toRingHom)

private theorem torusChart_comp_chartMorphism {ι κ : Type} (p : ι → X2) (q : κ → X2)
    (i : ι) (j : κ) (h : X1 q j ≤ X1 p i) :
    X24.{u} p i ≫ X5 h = X24.{u} q j := by
  rw [X24, X24, X5, ← Spec.map_comp]
  exact congrArg (Spec.map ∘ CommRingCat.ofHom ∘ AlgHom.toRingHom) (includeChart_comp h)

private instance {ι : Type} (p : ι → X2) (i : ι) :
    IsDominant (X24.{u} p i) := by
  constructor
  change DenseRange (PrimeSpectrum.comap (X16.{u} (X1 p i)).toRingHom)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  have h : Function.Injective (X16.{u} (X1 p i)).toRingHom :=
    AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
  exact bot_le

set_option maxHeartbeats 1000000 in
private theorem glueChart_compatibility {ι κ σ : Type} (p : ι → X2) (q : κ → X2)
    (s : σ → ι) (t : σ → κ)
    (h : ∀ i, X1 q (t i) ≤ X1 p (s i)) (i j : σ) :
    pullback.fst (X0.{u} p (s i)) (X0 p (s j)) ≫
        X5 (h i) ≫ X0 q (t i) =
      pullback.snd (X0.{u} p (s i)) (X0 p (s j)) ≫
        X5 (h j) ≫ X0 q (t j) := by
  let a := X0.{u} p (s i)
  let b := X0.{u} p (s j)
  let v := pullback.lift (f := a) (g := b) (X24 p (s i)) (X24 p (s j))
    (torusChart_agrees p (s i) (s j))
  have hi : IsDominant (v ≫ pullback.fst a b) := by
    dsimp only [v]
    rw [pullback.lift_fst]
    infer_instance
  have : IsDominant v := IsDominant.of_comp_of_isOpenImmersion v (pullback.fst a b)
  have : IsReduced (pullback a b) :=
    isReduced_of_isOpenImmersion (pullback.fst a b)
  apply AlgebraicGeometry.ext_of_isDominant v
  change v ≫ pullback.fst a b ≫ _ = v ≫ pullback.snd a b ≫ _
  rw [← Category.assoc, ← Category.assoc v, show v ≫ pullback.fst a b =
      X24 p (s i) from pullback.lift_fst ..,
    show v ≫ pullback.snd a b = X24 p (s j) from pullback.lift_snd ..,
    ← Category.assoc, ← Category.assoc (X24 p (s j)),
    torusChart_comp_chartMorphism, torusChart_comp_chartMorphism]
  exact torusChart_agrees q _ _

private def glueCharts {ι κ σ : Type} (p : ι → X2) (q : κ → X2)
    (s : σ → ι) (t : σ → κ) (hs : ∀ i, ∃ j k, p i + p i = p (s j) + p k)
    (h : ∀ i, X1 q (t i) ≤ X1 p (s i)) :
    X11.{u} p ⟶ X11.{u} q :=
  (X29 p s hs).glueMorphisms
    (fun i => X5 (h i) ≫ X0 q (t i))
    (glueChart_compatibility p q s t h)

private theorem useChart_glueCharts {ι κ σ : Type} (p : ι → X2) (q : κ → X2)
    (s : σ → ι) (t : σ → κ) (hs : ∀ i, ∃ j k, p i + p i = p (s j) + p k)
    (h : ∀ i, X1 q (t i) ≤ X1 p (s i)) (i : σ) :
    X0.{u} p (s i) ≫ glueCharts p q s t hs h =
      X5 (h i) ≫ X0 q (t i) :=
  (X29 p s hs).ι_glueMorphisms _ _ i

private abbrev X25 : Fin 4 → Fin 9 := ![0, 0, 4, 8]

private theorem contractionInclusion (i : Fin 4) :
    X1 X7 (X25 i) ≤ X1 X3 (X20 i) := by
  fin_cases i
  · change X1 X7 0 ≤ X1 X3 0
    rw [chartZ0, chartX0]
    rintro ⟨a, b⟩ ⟨hb, hab, -⟩
    show (a, b) ∈ X23 0 false false
    simp only [X23, AddSubmonoid.mem_mk, Bool.false_eq_true, if_false, zero_mul]
    exact ⟨by dsimp at *; omega, hb⟩
  · change X1 X7 0 ≤ X1 X3 1
    rw [chartZ0, chartX1]
    rintro ⟨a, b⟩ ⟨hb, hab, -⟩
    exact ⟨by dsimp at *; omega, hab⟩
  · change X1 X7 4 ≤ X1 X3 2
    rw [chartZ4, chartX2]
  · change X1 X7 8 ≤ X1 X3 5
    rw [chartZ8, chartX5]

private theorem pinchInclusion (i : Fin 3) :
    X1 X4 (X35 i) ≤ X1 X7 (X31 i) := by
  fin_cases i
  · change X1 X4 0 ≤ X1 X7 0
    rw [chartY0, chartZ0]
    rintro ⟨a, b⟩ ⟨hb, hab, -⟩
    exact ⟨hb, hab, fun he => Bool.noConfusion he⟩
  · change X1 X4 3 ≤ X1 X7 4
    rw [chartY3, chartZ4]
  · change X1 X4 7 ≤ X1 X7 8
    rw [chartY7, chartZ8]

private def X8 : X11.{u} X3 ⟶ X11.{u} X7 :=
  glueCharts X3 X7 X20 X25 coverDataX contractionInclusion

private def pinch : X11.{u} X7 ⟶ X11.{u} X4 :=
  glueCharts X7 X4 X31 X35 coverDataZ pinchInclusion

private def chartRatioExponent {ι : Type} (p : ι → X2) (i j : ι) : X1 p i :=
  X30 p i (X27 p j)

private abbrev chartRatio {ι : Type} (p : ι → X2) (i j : ι) : Chart.{u} p i :=
  AddMonoidAlgebra.single (chartRatioExponent p i j) 1

private theorem chartPreimage {ι : Type} (p : ι → X2) (i j : ι) :
    X0.{u} p i ⁻¹ᵁ Proj.basicOpen (X10 p) (X9 p j) =
      PrimeSpectrum.basicOpen (chartRatio.{u} p i j) := by
  change (Spec.map (CommRingCat.ofHom (X19 p i)) ≫
    Proj.awayι _ _ (coordinate_homogeneous p i) Nat.one_pos) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen _ _ Nat.one_pos (coordinate_homogeneous p j)
    Nat.one_pos, SpecMap_preimage_basicOpen]
  congr 1
  let e := Away.isLocalizationElem (coordinate_homogeneous.{u} p i) (coordinate_homogeneous p j)
  change X19 p i e = _
  unfold e HomogeneousLocalization.Away.isLocalizationElem
  simp only [pow_one, awayToChart_mk]
  exact AddMonoidAlgebra.mapDomain_single

private theorem chartPreimage_map {ι κ : Type} (p : ι → X2) (q : κ → X2)
    (i : ι) (j k : κ) (h : X1 q j ≤ X1 p i) :
    (X5.{u} h ≫ X0 q j) ⁻¹ᵁ Proj.basicOpen (X10 q) (X9 q k) =
      PrimeSpectrum.basicOpen
        (AddMonoidAlgebra.single (AddSubmonoid.inclusion h (chartRatioExponent q j k)) 1) := by
  rw [Scheme.Hom.comp_preimage, chartPreimage]
  unfold X5
  rw [SpecMap_preimage_basicOpen]
  congr 1
  exact AddMonoidAlgebra.mapDomain_single

private theorem opens_ext_from_cover {X : Scheme.{u}} (C : X.OpenCover) (U V : X.Opens)
    (h : ∀ i, C.f i ⁻¹ᵁ U = C.f i ⁻¹ᵁ V) : U = V := by
  ext x
  obtain ⟨i, y, rfl⟩ := C.exists_eq x
  exact SetLike.ext_iff.mp (h i) y

private theorem pinch_preimage (j : Fin 3) :
    pinch.{u} ⁻¹ᵁ Proj.basicOpen (X10 X4) (X9 X4 (X35 j)) =
      Proj.basicOpen (X10 X7) (X9 X7 (X31 j)) := by
  apply opens_ext_from_cover coverZ
  intro i
  change Fin 3 at i
  change X0 X7 (X31 i) ⁻¹ᵁ _ = X0 X7 (X31 i) ⁻¹ᵁ _
  rw [← Scheme.Hom.comp_preimage, pinch, useChart_glueCharts, chartPreimage_map, chartPreimage]
  congr 2
  apply Subtype.ext
  change X4 (X35 j) - (1 : ℕ) • X4 (X35 i) =
    X7 (X31 j) - (1 : ℕ) • X7 (X31 i)
  have hh (k : Fin 3) : X4 (X35 k) = X7 (X31 k) := by
    fin_cases k <;> decide
  rw [hh i, hh j]

private theorem pinch_chartSquare (i : Fin 3) :
    IsPullback (X5.{u} (pinchInclusion i)) (X0 X7 (X31 i))
      (X0 X4 (X35 i)) pinch := by
  apply IsOpenImmersion.isPullback
  · exact useChart_glueCharts X7 X4 X31 X35 _ _ i
  · rw [useChart_range, useChart_range, pinch_preimage]

private theorem chartMap_finite_single {S T : AddSubmonoid X2} (h : S ≤ T) (m : T)
    (hm : ∀ d : T, d = m ∨ d.val ∈ S) :
    (X18.{u} h).toRingHom.Finite := by
  classical
  let R := AddMonoidAlgebra K.{u} S
  let B := AddMonoidAlgebra K.{u} T
  let ψ : R →+* B := (X18 h).toRingHom
  let : Algebra R B := ψ.toAlgebra
  change Module.Finite R B
  let z : B := AddMonoidAlgebra.single m 1
  let N := Submodule.span R ({1, z} : Set B)
  refine ⟨⟨{1, z}, ?_⟩⟩
  rw [Finset.coe_insert, Finset.coe_singleton]
  change N = ⊤
  rw [← top_le_iff]
  intro f _
  refine AddMonoidAlgebra.induction f N.zero_mem ?_
  intro d c f _ _ hf
  apply N.add_mem _ hf
  rcases hm d with rfl | hd
  · have h1 : z ∈ N := Submodule.subset_span (by simp)
    have hs := N.smul_mem (algebraMap K.{u} R c) h1
    change X18.{u} h (algebraMap K.{u} R c) * z ∈ N at hs
    rw [(X18.{u} h).commutes c] at hs
    change AddMonoidAlgebra.single (0 : T) c * AddMonoidAlgebra.single d 1 ∈ N at hs
    rwa [AddMonoidAlgebra.single_mul_single, zero_add, mul_one] at hs
  · have hs := N.smul_mem (AddMonoidAlgebra.single ⟨d.val, hd⟩ c)
      (Submodule.subset_span (by simp) : (1 : B) ∈ N)
    change ψ (AddMonoidAlgebra.single ⟨d.val, hd⟩ c) * 1 ∈ N at hs
    rw [mul_one] at hs
    change AddMonoidAlgebra.mapDomain (AddSubmonoid.inclusion h)
      (AddMonoidAlgebra.single ⟨d.val, hd⟩ c) ∈ N at hs
    rwa [AddMonoidAlgebra.mapDomain_single] at hs

private theorem chartMap_bijective {S T : AddSubmonoid X2} (h : S ≤ T) (e : S = T) :
    Function.Bijective (X18.{u} h).toRingHom := by
  subst T
  suffices X18.{u} h = AlgHom.id K.{u} (AddMonoidAlgebra K.{u} S) by
    rw [this]
    exact Function.bijective_id
  apply AddMonoidAlgebra.algHom_ext
  · intro m
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m 1) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    rfl
  · apply Subsingleton.elim

private theorem pinch_chart_finite (i : Fin 3) :
    IsFinite (X5.{u} (pinchInclusion i)) := by
  rw [X5, IsFinite.SpecMap_iff]
  fin_cases i
  · change (X18.{u} (pinchInclusion 0)).toRingHom.Finite
    let m : X1 X7 0 := ⟨(1, 1), by rw [chartZ0]; decide⟩
    apply chartMap_finite_single _ m
    intro d
    by_cases hd : d.val = (1, 1)
    · exact Or.inl (Subtype.ext hd)
    · right
      have hh := d.property
      change (d.val : X2) ∈ X1 X4 0
      have hZ := Eq.mp (congrArg (fun S : AddSubmonoid X2 => d.val ∈ S) chartZ0) hh
      replace hh := hZ
      rw [chartY0]
      exact ⟨hh.1, hh.2.1, fun _ => hd⟩
  · apply RingHom.Finite.of_surjective
    exact (chartMap_bijective (pinchInclusion 1) (chartY3.trans chartZ4.symm)).2
  · apply RingHom.Finite.of_surjective
    exact (chartMap_bijective (pinchInclusion 2) (chartY7.trans chartZ8.symm)).2

private theorem pinch_not_iso : ¬ IsIso pinch.{u} := by
  intro hh
  have hi := pinch_chartSquare.{u} 0
  have he : IsIso (X5.{u} (pinchInclusion 0)) :=
    (MorphismProperty.isomorphisms Scheme).of_isPullback hi.flip hh
  have hr : IsIso (CommRingCat.ofHom (X18.{u} (pinchInclusion 0)).toRingHom) := by
    have : IsIso (Scheme.Spec.map
      (CommRingCat.ofHom (X18.{u} (pinchInclusion 0)).toRingHom).op) := he
    have : IsIso (CommRingCat.ofHom (X18.{u} (pinchInclusion 0)).toRingHom).op :=
      isIso_of_fully_faithful Scheme.Spec _
    exact isIso_of_op _
  have hs := ((ConcreteCategory.isIso_iff_bijective _).mp hr).2
  let m : X1 X7 (X31 0) := ⟨(1, 1), by
    change ((1, 1) : X2) ∈ X1 X7 0
    rw [chartZ0]
    decide⟩
  obtain ⟨f, hf⟩ := hs (AddMonoidAlgebra.single m (1 : K.{u}))
  have hc := congrArg (fun (a : Chart.{u} X7 0) => a.coeff m) hf
  change (Finsupp.mapDomain (AddSubmonoid.inclusion (pinchInclusion 0)) f.coeff) m =
    (AddMonoidAlgebra.single m (1 : K.{u})).coeff m at hc
  have hmiss : m ∉ Set.range (AddSubmonoid.inclusion (pinchInclusion 0)) := by
    rintro ⟨a, ha⟩
    have he : a.val = ((1, 1) : X2) := congrArg Subtype.val ha
    have h : ((1, 1) : X2) ∈ X1 X4 0 := he ▸ a.property
    rw [chartY0] at h
    exact h.2.2 rfl rfl
  rw [Finsupp.mapDomain_of_notMem_range _ _ hmiss, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl] at hc
  exact zero_ne_one hc

private theorem monomialOpen_le {S : AddSubmonoid X2} (a b : S) (n : ℕ)
    (hn : 0 < n) (h : n • a.val - b.val ∈ S) :
    PrimeSpectrum.basicOpen (AddMonoidAlgebra.single a (1 : K.{u})) ≤
      PrimeSpectrum.basicOpen (AddMonoidAlgebra.single b (1 : K.{u})) := by
  rw [← PrimeSpectrum.basicOpen_pow _ n hn, PrimeSpectrum.basicOpen_le_basicOpen_iff]
  apply Ideal.le_radical
  apply Ideal.mem_span_singleton.mpr
  refine ⟨AddMonoidAlgebra.single ⟨n • a.val - b.val, h⟩ 1, ?_⟩
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
  congr 1
  apply Subtype.ext
  change n • a.val = b.val + (n • a.val - b.val)
  abel

private theorem monomialOpen_eq {S : AddSubmonoid X2} (a b : S)
    (h : (4 : ℕ) • a.val - b.val ∈ S) (k : (4 : ℕ) • b.val - a.val ∈ S) :
    PrimeSpectrum.basicOpen (AddMonoidAlgebra.single a (1 : K.{u})) =
      PrimeSpectrum.basicOpen (AddMonoidAlgebra.single b (1 : K.{u})) :=
  le_antisymm (monomialOpen_le a b 4 (by decide) h) (monomialOpen_le b a 4 (by decide) k)

private theorem chartRatio_self {ι : Type} (p : ι → X2) (i : ι) :
    chartRatio.{u} p i i = 1 := by
  change AddMonoidAlgebra.single (X30 p i (X27 p i)) 1 = 1
  rw [chartShift_generator, ← AddMonoidAlgebra.one_def]

private theorem contraction_preimage_outer (j : Bool) :
    X8.{u} ⁻¹ᵁ Proj.basicOpen (X10 X7) (X9 X7 (if j then 8 else 4)) =
      Proj.basicOpen (X10 X3) (X9 X3 (if j then 5 else 2)) := by
  apply opens_ext_from_cover coverX
  intro i
  change Fin 4 at i
  change X0 X3 (X20 i) ⁻¹ᵁ _ = X0 X3 (X20 i) ⁻¹ᵁ _
  rw [← Scheme.Hom.comp_preimage, X8, useChart_glueCharts, chartPreimage_map, chartPreimage]
  apply monomialOpen_eq
  all_goals
    cases j <;> fin_cases i
    all_goals
      first
      | change _ ∈ X1 X3 0
        rw [chartX0]
        exact of_decide_eq_true rfl
      | change _ ∈ X1 X3 1
        rw [chartX1]
        exact of_decide_eq_true rfl
      | change _ ∈ X1 X3 2
        rw [chartX2]
        exact of_decide_eq_true rfl
      | change _ ∈ X1 X3 5
        rw [chartX5]
        exact of_decide_eq_true rfl

private def quadrantParam (slope : ℤ) (sx st : Bool) : (ℕ × ℕ) →+ X23 slope sx st where
  toFun n := ⟨n.1 • X48 slope sx + n.2 • X49 st, by
    apply AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ ?_ _) (AddSubmonoid.nsmul_mem _ ?_ _)
    · cases sx <;> cases st <;> simp [X23, X48]
    · cases sx <;> cases st <;> simp [X23, X49]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' m n := Subtype.ext (by
    change (m.1 + n.1) • X48 slope sx + (m.2 + n.2) • X49 st = _
    rw [add_nsmul, add_nsmul]
    change _ = (m.1 • X48 slope sx + m.2 • X49 st) +
      (n.1 • X48 slope sx + n.2 • X49 st)
    abel)

private theorem quadrantParam_injective (slope : ℤ) (sx st : Bool) :
    Function.Injective (quadrantParam slope sx st) := by
  intro a b h
  have hx := congrArg (fun d => d.val.1) h
  have ht := congrArg (fun d => d.val.2) h
  cases sx <;> cases st <;> simp [quadrantParam, X48, X49] at hx ht <;>
    apply Prod.ext <;> (first | exact hx | rw [hx] at ht; omega)

private theorem quadrantParam_surjective (slope : ℤ) (sx st : Bool) :
    Function.Surjective (quadrantParam slope sx st) := by
  rintro ⟨⟨a, b⟩, hm⟩
  let n := (if sx then -a else a).toNat
  let m := (if st then slope * a - b else b - slope * a).toNat
  refine ⟨(n, m), Subtype.ext ?_⟩
  change n • X48 slope sx + m • X49 st = (a, b)
  change (if sx then a ≤ 0 else 0 ≤ a) ∧
    (if st then b ≤ slope * a else slope * a ≤ b) at hm
  have hn : (n : ℤ) = (if sx then -a else a) :=
    Int.toNat_of_nonneg (by cases sx <;> simp_all)
  have hm' : (m : ℤ) = (if st then slope * a - b else b - slope * a) :=
    Int.toNat_of_nonneg (by cases st <;> simp_all)
  cases sx <;> cases st <;> apply Prod.ext <;> simp [X48, X49, hn, hm', mul_comm]

private def finTwoMonoidEquiv : (Fin 2 →₀ ℕ) ≃+ (ℕ × ℕ) where
  toEquiv := finTwoArrowEquiv' ℕ
  map_add' _ _ := rfl

private theorem quadrant_smooth (slope : ℤ) (sx st : Bool) :
    Algebra.Smooth K.{u} (AddMonoidAlgebra K.{u} (X23 slope sx st)) := by
  have : Algebra.Smooth K.{u} (AddMonoidAlgebra K.{u} (Fin 2 →₀ ℕ)) :=
    (show Algebra.Smooth K.{u} (MvPolynomial (Fin 2) K.{u}) from ⟨inferInstance, inferInstance⟩)
  exact Algebra.Smooth.of_equiv <| AddMonoidAlgebra.domCongr K.{u} K.{u}
    (finTwoMonoidEquiv.trans (AddEquiv.ofBijective (quadrantParam slope sx st)
      ⟨quadrantParam_injective slope sx st, quadrantParam_surjective slope sx st⟩))

private theorem proj_integral {ι σ : Type} (p : ι → X2) (s : σ → ι)
    (hs : ∀ i, ∃ j k, p i + p i = p (s j) + p k) (i : ι) :
    IsIntegral (X11.{u} p) := by
  let f := AddMonoidAlgebra.mapDomainAlgHom K.{u} K.{u} (X6 p).subtype
  have hdom : IsDomain (Coord.{u} p) :=
    Function.Injective.isDomain f (AddMonoidAlgebra.mapDomain_injective Subtype.val_injective)
  have : ∀ i, IsReduced ((X29.{u} p s hs).X i) := by
    intro i
    change IsReduced (Spec (CommRingCat.of (Chart.{u} p (s i))))
    infer_instance
  have hred : IsReduced (X11.{u} p) :=
    IsReduced.of_openCover _ (X29 p s hs)
  let x : ProjectiveSpectrum (X10.{u} p) :=
    { asHomogeneousIdeal := ⊥
      isPrime := Ideal.isPrime_bot
      not_irrelevant_le := by
        intro he
        have hmem := HomogeneousIdeal.mem_irrelevant_of_mem (X10.{u} p) Nat.one_pos
          (coordinate_homogeneous p i)
        have hh := he hmem
        exact AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero (Ideal.mem_bot.mp hh) }
  have hirr : IrreducibleSpace (X11.{u} p) := by
    rw [irreducibleSpace_def]
    have hu : closure ({x} : Set (ProjectiveSpectrum (X10.{u} p))) = Set.univ := by
      refine Set.eq_univ_of_forall fun y => (ProjectiveSpectrum.le_iff_mem_closure _ x y).mp ?_
      change (⊥ : HomogeneousIdeal (X10.{u} p)) ≤ y.asHomogeneousIdeal
      exact bot_le
    change IsIrreducible (Set.univ : Set (ProjectiveSpectrum (X10.{u} p)))
    rw [← hu]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end SteinCounterexample

namespace SteinCounterexample

open OMA.S_mo_415576
open Opposite TopologicalSpace

universe u

private abbrev X := X11.{u} X3
private abbrev Y := X11.{u} X4
private abbrev Z := X11.{u} X7

set_option maxHeartbeats 1000000 in
private def X39 (S : AddSubmonoid X2) :
    Spec (CommRingCat.of (AddMonoidAlgebra K.{u} S)) ⟶ complexBase.{u} :=
  Spec.map (CommRingCat.ofHom (algebraMap K.{u} (AddMonoidAlgebra K.{u} S)))

set_option maxHeartbeats 1000000 in
private theorem useChart_structure {ι : Type} (p : ι → X2) (i : ι) :
    X0.{u} p i ≫ X13 p = X39 (X1 p i) := by
  unfold X0 X13 X46 X39 complexBase
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext c : 1
  change X19 p i (Away.mk _ (coordinate_homogeneous p i) 0
    (algebraMap K.{u} (X10.{u} p 0) c).val _) = _
  exact (awayToChart_mk p i 0 _ _).trans ((shiftAlg p i).commutes c)

set_option maxHeartbeats 1000000 in
private theorem chartMorphism_structure {S T : AddSubmonoid X2} (h : S ≤ T) :
    X5.{u} h ≫ X39 S = X39 T := by
  unfold X39 X5 complexBase
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (X18 h).comp_algebraMap

set_option maxHeartbeats 1000000 in
private theorem glueCharts_structure {ι κ σ : Type} (p : ι → X2) (q : κ → X2)
    (s : σ → ι) (t : σ → κ) (hs : ∀ i, ∃ j k, p i + p i = p (s j) + p k)
    (h : ∀ i, X1 q (t i) ≤ X1 p (s i)) :
    glueCharts.{u} p q s t hs h ≫ X13 q = X13 p := by
  apply (X29 p s hs).hom_ext
  intro i
  change σ at i
  change X0 p (s i) ≫ _ = X0 p (s i) ≫ _
  rw [← Category.assoc, useChart_glueCharts, Category.assoc, useChart_structure,
    useChart_structure, chartMorphism_structure]

set_option maxHeartbeats 1000000 in
private def f : X.{u} ⟶ Y.{u} := X8 ≫ pinch

set_option maxHeartbeats 1000000 in
private theorem f_structure : f.{u} ≫ X13 X4 = X13 X3 := by
  rw [f, Category.assoc, pinch, glueCharts_structure, X8, glueCharts_structure]

set_option maxHeartbeats 1000000 in
private theorem projectiveEmbedding_structure {n : ℕ} (p : Fin (n + 1) → X2) :
    X12.{u} p ≫ complexProjectiveSpaceToBase n = X13 p := by
  let a (i : Fin (n + 1)) : Coord.{u} p := X17 p (MvPolynomial.X i)
  have ha : a = X9 p := funext fun i =>
    (MvPolynomial.aeval_X (X9 p) i)
  have hh (i : Fin (n + 1)) : a i ∈ X10.{u} p 1 :=
    (X17 p).map_mem (MvPolynomial.isHomogeneous_X _ _)
  let C := Proj.affineOpenCoverOfIrrelevantLESpan (X10.{u} p) a hh (fun _ => Nat.one_pos)
    (ha.symm ▸ coords_span_irrelevant p)
  apply C.openCover.hom_ext
  intro i
  change Fin (n + 1) at i
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K.{u}) :=
    MvPolynomial.gradedAlgebra
  let hi : MvPolynomial.X i ∈ complexProjectiveGrading.{u} n 1 :=
    MvPolynomial.isHomogeneous_X _ _
  change Proj.awayι (X10 p) (X17 p (MvPolynomial.X i)) _ Nat.one_pos ≫
      (X12 p ≫ _) = Proj.awayι (X10 p) (X17 p (MvPolynomial.X i)) _ Nat.one_pos ≫ _
  unfold X12 complexProjectiveSpaceToBase X13 complexBase
  rw [Proj.awayι_comp_map_assoc (X17 p) (gradedEval_irrelevant p) Nat.one_pos _ hi,
    Proj.awayι_toSpecZero_assoc,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext c : 1
  change Away.map (X17 p) (MvPolynomial.X i)
      (Away.mk _ hi 0 (algebraMap K.{u} (complexProjectiveGrading.{u} n 0) c).val _) =
    Away.mk _ ((X17 p).map_mem hi) 0 (algebraMap K.{u} (X10.{u} p 0) c).val _
  refine (Away.map_mk (X17 p) (MvPolynomial.X i) hi 0 _ _).trans ?_
  let d : X10.{u} p 0 :=
    ⟨X17 p (algebraMap K.{u} (complexProjectiveGrading.{u} n 0) c).val,
      (X17 p).map_mem (algebraMap K.{u} (complexProjectiveGrading.{u} n 0) c).property⟩
  have e : d = algebraMap K.{u} (X10.{u} p 0) c :=
    Subtype.ext ((X36 p).commutes c)
  exact congrArg (fun a : X10.{u} p 0 =>
    Away.mk (X10 p) ((X17 p).map_mem hi) 0 a.val a.property) e

set_option maxHeartbeats 1000000 in
private theorem projective_over {n : ℕ} (p : Fin (n + 1) → X2) :
    IsProjectiveOverComplex (𝟙 complexBase.{u}) (X13 p) := by
  let i := pullback.lift (f := complexProjectiveSpaceToBase n) (g := 𝟙 complexBase)
    (X12.{u} p) (X13 p)
    (by simpa only [Category.comp_id] using projectiveEmbedding_structure p)
  refine ⟨n, i, ?_, pullback.lift_snd ..⟩
  have : IsClosedImmersion (X12.{u} p) := projectiveEmbedding_closed p
  have : IsClosedImmersion (i ≫ pullback.fst _ _) := by
    have h : i ≫ pullback.fst _ _ = X12 p := pullback.lift_fst ..
    rw [h]
    infer_instance
  exact IsClosedImmersion.of_comp i (pullback.fst (complexProjectiveSpaceToBase n) (𝟙 _))

set_option maxHeartbeats 1000000 in
private theorem f_projective : IsProjectiveOverComplex (X13 X4) f.{u} := by
  let i := pullback.lift (f := complexProjectiveSpaceToBase 5) (g := X13 X4)
    (X12.{u} X3) f
    ((projectiveEmbedding_structure X3).trans f_structure.symm)
  refine ⟨5, i, ?_, pullback.lift_snd ..⟩
  have : IsClosedImmersion (X12.{u} X4) := projectiveEmbedding_closed X4
  have : IsSeparated (complexProjectiveSpaceToBase.{u} 7) := by
    unfold complexProjectiveSpaceToBase
    infer_instance
  have : IsSeparated (X13.{u} X4) := by
    rw [← projectiveEmbedding_structure]
    infer_instance
  have : IsClosedImmersion (X12.{u} X3) := projectiveEmbedding_closed X3
  have : IsClosedImmersion (i ≫ pullback.fst _ _) := by
    have h : i ≫ pullback.fst _ _ = X12 X3 := pullback.lift_fst ..
    rw [h]
    infer_instance
  exact IsClosedImmersion.of_comp i (pullback.fst (complexProjectiveSpaceToBase 5) (X13 X4))

set_option maxHeartbeats 1000000 in
private theorem chartStructure_smooth {S : AddSubmonoid X2}
    (h : Algebra.Smooth K.{u} (AddMonoidAlgebra K.{u} S)) : Smooth (X39.{u} S) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).mpr (RingHom.smooth_algebraMap.mpr h)

set_option maxHeartbeats 1000000 in
private theorem smooth_X : Smooth (X13.{u} X3) := by
  have hlocal : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth.{u,u})
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{u}) coverX).mpr
  intro i
  change Fin 4 at i
  change Smooth (X0 X3 (X20 i) ≫ X13 X3)
  rw [useChart_structure]
  apply chartStructure_smooth
  fin_cases i
  · change Algebra.Smooth K.{u} (Chart X3 0)
    unfold Chart
    rw [chartX0]
    exact quadrant_smooth _ _ _
  · change Algebra.Smooth K.{u} (Chart X3 1)
    unfold Chart
    rw [chartX1]
    exact quadrant_smooth _ _ _
  · change Algebra.Smooth K.{u} (Chart X3 2)
    unfold Chart
    rw [chartX2]
    exact quadrant_smooth _ _ _
  · change Algebra.Smooth K.{u} (Chart X3 5)
    unfold Chart
    rw [chartX5]
    exact quadrant_smooth _ _ _

set_option maxHeartbeats 1000000 in
private theorem finite_pinch : IsFinite pinch.{u} := by
  have hAffine : HasAffineProperty (@IsFinite.{u})
      (fun X _ f _ ↦ IsAffine X ∧ RingHom.Finite (f.appTop).hom) :=
    IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
  have hlocal : IsZariskiLocalAtTarget (@IsFinite.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget.{u} _ _ hAffine
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite.{u}) coverY).mpr
  intro i
  change Fin 3 at i
  show IsFinite (pullback.snd pinch (X0 X4 (X35 i)))
  let e := (pinch_chartSquare.{u} i).flip.isoPullback
  have h : e.inv ≫ X5 (pinchInclusion i) =
      pullback.snd pinch (X0 X4 (X35 i)) := by
    rw [← (pinch_chartSquare.{u} i).flip.isoPullback_hom_snd, Iso.inv_hom_id_assoc]
  rw [← h]
  have : IsFinite (X5.{u} (pinchInclusion i)) := pinch_chart_finite i
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem chartMorphism_isIso {S T : AddSubmonoid X2} (h : S ≤ T) (e : S = T) :
    IsIso (X5.{u} h) := by
  have : IsIso (CommRingCat.ofHom (X18.{u} h).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (chartMap_bijective h e)
  exact inferInstanceAs (IsIso (Scheme.Spec.map (CommRingCat.ofHom (X18.{u} h).toRingHom).op))

set_option maxHeartbeats 1000000 in
private theorem contraction_chart (i : Fin 4) :
    X0.{u} X3 (X20 i) ≫ X8 =
      X5 (contractionInclusion i) ≫ X0 X7 (X25 i) :=
  useChart_glueCharts X3 X7 X20 X25 _ _ i

set_option maxHeartbeats 1000000 in
private theorem fInclusion (i : Fin 4) :
    X1 X4 (if i = 2 then 3 else if i = 3 then 7 else 0) ≤
      X1 X3 (X20 i) :=
  match i with
  | 0 => (pinchInclusion 0).trans (contractionInclusion 0)
  | 1 => (pinchInclusion 0).trans (contractionInclusion 1)
  | 2 => (pinchInclusion 1).trans (contractionInclusion 2)
  | 3 => (pinchInclusion 2).trans (contractionInclusion 3)

set_option maxHeartbeats 1000000 in
private theorem f_chart (i : Fin 4) :
    X0.{u} X3 (X20 i) ≫ f =
      X5 (fInclusion i) ≫ X0 X4 (if i = 2 then 3 else if i = 3 then 7 else 0) := by
  have comp {S T U : AddSubmonoid X2} (h : S ≤ T) (k : T ≤ U) :
      X5.{u} k ≫ X5 h = X5 (h.trans k) := by
    unfold X5
    rw [← Spec.map_comp]
    congr 1
    exact congrArg (CommRingCat.ofHom ∘ AlgHom.toRingHom) (chartMap_comp h k)
  fin_cases i
  · change X0 X3 0 ≫ f = X5 (fInclusion 0) ≫ X0 X4 0
    refine (Category.assoc ..).symm.trans ?_
    refine (congrArg (· ≫ pinch) (contraction_chart 0)).trans ?_
    refine (Category.assoc ..).trans ?_
    refine (congrArg (X5 (contractionInclusion 0) ≫ ·)
      (pinch_chartSquare 0).w.symm).trans ?_
    refine (Category.assoc ..).symm.trans ?_
    exact congrArg (· ≫ X0 X4 0) (comp (pinchInclusion 0) (contractionInclusion 0))
  · change X0 X3 1 ≫ f = X5 (fInclusion 1) ≫ X0 X4 0
    refine (Category.assoc ..).symm.trans ?_
    refine (congrArg (· ≫ pinch) (contraction_chart 1)).trans ?_
    refine (Category.assoc ..).trans ?_
    refine (congrArg (X5 (contractionInclusion 1) ≫ ·)
      (pinch_chartSquare 0).w.symm).trans ?_
    refine (Category.assoc ..).symm.trans ?_
    exact congrArg (· ≫ X0 X4 0) (comp (pinchInclusion 0) (contractionInclusion 1))
  · change X0 X3 2 ≫ f = X5 (fInclusion 2) ≫ X0 X4 3
    refine (Category.assoc ..).symm.trans ?_
    refine (congrArg (· ≫ pinch) (contraction_chart 2)).trans ?_
    refine (Category.assoc ..).trans ?_
    refine (congrArg (X5 (contractionInclusion 2) ≫ ·)
      (pinch_chartSquare 1).w.symm).trans ?_
    refine (Category.assoc ..).symm.trans ?_
    exact congrArg (· ≫ X0 X4 3) (comp (pinchInclusion 1) (contractionInclusion 2))
  · change X0 X3 5 ≫ f = X5 (fInclusion 3) ≫ X0 X4 7
    refine (Category.assoc ..).symm.trans ?_
    refine (congrArg (· ≫ pinch) (contraction_chart 3)).trans ?_
    refine (Category.assoc ..).trans ?_
    refine (congrArg (X5 (contractionInclusion 3) ≫ ·)
      (pinch_chartSquare 2).w.symm).trans ?_
    refine (Category.assoc ..).symm.trans ?_
    exact congrArg (· ≫ X0 X4 7) (comp (pinchInclusion 2) (contractionInclusion 3))

set_option maxHeartbeats 1000000 in
private theorem contraction_preimage_vertex :
    X8.{u} ⁻¹ᵁ (X0 X7 0).opensRange = (X0 X3 0).opensRange ⊔ (X0 X3 1).opensRange := by
  rw [useChart_range, useChart_range, useChart_range]
  apply le_antisymm
  · intro x hx
    obtain ⟨i, z, rfl⟩ := coverX.exists_eq x
    change Fin 4 at i
    change z ∈ (X0 X3 (X20 i) ≫ X8) ⁻¹ᵁ _ at hx
    rw [contraction_chart, chartPreimage_map] at hx
    fin_cases i
    · exact Or.inl (by rw [← useChart_range]; exact ⟨z, rfl⟩)
    · exact Or.inr (by rw [← useChart_range]; exact ⟨z, rfl⟩)
    · left
      change z ∈ X0 X3 2 ⁻¹ᵁ Proj.basicOpen (X10 X3) (X9 X3 0)
      rw [chartPreimage]
      exact monomialOpen_le _ _ 1 (by decide) (by change ((-1, 0) : X2) ∈ X1 X3 2; rw [chartX2]; decide) hx
    · right
      change z ∈ X0 X3 5 ⁻¹ᵁ Proj.basicOpen (X10 X3) (X9 X3 1)
      rw [chartPreimage]
      exact monomialOpen_le _ _ 1 (by decide) (by change ((-1, -2) : X2) ∈ X1 X3 5; rw [chartX5]; decide) hx
  · rw [← useChart_range, ← useChart_range, ← useChart_range]
    apply sup_le
    · rintro _ ⟨z, rfl⟩
      change X8 (X0 X3 0 z) ∈ (X0 X7 0).opensRange
      rw [← Scheme.Hom.comp_apply]
      erw [contraction_chart 0]
      exact ⟨_, rfl⟩
    · rintro _ ⟨z, rfl⟩
      change X8 (X0 X3 1 z) ∈ (X0 X7 0).opensRange
      rw [← Scheme.Hom.comp_apply]
      erw [contraction_chart 1]
      exact ⟨_, rfl⟩

set_option maxHeartbeats 1000000 in
private theorem contraction_outer_square (j : Bool) :
    IsPullback (X5.{u} (contractionInclusion (if j then 3 else 2)))
      (X0 X3 (X20 (if j then 3 else 2)))
      (X0 X7 (X25 (if j then 3 else 2))) X8 := by
  apply IsOpenImmersion.isPullback
  · exact contraction_chart _
  · rw [useChart_range, useChart_range]
    cases j
    · exact contraction_preimage_outer false
    · exact contraction_preimage_outer true

set_option maxHeartbeats 1000000 in
private theorem contraction_outer_iso (j : Bool) :
    IsIso (X5.{u} (contractionInclusion (if j then 3 else 2))) := by
  apply chartMorphism_isIso
  cases j
  · exact chartZ4.trans chartX2.symm
  · exact chartZ8.trans chartX5.symm

set_option maxHeartbeats 1000000 in
private theorem isIso_app_of_chart_square {A B S T : Scheme.{u}}
    {d : A ⟶ B} {i : A ⟶ S} {j : B ⟶ T} {g : S ⟶ T}
    [IsOpenImmersion i] [IsOpenImmersion j] (w : i ≫ g = d ≫ j)
    {U : T.Opens} (hU : U ≤ j.opensRange) (hV : g ⁻¹ᵁ U ≤ i.opensRange)
    (hd : IsIso (d.app (j ⁻¹ᵁ U))) : IsIso (g.app U) := by
  have hi := i.isIso_app _ hV
  have hj := j.isIso_app _ hU
  have : IsIso (d.app (j ⁻¹ᵁ U)) := hd
  have he : IsIso ((i ≫ g).app U) := by
    let e : (i ≫ g) ⁻¹ᵁ U = (d ≫ j) ⁻¹ᵁ U := congrArg (fun m => m ⁻¹ᵁ U) w
    have heq : (i ≫ g).app U = (j.app U ≫ d.app (j ⁻¹ᵁ U)) ≫
        A.presheaf.map (eqToHom e).op := Scheme.Hom.congr_app w U
    rw [heq]
    have hm : IsIso (A.presheaf.map (eqToHom e).op) := by
      rw [eqToHom_op]
      infer_instance
    have hc : IsIso (j.app U ≫ d.app (j ⁻¹ᵁ U)) := IsIso.comp_isIso
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hc hm
  rw [Scheme.Hom.comp_app] at he
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (i.app _) inferInstance he

set_option maxHeartbeats 1000000 in
private theorem contraction_app_outer (j : Bool) (U : Z.{u}.Opens)
    (hU : U ≤ (X0 X7 (X25 (if j then 3 else 2))).opensRange) :
    IsIso (X8.app U) := by
  have := contraction_outer_iso.{u} j
  apply isIso_app_of_chart_square (contraction_outer_square j).w.symm hU _ inferInstance
  rw [show (X0 X3 (X20 (if j then 3 else 2))).opensRange =
      X8 ⁻¹ᵁ (X0 X7 (X25 (if j then 3 else 2))).opensRange by
    rw [useChart_range, useChart_range]
    cases j
    · exact (contraction_preimage_outer false).symm
    · exact (contraction_preimage_outer true).symm]
  exact (Opens.map X8.base).monotone hU

set_option maxHeartbeats 1000000 in
private theorem vertex_intersection :
    X1 X3 0 ⊓ X1 X3 1 = X1 X7 0 := by
  rw [chartX0, chartX1, chartZ0]
  ext ⟨a, b⟩
  simp [AddSubmonoid.mem_inf, X23, X40]
  omega

set_option maxHeartbeats 1000000 in
private theorem includeChart_injective (S : AddSubmonoid X2) :
    Function.Injective (X16.{u} S) :=
  AddMonoidAlgebra.mapDomain_injective Subtype.val_injective

set_option maxHeartbeats 1000000 in
private theorem mem_range_includeChart (S : AddSubmonoid X2) (a : X53.{u}) :
    a ∈ Set.range (X16.{u} S) ↔ ∀ w ∈ a.coeff.support, w ∈ S := by
  classical
  have e : a ∈ Set.range (X16.{u} S) ↔
      a.coeff ∈ Set.range (Finsupp.mapDomain (Subtype.val : S → X2)) := by
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b.coeff, rfl⟩
    · rintro ⟨b, hb⟩
      exact ⟨AddMonoidAlgebra.ofCoeff b, AddMonoidAlgebra.coeff_injective hb⟩
  rw [e, Finsupp.mem_range_mapDomain_iff _ Subtype.val_injective]
  constructor
  · intro h w hw
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hw) (h w (by simpa using hn))
  · intro h w hw
    apply Finsupp.notMem_support_iff.mp
    exact fun hw' => hw ⟨⟨w, h w hw'⟩, rfl⟩

set_option maxHeartbeats 1000000 in
private theorem includeChart_chartMap_apply {S T : AddSubmonoid X2} (h : S ≤ T)
    (a : AddMonoidAlgebra K.{u} S) : X16 T (X18 h a) = X16 S a :=
  DFunLike.congr_fun (includeChart_comp h) a

set_option maxHeartbeats 1000000 in
private theorem sections_on_affine_chart {R : CommRingCat.{u}} {T : Scheme.{u}}
    (j : Spec R ⟶ T) (U : T.Opens) (h : Set.range j ⊆ U) :
    (⊤ : (Spec R).Opens) ≤ j ⁻¹ᵁ U := by
  intro x _
  exact h ⟨x, rfl⟩

set_option maxHeartbeats 1000000 in
private def X15 {R : CommRingCat.{u}} {T : Scheme.{u}}
    (j : Spec R ⟶ T) (U : T.Opens) (h : Set.range j ⊆ U) : Γ(T, U) ⟶ R :=
  j.appLE U ⊤ (sections_on_affine_chart j U h) ≫ (Scheme.ΓSpecIso R).hom

set_option maxHeartbeats 1000000 in
private theorem isIso_readSections {R : CommRingCat.{u}} {T : Scheme.{u}}
    (j : Spec R ⟶ T) [IsOpenImmersion j] : IsIso (X15 j j.opensRange le_rfl) := by
  unfold X15 Scheme.Hom.appLE
  have := j.isIso_app j.opensRange le_rfl
  have : IsIso ((Spec R).presheaf.map
      (homOfLE (sections_on_affine_chart j j.opensRange le_rfl)).op) :=
    (inferInstance : IsIso ((Spec R).presheaf.map
      (eqToHom (le_antisymm (sections_on_affine_chart j j.opensRange le_rfl) le_top)).op))
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem readSections_comp {R S : CommRingCat.{u}} {T : Scheme.{u}}
    (j : Spec R ⟶ T) (a : R ⟶ S) (U : T.Opens)
    (h : Set.range j ⊆ U) (k : Set.range (Spec.map a ≫ j) ⊆ U) :
    X15 (Spec.map a ≫ j) U k = X15 j U h ≫ a := by
  unfold X15
  rw [Category.assoc, ← Scheme.ΓSpecIso_naturality,
    ← Category.assoc, ← Scheme.Hom.appLE_comp_appLE (Spec.map a) j U ⊤ ⊤
      (sections_on_affine_chart j U h) (by simp)]
  rfl

set_option maxHeartbeats 1000000 in
private theorem readSections_app {R : CommRingCat.{u}} {T S : Scheme.{u}}
    (j : Spec R ⟶ S) (g : S ⟶ T) (U : T.Opens)
    (h : Set.range j ⊆ g ⁻¹ᵁ U) (k : Set.range (j ≫ g) ⊆ U) :
    g.app U ≫ X15 j (g ⁻¹ᵁ U) h = X15 (j ≫ g) U k := by
  unfold X15
  rw [← Category.assoc, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]

/- Restrict sections to the common torus. Their Laurent support lies in the intersection
of the two vertex chart monoids. -/
set_option maxHeartbeats 1000000 in
private theorem contraction_app_vertex : IsIso (X8.{u}.app (X0 X7 0).opensRange) := by
  classical
  let U : Z.{u}.Opens := (X0 X7 0).opensRange
  let V := X8.{u} ⁻¹ᵁ U
  have hV : V = (X0 X3 0).opensRange ⊔ (X0 X3 1).opensRange := contraction_preimage_vertex
  let z := X15 (X0.{u} X7 0) U le_rfl
  have h₀ : (X0 X3 0).opensRange ≤ V := hV ▸ le_sup_left
  have h₁ : (X0 X3 1).opensRange ≤ V := hV ▸ le_sup_right
  let a := X15 (X0.{u} X3 0) V h₀
  let b := X15 (X0.{u} X3 1) V h₁
  have hz : IsIso z := isIso_readSections _
  have reed {R : CommRingCat.{u}} {T : Scheme.{u}} (j₁ j₂ : Spec R ⟶ T)
      (e : j₁ = j₂) (O : T.Opens) (h : Set.range j₁ ⊆ O) (k : Set.range j₂ ⊆ O) :
      X15 j₁ O h = X15 j₂ O k := by subst j₂; rfl
  have commute {R : CommRingCat.{u}} (j : Spec R ⟶ X.{u})
      (m : CommRingCat.of (Chart.{u} X7 0) ⟶ R)
      (w : j ≫ X8 = Spec.map m ≫ X0 X7 0)
      (h : Set.range j ⊆ V) : X8.app U ≫ X15 j V h = z ≫ m := by
    have hr : Set.range (j ≫ X8) ⊆ U := by rintro _ ⟨x, rfl⟩; exact h ⟨x, rfl⟩
    have hs : Set.range (Spec.map m ≫ X0 X7 0) ⊆ U := by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    exact (readSections_app j X8 U h hr).trans
      ((reed _ _ w U hr hs).trans (readSections_comp _ _ _ _ _))
  have ha : X8.app U ≫ a = z ≫
      CommRingCat.ofHom (X18.{u} (contractionInclusion 0)).toRingHom :=
    commute _ _ (contraction_chart 0) h₀
  have hb : X8.app U ≫ b = z ≫
      CommRingCat.ofHom (X18.{u} (contractionInclusion 1)).toRingHom :=
    commute _ _ (contraction_chart 1) h₁
  have htorus : a ≫ CommRingCat.ofHom (X16 _).toRingHom =
      b ≫ CommRingCat.ofHom (X16 _).toRingHom := by
    dsimp only [a, b]
    erw [← readSections_comp, ← readSections_comp]
    · exact reed _ _ (torusChart_agrees X3 0 1) _ _ _
    · rintro _ ⟨x, rfl⟩
      exact h₁ ⟨_, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact h₀ ⟨_, rfl⟩
  have extV {s t : Γ(X.{u}, V)} (h₀' : a s = a t) (h₁' : b s = b t) : s = t := by
    refine X.sheaf.eq_of_locally_eq₂ (homOfLE h₀) (homOfLE h₁) hV.le s t ?_ ?_
    · have h := isIso_readSections (X0.{u} X3 0)
      apply ((ConcreteCategory.isIso_iff_bijective _).mp h).1
      have he : X.presheaf.map (homOfLE h₀).op ≫
          X15 (X0 X3 0) (X0 X3 0).opensRange le_rfl = a := by
        unfold X15 a
        rw [Scheme.Hom.map_appLE_assoc]
        rfl
      change (X.presheaf.map (homOfLE h₀).op ≫
        X15 (X0 X3 0) (X0 X3 0).opensRange le_rfl) s =
        (X.presheaf.map (homOfLE h₀).op ≫
          X15 (X0 X3 0) (X0 X3 0).opensRange le_rfl) t
      exact (congrArg (fun k : Γ(X.{u}, V) ⟶ _ => k s) he).trans
        (h₀'.trans (congrArg (fun k : Γ(X.{u}, V) ⟶ _ => k t) he).symm) 
    · have h := isIso_readSections (X0.{u} X3 1)
      apply ((ConcreteCategory.isIso_iff_bijective _).mp h).1
      have he : X.presheaf.map (homOfLE h₁).op ≫
          X15 (X0 X3 1) (X0 X3 1).opensRange le_rfl = b := by
        unfold X15 b
        rw [Scheme.Hom.map_appLE_assoc]
        rfl
      change (X.presheaf.map (homOfLE h₁).op ≫
        X15 (X0 X3 1) (X0 X3 1).opensRange le_rfl) s =
        (X.presheaf.map (homOfLE h₁).op ≫
          X15 (X0 X3 1) (X0 X3 1).opensRange le_rfl) t
      exact (congrArg (fun k : Γ(X.{u}, V) ⟶ _ => k s) he).trans
        (h₁'.trans (congrArg (fun k : Γ(X.{u}, V) ⟶ _ => k t) he).symm) 
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hzbij := (ConcreteCategory.isIso_iff_bijective _).mp hz
  constructor
  · intro s t h
    apply hzbij.1
    apply includeChart_injective (X1 X7 0)
    have hs := congrArg (fun k : Γ(Z.{u}, U) ⟶ _ => k s) ha
    have ht := congrArg (fun k : Γ(Z.{u}, U) ⟶ _ => k t) ha
    change a (X8.app U s) = X18 (contractionInclusion 0) (z s) at hs
    change a (X8.app U t) = X18 (contractionInclusion 0) (z t) at ht
    have he := hs.symm.trans ((congrArg a h).trans ht)
    have he' := congrArg (X16 (X1 X3 0)) he
    exact (includeChart_chartMap_apply (contractionInclusion 0) (z s)).symm.trans
      (he'.trans (includeChart_chartMap_apply (contractionInclusion 0) (z t)))

  · intro s
    let l := X16 _ (a s)
    have hl : l = X16 _ (b s) := congrArg (fun k : Γ(X.{u}, V) ⟶ _ => k s) htorus
    have hmem : l ∈ Set.range (X16.{u} (X1 X7 0)) := by
      rw [mem_range_includeChart, ← vertex_intersection]
      intro w hw
      exact ⟨(mem_range_includeChart _ _).mp ⟨a s, rfl⟩ w hw,
        (mem_range_includeChart _ _).mp ⟨b s, hl.symm⟩ w hw⟩
    obtain ⟨r, hr⟩ := hmem
    obtain ⟨t, ht⟩ := hzbij.2 r
    refine ⟨t, extV ?_ ?_⟩
    · apply includeChart_injective
      have hh := congrArg (fun k : Γ(Z.{u}, U) ⟶ _ => k t) ha
      change a (X8.app U t) = X18 (contractionInclusion 0) (z t) at hh
      rw [hh, ht]
      exact (includeChart_chartMap_apply (contractionInclusion 0) r).trans hr
    · apply includeChart_injective
      have hh := congrArg (fun k : Γ(Z.{u}, U) ⟶ _ => k t) hb
      change b (X8.app U t) = X18 (contractionInclusion 1) (z t) at hh
      rw [hh, ht]
      exact (includeChart_chartMap_apply (contractionInclusion 1) r).trans (hr.trans hl)


/- Sections over a basic open in a qcqs open are obtained by localization. -/
set_option maxHeartbeats 1000000 in
private theorem isIso_app_basicOpen_of_qcqs {S T : Scheme.{u}} (g : S ⟶ T)
    {U : T.Opens} (hU : IsAffineOpen U) (hc : IsCompact (g ⁻¹ᵁ U : Set S))
    (hs : IsQuasiSeparated (g ⁻¹ᵁ U : Set S)) (r : Γ(T, U))
    [IsIso (g.app U)] : IsIso (g.app (T.basicOpen r)) := by
  let V := S.basicOpen (g.app U r)
  let R := Γ(T, U)
  let A := Γ(T, T.basicOpen r)
  let B := Γ(S, V)
  let := hU.isLocalization_basicOpen r
  let := isLocalization_basicOpen_of_qcqs hc hs (g.app U r)
  let e := (asIso (g.app U)).commRingCatIsoToRingEquiv
  have hp : (Submonoid.powers r).map e.toMonoidHom = Submonoid.powers (g.app U r) :=
    Submonoid.map_powers e.toMonoidHom r
  let E : A ≃+* B := IsLocalization.ringEquivOfRingEquiv A B e hp
  have he : g.app (T.basicOpen r) =
      CommRingCat.ofHom E.toRingHom ≫ S.presheaf.map (eqToHom (by simp [V])).op := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    have hE : E.toRingHom.comp (algebraMap R A) = (algebraMap Γ(S, g ⁻¹ᵁ U) B).comp e.toRingHom := by
      apply RingHom.ext
      intro x
      exact IsLocalization.ringEquivOfRingEquiv_eq (S := A) (Q := B) (j := e) hp x
    rw [CommRingCat.hom_comp, RingHom.comp_assoc, CommRingCat.hom_ofHom,
      hE, RingHom.algebraMap_toAlgebra,
      RingHom.algebraMap_toAlgebra, ← RingHom.comp_assoc, ← CommRingCat.hom_comp,
      ← CommRingCat.hom_comp, ← S.presheaf.map_comp]
    exact congrArg CommRingCat.Hom.hom (g.naturality (homOfLE (T.basicOpen_le r)).op)
  rw [he]
  have : IsIso (CommRingCat.ofHom E.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr E.bijective
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem separated_X : (X.{u}).IsSeparated := by
  have : IsClosedImmersion (X12.{u} X3) := projectiveEmbedding_closed X3
  have : IsSeparated (complexProjectiveSpaceToBase.{u} 5) := by
    unfold complexProjectiveSpaceToBase
    infer_instance
  have : IsSeparated (X13.{u} X3) := by
    rw [← projectiveEmbedding_structure]
    infer_instance
  rw [Scheme.isSeparated_iff, ← terminal.comp_from (X13.{u} X3)]
  have : IsAffine complexBase.{u} := inferInstanceAs (IsAffine (Spec (CommRingCat.of K.{u})))
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem contraction_app_all (W : Z.{u}.Opens) :
    IsIso (X8.{u}.app W) := by
  let U (j : Fin 3) : Z.{u}.Opens := (X0 X7 (X31 j)).opensRange
  have hU (j : Fin 3) : IsAffineOpen (U j) := isAffineOpen_opensRange _
  let B (i : Σ j : Fin 3, Γ(Z.{u}, U j)) := Z.basicOpen i.2
  let α : Z.{u}.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat X8.base).obj X.{u}.sheaf :=
    ⟨X8.c⟩
  have hsep : (X.{u}).IsSeparated := separated_X
  have hb : Opens.IsBasis (Set.range B) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro V x hx
    obtain ⟨j, y, rfl⟩ := coverZ.exists_eq x
    obtain ⟨r, hr, hm⟩ := (hU j).exists_basicOpen_le ⟨_, hx⟩ ⟨y, rfl⟩
    exact ⟨B ⟨j, r⟩, ⟨⟨j, r⟩, rfl⟩, hm, hr⟩
  have hC (j : Fin 3) : IsCompact (X8.{u} ⁻¹ᵁ U j : Set X.{u}) := by
    fin_cases j
    · change IsCompact (X8 ⁻¹ᵁ (X0 X7 0).opensRange : Set X.{u})
      rw [contraction_preimage_vertex]
      exact (isAffineOpen_opensRange (X0 X3 0)).isCompact.union
        (isAffineOpen_opensRange (X0 X3 1)).isCompact
    · change IsCompact (X8 ⁻¹ᵁ (X0 X7 4).opensRange : Set X.{u})
      have he : X8.{u} ⁻¹ᵁ (X0 X7 4).opensRange = (X0 X3 2).opensRange := by
        rw [useChart_range, useChart_range]
        exact contraction_preimage_outer false
      rw [he]
      exact (isAffineOpen_opensRange (X0 X3 2)).isCompact
    · change IsCompact (X8 ⁻¹ᵁ (X0 X7 8).opensRange : Set X.{u})
      have he : X8.{u} ⁻¹ᵁ (X0 X7 8).opensRange = (X0 X3 5).opensRange := by
        rw [useChart_range, useChart_range]
        exact contraction_preimage_outer true
      rw [he]
      exact (isAffineOpen_opensRange (X0 X3 5)).isCompact
  have hA (j : Fin 3) : IsIso (X8.{u}.app (U j)) := by
    fin_cases j
    · exact contraction_app_vertex
    · exact contraction_app_outer false _ le_rfl
    · exact contraction_app_outer true _ le_rfl
  have : IsIso α := TopCat.Sheaf.isIso_iff_isIso_basis hb (fun ⟨j, r⟩ => by
    have := hA j
    exact isIso_app_basicOpen_of_qcqs X8 (hU j) (hC j)
      (isQuasiSeparated_univ.of_subset (Set.subset_univ _)) r)
  exact inferInstanceAs (IsIso (((TopCat.Sheaf.forget _ _).map α).app (op W)))

set_option maxHeartbeats 1000000 in
private theorem vertex_degree_nonneg (w : X1 X4 0) : 0 ≤ w.val.1 := by
  have h := Eq.mp (congrArg (fun S : AddSubmonoid X2 => w.val ∈ S) chartY0) w.property
  have hb := h.1
  have hab := h.2.1
  omega

set_option maxHeartbeats 1000000 in
private theorem vertex_degree_eq_zero (w : X1 X4 0) (hw : w.val.1 = 0) :
    w = 0 := by
  apply Subtype.ext
  have h := Eq.mp (congrArg (fun S : AddSubmonoid X2 => w.val ∈ S) chartY0) w.property
  have hb := h.1
  have hab := h.2.1
  exact Prod.ext hw (by change w.val.2 = 0; omega)

set_option maxHeartbeats 1000000 in
private def X22 : Chart.{u} X4 0 →ₐ[K.{u}] K.{u} :=
  AddMonoidAlgebra.lift _ _ _ {
    toFun := fun w => if (Multiplicative.toAdd w).val.1 = 0 then 1 else 0
    map_one' := rfl
    map_mul' := by
      intro w v
      have hw := vertex_degree_nonneg w.toAdd
      have hv := vertex_degree_nonneg v.toAdd
      change (if w.toAdd.val.1 + v.toAdd.val.1 = 0 then (1 : K.{u}) else 0) = _
      have he : w.toAdd.val.1 + v.toAdd.val.1 = 0 ↔
          w.toAdd.val.1 = 0 ∧ v.toAdd.val.1 = 0 := by omega
      by_cases h₁ : w.toAdd.val.1 = 0 <;> by_cases h₂ : v.toAdd.val.1 = 0 <;> simp [he, h₁, h₂] }

set_option maxHeartbeats 1000000 in
private theorem vertexAug_single (w : X1 X4 0) (c : K.{u}) :
    X22 (AddMonoidAlgebra.single w c) = c * (if w.val.1 = 0 then 1 else 0) := by
  rw [X22, AddMonoidAlgebra.lift_single]
  rfl

set_option maxHeartbeats 1000000 in
private def X41 : Spec (CommRingCat.of K.{u}) ⟶ Spec (CommRingCat.of (Chart.{u} X4 0)) :=
  Spec.map (CommRingCat.ofHom X22.{u}.toRingHom)

set_option maxHeartbeats 1000000 in
private def X32 : complexBase.{u} ⟶ Y.{u} := X41 ≫ X0 X4 0

set_option maxHeartbeats 1000000 in
private def y₀ : Y.{u} := X32 (IsLocalRing.closedPoint K.{u})

set_option maxHeartbeats 1000000 in
private theorem vertexPoint_structure : X32.{u} ≫ X13 X4 = 𝟙 _ := by
  refine (Category.assoc X41 (X0 X4 0) (X13 X4)).trans ?_
  refine (congrArg (X41 ≫ ·) (useChart_structure X4 0)).trans ?_
  change Spec.map (CommRingCat.ofHom X22.{u}.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K.{u} (Chart.{u} X4 0))) =
      𝟙 (Spec (CommRingCat.of K.{u}))
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (X22.{u}.toRingHom.comp (algebraMap K.{u} _))) = _
  exact (congrArg (Spec.map ∘ CommRingCat.ofHom) X22.comp_algebraMap).trans (Spec.map_id _)

set_option maxHeartbeats 1000000 in
private abbrev X44 : Y.{u}.residueField y₀ ⟶ CommRingCat.of K.{u} :=
  @Scheme.descResidueField K.{u} _ Y.{u} y₀
    (Scheme.stalkClosedPointTo (X32.{u} : Spec (CommRingCat.of K.{u}) ⟶ Y.{u}))
    (Scheme.isLocalHom_stalkClosedPointTo' (X32.{u} : Spec (CommRingCat.of K.{u}) ⟶ Y.{u}))

set_option maxHeartbeats 1000000 in
private theorem vertexResidue_fac :
    Spec.map X44.{u} ≫ Y.fromSpecResidueField y₀ = X32 :=
  Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K.{u} Y X32

set_option maxHeartbeats 1000000 in
private theorem isIso_vertexResidue : IsIso X44.{u} := by
  let ψ := Spec.preimage (Y.{u}.fromSpecResidueField y₀ ≫ X13 X4)
  have he : ψ ≫ X44 = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ X13 X4) vertexResidue_fac).trans
      vertexPoint_structure)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ⟨X44.hom.injective,
    fun c => ⟨ψ c, congrArg (fun k : CommRingCat.of K.{u} ⟶ _ => k c) he⟩⟩

set_option maxHeartbeats 1000000 in
private theorem vertex_split (y : Y.{u}) :
    y = y₀ ∨ y ∈ (X0 X4 3).opensRange ∨ y ∈ (X0 X4 7).opensRange := by
  classical
  by_cases h₃ : y ∈ (X0 X4 3).opensRange
  · exact Or.inr (Or.inl h₃)
  by_cases h₇ : y ∈ (X0 X4 7).opensRange
  · exact Or.inr (Or.inr h₇)
  left
  obtain ⟨i, p, rfl⟩ := coverY.exists_eq y
  change Fin 3 at i
  fin_cases i
  swap
  · exact (h₃ ⟨p, rfl⟩).elim
  swap
  · exact (h₇ ⟨p, rfl⟩).elim
  change PrimeSpectrum (Chart.{u} X4 0) at p
  change X0 X4 0 p = X0 X4 0 (X41 (IsLocalRing.closedPoint K.{u}))
  congr 1
  have hzero (w : X1 X4 0) (hw : w.val.1 ≠ 0) :
      AddMonoidAlgebra.single w (1 : K.{u}) ∈ p.asIdeal := by
    by_contra hn
    have hm : p ∈ (PrimeSpectrum.basicOpen (AddMonoidAlgebra.single w (1 : K.{u}))) := hn
    have hh := Eq.mp (congrArg (fun S : AddSubmonoid X2 => w.val ∈ S) chartY0) w.property
    have hpos := vertex_degree_nonneg w
    obtain ⟨ha, hb, _⟩ := hh
    by_cases he : w.val.2 = 2 * w.val.1
    · apply h₇
      rw [useChart_range]
      change p ∈ X0 X4 0 ⁻¹ᵁ Proj.basicOpen (X10 X4) (X9 X4 7)
      rw [chartPreimage]
      apply monomialOpen_le w (chartRatioExponent X4 0 7) 4 (by decide) _ hm
      refine (congrArg (fun S : AddSubmonoid X2 => _ ∈ S) chartY0).mpr ?_
      change 0 ≤ 4 * w.val.2 - 4 ∧ 4 * w.val.2 - 4 ≤ 2 * (4 * w.val.1 - 2) ∧
        (true = true → (4 * w.val.1 - 2, 4 * w.val.2 - 4) ≠ (1, 1))
      exact ⟨by omega, by omega, fun _ h => by have := congrArg Prod.fst h; dsimp at this; omega⟩
    · apply h₃
      rw [useChart_range]
      change p ∈ X0 X4 0 ⁻¹ᵁ Proj.basicOpen (X10 X4) (X9 X4 3)
      rw [chartPreimage]
      apply monomialOpen_le w (chartRatioExponent X4 0 3) 4 (by decide) _ hm
      refine (congrArg (fun S : AddSubmonoid X2 => _ ∈ S) chartY0).mpr ?_
      change 0 ≤ 4 * w.val.2 - 0 ∧ 4 * w.val.2 - 0 ≤ 2 * (4 * w.val.1 - 2) ∧
        (true = true → (4 * w.val.1 - 2, 4 * w.val.2 - 0) ≠ (1, 1))
      exact ⟨by omega, by omega, fun _ h => by have := congrArg Prod.fst h; dsimp at this; omega⟩
  have hmax : (RingHom.ker X22.{u}.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨algebraMap K.{u} _ c, X22.commutes c⟩)
  apply PrimeSpectrum.ext
  change p.asIdeal = Ideal.comap X22.toRingHom (IsLocalRing.closedPoint K.{u}).asIdeal
  change p.asIdeal = Ideal.comap X22.toRingHom (IsLocalRing.maximalIdeal K.{u})
  rw [IsLocalRing.maximalIdeal_eq_bot]
  apply (hmax.eq_of_le p.isPrime.ne_top ?_).symm
  intro s hs
  change X22 s = 0 at hs
  have H (s : Chart.{u} X4 0) : s - algebraMap K.{u} _ (X22 s) ∈ p.asIdeal := by
    refine AddMonoidAlgebra.induction s (by simp) ?_
    intro w c s _ _ ih
    rw [map_add, map_add, add_sub_add_comm]
    apply p.asIdeal.add_mem _ ih
    by_cases hw : w.val.1 = 0
    · obtain rfl := vertex_degree_eq_zero w hw
      rw [vertexAug_single, if_pos (show ((0 : X1 X4 0).val.1 = 0) from rfl), mul_one]
      exact (sub_self (AddMonoidAlgebra.single (0 : X1 X4 0) c)).symm ▸ p.asIdeal.zero_mem
    · rw [vertexAug_single, if_neg hw, mul_zero, map_zero, sub_zero]
      convert p.asIdeal.mul_mem_left (algebraMap K.{u} _ c) (hzero w hw) using 1
      change AddMonoidAlgebra.single w c = AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single w 1
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  simpa [hs] using H s

end SteinCounterexample

namespace SteinCounterexample

open OMA.S_mo_415576 Opposite TopologicalSpace
universe u


private abbrev X51 (j : Bool) : Fin 4 := if j then 1 else 0
private abbrev VM (j : Bool) := X1 X3 (X20 (X51 j))
private abbrev VR (j : Bool) := AddMonoidAlgebra K.{u} (VM j)
private abbrev X38 (j : Bool) : X1 X4 0 ≤ VM j :=
  match j with
  | false => fInclusion 0
  | true => fInclusion 1

set_option maxHeartbeats 1000000 in
private theorem vChart (j : Bool) :
    X0.{u} X3 (X20 (X51 j)) ≫ f =
      X5 (X38 j) ≫ X0 X4 0 := by
  cases j
  · exact f_chart 0
  · exact f_chart 1

set_option maxHeartbeats 1000000 in
private theorem mem_VM (j : Bool) (w : X2) :
    w ∈ VM j ↔ 0 ≤ w.1 ∧ (if j then w.2 ≤ 2 * w.1 else 0 ≤ w.2) := by
  cases j
  · change w ∈ X1 X3 0 ↔ _
    simp [chartX0, X23]
  · change w ∈ X1 X3 1 ↔ _
    simp [chartX1, X23]

private abbrev tExp (j : Bool) (n : ℕ) : X2 := (0, if j then -(n : ℤ) else n)

set_option maxHeartbeats 1000000 in
private def X54 (j : Bool) (n : ℕ) : VM j :=
  ⟨tExp j n, by rw [mem_VM]; cases j <;> simp⟩

set_option maxHeartbeats 1000000 in
private def X50 (j : Bool) : X1 X4 0 :=
  ⟨(1, if j then 2 else 0), by rw [chartY0]; cases j <;> decide⟩

set_option maxHeartbeats 1000000 in
private def X33 (j : Bool) (w : VM j) : ℕ :=
  (if j then -w.val.2 else w.val.2).toNat

set_option maxHeartbeats 1000000 in
private theorem fiberT_degree (j : Bool) {w : VM j} (h : w.val.1 = 0) :
    X54 j (X33 j w) = w := by
  have hw := (mem_VM j w.val).mp w.property
  apply Subtype.ext
  cases j
  · exact Prod.ext h.symm (Int.toNat_of_nonneg hw.2)
  · have hh : 0 ≤ -w.val.2 := by simp [h] at hw; omega
    exact Prod.ext h.symm (by change -(((-w.val.2).toNat : ℕ) : ℤ) = _; simp [Int.toNat_of_nonneg hh])

set_option maxHeartbeats 1000000 in
private theorem fiberX_sub_mem (j : Bool) (w : VM j) (h : w.val.1 ≠ 0) :
    w.val - (X50 j).val ∈ VM j := by
  have hw := (mem_VM j w.val).mp w.property
  rw [mem_VM]
  cases j <;> simp [X50, Prod.fst_sub, Prod.snd_sub] at hw ⊢ <;> omega

set_option maxHeartbeats 1000000 in
private def X26 (j : Bool) : VR.{u} j →ₐ[K.{u}] Polynomial K.{u} :=
  AddMonoidAlgebra.lift _ _ _ {
    toFun := fun w => if w.toAdd.val.1 = 0 then Polynomial.X ^ X33 j w.toAdd else 0
    map_one' := by simp [X33]
    map_mul' := by
      intro x y
      have hx := (mem_VM j x.toAdd.val).mp x.toAdd.property
      have hy := (mem_VM j y.toAdd.val).mp y.toAdd.property
      change (if x.toAdd.val.1 + y.toAdd.val.1 = 0 then
        Polynomial.X ^ X33 j (x.toAdd + y.toAdd) else 0) = _
      have he : x.toAdd.val.1 + y.toAdd.val.1 = 0 ↔
          x.toAdd.val.1 = 0 ∧ y.toAdd.val.1 = 0 := by omega
      by_cases h₁ : x.toAdd.val.1 = 0 <;> by_cases h₂ : y.toAdd.val.1 = 0 <;> simp [he,h₁,h₂]
      rw [← pow_add]
      congr 1
      cases j
      · have hx' : 0 ≤ x.toAdd.val.2 := hx.2
        have hy' : 0 ≤ y.toAdd.val.2 := hy.2
        change (x.toAdd.val.2 + y.toAdd.val.2).toNat = _
        dsimp [X33]
        omega
      · have hx' : 0 ≤ -x.toAdd.val.2 := by simp [h₁] at hx; omega
        have hy' : 0 ≤ -y.toAdd.val.2 := by simp [h₂] at hy; omega
        change (-(x.toAdd.val.2 + y.toAdd.val.2)).toNat = _
        dsimp [X33]
        omega }

set_option maxHeartbeats 1000000 in
private theorem fiberQuot_single (j : Bool) (w : VM j) :
    X26.{u} j (AddMonoidAlgebra.single w 1) =
      if w.val.1 = 0 then Polynomial.X ^ X33 j w else 0 := by
  rw [X26, AddMonoidAlgebra.lift_single, one_smul]
  rfl

set_option maxHeartbeats 1000000 in
private theorem fiberQuot_T (j : Bool) (n : ℕ) :
    X26.{u} j (AddMonoidAlgebra.single (X54 j n) 1) = Polynomial.X ^ n := by
  rw [fiberQuot_single, if_pos (show (X54 j n).val.1 = 0 from rfl)]
  congr 1
  cases j <;> simp [X33, X54]

set_option maxHeartbeats 1000000 in
private theorem fiberT_nsmul (j : Bool) (n : ℕ) : n • X54 j 1 = X54 j n := by
  apply Subtype.ext
  cases j <;> apply Prod.ext <;> simp [X54]

set_option maxHeartbeats 1000000 in
private theorem map_single_factor {M : Type*} [AddMonoid M] (m : M) (c : K.{u}) :
    AddMonoidAlgebra.single m c =
      algebraMap K.{u} (AddMonoidAlgebra K.{u} M) c * AddMonoidAlgebra.single m 1 := by
  change AddMonoidAlgebra.single m c = AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single m 1
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

set_option maxHeartbeats 1000000 in
private theorem fiberQuot_comm (j : Bool) :
    (X26.{u} j).comp (X18 (X38 j)) =
      (Algebra.ofId K.{u} (Polynomial K.{u})).comp X22 := by
  apply AddMonoidAlgebra.algHom_ext
  intro w
  change X26 j (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single w 1)) =
    Polynomial.C (X22 (AddMonoidAlgebra.single w 1))
  rw [AddMonoidAlgebra.mapDomain_single, fiberQuot_single, vertexAug_single, one_mul]
  change (if w.val.1 = 0 then _ else 0) = _
  by_cases hw : w.val.1 = 0
  · obtain rfl := vertex_degree_eq_zero w hw
    simp [X33]
  · simp [hw]
  · exact Subsingleton.elim _ _

private abbrev X42 : Spec (CommRingCat.of (Polynomial K.{u})) ⟶ complexBase.{u} :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

set_option maxHeartbeats 1000000 in
private def X45 (j : Bool) :
    Spec (CommRingCat.of (Polynomial K.{u})) ⟶ Spec (CommRingCat.of (VR.{u} j)) :=
  Spec.map (CommRingCat.ofHom (X26 j).toRingHom)

/- The affine vertex fibers are polynomial rings. In each source chart, every
positive first coordinate is divisible by the corresponding boundary monomial. -/
set_option maxHeartbeats 1000000 in
private theorem polynomial_pushout (j : Bool) :
    IsPushout (CommRingCat.ofHom (X18.{u} (X38 j)).toRingHom)
      (CommRingCat.ofHom X22.{u}.toRingHom) (CommRingCat.ofHom (X26 j).toRingHom)
      (CommRingCat.ofHom (Polynomial.C : K.{u} →+* Polynomial K.{u})) := by
  let a := CommRingCat.ofHom (X18.{u} (X38 j)).toRingHom
  let b := CommRingCat.ofHom X22.{u}.toRingHom
  let q := CommRingCat.ofHom (X26.{u} j).toRingHom
  let c := CommRingCat.ofHom (Polynomial.C : K.{u} →+* Polynomial K.{u})
  have hcomm : a ≫ q = b ≫ c := congrArg (CommRingCat.ofHom ∘ AlgHom.toRingHom) (fiberQuot_comm j)
  refine IsPushout.of_isColimit (c := PushoutCocone.mk q c hcomm) <|
    (PushoutCocone.mk q c hcomm).isColimitAux' fun s => ?_
  let t : VR.{u} j := AddMonoidAlgebra.single (X54 j 1) 1
  let d := Polynomial.eval₂RingHom s.inr.hom (s.inl t)
  have hdX : d Polynomial.X = s.inl t := Polynomial.eval₂_X _ _
  have hdC (k : K.{u}) : d (Polynomial.C k) = s.inr k := Polynomial.eval₂_C _ _
  have hr : c ≫ CommRingCat.ofHom d = s.inr := by
    apply CommRingCat.hom_ext
    ext x : 1
    exact Polynomial.eval₂_C _ _
  have hcoeff (x : K.{u}) : s.inl (algebraMap K.{u} (VR.{u} j) x) = s.inr x := by
    have hh := congrArg (fun k : CommRingCat.of (Chart.{u} X4 0) ⟶ s.pt =>
      k (algebraMap K.{u} (Chart.{u} X4 0) x)) s.condition
    change s.inl (X18 (X38 j) (algebraMap K.{u} _ x)) =
      s.inr (X22 (algebraMap K.{u} _ x)) at hh
    rw [(X18 (X38 j)).commutes, X22.commutes, Algebra.algebraMap_self_apply] at hh
    exact hh
  have hX : s.inl (AddMonoidAlgebra.single (AddSubmonoid.inclusion (X38 j) (X50 j)) 1) = 0 := by
    have hh := congrArg (fun k : CommRingCat.of (Chart.{u} X4 0) ⟶ s.pt =>
      k (AddMonoidAlgebra.single (X50 j) 1)) s.condition
    change s.inl (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (X50 j) 1)) =
      s.inr (X22 (AddMonoidAlgebra.single (X50 j) 1)) at hh
    rw [AddMonoidAlgebra.mapDomain_single, vertexAug_single,
      if_neg (show (X50 j).val.1 ≠ 0 from one_ne_zero), mul_zero, map_zero] at hh
    exact hh
  have hsingle (w : VM j) : d (X26 j (AddMonoidAlgebra.single w 1)) =
      s.inl (AddMonoidAlgebra.single w 1) := by
    by_cases hw : w.val.1 = 0
    · rw [← fiberT_degree j hw, fiberQuot_T, map_pow, hdX, ← map_pow]
      congr 1
      rw [show t = AddMonoidAlgebra.single (X54 j 1) 1 from rfl,
        AddMonoidAlgebra.single_pow, one_pow, fiberT_nsmul]
    · rw [fiberQuot_single, if_neg hw, map_zero]
      let x := AddSubmonoid.inclusion (X38 j) (X50 j)
      let v : VM j := ⟨w.val - (X50 j).val, fiberX_sub_mem j w hw⟩
      have hv : x + v = w := Subtype.ext (by change (X50 j).val + (w.val - (X50 j).val) = _; abel)
      rw [← show AddMonoidAlgebra.single x (1 : K.{u}) * AddMonoidAlgebra.single v 1 =
          AddMonoidAlgebra.single w 1 by rw [AddMonoidAlgebra.single_mul_single, hv, one_mul],
        map_mul, hX, zero_mul]
  have hl : q ≫ CommRingCat.ofHom d = s.inl := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change d (X26 j z) = s.inl z
    refine AddMonoidAlgebra.induction z (by simp) ?_
    intro w k p _ _ hp
    rw [map_add, map_add, map_add, hp, map_single_factor, map_mul, map_mul, map_mul,
      hsingle, (X26 j).commutes]
    change d (Polynomial.C k) * _ + _ = s.inl (algebraMap K.{u} (VR.{u} j) k) * _ + _
    rw [hdC, hcoeff]
  refine ⟨CommRingCat.ofHom d, hl, hr, ?_⟩
  intro m hm₁ hm₂
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro x
    have hh := congrArg (fun k : CommRingCat.of K.{u} ⟶ s.pt => k x) hm₂
    change m (Polynomial.C x) = s.inr x at hh
    exact hh.trans (hdC x).symm
  · have hh := congrArg (fun k : CommRingCat.of (VR.{u} j) ⟶ s.pt => k t) hm₁
    change m (X26 j t) = s.inl t at hh
    rw [show X26 j t = Polynomial.X by simpa only [pow_one] using fiberQuot_T j 1] at hh
    exact hh.trans hdX.symm

set_option maxHeartbeats 1000000 in
private theorem vertex_chart_pullback (j : Bool) :
    IsPullback (X45.{u} j) X42 (X5 (X38 j)) X41 :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (polynomial_pushout j)

end SteinCounterexample

namespace SteinCounterexample

open OMA.S_mo_415576 Opposite TopologicalSpace

universe u

set_option maxHeartbeats 1000000 in
private theorem f_preimage_vertex :
    f.{u} ⁻¹ᵁ (X0 X4 0).opensRange = (X0 X3 0).opensRange ⊔ (X0 X3 1).opensRange := by
  have h : pinch.{u} ⁻¹ᵁ (X0 X4 0).opensRange = (X0 X7 0).opensRange := by
    rw [useChart_range, useChart_range]
    exact pinch_preimage 0
  rw [f, Scheme.Hom.comp_preimage, h, contraction_preimage_vertex]

private abbrev oIndex (j : Bool) : Fin 4 := if j then 3 else 2
private abbrev oTarget (j : Bool) : Fin 8 := if j then 7 else 3

set_option maxHeartbeats 1000000 in
private def oMap (j : Bool) :
    Spec (CommRingCat.of (Chart.{u} X3 (X20 (oIndex j)))) ⟶
    Spec (CommRingCat.of (Chart.{u} X4 (oTarget j))) :=
  match j with
  | false => X5 (fInclusion 2)
  | true => X5 (fInclusion 3)

set_option maxHeartbeats 1000000 in
private theorem f_outer_square (j : Bool) :
    IsPullback (oMap.{u} j) (X0 X3 (X20 (oIndex j)))
      (X0 X4 (oTarget j)) f := by
  apply IsOpenImmersion.isPullback
  · cases j
    · exact f_chart 2
    · exact f_chart 3
  · rw [useChart_range, useChart_range, f, Scheme.Hom.comp_preimage]
    cases j
    · have h := pinch_preimage.{u} 1
      change pinch.{u} ⁻¹ᵁ Proj.basicOpen (X10 X4) (X9 X4 3) =
        Proj.basicOpen (X10 X7) (X9 X7 4) at h
      change X8.{u} ⁻¹ᵁ (pinch ⁻¹ᵁ Proj.basicOpen (X10 X4) (X9 X4 3)) = _
      rw [h]
      exact contraction_preimage_outer false
    · have h := pinch_preimage.{u} 2
      change pinch.{u} ⁻¹ᵁ Proj.basicOpen (X10 X4) (X9 X4 7) =
        Proj.basicOpen (X10 X7) (X9 X7 8) at h
      change X8.{u} ⁻¹ᵁ (pinch ⁻¹ᵁ Proj.basicOpen (X10 X4) (X9 X4 7)) = _
      rw [h]
      exact contraction_preimage_outer true

set_option maxHeartbeats 1000000 in
private theorem f_outer_iso (j : Bool) : IsIso (oMap.{u} j) := by
  cases j
  · exact chartMorphism_isIso (fInclusion 2) (chartY3.trans chartX2.symm)
  · exact chartMorphism_isIso (fInclusion 3) (chartY7.trans chartX5.symm)

set_option maxHeartbeats 1000000 in
private theorem fiber_iso_over_open {A B S T : Scheme.{u}}
    {d : A ⟶ B} {i : A ⟶ S} {j : B ⟶ T} {g : S ⟶ T}
    [IsOpenImmersion j] [IsIso d] (h : IsPullback d i j g)
    (y : T) (hy : y ∈ j.opensRange) : IsIso (g.fiberToSpecResidueField y) := by
  let r := T.fromSpecResidueField y
  let l := IsOpenImmersion.lift j r (by rw [Scheme.range_fromSpecResidueField]; exact Set.singleton_subset_iff.mpr hy)
  have hl : l ≫ j = r := IsOpenImmersion.lift_fac _ _ _
  have h₁ : IsPullback (l ≫ inv d) (𝟙 _) d l :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have h₂ : IsPullback ((l ≫ inv d) ≫ i) (𝟙 _) g r := by
    rw [← hl]
    exact h₁.paste_horiz h.flip
  have he := h₂.isoPullback_hom_snd
  change h₂.isoPullback.hom ≫ g.fiberToSpecResidueField y = 𝟙 _ at he
  have : IsIso (h₂.isoPullback.hom ≫ g.fiberToSpecResidueField y) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_left h₂.isoPullback.hom _

set_option maxHeartbeats 1000000 in
private theorem outer_fiber (j : Bool) (y : Y.{u}) (hy : y ∈ (X0 X4 (oTarget j)).opensRange) :
    Smooth (f.fiberToSpecResidueField y) ∧ IrreducibleSpace ↥(f.fiber y) := by
  have := f_outer_iso.{u} j
  have := fiber_iso_over_open (f_outer_square j) y hy
  exact ⟨inferInstance, (f.fiberToSpecResidueField y).homeomorph.irreducibleSpace_iff.mpr inferInstance⟩

private abbrev X34 : complexBase.{u} ⟶ Spec (Y.{u}.residueField y₀) :=
  Spec.map X44.{u}

set_option maxHeartbeats 1000000 in
private theorem vertexToResidue_comp :
    X34.{u} ≫ Y.fromSpecResidueField y₀ = X32 :=
  vertexResidue_fac

set_option maxHeartbeats 1000000 in
private instance : IsIso X34.{u} := by
  have := isIso_vertexResidue.{u}
  exact inferInstanceAs (IsIso (Scheme.Spec.map X44.{u}.op))

private abbrev Aline := Spec (CommRingCat.of (Polynomial K.{u}))

set_option maxHeartbeats 1000000 in
private theorem vertex_chart_to_Y (j : Bool) :
    IsPullback (X42.{u} ≫ X34) (X45 j)
      (Y.fromSpecResidueField y₀) (X0 X3 (X20 (X51 j)) ≫ f) := by
  let e := IsPullback.of_horiz_isIso_mono
    (fst := 𝟙 complexBase.{u}) (snd := X41.{u})
    (f := X32.{u}) (g := X0 X4 0) ⟨Category.id_comp _⟩
  let e' := IsPullback.of_horiz_isIso_mono
    (fst := X34.{u}) (snd := X32.{u})
    (f := Y.fromSpecResidueField y₀) (g := 𝟙 Y) ⟨by rw [Category.comp_id, vertexToResidue_comp]⟩
  simpa only [Category.comp_id, ← vChart] using
    (((vertex_chart_pullback j).flip.paste_horiz e).paste_horiz e')

set_option maxHeartbeats 1000000 in
private def X14 (j : Bool) : Aline.{u} ⟶ f.fiber y₀ :=
  (IsPullback.of_hasPullback f (Y.fromSpecResidueField y₀)).flip.lift
    (X42 ≫ X34)
    (X45 j ≫ X0 X3 (X20 (X51 j)))
    (by rw [Category.assoc]; exact (vertex_chart_to_Y j).w)

set_option maxHeartbeats 1000000 in
private theorem vertexFiberChart_square (j : Bool) :
    IsPullback (X14.{u} j) (X45 j)
      (f.fiberι y₀) (X0 X3 (X20 (X51 j))) :=
  (vertex_chart_to_Y j).of_right' (IsPullback.of_hasPullback f (Y.fromSpecResidueField y₀)).flip

set_option maxHeartbeats 1000000 in
private theorem vertexFiberChart_structure (j : Bool) :
    X14.{u} j ≫ f.fiberToSpecResidueField y₀ =
      X42 ≫ X34 :=
  (IsPullback.of_hasPullback f (Y.fromSpecResidueField y₀)).flip.lift_fst _ _ _

set_option maxHeartbeats 1000000 in
private instance (j : Bool) : IsOpenImmersion (X14.{u} j) :=
  MorphismProperty.of_isPullback (vertexFiberChart_square j).flip inferInstance

set_option maxHeartbeats 1000000 in
private theorem vertexFiberChart_range (j : Bool) :
    (X14.{u} j).opensRange =
      f.fiberι y₀ ⁻¹ᵁ (X0 X3 (X20 (X51 j))).opensRange := by
  apply Opens.ext
  change Set.range (X14 j) = _
  rw [← (vertexFiberChart_square j).isoPullback_hom_fst]
  have hr : Set.range ((vertexFiberChart_square j).isoPullback.hom ≫
      pullback.fst (f.fiberι y₀) (X0 X3 (X20 (X51 j)))) =
      Set.range (pullback.fst (f.fiberι y₀) (X0 X3 (X20 (X51 j)))) := by
    have hs : Function.Surjective (vertexFiberChart_square j).isoPullback.hom :=
      (vertexFiberChart_square j).isoPullback.hom.homeomorph.surjective
    exact hs.range_comp _
  exact hr.trans (IsOpenImmersion.range_pullbackFst _ _)

set_option maxHeartbeats 1000000 in
private def vertexFiberCover : (f.{u}.fiber y₀).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun _ => Aline.{u}) X14 (by
    intro x
    have hx : f.fiberι y₀ x ∈ (f.{u} ⁻¹ᵁ (X0 X4 0).opensRange) := by
      change f (f.fiberι y₀ x) ∈ (X0 X4 0).opensRange
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac, Scheme.Hom.comp_apply,
        Scheme.fromSpecResidueField_apply]
      exact ⟨X41 (IsLocalRing.closedPoint K.{u}), rfl⟩
    rw [f_preimage_vertex] at hx
    rcases hx with h | h
    · have he := vertexFiberChart_range.{u} false
      change x ∈ f.fiberι y₀ ⁻¹ᵁ (X0 X3 (X20 (X51 false))).opensRange at h
      rw [← he] at h
      obtain ⟨p, hp⟩ := h
      exact ⟨false, p, hp⟩
    · have he := vertexFiberChart_range.{u} true
      change x ∈ f.fiberι y₀ ⁻¹ᵁ (X0 X3 (X20 (X51 true))).opensRange at h
      rw [← he] at h
      obtain ⟨p, hp⟩ := h
      exact ⟨true, p, hp⟩) (fun _ => inferInstance)

set_option maxHeartbeats 1000000 in
private theorem vertexFiber_smooth : Smooth (f.{u}.fiberToSpecResidueField y₀) := by
  have hlocal : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth.{u,u})
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{u}) vertexFiberCover).mpr
  intro j
  change Bool at j
  change Smooth (X14 j ≫ f.fiberToSpecResidueField y₀)
  rw [vertexFiberChart_structure]
  have : Smooth X42.{u} :=
    (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).mpr
      (RingHom.smooth_algebraMap.mpr (show Algebra.Smooth K.{u} (Polynomial K.{u}) from ⟨inferInstance, inferInstance⟩))
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem vertexFiber_overlap :
    ((X14.{u} false).opensRange ∩ (X14.{u} true).opensRange :
      Set (f.{u}.fiber y₀)).Nonempty := by
  let r := Polynomial.eval₂RingHom (RingHom.id K.{u}) 1
  let p : PrimeSpectrum (Polynomial K.{u}) :=
    PrimeSpectrum.comap r (IsLocalRing.closedPoint K.{u})
  refine ⟨X14 false p, ⟨p, rfl⟩, ?_⟩
  rw [vertexFiberChart_range]
  change f.fiberι y₀ (X14 false p) ∈ (X0 X3 1).opensRange
  have hp := congrArg (fun k : Aline.{u} ⟶ X.{u} => k p) (vertexFiberChart_square false).w
  change f.fiberι y₀ (X14 false p) = X0 X3 0 (X45 false p) at hp
  rw [hp, useChart_range]
  change X45 false p ∈ X0 X3 0 ⁻¹ᵁ
    Proj.basicOpen (X10 X3) (X9 X3 1)
  rw [chartPreimage]
  change r (X26 false (chartRatio X3 0 1)) ∉
    (IsLocalRing.closedPoint K.{u}).asIdeal
  rw [show X26.{u} false (chartRatio X3 0 1) = Polynomial.X from
    (fiberQuot_T false 1).trans (pow_one _)]
  have hr : r Polynomial.X = (1 : K.{u}) := Polynomial.eval₂_X _ _
  rw [hr]
  change (1 : K.{u}) ∉ IsLocalRing.maximalIdeal K.{u}
  exact Ideal.one_notMem (IsLocalRing.maximalIdeal K.{u})

/- The two irreducible affine opens meet, so the first is dense in their union. -/
set_option maxHeartbeats 1000000 in
private theorem vertexFiber_irreducible : IrreducibleSpace ↥(f.{u}.fiber y₀) := by
  let A : Set (f.{u}.fiber y₀) := Set.range (X14.{u} false)
  let m := X14.{u} true
  have ho : IsOpen A := (X14.{u} false).isOpenEmbedding.isOpen_range
  have hV : (m ⁻¹' A).Nonempty := by
    obtain ⟨_, ha, ⟨b, rfl⟩⟩ := vertexFiber_overlap.{u}
    exact ⟨b, ha⟩
  have hd : Dense (m ⁻¹' A) := (ho.preimage m.continuous).dense hV
  have hcover : closure A = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨j, p, rfl⟩ := vertexFiberCover.exists_eq x
    change Bool at j
    cases j
    · exact subset_closure ⟨p, rfl⟩
    · exact map_mem_closure m.continuous (hd p) (fun _ h => h)
  rw [irreducibleSpace_def]
  change IsIrreducible (Set.univ : Set (f.{u}.fiber y₀))
  rw [← hcover]
  apply IsIrreducible.closure
  have hi := (IrreducibleSpace.isIrreducible_univ (↥Aline.{u})).image
    (X14 false) (X14 false).continuous.continuousOn
  simpa only [Set.image_univ] using hi

set_option maxHeartbeats 1000000 in
private theorem fibers (y : Y.{u}) :
    Smooth (f.fiberToSpecResidueField y) ∧ IrreducibleSpace ↥(f.fiber y) := by
  rcases vertex_split y with rfl | h | h
  · exact ⟨vertexFiber_smooth, vertexFiber_irreducible⟩
  · exact outer_fiber false y h
  · exact outer_fiber true y h

set_option maxHeartbeats 1000000 in
private theorem f_surjective : Surjective f.{u} := by
  constructor
  intro y
  have := (fibers y).2
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥(f.fiber y))
  exact ⟨(f.fiberHomeo y x).val, (f.fiberHomeo y x).property⟩

theorem counterexample :
    ¬ (type_of% @OMA.S_mo_415576.main.{u}) := by
  intro h
  apply pinch_not_iso.{u}
  exact h X Y (X13 X3) (X13 X4)
    (proj_integral X3 X20 coverDataX 0)
    (proj_integral X4 X35 coverDataY 0)
    (projective_over (n := 5) X3)
    (projective_over (n := 7) X4)
    smooth_X f f_structure f_projective f_surjective
    (fun y => let _ := (fibers y).2; inferInstance)
    Z X8 pinch ⟨rfl, finite_pinch, contraction_app_all⟩ fibers

end SteinCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415576.main) :=
  SteinCounterexample.counterexample
