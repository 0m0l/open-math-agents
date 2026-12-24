import OMAStatements.S_mo_456499

open OMA.S_mo_456499
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry

namespace OMA.P_mo_456499

universe u

lemma projective_finite_type (K : Type u) [Field K] (n : ℕ) :
    LocallyOfFiniteType (projectiveSpace K n).hom := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n+1)) (R := K)
  unfold projectiveSpace
  dsimp only
  have : IsScalarTower K (MvPolynomial.homogeneousSubmodule (Fin (n+1)) K 0)
      (MvPolynomial (Fin (n+1)) K) := by
    apply IsScalarTower.of_algebraMap_eq (R := K)
      (S := MvPolynomial.homogeneousSubmodule (Fin (n+1)) K 0)
      (A := MvPolynomial (Fin (n+1)) K)
    intro a
    rfl
  have : Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin (n+1)) K 0)
      (MvPolynomial (Fin (n+1)) K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  apply MorphismProperty.comp_mem (W := @LocallyOfFiniteType)
  · infer_instance
  · rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    apply RingHom.FiniteType.of_surjective
    intro a
    refine ⟨MvPolynomial.coeff 0 a.val, Subtype.ext ?_⟩
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr a.property)).symm

lemma variety_props {K : Type u} [Field K] {X : OverField K}
    (h : IsQuasiProjectiveVariety X) : LocallyOfFiniteType X.hom ∧ X.left.IsSeparated := by
  obtain ⟨_, n, i, hi⟩ := h
  have := hi
  have := projective_finite_type K n
  have : (projectiveSpace K n).left.IsSeparated := by
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n+1)) (R := K)
    change (Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) K)).IsSeparated
    infer_instance
  constructor
  · rw [← Over.w i]
    infer_instance
  · constructor
    rw [← terminal.comp_from i.left]
    infer_instance

lemma closed_descend {X Y Z : Scheme.{u}} (b : X ⟶ Z) (q : Y ⟶ Z)
    [UniversallyOpen q] [Surjective q] [UniversallyClosed (pullback.snd b q)] :
    UniversallyClosed b := by
  constructor
  intro A B i j g H
  let d := pullback.fst j q
  let e := pullback.snd j q
  let p := pullback.snd b q
  have H₁ := (IsPullback.of_hasPullback e p).paste_vert
    (IsPullback.of_hasPullback b q).flip
  have He : e ≫ q = d ≫ j := (pullback.condition (f := j) (g := q)).symm
  rw [He] at H₁
  have H₂ := H₁.of_bot' H
  have : UniversallyClosed (pullback.fst e p) := by
    dsimp [p]
    infer_instance
  have Hd := d.isOpenMap.isQuotientMap d.continuous d.surjective
  change IsClosedMap g
  intro s hs
  apply ((Topology.isQuotientMap_iff_isClosed.mp Hd).2 _).mpr
  rw [← Scheme.image_preimage_eq_of_isPullback H₂.flip s]
  exact (pullback.fst e p).isClosedMap _ (hs.preimage (Scheme.Hom.continuous _))

lemma lift_surj {K : Type u} [Field K]
    {G X Y QX QY : OverField K} [GrpObj G] [ModObj G X] [ModObj G Y]
    {qX : X ⟶ QX} {qY : Y ⟶ QY}
    (hX : IsAllStableQuotient (G := G) qX) (hY : IsAllStableQuotient (G := G) qY)
    (f : X ⟶ Y) [IsModHom G f] (b : QX ⟶ QY) (h : qX ≫ b = f ≫ qY) :
    Surjective (pullback.lift qX.left f.left (congrArg (fun m => m.left) h)) := by
  let P := pullback b.left qY.left
  let a := pullback.fst b.left qY.left
  let c := pullback.snd b.left qY.left
  let T := pullback a qX.left
  let d := pullback.fst a qX.left
  let e := pullback.snd a qX.left
  have := hX.surjective
  constructor
  intro z
  obtain ⟨t, ht⟩ := d.surjective z
  let L := AlgebraicClosure (T.residueField t)
  let r : Spec (.of L) ⟶ T :=
    Spec.map (CommRingCat.ofHom (algebraMap (T.residueField t : Type u) L)) ≫ T.fromSpecResidueField t
  letI : Algebra K L := (Spec.preimage (r ≫ e ≫ X.hom)).hom.toAlgebra
  have hr : (extensionSpectrum (K := K) L).hom = r ≫ e ≫ X.hom := by
    exact Spec.map_preimage _
  let x : extensionSpectrum (K := K) L ⟶ X := Over.homMk (r ≫ e) ((Category.assoc r e X.hom).trans hr.symm)
  have hxq : (r ≫ e) ≫ qX.left = r ≫ d ≫ a := by
    simp only [Category.assoc, d, e, pullback.condition]
  have hp : a ≫ b.left = c ≫ qY.left := pullback.condition
  have hstruct : c ≫ Y.hom = a ≫ QX.hom := by
    calc
      c ≫ Y.hom = (c ≫ qY.left) ≫ QY.hom := by rw [Category.assoc, Over.w qY]
      _ = (a ≫ b.left) ≫ QY.hom := congrArg (fun m => m ≫ QY.hom) hp.symm
      _ = a ≫ QX.hom := by rw [Category.assoc, Over.w b]
  let y : extensionSpectrum (K := K) L ⟶ Y := Over.homMk (r ≫ d ≫ c) (by
    rw [hr]
    calc
      (r ≫ d ≫ c) ≫ Y.hom = r ≫ d ≫ a ≫ QX.hom := by
        simpa only [Category.assoc] using congrArg (fun m => r ≫ d ≫ m) hstruct
      _ = r ≫ e ≫ X.hom := by
        simpa only [Category.assoc, Over.w] using
          congrArg (fun m => m ≫ QX.hom) hxq.symm)
  have hh : qX.left ≫ b.left = f.left ≫ qY.left := congrArg (fun m => m.left) h
  have hxy : (x ≫ f) ≫ qY = y ≫ qY := by
    apply Over.OverMorphism.ext
    change ((r ≫ e) ≫ f.left) ≫ qY.left = (r ≫ d ≫ c) ≫ qY.left
    calc
      ((r ≫ e) ≫ f.left) ≫ qY.left = ((r ≫ e) ≫ qX.left) ≫ b.left := by
        simpa only [Category.assoc] using
          congrArg (fun m => (r ≫ e) ≫ m) hh.symm
      _ = (r ≫ d ≫ a) ≫ b.left := congrArg (fun m => m ≫ b.left) hxq
      _ = (r ≫ d ≫ c) ≫ qY.left := by
        simpa only [Category.assoc] using congrArg (fun m => r ≫ d ≫ m) hp
  obtain ⟨g, hg⟩ := (hY.orbitFibers L (x ≫ f) y).mp hxy
  have h₁ := (hX.orbitFibers L x (g • x)).mpr ⟨g, rfl⟩
  have h₂ : (g • x) ≫ f = y := (IsModHom.map_smul f g x).trans hg
  have heq : (g • x).left ≫ pullback.lift qX.left f.left
      (congrArg (fun m => m.left) h) = r ≫ d := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      exact (congrArg (fun m => m.left) h₁.symm).trans
        (hxq.trans (Category.assoc _ _ _).symm)
    · simp only [Category.assoc, pullback.lift_snd]
      exact congrArg (fun m => m.left) h₂
  refine ⟨(g • x).left (IsLocalRing.closedPoint L), ?_⟩
  exact (congrArg (fun m : Spec (.of L) ⟶ P => m (IsLocalRing.closedPoint L)) heq).trans
    ((congrArg d (T.fromSpecResidueField_apply t
      (Spec.map (CommRingCat.ofHom (algebraMap (T.residueField t : Type u) L))
        (IsLocalRing.closedPoint L)))).trans ht)

end OMA.P_mo_456499

open OMA.P_mo_456499

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_456499.main := by
  intro K _ _ _ G X Y QX QY _ _ _ _ _ _ hQX hQY qX qY hX hY f b hf hfin hc
  have := hf
  have := hfin
  have := hY.surjective
  have := hY.universallyOpen
  have := (variety_props hQX).1
  have := (variety_props hQX).2
  have : LocallyOfFiniteType (b.left ≫ QY.hom) := by
    rw [Over.w b]
    infer_instance
  have : LocallyOfFiniteType b.left := locallyOfFiniteType_of_comp b.left QY.hom
  have : IsSeparated b.left := inferInstance
  let p := pullback.lift qX.left f.left (congrArg (fun m => m.left) hc)
  have : Surjective p := lift_surj hX hY f b hc
  have : UniversallyClosed (p ≫ pullback.snd b.left qY.left) := by
    dsimp [p]
    rw [pullback.lift_snd]
    infer_instance
  have : UniversallyClosed (pullback.snd b.left qY.left) :=
    UniversallyClosed.of_comp_surjective p _
  have : UniversallyClosed b.left := closed_descend b.left qY.left
  have : LocallyQuasiFinite b.left := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro z
    obtain ⟨y, hy⟩ := qY.left.surjective z
    apply ((f.left.finite_preimage_singleton y).image qX.left).subset
    intro x hx
    obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback x y
      (show b.left x = qY.left y from hx.trans hy.symm)
    obtain ⟨v, hv⟩ := p.surjective w
    have e₁ : p ≫ pullback.fst b.left qY.left = qX.left := pullback.lift_fst ..
    have e₂ : p ≫ pullback.snd b.left qY.left = f.left := pullback.lift_snd ..
    refine ⟨v, ?_, ?_⟩
    · change f.left v = y
      rw [← e₂, Scheme.Hom.comp_apply, hv]
      exact hw₂
    · rw [← e₁, Scheme.Hom.comp_apply, hv]
      exact hw₁
  have : IsProper b.left := {}
  exact IsFinite.of_isProper_of_locallyQuasiFinite _
