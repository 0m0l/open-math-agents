import OMAStatements.S_mo_333132

/- Crux. For every commutative ring R and every i : Bool, give R[X₀,X₁]
   the grading by total degree. The degree-zero localization at Xᵢ is
   R-algebra isomorphic to R[T], carrying X₍₁₋ᵢ₎/Xᵢ to T. The isomorphism
   is over R with its coefficient map. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HomogeneousLocalization
open scoped Polynomial

universe u

namespace OMA.Mo333132

noncomputable section

private abbrev F := ULift.{u} (ZMod 2)
private abbrev R := ℕ → F.{u}

private def I : Ideal R.{u} where
  carrier := {a | ∃ n : ℕ, ∀ k ≥ n, a k = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨na, ha⟩ ⟨nb, hb⟩
    exact ⟨max na nb, fun k hk ↦ by
      simp [ha k ((le_max_left _ _).trans hk), hb k ((le_max_right _ _).trans hk)]⟩
  smul_mem' := by
    rintro a b ⟨n, h⟩
    exact ⟨n, fun k hk ↦ by change a k * b k = 0; rw [h k hk, mul_zero]⟩

private def delta (i : ℕ) : R.{u} := fun j ↦ if j = i then 1 else 0

private lemma delta_mem (i : ℕ) : delta.{u} i ∈ I := by
  refine ⟨i + 1, fun j hj ↦ if_neg ?_⟩
  omega

private lemma I_ne_top : I.{u} ≠ ⊤ := by
  apply (Ideal.ne_top_iff_one _).mpr
  rintro ⟨n, h⟩
  exact one_ne_zero (h n le_rfl)

private abbrev S : Scheme.{u} := Spec (CommRingCat.of R.{u})

private def V : Set S.{u} := PrimeSpectrum.zeroLocus (I.{u} : Set R)

private lemma V_closed : IsClosed V.{u} := PrimeSpectrum.isClosed_zeroLocus _

private lemma V_not_open : ¬ IsOpen V.{u} := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I.{u} I_ne_top
  let p : PrimeSpectrum R.{u} := ⟨M, hM.isPrime⟩
  have hp : p ∈ V := hIM
  intro hV
  obtain ⟨_, ⟨a, rfl⟩, hpa, hAV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hV p hp
  have ha : a ∉ I := fun h ↦ (PrimeSpectrum.mem_basicOpen a p).mp hpa (hIM h)
  obtain ⟨n, hn⟩ : ∃ n, a n ≠ 0 := by
    by_contra! H
    exact ha ⟨0, fun k _ ↦ H k⟩
  let q : PrimeSpectrum R.{u} :=
    PrimeSpectrum.comap (Pi.evalRingHom (fun _ : ℕ ↦ F.{u}) n) ⟨⊥, Ideal.bot_prime⟩
  have hqa : q ∈ PrimeSpectrum.basicOpen a := by
    apply (PrimeSpectrum.mem_basicOpen _ _).mpr
    simpa [q] using hn
  have hd : delta.{u} n ∈ q.asIdeal := hAV hqa (delta_mem n)
  simpa [q, delta] using hd

private lemma boolean_mul_self (a : R.{u}) : a * a = a := by
  funext n
  apply ULift.ext
  change (a n).down * (a n).down = (a n).down
  generalize (a n).down = b
  fin_cases b <;> first | exact zero_mul (0 : ZMod 2) | exact one_mul (1 : ZMod 2)

private lemma localField {A : Type*} [CommRing A] [IsLocalRing A]
    (h : ∀ a : A, a * a = a) : IsField A := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq]
  refine le_antisymm ?_ bot_le
  intro a ha
  have hu : IsUnit (1 - a) :=
    (IsLocalRing.isUnit_or_isUnit_one_sub_self a).resolve_left ha
  have haz : a * (1 - a) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  exact Ideal.mem_bot.mpr ((mul_right_mem_nonZeroDivisors_eq_zero_iff
    hu.mem_nonZeroDivisors).mp haz)

private lemma stalkField (p : S.{u}) : IsField (S.presheaf.stalk p) := by
  let p' : PrimeSpectrum R.{u} := p
  letI : p'.asIdeal.IsPrime := p'.isPrime
  have h : ∀ a : Localization.AtPrime p'.asIdeal, a * a = a := by
    intro a
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq p'.asIdeal.primeCompl a
    have hs : (algebraMap R.{u} (Localization.AtPrime p'.asIdeal)) (s : R) = 1 := by
      let b := (algebraMap R.{u} (Localization.AtPrime p'.asIdeal)) (s : R)
      have hbb : b * b = b := by rw [← map_mul, boolean_mul_self]
      have hb : IsUnit b := IsLocalization.map_units _ s
      exact (hb.mul_right_cancel (show b * b = 1 * b by simpa using hbb))
    have he : IsLocalization.mk' (Localization.AtPrime p'.asIdeal) x s =
        algebraMap R.{u} (Localization.AtPrime p'.asIdeal) x :=
      IsLocalization.mk'_eq_iff_eq_mul.mpr (by rw [hs, mul_one])
    rw [he, ← map_mul, boolean_mul_self]
  exact (Spec.stalkIso (CommRingCat.of R.{u}) p').commRingCatIsoToRingEquiv.isField
    (localField h)

private lemma flat_over_base {X : Scheme.{u}} (f : X ⟶ S.{u}) : Flat f :=
  Flat.of_stalkMap f fun x ↦ RingHom.Flat.of_isField (stalkField (f x)) _

private abbrev gr (A : Type u) [CommRing A] := MvPolynomial.homogeneousSubmodule Bool A

local instance (A : Type u) [CommRing A] : GradedAlgebra (gr A) :=
  MvPolynomial.gradedAlgebra

private def coeffZero (A : Type u) [CommRing A] : A ≃+* gr A 0 :=
  RingEquiv.ofBijective ({
    toFun := fun r ↦ ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩
    map_one' := Subtype.ext MvPolynomial.C.map_one
    map_zero' := Subtype.ext MvPolynomial.C.map_zero
    map_mul' := fun a b ↦ Subtype.ext (MvPolynomial.C.map_mul a b)
    map_add' := fun a b ↦ Subtype.ext (MvPolynomial.C.map_add a b) } : A →+* gr A 0)
    ⟨fun a b h ↦ MvPolynomial.C_injective (σ := Bool) (R := A) (congrArg Subtype.val h), fun ⟨p,hp⟩ ↦
      ⟨MvPolynomial.coeff 0 p, Subtype.ext (by
        change MvPolynomial.C _ = p
        rw [← MvPolynomial.homogeneousComponent_zero,
          MvPolynomial.homogeneousComponent_eq_self hp])⟩⟩

variable (A : Type u) [CommRing A]

private lemma adjoin_coords :
    Algebra.adjoin (gr A 0) (Set.range (MvPolynomial.X : Bool → MvPolynomial Bool A)) = ⊤ := by
  rw [eq_top_iff]
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => exact (Algebra.adjoin _ _).algebraMap_mem (coeffZero A a)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

private abbrev HA (i : Bool) := Away (gr A) (MvPolynomial.X i)

private def ratio (i j : Bool) : HA A i :=
  Away.mk (gr A) (MvPolynomial.isHomogeneous_X A i) 1
    (MvPolynomial.X j) (by simpa using MvPolynomial.isHomogeneous_X A j)

private def coordPow (i : Bool) (n : ℕ) :
    Submonoid.powers (MvPolynomial.X i : MvPolynomial Bool A) :=
  ⟨_, n, rfl⟩

private lemma ratio_self (i : Bool) : ratio A i i = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [val_one]
  change Localization.mk (MvPolynomial.X i) (coordPow A i 1) = 1
  rw [Localization.mk_eq_mk']
  have h : (coordPow A i 1 : MvPolynomial Bool A) = MvPolynomial.X i := pow_one _
  conv_lhs => arg 2; rw [← h]
  exact IsLocalization.mk'_self _ _

private def chartEval (i : Bool) : MvPolynomial Bool A →+* A[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j ↦ if j = i then 1 else Polynomial.X)

private def fromChart (i : Bool) : HA A i →+* A[X] :=
  (Localization.awayLift (chartEval A i) (MvPolynomial.X i) (by simp [chartEval])).comp
    (algebraMap (HA A i) (Localization.Away (MvPolynomial.X i)))

private def chartCoeffs (i : Bool) : A →+* HA A i :=
  (fromZeroRingHom (gr A) _).comp (coeffZero A).toRingHom

private def toChart (i : Bool) : A[X] →+* HA A i :=
  Polynomial.eval₂RingHom (chartCoeffs A i) (ratio A i (!i))

private lemma fromChart_coeff (i : Bool) (a : A) :
    fromChart A i (chartCoeffs A i a) = Polynomial.C a := by
  change Localization.awayLift (chartEval A i) (MvPolynomial.X i) (by simp [chartEval])
    (Localization.mk (MvPolynomial.C a) ⟨MvPolynomial.X i ^ 0, ⟨0, rfl⟩⟩) = _
  rw [Localization.awayLift_mk _ _ _ 1 (by simp [chartEval]), pow_zero, mul_one]
  simp [chartEval]

private lemma fromChart_ratio (i j : Bool) :
    fromChart A i (ratio A i j) = if j = i then 1 else Polynomial.X := by
  change Localization.awayLift (chartEval A i) (MvPolynomial.X i) (by simp [chartEval])
    (Localization.mk (MvPolynomial.X j) ⟨MvPolynomial.X i ^ 1, ⟨1, rfl⟩⟩) = _
  rw [Localization.awayLift_mk _ _ _ 1 (by simp [chartEval]), one_pow, mul_one]
  simp [chartEval]

private lemma chart_left_inv (i : Bool) : Function.LeftInverse (fromChart A i) (toChart A i) := by
  have h : (fromChart A i).comp (toChart A i) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [toChart, fromChart_coeff]
    · simpa [toChart, fromChart_ratio] using (show (if !i = i then 1 else (Polynomial.X : A[X])) = Polynomial.X by cases i <;> rfl)
  intro a
  exact DFunLike.congr_fun h a

private lemma ratio_prod (i : Bool) (a : ℕ) (ai : Bool → ℕ)
    (hai : ∑ j, ai j • (1 : ℕ) = a • (1 : ℕ)) :
    Away.mk (gr A) (MvPolynomial.isHomogeneous_X A i) a
      (∏ j, (MvPolynomial.X j : MvPolynomial Bool A) ^ ai j)
      (hai ▸ SetLike.prod_pow_mem_graded _ _ _ _ (fun j _ ↦ MvPolynomial.isHomogeneous_X A j)) =
    ratio A i true ^ ai true * ratio A i false ^ ai false := by
  have h : ai true + ai false = a := by simpa [Fintype.sum_bool] using hai
  apply HomogeneousLocalization.val_injective
  rw [val_mul, val_pow, val_pow]
  change Localization.mk (∏ j, (MvPolynomial.X j : MvPolynomial Bool A) ^ ai j)
      (coordPow A i a) =
    (Localization.mk (MvPolynomial.X true) (coordPow A i 1)) ^ ai true *
    (Localization.mk (MvPolynomial.X false) (coordPow A i 1)) ^ ai false
  rw [Fintype.prod_bool]
  simp only [Localization.mk_pow, Localization.mk_mul]
  congr 1
  apply Subtype.ext
  simp only [Submonoid.coe_mul, coordPow, pow_one, ← pow_add, h]
  rfl

private lemma chart_surj (i : Bool) : Function.Surjective (toChart A i) := by
  rw [← RingHom.range_eq_top]
  let B : Subalgebra (gr A 0) (HA A i) :=
    { (toChart A i).range with
      algebraMap_mem' := fun a ↦ ⟨Polynomial.C ((coeffZero A).symm a), by
        simp [toChart, chartCoeffs, HomogeneousLocalization.algebraMap_eq]⟩ }
  have hx : ∀ j, ratio A i j ∈ B := by
    intro j
    by_cases h : j = i
    · subst j
      rw [ratio_self]
      exact one_mem B
    · have hj : j = !i := by cases i <;> cases j <;> simp_all
      subst j
      exact ⟨Polynomial.X, by simp [toChart]⟩
  have htop : B = ⊤ := by
    rw [eq_top_iff, ← Away.adjoin_mk_prod_pow_eq_top (MvPolynomial.isHomogeneous_X A i)
      Bool MvPolynomial.X (adjoin_coords A) (fun _ ↦ 1) (MvPolynomial.isHomogeneous_X A),
      Algebra.adjoin_le_iff]
    rintro _ ⟨a, ai, hai, _, rfl⟩
    rw [ratio_prod A i a ai hai]
    exact mul_mem (pow_mem (hx true) _) (pow_mem (hx false) _)
  exact congrArg Subalgebra.toSubring htop

private def chartEquiv (i : Bool) : A[X] ≃+* HA A i :=
  RingEquiv.ofBijective _ ⟨(chart_left_inv A i).injective, chart_surj A i⟩


private abbrev line : Scheme.{u} := Proj (gr A)

private def lineπ : line A ⟶ Spec (CommRingCat.of A) :=
  Proj.toSpecZero (gr A) ≫ Spec.map (CommRingCat.ofHom (coeffZero A).toRingHom)

private instance line_proper : IsProper (lineπ A) := by
  letI : Algebra.FiniteType (gr A 0) (MvPolynomial Bool A) :=
    ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, adjoin_coords A⟩⟩
  change IsProper (Proj.toSpecZero (gr A) ≫
    (Scheme.Spec.mapIso (coeffZero A).toCommRingCatIso.op).hom)
  infer_instance

open scoped AlgebraicGeometry.AffineSpace

private abbrev aff (T : Scheme.{u}) : Scheme.{u} := AffineSpace PUnit.{u+1} T

private def chartIso (i : Bool) : aff (Spec (CommRingCat.of A)) ≅ Spec (CommRingCat.of (HA A i)) :=
  AffineSpace.SpecIso PUnit.{u+1} (CommRingCat.of A) ≪≫
  Scheme.Spec.mapIso
    ((MvPolynomial.uniqueAlgEquiv (R := A) PUnit.{u+1}).symm.toRingEquiv.toCommRingCatIso.op) ≪≫
  Scheme.Spec.mapIso (chartEquiv A i).symm.toCommRingCatIso.op

private lemma coord_mem (i : Bool) : (MvPolynomial.X i : MvPolynomial Bool A) ∈ gr A 1 :=
  MvPolynomial.isHomogeneous_X A i

private def chart (i : Bool) : aff (Spec (CommRingCat.of A)) ⟶ line A :=
  (chartIso A i).hom ≫ Proj.awayι (gr A) (MvPolynomial.X i)
    (coord_mem A i) Nat.zero_lt_one

private instance chart_open (i : Bool) : IsOpenImmersion (chart A i) := by
  unfold chart
  exact IsOpenImmersion.comp _ _

private lemma chart_range (i : Bool) :
    (chart A i).opensRange = Proj.basicOpen (gr A) (MvPolynomial.X i) := by
  unfold chart
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

private lemma chart_cover (x : line A) : ∃ i, x ∈ Set.range (chart A i) := by
  have h := Proj.iSup_basicOpen_eq_top' (gr A) MvPolynomial.X
    (fun i ↦ ⟨1, MvPolynomial.isHomogeneous_X A i⟩) (adjoin_coords A)
  have hx : x ∈ ⨆ i, Proj.basicOpen (gr A) (MvPolynomial.X i) := by
    rw [h]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  rw [← chart_range A i] at hi
  exact ⟨i, hi⟩

private lemma chart_over (i : Bool) :
    chart A i ≫ lineπ A = aff (Spec (CommRingCat.of A)) ↘ Spec (CommRingCat.of A) := by
  apply (cancel_epi (AffineSpace.SpecIso PUnit.{u+1} (CommRingCat.of A)).inv).mp
  rw [AffineSpace.SpecIso_inv_over]
  unfold chart chartIso lineπ
  simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc, Proj.awayι_toSpecZero_assoc,
    Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op, ← Spec.map_comp]
  rw [Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (MvPolynomial.uniqueAlgEquiv (R := A) PUnit.{u+1}).symm
    ((chartEquiv A i).symm (chartCoeffs A i a)) = MvPolynomial.C a
  have h : (chartEquiv A i) (Polynomial.C a) = chartCoeffs A i a := by simp [chartEquiv, toChart]
  rw [← h, RingEquiv.symm_apply_apply]
  exact (MvPolynomial.uniqueAlgEquiv (R := A) PUnit.{u+1}).symm.commutes a

private lemma affine_dim (K : Type u) [Field K] :
    topologicalKrullDim (aff (Spec (CommRingCat.of K))) = 1 := by
  let e : aff (Spec (CommRingCat.of K)) ≅ Spec (CommRingCat.of K[X]) :=
    AffineSpace.SpecIso PUnit.{u+1} (CommRingCat.of K) ≪≫ Scheme.Spec.mapIso
      ((MvPolynomial.uniqueAlgEquiv (R := K) PUnit.{u+1}).symm.toRingEquiv.toCommRingCatIso.op)
  rw [e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum K[X]) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]


private lemma pullback_range {P X Y Z : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) :
    Set.range a = f ⁻¹' Set.range g := by
  rw [← h.isoPullback_hom_fst]
  change Set.range ((pullback.fst f g : _ → _) ∘ h.isoPullback.hom) = _
  have hs : Function.Surjective h.isoPullback.hom := h.isoPullback.hom.homeomorph.surjective
  rw [Set.range_comp, hs.range_eq, Set.image_univ, Scheme.Pullback.range_fst]

private def bc {P Q D T : Scheme.{u}} (j : P ⟶ Q) (p : Q ⟶ D) (y : T ⟶ D) :
    pullback (j ≫ p) y ⟶ pullback p y :=
  pullback.lift (pullback.fst _ _ ≫ j) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

private lemma bc_square {P Q D T : Scheme.{u}} (j : P ⟶ Q) (p : Q ⟶ D) (y : T ⟶ D) :
    IsPullback (bc j p y) (pullback.fst _ _) (pullback.fst _ _) j := by
  refine IsPullback.of_right (h₁₂ := pullback.snd p y) ?_
    (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback p y).flip
  rw [bc, pullback.lift_snd]
  exact (IsPullback.of_hasPullback (j ≫ p) y).flip

private instance bc_closed {P Q D T : Scheme.{u}} (j : P ⟶ Q) [IsClosedImmersion j]
    (p : Q ⟶ D) (y : T ⟶ D) : IsClosedImmersion (bc j p y) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (bc_square j p y).flip inferInstance

private lemma dimension_open_cover {X : Type*} [TopologicalSpace X] {ι : Type*}
    {U : ι → Type*} [∀ i, TopologicalSpace (U i)] {a : ∀ i, U i → X}
    (ha : ∀ i, Topology.IsOpenEmbedding (a i)) (hc : ∀ x, ∃ i, x ∈ Set.range (a i))
    (hd : ∀ i, topologicalKrullDim (U i) ≤ 1) : topologicalKrullDim X ≤ 1 := by
  open TopologicalSpace.IrreducibleCloseds in
  change Order.krullDim (TopologicalSpace.IrreducibleCloseds X) ≤ 1
  rw [Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro Z
  obtain ⟨z, hz⟩ := Z.isIrreducible.nonempty
  obtain ⟨i, u, rfl⟩ := hc z
  let W := (orderIsoOfIsOpenEmbedding (a i) (ha i)).symm ⟨Z, ⟨u, hz⟩⟩
  have hW : map (a i) (ha i).continuous W = Z :=
    congrArg Subtype.val ((orderIsoOfIsOpenEmbedding (a i) (ha i)).apply_symm_apply ⟨Z, ⟨u, hz⟩⟩)
  rw [← hW, (ha i).coheight_map]
  exact (Order.coheight_le_krullDim W).trans (hd i)

variable {T : Scheme.{u}}

private def pullChart (g : T ⟶ Spec (CommRingCat.of A)) (i : Bool) :
    pullback (chart A i ≫ lineπ A) g ⟶ pullback (lineπ A) g :=
  pullback.lift (pullback.fst _ _ ≫ chart A i) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

private lemma pullChart_square (g : T ⟶ Spec (CommRingCat.of A)) (i : Bool) :
    IsPullback (pullChart A g i) (pullback.fst _ _) (pullback.fst _ _) (chart A i) := by
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) ?_ (by unfold pullChart; exact pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (lineπ A) g).flip
  rw [pullChart, pullback.lift_snd]
  exact (IsPullback.of_hasPullback (chart A i ≫ lineπ A) g).flip

private instance pullChart_open (g : T ⟶ Spec (CommRingCat.of A)) (i : Bool) :
    IsOpenImmersion (pullChart A g i) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (pullChart_square A g i).flip
    (chart_open A i)

private def pullChartIso (g : T ⟶ Spec (CommRingCat.of A)) (i : Bool) :
    aff T ≅ pullback (chart A i ≫ lineπ A) g := by
  rw [chart_over A i]
  exact (AffineSpace.isPullback_map (n := PUnit.{u+1}) g).isoPullback

private lemma pullChart_cover (g : T ⟶ Spec (CommRingCat.of A)) (z : ↥(pullback (lineπ A) g)) :
    ∃ i, z ∈ Set.range (pullChart A g i) := by
  obtain ⟨i, hi⟩ := chart_cover A (pullback.fst (lineπ A) g z)
  exact ⟨i, by rw [pullback_range (pullChart_square A g i)]; exact hi⟩

private lemma line_base_dim (K : Type u) [Field K] (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)) :
    topologicalKrullDim ↥(pullback (lineπ A) g) = 1 := by
  have h (i : Bool) : topologicalKrullDim ↥(pullback (chart A i ≫ lineπ A) g) = 1 :=
    ((pullChartIso A g i).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq).symm.trans
      (affine_dim K)
  refine le_antisymm
    (dimension_open_cover (fun i ↦ (pullChart A g i).isOpenEmbedding)
      (pullChart_cover A g) (fun i ↦ (h i).le)) ?_
  rw [← h false]
  exact (pullChart A g false).isOpenEmbedding.isInducing.topologicalKrullDim_le

private lemma chart_overlap [IsDomain A] :
    (Set.range (chart A false) ∩ Set.range (chart A true)).Nonempty := by
  let x : ProjectiveSpectrum (gr A) :=
    ⟨⊥, Ideal.bot_prime, fun h ↦ MvPolynomial.X_ne_zero (R := A) false
      (Ideal.mem_bot.mp (h (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one
        (coord_mem A false))))⟩
  have hx (i : Bool) : x ∈ Set.range (chart A i) := by
    change x ∈ (chart A i).opensRange
    rw [chart_range A i]
    change MvPolynomial.X i ∉ x.asHomogeneousIdeal
    exact fun h ↦ MvPolynomial.X_ne_zero (R := A) i (Ideal.mem_bot.mp h)
  exact ⟨x, hx false, hx true⟩

private lemma line_base_connected (A : Type u) [Field A] (K : Type u) [Field K]
    (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)) :
    ConnectedSpace ↥(pullback (lineπ A) g) := by
  have h (i : Bool) : ConnectedSpace ↥(pullback (chart A i ≫ lineπ A) g) :=
    (pullChartIso A g i).hom.homeomorph.connectedSpace_iff.mp inferInstance
  have hun : Set.range (pullChart A g false) ∪ Set.range (pullChart A g true) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ by obtain ⟨i, hi⟩ := pullChart_cover A g z; cases i <;> aesop
  have hs : Function.Surjective (pullback.fst (lineπ A) g) := by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst]
    letI : Subsingleton ↥(Spec (CommRingCat.of A)) := inferInstanceAs (Subsingleton (PrimeSpectrum A))
    have hg : Function.Surjective g := fun x ↦ ⟨⟨⊥, Ideal.bot_prime⟩, Subsingleton.elim _ _⟩
    rw [hg.range_eq, Set.preimage_univ]
  obtain ⟨x, hxf, hxt⟩ := chart_overlap A
  obtain ⟨z, hz⟩ := hs x
  rw [connectedSpace_iff_univ, ← hun]
  refine IsConnected.union ⟨z, ?_, ?_⟩
    (isConnected_range (pullChart A g false).continuous)
    (isConnected_range (pullChart A g true).continuous)
  · rw [pullback_range (pullChart_square A g false)]; exact (show pullback.fst (lineπ A) g z ∈ _ by rw [hz]; exact hxf)
  · rw [pullback_range (pullChart_square A g true)]; exact (show pullback.fst (lineπ A) g z ∈ _ by rw [hz]; exact hxt)

open TopologicalSpace in
private lemma dimension_closed_cover {X Y₁ Y₂ : Type u}
    [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {a₁ : Y₁ → X} {a₂ : Y₂ → X} (h₁ : Topology.IsClosedEmbedding a₁)
    (h₂ : Topology.IsClosedEmbedding a₂)
    (hc : Set.range a₁ ∪ Set.range a₂ = Set.univ)
    (d₁ : topologicalKrullDim Y₁ ≤ 1) (d₂ : topologicalKrullDim Y₂ ≤ 1) :
    topologicalKrullDim X ≤ 1 := by
  change Order.krullDim (IrreducibleCloseds X) ≤ 1
  rw [Order.krullDim_le_one_iff]
  intro Z
  by_contra! H
  obtain ⟨T, hTZ⟩ := (not_isMin_iff.mp H.1)
  obtain ⟨W, hZW⟩ := (not_isMax_iff.mp H.2)
  have hn {Y : Type u} [TopologicalSpace Y] (a : Y → X) (ha : Topology.IsClosedEmbedding a)
      (hd : topologicalKrullDim Y ≤ 1) (hw : (W : Set X) ⊆ Set.range a) : False := by
    let pull (D : IrreducibleCloseds X) (hD : D ≤ W) : IrreducibleCloseds Y := {
      carrier := a ⁻¹' D
      isClosed' := D.isClosed.preimage ha.continuous
      isIrreducible' := by
        rw [isIrreducible_iff_irreducibleSpace]
        letI : IrreducibleSpace (D : Set X) := isIrreducible_iff_irreducibleSpace.mp D.isIrreducible
        have hsub : (D : Set X) ⊆ Set.range a := (show (D : Set X) ⊆ W from hD).trans hw
        let e := (ha.isEmbedding.homeomorphOfSubsetRange hsub).symm
        exact e.surjective.irreducibleSpace e.continuous }
    have hlt (D E : IrreducibleCloseds X) (h : D < E) (he : E ≤ W) :
        pull D (h.le.trans he) < pull E he := by
      have hDE : (D : Set X) ⊆ E := h.le
      have hEW : (E : Set X) ⊆ W := he
      refine lt_of_le_of_ne ?_ (fun heq ↦ h.ne ?_)
      · change a ⁻¹' (D : Set X) ⊆ a ⁻¹' (E : Set X)
        exact Set.preimage_mono hDE
      · apply SetLike.coe_injective
        have heq' : a '' (a ⁻¹' (D : Set X)) = a '' (a ⁻¹' (E : Set X)) :=
          congrArg (fun C : IrreducibleCloseds Y ↦ a '' (C : Set Y)) heq
        rwa [Set.image_preimage_eq_of_subset (hDE.trans (hEW.trans hw)),
          Set.image_preimage_eq_of_subset (hEW.trans hw)] at heq'
    have hlt₁ := hlt T Z hTZ hZW.le
    have hlt₂ := hlt Z W hZW le_rfl
    rcases Order.krullDim_le_one_iff.mp hd (pull Z hZW.le) with hmin | hmax
    · exact hlt₁.not_ge (hmin hlt₁.le)
    · exact hlt₂.not_ge (hmax hlt₂.le)
  have hW := isPreirreducible_iff_isClosed_union_isClosed.mp W.isIrreducible.isPreirreducible
    _ _ h₁.isClosed_range h₂.isClosed_range (hc ▸ Set.subset_univ _)
  exact hW.elim (hn a₁ h₁ d₁) (hn a₂ h₂ d₂)

private lemma dim_conn_of_ranges {X Y D₁ D₂ : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D₁] [TopologicalSpace D₂]
    [ConnectedSpace D₁] [ConnectedSpace D₂] {r : X → Y}
    {a₁ : D₁ → Y} {a₂ : D₂ → Y} (hr : Topology.IsEmbedding r)
    (h₁ : Topology.IsClosedEmbedding a₁) (h₂ : Topology.IsClosedEmbedding a₂)
    (hd₁ : topologicalKrullDim D₁ = 1) (hd₂ : topologicalKrullDim D₂ = 1)
    (hi : (Set.range a₁ ∩ Set.range a₂).Nonempty)
    (hs : Set.range r = Set.range a₁ ∨ Set.range r = Set.range a₁ ∪ Set.range a₂) :
    ConnectedSpace X ∧ topologicalKrullDim X = 1 := by
  let e₁ := h₁.isEmbedding.toHomeomorph
  let e₂ := h₂.isEmbedding.toHomeomorph
  rcases hs with hs | hs
  · let e := hr.toHomeomorph.trans ((Homeomorph.setCongr hs).trans e₁.symm)
    exact ⟨e.connectedSpace_iff.mpr inferInstance,
      (e.isHomeomorph.topologicalKrullDim_eq e).trans hd₁⟩
  let T := Set.range a₁ ∪ Set.range a₂
  let e := hr.toHomeomorph.trans (Homeomorph.setCongr hs)
  let i₁ : D₁ → T := fun x ↦ ⟨a₁ x, Or.inl ⟨x,rfl⟩⟩
  let i₂ : D₂ → T := fun x ↦ ⟨a₂ x, Or.inr ⟨x,rfl⟩⟩
  have he₁ : Topology.IsClosedEmbedding i₁ := by
    refine ⟨h₁.isEmbedding.codRestrict T (fun x ↦ Or.inl ⟨x,rfl⟩), ?_⟩
    have he : Set.range i₁ = Subtype.val ⁻¹' Set.range a₁ := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y,rfl⟩
      · rintro ⟨y,hy⟩
        exact ⟨y,Subtype.ext hy⟩
    rw [he]
    exact h₁.isClosed_range.preimage continuous_subtype_val
  have he₂ : Topology.IsClosedEmbedding i₂ := by
    refine ⟨h₂.isEmbedding.codRestrict T (fun x ↦ Or.inr ⟨x,rfl⟩), ?_⟩
    have he : Set.range i₂ = Subtype.val ⁻¹' Set.range a₂ := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y,rfl⟩
      · rintro ⟨y,hy⟩
        exact ⟨y,Subtype.ext hy⟩
    rw [he]
    exact h₂.isClosed_range.preimage continuous_subtype_val
  have hc : Set.range i₁ ∪ Set.range i₂ = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨x, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  refine ⟨e.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp
    (IsConnected.union hi (isConnected_range h₁.continuous) (isConnected_range h₂.continuous))), ?_⟩
  rw [e.isHomeomorph.topologicalKrullDim_eq e]
  refine le_antisymm (dimension_closed_cover he₁ he₂ hc hd₁.le hd₂.le) ?_
  rw [← hd₁]
  exact he₁.isEmbedding.isInducing.topologicalKrullDim_le

section Construction

variable {L B : Scheme.{u}} (π : L ⟶ B) [IsProper π]
  (σ : B ⟶ L) (hσ : σ ≫ π = 𝟙 B) (b : S.{u} ⟶ B)

private abbrev M := pullback π π
private abbrev mπ : M π ⟶ B := pullback.fst π π ≫ π
private abbrev N := pullback (mπ π) b
private abbrev nπ : N π b ⟶ S.{u} := pullback.snd _ _
private abbrev nq : N π b ⟶ M π := pullback.fst _ _

private def axis₁ : L ⟶ M π :=
  pullback.lift (𝟙 _) (π ≫ σ) (by simp [hσ])

private def axis₂ : L ⟶ M π :=
  pullback.lift (π ≫ σ) (𝟙 _) (by simp [hσ])

private lemma axis₁_fst : axis₁ π σ hσ ≫ pullback.fst π π = 𝟙 L := pullback.lift_fst _ _ _
private lemma axis₁_snd : axis₁ π σ hσ ≫ pullback.snd π π = π ≫ σ := pullback.lift_snd _ _ _
private lemma axis₂_fst : axis₂ π σ hσ ≫ pullback.fst π π = π ≫ σ := pullback.lift_fst _ _ _
private lemma axis₂_snd : axis₂ π σ hσ ≫ pullback.snd π π = 𝟙 L := pullback.lift_snd _ _ _

private instance axis₁_closed : IsClosedImmersion (axis₁ π σ hσ) := by
  haveI : IsClosedImmersion (axis₁ π σ hσ ≫ pullback.fst π π) := by
    rw [axis₁_fst]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst π π)

private instance axis₂_closed : IsClosedImmersion (axis₂ π σ hσ) := by
  haveI : IsClosedImmersion (axis₂ π σ hσ ≫ pullback.snd π π) := by
    rw [axis₂_snd]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.snd π π)

private lemma axis₁_over : axis₁ π σ hσ ≫ mπ π = π := by
  rw [← Category.assoc, axis₁_fst, Category.id_comp]

private lemma axis₂_over : axis₂ π σ hσ ≫ mπ π = π := by
  rw [← Category.assoc, axis₂_fst, Category.assoc, hσ, Category.comp_id]

private lemma axis_inter [Nonempty B] :
    (Set.range (axis₁ π σ hσ) ∩ Set.range (axis₂ π σ hσ)).Nonempty := by
  let x := Nonempty.some (inferInstance : Nonempty B)
  have e : σ ≫ axis₁ π σ hσ = σ ≫ axis₂ π σ hσ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, axis₁_fst, axis₂_fst, Category.comp_id]
      rw [← Category.assoc, hσ, Category.id_comp]
    · simp only [Category.assoc, axis₁_snd, axis₂_snd, Category.comp_id]
      rw [← Category.assoc, hσ, Category.id_comp]
  exact ⟨axis₁ π σ hσ (σ x), ⟨σ x,rfl⟩, ⟨σ x, congrArg (fun (f : B ⟶ M π) ↦ f x) e.symm⟩⟩

private def Z : TopologicalSpace.Closeds (N π b) :=
  ⟨(nq π b ⁻¹' Set.range (axis₁ π σ hσ)) ∪
    ((nq π b ⁻¹' Set.range (axis₂ π σ hσ)) ∩ (nπ π b ⁻¹' V)),
    ((axis₁ π σ hσ).isClosedEmbedding.isClosed_range.preimage (nq π b).continuous).union
      (((axis₂ π σ hσ).isClosedEmbedding.isClosed_range.preimage (nq π b).continuous).inter
        (V_closed.preimage (nπ π b).continuous))⟩

private abbrev J := Scheme.IdealSheafData.vanishingIdeal (Z π σ hσ b)
private abbrev X := (J π σ hσ b).subscheme
private abbrev incl : X π σ hσ b ⟶ N π b := (J π σ hσ b).subschemeι
private abbrev f : X π σ hσ b ⟶ S.{u} := incl π σ hσ b ≫ nπ π b

private lemma incl_range : Set.range (incl π σ hσ b) = Z π σ hσ b := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]

private instance construction_proper : IsProper (f π σ hσ b) := by
  letI : IsProper (mπ π) := inferInstance
  infer_instance

private instance construction_reduced : IsReduced (X π σ hσ b) := by
  apply (IsReduced.iff_of_openCover _ (J π σ hσ b).subschemeCover.openCover).mpr
  change ∀ U : (N π b).affineOpens, IsReduced (Spec (CommRingCat.of (Γ(N π b, U.1) ⧸
    (J π σ hσ b).ideal U)))
  intro U
  apply (affine_isReduced_iff _).mpr
  change _root_.IsReduced (Γ(N π b, U.1) ⧸
    PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' Z π σ hσ b))
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)

private lemma reduced_fiber {Y : Scheme.{u}} [IsReduced Y] (g : Y ⟶ S.{u}) (s : S.{u}) :
    IsReduced (g.fiber s) := by
  letI : Flat (S.fromSpecResidueField s) := flat_over_base _
  letI : Flat (g.fiberι s) := by
    change Flat (pullback.fst g (S.fromSpecResidueField s))
    infer_instance
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  let φ := (g.fiberι s).stalkMap x
  letI : Algebra (Y.presheaf.stalk (g.fiberι s x)) ((g.fiber s).presheaf.stalk x) := φ.hom.toAlgebra
  have hflat : φ.hom.Flat := Flat.stalkMap (g.fiberι s) x
  letI : Module.Flat (Y.presheaf.stalk (g.fiberι s x)) ((g.fiber s).presheaf.stalk x) := hflat
  letI : IsLocalHom (algebraMap (Y.presheaf.stalk (g.fiberι s x)) ((g.fiber s).presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom φ.hom)
  letI : Module.FaithfullyFlat (Y.presheaf.stalk (g.fiberι s x)) ((g.fiber s).presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective φ := FaithfulSMul.algebraMap_injective _ _
  exact isReduced_of_injective (RingEquiv.ofBijective φ.hom
    ⟨hinj, (g.fiberι s).stalkMap_surjective x⟩).symm.toRingHom
    (RingEquiv.ofBijective φ.hom ⟨hinj, (g.fiberι s).stalkMap_surjective x⟩).symm.injective

private lemma construction_nonfp [Subsingleton B] (hL : ∃ x : L, x ∉ Set.range σ) :
    ¬ LocallyOfFinitePresentation (f π σ hσ b) := by
  let g := f π σ hσ b
  let i := incl π σ hσ b
  let U : Set (X π σ hσ b) :=
    (i ≫ nq π b) ⁻¹' (Set.range (axis₁ π σ hσ))ᶜ
  have hU : IsOpen U :=
    (axis₁ π σ hσ).isClosedEmbedding.isClosed_range.isOpen_compl.preimage (i ≫ nq π b).continuous
  have hUV : g '' U = V := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hz : i x ∈ (Z π σ hσ b : Set (N π b)) :=
        (incl_range π σ hσ b).le ⟨x,rfl⟩
      exact (hz.resolve_left hx).2
    · intro s hs
      obtain ⟨x, hx⟩ := hL
      obtain ⟨n, hn, hns⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := mπ π) (g := b) (axis₂ π σ hσ x) s (Subsingleton.elim _ _)
      have hZ : n ∈ (Z π σ hσ b : Set (N π b)) := Or.inr ⟨⟨x, hn.symm⟩, by change nπ π b n ∈ V; rw [hns]; exact hs⟩
      obtain ⟨z, rfl⟩ := (incl_range π σ hσ b).ge hZ
      refine ⟨z, ?_, hns⟩
      intro h
      obtain ⟨t, ht⟩ := h
      have e := congrArg (fun m ↦ pullback.snd π π m) (ht.trans hn)
      change (axis₁ π σ hσ ≫ pullback.snd π π) t =
        (axis₂ π σ hσ ≫ pullback.snd π π) x at e
      rw [axis₁_snd, axis₂_snd] at e
      exact hx ⟨π t, e⟩
  intro H
  letI : Flat g := flat_over_base _
  letI : LocallyOfFinitePresentation g := H
  exact V_not_open (hUV ▸ g.isOpenMap U hU)

private lemma construction_fibers [Nonempty B] [Subsingleton B]
    (hL : ∀ (K : Type u) [Field K] (k : Spec (CommRingCat.of K) ⟶ B),
      ConnectedSpace ↥(pullback π k) ∧ topologicalKrullDim ↥(pullback π k) = 1)
    (K : Type u) [Field K] (y : Spec (CommRingCat.of K) ⟶ S.{u}) :
    ConnectedSpace ↥(pullback (f π σ hσ b) y) ∧
      topologicalKrullDim ↥(pullback (f π σ hσ b) y) = 1 := by
  let q := nq π b
  let p := nπ π b
  let m := mπ π
  let i := incl π σ hσ b
  let a₁ := axis₁ π σ hσ
  let a₂ := axis₂ π σ hσ
  let r := bc i p y
  let h := (IsPullback.of_hasPullback p y).paste_horiz (IsPullback.of_hasPullback m b)
  let a₁' := bc a₁ m (y ≫ b) ≫ h.isoPullback.inv
  let a₂' := bc a₂ m (y ≫ b) ≫ h.isoPullback.inv
  let w := pullback.fst p y ≫ q
  have hr : Set.range r = pullback.fst p y ⁻¹' ↑(Z π σ hσ b) := by
    rw [pullback_range (bc_square i p y), incl_range]
  have haxis {a : L ⟶ M π} :
      Set.range (bc a m (y ≫ b) ≫ h.isoPullback.inv) = w ⁻¹' Set.range a := by
    let e := h.isoPullback.hom.homeomorph
    have ei : (h.isoPullback.inv : _ → _) = e.symm := by
      funext z
      apply e.injective
      rw [e.apply_symm_apply]
      change (h.isoPullback.inv ≫ h.isoPullback.hom) z = z
      rw [Iso.inv_hom_id]
      rfl
    change Set.range ((h.isoPullback.inv : _ → _) ∘ bc a m (y ≫ b)) = w ⁻¹' Set.range a
    rw [ei, Set.range_comp, e.image_symm, pullback_range (bc_square a m (y ≫ b)),
      Set.preimage_preimage]
    have ew : h.isoPullback.hom ≫ pullback.fst m (y ≫ b) = w := h.isoPullback_hom_fst
    rw [← ew]
    rfl
  have ht : Function.Surjective w := by
    rw [← Set.range_eq_univ, pullback_range h]
    have hy : Function.Surjective (y ≫ b) :=
      fun z ↦ ⟨⟨⊥, Ideal.bot_prime⟩, Subsingleton.elim _ _⟩
    rw [hy.range_eq, Set.preimage_univ]
  obtain ⟨z, h₁, h₂⟩ := axis_inter π σ hσ
  obtain ⟨t, ht⟩ := ht z
  have hi : (Set.range a₁' ∩ Set.range a₂').Nonempty :=
    ⟨t, by rw [haxis]; exact (show w t ∈ _ by rw [ht]; exact h₁), by rw [haxis]; exact (show w t ∈ _ by rw [ht]; exact h₂)⟩
  have hs : Set.range r = Set.range a₁' ∨ Set.range r = Set.range a₁' ∪ Set.range a₂' := by
    let k : Spec (CommRingCat.of K) := ⟨⊥, Ideal.bot_prime⟩
    have e (t : ↥(pullback p y)) : p (pullback.fst p y t) = y k := by
      change (pullback.fst p y ≫ p) t = y k
      rw [pullback.condition]
      letI : Subsingleton ↥(Spec (CommRingCat.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
      exact congrArg y (Subsingleton.elim (pullback.snd p y t) k)
    have er₁ : Set.range a₁' = w ⁻¹' Set.range a₁ := haxis
    have er₂ : Set.range a₂' = w ⁻¹' Set.range a₂ := haxis
    rw [hr, er₁, er₂]
    by_cases hk : y k ∈ V
    · right
      ext t
      change (w t ∈ Set.range a₁ ∨ (w t ∈ Set.range a₂ ∧ p (pullback.fst p y t) ∈ V)) ↔ _
      rw [e]
      simp [hk]
    · left
      ext t
      change (w t ∈ Set.range a₁ ∨ (w t ∈ Set.range a₂ ∧ p (pullback.fst p y t) ∈ V)) ↔ _
      rw [e]
      simp [hk]
  have hd₁ : ConnectedSpace ↥(pullback (a₁ ≫ m) (y ≫ b)) ∧
      topologicalKrullDim ↥(pullback (a₁ ≫ m) (y ≫ b)) = 1 := by
    rw [axis₁_over]
    exact hL K _
  have hd₂ : ConnectedSpace ↥(pullback (a₂ ≫ m) (y ≫ b)) ∧
      topologicalKrullDim ↥(pullback (a₂ ≫ m) (y ≫ b)) = 1 := by
    rw [axis₂_over]
    exact hL K _
  letI := hd₁.1
  letI := hd₂.1
  letI : IsClosedImmersion a₁' := IsClosedImmersion.comp _ _
  letI : IsClosedImmersion a₂' := IsClosedImmersion.comp _ _
  exact dim_conn_of_ranges r.isClosedEmbedding.isEmbedding a₁'.isClosedEmbedding a₂'.isClosedEmbedding
    hd₁.2 hd₂.2 hi hs

end Construction

private abbrev B₀ : Scheme.{u} := Spec (CommRingCat.of F.{u})

private def section₀ : B₀.{u} ⟶ line F.{u} :=
  AffineSpace.homOfVector (𝟙 B₀) (fun _ : PUnit.{u+1} ↦ 0) ≫ chart F false

private lemma section₀_over : section₀.{u} ≫ lineπ F = 𝟙 B₀ := by
  rw [section₀, Category.assoc, chart_over, AffineSpace.homOfVector_over]

private def b₀ : S.{u} ⟶ B₀.{u} :=
  Spec.map (CommRingCat.ofHom (Pi.constRingHom ℕ F.{u}))

private lemma off_section : ∃ x : line F.{u}, x ∉ Set.range section₀.{u} := by
  by_contra! H
  letI : Subsingleton B₀.{u} := inferInstanceAs (Subsingleton (PrimeSpectrum F.{u}))
  have hL (x y : line F.{u}) : x = y := by
    obtain ⟨x', rfl⟩ := H x
    obtain ⟨y', rfl⟩ := H y
    exact congrArg section₀ (Subsingleton.elim x' y')
  let U := aff B₀.{u}
  letI : Subsingleton U := ⟨fun x y ↦ (chart F false).isOpenEmbedding.injective (hL _ _)⟩
  letI : Subsingleton (TopologicalSpace.IrreducibleCloseds U) :=
    ⟨fun D E ↦ SetLike.coe_injective (by
      have h (D : TopologicalSpace.IrreducibleCloseds U) : (D : Set U) = Set.univ :=
        D.isIrreducible.nonempty.eq_univ
      rw [h D, h E])⟩
  have h : topologicalKrullDim U ≤ 0 := Order.krullDim_nonpos_of_subsingleton
  have he : topologicalKrullDim U = 1 := affine_dim F
  rw [he] at h
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) h

private abbrev finalMap := f (lineπ F.{u}) section₀ section₀_over b₀

private lemma final_fibers (K : Type u) [Field K] (y : Spec (CommRingCat.of K) ⟶ S.{u}) :
    ConnectedSpace ↥(pullback finalMap y) ∧ topologicalKrullDim ↥(pullback finalMap y) = 1 := by
  letI : Subsingleton B₀.{u} := inferInstanceAs (Subsingleton (PrimeSpectrum F.{u}))
  letI : Nonempty B₀.{u} := ⟨⟨⊥, Ideal.bot_prime⟩⟩
  exact construction_fibers (lineπ F) section₀ section₀_over b₀
    (fun K _ y ↦ ⟨line_base_connected F K y, line_base_dim F K y⟩) K y

private lemma final_nonfp : ¬ LocallyOfFinitePresentation finalMap.{u} := by
  letI : Subsingleton B₀.{u} := inferInstanceAs (Subsingleton (PrimeSpectrum F.{u}))
  exact construction_nonfp (lineπ F) section₀ section₀_over b₀ off_section

end
end OMA.Mo333132

open OMA.Mo333132

theorem OMA.solution : type_of% @OMA.S_mo_333132.main := by
  refine ⟨_, _, finalMap, flat_over_base _, inferInstance, ?_, ?_, ?_⟩
  · rw [GeometricallyConnected.eq_geometrically]
    exact geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ (final_fibers K y).1
  · intro s
    exact ⟨reduced_fiber finalMap s, (final_fibers (S.residueField s) (S.fromSpecResidueField s)).2⟩
  · exact fun H ↦ final_nonfp H.1
