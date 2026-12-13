import OMAStatements.S_mo_478835

open CategoryTheory AlgebraicGeometry OMA.S_mo_478835
open scoped nonZeroDivisors TensorProduct

universe v

noncomputable section

section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]

-- Flatness embeds the quotient into the reduced generic fiber over the prime.
private lemma etale_map_prime_isRadical [Algebra.Etale R A] (p : Ideal R) [p.IsPrime] :
    (p.map (algebraMap R A)).IsRadical := by
  let K := FractionRing (R ⧸ p)
  let φ : (R ⧸ p) ⊗[R] A →ₐ[R] K ⊗[R] A :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom R (R ⧸ p) K) (AlgHom.id R A)
  have hφ : Function.Injective φ :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A)
      (IsScalarTower.toAlgHom R (R ⧸ p) K).toLinearMap (IsFractionRing.injective (R ⧸ p) K)
  let : IsReduced (K ⊗[R] A) := Algebra.FormallyUnramified.isReduced_of_field K _
  let : IsReduced ((R ⧸ p) ⊗[R] A) := isReduced_of_injective φ hφ
  let e := Algebra.TensorProduct.lid R A
  have hmap : (p.map (algebraMap R (R ⊗[R] A))).map e.toRingEquiv.toRingHom =
      p.map (algebraMap R A) := by
    rw [Ideal.map_map]
    congr 1
    exact e.toAlgHom.comp_algebraMap
  let e' := (Algebra.TensorProduct.quotientTensorEquiv (R := R) R A R p).toRingEquiv.trans
    (Ideal.quotientEquiv _ _ e.toRingEquiv hmap.symm)
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective e'.symm e'.symm.injective

-- In the generic fiber every nonzero element of the chart is a unit.
private lemma etale_clear_denominator [IsDomain R] [IsDomain A] [Algebra.Etale R A]
    (hinj : Function.Injective (algebraMap R A)) (a : A) (ha : a ≠ 0) :
    ∃ b : A, ∃ r : R, r ≠ 0 ∧ a * b = algebraMap R A r := by
  let K := FractionRing R
  let T := K ⊗[R] A
  let : Algebra A T := Algebra.TensorProduct.rightAlgebra
  let S := Algebra.algebraMapSubmonoid A R⁰
  let : IsLocalization S T := IsLocalization.tensorRight (A := K) (S := A) R⁰
  have hS : S ≤ A⁰ := by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (by
      exact (map_ne_zero_iff (algebraMap R A) hinj).2 (mem_nonZeroDivisors_iff_ne_zero.mp hr))
  let : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hS
  let : Module.Finite K T := Algebra.FormallyUnramified.finite_of_free K T
  have hinj' := IsLocalization.injective (S := T) hS
  have hne : algebraMap A T a ≠ 0 := (map_ne_zero_iff (algebraMap A T) hinj').2 ha
  have hunit := (Algebra.IsIntegral.isIntegral (R := K) (algebraMap A T a)).isUnit hne
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨⟨b, ⟨_, r, hr, rfl⟩⟩, hb⟩ := IsLocalization.surj S (↑u⁻¹ : T)
  refine ⟨b, r, mem_nonZeroDivisors_iff_ne_zero.mp hr, hinj' ?_⟩
  rw [map_mul, ← hb, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

private lemma radical_contract_of_surjective_comap (g : A →+* B)
    (hs : Function.Surjective (PrimeSpectrum.comap g)) {I : Ideal A} (hI : I.IsRadical)
    {x : A} (hx : g x ∈ I.map g) : x ∈ I := by
  rw [← hI.radical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hP, hp⟩
  obtain ⟨Q, hQ⟩ := hs ⟨P, hp⟩
  have e : Q.asIdeal.comap g = P := congrArg PrimeSpectrum.asIdeal hQ
  have hm : I.map g ≤ Q.asIdeal := Ideal.map_le_iff_le_comap.mpr (by rw [e]; exact hP)
  rw [← e]
  exact hm hx

private lemma etale_surj_of_spectral_surj [IsDomain R] [UniqueFactorizationMonoid R]
    [IsDomain A] [Algebra.Etale R A] [IsDomain B]
    (g : A →+* B) (hg : Function.Injective g) (hRA : Function.Injective (algebraMap R A))
    (hs : Function.Surjective (PrimeSpectrum.comap g))
    (hd : ∀ x : B, ∃ a b : A, b ≠ 0 ∧ x * g b = g a) :
    Function.Surjective g := by
  have H (r : R) : r ≠ 0 →
      ∀ x : B, ∀ a : A, x * g (algebraMap R A r) = g a → ∃ y : A, g y = x := by
    induction r using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ r hr =>
      intro _ x a h
      obtain ⟨u, hu⟩ := hr.map (algebraMap R A)
      refine ⟨a * ↑u⁻¹, ?_⟩
      rw [map_mul, ← h, ← hu, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    | h₃ r p hr hp ih =>
      -- Surjectivity lets us cancel a prime factor of the denominator in the chart.
      intro _ x a h
      rw [map_mul, map_mul, mul_left_comm] at h
      let P : Ideal R := Ideal.span {p}
      have : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
      have hrad : (Ideal.span {algebraMap R A p}).IsRadical := by
        rw [← Set.image_singleton, ← Ideal.map_span]
        exact etale_map_prime_isRadical P
      have ha : a ∈ Ideal.span {algebraMap R A p} :=
        radical_contract_of_surjective_comap g hs hrad (by
          rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, ← h]
          exact ⟨x * g (algebraMap R A r), rfl⟩)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
      rw [hc, map_mul] at h
      apply ih hr x c
      refine mul_left_cancel₀ (a := g (algebraMap R A p)) ?_ h
      exact (map_ne_zero_iff g hg).2 ((map_ne_zero_iff (algebraMap R A) hRA).2 hp.ne_zero)
  intro x
  obtain ⟨a, b, hb, hx⟩ := hd x
  obtain ⟨c, r, hr, h⟩ := etale_clear_denominator hRA b hb
  apply H r hr x (a * c)
  rw [← h, map_mul, ← mul_assoc, hx, map_mul]

end

private lemma germ_at_generic_isFractionRing {X : Scheme} [IsIntegral X]
    {x : X} (hx : IsGenericPoint x Set.univ) {U : X.Opens} (hU : IsAffineOpen U) (hxU : x ∈ U) :
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
    IsFractionRing Γ(X, U) (X.presheaf.stalk x) := by
  have e := hx.eq (genericPoint_spec X)
  subst x
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  exact functionField_isFractionRing_of_isAffineOpen X U hU

-- Compare the two affine coordinate rings inside the isomorphic generic stalks.
private lemma app_birational {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    {f : X ⟶ Y} (hf : IsBirationalMorphism f) [IsAffineHom f]
    {U : Y.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    Function.Injective (f.app U).hom ∧
      ∀ c : Γ(X, f ⁻¹ᵁ U), ∃ a b : Γ(Y, U), b ≠ 0 ∧ c * f.app U b = f.app U a := by
  obtain ⟨x, hx, hy, hIso⟩ := hf
  have hxU : f x ∈ U := (hy.mem_open_set_iff U.isOpen).2 (by simpa using ‹Nonempty U›)
  let A := Γ(Y, U)
  let B := Γ(X, f ⁻¹ᵁ U)
  let K := Y.presheaf.stalk (f x)
  let L := X.presheaf.stalk x
  let g : A ⟶ B := f.app U
  let m : K ⟶ L := f.stalkMap x
  let j : A ⟶ K := Y.presheaf.germ U (f x) hxU
  let i : B ⟶ L := X.presheaf.germ (f ⁻¹ᵁ U) x hxU
  let : Algebra A K := j.hom.toAlgebra
  let : Algebra B L := i.hom.toAlgebra
  have : IsFractionRing A K := germ_at_generic_isFractionRing hy hU hxU
  have : IsFractionRing B L := germ_at_generic_isFractionRing hx (hU.preimage f) hxU
  have hj : Function.Injective j := IsFractionRing.injective A K
  have hi : Function.Injective i := IsFractionRing.injective B L
  have hm : Function.Bijective m := (ConcreteCategory.isIso_iff_bijective m).mp hIso
  have hcomm (a : A) : m (j a) = i (g a) := f.germ_stalkMap_apply U x hxU a
  constructor
  · intro a b h
    apply hj (hm.injective _)
    rw [hcomm, hcomm]
    exact congrArg i h
  · intro c
    obtain ⟨k, hk⟩ := hm.surjective (i c)
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj A⁰ k
    change k * j b = j a at hab
    refine ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp b.2, hi ?_⟩
    have e := congrArg m.hom hab
    rw [map_mul] at e
    change m k * m (j b) = m (j a) at e
    rw [hk, hcomm, hcomm] at e
    change i.hom (c * g b) = i.hom (g a)
    rw [map_mul]
    exact e

private lemma app_surjective_comap {X Y : Scheme} {f : X ⟶ Y}
    [Surjective f] [IsAffineHom f] {U : Y.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (PrimeSpectrum.comap (f.app U).hom) := by
  let V := f ⁻¹ᵁ U
  have hV := hU.preimage f
  intro p
  obtain ⟨y, rfl⟩ := hU.isoSpec.hom.surjective p
  obtain ⟨x, hx⟩ := f.surjective y.1
  have hxV : x ∈ V := by
    change f x ∈ U
    rw [hx]
    exact y.2
  refine ⟨hV.primeIdealOf ⟨x, hxV⟩, ?_⟩
  rw [f.app_eq_appLE]
  change (hV.primeIdealOf ⟨x, hxV⟩).comap (f.appLE U V le_rfl).hom = hU.primeIdealOf y
  rw [IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hxV]
  exact congrArg hU.primeIdealOf (Subtype.ext hx)

private lemma iso_of_birational_affine_surjective_smooth_target
    {K : Type v} [Field K] {X Y : Scheme.{v}} [IsIntegral X] [IsIntegral Y]
    (sY : Y ⟶ Spec (CommRingCat.of K)) [Smooth sY] (f : X ⟶ Y)
    [IsAffineHom f] [Surjective f] (hf : IsBirationalMorphism f) : IsIso f := by
  classical
  have chart (y : Y) : ∃ U : Y.Opens, y ∈ U ∧ IsIso (f ∣_ U) := by
    obtain ⟨W, hW, U, hU, hyU, hUW, hstd⟩ := Smooth.exists_isStandardSmooth sY y
    have eW : W = ⊤ := by
      refine top_unique fun z _ ↦ ?_
      rw [Subsingleton.elim z (sY y)]
      exact hUW hyU
    subst W
    have hnU : Nonempty U := ⟨⟨y, hyU⟩⟩
    have hnV : Nonempty (f ⁻¹ᵁ U) := by
      obtain ⟨x, rfl⟩ := f.surjective y
      exact ⟨⟨x, hyU⟩⟩
    let A := Γ(Y, U)
    let R := Γ(Spec (CommRingCat.of K), ⊤)
    let e : R ≃+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
    let : Field R := (e.toMulEquiv.isField (Field.toIsField K)).toField
    obtain ⟨n, j, _, hj⟩ := hstd.exists_etale_mvPolynomial
    let j' : MvPolynomial (Fin n) R →+* A := j
    let : Algebra (MvPolynomial (Fin n) R) A := j'.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin n) R) A := hj
    obtain ⟨hinj, hd⟩ := app_birational hf hU
    have hs := app_surjective_comap (f := f) hU
    have hbij : Function.Bijective (f.app U) :=
      ⟨hinj, etale_surj_of_spectral_surj (f.app U).hom hinj
        (FaithfulSMul.algebraMap_injective (MvPolynomial (Fin n) R) A) hs hd⟩
    exact ⟨U, hyU, (isIso_morphismRestrict_iff_isIso_app f hU).2
      ((ConcreteCategory.isIso_iff_bijective (f.app U)).mpr hbij)⟩
  choose U hU hIso using chart
  have hcover : iSup U = ⊤ := top_unique fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hU y⟩
  exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (f := f) U hcover).mpr hIso

theorem OMA.solution : type_of% @OMA.S_mo_478835.main := by
  intro X Y _ _ sX sY _ _ _ _ _ _ f _ hf _ _ _
  exact iso_of_birational_affine_surjective_smooth_target sY f hf
