import OMAStatements.S_mo_271362

/-!
The counterexample doubles the local split quadric along a nonprincipal
affine open. The pullback of that open under the product parametrization
is a prime divisor complement, and scaling detects its nonprincipality.
-/

namespace MO271362

variable {R : Type*} [CommRing R]

def equation (a b c d : R) : R := a * d ^ 2 - b * c ^ 2

def chartA (x y z : R) : R := y ^ 2 - x * z

def chartB (y z w : R) : R := y * w - z ^ 2

theorem chartA_image (a b c d : R) :
    chartA (a * c) (a * d) (b * c) = a * equation a b c d := by
  unfold chartA equation
  ring

theorem chartB_image (a b c d : R) :
    chartB (a * d) (b * c) (b * d) = b * equation a b c d := by
  unfold chartB equation
  ring

theorem coordinates_agree (x y z w : R) (h : x * w = y * z) :
    x * chartB y z w = z * chartA x y z ∧
      y * chartB y z w = w * chartA x y z := by
  unfold chartA chartB
  constructor
  · linear_combination y * h
  · linear_combination z * h

/-- The two principal opens cover precisely the locus where their equations
generate the unit ideal. A Bézout relation reconstructs the normalized
coordinates without choosing a chart. -/
theorem inverse_of_bezout (x y z w p q : R) (h : x * w = y * z)
    (hu : chartA x y z * p + chartB y z w * q = 1) :
    let a := chartA x y z
    let b := chartB y z w
    let c := x * p + z * q
    let d := y * p + w * q
    (a * c, a * d, b * c, b * d) = (x, y, z, w) ∧ equation a b c d = 1 := by
  dsimp only
  have ⟨hc, hd⟩ := coordinates_agree x y z w h
  have hx : chartA x y z * (x * p + z * q) = x := by
    linear_combination x * hu - q * hc
  have hy : chartA x y z * (y * p + w * q) = y := by
    linear_combination y * hu - q * hd
  have hz : chartB y z w * (x * p + z * q) = z := by
    linear_combination z * hu + p * hc
  have hw : chartB y z w * (y * p + w * q) = w := by
    linear_combination w * hu + p * hd
  refine ⟨by rw [hx, hy, hz, hw], ?_⟩
  have ha := chartA_image (chartA x y z) (chartB y z w) (x * p + z * q) (y * p + w * q)
  have hb := chartB_image (chartA x y z) (chartB y z w) (x * p + z * q) (y * p + w * q)
  rw [hx, hy, hz] at ha
  rw [hy, hz, hw] at hb
  linear_combination -p * ha - q * hb -
    (equation (chartA x y z) (chartB y z w) (x * p + z * q) (y * p + w * q) - 1) * hu

theorem chartA_inverse (x y z w t : R) (h : x * w = y * z)
    (ht : chartA x y z * t = 1) :
    let a := chartA x y z
    let b := chartB y z w
    let c := x * t
    let d := y * t
    (a * c, a * d, b * c, b * d) = (x, y, z, w) ∧ equation a b c d = 1 := by
  simpa using inverse_of_bezout x y z w t 0 h (by simpa using ht)

theorem chartB_inverse (x y z w t : R) (h : x * w = y * z)
    (ht : chartB y z w * t = 1) :
    let a := chartA x y z
    let b := chartB y z w
    let c := z * t
    let d := w * t
    (a * c, a * d, b * c, b * d) = (x, y, z, w) ∧ equation a b c d = 1 := by
  simpa using inverse_of_bezout x y z w 0 t h (by simpa using ht)

theorem recover_normalized (a b c d p q : R)
    (he : equation a b c d = 1) (hu : a * p + b * q = 1) :
    (chartA (a * c) (a * d) (b * c), chartB (a * d) (b * c) (b * d),
      a * c * p + b * c * q, a * d * p + b * d * q) = (a, b, c, d) := by
  have hc : a * c * p + b * c * q = c := by linear_combination c * hu
  have hd : a * d * p + b * d * q = d := by linear_combination d * hu
  rw [chartA_image, chartB_image, he, mul_one, mul_one, hc, hd]

section CoordinateRings

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev Coordinates := MvPolynomial (Fin 4) k

noncomputable def quadricIdeal : Ideal (Coordinates k) :=
  Ideal.span {X 0 * X 3 - X 1 * X 2}

noncomputable def normalizedIdeal : Ideal (Coordinates k) :=
  Ideal.span {equation (X 0) (X 1) (X 2) (X 3) - 1}

abbrev Quadric := Coordinates k ⧸ quadricIdeal k

abbrev Normalized := Coordinates k ⧸ normalizedIdeal k

noncomputable def normalizedCoordinate (i : Fin 4) : Normalized k :=
  Ideal.Quotient.mk _ (X i)

theorem normalized_equation :
    equation (normalizedCoordinate k 0) (normalizedCoordinate k 1)
      (normalizedCoordinate k 2) (normalizedCoordinate k 3) = 1 := by
  apply sub_eq_zero.mp
  unfold normalizedCoordinate
  change Ideal.Quotient.mk (normalizedIdeal k) (X 0) *
      Ideal.Quotient.mk (normalizedIdeal k) (X 3) ^ 2 -
      Ideal.Quotient.mk (normalizedIdeal k) (X 1) *
        Ideal.Quotient.mk (normalizedIdeal k) (X 2) ^ 2 - 1 = 0
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_sub, ← map_one
    (Ideal.Quotient.mk (normalizedIdeal k)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [equation]))

noncomputable def imageCoordinate : Fin 4 → Normalized k :=
  ![normalizedCoordinate k 0 * normalizedCoordinate k 2,
    normalizedCoordinate k 0 * normalizedCoordinate k 3,
    normalizedCoordinate k 1 * normalizedCoordinate k 2,
    normalizedCoordinate k 1 * normalizedCoordinate k 3]

noncomputable def quadricToNormalized : Quadric k →ₐ[k] Normalized k := by
  let eval : Coordinates k →ₐ[k] Normalized k := aeval (imageCoordinate k)
  refine Ideal.Quotient.liftₐ (quadricIdeal k) eval ?_
  have h : quadricIdeal k ≤ RingHom.ker (eval : Coordinates k →+* Normalized k) := by
    refine Ideal.span_le.mpr ?_
    intro r hr
    simp only [Set.mem_singleton_iff] at hr
    subst r
    change eval (X 0 * X 3 - X 1 * X 2) = 0
    simp [eval, imageCoordinate]
    ring
  exact fun r hr => h hr

noncomputable def quadricCoordinate (i : Fin 4) : Quadric k :=
  Ideal.Quotient.mk _ (X i)

@[simp] theorem quadricToNormalized_coordinate (i : Fin 4) :
    quadricToNormalized k (quadricCoordinate k i) = imageCoordinate k i := by
  exact aeval_X (imageCoordinate k) i

theorem normalized_chart_cover :
    Ideal.span ({normalizedCoordinate k 0, normalizedCoordinate k 1} : Set (Normalized k)) =
      ⊤ := by
  rw [Ideal.eq_top_iff_one]
  rw [← normalized_equation k, equation]
  exact Ideal.sub_mem _
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

/-- A normalized tuple defines a map out of the hypersurface coordinate ring. -/
noncomputable def normalizedLift {S : Type*} [CommRing S] [Algebra k S]
    (v : Fin 4 → S) (hv : equation (v 0) (v 1) (v 2) (v 3) = 1) :
    Normalized k →ₐ[k] S := by
  let eval : Coordinates k →ₐ[k] S := aeval v
  refine Ideal.Quotient.liftₐ (normalizedIdeal k) eval ?_
  have h : normalizedIdeal k ≤ RingHom.ker (eval : Coordinates k →+* S) := by
    refine Ideal.span_le.mpr ?_
    intro r hr
    simp only [Set.mem_singleton_iff] at hr
    subst r
    change eval (equation (X 0) (X 1) (X 2) (X 3) - 1) = 0
    simpa [eval, equation] using sub_eq_zero.mpr hv
  exact fun r hr => h hr

@[simp] theorem normalizedLift_coordinate {S : Type*} [CommRing S] [Algebra k S]
    (v : Fin 4 → S) (hv : equation (v 0) (v 1) (v 2) (v 3) = 1) (i : Fin 4) :
    normalizedLift k v hv (normalizedCoordinate k i) = v i :=
  aeval_X v i

theorem quadric_equation :
    quadricCoordinate k 0 * quadricCoordinate k 3 =
      quadricCoordinate k 1 * quadricCoordinate k 2 := by
  apply sub_eq_zero.mp
  unfold quadricCoordinate
  rw [← map_mul, ← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- A map from the quadric lifts through the normalized hypersurface whenever
the two chart elements generate the unit ideal in the target. -/
theorem exists_normalized_factor {S : Type*} [CommRing S] [Algebra k S]
    (φ : Quadric k →ₐ[k] S) (p q : S)
    (hu : chartA (φ (quadricCoordinate k 0)) (φ (quadricCoordinate k 1))
        (φ (quadricCoordinate k 2)) * p +
      chartB (φ (quadricCoordinate k 1)) (φ (quadricCoordinate k 2))
        (φ (quadricCoordinate k 3)) * q = 1) :
    ∃ ψ : Normalized k →ₐ[k] S, ψ.comp (quadricToNormalized k) = φ := by
  let x := φ (quadricCoordinate k 0)
  let y := φ (quadricCoordinate k 1)
  let z := φ (quadricCoordinate k 2)
  let w := φ (quadricCoordinate k 3)
  have he : x * w = y * z := by
    simpa [x, y, z, w] using congrArg φ (quadric_equation k)
  obtain ⟨hcoords, heq⟩ := inverse_of_bezout x y z w p q he hu
  let v : Fin 4 → S := ![chartA x y z, chartB y z w, x * p + z * q, y * p + w * q]
  have hv : equation (v 0) (v 1) (v 2) (v 3) = 1 := heq
  let ψ := normalizedLift k v hv
  refine ⟨ψ, ?_⟩
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change ψ (quadricToNormalized k (quadricCoordinate k i)) = φ (quadricCoordinate k i)
  rw [quadricToNormalized_coordinate]
  simp only [Prod.mk.injEq] at hcoords
  fin_cases i <;>
    simp [ψ, imageCoordinate, v] <;>
    first | exact hcoords.1 | exact hcoords.2.1 | exact hcoords.2.2.1 | exact hcoords.2.2.2

theorem normalized_factor_unique {S : Type*} [CommRing S] [Algebra k S]
    (ψ χ : Normalized k →ₐ[k] S)
    (h : ψ.comp (quadricToNormalized k) = χ.comp (quadricToNormalized k)) :
    ψ = χ := by
  let a := normalizedCoordinate k 0
  let b := normalizedCoordinate k 1
  let c := normalizedCoordinate k 2
  let d := normalizedCoordinate k 3
  have he := normalized_equation k
  have himage (i : Fin 4) : ψ (imageCoordinate k i) = χ (imageCoordinate k i) := by
    simpa using congrArg (fun f : Quadric k →ₐ[k] S => f (quadricCoordinate k i)) h
  have hx : ψ a * ψ c = χ a * χ c := by simpa [imageCoordinate, a, c] using himage 0
  have hy : ψ a * ψ d = χ a * χ d := by simpa [imageCoordinate, a, d] using himage 1
  have hz : ψ b * ψ c = χ b * χ c := by simpa [imageCoordinate, b, c] using himage 2
  have hw : ψ b * ψ d = χ b * χ d := by simpa [imageCoordinate, b, d] using himage 3
  have ha₀ : chartA (a * c) (a * d) (b * c) = a := by
    rw [chartA_image, show equation a b c d = 1 from he, mul_one]
  have hb₀ : chartB (a * d) (b * c) (b * d) = b := by
    rw [chartB_image, show equation a b c d = 1 from he, mul_one]
  have ha : ψ a = χ a := by
    calc
      ψ a = ψ (chartA (a * c) (a * d) (b * c)) := congrArg ψ ha₀.symm
      _ = χ (chartA (a * c) (a * d) (b * c)) := by
        simp only [chartA, map_sub, map_pow, map_mul, hx, hy, hz]
      _ = χ a := congrArg χ ha₀
  have hb : ψ b = χ b := by
    calc
      ψ b = ψ (chartB (a * d) (b * c) (b * d)) := congrArg ψ hb₀.symm
      _ = χ (chartB (a * d) (b * c) (b * d)) := by
        simp only [chartB, map_sub, map_pow, map_mul, hy, hz, hw]
      _ = χ b := congrArg χ hb₀
  have hu : ψ a * (ψ d)^2 - ψ b * (ψ c)^2 = 1 := by
    simpa only [equation, map_sub, map_mul, map_pow, map_one] using
      congrArg ψ (show equation a b c d = 1 from he)
  rw [← ha] at hx hy
  rw [← hb] at hz hw
  have hc : ψ c = χ c := by
    linear_combination (ψ d)^2 * hx - (ψ c)^2 * hz - (ψ c - χ c) * hu
  have hd : ψ d = χ d := by
    linear_combination (ψ d)^2 * hy - (ψ c)^2 * hw - (ψ d - χ d) * hu
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change ψ (normalizedCoordinate k i) = χ (normalizedCoordinate k i)
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

noncomputable def quadricChartA : Quadric k :=
  chartA (quadricCoordinate k 0) (quadricCoordinate k 1) (quadricCoordinate k 2)

noncomputable def quadricChartB : Quadric k :=
  chartB (quadricCoordinate k 1) (quadricCoordinate k 2) (quadricCoordinate k 3)

@[simp] theorem quadricToNormalized_chartA :
    quadricToNormalized k (quadricChartA k) = normalizedCoordinate k 0 := by
  simp [quadricChartA, chartA, imageCoordinate]
  exact (chartA_image _ _ _ _).trans (by rw [normalized_equation, mul_one])

@[simp] theorem quadricToNormalized_chartB :
    quadricToNormalized k (quadricChartB k) = normalizedCoordinate k 1 := by
  simp [quadricChartB, chartB, imageCoordinate]
  exact (chartB_image _ _ _ _).trans (by rw [normalized_equation, mul_one])

theorem factor_on_chartA :
    ∃ ψ : Normalized k →ₐ[k] Localization.Away (quadricChartA k),
      ψ.comp (quadricToNormalized k) = IsScalarTower.toAlgHom k (Quadric k) _ := by
  let S := Localization.Away (quadricChartA k)
  let φ : Quadric k →ₐ[k] S := IsScalarTower.toAlgHom k (Quadric k) S
  have hu : IsUnit (algebraMap (Quadric k) S (quadricChartA k)) :=
    IsLocalization.Away.algebraMap_isUnit (quadricChartA k)
  obtain ⟨p, hp⟩ := isUnit_iff_exists_inv.mp hu
  apply exists_normalized_factor k φ p 0
  have hφ : φ (quadricChartA k) * p = 1 := hp
  simpa [quadricChartA, chartA] using hφ

theorem factor_on_chartB :
    ∃ ψ : Normalized k →ₐ[k] Localization.Away (quadricChartB k),
      ψ.comp (quadricToNormalized k) = IsScalarTower.toAlgHom k (Quadric k) _ := by
  let S := Localization.Away (quadricChartB k)
  let φ : Quadric k →ₐ[k] S := IsScalarTower.toAlgHom k (Quadric k) S
  have hu : IsUnit (algebraMap (Quadric k) S (quadricChartB k)) :=
    IsLocalization.Away.algebraMap_isUnit (quadricChartB k)
  obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp hu
  apply exists_normalized_factor k φ 0 q
  have hφ : φ (quadricChartB k) * q = 1 := hq
  simpa [quadricChartB, chartB] using hφ

/-- A factor map back to the quadric localization identifies the two
localizations, and the isomorphism extends the original quadric map. -/
theorem localized_equiv (r : Quadric k)
    (ψ : Normalized k →ₐ[k] Localization.Away r)
    (hψ : ψ.comp (quadricToNormalized k) =
      IsScalarTower.toAlgHom k (Quadric k) (Localization.Away r)) :
    ∃ e : Localization.Away r ≃+* Localization.Away (quadricToNormalized k r),
      e.toRingHom.comp (algebraMap (Quadric k) (Localization.Away r)) =
        (algebraMap (Normalized k) (Localization.Away (quadricToNormalized k r))).comp
          (quadricToNormalized k).toRingHom := by
  let S := Localization.Away r
  let T := Localization.Away (quadricToNormalized k r)
  let F : Quadric k →ₐ[k] T :=
    (IsScalarTower.toAlgHom k (Normalized k) T).comp (quadricToNormalized k)
  have hF : IsUnit (F r) :=
    IsLocalization.Away.algebraMap_isUnit (quadricToNormalized k r)
  let f : S →ₐ[k] T := IsLocalization.Away.liftAlgHom r hF
  have hψr : ψ (quadricToNormalized k r) = algebraMap (Quadric k) S r :=
    congrArg (fun m : Quadric k →ₐ[k] S => m r) hψ
  have hg : IsUnit (ψ (quadricToNormalized k r)) :=
    hψr ▸ IsLocalization.Away.algebraMap_isUnit r
  let g : T →ₐ[k] S := IsLocalization.Away.liftAlgHom (quadricToNormalized k r) hg
  have hf_apply (x : Quadric k) : f (algebraMap (Quadric k) S x) = F x := by
    exact IsLocalization.Away.lift_eq r hF x
  have hg_apply (x : Normalized k) : g (algebraMap (Normalized k) T x) = ψ x := by
    exact IsLocalization.Away.lift_eq (quadricToNormalized k r) hg x
  have hleft : g.toRingHom.comp f.toRingHom = RingHom.id S := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    apply RingHom.ext
    intro x
    change g (f (algebraMap (Quadric k) S x)) = algebraMap (Quadric k) S x
    rw [hf_apply]
    change g (algebraMap (Normalized k) T (quadricToNormalized k x)) = _
    rw [hg_apply]
    exact congrArg (fun m : Quadric k →ₐ[k] S => m x) hψ
  have hfactor : f.comp ψ = IsScalarTower.toAlgHom k (Normalized k) T := by
    apply normalized_factor_unique
    apply AlgHom.ext
    intro x
    change f (ψ (quadricToNormalized k x)) = F x
    rw [show ψ (quadricToNormalized k x) = algebraMap (Quadric k) S x from
      congrArg (fun m : Quadric k →ₐ[k] S => m x) hψ, hf_apply]
  have hright : f.toRingHom.comp g.toRingHom = RingHom.id T := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (quadricToNormalized k r))
    apply RingHom.ext
    intro x
    change f (g (algebraMap (Normalized k) T x)) = algebraMap (Normalized k) T x
    rw [hg_apply]
    exact congrArg (fun m : Normalized k →ₐ[k] T => m x) hfactor
  refine ⟨RingEquiv.ofRingHom f.toRingHom g.toRingHom hright hleft, ?_⟩
  apply RingHom.ext
  intro x
  exact hf_apply x

open AlgebraicGeometry CategoryTheory in
theorem restriction_isIso (r : Quadric k)
    (ψ : Normalized k →ₐ[k] Localization.Away r)
    (hψ : ψ.comp (quadricToNormalized k) =
      IsScalarTower.toAlgHom k (Quadric k) (Localization.Away r)) :
    IsIso (Spec.map (CommRingCat.ofHom (quadricToNormalized k).toRingHom) ∣_
      (PrimeSpectrum.basicOpen r)) := by
  let f := (quadricToNormalized k).toRingHom
  obtain ⟨e, he⟩ := localized_equiv k r ψ hψ
  have he' : e.toRingHom = Localization.awayMap f r := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    rw [he]
    apply RingHom.ext
    intro x
    simp [f, Localization.awayMap, IsLocalization.Away.map]
  let g : CommRingCat.of (Localization.Away r) ⟶ CommRingCat.of (Localization.Away (f r)) :=
    CommRingCat.ofHom (Localization.awayMap f r)
  have : IsIso g := by
    apply (ConcreteCategory.isIso_iff_bijective g).mpr
    change Function.Bijective (Localization.awayMap f r)
    rw [← he']
    exact e.bijective
  rw [Arrow.isIso_iff_isIso_of_isIso
    (SpecMapRestrictBasicOpenIso (CommRingCat.ofHom f) r).hom]
  change IsIso (Spec.map g)
  infer_instance

open AlgebraicGeometry CategoryTheory in
private theorem affineOpen_of_restrict_isIso {X Y : Scheme} [IsAffine X]
    (f : X ⟶ Y) {ι : Type*} (U : ι → Y.Opens)
    (hcharts : ∀ i, IsIso (f ∣_ U i)) (hcover : (⨆ i, f ⁻¹ᵁ U i) = ⊤) :
    IsAffineOpen (⨆ i, U i) := by
  have hsub : Set.range f ⊆ (⨆ i, U i : Y.Opens) := by
    rintro _ ⟨x, rfl⟩
    change x ∈ f ⁻¹ᵁ (⨆ i, U i)
    rw [f.preimage_iSup, hcover]
    trivial
  have hopen : IsOpenImmersion f := by
    apply IsZariskiLocalAtTarget.of_range_subset_iSup U hsub
    intro i
    have := hcharts i
    infer_instance
  have hrange : f.opensRange = ⨆ i, U i := by
    apply le_antisymm
    · exact hsub
    apply iSup_le
    intro i
    have hi := hcharts i
    rw [← Scheme.Opens.opensRange_ι (U i),
      ← Scheme.Hom.opensRange_comp_of_isIso (f ∣_ U i)]
    change Set.range (f ∣_ U i ≫ (U i).ι) ⊆ Set.range f
    rw [morphismRestrict_ι]
    rintro _ ⟨x, rfl⟩
    exact ⟨(f ⁻¹ᵁ U i).ι x, rfl⟩
  rw [← hrange]
  exact isAffineOpen_opensRange f

open AlgebraicGeometry CategoryTheory in
theorem overlap_isAffine :
    IsAffineOpen (PrimeSpectrum.basicOpen (quadricChartB k) ⊔
      PrimeSpectrum.basicOpen (quadricChartA k) :
      (Spec (CommRingCat.of (Quadric k))).Opens) := by
  let f := Spec.map (CommRingCat.ofHom (quadricToNormalized k).toRingHom)
  let r (i : Bool) : Quadric k := if i then quadricChartB k else quadricChartA k
  let U (i : Bool) : (Spec (CommRingCat.of (Quadric k))).Opens := PrimeSpectrum.basicOpen (r i)
  have hcharts (i : Bool) : IsIso (f ∣_ U i) := by
    cases i
    · obtain ⟨ψ, hψ⟩ := factor_on_chartA k
      exact restriction_isIso k _ ψ hψ
    · obtain ⟨ψ, hψ⟩ := factor_on_chartB k
      exact restriction_isIso k _ ψ hψ
  have hcover : (⨆ i, f ⁻¹ᵁ U i) = ⊤ := by
    simp only [U]
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr
    convert normalized_chart_cover k using 1
    ext x
    simp [r]
  have ha := affineOpen_of_restrict_isIso f U hcharts hcover
  rw [iSup_bool_eq] at ha
  simpa [U, r] using ha

end CoordinateRings

end MO271362

namespace MO271362

/-- A fixed element cannot define the same vanishing locus as a prime
whose scaling factor has infinite multiplicative order at a fixed point. -/
theorem not_same_radical_of_scaling {R K : Type*}
    [CommRing R] [IsDomain R] [Field K]
    (σ : R →+* R) (atOrigin : R →+* K) (f g c : R)
    (hf : Prime f) (hσf : σ f = c * f) (hσg : σ g = g)
    (hOrigin : ∀ a, atOrigin (σ a) = atOrigin a)
    (hc : ∀ n : ℕ, n ≠ 0 → atOrigin c ^ n ≠ 1) :
    ¬ ((Ideal.span {f}).radical = (Ideal.span {g}).radical) := by
  intro h
  have hdf : ∃ n : ℕ, g ∣ f ^ n := by
    have hm : f ∈ (Ideal.span {g}).radical :=
      h ▸ Ideal.le_radical (Ideal.subset_span (by simp))
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hm
    exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
  have hdg : f ∣ g := by
    have hm : g ∈ (Ideal.span {f}).radical :=
      h.symm ▸ Ideal.le_radical (Ideal.subset_span (by simp))
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hm
    exact hf.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hn)
  obtain ⟨n, hn⟩ := hdf
  obtain ⟨m, _, hm⟩ := (dvd_prime_pow hf n).mp hn
  obtain ⟨u, hu⟩ := hm.symm
  have hm0 : m ≠ 0 := by
    intro hm0
    subst m
    have hunit : IsUnit g := (associated_one_iff_isUnit.mp (by simpa using hm))
    exact hf.not_isUnit (isUnit_of_dvd_unit hdg hunit)
  have he : f ^ m * (c ^ m * σ (u : R)) = f ^ m * (u : R) := by
    have hmapped := congrArg σ hu
    rw [map_mul, map_pow, hσf, hσg, ← hu, mul_pow] at hmapped
    linear_combination hmapped
  have he' := mul_left_cancel₀ (pow_ne_zero m hf.ne_zero) he
  have hk := congrArg atOrigin he'
  rw [map_mul, map_pow, hOrigin] at hk
  have hu0 : atOrigin (u : R) ≠ 0 := (u.isUnit.map atOrigin).ne_zero
  apply hc m hm0
  exact mul_right_cancel₀ hu0 (by simpa only [one_mul] using hk)

section QuadricScaling

open MvPolynomial

universe v

abbrev LiftRat := ULift.{v} ℚ

abbrev Ambient := MvPolynomial (Fin 4) LiftRat

noncomputable def scale : Ambient →ₐ[LiftRat] Ambient :=
  aeval ![C 2 * X 0, C 2 * X 1, C (2⁻¹ : LiftRat) * X 2, C (2⁻¹ : LiftRat) * X 3]

noncomputable def origin : Ambient →ₐ[LiftRat] LiftRat := aeval (fun _ => 0)

noncomputable def divisorEquation : Ambient :=
  X 0 * X 3 ^ 2 - X 1 * X 2 ^ 2

theorem origin_scale : origin.comp scale = origin := by
  apply algHom_ext
  intro i
  fin_cases i <;> simp [origin, scale]

theorem scale_divisorEquation :
    scale divisorEquation = C (2⁻¹ : LiftRat) * divisorEquation := by
  have h : (C 2 : Ambient) * C (2⁻¹ : LiftRat) ^ 2 = C (2⁻¹ : LiftRat) := by
    rw [← map_pow, ← map_mul]
    congr 1
    apply ULift.ringEquiv.injective
    change (2 : ℚ) * (2⁻¹ : ℚ) ^ 2 = 2⁻¹
    norm_num
  simp [scale, divisorEquation]
  linear_combination ((X 0 : Ambient) * X 3 ^ 2 - X 1 * X 2 ^ 2) * h

theorem scale_quadric_coordinates (i : Fin 4) (j : Fin 4)
    (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    scale (X i * X j) = X i * X j := by
  have h : (C 2 : Ambient) * C (2⁻¹ : LiftRat) = 1 := by
    rw [← map_mul, ← map_one C]
    congr 1
    apply ULift.ringEquiv.injective
    change (2 : ℚ) * (2⁻¹ : ℚ) = 1
    norm_num
  have hi' : scale (X i) = C 2 * X i := by
    rcases hi with rfl | rfl <;> simp [scale]
  have hj' : scale (X j) = C (2⁻¹ : LiftRat) * X j := by
    rcases hj with rfl | rfl <;> simp [scale]
  rw [map_mul, hi', hj']
  calc
    _ = (C 2 * C (2⁻¹ : LiftRat)) * (X i * X j) := by ring
    _ = _ := by rw [h, one_mul]

noncomputable def originIdeal : Ideal Ambient := RingHom.ker origin.toRingHom

instance originIdeal_isPrime : originIdeal.IsPrime := RingHom.ker_isPrime _

abbrev AmbientLocal := Localization.AtPrime originIdeal

noncomputable def localOrigin : AmbientLocal →+* LiftRat :=
  IsLocalization.lift (M := originIdeal.primeCompl)
    (g := origin.toRingHom) fun s => isUnit_iff_ne_zero.mpr s.property

@[simp] theorem localOrigin_algebraMap (a : Ambient) :
    localOrigin (algebraMap Ambient AmbientLocal a) = origin a :=
  IsLocalization.lift_eq _ a

noncomputable def localScale : AmbientLocal →+* AmbientLocal :=
  IsLocalization.lift (M := originIdeal.primeCompl)
    (g := (algebraMap Ambient AmbientLocal).comp scale.toRingHom) fun s => by
      have hs : scale s.val ∈ originIdeal.primeCompl := by
        change origin (scale s.val) ≠ 0
        rw [show origin (scale s.val) = origin s.val from congrArg
          (fun φ : Ambient →ₐ[LiftRat] LiftRat => φ s.val) origin_scale]
        exact s.property
      exact IsLocalization.map_units AmbientLocal ⟨scale s.val, hs⟩

@[simp] theorem localScale_algebraMap (a : Ambient) :
    localScale (algebraMap Ambient AmbientLocal a) =
      algebraMap Ambient AmbientLocal (scale a) :=
  IsLocalization.lift_eq _ a

theorem localOrigin_localScale : localOrigin.comp localScale = localOrigin := by
  apply IsLocalization.ringHom_ext originIdeal.primeCompl
  apply RingHom.ext
  intro a
  change localOrigin (localScale (algebraMap Ambient AmbientLocal a)) =
    localOrigin (algebraMap Ambient AmbientLocal a)
  rw [localScale_algebraMap, localOrigin_algebraMap, localOrigin_algebraMap]
  exact congrArg (fun φ : Ambient →ₐ[LiftRat] LiftRat => φ a) origin_scale

theorem localScale_divisorEquation :
    localScale (algebraMap Ambient AmbientLocal divisorEquation) =
      algebraMap Ambient AmbientLocal (C (2⁻¹ : LiftRat)) *
        algebraMap Ambient AmbientLocal divisorEquation := by
  rw [localScale_algebraMap, scale_divisorEquation, map_mul]

theorem divisorEquation_prime : Prime divisorEquation := by
  let R := MvPolynomial (Fin 3) LiftRat
  have hX0 : Irreducible (X 0 : R) := by
    apply (MulEquiv.irreducible_iff (finSuccEquiv LiftRat 2)).mp
    rw [finSuccEquiv_X_zero]
    exact Polynomial.irreducible_X
  have hX2 : Irreducible (X 2 : R) := by
    apply (MulEquiv.irreducible_iff (renameEquiv LiftRat (Equiv.swap (2 : Fin 3) 0))).mp
    simpa using hX0
  have hrel : IsRelPrime (X 2 : R) (-(X 0 * X 1 ^ 2)) := by
    apply hX2.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, hq⟩
    let eval : R →ₐ[LiftRat] LiftRat := aeval ![1, 1, 0]
    have h := congrArg eval hq
    have h0 : eval (X 0) = 1 := aeval_X (![1, 1, 0] : Fin 3 → LiftRat) 0
    have h1 : eval (X 1) = 1 := aeval_X (![1, 1, 0] : Fin 3 → LiftRat) 1
    have h2 : eval (X 2) = 0 := aeval_X (![1, 1, 0] : Fin 3 → LiftRat) 2
    rw [map_neg, map_mul, map_pow, h0, h1, map_mul, h2] at h
    norm_num at h
  have : UniqueFactorizationMonoid LiftRat :=
    (ULift.ringEquiv : LiftRat ≃+* ℚ).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : UniqueFactorizationMonoid R := MvPolynomial.uniqueFactorizationMonoid (Fin 3)
  have : DecompositionMonoid R := UniqueFactorizationMonoid.instDecompositionMonoid
  have hrel₂ : IsRelPrime ((X 2 : R) ^ 2) (-(X 0 * X 1 ^ 2)) := hrel.pow_left
  have hp : Irreducible (Polynomial.C ((X 2 : R) ^ 2) * Polynomial.X +
      Polynomial.C (-(X 0 * X 1 ^ 2))) :=
    Polynomial.irreducible_C_mul_X_add_C (pow_ne_zero _ (X_ne_zero 2)) hrel₂
  apply Irreducible.prime
  apply (MulEquiv.irreducible_iff (finSuccEquiv LiftRat 3)).mp
  change Irreducible (finSuccEquiv LiftRat 3
    (X 0 * X (2 : Fin 3).succ ^ 2 - X (0 : Fin 3).succ * X (1 : Fin 3).succ ^ 2))
  simp only [map_sub, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  simpa only [map_neg, map_mul, map_pow, sub_eq_add_neg, mul_comm Polynomial.X] using hp

theorem local_divisorEquation_prime :
    Prime (algebraMap Ambient AmbientLocal divisorEquation) := by
  have hD : (Ideal.span {divisorEquation}).IsPrime :=
    (Ideal.span_singleton_prime divisorEquation_prime.ne_zero).mpr divisorEquation_prime
  have hle : Ideal.span {divisorEquation} ≤ originIdeal := by
    apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_singleton_iff] at ha
    subst a
    change origin divisorEquation = 0
    simp [origin, divisorEquation]
  have hdis : Disjoint (originIdeal.primeCompl : Set Ambient)
      (Ideal.span {divisorEquation} : Set Ambient) :=
    Set.disjoint_left.mpr fun _ ha hb => ha (hle hb)
  have hp := IsLocalization.isPrime_of_isPrime_disjoint originIdeal.primeCompl
    AmbientLocal (Ideal.span {divisorEquation}) hD hdis
  rw [Ideal.map_span, Set.image_singleton] at hp
  apply (Ideal.span_singleton_prime ?_).mp hp
  intro hz
  apply divisorEquation_prime.ne_zero
  apply IsLocalization.injective AmbientLocal originIdeal.primeCompl_le_nonZeroDivisors
  simpa using hz

theorem local_fixed_not_same_radical
    (g : AmbientLocal) (hg : localScale g = g) :
    ¬ ((Ideal.span {algebraMap Ambient AmbientLocal divisorEquation}).radical =
      (Ideal.span {g}).radical) := by
  apply not_same_radical_of_scaling localScale localOrigin
    (algebraMap Ambient AmbientLocal divisorEquation) g
    (algebraMap Ambient AmbientLocal (C (2⁻¹ : LiftRat))) local_divisorEquation_prime localScale_divisorEquation hg
  · intro a
    exact RingHom.congr_fun localOrigin_localScale a
  · intro n hn
    rw [localOrigin_algebraMap, show origin (C (2⁻¹ : LiftRat)) = (2⁻¹ : LiftRat) by simp [origin]]
    intro h
    have he := congrArg (fun x : LiftRat => x.down) h
    change (2⁻¹ : ℚ) ^ n = 1 at he
    exact (ne_of_lt (pow_lt_one₀ (by norm_num) (by norm_num) hn)) he

end QuadricScaling

end MO271362

namespace MO271362

open MvPolynomial

/-- The quadric parametrization by the four products of two pairs of variables. -/
noncomputable def quadricToAmbient : Quadric LiftRat →ₐ[LiftRat] Ambient := by
  let eval : Coordinates LiftRat →ₐ[LiftRat] Ambient :=
    aeval ![X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3]
  refine Ideal.Quotient.liftₐ (quadricIdeal LiftRat) eval ?_
  have h : quadricIdeal LiftRat ≤ RingHom.ker (eval : Coordinates LiftRat →+* Ambient) := by
    refine Ideal.span_le.mpr ?_
    intro r hr
    simp only [Set.mem_singleton_iff] at hr
    subst r
    change eval (X 0 * X 3 - X 1 * X 2) = 0
    simp [eval]
    ring
  exact fun r hr => h hr

@[simp] theorem quadricToAmbient_coordinate (i : Fin 4) :
    quadricToAmbient (quadricCoordinate LiftRat i) =
      (![X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3] : Fin 4 → Ambient) i :=
  aeval_X _ i

theorem scale_quadricToAmbient : scale.comp quadricToAmbient = quadricToAmbient := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change scale (quadricToAmbient (quadricCoordinate LiftRat i)) =
    quadricToAmbient (quadricCoordinate LiftRat i)
  rw [quadricToAmbient_coordinate]
  fin_cases i <;> apply scale_quadric_coordinates <;> decide

theorem quadricChartA_ambient :
    quadricToAmbient (quadricChartA LiftRat) = X 0 * divisorEquation := by
  simp [quadricChartA, chartA]
  exact chartA_image (X 0) (X 1) (X 2) (X 3)

theorem quadricChartB_ambient :
    quadricToAmbient (quadricChartB LiftRat) = X 1 * divisorEquation := by
  simp [quadricChartB, chartB]
  exact chartB_image (X 0) (X 1) (X 2) (X 3)

/-- The pullbacks of the two quadric chart equations cut out precisely
the complement of the divisor, in any target ring. -/
theorem chart_products_basicOpen {R : Type*} [CommRing R] (a b c d f : R)
    (hf : f = a * d ^ 2 - b * c ^ 2) :
    PrimeSpectrum.basicOpen (a * f) ⊔ PrimeSpectrum.basicOpen (b * f) =
      PrimeSpectrum.basicOpen f := by
  apply SetLike.ext
  intro p
  simp only [TopologicalSpace.Opens.mem_sup, PrimeSpectrum.mem_basicOpen,
    p.isPrime.mul_mem_iff_mem_or_mem, not_or]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro hn
    by_cases ha : a ∈ p.asIdeal
    · right
      refine ⟨?_, hn⟩
      intro hb
      exact hn (hf.symm ▸ p.asIdeal.sub_mem (p.asIdeal.mul_mem_right _ ha)
        (p.asIdeal.mul_mem_right _ hb))
    · exact Or.inl ⟨ha, hn⟩

instance quadricIdeal_isPrime : (quadricIdeal LiftRat).IsPrime := by
  let R := MvPolynomial (Fin 3) LiftRat
  have hX0 : Irreducible (X 0 : R) := by
    apply (MulEquiv.irreducible_iff (finSuccEquiv LiftRat 2)).mp
    rw [finSuccEquiv_X_zero]
    exact Polynomial.irreducible_X
  have hX2 : Irreducible (X 2 : R) := by
    apply (MulEquiv.irreducible_iff (renameEquiv LiftRat (Equiv.swap (2 : Fin 3) 0))).mp
    simpa using hX0
  have hrel : IsRelPrime (X 2 : R) (-(X 0 * X 1)) := by
    apply hX2.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, hq⟩
    let eval : R →ₐ[LiftRat] LiftRat := aeval ![1, 1, 0]
    have h := congrArg eval hq
    have h0 : eval (X 0) = 1 := aeval_X (![1, 1, 0] : Fin 3 → LiftRat) 0
    have h1 : eval (X 1) = 1 := aeval_X (![1, 1, 0] : Fin 3 → LiftRat) 1
    have h2 : eval (X 2) = 0 := aeval_X (![1, 1, 0] : Fin 3 → LiftRat) 2
    rw [map_neg, map_mul, h0, h1, map_mul, h2] at h
    norm_num at h
  have hp : Irreducible (Polynomial.C (X 2 : R) * Polynomial.X +
      Polynomial.C (-(X 0 * X 1))) :=
    Polynomial.irreducible_C_mul_X_add_C (X_ne_zero 2) hrel
  have hq : Irreducible (X 0 * X 3 - X 1 * X 2 : Coordinates LiftRat) := by
    apply (MulEquiv.irreducible_iff (finSuccEquiv LiftRat 3)).mp
    change Irreducible (finSuccEquiv LiftRat 3
      (X 0 * X (2 : Fin 3).succ - X (0 : Fin 3).succ * X (1 : Fin 3).succ))
    simp only [map_sub, map_mul, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    simpa only [map_neg, map_mul, sub_eq_add_neg, mul_comm Polynomial.X] using hp
  exact (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime

noncomputable def quadricOrigin : Quadric LiftRat →+* LiftRat :=
  origin.toRingHom.comp quadricToAmbient.toRingHom

noncomputable def vertexIdeal : Ideal (Quadric LiftRat) := RingHom.ker quadricOrigin

instance vertexIdeal_isPrime : vertexIdeal.IsPrime := RingHom.ker_isPrime _

abbrev QuadricLocal := Localization.AtPrime vertexIdeal

noncomputable def localQuadricToAmbient : QuadricLocal →+* AmbientLocal :=
  IsLocalization.lift (M := vertexIdeal.primeCompl)
    (g := (algebraMap Ambient AmbientLocal).comp quadricToAmbient.toRingHom) fun s => by
      have hs : quadricToAmbient s.val ∈ originIdeal.primeCompl := s.property
      exact IsLocalization.map_units AmbientLocal ⟨_, hs⟩

@[simp] theorem localQuadricToAmbient_algebraMap (a : Quadric LiftRat) :
    localQuadricToAmbient (algebraMap (Quadric LiftRat) QuadricLocal a) =
      algebraMap Ambient AmbientLocal (quadricToAmbient a) :=
  IsLocalization.lift_eq _ a

theorem localScale_quadricToAmbient :
    localScale.comp localQuadricToAmbient = localQuadricToAmbient := by
  apply IsLocalization.ringHom_ext vertexIdeal.primeCompl
  apply RingHom.ext
  intro a
  change localScale (localQuadricToAmbient (algebraMap (Quadric LiftRat) QuadricLocal a)) =
    localQuadricToAmbient (algebraMap (Quadric LiftRat) QuadricLocal a)
  rw [localQuadricToAmbient_algebraMap, localScale_algebraMap]
  exact congrArg (algebraMap Ambient AmbientLocal)
    (congrArg (fun φ : Quadric LiftRat →ₐ[LiftRat] Ambient => φ a) scale_quadricToAmbient)

open AlgebraicGeometry

noncomputable def localOverlap : (Spec (CommRingCat.of QuadricLocal)).Opens :=
  PrimeSpectrum.basicOpen (algebraMap (Quadric LiftRat) QuadricLocal (quadricChartB LiftRat)) ⊔
    PrimeSpectrum.basicOpen (algebraMap (Quadric LiftRat) QuadricLocal (quadricChartA LiftRat))

theorem localOverlap_isAffine : IsAffineOpen localOverlap := by
  let f := Spec.map (CommRingCat.ofHom (R := Quadric LiftRat) (S := QuadricLocal)
    (algebraMap (Quadric LiftRat) QuadricLocal))
  have h := (overlap_isAffine LiftRat).preimage f
  let A : (Spec (CommRingCat.of (Quadric LiftRat))).Opens := PrimeSpectrum.basicOpen (quadricChartA LiftRat)
  let B : (Spec (CommRingCat.of (Quadric LiftRat))).Opens := PrimeSpectrum.basicOpen (quadricChartB LiftRat)
  change IsAffineOpen (f ⁻¹ᵁ (B ⊔ A)) at h
  rw [Scheme.Hom.preimage_sup] at h
  exact h

theorem preimage_localOverlap :
    Spec.map (CommRingCat.ofHom (R := QuadricLocal) (S := AmbientLocal) localQuadricToAmbient) ⁻¹ᵁ localOverlap =
      PrimeSpectrum.basicOpen (algebraMap Ambient AmbientLocal divisorEquation) := by
  let f := Spec.map (CommRingCat.ofHom (R := QuadricLocal) (S := AmbientLocal) localQuadricToAmbient)
  let A : (Spec (CommRingCat.of QuadricLocal)).Opens :=
    PrimeSpectrum.basicOpen (algebraMap (Quadric LiftRat) QuadricLocal (quadricChartA LiftRat))
  let B : (Spec (CommRingCat.of QuadricLocal)).Opens :=
    PrimeSpectrum.basicOpen (algebraMap (Quadric LiftRat) QuadricLocal (quadricChartB LiftRat))
  change f ⁻¹ᵁ (B ⊔ A) = _
  rw [Scheme.Hom.preimage_sup, sup_comm]
  change PrimeSpectrum.basicOpen (localQuadricToAmbient
      (algebraMap (Quadric LiftRat) QuadricLocal (quadricChartA LiftRat))) ⊔
    PrimeSpectrum.basicOpen (localQuadricToAmbient
      (algebraMap (Quadric LiftRat) QuadricLocal (quadricChartB LiftRat))) = _
  simp only [localQuadricToAmbient_algebraMap, quadricChartA_ambient, quadricChartB_ambient, map_mul]
  apply chart_products_basicOpen
    (algebraMap Ambient AmbientLocal (X 0))
    (algebraMap Ambient AmbientLocal (X 1))
    (algebraMap Ambient AmbientLocal (X 2))
    (algebraMap Ambient AmbientLocal (X 3))
  simp [divisorEquation]

theorem localOverlap_ne_basicOpen (g : QuadricLocal) :
    localOverlap ≠ PrimeSpectrum.basicOpen g := by
  intro hg
  have he := preimage_localOverlap
  rw [hg, SpecMap_preimage_basicOpen] at he
  change PrimeSpectrum.basicOpen (localQuadricToAmbient g) =
    PrimeSpectrum.basicOpen (algebraMap Ambient AmbientLocal divisorEquation) at he
  apply local_fixed_not_same_radical (localQuadricToAmbient g)
    (RingHom.congr_fun localScale_quadricToAmbient g)
  apply le_antisymm <;> apply Ideal.radical_le_radical_iff.mpr <;>
    rw [Ideal.span_singleton_le_iff_mem]
  · exact (PrimeSpectrum.basicOpen_le_basicOpen_iff _ _).mp he.ge
  · exact (PrimeSpectrum.basicOpen_le_basicOpen_iff _ _).mp he.le

theorem localOverlap_nonempty :
    (localOverlap : Set (Spec (CommRingCat.of QuadricLocal))).Nonempty := by
  by_contra h
  apply localOverlap_ne_basicOpen 0
  rw [PrimeSpectrum.basicOpen_zero]
  exact SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp h)

theorem localOverlap_not_principal :
    ¬ ∃ f : Γ(Spec (CommRingCat.of QuadricLocal), ⊤),
      (Spec (CommRingCat.of QuadricLocal)).basicOpen f = localOverlap := by
  rintro ⟨f, hf⟩
  rw [basicOpen_eq_of_affine'] at hf
  exact localOverlap_ne_basicOpen _ hf.symm

end MO271362

open AlgebraicGeometry CategoryTheory

namespace MO271362

/-- An affine chart that is a retract of an irreducible scheme admits no
strictly larger affine neighborhood in that scheme. -/
theorem affineOpen_eq_of_retract {X : Scheme} [PreirreducibleSpace X]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hle : U ≤ V)
    (hne : (U : Set X).Nonempty) (fold : X ⟶ U) (hfold : U.ι ≫ fold = 𝟙 (U : Scheme)) :
    U = V := by
  let j := X.homOfLE hle
  let g := V.ι ≫ fold
  have hj : j ≫ g = 𝟙 (U : Scheme) := by
    rw [← Category.assoc]
    exact (X.homOfLE_ι hle) ▸ hfold
  have : IsAffine U := hU
  have : IsAffine V := hV
  have : IsClosedImmersion (j ≫ g) := hj.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 (U : Scheme)))
  have : IsClosedImmersion j := IsClosedImmersion.of_comp j g
  have : PreirreducibleSpace V := V.ι.isOpenEmbedding.preirreducibleSpace
  have hn : (Set.range j).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨j ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
  have hd : Dense (Set.range j) := j.isOpenEmbedding.isOpen_range.dense hn
  have hs : Set.range j = Set.univ := j.isClosedEmbedding.isClosed_range.closure_eq.symm.trans
    hd.closure_eq
  apply le_antisymm hle
  intro x hx
  obtain ⟨y, hy⟩ : ⟨x, hx⟩ ∈ Set.range j := by rw [hs]; trivial
  have hxy := congrArg (fun z : (V : Scheme) => V.ι z) hy
  change V.ι (j y) = x at hxy
  rw [← Scheme.Hom.comp_apply, show j ≫ V.ι = U.ι from X.homOfLE_ι hle] at hxy
  exact hxy ▸ y.property

/-- Two forced affine charts with a nonprincipal intersection rule out every
finite affine cover with principal pairwise intersections. -/
theorem no_principal_affine_cover {X : Scheme} [PreirreducibleSpace X]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x y : X) (hx : x ∈ U) (hy : y ∈ V)
    (minU : ∀ W : X.Opens, x ∈ W → U ≤ W)
    (minV : ∀ W : X.Opens, y ∈ W → V ≤ W)
    (foldU : X ⟶ U) (foldV : X ⟶ V)
    (retU : U.ι ≫ foldU = 𝟙 (U : Scheme))
    (retV : V.ι ≫ foldV = 𝟙 (V : Scheme))
    (hnonprincipal : ¬ ∃ f : X.presheaf.obj (Opposite.op U), X.basicOpen f = U ⊓ V) :
    ¬ ∃ (n : ℕ) (W : Fin n → X.Opens),
      (∀ i, IsAffineOpen (W i)) ∧ iSup W = ⊤ ∧
        ∀ i j, ∃ f : X.presheaf.obj (Opposite.op (W i)), X.basicOpen f = W i ⊓ W j := by
  rintro ⟨n, W, hW, hcover, hprincipal⟩
  have hxcover : x ∈ iSup W := hcover.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
  have hycover : y ∈ iSup W := hcover.symm ▸ (show y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxcover
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hycover
  have ei : U = W i :=
    affineOpen_eq_of_retract hU (hW i) (minU _ hi) ⟨x, hx⟩ foldU retU
  have ej : V = W j :=
    affineOpen_eq_of_retract hV (hW j) (minV _ hj) ⟨y, hy⟩ foldV retV
  apply hnonprincipal
  exact (congrArg₂ (fun A B : X.Opens =>
    ∃ f : X.presheaf.obj (Opposite.op A), X.basicOpen f = A ⊓ B) ei ej).mpr
      (hprincipal i j)

section Gluing

open CategoryTheory.Limits

universe w

inductive DoubleIndex : Type w
  | left
  | right
  deriving DecidableEq

instance : Finite DoubleIndex.{w} :=
  Finite.of_surjective (fun b : Bool => if b then .right else .left)
    (by intro i; cases i; exacts [⟨false, rfl⟩, ⟨true, rfl⟩])

variable {X : Scheme.{w}} (W : X.Opens)

private def doubleOverlap (i j : DoubleIndex.{w}) : X.Opens :=
  if i = j then ⊤ else W

private theorem doubleOverlap_symm (i j : DoubleIndex.{w}) :
    doubleOverlap W i j = doubleOverlap W j i := by
  simp [doubleOverlap, eq_comm]

private theorem doubleOverlap_rotate (i j l : DoubleIndex.{w}) :
    doubleOverlap W i j ⊓ doubleOverlap W i l =
      doubleOverlap W j l ⊓ doubleOverlap W j i := by
  cases i <;> cases j <;> cases l <;> simp [doubleOverlap]

private noncomputable def doubleTransition (i j l : DoubleIndex.{w}) :
    pullback (doubleOverlap W i j).ι (doubleOverlap W i l).ι ⟶
      pullback (doubleOverlap W j l).ι (doubleOverlap W j i).ι :=
  (isPullback_opens_inf (doubleOverlap W i j) (doubleOverlap W i l)).isoPullback.inv ≫
    (X.isoOfEq (doubleOverlap_rotate W i j l)).hom ≫
      (isPullback_opens_inf (doubleOverlap W j l) (doubleOverlap W j i)).isoPullback.hom

private theorem doubleTransition_fst (i j l : DoubleIndex.{w}) :
    doubleTransition W i j l ≫ pullback.fst _ _ ≫ (doubleOverlap W j l).ι =
      pullback.fst _ _ ≫ (doubleOverlap W i j).ι := by
  simp [doubleTransition]
  rw [← X.homOfLE_ι inf_le_left, ← Category.assoc, IsPullback.isoPullback_inv_fst]

/-- Two copies of a scheme glued by the identity on the common open. -/
noncomputable def doubleGlueData : Scheme.GlueData.{w} where
  J := DoubleIndex.{w}
  U _ := X
  V ij := doubleOverlap W ij.1 ij.2
  f i j := (doubleOverlap W i j).ι
  f_id i := by
    cases i <;> exact (Scheme.topIso X).isIso_hom
  t i j := (X.isoOfEq (doubleOverlap_symm W i j)).hom
  t_id i := by simp
  t' i j l := doubleTransition W i j l
  t_fac i j l := by
    apply (cancel_mono (doubleOverlap W j i).ι).1
    simp only [Category.assoc, Scheme.isoOfEq_hom_ι]
    rw [← pullback.condition, doubleTransition_fst]
  cocycle i j l := by
    apply (cancel_mono (pullback.fst (doubleOverlap W i j).ι
      (doubleOverlap W i l).ι ≫ (doubleOverlap W i j).ι)).1
    simp only [Category.assoc, doubleTransition_fst, Category.id_comp]
  f_open _ _ := inferInstance

/-- The fold map is the identity on both copies of the original scheme. -/
noncomputable def doubleFold : (doubleGlueData W).glued ⟶ X := by
  fapply Multicoequalizer.desc
  · exact fun _ => 𝟙 X
  rintro ⟨i, j⟩
  change (doubleOverlap W i j).ι ≫ 𝟙 X =
    ((X.isoOfEq (doubleOverlap_symm W i j)).hom ≫ (doubleOverlap W j i).ι) ≫ 𝟙 X
  simp

@[simp] theorem doubleFold_ι (i : DoubleIndex.{w}) :
    (doubleGlueData W).ι i ≫ doubleFold W = 𝟙 X :=
  Multicoequalizer.π_desc _ _ _ _ _

instance double_ι_isOpenImmersion (i : DoubleIndex.{w}) : IsOpenImmersion ((doubleGlueData W).ι i) :=
  (doubleGlueData W).ι_isOpenImmersion i

/-- Pulling the other chart back along a chart inclusion recovers the gluing open. -/
theorem double_preimage_other_chart (i j : DoubleIndex.{w}) (hij : i ≠ j) :
    (doubleGlueData W).ι i ⁻¹ᵁ ((doubleGlueData W).ι j).opensRange = W := by
  ext x
  change (∃ y : X, (doubleGlueData W).ι j y = (doubleGlueData W).ι i x) ↔ x ∈ W
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := ((doubleGlueData W).ι_eq_iff i j x y).mp hy.symm
    have hz' : (doubleOverlap W i j).ι z = x := hz
    have hm : x ∈ Set.range (doubleOverlap W i j).ι := ⟨z, hz'⟩
    rw [Scheme.Opens.range_ι] at hm
    change x ∈ (W : Set X)
    simpa [doubleOverlap, hij] using hm
  · intro hx
    have hx' : x ∈ doubleOverlap W i j := by simpa [doubleOverlap, hij] using hx
    let z : (doubleOverlap W i j : Scheme) := ⟨x, hx'⟩
    let y : X := ((doubleGlueData W).t i j ≫ (doubleGlueData W).f j i) z
    refine ⟨y, ?_⟩
    exact (((doubleGlueData W).ι_eq_iff i j x y).mpr ⟨z, rfl, rfl⟩).symm

theorem double_charts_cover :
    (⨆ i : DoubleIndex.{w}, ((doubleGlueData W).ι i).opensRange) = ⊤ :=
  (doubleGlueData W).openCover.iSup_opensRange

theorem double_glue_condition :
    W.ι ≫ (doubleGlueData W).ι .right = W.ι ≫ (doubleGlueData W).ι .left := by
  have h := (doubleGlueData W).glue_condition .left .right
  change (X.isoOfEq (doubleOverlap_symm W .left .right)).hom ≫
      (doubleOverlap W .right .left).ι ≫ (doubleGlueData W).ι .right =
    (doubleOverlap W .left .right).ι ≫ (doubleGlueData W).ι .left at h
  let right : X ⟶ (doubleGlueData W).glued := (doubleGlueData W).ι .right
  let left : X ⟶ (doubleGlueData W).glued := (doubleGlueData W).ι .left
  let e : (doubleOverlap W .left .right : Scheme) ⟶ (doubleOverlap W .right .left : Scheme) :=
    (X.isoOfEq (doubleOverlap_symm W .left .right)).hom
  change e ≫ (doubleOverlap W .right .left).ι ≫ right =
    (doubleOverlap W .left .right).ι ≫ left at h
  rw [← Category.assoc] at h
  have he : e ≫ (doubleOverlap W .right .left).ι = W.ι :=
    Scheme.isoOfEq_hom_ι X (doubleOverlap_symm W .left .right)
  rw [he] at h
  exact h

/-- The image of the shared nonempty open is dense in the double. -/
theorem double_preirreducible [PreirreducibleSpace X] (hne : (W : Set X).Nonempty) :
    PreirreducibleSpace (doubleGlueData W).glued := by
  let D := doubleGlueData W
  let j := W.ι ≫ D.ι .left
  have hd : Dense (W : Set X) := W.isOpen.dense hne
  have hchart (i : DoubleIndex.{w}) : Set.range (D.ι i) ⊆ closure (Set.range j) := by
    have hi : W.ι ≫ D.ι i = j := by
      cases i
      · rfl
      · exact double_glue_condition W
    have himage : D.ι i '' (W : Set X) = Set.range j := by
      rw [← hi]
      change D.ι i '' (W : Set X) = Set.range (D.ι i ∘ W.ι)
      let f : X → D.glued := D.ι i
      change f '' (W : Set X) = Set.range (f ∘ W.ι)
      rw [Set.range_comp, Scheme.Opens.range_ι]
    rw [← himage]
    rintro _ ⟨x, rfl⟩
    exact image_closure_subset_closure_image (D.ι i).continuous ⟨x, hd x, rfl⟩
  have hclosure : closure (Set.range j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, y, rfl⟩ := D.ι_jointly_surjective x
    exact hchart i ⟨y, rfl⟩
  have : PreirreducibleSpace (W : Scheme) := W.ι.isOpenEmbedding.preirreducibleSpace
  have hp : IsPreirreducible (Set.range j) := by
    rw [← Set.image_univ]
    exact PreirreducibleSpace.isPreirreducible_univ.image j j.continuous.continuousOn
  exact ⟨hclosure ▸ hp.closure⟩

/-- Doubling an affine scheme with a point whose only open neighborhood is
the whole scheme forces the gluing open to occur as a pairwise intersection. -/
theorem double_no_principal_affine_cover [IsAffine X] [PreirreducibleSpace X]
    (x : X) (hlocal : ∀ U : X.Opens, x ∈ U → U = ⊤)
    (hne : (W : Set X).Nonempty)
    (hnonprincipal : ¬ ∃ f : X.presheaf.obj (Opposite.op (⊤ : X.Opens)),
      X.basicOpen f = W) :
    ¬ ∃ (n : ℕ) (U : Fin n → (doubleGlueData W).glued.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ iSup U = ⊤ ∧
        ∀ i j, ∃ f : (doubleGlueData W).glued.presheaf.obj (Opposite.op (U i)),
          (doubleGlueData W).glued.basicOpen f = U i ⊓ U j := by
  let D := doubleGlueData W
  let incl (i : DoubleIndex.{w}) : X ⟶ D.glued := (doubleGlueData W).ι i
  have (i : DoubleIndex.{w}) : IsOpenImmersion (incl i) := double_ι_isOpenImmersion W i
  let C (i : DoubleIndex.{w}) := (incl i).opensRange
  let fold (i : DoubleIndex.{w}) : D.glued ⟶ C i := doubleFold W ≫ (incl i).isoOpensRange.hom
  have hretract (i : DoubleIndex.{w}) : (C i).ι ≫ fold i = 𝟙 (C i : Scheme) := by
    apply (cancel_epi (incl i).isoOpensRange.hom).1
    have he : (incl i).isoOpensRange.hom ≫ (C i).ι = incl i :=
      (incl i).isoOpensRange_hom_ι
    have hf : incl i ≫ doubleFold W = 𝟙 X := doubleFold_ι W i
    calc
      (incl i).isoOpensRange.hom ≫ (C i).ι ≫ fold i = incl i ≫ fold i := by
        rw [← Category.assoc, he]
      _ = (incl i).isoOpensRange.hom ≫ 𝟙 (C i : Scheme) := by
        change incl i ≫ (doubleFold W ≫ (incl i).isoOpensRange.hom) = _
        rw [← Category.assoc, hf, Category.id_comp, Category.comp_id]
  have hmin (i : DoubleIndex.{w}) (U : D.glued.Opens) (hx : incl i x ∈ U) : C i ≤ U := by
    have hu := hlocal ((incl i) ⁻¹ᵁ U) hx
    have h := (incl i).image_preimage_eq_opensRange_inf U
    rw [hu, Scheme.Hom.image_top_eq_opensRange] at h
    exact inf_eq_left.mp h.symm
  have hn : ¬ ∃ f : D.glued.presheaf.obj (Opposite.op (C .left)),
      D.glued.basicOpen f = C .left ⊓ C .right := by
    rintro ⟨f, hf⟩
    let j := incl .left
    have htop : j ⁻¹ᵁ C .left = ⊤ := j.preimage_opensRange
    have hinter : j ⁻¹ᵁ (C .left ⊓ C .right) = W := by
      rw [Scheme.Hom.preimage_inf, htop, top_inf_eq]
      exact double_preimage_other_chart W .left .right (by decide)
    have hg : X.basicOpen (j.app (C .left) f) = W := by
      rw [← j.preimage_basicOpen, hf, hinter]
    apply hnonprincipal
    exact (congrArg (fun U : X.Opens =>
      ∃ s : X.presheaf.obj (Opposite.op U), X.basicOpen s = W) htop).mp
      ⟨j.app (C .left) f, hg⟩
  have : PreirreducibleSpace D.glued := double_preirreducible W hne
  exact no_principal_affine_cover (isAffineOpen_opensRange (incl .left))
    (isAffineOpen_opensRange (incl .right)) (incl .left x) (incl .right x)
    ⟨x, rfl⟩ ⟨x, rfl⟩ (hmin .left) (hmin .right)
    (fold .left) (fold .right) (hretract .left) (hretract .right) hn

theorem double_chart_affineHom [IsAffine X] (hW : IsAffineOpen W) (i : DoubleIndex.{w}) :
    IsAffineHom ((doubleGlueData W).ι i) := by
  let incl (j : DoubleIndex.{w}) : X ⟶ (doubleGlueData W).glued := (doubleGlueData W).ι j
  have (j : DoubleIndex.{w}) : IsOpenImmersion (incl j) := double_ι_isOpenImmersion W j
  let U (j : DoubleIndex.{w}) := (incl j).opensRange
  change IsAffineHom (incl i)
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨j, y, rfl⟩ := (doubleGlueData W).ι_jointly_surjective x
  change DoubleIndex.{w} at j
  have : IsOpenImmersion (incl j) := double_ι_isOpenImmersion W j
  refine ⟨U j, ⟨y, rfl⟩, isAffineOpen_opensRange (incl j), ?_⟩
  have hpre : IsAffineOpen (incl i ⁻¹ᵁ U j) := by
    by_cases hij : i = j
    · subst j
      rw [(incl i).preimage_opensRange]
      exact isAffineOpen_top X
    · rw [show incl i ⁻¹ᵁ U j = W from double_preimage_other_chart W i j hij]
      exact hW
  exact hpre

theorem double_compactSpace [IsAffine X] : CompactSpace (doubleGlueData W).glued := by
  let D := doubleGlueData W
  have : Finite D.openCover.I₀ := inferInstanceAs (Finite DoubleIndex.{w})
  have (i : D.openCover.I₀) : CompactSpace (D.openCover.X i) := inferInstanceAs (CompactSpace X)
  exact D.openCover.compactSpace

theorem double_affine_diagonal [IsAffine X] (hW : IsAffineOpen W) :
    IsAffineHom (pullback.diagonal (terminal.from (doubleGlueData W).glued)) := by
  let D := doubleGlueData W
  let incl (i : DoubleIndex.{w}) : X ⟶ D.glued := (doubleGlueData W).ι i
  have (i : DoubleIndex.{w}) : IsOpenImmersion (incl i) := double_ι_isOpenImmersion W i
  have (i : DoubleIndex.{w}) : IsAffineHom (incl i) := double_chart_affineHom W hW i
  let U (i : DoubleIndex.{w}) := (incl i).opensRange
  apply isAffineHom_diagonal_iff.mpr
  intro _ _ V _ V' _ hV hV'
  have : IsAffineHom V.ι := by
    apply isAffineHom_of_forall_exists_isAffineOpen
    intro x
    obtain ⟨i, y, rfl⟩ := D.ι_jointly_surjective x
    change DoubleIndex.{w} at i
    have : IsOpenImmersion (incl i) := double_ι_isOpenImmersion W i
    refine ⟨U i, ⟨y, rfl⟩, isAffineOpen_opensRange (incl i), ?_⟩
    have hpre : IsAffineOpen (V.ι ⁻¹ᵁ U i) := by
      apply (V.ι.isAffineOpen_iff_of_isOpenImmersion).mp
      rw [V.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
      rw [← (incl i).image_preimage_eq_opensRange_inf V]
      exact ((incl i).isAffineOpen_iff_of_isOpenImmersion).mpr (hV.preimage (incl i))
    exact hpre
  have h := (V.ι.isAffineOpen_iff_of_isOpenImmersion).mpr (hV'.preimage V.ι)
  rwa [V.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h

end Gluing

end MO271362

open MO271362 AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe v

theorem quadric_counterexample : ¬ (∀ (X : Scheme.{v}) [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))],
    ∃ n, OMA.S_mo_271362.HasPropertyP X n) := by
  intro h
  let X : Scheme.{v} := Spec (CommRingCat.of QuadricLocal.{v})
  let W : X.Opens := localOverlap
  let Y := (doubleGlueData W).glued
  have : IsDomain (Quadric LiftRat.{v}) := Ideal.Quotient.isDomain _
  have : IsDomain QuadricLocal.{v} := inferInstanceAs (IsDomain (Localization.AtPrime vertexIdeal.{v}))
  have : PreirreducibleSpace X :=
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum QuadricLocal.{v}))
  have : CompactSpace Y := double_compactSpace W
  have : IsAffineHom (pullback.diagonal (terminal.from Y)) :=
    double_affine_diagonal W localOverlap_isAffine
  obtain ⟨n, hn⟩ := h Y
  apply double_no_principal_affine_cover W (IsLocalRing.closedPoint QuadricLocal)
    (fun U hu => (IsLocalRing.closedPoint_mem_iff U).mp hu)
    localOverlap_nonempty localOverlap_not_principal
  exact ⟨n, hn⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271362.main) :=
  quadric_counterexample
