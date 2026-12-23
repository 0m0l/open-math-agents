import OMAStatements.S_mo_471760

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct

/-!
We use the affine chart of Jason Starr's example at https://mathoverflow.net/a/136043.
The equation is `z² - z = sx + ty`. We remove the locus `s = t = z = 0`.
The zero section meets the retained open in the punctured base plane.
-/

namespace OMA.P_mo_471760

noncomputable section

variable {R : Type} [CommRing R]

private def equation (s t : R) : MvPolynomial (Fin 3) R :=
  X 2 ^ 2 - X 2 - C s * X 0 - C t * X 1

private abbrev equationIdeal (s t : R) : Ideal (MvPolynomial (Fin 3) R) :=
  Ideal.span {equation s t}

private abbrev Coord (s t : R) := MvPolynomial (Fin 3) R ⧸ equationIdeal s t

private def coord (s t : R) (i : Fin 3) : Coord s t :=
  Ideal.Quotient.mk _ (X i)

private lemma relation (s t : R) :
    coord s t 2 ^ 2 - coord s t 2 - algebraMap R (Coord s t) s * coord s t 0 -
      algebraMap R (Coord s t) t * coord s t 1 = 0 := by
  have h : Ideal.Quotient.mk (equationIdeal s t) (equation s t) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simpa [equation, coord, ← MvPolynomial.algebraMap_eq, ← Ideal.Quotient.mk_algebraMap] using h

variable {S : Type} [CommRing S] [Algebra R S]

private def send (s t : R) (x y z : S)
    (h : z ^ 2 - z - algebraMap R S s * x - algebraMap R S t * y = 0) :
    Coord s t →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ (aeval ![x, y, z]) (by
    change equationIdeal s t ≤ RingHom.ker (aeval ![x, y, z]).toRingHom
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simpa [equation, RingHom.mem_ker] using h)

private lemma send_coord (s t : R) (x y z : S) (h) (i : Fin 3) :
    send s t x y z h (coord s t i) = ![x, y, z] i := by
  change aeval ![x, y, z] (X i) = _
  exact aeval_X _ _

private lemma coord_ext {s t : R} {f g : Coord s t →ₐ[R] S}
    (h : ∀ i, f (coord s t i) = g (coord s t i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

private lemma coord_smooth (s t : R) : Algebra.Smooth R (Coord s t) := by
  refine ⟨?_, Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)⟩
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro B _ _ I hI f
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := I) (f (coord s t 0))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := I) (f (coord s t 1))
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := I) (f (coord s t 2))
  let a := algebraMap R B s
  let b := algebraMap R B t
  let e := z ^ 2 - z - a * x - b * y
  have he : Ideal.Quotient.mk I e = 0 := by
    have hh := congrArg f (relation s t)
    simp only [map_sub, map_pow, map_mul, map_zero, AlgHom.commutes] at hh
    simpa only [e, a, b, map_sub, map_pow, map_mul, hx, hy, hz,
      ← Ideal.Quotient.mk_algebraMap] using hh
  have he2 : e ^ 2 = 0 := by
    have hm := Ideal.Quotient.eq_zero_iff_mem.mp he
    have hp : e * e ∈ I * I := Ideal.mul_mem_mul hm hm
    rw [← pow_two, ← pow_two, hI, Submodule.mem_bot] at hp
    exact hp
  let x' := x - 4 * x * e
  let y' := y - 4 * y * e
  let z' := z - (2 * z - 1) * e
  have h : z' ^ 2 - z' - algebraMap R B s * x' - algebraMap R B t * y' = 0 := by
    change z' ^ 2 - z' - a * x' - b * y' = 0
    calc
      _ = e - e * (4 * e + 1) + (2 * z - 1) ^ 2 * e ^ 2 := by
        dsimp [x', y', z', e]
        ring
      _ = 0 := by linear_combination ((2 * z - 1) ^ 2 - 4) * he2
  refine ⟨send s t x' y' z' h, coord_ext fun i ↦ ?_⟩
  fin_cases i <;> simp [send_coord, x', y', z', he, hx, hy, hz]

private def baseChange (s t : R) :
    S ⊗[R] Coord s t ≃ₐ[S] Coord (algebraMap R S s) (algebraMap R S t) :=
  (Algebra.TensorProduct.tensorQuotientEquiv S (MvPolynomial (Fin 3) R) S
    (equationIdeal s t)).trans
    (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv R S) (by
      simp only [Ideal.map_span, Set.image_singleton]
      have he : (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 3) R S)
          (1 ⊗ₜ[R] equation s t) =
          equation (algebraMap R S s) (algebraMap R S t) := by
        simp [equation]
      change Ideal.span {equation (algebraMap R S s) (algebraMap R S t)} =
        Ideal.span {(MvPolynomial.algebraTensorAlgEquiv R S) (1 ⊗ₜ[R] equation s t)}
      rw [he]))

private lemma baseChange_coord (s t : R) (i : Fin 3) :
    baseChange (S := S) s t (1 ⊗ₜ[R] coord s t i) =
      coord (algebraMap R S s) (algebraMap R S t) i := by
  simp [baseChange, coord, Ideal.quotientEquivAlg_mk]


private abbrev Plane (K : Type) [CommRing K] := MvPolynomial (Fin 2) K

private def eliminateFirst {K : Type} [Field K] (s t : K) (hs : s ≠ 0) :
    Coord s t ≃ₐ[K] Plane K := by
  let u : Plane K := X 0
  let v : Plane K := X 1
  let c : Plane K := C (s⁻¹) * (v ^ 2 - v - C t * u)
  have hmul : C s * C (s⁻¹) = (1 : Plane K) := by
    rw [← map_mul, mul_inv_cancel₀ hs, map_one]
  have hc : v ^ 2 - v - algebraMap K (Plane K) s * c -
      algebraMap K (Plane K) t * u = 0 := by
    change v ^ 2 - v - C s * c - C t * u = 0
    rw [show C s * c = v ^ 2 - v - C t * u by simp [c, ← mul_assoc, hmul]]
    ring
  let f := send s t c u v hc
  let g : Plane K →ₐ[K] Coord s t := aeval ![coord s t 1, coord s t 2]
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [g, f, send_coord, u, v]
  · apply coord_ext
    intro i
    fin_cases i <;> simp [f, g, send_coord, u, v, c]
    have he : coord s t 2 ^ 2 - coord s t 2 - algebraMap K (Coord s t) t * coord s t 1 =
        algebraMap K (Coord s t) s * coord s t 0 := by
      linear_combination relation s t
    rw [he, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul]

private def swapCoords {K : Type} [CommRing K] (s t : K) :
    Coord s t ≃ₐ[K] Coord t s := by
  let f := send s t (coord t s 1) (coord t s 0) (coord t s 2)
    (by linear_combination relation t s)
  let g := send t s (coord s t 1) (coord s t 0) (coord s t 2)
    (by linear_combination relation s t)
  refine AlgEquiv.ofAlgHom f g (coord_ext ?_) (coord_ext ?_) <;>
    intro i <;> fin_cases i <;> simp [f, g, send_coord]

private def keepOne (K : Type) [CommRing K] : Coord (0 : K) 0 →ₐ[K] Plane K :=
  send 0 0 (X 0) (X 1) 1 (by simp)

private def keepOneSection (K : Type) [CommRing K] : Plane K →ₐ[K] Coord (0 : K) 0 :=
  aeval ![coord 0 0 0, coord 0 0 1]

private lemma keepOneSection_rightInverse (K : Type) [CommRing K] :
    Function.RightInverse (keepOneSection K) (keepOne K) := by
  have he : (keepOne K).comp (keepOneSection K) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [keepOneSection, keepOne, send_coord]
  exact AlgHom.congr_fun he

private lemma keepOne_localization (K : Type) [CommRing K] :
    letI : Algebra (Coord (0 : K) 0) (Plane K) := (keepOne K).toRingHom.toAlgebra
    IsLocalization.Away (coord (0 : K) 0 2) (Plane K) := by
  letI : Algebra (Coord (0 : K) 0) (Plane K) := (keepOne K).toRingHom.toAlgebra
  let z := coord (0 : K) 0 2
  have hz : z * z = z := by
    have h : z ^ 2 - z = 0 := by simpa [z] using relation (0 : K) 0
    simpa [pow_two] using sub_eq_zero.mp h
  have hproj (a : Coord (0 : K) 0) : z * keepOneSection K (keepOne K a) = z * a := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C a =>
      change z * keepOneSection K (keepOne K (algebraMap K _ a)) = z * algebraMap K _ a
      simp
    | add p q hp hq =>
      simpa only [map_add, mul_add] using congrArg₂ (· + ·) hp hq
    | mul_X p i hp =>
      simp only [map_mul]
      change z * (keepOneSection K (keepOne K (Ideal.Quotient.mk _ p)) *
        keepOneSection K (keepOne K (coord 0 0 i))) =
        z * (Ideal.Quotient.mk _ p * coord 0 0 i)
      rw [← mul_assoc, hp]
      fin_cases i <;> simp [keepOne, keepOneSection, send_coord, z, mul_assoc]
      change z * (Ideal.Quotient.mk _ p) = z * (Ideal.Quotient.mk _ p * z)
      rw [mul_comm (Ideal.Quotient.mk _ p) z, ← mul_assoc, hz]
  refine IsLocalization.away_of_isIdempotentElem_of_mul hz ?_
    (keepOneSection_rightInverse K).surjective
  intro a b
  change keepOne K a = keepOne K b ↔ z * a = z * b
  constructor
  · intro h
    rw [← hproj a, ← hproj b, h]
  · intro h
    simpa [z, keepOne, send_coord] using congrArg (keepOne K) h

private abbrev Base := Plane ℂ
private abbrev s : Base := X 0
private abbrev t : Base := X 1

private abbrev ofRing (R : Type) [CommRing R] : Scheme := Spec (CommRingCat.of R)

private abbrev algMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    ofRing S ⟶ ofRing R := Spec.map (CommRingCat.ofHom (algebraMap R S))

private abbrev specMap {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) :
    ofRing S ⟶ ofRing R := Spec.map (CommRingCat.ofHom g)

private def specIso {R S : Type} [CommRing R] [CommRing S] (g : R ≃+* S) :
    ofRing S ≅ ofRing R := Scheme.Spec.mapIso g.toCommRingCatIso.op

private abbrev D {A : Type} [CommRing A] (a : A) : (ofRing A).Opens :=
  PrimeSpectrum.basicOpen a

private def openSet (s t : R) : (ofRing (Coord s t)).Opens :=
  D (algebraMap R (Coord s t) s) ⊔ D (algebraMap R (Coord s t) t) ⊔ D (coord s t 2)

private abbrev source : Scheme := openSet s t
private abbrev projection : source ⟶ ofRing Base :=
  (openSet s t).ι ≫ algMap Base (Coord s t)

private lemma projection_smooth : Smooth projection := by
  haveI : Smooth (algMap Base (Coord s t)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (coord_smooth s t))
  infer_instance


private lemma specMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) : specMap g ≫ specMap f = specMap (g.comp f) := by
  simp [specMap, ← Spec.map_comp, CommRingCat.ofHom_comp]

private lemma specMap_preimageD {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (r : A) : specMap f ⁻¹ᵁ D r = D (f r) := by
  exact PrimeSpectrum.comap_basicOpen f r

private def baseChangeMap (a b : R) :
    Coord a b →+* Coord (algebraMap R S a) (algebraMap R S b) :=
  (baseChange a b).toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := R) (A := S)).toRingHom

private lemma baseChangeMap_coord (a b : R) (i : Fin 3) :
    baseChangeMap (S := S) a b (coord a b i) =
      coord (algebraMap R S a) (algebraMap R S b) i :=
  baseChange_coord a b i

private lemma baseChangeMap_coeff (a b r : R) :
    baseChangeMap (S := S) a b (algebraMap R (Coord a b) r) =
      algebraMap S (Coord (algebraMap R S a) (algebraMap R S b)) (algebraMap R S r) := by
  change baseChange a b
      (Algebra.TensorProduct.includeRight (R := R) (A := S) (algebraMap R (Coord a b) r)) = _
  rw [AlgHom.commutes]
  conv_lhs => rw [IsScalarTower.algebraMap_apply R S (S ⊗[R] Coord a b)]
  exact AlgEquiv.commutes _ _

private abbrev fullProjection := algMap Base (Coord s t)

private lemma fiberModel (p : ofRing Base) :
    let K := (ofRing Base).residueField p
    letI : Algebra Base K :=
      (Spec.preimage ((ofRing Base).fromSpecResidueField p)).hom.toAlgebra
    let a := algebraMap Base K s
    let b := algebraMap Base K t
    ∃ e : ofRing (Coord a b) ≅ fullProjection.fiber p,
      e.hom ≫ fullProjection.fiberι p = specMap (baseChangeMap (S := K) s t) ∧
      e.hom ≫ fullProjection.fiberToSpecResidueField p = algMap K (Coord a b) := by
  dsimp only
  let K := (ofRing Base).residueField p
  letI : Algebra Base K :=
    (Spec.preimage ((ofRing Base).fromSpecResidueField p)).hom.toAlgebra
  have hK : algMap Base K = (ofRing Base).fromSpecResidueField p := by
    change Spec.map (CommRingCat.ofHom
      (Spec.preimage ((ofRing Base).fromSpecResidueField p)).hom) = _
    simp
  let e₁ := specIso (R := K ⊗[Base] Coord s t)
    (S := Coord (algebraMap Base K s) (algebraMap Base K t))
    (baseChange (S := K) s t).toRingEquiv
  let e₂ := (pullbackSpecIso Base K (Coord s t)).symm
  let e₃ := pullback.congrHom hK (rfl : fullProjection = fullProjection)
  let e₄ := pullbackSymmetry ((ofRing Base).fromSpecResidueField p) fullProjection
  refine ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄, ?_, ?_⟩
  · simp only [Iso.trans_hom, Scheme.Hom.fiberι]
    change (e₁.hom ≫ e₂.hom ≫ e₃.hom ≫ e₄.hom ≫ pullback.fst _ _) = _
    simp only [e₄, pullbackSymmetry_hom_comp_fst, e₃, pullback.congrHom_hom,
      pullback.lift_snd, Category.comp_id]
    rw [show e₂.hom ≫ pullback.snd (algMap Base K) fullProjection =
      specMap (Algebra.TensorProduct.includeRight (R := Base) (A := K)
        (B := Coord s t)).toRingHom from pullbackSpecIso_inv_snd Base K (Coord s t)]
    exact specMap_comp _ _
  · simp only [Iso.trans_hom, Scheme.Hom.fiberToSpecResidueField]
    change (e₁.hom ≫ e₂.hom ≫ e₃.hom ≫ e₄.hom ≫ pullback.snd _ _) = _
    simp only [e₄, pullbackSymmetry_hom_comp_snd, e₃, pullback.congrHom_hom,
      pullback.lift_fst, Category.comp_id]
    rw [show e₂.hom ≫ pullback.fst (algMap Base K) fullProjection =
      algMap K (K ⊗[Base] Coord s t) from pullbackSpecIso_inv_fst' Base K (Coord s t)]
    rw [show e₁.hom ≫ algMap K (K ⊗[Base] Coord s t) =
        specMap ((baseChange (S := K) s t).toRingEquiv.toRingHom.comp
          (algebraMap K (K ⊗[Base] Coord s t))) from specMap_comp _ _]
    congr 1
    exact RingHom.ext (fun x ↦ (baseChange (S := K) s t).commutes x)

private lemma chart (K : Type) [Field K] (a b : K) :
    ∃ k : ofRing (Plane K) ⟶ ofRing (Coord a b),
      IsOpenImmersion k ∧ Set.range k = (openSet a b : Set (ofRing (Coord a b))) ∧
      k ≫ algMap K (Coord a b) = algMap K (Plane K) := by
  have isoChart (e : Coord a b ≃ₐ[K] Plane K) (htop : openSet a b = ⊤) :
      ∃ k : ofRing (Plane K) ⟶ ofRing (Coord a b),
        IsOpenImmersion k ∧ Set.range k = (openSet a b : Set (ofRing (Coord a b))) ∧
        k ≫ algMap K (Coord a b) = algMap K (Plane K) := by
    refine ⟨(specIso e.toRingEquiv).hom, inferInstance, ?_, ?_⟩
    · rw [htop, Set.range_eq_univ.mpr (Scheme.Hom.surjective _)]
      rfl
    · rw [show (specIso e.toRingEquiv).hom = specMap e.toRingEquiv.toRingHom from rfl]
      rw [show algMap K (Coord a b) = specMap (algebraMap K (Coord a b)) from rfl,
        specMap_comp]
      congr 1
      exact RingHom.ext (fun x ↦ e.commutes x)
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst a
      subst b
      letI : Algebra (Coord (0 : K) 0) (Plane K) := (keepOne K).toRingHom.toAlgebra
      haveI := keepOne_localization K
      refine ⟨specMap (keepOne K).toRingHom, IsOpenImmersion.of_isLocalization (coord 0 0 2),
        ?_, ?_⟩
      · change Set.range (PrimeSpectrum.comap (algebraMap (Coord (0 : K) 0) (Plane K))) = _
        rw [PrimeSpectrum.localization_away_comap_range _ (coord 0 0 2)]
        change (D (coord (0 : K) 0 2) : Set (ofRing (Coord (0 : K) 0))) = _
        have h : openSet (0 : K) 0 = D (coord (0 : K) 0 2) := by
          simp only [openSet, map_zero, PrimeSpectrum.basicOpen_zero]
          let U := D (coord (0 : K) 0 2)
          let e : (⊥ : (ofRing (Coord (0 : K) 0)).Opens) ⊔ ⊥ = ⊥ :=
            bot_sup_eq _
          exact (congrArg (· ⊔ U) e).trans (bot_sup_eq U)
        rw [h]
      · change specMap (keepOne K).toRingHom ≫ specMap (algebraMap K (Coord (0 : K) 0)) = _
        rw [specMap_comp]
        congr 1
        exact RingHom.ext (fun x ↦ (keepOne K).commutes x)
    · apply isoChart ((swapCoords a b).trans (eliminateFirst b a hb))
      have h : IsUnit (algebraMap K (Coord a b) b) :=
        (isUnit_iff_ne_zero.mpr hb).map _
      have hd : D (algebraMap K (Coord a b) b) = ⊤ :=
        top_unique fun p _ ↦ fun hp ↦ p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hp h)
      simp [openSet, hd]
  · apply isoChart (eliminateFirst a b ha)
    have h : IsUnit (algebraMap K (Coord a b) a) :=
      (isUnit_iff_ne_zero.mpr ha).map _
    have hd : D (algebraMap K (Coord a b) a) = ⊤ :=
      top_unique fun p _ ↦ fun hp ↦ p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hp h)
    simp [openSet, hd]

private lemma projection_fiber (p : ofRing Base) :
    Nonempty (Over.mk (projection.fiberToSpecResidueField p) ≅
      Over.mk (algMap ((ofRing Base).residueField p) (Plane ((ofRing Base).residueField p)))) := by
  let K := (ofRing Base).residueField p
  letI : Algebra Base K :=
    (Spec.preimage ((ofRing Base).fromSpecResidueField p)).hom.toAlgebra
  obtain ⟨e, he₁, he₂⟩ := fiberModel p
  obtain ⟨k, hk, hr, hπ⟩ := chart K (algebraMap Base K s) (algebraMap Base K t)
  let j : projection.fiber p ⟶ fullProjection.fiber p :=
    pullback.lift (projection.fiberι p ≫ (openSet s t).ι)
      (projection.fiberToSpecResidueField p)
      (by rw [Category.assoc]; exact projection.fiber_fac p)
  have hj₁ : j ≫ fullProjection.fiberι p = projection.fiberι p ≫ (openSet s t).ι := by
    exact pullback.lift_fst ..
  have hj₂ : j ≫ fullProjection.fiberToSpecResidueField p =
      projection.fiberToSpecResidueField p := by
    exact pullback.lift_snd ..
  have hpb : IsPullback (projection.fiberι p) j (openSet s t).ι (fullProjection.fiberι p) := by
    refine IsPullback.of_bot (v₂₂ := fullProjection) ?_ hj₁.symm
      (IsPullback.of_hasPullback _ _)
    change IsPullback (projection.fiberι p) (j ≫ fullProjection.fiberToSpecResidueField p)
      projection ((ofRing Base).fromSpecResidueField p)
    rw [hj₂]
    exact IsPullback.of_hasPullback _ _
  have hj' : j = hpb.isoPullback.hom ≫ pullback.snd _ _ := (hpb.isoPullback_hom_snd).symm
  haveI : IsOpenImmersion j := by rw [hj']; infer_instance
  have hRj : Set.range j = (fullProjection.fiberι p) ⁻¹' (openSet s t : Set _) := by
    rw [hj']
    change Set.range ((pullback.snd (openSet s t).ι (fullProjection.fiberι p)) ∘
      hpb.isoPullback.hom) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr hpb.isoPullback.hom.surjective, Set.image_univ,
      IsOpenImmersion.range_pullbackSnd, Scheme.Opens.opensRange_ι]
    rfl
  have hpre : specMap (baseChangeMap (S := K) s t) ⁻¹ᵁ openSet s t =
      openSet (algebraMap Base K s) (algebraMap Base K t) := by
    simp only [openSet, Scheme.Hom.preimage_sup, specMap_preimageD, baseChangeMap_coord,
      baseChangeMap_coeff]
  have hepre : e.hom ⁻¹' Set.range j = Set.range k := by
    rw [hRj, hr]
    change ((e.hom ≫ fullProjection.fiberι p) ⁻¹ᵁ openSet s t).carrier = _
    rw [he₁, hpre]
    rfl
  have heq : Set.range (k ≫ e.hom) = Set.range j := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ← hepre, Set.image_preimage_eq _]
    exact Scheme.Hom.surjective _
  let u := IsOpenImmersion.isoOfRangeEq (k ≫ e.hom) j heq
  refine ⟨(Over.isoMk u ?_).symm⟩
  change u.hom ≫ projection.fiberToSpecResidueField p = algMap K (Plane K)
  rw [← hj₂, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc, he₂, hπ]


private lemma away_bijective {A B : Type} [CommRing A] [CommRing B]
    (g : A →+* B) [IsOpenImmersion (specMap g)] (r : A)
    (hr : (D r : Set (ofRing A)) ⊆ Set.range (specMap g)) :
    Function.Bijective (Localization.awayMap g r) := by
  let f := specMap g
  haveI : Surjective (f ∣_ D r) := ⟨fun q ↦ by
    obtain ⟨p, hp⟩ := hr q.property
    have hp' : p ∈ f ⁻¹ᵁ D r := by
      change f p ∈ D r
      rw [hp]
      exact q.property
    refine ⟨⟨p, hp'⟩, ?_⟩
    apply Subtype.ext
    have H := congrArg (fun g : (f ⁻¹ᵁ D r : (ofRing B).Opens).toScheme ⟶ ofRing A ↦
      g ⟨p, hp'⟩) (morphismRestrict_ι f (D r))
    change ((f ∣_ D r) ⟨p, hp'⟩).val = f p at H
    exact H.trans hp⟩
  haveI : IsIso (f ∣_ D r) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  let e := SpecMapRestrictBasicOpenIso (CommRingCat.ofHom g) r
  let h := CommRingCat.ofHom (Localization.awayMap g r)
  haveI : IsIso (Spec.map h) :=
    (Arrow.isIso_iff_isIso_of_isIso e.hom).mp inferInstance
  haveI : IsIso (Scheme.Spec.map h.op) := by
    change IsIso (Spec.map h)
    assumption
  haveI : IsIso h.op := isIso_of_reflects_iso h.op Scheme.Spec
  haveI : IsIso h := (isIso_op_iff h).mp inferInstance
  exact (ConcreteCategory.isIso_iff_bijective h).mp inferInstance

private lemma punctured_not_affine {T : Scheme} (f : T ⟶ ofRing Base)
    [IsOpenImmersion f] (hr : Set.range f = (D s ⊔ D t : (ofRing Base).Opens).carrier) :
    ¬ IsAffine T := by
  intro hT
  letI : IsAffine T := hT
  let B := Γ(T, ⊤)
  let e := T.isoSpec
  let g : Base →+* B := (Spec.preimage (e.inv ≫ f)).hom
  have hg : specMap g = e.inv ≫ f := by simp [specMap, g]
  haveI : IsOpenImmersion (specMap g) := by rw [hg]; infer_instance
  have hset : Set.range (specMap g) = (D s ⊔ D t : (ofRing Base).Opens).carrier := by
    rw [hg, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr e.inv.surjective, Set.image_univ, hr]
  have hs := away_bijective g s (by rw [hset]; exact le_sup_left)
  have ht := away_bijective g t (by rw [hset]; exact le_sup_right)
  have hsprime : Prime s := X_prime
  have hst : ¬ s ∣ t := by simp [s, t, X_dvd_X]
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨n, hn⟩ := Localization.awayMap_injective_iff.mp hs.1 a ha
    exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ hsprime.ne_zero)
  have hsurj : Function.Surjective g := by
    intro w
    obtain ⟨c, m, hc⟩ := Localization.awayMap_surjective_iff.mp hs.2 w
    obtain ⟨d, n, hd⟩ := Localization.awayMap_surjective_iff.mp ht.2 w
    have he : c * t ^ n = s ^ m * d := hinj (by
      simp only [map_mul, map_pow, hc, hd]
      ring)
    have hh : s ^ m ∣ c := hsprime.pow_dvd_of_dvd_mul_right m
      (fun h ↦ hst (hsprime.dvd_of_dvd_pow h)) ⟨d, he⟩
    obtain ⟨b, hb⟩ := hh
    have hd' : d = t ^ n * b := by
      apply mul_left_cancel₀ (pow_ne_zero m hsprime.ne_zero)
      rw [← he, hb]
      ring
    have hc' : g s ^ m * (g b - w) = 0 := by
      rw [mul_sub, ← hc, hb, map_mul, map_pow, sub_self]
    have hd'' : g t ^ n * (g b - w) = 0 := by
      rw [mul_sub, ← hd, hd', map_mul, map_pow, sub_self]
    have htop : Ideal.span ({g s ^ m, g t ^ n} : Set B) = ⊤ := by
      by_contra h
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
      haveI : M.IsPrime := hM.isPrime
      let p : PrimeSpectrum B := ⟨M, inferInstance⟩
      have hp : (specMap g) p ∈ (D s ⊔ D t : (ofRing Base).Opens) :=
        by
          change (specMap g) p ∈ (D s ⊔ D t : (ofRing Base).Opens).carrier
          rw [← hset]
          exact Set.mem_range_self p
      change g s ∉ M ∨ g t ∉ M at hp
      exact hp.elim
        (fun hns ↦ hns (hM.isPrime.mem_of_pow_mem m (hle (Ideal.subset_span (by simp)))))
        (fun hnt ↦ hnt (hM.isPrime.mem_of_pow_mem n (hle (Ideal.subset_span (by simp)))))
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp ((Ideal.eq_top_iff_one _).mp htop)
    refine ⟨b, sub_eq_zero.mp ?_⟩
    calc
      g b - w = (u * g s ^ m + v * g t ^ n) * (g b - w) := by rw [huv, one_mul]
      _ = 0 := by rw [add_mul, mul_assoc, hc', mul_assoc, hd'', mul_zero, mul_zero, add_zero]
  let q := RingEquiv.ofBijective g ⟨hinj, hsurj⟩
  have hfull : Set.range (specMap g) = Set.univ :=
    Set.range_eq_univ.mpr (specIso q).hom.surjective
  let origin : PrimeSpectrum Base := ⟨RingHom.ker (aeval (fun _ : Fin 2 ↦ (0 : ℂ))).toRingHom,
    RingHom.ker_isPrime _⟩
  have hno : origin ∉ (D s ⊔ D t : (ofRing Base).Opens) := by
    change ¬ ((aeval (fun _ : Fin 2 ↦ (0 : ℂ))) s ≠ 0 ∨
      (aeval (fun _ : Fin 2 ↦ (0 : ℂ))) t ≠ 0)
    simp [s, t]
  apply hno
  change origin ∈ (D s ⊔ D t : (ofRing Base).Opens).carrier
  rw [← hset, hfull]
  exact Set.mem_univ _

private def zeroSection : ofRing Base ⟶ ofRing (Coord s t) :=
  specMap (send s t (0 : Base) 0 0 (by simp)).toRingHom

private lemma source_not_affine : ¬ IsAffine source := by
  intro hs
  haveI : IsAffine source := hs
  let W := pullback (openSet s t).ι zeroSection
  let j : W ⟶ ofRing Base := pullback.snd _ _
  haveI : IsAffine W := isAffine_of_isAffineHom j
  have hr : Set.range j = (D s ⊔ D t : (ofRing Base).Opens).carrier := by
    rw [IsOpenImmersion.range_pullbackSnd, Scheme.Opens.opensRange_ι]
    change (zeroSection ⁻¹ᵁ openSet s t).carrier = _
    have he : zeroSection ⁻¹ᵁ openSet s t = D s ⊔ D t := by
      simp only [zeroSection, openSet, Scheme.Hom.preimage_sup, specMap_preimageD]
      simp [send_coord]
      exact sup_bot_eq _
    exact congrArg TopologicalSpace.Opens.carrier he
  exact punctured_not_affine j hr inferInstance

end

end OMA.P_mo_471760

open OMA.P_mo_471760 OMA.S_mo_471760 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471760.main) := by
  intro h
  obtain ⟨N, ⟨e⟩⟩ := h 2 source projection projection_smooth
    (fun p ↦ ⟨2, projection_fiber p⟩)
  haveI : IsAffine (affineSpace (CommRingCat.of ℂ) (2 + N)) :=
    inferInstanceAs (IsAffine (Spec _))
  exact source_not_affine ((IsAffine.iff_of_isIso e.hom).mpr inferInstance)
