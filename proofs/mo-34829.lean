import OMAStatements.S_mo_34829
import Mathlib

/-!
# Base ring and punctured `ℙ¹` over `k[t, ε]/(ε², tε)` for `mo-34829`

Constructs `R := K[t, ε] / (ε^2, t ε)` (with `K := ULift.{u} ℚ`), the
topologically dense basic open `U = D(t) ⊆ S = Spec R`, the projective line
`P1 = Proj (MvPolynomial (Fin 2) R)` over `S`, the two affine charts
`chart0 : Spec R[x] ⟶ P1` (`D_+(X_1)`) and `chart1 : Spec R_t[y] ⟶ P1`
(`D_+(t X_0)`), and the open subscheme `X = D_+(X_1) ∪ D_+(t X_0) ⊆ P1`.
-/

namespace OMA.P_mo_34829

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

universe u

abbrev K : Type u := ULift.{u} ℚ

/-- The base ring `R = K[t, ε] / (ε², t ε)` represented directly as `K[t] × K` with
`(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, a₁(0) * b₂ + a₂(0) * b₁)`. -/
structure R : Type u where
  a : Polynomial K.{u}
  b : K.{u}

lemma R.ext_iff {x y : R.{u}} : x = y ↔ x.a = y.a ∧ x.b = y.b :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨ha, hb⟩ => by cases x; cases y; congr⟩

noncomputable instance instCommRingR : CommRing R.{u} where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b⟩
  neg x := ⟨-x.a, -x.b⟩
  sub x y := ⟨x.a - y.a, x.b - y.b⟩
  mul x y := ⟨x.a * y.a, x.a.eval 0 * y.b + y.a.eval 0 * x.b⟩
  nsmul n x := ⟨n • x.a, n • x.b⟩
  zsmul n x := ⟨n • x.a, n • x.b⟩
  add_assoc _ _ _ := R.ext_iff.mpr ⟨add_assoc _ _ _, add_assoc _ _ _⟩
  zero_add _ := R.ext_iff.mpr ⟨zero_add _, zero_add _⟩
  add_zero _ := R.ext_iff.mpr ⟨add_zero _, add_zero _⟩
  add_comm _ _ := R.ext_iff.mpr ⟨add_comm _ _, add_comm _ _⟩
  neg_add_cancel _ := R.ext_iff.mpr ⟨neg_add_cancel _, neg_add_cancel _⟩
  sub_eq_add_neg _ _ := R.ext_iff.mpr ⟨sub_eq_add_neg _ _, sub_eq_add_neg _ _⟩
  nsmul_zero _ := R.ext_iff.mpr ⟨zero_nsmul _, zero_nsmul _⟩
  nsmul_succ _ _ := R.ext_iff.mpr ⟨succ_nsmul _ _, succ_nsmul _ _⟩
  zsmul_zero' _ := R.ext_iff.mpr ⟨zero_zsmul _, zero_zsmul _⟩
  zsmul_succ' n _ := R.ext_iff.mpr ⟨SubNegMonoid.zsmul_succ' n _, SubNegMonoid.zsmul_succ' n _⟩
  zsmul_neg' n _ := R.ext_iff.mpr ⟨SubNegMonoid.zsmul_neg' n _, SubNegMonoid.zsmul_neg' n _⟩
  left_distrib x y z := R.ext_iff.mpr ⟨mul_add _ _ _, by
    change x.a.eval 0 * (y.b + z.b) + (y.a + z.a).eval 0 * x.b =
      (x.a.eval 0 * y.b + y.a.eval 0 * x.b) + (x.a.eval 0 * z.b + z.a.eval 0 * x.b)
    rw [Polynomial.eval_add]; ring⟩
  right_distrib x y z := R.ext_iff.mpr ⟨add_mul _ _ _, by
    change (x.a + y.a).eval 0 * z.b + z.a.eval 0 * (x.b + y.b) =
      (x.a.eval 0 * z.b + z.a.eval 0 * x.b) + (y.a.eval 0 * z.b + z.a.eval 0 * y.b)
    rw [Polynomial.eval_add]; ring⟩
  zero_mul x := R.ext_iff.mpr ⟨zero_mul _, by
    change (0 : Polynomial K.{u}).eval 0 * x.b + x.a.eval 0 * 0 = 0; simp⟩
  mul_zero x := R.ext_iff.mpr ⟨mul_zero _, by
    change x.a.eval 0 * 0 + (0 : Polynomial K.{u}).eval 0 * x.b = 0; simp⟩
  mul_assoc x y z := R.ext_iff.mpr ⟨mul_assoc _ _ _, by
    change (x.a * y.a).eval 0 * z.b + z.a.eval 0 * (x.a.eval 0 * y.b + y.a.eval 0 * x.b) =
      x.a.eval 0 * (y.a.eval 0 * z.b + z.a.eval 0 * y.b) + (y.a * z.a).eval 0 * x.b
    simp only [Polynomial.eval_mul]; ring⟩
  one_mul x := R.ext_iff.mpr ⟨one_mul _, by
    change (1 : Polynomial K.{u}).eval 0 * x.b + x.a.eval 0 * 0 = x.b; simp⟩
  mul_one x := R.ext_iff.mpr ⟨mul_one _, by
    change x.a.eval 0 * 0 + (1 : Polynomial K.{u}).eval 0 * x.b = x.b; simp⟩
  mul_comm x y := R.ext_iff.mpr ⟨mul_comm _ _, by
    change x.a.eval 0 * y.b + y.a.eval 0 * x.b = y.a.eval 0 * x.b + x.a.eval 0 * y.b; ring⟩

noncomputable instance instAlgebraKR : Algebra K.{u} R.{u} :=
  RingHom.toAlgebra
    { toFun := fun c => ⟨Polynomial.C c, 0⟩
      map_one' := R.ext_iff.mpr ⟨map_one _, rfl⟩
      map_mul' := fun a b => R.ext_iff.mpr ⟨map_mul _ _ _, by
        change (0 : K.{u}) = (Polynomial.C a).eval 0 * 0 + (Polynomial.C b).eval 0 * 0; simp⟩
      map_zero' := R.ext_iff.mpr ⟨map_zero _, rfl⟩
      map_add' := fun a b => R.ext_iff.mpr ⟨map_add _ _ _, by
        change (0 : K.{u}) = 0 + 0; simp⟩ }

noncomputable def tElem : R.{u} := ⟨Polynomial.X, 0⟩
noncomputable def eElem : R.{u} := ⟨0, 1⟩

lemma eElem_sq : (eElem.{u}) ^ 2 = 0 := by
  rw [pow_two]
  exact R.ext_iff.mpr ⟨by change (0 : Polynomial K.{u}) * 0 = 0; ring,
    by change (0 : Polynomial K.{u}).eval 0 * 1 + (0 : Polynomial K.{u}).eval 0 * 1 = 0; simp⟩

lemma tElem_mul_eElem : tElem.{u} * eElem.{u} = 0 :=
  R.ext_iff.mpr ⟨by change Polynomial.X * 0 = 0; ring, by change (Polynomial.X : Polynomial K.{u}).eval 0 * 1 + (0 : Polynomial K.{u}).eval 0 * 0 = 0; simp⟩

lemma eElem_ne_zero : eElem.{u} ≠ 0 :=
  fun h => one_ne_zero (congrArg (fun r : R.{u} => r.b.down) h)

/-- Projection `R →+* K[t]` killing `ε`. -/
def toPoly : R.{u} →+* Polynomial K.{u} where
  toFun r := r.a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma mem_ker_toPoly_iff (r : R.{u}) :
    r ∈ RingHom.ker toPoly.{u} ↔ ∃ c : K.{u}, r = algebraMap K.{u} R.{u} c * eElem.{u} := by
  constructor
  · intro hr
    refine ⟨r.b, R.ext_iff.mpr ⟨?_, ?_⟩⟩
    · change r.a = Polynomial.C r.b * 0; simp [show r.a = 0 from hr]
    · change r.b = (Polynomial.C r.b).eval 0 * 1 + (0 : Polynomial K.{u}).eval 0 * 0; simp
  · rintro ⟨c, rfl⟩
    change Polynomial.C c * 0 = 0; simp

lemma tElem_not_mem_ker_toPoly : tElem.{u} ∉ RingHom.ker toPoly.{u} :=
  Polynomial.X_ne_zero

instance instIsNoetherianRingR : IsNoetherianRing R.{u} := by
  let φ : MvPolynomial (Fin 2) K.{u} →ₐ[K.{u}] R.{u} := MvPolynomial.aeval ![tElem.{u}, eElem.{u}]
  have hsurj : Function.Surjective φ.toRingHom := by
    rintro ⟨q, c⟩
    have hq : ∀ f : Polynomial K.{u}, ∃ p : MvPolynomial (Fin 2) K.{u}, φ p = ⟨f, 0⟩ := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ =>
        obtain ⟨p₁, hp₁⟩ := h₁; obtain ⟨p₂, hp₂⟩ := h₂
        exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]; exact R.ext_iff.mpr ⟨rfl, add_zero _⟩⟩
      | monomial n a =>
        refine ⟨C a * MvPolynomial.X 0 ^ n, ?_⟩
        rw [map_mul, map_pow, show φ (C a) = algebraMap K.{u} R.{u} a from φ.commutes a]
        have hpow : ∀ k : ℕ, (tElem.{u} ^ k : R.{u}) = ⟨Polynomial.X ^ k, 0⟩ := by
          intro k
          induction k with
          | zero => exact R.ext_iff.mpr ⟨rfl, rfl⟩
          | succ k ih =>
            rw [pow_succ, ih]
            exact R.ext_iff.mpr ⟨(pow_succ _ _).symm, by
              change (Polynomial.X ^ k : Polynomial K.{u}).eval 0 * 0 +
                (Polynomial.X : Polynomial K.{u}).eval 0 * 0 = 0; simp⟩
        rw [show φ (MvPolynomial.X 0) = tElem.{u} by simp [φ], hpow n]
        exact R.ext_iff.mpr ⟨Polynomial.C_mul_X_pow_eq_monomial, by
          change (Polynomial.C a).eval 0 * 0 + (Polynomial.X ^ n).eval 0 * 0 = 0; simp⟩
    obtain ⟨p, hp⟩ := hq q
    refine ⟨p + C c * MvPolynomial.X 1, ?_⟩
    change φ (p + C c * MvPolynomial.X 1) = ⟨q, c⟩
    rw [map_add, hp, map_mul, show φ (C c) = algebraMap K.{u} R.{u} c from φ.commutes c,
      show φ (MvPolynomial.X 1) = eElem.{u} by simp [φ]]
    exact R.ext_iff.mpr ⟨by change q + Polynomial.C c * 0 = q; simp,
      by change 0 + ((Polynomial.C c).eval 0 * 1 + (0 : Polynomial K.{u}).eval 0 * 0) = c; simp⟩
  exact isNoetherianRing_of_surjective _ _ φ.toRingHom hsurj

/-- Localization `R_t` (isomorphic to `K[t, t⁻¹]`). -/
abbrev Rt : Type u := Localization.Away tElem.{u}

lemma eElem_zero_in_Rt : algebraMap R.{u} Rt.{u} eElem.{u} = 0 := by
  have hu : IsUnit (algebraMap R.{u} Rt.{u} tElem.{u}) :=
    IsLocalization.Away.algebraMap_isUnit tElem.{u}
  have hm : algebraMap R.{u} Rt.{u} tElem.{u} * algebraMap R.{u} Rt.{u} eElem.{u} = 0 := by
    rw [← map_mul, tElem_mul_eElem, map_zero]
  exact hu.mul_right_eq_zero.mp hm

/-- Base scheme `S = Spec R`, dense open `U = D(t) = Spec R_t`, affine line `Y = Spec R[w]`. -/
noncomputable abbrev S : Scheme.{u} := Spec (.of R.{u})
noncomputable abbrev U : Scheme.{u} := Spec (.of Rt.{u})
noncomputable abbrev Y : Scheme.{u} := Spec (.of (Polynomial R.{u}))

noncomputable def i : U.{u} ⟶ S.{u} :=
  Spec.map (CommRingCat.ofHom (algebraMap R.{u} Rt.{u}))

noncomputable def p : Y.{u} ⟶ S.{u} :=
  Spec.map (CommRingCat.ofHom (algebraMap R.{u} (Polynomial R.{u})))

instance instIsOpenImmersionI : IsOpenImmersion i.{u} :=
  IsOpenImmersion.of_isLocalization (R := R.{u}) (S := Rt.{u}) tElem.{u}

lemma denseRange_i : DenseRange i.{u} := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  let p0 : PrimeSpectrum R.{u} := ⟨RingHom.ker toPoly.{u}, RingHom.ker_isPrime _⟩
  have hp0_mem : p0 ∈ Set.range i.{u} := by
    have hr : Set.range i.{u} = ((PrimeSpectrum.basicOpen tElem.{u} : TopologicalSpace.Opens (PrimeSpectrum R.{u})) : Set (PrimeSpectrum R.{u})) := by
      rw [show i.{u} = Spec.map (CommRingCat.ofHom (algebraMap R.{u} Rt.{u})) from rfl]
      exact PrimeSpectrum.localization_away_comap_range Rt.{u} tElem.{u}
    rw [hr]
    exact tElem_not_mem_ker_toPoly.{u}
  intro q
  have hle : p0.asIdeal ≤ q.asIdeal := by
    intro r hr
    obtain ⟨c, rfl⟩ := (mem_ker_toPoly_iff.{u} r).mp hr
    have he : eElem.{u} ∈ q.asIdeal :=
      q.isPrime.mem_of_pow_mem 2 (by rw [eElem_sq]; exact q.asIdeal.zero_mem)
    exact q.asIdeal.mul_mem_left _ he
  have hspec : p0 ⤳ q := (PrimeSpectrum.le_iff_specializes p0 q).mp hle
  exact hspec.mem_closed isClosed_closure (subset_closure hp0_mem)

/-- Projective line `P¹_S = Proj (R[X₀, X₁])`. -/
noncomputable instance instGradedPoly2 :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) R.{u}) :=
  MvPolynomial.gradedAlgebra

noncomputable abbrev projRing : Type u := MvPolynomial (Fin 2) R.{u}
noncomputable abbrev projGrad : ℕ → Submodule R.{u} projRing.{u} :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R.{u}

noncomputable abbrev P1 : Scheme.{u} := Proj projGrad.{u}

lemma projDeg0_bijective :
    Function.Bijective (fun r : R.{u} =>
      (⟨C r, MvPolynomial.isHomogeneous_C (Fin 2) r⟩ : projGrad.{u} 0)) := by
  constructor
  · intro a b h
    exact MvPolynomial.C_injective (Fin 2) R.{u} (congrArg Subtype.val h)
  · rintro ⟨q, hq⟩
    have hd : q.totalDegree = 0 := Nat.eq_zero_of_le_zero hq.totalDegree_le
    refine ⟨MvPolynomial.coeff 0 q, Subtype.ext ?_⟩
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd).symm

noncomputable def projDeg0Equiv : R.{u} ≃+* projGrad.{u} 0 :=
  RingEquiv.ofBijective
    ({ toFun := fun r => ⟨C r, MvPolynomial.isHomogeneous_C (Fin 2) r⟩
       map_one' := Subtype.ext (map_one C)
       map_mul' := fun a b => Subtype.ext (map_mul C a b)
       map_zero' := Subtype.ext (map_zero C)
       map_add' := fun a b => Subtype.ext (map_add C a b) } : R.{u} →+* projGrad.{u} 0)
    projDeg0_bijective.{u}

noncomputable def zeroIso : Spec (.of (projGrad.{u} 0)) ≅ S.{u} :=
  Scheme.Spec.mapIso projDeg0Equiv.{u}.toCommRingCatIso.op

noncomputable def p1Hom : P1.{u} ⟶ S.{u} :=
  Proj.toSpecZero projGrad.{u} ≫ zeroIso.{u}.hom

lemma projRing_finiteType_over_zero :
    Algebra.FiniteType (projGrad.{u} 0) projRing.{u} := by
  classical
  refine ⟨⟨{X 0, X 1}, ?_⟩⟩
  rw [eq_top_iff]
  intro q _
  induction q using MvPolynomial.induction_on with
  | C r =>
    exact Subalgebra.algebraMap_mem _
      (⟨C r, MvPolynomial.isHomogeneous_C (Fin 2) r⟩ : projGrad.{u} 0)
  | add q₁ q₂ h₁ h₂ => exact Subalgebra.add_mem _ (h₁ trivial) (h₂ trivial)
  | mul_X q i hq =>
    refine Subalgebra.mul_mem _ (hq trivial) (Algebra.subset_adjoin ?_)
    fin_cases i <;> simp

instance instIsProperP1Hom : IsProper p1Hom.{u} := by
  have := projRing_finiteType_over_zero.{u}
  have : IsProper (Proj.toSpecZero projGrad.{u}) := inferInstance
  have : IsProper zeroIso.{u}.hom := inferInstance
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

instance instLocallyOfFinitePresentationP1Hom : LocallyOfFinitePresentation p1Hom.{u} := by
  have : LocallyOfFiniteType p1Hom.{u} := inferInstance
  exact inferInstance

/-- Homogeneous generators `X₁` and `t · X₀`. -/
noncomputable def x0P : projRing.{u} := X 0
noncomputable def x1P : projRing.{u} := X 1
noncomputable def tx0P : projRing.{u} := C tElem.{u} * X 0

lemma x0P_mem : x0P.{u} ∈ projGrad.{u} 1 := MvPolynomial.isHomogeneous_X R.{u} 0
lemma x1P_mem : x1P.{u} ∈ projGrad.{u} 1 := MvPolynomial.isHomogeneous_X R.{u} 1
lemma tx0P_mem : tx0P.{u} ∈ projGrad.{u} 1 := by
  have h := (MvPolynomial.isHomogeneous_C (Fin 2) tElem.{u}).mul (MvPolynomial.isHomogeneous_X R.{u} 0)
  simpa [tx0P] using h

/-- Open subscheme `X = D_+(X₁) ∪ D_+(t X₀) ⊆ P¹_S`. -/
noncomputable def W0 : P1.{u}.Opens := Proj.basicOpen projGrad.{u} x1P.{u}
noncomputable def W1 : P1.{u}.Opens := Proj.basicOpen projGrad.{u} tx0P.{u}
noncomputable def W : P1.{u}.Opens := W0.{u} ⊔ W1.{u}

noncomputable abbrev X : Scheme.{u} := W.{u}.toScheme
noncomputable def ιX : X.{u} ⟶ P1.{u} := W.{u}.ι
noncomputable def f : X.{u} ⟶ S.{u} := ιX.{u} ≫ p1Hom.{u}

/-! ### Explicit affine ring equivalences for `D_+(X₁)` and `D_+(t X₀)` -/

private lemma pow_mem_pow {A : Type*} [CommRing A] (d : A) (n : ℕ) :
    d ^ n ∈ Submonoid.powers d :=
  (Submonoid.mem_powers_iff (d ^ n) d).mpr ⟨n, rfl⟩

noncomputable instance instAlgebraRAway (d : projRing.{u}) :
    Algebra R.{u} (HomogeneousLocalization.Away projGrad.{u} d) :=
  ((HomogeneousLocalization.fromZeroRingHom projGrad.{u} (Submonoid.powers d)).comp
    projDeg0Equiv.{u}.toRingHom).toAlgebra

noncomputable def mkAway (d : projRing.{u}) (hd : d ∈ projGrad.{u} 1)
    (n : ℕ) (num : projRing.{u}) (hnum : num ∈ projGrad.{u} n) :
    HomogeneousLocalization.Away projGrad.{u} d :=
  HomogeneousLocalization.Away.mk projGrad.{u} hd n num (by simpa using hnum)

private lemma isUnit_inv_val_eq {A : Type*} [CommRing A] {a b : A} (ha : IsUnit a)
    (h : a * b = 1) : ((ha.unit⁻¹ : Aˣ) : A) = b :=
  ha.mul_left_cancel (ha.mul_val_inv.trans h.symm)

private lemma algebraMap_away_val (d : projRing.{u}) (r : R.{u}) :
    (algebraMap R.{u} (HomogeneousLocalization.Away projGrad.{u} d) r).val =
      Localization.mk (C r) ⟨1, Submonoid.one_mem _⟩ :=
  HomogeneousLocalization.val_mk _

private lemma monomial_mem_projGrad (n : ℕ) (m : Fin 2 →₀ ℕ) (a : R.{u})
    (h : m 0 + m 1 = n) : monomial m a ∈ projGrad.{u} n := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  have hm : (monomial m a : projRing.{u}).IsHomogeneous (m.sum fun _ k => k) :=
    MvPolynomial.isHomogeneous_monomial a rfl
  have hs : (m.sum fun _ k => k) = n := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; exact h
  rwa [hs] at hm

noncomputable def evalAwayHom {A : Type u} [CommRing A] [Algebra R.{u} A]
    (a b : A) (d : projRing.{u})
    (hd : IsUnit (MvPolynomial.aeval (![a, b] : Fin 2 → A) d)) :
    HomogeneousLocalization.Away projGrad.{u} d →ₐ[R.{u}] A := by
  let ev : projRing.{u} →+* A := (MvPolynomial.aeval (![a, b] : Fin 2 → A)).toRingHom
  let lift : Localization.Away d →+* A := IsLocalization.Away.lift d (g := ev) hd
  refine
    { toRingHom := lift.comp
        { toFun := HomogeneousLocalization.val
          map_one' := HomogeneousLocalization.val_one
          map_mul' := fun x y => HomogeneousLocalization.val_mul x y
          map_zero' := HomogeneousLocalization.val_zero
          map_add' := fun x y => HomogeneousLocalization.val_add x y }
      commutes' := fun r => by
        change lift (algebraMap R.{u} (HomogeneousLocalization.Away projGrad.{u} d) r).val =
          algebraMap R.{u} A r
        rw [algebraMap_away_val,
          show Localization.mk (C r) ⟨1, Submonoid.one_mem (Submonoid.powers d)⟩ =
            Localization.mk (C r) 1 from rfl,
          Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
        exact (MvPolynomial.aeval (![a, b] : Fin 2 → A)).commutes r }

lemma evalAwayHom_mk {A : Type u} [CommRing A] [Algebra R.{u} A]
    (a b : A) (d : projRing.{u}) (hd_deg : d ∈ projGrad.{u} 1)
    (hd : IsUnit (MvPolynomial.aeval (![a, b] : Fin 2 → A) d))
    (n : ℕ) (num : projRing.{u}) (hnum : num ∈ projGrad.{u} n) :
    evalAwayHom a b d hd (mkAway d hd_deg n num hnum) =
      MvPolynomial.aeval (![a, b] : Fin 2 → A) num *
        (((hd.pow n).unit⁻¹ : Aˣ) : A) := by
  let ev : projRing.{u} →+* A := (MvPolynomial.aeval (![a, b] : Fin 2 → A)).toRingHom
  let lift : Localization.Away d →+* A := IsLocalization.Away.lift d (g := ev) hd
  have hval : (mkAway d hd_deg n num hnum).val =
      Localization.mk num ⟨d ^ n, pow_mem_pow d n⟩ := by
    rw [mkAway, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := projGrad.{u})]
  change lift (mkAway d hd_deg n num hnum).val = _
  rw [hval, show Localization.mk num ⟨d ^ n, pow_mem_pow d n⟩ =
    Localization.mk num 1 * Localization.mk 1 ⟨d ^ n, pow_mem_pow d n⟩ by
      rw [Localization.mk_mul, mul_one, one_mul],
    map_mul, Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
  have hinv : lift (Localization.mk 1 ⟨d ^ n, pow_mem_pow d n⟩) =
      (((hd.pow n).unit⁻¹ : Aˣ) : A) := by
    have hm : ev d ^ n * lift (Localization.mk 1 ⟨d ^ n, pow_mem_pow d n⟩) = 1 := by
      have h1 : Localization.mk (d ^ n) (1 : Submonoid.powers d) *
          Localization.mk 1 ⟨d ^ n, pow_mem_pow d n⟩ = 1 := by
        rw [Localization.mk_mul, mul_one, one_mul]
        exact Localization.mk_self (⟨d ^ n, pow_mem_pow d n⟩ : Submonoid.powers d)
      have h2 := congrArg lift h1
      rw [map_mul, map_one, Localization.mk_one_eq_algebraMap,
        IsLocalization.Away.lift_eq, map_pow] at h2
      exact h2
    exact (isUnit_inv_val_eq (hd.pow n) hm).symm
  rw [hinv]; rfl

lemma hom_ext_away {A : Type u} [CommRing A] [Algebra R.{u} A]
    (d : projRing.{u}) (hd_deg : d ∈ projGrad.{u} 1)
    {φ ψ : HomogeneousLocalization.Away projGrad.{u} d →ₐ[R.{u}] A}
    (h0 : φ (mkAway d hd_deg 1 x0P.{u} x0P_mem) = ψ (mkAway d hd_deg 1 x0P.{u} x0P_mem))
    (h1 : φ (mkAway d hd_deg 1 x1P.{u} x1P_mem) = ψ (mkAway d hd_deg 1 x1P.{u} x1P_mem)) :
    φ = ψ := by
  apply AlgHom.ext
  intro z
  obtain ⟨n, num, hnum, rfl⟩ := HomogeneousLocalization.Away.mk_surjective projGrad.{u} hd_deg z
  change φ (mkAway d hd_deg n num (by simpa using hnum)) =
    ψ (mkAway d hd_deg n num (by simpa using hnum))
  have hmon : ∀ (m : Fin 2 →₀ ℕ) (a : R.{u}) (hsum : m 0 + m 1 = n),
      φ (mkAway d hd_deg n (monomial m a) (monomial_mem_projGrad n m a hsum)) =
      ψ (mkAway d hd_deg n (monomial m a) (monomial_mem_projGrad n m a hsum)) := by
    intro m a hsum
    have hfac : mkAway d hd_deg n (monomial m a) (monomial_mem_projGrad n m a hsum) =
      algebraMap R.{u} _ a *
        (mkAway d hd_deg 1 x0P.{u} x0P_mem) ^ (m 0) *
        (mkAway d hd_deg 1 x1P.{u} x1P_mem) ^ (m 1) := by
      apply HomogeneousLocalization.val_injective (Submonoid.powers d)
      have hLHS : (mkAway d hd_deg n (monomial m a) (monomial_mem_projGrad n m a hsum)).val =
          Localization.mk (monomial m a) ⟨d ^ n, pow_mem_pow d n⟩ := by
        rw [mkAway, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := projGrad.{u})]
      have hX0 : (mkAway d hd_deg 1 x0P.{u} x0P_mem).val =
          Localization.mk x0P.{u} ⟨d ^ 1, pow_mem_pow d 1⟩ := by
        rw [mkAway, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := projGrad.{u})]
      have hX1 : (mkAway d hd_deg 1 x1P.{u} x1P_mem).val =
          Localization.mk x1P.{u} ⟨d ^ 1, pow_mem_pow d 1⟩ := by
        rw [mkAway, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := projGrad.{u})]
      have hA : (algebraMap R.{u} (HomogeneousLocalization.Away projGrad.{u} d) a).val =
          Localization.mk (C a) ⟨1, Submonoid.one_mem _⟩ := algebraMap_away_val d a
      rw [hLHS, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul,
        HomogeneousLocalization.val_pow, HomogeneousLocalization.val_pow, hA, hX0, hX1,
        Localization.mk_pow, Localization.mk_pow, Localization.mk_mul, Localization.mk_mul]
      refine congrArg₂ Localization.mk ?_ (Subtype.ext ?_)
      · have hmeq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
          ext i; fin_cases i <;> simp
        rw [hmeq, monomial_eq, Finsupp.prod_add_index' (by simp) (by intro _ _ _; rw [pow_add]),
          Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
        simp only [x0P, x1P, mul_assoc, Finsupp.coe_add, Pi.add_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      · simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_one, one_mul, ← pow_add, hsum]
    rw [hfac, map_mul, map_mul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
      map_pow, map_pow, map_pow, map_pow, h0, h1]
  have hnum' : num.IsHomogeneous n :=
    (MvPolynomial.mem_homogeneousSubmodule n num).mp (by simpa using hnum)
  have hdeg_of_mem : ∀ m ∈ num.support, m 0 + m 1 = n := by
    intro m hm
    have h1 := hnum' (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two] at h1
    simpa using h1
  have hsum_eq : num = ∑ m ∈ num.support, monomial m (MvPolynomial.coeff m num) :=
    MvPolynomial.as_sum num
  have hmk_sum : mkAway d hd_deg n num (by simpa using hnum) =
      ∑ m ∈ num.support.attach,
        mkAway d hd_deg n (monomial m.1 (MvPolynomial.coeff m.1 num))
          (monomial_mem_projGrad n m.1 _ (hdeg_of_mem m.1 m.2)) := by
    apply HomogeneousLocalization.val_injective (Submonoid.powers d)
    have hval_sum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → projRing.{u})
        (hg : ∀ m ∈ s, g m ∈ projGrad.{u} n),
        (∑ m ∈ s.attach, mkAway d hd_deg n (g m.1) (hg m.1 m.2)).val =
          Localization.mk (∑ m ∈ s, g m) ⟨d ^ n, pow_mem_pow d n⟩ := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.attach_empty, Finset.sum_empty, HomogeneousLocalization.val_zero]
        exact (Localization.mk_zero _).symm
      | insert a s ha ih =>
        have hstep : ∑ m ∈ (insert a s).attach, mkAway d hd_deg n (g m.1) (hg m.1 m.2) =
            mkAway d hd_deg n (g a) (hg a (Finset.mem_insert_self a s)) +
              ∑ m ∈ s.attach, mkAway d hd_deg n (g m.1) (hg m.1 (Finset.mem_insert_of_mem m.2)) := by
          rw [Finset.attach_insert, Finset.sum_insert (by simp [ha])]
          congr 1
          refine Finset.sum_image (f := fun m : {x // x ∈ insert a s} =>
            mkAway d hd_deg n (g m.1) (hg m.1 m.2)) ?_
          intro x _ y _ hxy
          exact Subtype.ext (congrArg (Subtype.val : {x // x ∈ insert a s} → _) hxy)
        rw [hstep, Finset.sum_insert ha, HomogeneousLocalization.val_add,
          mkAway, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := projGrad.{u}),
          ih (fun m hm => hg m (Finset.mem_insert_of_mem hm)), Localization.add_mk,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
        ring
    have hLHS : (mkAway d hd_deg n num (by simpa using hnum)).val =
        Localization.mk num ⟨d ^ n, pow_mem_pow d n⟩ := by
      rw [mkAway, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := projGrad.{u})]
    rw [hLHS, hval_sum num.support (fun m => monomial m (MvPolynomial.coeff m num))
      (fun m hm => monomial_mem_projGrad n m _ (hdeg_of_mem m hm))]
    exact congrArg (fun p => Localization.mk p ⟨d ^ n, pow_mem_pow d n⟩) hsum_eq
  rw [hmk_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => hmon m.1 _ (hdeg_of_mem m.1 m.2)

/-- `Away (X₁) ≃ₐ[R] R[x]`. -/
noncomputable def away1ToPoly :
    HomogeneousLocalization.Away projGrad.{u} x1P.{u} →ₐ[R.{u}] Polynomial R.{u} :=
  evalAwayHom Polynomial.X 1 x1P.{u} (by simp [x1P, isUnit_one])

noncomputable def polyToAway1 :
    Polynomial R.{u} →ₐ[R.{u}] HomogeneousLocalization.Away projGrad.{u} x1P.{u} :=
  Polynomial.aeval (mkAway x1P.{u} x1P_mem 1 x0P.{u} x0P_mem)

noncomputable def away1Equiv :
    HomogeneousLocalization.Away projGrad.{u} x1P.{u} ≃ₐ[R.{u}] Polynomial R.{u} :=
  AlgEquiv.ofAlgHom away1ToPoly.{u} polyToAway1.{u}
    (by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply, AlgHom.id_apply, polyToAway1, Polynomial.aeval_X,
        away1ToPoly, evalAwayHom_mk]
      have h1 := isUnit_inv_val_eq
        ((show IsUnit (MvPolynomial.aeval (![Polynomial.X, (1 : Polynomial R.{u})]) x1P.{u})
          by simp [x1P, isUnit_one]).pow 1) (b := (1 : Polynomial R.{u})) (by simp [x1P])
      rw [h1, mul_one]; simp [x0P])
    (by
      apply hom_ext_away x1P.{u} x1P_mem
      · rw [AlgHom.comp_apply, AlgHom.id_apply, away1ToPoly, evalAwayHom_mk]
        have h1 := isUnit_inv_val_eq
          ((show IsUnit (MvPolynomial.aeval (![Polynomial.X, (1 : Polynomial R.{u})]) x1P.{u})
            by simp [x1P, isUnit_one]).pow 1) (b := (1 : Polynomial R.{u})) (by simp [x1P])
        rw [h1, mul_one, show MvPolynomial.aeval (![Polynomial.X, (1 : Polynomial R.{u})]) x0P.{u} =
          Polynomial.X by simp [x0P], polyToAway1, Polynomial.aeval_X]
      · rw [AlgHom.comp_apply, AlgHom.id_apply, away1ToPoly, evalAwayHom_mk]
        have h1 := isUnit_inv_val_eq
          ((show IsUnit (MvPolynomial.aeval (![Polynomial.X, (1 : Polynomial R.{u})]) x1P.{u})
            by simp [x1P, isUnit_one]).pow 1) (b := (1 : Polynomial R.{u})) (by simp [x1P])
        rw [h1, mul_one, show MvPolynomial.aeval (![Polynomial.X, (1 : Polynomial R.{u})]) x1P.{u} =
          1 by simp [x1P], map_one]
        apply HomogeneousLocalization.val_injective (Submonoid.powers x1P.{u})
        rw [HomogeneousLocalization.val_one, mkAway, HomogeneousLocalization.Away.mk,
          HomogeneousLocalization.val_mk (𝒜 := projGrad.{u})]
        symm
        change Localization.mk x1P.{u} ⟨x1P.{u} ^ 1, _⟩ = 1
        have heq : (⟨x1P.{u} ^ 1, pow_mem_pow x1P.{u} 1⟩ : Submonoid.powers x1P.{u}) =
            ⟨x1P.{u}, Submonoid.mem_powers x1P.{u}⟩ := Subtype.ext (pow_one _)
        rw [heq]
        exact Localization.mk_self (⟨x1P.{u}, Submonoid.mem_powers x1P.{u}⟩ : Submonoid.powers x1P.{u}))

/-- `Away (t X₀) ≃ₐ[R] R_t[y]`. -/
noncomputable def awayTX0ToPoly :
    HomogeneousLocalization.Away projGrad.{u} tx0P.{u} →ₐ[R.{u}] Polynomial Rt.{u} :=
  evalAwayHom 1 Polynomial.X tx0P.{u} (by
    have hu : IsUnit (algebraMap R.{u} Rt.{u} tElem.{u}) :=
      IsLocalization.Away.algebraMap_isUnit tElem.{u}
    simpa [tx0P, Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply R.{u} Rt.{u} (Polynomial Rt.{u})] using
      hu.map Polynomial.C)

noncomputable def invTInAwayTX0 : HomogeneousLocalization.Away projGrad.{u} tx0P.{u} :=
  mkAway tx0P.{u} tx0P_mem 1 x0P.{u} x0P_mem

lemma t_mul_invT_eq_one :
    algebraMap R.{u} (HomogeneousLocalization.Away projGrad.{u} tx0P.{u}) tElem.{u} *
      invTInAwayTX0.{u} = 1 := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers tx0P.{u})
  rw [HomogeneousLocalization.val_mul, algebraMap_away_val, invTInAwayTX0, mkAway,
    HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := projGrad.{u}),
    HomogeneousLocalization.val_one, Localization.mk_mul]
  change Localization.mk (C tElem.{u} * MvPolynomial.X 0) ⟨1 * tx0P.{u} ^ 1, _⟩ = 1
  have hd : C tElem.{u} * MvPolynomial.X 0 = (1 * tx0P.{u} ^ 1 : projRing.{u}) := by simp [tx0P]
  rw [hd]
  exact Localization.mk_self (⟨1 * tx0P.{u} ^ 1, by
    simpa only [one_mul] using pow_mem_pow tx0P.{u} 1⟩ : Submonoid.powers tx0P.{u})

lemma isUnit_t_in_awayTX0 :
    IsUnit (algebraMap R.{u} (HomogeneousLocalization.Away projGrad.{u} tx0P.{u}) tElem.{u}) :=
  IsUnit.of_mul_eq_one invTInAwayTX0.{u} t_mul_invT_eq_one.{u}

noncomputable def rtToAwayTX0 :
    Rt.{u} →ₐ[R.{u}] HomogeneousLocalization.Away projGrad.{u} tx0P.{u} :=
  IsLocalization.liftAlgHom (M := Submonoid.powers tElem.{u}) (S := Rt.{u})
    (f := Algebra.ofId R.{u} (HomogeneousLocalization.Away projGrad.{u} tx0P.{u}))
    (by
      rintro ⟨_, k, rfl⟩
      change IsUnit (algebraMap R.{u} _ (tElem.{u} ^ k))
      rw [map_pow]
      exact (isUnit_t_in_awayTX0.{u}).pow k)

noncomputable def yInAwayTX0 : HomogeneousLocalization.Away projGrad.{u} tx0P.{u} :=
  mkAway tx0P.{u} tx0P_mem 1 (C tElem.{u} * MvPolynomial.X 1) (by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) tElem.{u}).mul
      (MvPolynomial.isHomogeneous_X R.{u} 1))

noncomputable def polyToAwayTX0 :
    Polynomial Rt.{u} →ₐ[R.{u}] HomogeneousLocalization.Away projGrad.{u} tx0P.{u} :=
  Polynomial.eval₂AlgHom rtToAwayTX0.{u} yInAwayTX0.{u} (fun _ => Commute.all _ _)

private lemma inv_t_in_polyRt :
    let ht : IsUnit (algebraMap R.{u} Rt.{u} tElem.{u}) :=
      IsLocalization.Away.algebraMap_isUnit tElem.{u}
    (((show IsUnit (MvPolynomial.aeval (![1, Polynomial.X]) tx0P.{u}) by
        simpa [tx0P, Polynomial.algebraMap_eq,
          IsScalarTower.algebraMap_apply R.{u} Rt.{u} (Polynomial Rt.{u})] using
          ht.map Polynomial.C).pow 1).unit⁻¹ : (Polynomial Rt.{u})ˣ).val =
      Polynomial.C ((ht.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) := by
  intro ht
  refine isUnit_inv_val_eq _ ?_
  have hval : MvPolynomial.aeval (![(1 : Polynomial Rt.{u}), Polynomial.X]) tx0P.{u} ^ 1 =
      Polynomial.C (algebraMap R.{u} Rt.{u} tElem.{u}) := by
    simp [tx0P, Polynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply R.{u} Rt.{u} (Polynomial Rt.{u})]
  rw [hval, ← map_mul, ht.mul_val_inv, map_one]

private lemma rtToAwayTX0_inv_t :
    rtToAwayTX0.{u} (((IsLocalization.Away.algebraMap_isUnit tElem.{u}).unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) =
      invTInAwayTX0.{u} := by
  have ht : IsUnit (algebraMap R.{u} Rt.{u} tElem.{u}) :=
    IsLocalization.Away.algebraMap_isUnit tElem.{u}
  have hm1 : algebraMap R.{u} _ tElem.{u} * rtToAwayTX0.{u} ((ht.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) = 1 := by
    rw [← rtToAwayTX0.{u}.commutes, ← map_mul, ht.mul_val_inv, map_one]
  exact isUnit_t_in_awayTX0.{u}.mul_left_cancel (hm1.trans t_mul_invT_eq_one.{u}.symm)

noncomputable def awayTX0Equiv :
    HomogeneousLocalization.Away projGrad.{u} tx0P.{u} ≃ₐ[R.{u}] Polynomial Rt.{u} :=
  AlgEquiv.ofAlgHom awayTX0ToPoly.{u} polyToAwayTX0.{u}
    (by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro z
        refine RingHom.congr_fun ?_ z
        apply IsLocalization.ringHom_ext (Submonoid.powers tElem.{u})
        apply RingHom.ext
        intro r
        change awayTX0ToPoly.{u} (polyToAwayTX0.{u} (Polynomial.C (algebraMap R.{u} Rt.{u} r))) =
          Polynomial.C (algebraMap R.{u} Rt.{u} r)
        simp only [polyToAwayTX0, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]
        change awayTX0ToPoly.{u} (rtToAwayTX0.{u} (algebraMap R.{u} Rt.{u} r)) =
          Polynomial.C (algebraMap R.{u} Rt.{u} r)
        rw [rtToAwayTX0.{u}.commutes r, AlgHom.commutes]
        rfl
      · rw [AlgHom.comp_apply, AlgHom.id_apply,
          show polyToAwayTX0.{u} Polynomial.X = yInAwayTX0.{u} by
            simp [polyToAwayTX0, Polynomial.eval₂AlgHom_apply]]
        rw [yInAwayTX0, awayTX0ToPoly, evalAwayHom_mk, inv_t_in_polyRt.{u}]
        have ht : IsUnit (algebraMap R.{u} Rt.{u} tElem.{u}) :=
          IsLocalization.Away.algebraMap_isUnit tElem.{u}
        have hv : MvPolynomial.aeval (![(1 : Polynomial Rt.{u}), Polynomial.X])
            (C tElem.{u} * MvPolynomial.X 1) =
            Polynomial.C (algebraMap R.{u} Rt.{u} tElem.{u}) * Polynomial.X := by
          simp [Polynomial.algebraMap_eq,
            IsScalarTower.algebraMap_apply R.{u} Rt.{u} (Polynomial Rt.{u})]
        rw [hv, mul_right_comm, ← map_mul, ht.mul_val_inv, map_one, one_mul])
    (by
      apply hom_ext_away tx0P.{u} tx0P_mem
      · rw [AlgHom.comp_apply, AlgHom.id_apply, awayTX0ToPoly, evalAwayHom_mk, inv_t_in_polyRt.{u},
          show MvPolynomial.aeval (![(1 : Polynomial Rt.{u}), Polynomial.X]) x0P.{u} = 1 by
            simp [x0P], one_mul]
        simp only [polyToAwayTX0, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]
        exact rtToAwayTX0_inv_t.{u}
      · rw [AlgHom.comp_apply, AlgHom.id_apply, awayTX0ToPoly, evalAwayHom_mk, inv_t_in_polyRt.{u},
          show MvPolynomial.aeval (![(1 : Polynomial Rt.{u}), Polynomial.X]) x1P.{u} = Polynomial.X by
            simp [x1P]]
        simp only [polyToAwayTX0, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_mul,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
        change yInAwayTX0.{u} *
          rtToAwayTX0.{u} (((IsLocalization.Away.algebraMap_isUnit tElem.{u}).unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) =
          mkAway tx0P.{u} tx0P_mem 1 x1P.{u} x1P_mem
        rw [rtToAwayTX0_inv_t.{u}]
        apply HomogeneousLocalization.val_injective (Submonoid.powers tx0P.{u})
        rw [HomogeneousLocalization.val_mul, yInAwayTX0, invTInAwayTX0, mkAway, mkAway, mkAway,
          HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.mk,
          HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := projGrad.{u}),
          HomogeneousLocalization.val_mk (𝒜 := projGrad.{u}),
          HomogeneousLocalization.val_mk (𝒜 := projGrad.{u}), Localization.mk_mul,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, pow_one, tx0P, x0P, x1P]
        change C tElem.{u} * MvPolynomial.X 0 * (C tElem.{u} * MvPolynomial.X 1 * MvPolynomial.X 0) =
          (C tElem.{u} * MvPolynomial.X 0 * (C tElem.{u} * MvPolynomial.X 0)) * MvPolynomial.X 1
        ring)

/-- Affine charts `Spec R[x] ⟶ P¹_S` and `Spec R_t[y] ⟶ P¹_S`. -/
noncomputable def chart0P : Spec (.of (Polynomial R.{u})) ⟶ P1.{u} :=
  Spec.map away1Equiv.{u}.toRingEquiv.toCommRingCatIso.hom ≫
    Proj.awayι projGrad.{u} x1P.{u} x1P_mem Nat.one_pos

noncomputable def chart1P : Spec (.of (Polynomial Rt.{u})) ⟶ P1.{u} :=
  Spec.map awayTX0Equiv.{u}.toRingEquiv.toCommRingCatIso.hom ≫
    Proj.awayι projGrad.{u} tx0P.{u} tx0P_mem Nat.one_pos

instance instIsOpenImmersionIX : IsOpenImmersion ιX.{u} :=
  inferInstanceAs (IsOpenImmersion W.{u}.ι)

instance instIsOpenImmersionChart0P : IsOpenImmersion chart0P.{u} := by
  dsimp only [chart0P]
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

instance instIsOpenImmersionChart1P : IsOpenImmersion chart1P.{u} := by
  dsimp only [chart1P]
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

lemma opensRange_chart0P : chart0P.{u}.opensRange = W0.{u} := by
  dsimp only [chart0P, W0]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

lemma opensRange_chart1P : chart1P.{u}.opensRange = W1.{u} := by
  dsimp only [chart1P, W1]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

lemma chart0P_comp_p1Hom :
    chart0P.{u} ≫ p1Hom.{u} = Spec.map (CommRingCat.ofHom (algebraMap R.{u} (Polynomial R.{u}))) := by
  dsimp only [chart0P, p1Hom, zeroIso]
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc,
    show (Scheme.Spec.mapIso projDeg0Equiv.{u}.toCommRingCatIso.op).hom =
      Spec.map projDeg0Equiv.{u}.toCommRingCatIso.hom from rfl,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  exact away1Equiv.{u}.commutes r

lemma chart1P_comp_p1Hom :
    chart1P.{u} ≫ p1Hom.{u} =
      Spec.map (CommRingCat.ofHom (algebraMap R.{u} (Polynomial Rt.{u}))) := by
  dsimp only [chart1P, p1Hom, zeroIso]
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc,
    show (Scheme.Spec.mapIso projDeg0Equiv.{u}.toCommRingCatIso.op).hom =
      Spec.map projDeg0Equiv.{u}.toCommRingCatIso.hom from rfl,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  exact awayTX0Equiv.{u}.commutes r

/-- Charts landing inside the open subscheme `X = W0 ⊔ W1`. -/
noncomputable def chart0 : Spec (.of (Polynomial R.{u})) ⟶ X.{u} :=
  IsOpenImmersion.lift ιX.{u} chart0P.{u} (by
    change (chart0P.{u}.opensRange : Set P1.{u}) ⊆ (ιX.{u}.opensRange : Set P1.{u})
    rw [show ιX.{u}.opensRange = W.{u} from Scheme.Opens.opensRange_ι W.{u},
      opensRange_chart0P]
    exact le_sup_left)

noncomputable def chart1 : Spec (.of (Polynomial Rt.{u})) ⟶ X.{u} :=
  IsOpenImmersion.lift ιX.{u} chart1P.{u} (by
    change (chart1P.{u}.opensRange : Set P1.{u}) ⊆ (ιX.{u}.opensRange : Set P1.{u})
    rw [show ιX.{u}.opensRange = W.{u} from Scheme.Opens.opensRange_ι W.{u},
      opensRange_chart1P]
    exact le_sup_right)

lemma chart0_comp_ιX : chart0.{u} ≫ ιX.{u} = chart0P.{u} := IsOpenImmersion.lift_fac _ _ _
lemma chart1_comp_ιX : chart1.{u} ≫ ιX.{u} = chart1P.{u} := IsOpenImmersion.lift_fac _ _ _

instance instIsOpenImmersionChart0 : IsOpenImmersion chart0.{u} := by
  have : IsOpenImmersion (chart0.{u} ≫ ιX.{u}) := by rw [chart0_comp_ιX]; exact inferInstance
  exact IsOpenImmersion.of_comp chart0.{u} ιX.{u}

instance instIsOpenImmersionChart1 : IsOpenImmersion chart1.{u} := by
  have : IsOpenImmersion (chart1.{u} ≫ ιX.{u}) := by rw [chart1_comp_ιX]; exact inferInstance
  exact IsOpenImmersion.of_comp chart1.{u} ιX.{u}

lemma chart0_comp_f :
    chart0.{u} ≫ f.{u} = Spec.map (CommRingCat.ofHom (algebraMap R.{u} (Polynomial R.{u}))) := by
  rw [f, ← Category.assoc, chart0_comp_ιX, chart0P_comp_p1Hom]

lemma chart1_comp_f :
    chart1.{u} ≫ f.{u} = Spec.map (CommRingCat.ofHom (algebraMap R.{u} (Polynomial Rt.{u}))) := by
  rw [f, ← Category.assoc, chart1_comp_ιX, chart1P_comp_p1Hom]

lemma opensRange_chart_sup : chart0.{u}.opensRange ⊔ chart1.{u}.opensRange = ⊤ := by
  ext x
  simp only [TopologicalSpace.Opens.coe_sup, Set.mem_union, TopologicalSpace.Opens.coe_top,
    Set.mem_univ, iff_true]
  have hx : ιX.{u} x ∈ W0.{u} ⊔ W1.{u} := by
    have hmem : ιX.{u} x ∈ ιX.{u}.opensRange := ⟨x, rfl⟩
    rwa [show ιX.{u}.opensRange = W.{u} from Scheme.Opens.opensRange_ι W.{u}] at hmem
  rcases hx with h0 | h1
  · rw [← opensRange_chart0P] at h0
    obtain ⟨z, hz⟩ := h0
    refine Or.inl ⟨z, ιX.{u}.isOpenEmbedding.injective ?_⟩
    exact (congrFun (congrArg (fun m : Spec (.of (Polynomial R.{u})) ⟶ P1.{u} => (m : _ → _))
      chart0_comp_ιX) z).trans hz
  · rw [← opensRange_chart1P] at h1
    obtain ⟨z, hz⟩ := h1
    refine Or.inr ⟨z, ιX.{u}.isOpenEmbedding.injective ?_⟩
    exact (congrFun (congrArg (fun m : Spec (.of (Polynomial Rt.{u})) ⟶ P1.{u} => (m : _ → _))
      chart1_comp_ιX) z).trans hz

end OMA.P_mo_34829

/-!
# Disproof of `mo-34829`

Exhibits the embedded-point base `S = Spec (K[t, ε]/(ε², tε))`, the
topologically dense basic open `U = D(t) ⟶ S`, the punctured projective line
`X = D_+(X₁) ∪ D_+(t X₀) ⊆ ℙ¹_S` (which is proper over `U`, flat, surjective,
separated, finitely presented, geometrically connected and geometrically
reduced over `S`), the affine line `Y = 𝔸¹_S`, and the morphism `g : X ⟶ Y`
defined by `w ↦ ε x` on `D_+(X₁)` and `w ↦ 0` on `D_+(t X₀)` (which agree on
the overlap because `t ε = 0`). Any factorization `g = f ≫ s` forces `ε = 0`.
-/

namespace OMA.P_mo_34829

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

/-! ### Helper for open-immersion pullback ranges -/

private lemma range_pullback_map_of_isOpenImmersion {V X S Y : Scheme.{u}}
    (m : V ⟶ X) [IsOpenImmersion m] (h : X ⟶ S) (y : Y ⟶ S) :
    let q : pullback (m ≫ h) y ⟶ pullback h y :=
      pullback.map (m ≫ h) y h y m (𝟙 Y) (𝟙 S) (by simp) (by simp)
    IsOpenImmersion q ∧ Set.range q = (pullback.fst h y) ⁻¹' Set.range m := by
  intro q
  have hpb : IsPullback q (pullback.fst (m ≫ h) y) (pullback.fst h y) m := by
    have hbot : IsPullback (pullback.snd h y) (pullback.fst h y) y h :=
      (IsPullback.of_hasPullback h y).flip
    have htot : IsPullback (q ≫ pullback.snd h y) (pullback.fst (m ≫ h) y) y (m ≫ h) := by
      have hq_snd : q ≫ pullback.snd h y = pullback.snd (m ≫ h) y := by
        simp only [q, pullback.lift_snd, Category.comp_id]
      rw [hq_snd]
      exact (IsPullback.of_hasPullback (m ≫ h) y).flip
    have hq_fst : q ≫ pullback.fst h y = pullback.fst (m ≫ h) y ≫ m := by
      simp only [q, pullback.lift_fst]
    exact IsPullback.of_right htot hq_fst hbot
  have hq : IsOpenImmersion q :=
    MorphismProperty.of_isPullback hpb.flip inferInstance
  refine ⟨hq, ?_⟩
  let e : pullback (m ≫ h) y ≅ pullback m (pullback.fst h y) :=
    hpb.flip.isoPullback
  have he : e.hom ≫ pullback.snd m (pullback.fst h y) = q :=
    IsPullback.isoPullback_hom_snd hpb.flip
  rw [← he, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    show Set.range (e.hom : _ → _) = Set.univ from Set.range_eq_univ.mpr e.hom.homeomorph.surjective,
    Set.image_univ, IsOpenImmersion.range_pullbackSnd]
  rfl

private noncomputable abbrev chartCover : Scheme.OpenCover.{u} X.{u} :=
  Scheme.Cover.mkOfCovers (ULift.{u} Bool)
    (fun j => match j.down with
      | false => Spec (.of (Polynomial R.{u}))
      | true => Spec (.of (Polynomial Rt.{u})))
    (fun j => match j.down with
      | false => chart0.{u}
      | true => chart1.{u})
    (fun x => by
      have hx : x ∈ chart0.{u}.opensRange ⊔ chart1.{u}.opensRange := by
        rw [opensRange_chart_sup]; trivial
      rcases hx with ⟨z, hz⟩ | ⟨z, hz⟩
      · exact ⟨⟨false⟩, z, hz⟩
      · exact ⟨⟨true⟩, z, hz⟩)
    (fun j => match j.down with
      | false => inferInstance
      | true => inferInstance)

/-! ### Morphism properties of `f`, `p`, `i` -/

lemma lfp_f : LocallyOfFinitePresentation f.{u} := by
  have : LocallyOfFinitePresentation ιX.{u} := inferInstance
  have : LocallyOfFinitePresentation p1Hom.{u} := inferInstance
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

lemma isSeparated_f : IsSeparated f.{u} := by
  have : IsSeparated ιX.{u} := inferInstance
  have : IsSeparated p1Hom.{u} := inferInstance
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

lemma quasiSeparated_f : QuasiSeparated f.{u} := by
  have := isSeparated_f.{u}
  infer_instance

lemma quasiCompact_f : QuasiCompact f.{u} := by
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro V hV
  have hqc0 : QuasiCompact (chart0.{u} ≫ f.{u}) := by
    rw [chart0_comp_f]; infer_instance
  have hqc1 : QuasiCompact (chart1.{u} ≫ f.{u}) := by
    rw [chart1_comp_f]; infer_instance
  have hc0 : IsCompact (((chart0.{u} ≫ f.{u}) ⁻¹ᵁ V) : Set (Spec (.of (Polynomial R.{u})))) :=
    Scheme.Hom.isCompact_preimage (chart0.{u} ≫ f.{u}) hV.isCompact
  have hc1 : IsCompact (((chart1.{u} ≫ f.{u}) ⁻¹ᵁ V) : Set (Spec (.of (Polynomial Rt.{u})))) :=
    Scheme.Hom.isCompact_preimage (chart1.{u} ≫ f.{u}) hV.isCompact
  have heq : (f.{u} ⁻¹ᵁ V : Set X.{u}) =
      chart0.{u} '' ((chart0.{u} ≫ f.{u}) ⁻¹ᵁ V : Set _) ∪
      chart1.{u} '' ((chart1.{u} ≫ f.{u}) ⁻¹ᵁ V : Set _) := by
    ext x
    constructor
    · intro hx
      have hmem : x ∈ chart0.{u}.opensRange ⊔ chart1.{u}.opensRange := by
        rw [opensRange_chart_sup]; trivial
      rcases hmem with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact Or.inl ⟨z, hx, rfl⟩
      · exact Or.inr ⟨z, hx, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) <;> exact hz
  rw [heq]
  exact (hc0.image chart0.{u}.continuous).union (hc1.image chart1.{u}.continuous)

lemma lfp_p : LocallyOfFinitePresentation p.{u} := by
  have : Algebra.FinitePresentation R.{u} (Polynomial R.{u}) := inferInstance
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)

lemma isAffineHom_p : IsAffineHom p.{u} := inferInstance

lemma quasiCompact_p : QuasiCompact p.{u} := by
  have := isAffineHom_p.{u}
  infer_instance

lemma quasiSeparated_p : QuasiSeparated p.{u} := by
  have := isAffineHom_p.{u}
  infer_instance

lemma flat_f : Flat f.{u} := by
  have hf0 : Flat (chart0.{u} ≫ f.{u}) := by
    rw [chart0_comp_f]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hf1 : Flat (chart1.{u} ≫ f.{u}) := by
    rw [chart1_comp_f]
    have : Module.Flat R.{u} Rt.{u} := IsLocalization.flat Rt.{u} (Submonoid.powers tElem.{u})
    have : Module.Flat Rt.{u} (Polynomial Rt.{u}) := inferInstance
    have : Module.Flat R.{u} (Polynomial Rt.{u}) := Module.Flat.trans R.{u} Rt.{u} (Polynomial Rt.{u})
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  rw [Flat.iff_flat_stalkMap]
  intro x
  have hmem : x ∈ chart0.{u}.opensRange ⊔ chart1.{u}.opensRange := by
    rw [opensRange_chart_sup]; trivial
  rcases hmem with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · have hcomp := Scheme.Hom.stalkMap_comp chart0.{u} f.{u} z
    have hflat : ((chart0.{u} ≫ f.{u}).stalkMap z).hom.Flat :=
      (Flat.iff_flat_stalkMap (chart0.{u} ≫ f.{u})).mp hf0 z
    have hiso : IsIso (chart0.{u}.stalkMap z) := inferInstance
    rw [hcomp] at hflat
    have heq : (f.{u}.stalkMap (chart0.{u} z)).hom =
        (inv (chart0.{u}.stalkMap z)).hom.comp
          ((f.{u}.stalkMap (chart0.{u} z) ≫ chart0.{u}.stalkMap z).hom) := by
      rw [← CommRingCat.hom_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [heq]
    exact RingHom.Flat.comp hflat
      (RingHom.Flat.of_bijective ((asIso (chart0.{u}.stalkMap z)).symm.commRingCatIsoToRingEquiv.bijective))
  · have hcomp := Scheme.Hom.stalkMap_comp chart1.{u} f.{u} z
    have hflat : ((chart1.{u} ≫ f.{u}).stalkMap z).hom.Flat :=
      (Flat.iff_flat_stalkMap (chart1.{u} ≫ f.{u})).mp hf1 z
    have hiso : IsIso (chart1.{u}.stalkMap z) := inferInstance
    rw [hcomp] at hflat
    have heq : (f.{u}.stalkMap (chart1.{u} z)).hom =
        (inv (chart1.{u}.stalkMap z)).hom.comp
          ((f.{u}.stalkMap (chart1.{u} z) ≫ chart1.{u}.stalkMap z).hom) := by
      rw [← CommRingCat.hom_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [heq]
    exact RingHom.Flat.comp hflat
      (RingHom.Flat.of_bijective ((asIso (chart1.{u}.stalkMap z)).symm.commRingCatIsoToRingEquiv.bijective))

lemma surjective_f : Surjective f.{u} := by
  let sec0 : S.{u} ⟶ Spec (.of (Polynomial R.{u})) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
  have hsec : sec0 ≫ chart0.{u} ≫ f.{u} = 𝟙 S.{u} := by
    rw [chart0_comp_f]
    dsimp only [sec0]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have heq : (Polynomial.evalRingHom (0 : R.{u})).comp
        (algebraMap R.{u} (Polynomial R.{u})) = RingHom.id R.{u} := by
      apply RingHom.ext; intro r; simp [Polynomial.algebraMap_eq]
    rw [heq, CommRingCat.ofHom_id, Spec.map_id]
  refine ⟨fun s => ⟨(sec0 ≫ chart0.{u}) s, ?_⟩⟩
  change (sec0 ≫ chart0.{u} ≫ f.{u}) s = s
  rw [hsec]; rfl

lemma isImmersion_i : IsImmersion i.{u} := inferInstance

lemma isProper_pullback_snd_f_i : IsProper (pullback.snd f.{u} i.{u}) := by
  let α : pullback (ιX.{u} ≫ p1Hom.{u}) i.{u} ⟶ pullback p1Hom.{u} i.{u} :=
    pullback.map (ιX.{u} ≫ p1Hom.{u}) i.{u} p1Hom.{u} i.{u} ιX.{u} (𝟙 U.{u}) (𝟙 S.{u})
      (by simp) (by simp)
  have hcomp : α ≫ pullback.snd p1Hom.{u} i.{u} = pullback.snd (ιX.{u} ≫ p1Hom.{u}) i.{u} := by
    simp only [α, pullback.lift_snd, Category.comp_id]
  obtain ⟨hα_open, hα_range⟩ := range_pullback_map_of_isOpenImmersion ιX.{u} p1Hom.{u} i.{u}
  have : IsOpenImmersion α := hα_open
  have htop : α.opensRange = ⊤ := by
    ext q
    change q ∈ Set.range α ↔ True
    rw [hα_range]
    simp only [Set.mem_preimage, iff_true]
    let xP : ProjectiveSpectrum projGrad.{u} := pullback.fst p1Hom.{u} i.{u} q
    let uPt : U.{u} := pullback.snd p1Hom.{u} i.{u} q
    have hmemW : xP ∈ W.{u} := by
      have hne : ¬ (x0P.{u} ∈ xP.asHomogeneousIdeal ∧ x1P.{u} ∈ xP.asHomogeneousIdeal) := by
        intro ⟨h0, h1⟩
        apply xP.not_irrelevant_le
        intro r hr
        rw [HomogeneousIdeal.mem_irrelevant_iff] at hr
        have hsum : r = ∑ m ∈ r.support, MvPolynomial.monomial m (MvPolynomial.coeff m r) :=
          MvPolynomial.as_sum r
        rw [hsum]
        refine xP.asHomogeneousIdeal.toIdeal.sum_mem fun m hm => ?_
        have hdeg0 : m 0 + m 1 ≠ 0 := by
          intro hzero
          have hm0 : m = 0 := by
            ext j; fin_cases j
            · change m 0 = 0; omega
            · change m 1 = 0; omega
          subst hm0
          have hc0 : MvPolynomial.coeff 0 r = 0 := by
            classical
            have hdecomp : r = ∑ d ∈ (DirectSum.decompose projGrad.{u} r).support,
                (DirectSum.decompose projGrad.{u} r d).1 :=
              (DirectSum.sum_support_decompose projGrad.{u} r).symm
            have hcoeff : MvPolynomial.coeff 0 r =
                ∑ d ∈ (DirectSum.decompose projGrad.{u} r).support,
                  MvPolynomial.coeff 0 (DirectSum.decompose projGrad.{u} r d).1 := by
              conv_lhs => rw [hdecomp]
              exact MvPolynomial.coeff_sum _ _ _
            rw [hcoeff]
            refine Finset.sum_eq_zero fun d _ => ?_
            by_cases hd0 : d = 0
            · subst hd0
              have hz : (DirectSum.decompose projGrad.{u} r 0).1 = 0 := by
                have := hr; rw [GradedRing.proj_apply] at this; exact this
              rw [hz, MvPolynomial.coeff_zero]
            · have hhom : ((DirectSum.decompose projGrad.{u} r d).1).IsHomogeneous d :=
                (MvPolynomial.mem_homogeneousSubmodule d _).mp (DirectSum.decompose projGrad.{u} r d).2
              by_contra hne0
              have hd := hhom hne0
              simp only [map_zero] at hd
              exact hd0 hd.symm
          exact (MvPolynomial.mem_support_iff.mp hm) hc0
        have hmeq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
          ext j; fin_cases j <;> simp
        have hprod : MvPolynomial.monomial m (MvPolynomial.coeff m r) =
            MvPolynomial.C (MvPolynomial.coeff m r) * (x0P.{u} ^ m 0 * x1P.{u} ^ m 1) := by
          rw [MvPolynomial.monomial_eq]
          congr 1
          conv_lhs => rw [hmeq]
          rw [Finsupp.prod_add_index' (by simp) (by intro _ _ _; rw [pow_add]),
            Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
          rfl
        rw [hprod]
        by_cases h0p : m 0 ≠ 0
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0p
          rw [hk, pow_succ]
          exact xP.asHomogeneousIdeal.toIdeal.mul_mem_left _
            (xP.asHomogeneousIdeal.toIdeal.mul_mem_right _
              (xP.asHomogeneousIdeal.toIdeal.mul_mem_left _ h0))
        · have h1p : m 1 ≠ 0 := by omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1p
          rw [hk, pow_succ]
          exact xP.asHomogeneousIdeal.toIdeal.mul_mem_left _
            (xP.asHomogeneousIdeal.toIdeal.mul_mem_left _
              (xP.asHomogeneousIdeal.toIdeal.mul_mem_left _ h1))
      by_cases h1 : x1P.{u} ∈ xP.asHomogeneousIdeal
      · right
        have h0 : x0P.{u} ∉ xP.asHomogeneousIdeal := fun h => hne ⟨h, h1⟩
        have hx0_range : xP ∈ (Proj.awayι projGrad.{u} x0P.{u} x0P_mem Nat.one_pos).opensRange := by
          rw [Proj.opensRange_awayι]; exact h0
        obtain ⟨z, hz⟩ := hx0_range
        have hpre : Proj.awayι projGrad.{u} x0P.{u} x0P_mem Nat.one_pos ⁻¹ᵁ W1.{u} =
            PrimeSpectrum.basicOpen
              (HomogeneousLocalization.Away.isLocalizationElem (𝒜 := projGrad.{u}) x0P_mem tx0P_mem) :=
          Proj.awayι_preimage_basicOpen projGrad.{u} x0P_mem Nat.one_pos tx0P_mem Nat.one_pos
        change xP ∈ W1.{u}
        rw [← hz]
        change z ∈ Proj.awayι projGrad.{u} x0P.{u} x0P_mem Nat.one_pos ⁻¹ᵁ W1.{u}
        rw [hpre]
        have helem : HomogeneousLocalization.Away.isLocalizationElem (𝒜 := projGrad.{u}) x0P_mem tx0P_mem =
            algebraMap R.{u} (HomogeneousLocalization.Away projGrad.{u} x0P.{u}) tElem.{u} := by
          apply HomogeneousLocalization.val_injective (Submonoid.powers x0P.{u})
          rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.mk,
            HomogeneousLocalization.val_mk (𝒜 := projGrad.{u}),
            show (algebraMap R.{u} (HomogeneousLocalization.Away projGrad.{u} x0P.{u}) tElem.{u}).val =
              Localization.mk (MvPolynomial.C tElem.{u}) ⟨1, Submonoid.one_mem _⟩ from
              HomogeneousLocalization.val_mk _]
          change Localization.mk (tx0P.{u} ^ 1) ⟨x0P.{u} ^ 1, _⟩ =
            Localization.mk (MvPolynomial.C tElem.{u}) ⟨1, _⟩
          rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          simp only [OneMemClass.coe_one, one_mul, pow_one, tx0P, x0P]
          ring
        rw [helem]
        have hcomp_s : (Proj.awayι projGrad.{u} x0P.{u} x0P_mem Nat.one_pos ≫ p1Hom.{u}) z = i.{u} uPt := by
          change p1Hom.{u} (Proj.awayι projGrad.{u} x0P.{u} x0P_mem Nat.one_pos z) = i.{u} uPt
          rw [hz]
          exact congrFun (congrArg (fun m : pullback p1Hom.{u} i.{u} ⟶ S.{u} => (m : _ → _))
            (pullback.condition (f := p1Hom.{u}) (g := i.{u}))) q
        have hmap_eq : Proj.awayι projGrad.{u} x0P.{u} x0P_mem Nat.one_pos ≫ p1Hom.{u} =
            Spec.map (CommRingCat.ofHom (algebraMap R.{u}
              (HomogeneousLocalization.Away projGrad.{u} x0P.{u}))) := by
          dsimp only [p1Hom, zeroIso]
          rw [Proj.awayι_toSpecZero_assoc,
            show (Scheme.Spec.mapIso projDeg0Equiv.{u}.toCommRingCatIso.op).hom =
              Spec.map projDeg0Equiv.{u}.toCommRingCatIso.hom from rfl,
            ← Spec.map_comp]
          rfl
        rw [hmap_eq] at hcomp_s
        have hu_mem : i.{u} uPt ∈ ((PrimeSpectrum.basicOpen tElem.{u} :
            TopologicalSpace.Opens (PrimeSpectrum R.{u})) : Set (PrimeSpectrum R.{u})) := by
          rw [← PrimeSpectrum.localization_away_comap_range Rt.{u} tElem.{u}]
          exact ⟨uPt, rfl⟩
        change algebraMap R.{u} _ tElem.{u} ∉ z.asIdeal
        intro hmem
        exact hu_mem (by rw [← hcomp_s]; exact hmem)
      · left
        exact h1
    rw [show Set.range ιX.{u} = (W.{u} : Set P1.{u}) from Scheme.Opens.range_ι W.{u}]
    exact hmemW
  have : IsIso α := isIso_of_isOpenImmersion_of_opensRange_eq_top α htop
  change IsProper (pullback.snd (ιX.{u} ≫ p1Hom.{u}) i.{u})
  rw [← hcomp]
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

/-! ### Geometric fibers: `Spec κ[x]` (if `t ↦ 0`) or `ℙ¹_κ` (if `t ↦ u ≠ 0`) -/

private lemma fiber_properties {κ : Type u} [Field κ] (y : Spec (.of κ) ⟶ S.{u})
    {Z : Scheme.{u}} (fst : Z ⟶ X.{u}) (snd : Z ⟶ Spec (.of κ))
    (hpb : IsPullback fst snd f.{u} y) :
    ConnectedSpace Z ∧ IsReduced Z := by
  let φ : R.{u} →+* κ := (Spec.preimage y).hom
  let : Algebra R.{u} κ := φ.toAlgebra
  have hy : y = Spec.map (CommRingCat.ofHom (algebraMap R.{u} κ)) := by
    have : Spec.map (CommRingCat.ofHom φ) = y := Spec.map_preimage y
    exact this.symm
  suffices h : ConnectedSpace ↥(pullback f.{u} y) ∧ IsReduced (pullback f.{u} y) by
    let e := hpb.isoPullback
    exact ⟨e.inv.homeomorph.connectedSpace_iff.mp h.1,
      let := h.2; isReduced_of_isOpenImmersion e.hom⟩
  let q0 : pullback (chart0.{u} ≫ f.{u}) y ⟶ pullback f.{u} y :=
    pullback.map _ _ _ _ chart0.{u} (𝟙 _) (𝟙 _) (by simp) (by simp)
  let q1 : pullback (chart1.{u} ≫ f.{u}) y ⟶ pullback f.{u} y :=
    pullback.map _ _ _ _ chart1.{u} (𝟙 _) (𝟙 _) (by simp) (by simp)
  obtain ⟨hq0_open, hq0_range⟩ := range_pullback_map_of_isOpenImmersion chart0.{u} f.{u} y
  obtain ⟨hq1_open, hq1_range⟩ := range_pullback_map_of_isOpenImmersion chart1.{u} f.{u} y
  have : IsOpenImmersion q0 := hq0_open
  have : IsOpenImmersion q1 := hq1_open
  have hcov : q0.opensRange ⊔ q1.opensRange = ⊤ := by
    ext w
    change w ∈ Set.range q0 ∪ Set.range q1 ↔ True
    rw [hq0_range, hq1_range, ← Set.preimage_union]
    have hcovX : (chart0.{u}.opensRange : Set X.{u}) ∪ chart1.{u}.opensRange = Set.univ :=
      congrArg (fun o : X.{u}.Opens => (o : Set X.{u})) opensRange_chart_sup.{u}
    have hx : pullback.fst f.{u} y w ∈ (chart0.{u}.opensRange : Set X.{u}) ∪ chart1.{u}.opensRange :=
      hcovX.symm ▸ Set.mem_univ _
    exact ⟨fun _ => trivial, fun _ => hx⟩
  let e0Poly : (Polynomial R.{u} ⊗[R.{u}] κ) ≃ₐ[R.{u}] Polynomial κ := by
    let toF : (Polynomial R.{u} ⊗[R.{u}] κ) →ₐ[R.{u}] Polynomial κ :=
      Algebra.TensorProduct.lift
        (Polynomial.mapAlgHom (Algebra.ofId R.{u} κ))
        (IsScalarTower.toAlgHom R.{u} κ (Polynomial κ))
        (fun _ _ => Commute.all _ _)
    let fromF : Polynomial κ →ₐ[R.{u}] (Polynomial R.{u} ⊗[R.{u}] κ) :=
      Polynomial.eval₂AlgHom
        (Algebra.TensorProduct.includeRight.comp (AlgHom.id R.{u} κ))
        (Polynomial.X ⊗ₜ[R.{u}] (1 : κ))
        (fun _ => Commute.all _ _)
    refine AlgEquiv.ofAlgHom toF fromF ?_ ?_
    · apply Polynomial.algHom_ext'
      · apply AlgHom.ext; intro c
        change toF (fromF (Polynomial.C c)) = Polynomial.C c
        simp [toF, fromF, Polynomial.eval₂AlgHom_apply, Polynomial.algebraMap_eq]
      · rw [AlgHom.comp_apply, AlgHom.id_apply]
        simp [toF, fromF, Polynomial.eval₂AlgHom_apply]
    · apply AlgHom.ext; intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul a b =>
        have hb : fromF (toF (1 ⊗ₜ[R.{u}] b)) = 1 ⊗ₜ[R.{u}] b := by
          simp [toF, fromF, Polynomial.eval₂AlgHom_apply, Polynomial.algebraMap_eq]
        have ha : ∀ q : Polynomial R.{u}, fromF (toF (q ⊗ₜ[R.{u}] (1 : κ))) = q ⊗ₜ[R.{u}] (1 : κ) := by
          intro q
          induction q using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
          | monomial n r =>
            rw [show Polynomial.monomial n r = Polynomial.C r * Polynomial.X ^ n by
              rw [Polynomial.C_mul_X_pow_eq_monomial]]
            have hC : fromF (toF (Polynomial.C r ⊗ₜ[R.{u}] (1 : κ))) = Polynomial.C r ⊗ₜ[R.{u}] (1 : κ) := by
              rw [show toF (Polynomial.C r ⊗ₜ[R.{u}] (1 : κ)) = algebraMap R.{u} (Polynomial κ) r by
                change Polynomial.map (algebraMap R.{u} κ) (Polynomial.C r) * 1 = _
                rw [mul_one, Polynomial.map_C,
                  IsScalarTower.algebraMap_apply R.{u} κ (Polynomial κ),
                  Polynomial.algebraMap_eq]]
              exact fromF.commutes r
            have hX : fromF (toF (Polynomial.X ⊗ₜ[R.{u}] (1 : κ))) = Polynomial.X ⊗ₜ[R.{u}] (1 : κ) := by
              simp [toF, fromF, Polynomial.eval₂AlgHom_apply]
            have hsplit : (Polynomial.C r * Polynomial.X ^ n) ⊗ₜ[R.{u}] (1 : κ) =
                (Polynomial.C r ⊗ₜ[R.{u}] (1 : κ)) * (Polynomial.X ⊗ₜ[R.{u}] (1 : κ)) ^ n := by
              rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow, mul_one]
            rw [hsplit, map_mul, map_pow, map_mul, map_pow, hC, hX]
        rw [show a ⊗ₜ[R.{u}] b = (a ⊗ₜ[R.{u}] (1 : κ)) * ((1 : Polynomial R.{u}) ⊗ₜ[R.{u}] b) by
          simp, map_mul, map_mul, AlgHom.comp_apply, AlgHom.id_apply, AlgHom.comp_apply,
          AlgHom.id_apply, ha, hb]
  let e0 : pullback (chart0.{u} ≫ f.{u}) y ≅ Spec (.of (Polynomial κ)) :=
    pullback.congrHom chart0_comp_f hy ≪≫ pullbackSpecIso R.{u} (Polynomial R.{u}) κ ≪≫
      Scheme.Spec.mapIso e0Poly.symm.toRingEquiv.toCommRingCatIso.op
  have h0_conn : ConnectedSpace ↥(pullback (chart0.{u} ≫ f.{u}) y) :=
    e0.symm.hom.homeomorph.connectedSpace_iff.mp inferInstance
  have h0_red : IsReduced (pullback (chart0.{u} ≫ f.{u}) y) :=
    isReduced_of_isOpenImmersion e0.hom
  by_cases ht : φ tElem.{u} = 0
  · have h1_empty : IsEmpty ↥(pullback (chart1.{u} ≫ f.{u}) y) := by
      have : Subsingleton (Polynomial Rt.{u} ⊗[R.{u}] κ) := by
        refine subsingleton_of_zero_eq_one ?_
        have hu : IsUnit (algebraMap R.{u} Rt.{u} tElem.{u}) :=
          IsLocalization.Away.algebraMap_isUnit tElem.{u}
        have h1eq : (1 : Polynomial Rt.{u} ⊗[R.{u}] κ) =
            (Polynomial.C (algebraMap R.{u} Rt.{u} tElem.{u}) *
              Polynomial.C ((hu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u})) ⊗ₜ[R.{u}] (1 : κ) := by
          rw [← map_mul, hu.mul_val_inv, map_one]; rfl
        rw [h1eq]
        have htmul : (Polynomial.C (algebraMap R.{u} Rt.{u} tElem.{u}) *
            Polynomial.C ((hu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u})) ⊗ₜ[R.{u}] (1 : κ) =
          (Polynomial.C ((hu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u})) ⊗ₜ[R.{u}] (algebraMap R.{u} κ tElem.{u} * 1) := by
          rw [show Polynomial.C (algebraMap R.{u} Rt.{u} tElem.{u}) *
              Polynomial.C ((hu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) =
            tElem.{u} • Polynomial.C ((hu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) by
              rw [Algebra.smul_def,
                IsScalarTower.algebraMap_apply R.{u} Rt.{u} (Polynomial Rt.{u}),
                Polynomial.algebraMap_eq]]
          rw [TensorProduct.smul_tmul, Algebra.smul_def]
        rw [htmul, show algebraMap R.{u} κ tElem.{u} = 0 from ht, zero_mul, TensorProduct.tmul_zero]
      let hspec_empty : IsEmpty (PrimeSpectrum (Polynomial Rt.{u} ⊗[R.{u}] κ)) :=
        ⟨fun p => p.isPrime.ne_top (Subsingleton.elim _ _)⟩
      let e1 : pullback (chart1.{u} ≫ f.{u}) y ≅ Spec (.of (Polynomial Rt.{u} ⊗[R.{u}] κ)) :=
        pullback.congrHom chart1_comp_f hy ≪≫ pullbackSpecIso R.{u} (Polynomial Rt.{u}) κ
      exact ⟨fun w => hspec_empty.false (e1.hom w)⟩
    have hq0_top : q0.opensRange = ⊤ := by
      ext w
      have hw : w ∈ q0.opensRange ⊔ q1.opensRange := by rw [hcov]; trivial
      rcases hw with h0 | ⟨z1, _⟩
      · exact ⟨fun _ => trivial, fun _ => h0⟩
      · exact (h1_empty.false z1).elim
    have : IsIso q0 := isIso_of_isOpenImmersion_of_opensRange_eq_top q0 hq0_top
    exact ⟨(asIso q0).hom.homeomorph.connectedSpace_iff.mp h0_conn,
      let := h0_red; isReduced_of_isOpenImmersion (asIso q0).inv⟩
  · have hu : IsUnit (φ tElem.{u}) := IsUnit.mk0 _ ht
    let rtToK : Rt.{u} →ₐ[R.{u}] κ :=
      IsLocalization.liftAlgHom (M := Submonoid.powers tElem.{u}) (S := Rt.{u})
        (f := Algebra.ofId R.{u} κ)
        (by
          rintro ⟨_, k, rfl⟩
          change IsUnit (φ (tElem.{u} ^ k))
          rw [map_pow]; exact hu.pow k)
    let e1Poly : (Polynomial Rt.{u} ⊗[R.{u}] κ) ≃ₐ[R.{u}] Polynomial κ := by
      let rtToPolyK : Rt.{u} →ₐ[R.{u}] Polynomial κ :=
        (IsScalarTower.toAlgHom R.{u} κ (Polynomial κ)).comp rtToK
      let toF : (Polynomial Rt.{u} ⊗[R.{u}] κ) →ₐ[R.{u}] Polynomial κ :=
        Algebra.TensorProduct.lift
          (Polynomial.eval₂AlgHom rtToPolyK Polynomial.X (fun _ => Commute.all _ _))
          (IsScalarTower.toAlgHom R.{u} κ (Polynomial κ))
          (fun _ _ => Commute.all _ _)
      let fromF : Polynomial κ →ₐ[R.{u}] (Polynomial Rt.{u} ⊗[R.{u}] κ) :=
        Polynomial.eval₂AlgHom
          (Algebra.TensorProduct.includeRight.comp (AlgHom.id R.{u} κ))
          (Polynomial.X ⊗ₜ[R.{u}] (1 : κ))
          (fun x => by
            show ((1 : Polynomial Rt.{u}) ⊗ₜ[R.{u}] x) * (Polynomial.X ⊗ₜ[R.{u}] (1 : κ)) =
              (Polynomial.X ⊗ₜ[R.{u}] (1 : κ)) * ((1 : Polynomial Rt.{u}) ⊗ₜ[R.{u}] x)
            rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, one_mul, one_mul, mul_one])
      refine AlgEquiv.ofAlgHom toF fromF ?_ ?_
      · apply Polynomial.algHom_ext'
        · apply AlgHom.ext; intro c
          change toF (fromF (Polynomial.C c)) = Polynomial.C c
          simp [toF, fromF, Polynomial.eval₂AlgHom_apply, Polynomial.algebraMap_eq]
        · rw [AlgHom.comp_apply, AlgHom.id_apply]
          simp [toF, fromF, Polynomial.eval₂AlgHom_apply]
      · apply AlgHom.ext; intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | tmul a b =>
          have hb : fromF (toF (1 ⊗ₜ[R.{u}] b)) = 1 ⊗ₜ[R.{u}] b := by
            simp [toF, fromF, Polynomial.eval₂AlgHom_apply, Polynomial.algebraMap_eq]
          have ha : ∀ q : Polynomial Rt.{u},
              fromF (toF (q ⊗ₜ[R.{u}] (1 : κ))) = q ⊗ₜ[R.{u}] (1 : κ) := by
            intro q
            induction q using Polynomial.induction_on' with
            | add p₁ p₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
            | monomial n c =>
              obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers tElem.{u}) c
              have htu : IsUnit (algebraMap R.{u} Rt.{u} tElem.{u}) :=
                IsLocalization.Away.algebraMap_isUnit tElem.{u}
              have hceq : c = algebraMap R.{u} Rt.{u} r *
                  ((htu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) ^ k := by
                have := congrArg (· * ((htu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) ^ k) hc
                rw [mul_assoc, show algebraMap R.{u} Rt.{u} (tElem.{u} ^ k) =
                  algebraMap R.{u} Rt.{u} tElem.{u} ^ k from map_pow _ _ _,
                  ← mul_pow, htu.mul_val_inv, one_pow, mul_one] at this
                exact this
              have hrt_t : ∀ x : R.{u},
                  fromF (toF (Polynomial.C (algebraMap R.{u} Rt.{u} x) ⊗ₜ[R.{u}] (1 : κ))) =
                    Polynomial.C (algebraMap R.{u} Rt.{u} x) ⊗ₜ[R.{u}] (1 : κ) := by
                intro x
                have hL : toF (Polynomial.C (algebraMap R.{u} Rt.{u} x) ⊗ₜ[R.{u}] (1 : κ)) =
                    algebraMap R.{u} (Polynomial κ) x := by
                  simp [toF, rtToPolyK, Polynomial.eval₂AlgHom_apply, Polynomial.algebraMap_eq]
                rw [hL]
                exact fromF.commutes x
              have hrt_inv :
                  fromF (toF (Polynomial.C ((htu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) ⊗ₜ[R.{u}] (1 : κ))) =
                    Polynomial.C ((htu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) ⊗ₜ[R.{u}] (1 : κ) := by
                have hprod :
                    (Polynomial.C (algebraMap R.{u} Rt.{u} tElem.{u}) ⊗ₜ[R.{u}] (1 : κ)) *
                      fromF (toF (Polynomial.C ((htu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) ⊗ₜ[R.{u}] (1 : κ))) =
                    (Polynomial.C (algebraMap R.{u} Rt.{u} tElem.{u}) ⊗ₜ[R.{u}] (1 : κ)) *
                      (Polynomial.C ((htu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) ⊗ₜ[R.{u}] (1 : κ)) := by
                  calc (Polynomial.C (algebraMap R.{u} Rt.{u} tElem.{u}) ⊗ₜ[R.{u}] (1 : κ)) *
                        fromF (toF (Polynomial.C ((htu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) ⊗ₜ[R.{u}] (1 : κ)))
                      = fromF (toF ((Polynomial.C (algebraMap R.{u} Rt.{u} tElem.{u}) ⊗ₜ[R.{u}] (1 : κ)) *
                          (Polynomial.C ((htu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) ⊗ₜ[R.{u}] (1 : κ)))) := by
                        rw [map_mul, map_mul, hrt_t tElem.{u}]
                    _ = 1 := by
                        rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, htu.mul_val_inv,
                          map_one, mul_one]; change fromF (toF 1) = 1; rw [map_one, map_one]
                    _ = (Polynomial.C (algebraMap R.{u} Rt.{u} tElem.{u}) ⊗ₜ[R.{u}] (1 : κ)) *
                          (Polynomial.C ((htu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) ⊗ₜ[R.{u}] (1 : κ)) := by
                        rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, htu.mul_val_inv,
                          map_one, mul_one]; rfl
                have hunit : IsUnit (Polynomial.C (algebraMap R.{u} Rt.{u} tElem.{u}) ⊗ₜ[R.{u}] (1 : κ)) :=
                  (htu.map Polynomial.C).map Algebra.TensorProduct.includeLeftRingHom
                exact hunit.mul_left_cancel hprod
              have hX : fromF (toF (Polynomial.X ⊗ₜ[R.{u}] (1 : κ))) = Polynomial.X ⊗ₜ[R.{u}] (1 : κ) := by
                simp [toF, fromF, Polynomial.eval₂AlgHom_apply]
              have hsplit : Polynomial.monomial n c ⊗ₜ[R.{u}] (1 : κ) =
                  (Polynomial.C (algebraMap R.{u} Rt.{u} r) ⊗ₜ[R.{u}] (1 : κ)) *
                  (Polynomial.C ((htu.unit⁻¹ : Rt.{u}ˣ) : Rt.{u}) ⊗ₜ[R.{u}] (1 : κ)) ^ k *
                  (Polynomial.X ⊗ₜ[R.{u}] (1 : κ)) ^ n := by
                rw [← Polynomial.C_mul_X_pow_eq_monomial, hceq, map_mul, map_pow,
                  Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
                  Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                  one_pow, one_pow, mul_one, mul_one]
              rw [hsplit, map_mul, map_mul, map_pow, map_pow,
                map_mul, map_mul, map_pow, map_pow, hrt_t, hrt_inv, hX]
          rw [show a ⊗ₜ[R.{u}] b = (a ⊗ₜ[R.{u}] (1 : κ)) * ((1 : Polynomial Rt.{u}) ⊗ₜ[R.{u}] b) by
            simp, map_mul, map_mul, AlgHom.comp_apply, AlgHom.id_apply, AlgHom.comp_apply,
            AlgHom.id_apply, ha, hb]
    let e1 : pullback (chart1.{u} ≫ f.{u}) y ≅ Spec (.of (Polynomial κ)) :=
      pullback.congrHom chart1_comp_f hy ≪≫ pullbackSpecIso R.{u} (Polynomial Rt.{u}) κ ≪≫
        Scheme.Spec.mapIso e1Poly.symm.toRingEquiv.toCommRingCatIso.op
    have h1_conn : ConnectedSpace ↥(pullback (chart1.{u} ≫ f.{u}) y) :=
      e1.symm.hom.homeomorph.connectedSpace_iff.mp inferInstance
    have h1_red : IsReduced (pullback (chart1.{u} ≫ f.{u}) y) :=
      isReduced_of_isOpenImmersion e1.hom
    have hinter_nonempty :
        ((q0.opensRange : Set ↥(pullback f.{u} y)) ∩ (q1.opensRange : Set ↥(pullback f.{u} y))).Nonempty := by
      let ψ : Polynomial R.{u} →+* κ := Polynomial.eval₂RingHom φ 1
      let z0 : PrimeSpectrum (Polynomial R.{u}) := ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
      let zA : PrimeSpectrum (HomogeneousLocalization.Away projGrad.{u} x1P.{u}) :=
        Spec.map away1Equiv.{u}.toRingEquiv.toCommRingCatIso.hom z0
      let pX : P1.{u} := chart0P.{u} z0
      have hmem0 : pX ∈ W0.{u} := by
        rw [← opensRange_chart0P]; exact ⟨z0, rfl⟩
      have hmem1 : pX ∈ W1.{u} := by
        have hpre : Proj.awayι projGrad.{u} x1P.{u} x1P_mem Nat.one_pos ⁻¹ᵁ W1.{u} =
            PrimeSpectrum.basicOpen
              (HomogeneousLocalization.Away.isLocalizationElem (𝒜 := projGrad.{u}) x1P_mem tx0P_mem) :=
          Proj.awayι_preimage_basicOpen projGrad.{u} x1P_mem Nat.one_pos tx0P_mem Nat.one_pos
        change zA ∈ Proj.awayι projGrad.{u} x1P.{u} x1P_mem Nat.one_pos ⁻¹ᵁ W1.{u}
        rw [hpre]
        have helem : away1Equiv.{u}
            (HomogeneousLocalization.Away.isLocalizationElem (𝒜 := projGrad.{u}) x1P_mem tx0P_mem) =
            Polynomial.C tElem.{u} * Polynomial.X := by
          have hmk : HomogeneousLocalization.Away.isLocalizationElem (𝒜 := projGrad.{u}) x1P_mem tx0P_mem =
              mkAway x1P.{u} x1P_mem 1 tx0P.{u} tx0P_mem := by
            apply HomogeneousLocalization.val_injective (Submonoid.powers x1P.{u})
            rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.mk,
              HomogeneousLocalization.val_mk (𝒜 := projGrad.{u}), mkAway,
              HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := projGrad.{u})]
            change Localization.mk (tx0P.{u} ^ 1) ⟨x1P.{u} ^ 1, _⟩ =
              Localization.mk tx0P.{u} ⟨x1P.{u} ^ 1, _⟩
            rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp [pow_one]⟩
          rw [hmk]
          change away1ToPoly.{u} (mkAway x1P.{u} x1P_mem 1 tx0P.{u} tx0P_mem) = _
          rw [away1ToPoly, evalAwayHom_mk]
          have h1 : (((show IsUnit (MvPolynomial.aeval (![Polynomial.X, (1 : Polynomial R.{u})]) x1P.{u})
              by simp [x1P, isUnit_one]).pow 1).unit⁻¹ : (Polynomial R.{u})ˣ).val = 1 :=
            (show IsUnit (MvPolynomial.aeval (![Polynomial.X, (1 : Polynomial R.{u})]) x1P.{u})
              by simp [x1P, isUnit_one]).pow 1 |>.mul_left_cancel (by simp [x1P])
          rw [h1, mul_one]; simp [tx0P, Polynomial.algebraMap_eq]
        change away1Equiv.{u} _ ∉ z0.asIdeal
        rw [helem]
        change ψ (Polynomial.C tElem.{u} * Polynomial.X) ≠ 0
        simpa [ψ] using ht
      have hpX_f : f.{u} ⟨pX, Or.inl hmem0⟩ = y (IsLocalRing.closedPoint κ) := by
        have hch : f.{u} ⟨pX, Or.inl hmem0⟩ = (chart0.{u} ≫ f.{u}) z0 := by
          change p1Hom.{u} (chart0P.{u} z0) = (chart0.{u} ≫ f.{u}) z0
          rw [chart0_comp_f, ← chart0P_comp_p1Hom]; rfl
        rw [hch, chart0_comp_f, hy]
        apply PrimeSpectrum.ext
        ext r
        change Polynomial.C r ∈ RingHom.ker ψ ↔ algebraMap R.{u} κ r ∈ (IsLocalRing.closedPoint κ).asIdeal
        have hbot : (IsLocalRing.closedPoint κ).asIdeal = ⊥ :=
          IsLocalRing.maximalIdeal_eq_bot (R := κ)
        rw [RingHom.mem_ker, hbot, Ideal.mem_bot]
        change Polynomial.eval₂ φ 1 (Polynomial.C r) = 0 ↔ φ r = 0
        rw [Polynomial.eval₂_C]
      obtain ⟨wX, hwX1, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.{u}) (g := y)
        (⟨pX, Or.inl hmem0⟩ : X.{u}) (IsLocalRing.closedPoint κ) hpX_f
      refine ⟨wX, ?_, ?_⟩
      · change wX ∈ Set.range q0
        rw [hq0_range]
        change pullback.fst f.{u} y wX ∈ Set.range chart0.{u}
        rw [hwX1]
        have hp0 : pX ∈ chart0P.{u}.opensRange := by rwa [opensRange_chart0P]
        obtain ⟨z0', hz0'⟩ := hp0
        refine ⟨z0', ιX.{u}.isOpenEmbedding.injective ?_⟩
        exact (congrFun (congrArg (fun m : Spec (.of (Polynomial R.{u})) ⟶ P1.{u} => (m : _ → _))
          chart0_comp_ιX) z0').trans hz0'
      · change wX ∈ Set.range q1
        rw [hq1_range]
        change pullback.fst f.{u} y wX ∈ Set.range chart1.{u}
        rw [hwX1]
        have hp1 : pX ∈ chart1P.{u}.opensRange := by rwa [opensRange_chart1P]
        obtain ⟨z1, hz1⟩ := hp1
        refine ⟨z1, ιX.{u}.isOpenEmbedding.injective ?_⟩
        exact (congrFun (congrArg (fun m : Spec (.of (Polynomial Rt.{u})) ⟶ P1.{u} => (m : _ → _))
          chart1_comp_ιX) z1).trans hz1
    have hconn : ConnectedSpace ↥(pullback f.{u} y) := by
      let S0 : Set ↥(pullback f.{u} y) := (q0.opensRange : (pullback f.{u} y).Opens)
      let S1 : Set ↥(pullback f.{u} y) := (q1.opensRange : (pullback f.{u} y).Opens)
      have hc0 : _root_.IsConnected S0 := by
        change _root_.IsConnected (Set.range q0)
        rw [← Set.image_univ]; exact isConnected_univ.image q0 q0.continuous.continuousOn
      have hc1 : _root_.IsConnected S1 := by
        change _root_.IsConnected (Set.range q1)
        rw [← Set.image_univ]; exact isConnected_univ.image q1 q1.continuous.continuousOn
      have hu_conn : _root_.IsConnected (S0 ∪ S1) := hc0.union hinter_nonempty hc1
      have huniv : S0 ∪ S1 = Set.univ :=
        congrArg (fun o : (pullback f.{u} y).Opens => (o : Set ↥(pullback f.{u} y))) hcov
      rw [huniv] at hu_conn
      exact connectedSpace_iff_univ.mpr hu_conn
    have hred : IsReduced (pullback f.{u} y) := by
      let cov : Scheme.OpenCover.{u} (pullback f.{u} y) :=
        Scheme.Cover.mkOfCovers (ULift.{u} Bool)
          (fun j => match j.down with
            | false => pullback (chart0.{u} ≫ f.{u}) y
            | true => pullback (chart1.{u} ≫ f.{u}) y)
          (fun j => match j.down with
            | false => q0
            | true => q1)
          (fun w => by
            have hw : w ∈ q0.opensRange ⊔ q1.opensRange := by rw [hcov]; trivial
            rcases hw with ⟨z0, hz0⟩ | ⟨z1, hz1⟩
            · exact ⟨⟨false⟩, z0, hz0⟩
            · exact ⟨⟨true⟩, z1, hz1⟩)
          (fun j => match j.down with
            | false => hq0_open
            | true => hq1_open)
      exact @IsReduced.of_openCover (pullback f.{u} y) cov (by
        rintro ⟨j⟩; cases j
        · exact h0_red
        · exact h1_red)
    exact ⟨hconn, hred⟩

lemma geometricallyConnected_f : GeometricallyConnected f.{u} :=
  ⟨fun _ _ y _ fst snd hpb => (fiber_properties y fst snd hpb).1⟩

lemma geometricallyReduced_f : GeometricallyReduced f.{u} :=
  ⟨fun _ _ y _ fst snd hpb => (fiber_properties y fst snd hpb).2⟩

/-! ### The non-factoring morphism `g : X ⟶ Y = 𝔸¹_S` -/

noncomputable def g0 : Spec (.of (Polynomial R.{u})) ⟶ Y.{u} :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.C eElem.{u} * Polynomial.X)).toRingHom)

noncomputable def g1 : Spec (.of (Polynomial Rt.{u})) ⟶ Y.{u} :=
  Spec.map (CommRingCat.ofHom ((algebraMap R.{u} (Polynomial Rt.{u})).comp
    (Polynomial.evalRingHom 0)))

lemma g0_comp_p : g0.{u} ≫ p.{u} = chart0.{u} ≫ f.{u} := by
  rw [g0, p, chart0_comp_f, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  change (Polynomial.aeval (Polynomial.C eElem.{u} * Polynomial.X)) (Polynomial.C r) = Polynomial.C r
  simp

lemma g1_comp_p : g1.{u} ≫ p.{u} = chart1.{u} ≫ f.{u} := by
  rw [g1, p, chart1_comp_f, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  simp [Polynomial.algebraMap_eq]

private noncomputable def gFam : (j : ULift.{u} Bool) → chartCover.{u}.X j ⟶ Y.{u}
  | ⟨false⟩ => g0.{u}
  | ⟨true⟩ => g1.{u}

private lemma adj_comp_spec {Z : Scheme.{u}} {A B : CommRingCat.{u}}
    (m : Z ⟶ Spec A) (φ : B ⟶ A) :
    ((ΓSpec.adjunction.homEquiv Z (Opposite.op B)).symm (m ≫ Spec.map φ)).unop =
      φ ≫ ((ΓSpec.adjunction.homEquiv Z (Opposite.op A)).symm m).unop :=
  Quiver.Hom.op_inj (ΓSpec.adjunction.homEquiv_naturality_right_symm m φ.op)

private lemma g_glue_compat (a b : ULift.{u} Bool) :
    pullback.fst (chartCover.{u}.f a) (chartCover.{u}.f b) ≫ gFam.{u} a =
      pullback.snd (chartCover.{u}.f a) (chartCover.{u}.f b) ≫ gFam.{u} b := by
  have h01 : pullback.fst chart0.{u} chart1.{u} ≫ g0.{u} =
      pullback.snd chart0.{u} chart1.{u} ≫ g1.{u} := by
    let Z := pullback chart0.{u} chart1.{u}
    let m0 := pullback.fst chart0.{u} chart1.{u} ≫ g0.{u}
    let m1 := pullback.snd chart0.{u} chart1.{u} ≫ g1.{u}
    have hcomp_s : m0 ≫ p.{u} = m1 ≫ p.{u} := by
      simp only [m0, m1, Category.assoc, g0_comp_p, g1_comp_p]
      rw [← Category.assoc, pullback.condition, Category.assoc]
    apply (ΓSpec.adjunction.homEquiv Z (Opposite.op (.of (Polynomial R.{u})))).symm.injective
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro q
    let h0 : Polynomial R.{u} →+* Γ(Z, ⊤) :=
      ((ΓSpec.adjunction.homEquiv Z (Opposite.op (.of (Polynomial R.{u})))).symm m0).unop.hom
    let h1 : Polynomial R.{u} →+* Γ(Z, ⊤) :=
      ((ΓSpec.adjunction.homEquiv Z (Opposite.op (.of (Polynomial R.{u})))).symm m1).unop.hom
    have hconst : ∀ r : R.{u}, h0 (Polynomial.C r) = h1 (Polynomial.C r) := fun r => by
      have := congrArg (fun m : Z ⟶ S.{u} =>
        ((ΓSpec.adjunction.homEquiv Z (Opposite.op (.of R.{u}))).symm m).unop.hom r) hcomp_s
      dsimp only [m0, m1, p] at this
      rw [adj_comp_spec, adj_comp_spec] at this
      exact this
    have hx : h0 Polynomial.X = h1 Polynomial.X := by
      let r0 : Polynomial R.{u} →+* Γ(Z, ⊤) :=
        ((ΓSpec.adjunction.homEquiv Z (Opposite.op (.of (Polynomial R.{u})))).symm
          (pullback.fst chart0.{u} chart1.{u})).unop.hom
      let r1 : Polynomial Rt.{u} →+* Γ(Z, ⊤) :=
        ((ΓSpec.adjunction.homEquiv Z (Opposite.op (.of (Polynomial Rt.{u})))).symm
          (pullback.snd chart0.{u} chart1.{u})).unop.hom
      have h0x : h0 Polynomial.X = r0 (Polynomial.C eElem.{u}) * r0 Polynomial.X := by
        have := congrArg (fun φ : CommRingCat.of (Polynomial R.{u}) ⟶ Γ(Z, ⊤) => φ.hom Polynomial.X)
          (adj_comp_spec (pullback.fst chart0.{u} chart1.{u})
            (CommRingCat.ofHom (Polynomial.aeval (Polynomial.C eElem.{u} * Polynomial.X)).toRingHom))
        refine this.trans ?_
        change r0 ((Polynomial.aeval (Polynomial.C eElem.{u} * Polynomial.X)) Polynomial.X) = _
        rw [Polynomial.aeval_X, map_mul]
      have h1x : h1 Polynomial.X = 0 := by
        have := congrArg (fun φ : CommRingCat.of (Polynomial R.{u}) ⟶ Γ(Z, ⊤) => φ.hom Polynomial.X)
          (adj_comp_spec (pullback.snd chart0.{u} chart1.{u})
            (CommRingCat.ofHom ((algebraMap R.{u} (Polynomial Rt.{u})).comp
              (Polynomial.evalRingHom 0))))
        refine this.trans ?_
        change r1 ((algebraMap R.{u} (Polynomial Rt.{u})) (Polynomial.evalRingHom 0 Polynomial.X)) = 0
        simp
      have he0 : r0 (Polynomial.C eElem.{u}) = 0 := by
        have hbase : r0 (Polynomial.C eElem.{u}) = r1 (Polynomial.C (algebraMap R.{u} Rt.{u} eElem.{u})) := by
          have := congrArg (fun m : Z ⟶ S.{u} =>
            ((ΓSpec.adjunction.homEquiv Z (Opposite.op (.of R.{u}))).symm m).unop.hom eElem.{u})
            (show pullback.fst chart0.{u} chart1.{u} ≫ chart0.{u} ≫ f.{u} =
                  pullback.snd chart0.{u} chart1.{u} ≫ chart1.{u} ≫ f.{u} by
              rw [← Category.assoc, ← Category.assoc, pullback.condition])
          rw [chart0_comp_f, chart1_comp_f, adj_comp_spec, adj_comp_spec] at this
          exact this
        rw [hbase, eElem_zero_in_Rt, map_zero, map_zero]
      rw [h0x, he0, zero_mul, h1x]
    change h0 q = h1 q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | monomial n c =>
      rw [show Polynomial.monomial n c = Polynomial.C c * Polynomial.X ^ n by
        rw [Polynomial.C_mul_X_pow_eq_monomial],
        map_mul, map_mul, map_pow, map_pow, hconst c, hx]
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  cases a <;> cases b
  · have : Mono chart0.{u} := inferInstance
    change pullback.fst chart0.{u} chart0.{u} ≫ g0.{u} = pullback.snd chart0.{u} chart0.{u} ≫ g0.{u}
    rw [show pullback.fst chart0.{u} chart0.{u} = pullback.snd chart0.{u} chart0.{u} from
      (cancel_mono chart0.{u}).mp pullback.condition]
  · exact h01
  · change pullback.fst chart1.{u} chart0.{u} ≫ g1.{u} = pullback.snd chart1.{u} chart0.{u} ≫ g0.{u}
    have hsym := congrArg ((pullbackSymmetry chart1.{u} chart0.{u}).hom ≫ ·) h01.symm
    simpa [Category.assoc] using hsym
  · have : Mono chart1.{u} := inferInstance
    change pullback.fst chart1.{u} chart1.{u} ≫ g1.{u} = pullback.snd chart1.{u} chart1.{u} ≫ g1.{u}
    rw [show pullback.fst chart1.{u} chart1.{u} = pullback.snd chart1.{u} chart1.{u} from
      (cancel_mono chart1.{u}).mp pullback.condition]

noncomputable def g : X.{u} ⟶ Y.{u} :=
  chartCover.{u}.glueMorphisms gFam.{u} g_glue_compat.{u}

lemma chart0_comp_g : chart0.{u} ≫ g.{u} = g0.{u} :=
  chartCover.{u}.ι_glueMorphisms gFam.{u} g_glue_compat.{u} ⟨false⟩

lemma chart1_comp_g : chart1.{u} ≫ g.{u} = g1.{u} :=
  chartCover.{u}.ι_glueMorphisms gFam.{u} g_glue_compat.{u} ⟨true⟩

lemma g_comp_p : g.{u} ≫ p.{u} = f.{u} := by
  apply chartCover.{u}.hom_ext
  rintro ⟨j⟩
  cases j
  · change chart0.{u} ≫ g.{u} ≫ p.{u} = chart0.{u} ≫ f.{u}
    rw [← Category.assoc, chart0_comp_g, g0_comp_p]
  · change chart1.{u} ≫ g.{u} ≫ p.{u} = chart1.{u} ≫ f.{u}
    rw [← Category.assoc, chart1_comp_g, g1_comp_p]

/-! ### Main disproof -/

theorem main_disproof : ¬ (type_of% @OMA.S_mo_34829.main.{u}) := by
  intro H
  obtain ⟨s, _, hfs⟩ := H f.{u} p.{u} i.{u}
    lfp_f.{u} quasiCompact_f.{u} quasiSeparated_f.{u}
    lfp_p.{u} quasiCompact_p.{u} quasiSeparated_p.{u}
    isAffineHom_p.{u} flat_f.{u} surjective_f.{u} isSeparated_f.{u}
    geometricallyConnected_f.{u} geometricallyReduced_f.{u}
    isImmersion_i.{u} denseRange_i.{u} isProper_pullback_snd_f_i.{u}
    g.{u} g_comp_p.{u}
  have heq : (chart0.{u} ≫ f.{u}) ≫ s = g0.{u} := by
    rw [Category.assoc, hfs, chart0_comp_g]
  rw [chart0_comp_f, g0] at heq
  let sHom : CommRingCat.of (Polynomial R.{u}) ⟶ CommRingCat.of R.{u} := Spec.preimage s
  have hs : Spec.map sHom = s := Spec.map_preimage s
  rw [← hs, ← Spec.map_comp] at heq
  have hring : sHom ≫ CommRingCat.ofHom (algebraMap R.{u} (Polynomial R.{u})) =
      CommRingCat.ofHom (Polynomial.aeval (Polynomial.C eElem.{u} * Polynomial.X)).toRingHom :=
    Spec.map_injective heq
  have hX := congrArg (fun φ : CommRingCat.of (Polynomial R.{u}) ⟶ CommRingCat.of (Polynomial R.{u}) =>
    Polynomial.coeff (φ.hom Polynomial.X) 1) hring
  have hLHS : Polynomial.coeff (Polynomial.C (sHom.hom Polynomial.X)) 1 = 0 := by simp
  have hRHS : Polynomial.coeff (Polynomial.C eElem.{u} * Polynomial.X) 1 = eElem.{u} := by simp
  change Polynomial.coeff (Polynomial.C (sHom.hom Polynomial.X)) 1 =
    Polynomial.coeff ((Polynomial.aeval (Polynomial.C eElem.{u} * Polynomial.X)) Polynomial.X) 1 at hX
  rw [Polynomial.aeval_X, hLHS, hRHS] at hX
  exact eElem_ne_zero.{u} hX.symm

end OMA.P_mo_34829

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_34829.main) :=
  OMA.P_mo_34829.main_disproof
