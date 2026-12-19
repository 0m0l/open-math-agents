import OMAReductions.R_mo_361229_R1_H3_R1_H1_R1

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
section
namespace ProfiniteDomain.Arithmetic

theorem int_jacobson_bot : Ideal.jacobson (⊥ : Ideal ℤ) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  have hu := (Ideal.mem_jacobson_bot.mp hx) x
  rcases Int.isUnit_iff.mp hu with h | h
  · nlinarith [sq_nonneg x]
  · nlinarith [sq_nonneg x]

theorem int_isJacobsonRing : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    exact int_jacobson_bot
  · let : P.IsMaximal := hP.isMaximal_of_ne_bot h
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A field which is a finite integer module must be a finite field. -/
theorem finite_field_of_finite_int_module (K : Type*) [Field K] [Module.Finite ℤ K] :
    Finite K := by
  have hchar : ringChar K ≠ 0 := by
    intro h
    let : CharP K 0 := h ▸ (inferInstance : CharP K (ringChar K))
    let : CharZero K := CharP.charP_to_charZero K
    exact Int.not_isField
      (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective ℤ K)
        (Field.toIsField K))
  let : NeZero (ringChar K) := ⟨hchar⟩
  let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let : Module.Finite (ZMod (ringChar K)) K :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
  exact Module.finite_of_finite (ZMod (ringChar K))

/-- The arithmetic Nullstellensatz in the finite-field form needed by the completion argument. -/
theorem finite_field_of_finiteType_int (K : Type*) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  let : IsJacobsonRing ℤ := int_isJacobsonRing
  let : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  exact finite_field_of_finite_int_module K

/-- Every closed residue field of a finite-type integer algebra is finite. -/
theorem finite_closed_residue (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (m : MaximalSpectrum R) : Finite (R ⧸ m.1) := by
  let := Ideal.Quotient.field m.1
  refine @finite_field_of_finiteType_int (R ⧸ m.1) (Ideal.Quotient.field m.1) ?_
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mk m.1).toIntAlgHom
    Ideal.Quotient.mk_surjective


end ProfiniteDomain.Arithmetic

namespace ProfiniteDomain.Decomposition

/-- Homomorphisms into a finite target are determined by their values on a
finite set of algebra generators. -/
theorem finite_homs_to_finite (R K : Type*) [CommRing R] [CommRing K]
    [Algebra.FiniteType ℤ R] [Finite K] : Finite (R →+* K) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ R).FG)
  let eval (f : R →+* K) (i : s) := f i.1
  apply Finite.of_injective eval
  intro f g he
  apply RingHom.toIntAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro x hx
  exact congrFun he ⟨x, hx⟩

/-- Every residue-field norm occurs at only finitely many closed points of
a finite-type integer algebra with finite residue fields. -/
theorem finite_closedPointsOfNorm (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1)) (q : ℕ) :
    Finite {m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q} := by
  classical
  let T := {m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q}
  rcases isEmpty_or_nonempty T with h | h
  · exact inferInstanceAs (Finite T)
  let b : T := Classical.choice h
  let k (m : T) := R ⧸ m.1.1
  let (m : T) : Field (k m) := Ideal.Quotient.field m.1.1
  let (m : T) : Fintype (k m) := @Fintype.ofFinite (k m) (hres m.1)
  let e (m : T) : k m ≃+* k b := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact m.2.trans b.2.symm)
  let f (m : T) : R →+* k b := (e m).toRingHom.comp (Ideal.Quotient.mk m.1.1)
  have hk (m : T) : RingHom.ker (f m) = m.1.1 :=
    (RingHom.ker_comp_of_injective _ (e m).injective).trans Ideal.mk_ker
  let : Finite (R →+* k b) := finite_homs_to_finite R (k b)
  apply Finite.of_injective f
  intro u v huv
  apply Subtype.ext
  apply MaximalSpectrum.ext
  exact (hk u).symm.trans ((congrArg RingHom.ker huv).trans (hk v))


end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.ArithmeticCoefficientFibers

open NumberField IsDedekindDomain

variable (K A : Type*) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

omit [NumberField K] in
/-- The contraction of a closed point to the coefficient ring is maximal. -/
theorem coefficientIdeal_isMaximal (m : MaximalSpectrum A) :
    (m.asIdeal.comap (algebraMap (RingOfIntegers K) A)).IsMaximal := by
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  let : Finite (RingOfIntegers K ⧸
      m.asIdeal.comap (algebraMap (RingOfIntegers K) A)) :=
    Finite.of_injective
      (Ideal.quotientMap m.asIdeal (algebraMap (RingOfIntegers K) A) le_rfl)
      Ideal.quotientMap_injective
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- Every closed point has an actual nonzero coefficient prime. -/
noncomputable def coefficientPrime (m : MaximalSpectrum A) :
    HeightOneSpectrum (RingOfIntegers K) :=
  ⟨m.asIdeal.comap (algebraMap (RingOfIntegers K) A),
    (coefficientIdeal_isMaximal K A m).isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField (coefficientIdeal_isMaximal K A m)
      (RingOfIntegers.not_isField K)⟩

@[simp]
theorem coefficientPrime_asIdeal (m : MaximalSpectrum A) :
    (coefficientPrime K A m).asIdeal =
      m.asIdeal.comap (algebraMap (RingOfIntegers K) A) := rfl

/-- The canonical embedding of the coefficient residue field into the closed residue field. -/
noncomputable def coefficientResidueMap (m : MaximalSpectrum A) :
    (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) →+* (A ⧸ m.asIdeal) :=
  Ideal.quotientMap m.asIdeal (algebraMap (RingOfIntegers K) A) le_rfl

theorem coefficientResidueMap_injective (m : MaximalSpectrum A) :
    Function.Injective (coefficientResidueMap K A m) :=
  Ideal.quotientMap_injective

@[simp]
theorem coefficientResidueMap_mk (m : MaximalSpectrum A) (x : RingOfIntegers K) :
    coefficientResidueMap K A m (Ideal.Quotient.mk (coefficientPrime K A m).asIdeal x) =
      Ideal.Quotient.mk m.asIdeal (algebraMap (RingOfIntegers K) A x) := rfl

/-- The quotient algebra structure is the canonical one induced by the coefficient map. -/
noncomputable abbrev coefficientResidueAlgebra (m : MaximalSpectrum A) :
    Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) (A ⧸ m.asIdeal) :=
  Ideal.Quotient.algebraQuotientOfLEComap le_rfl

theorem coefficientResidueAlgebra_map (m : MaximalSpectrum A) :
    let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
      (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
    algebraMap (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
      (A ⧸ m.asIdeal) = coefficientResidueMap K A m := rfl

theorem coefficientResidue_finite (m : MaximalSpectrum A) :
    Finite (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) := by
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  exact Finite.of_injective (coefficientResidueMap K A m)
    (coefficientResidueMap_injective K A m)

/-- This is a finite extension with the actual quotient algebra structure. -/
theorem coefficientResidue_moduleFinite (m : MaximalSpectrum A) :
    let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
      (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
    Module.Finite (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
      (A ⧸ m.asIdeal) := by
  let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
    (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  infer_instance

/-- The relative residue degree over the coefficient prime. -/
noncomputable def residueDegree (m : MaximalSpectrum A) : ℕ :=
  let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
    (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
  Module.finrank (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) (A ⧸ m.asIdeal)

theorem residueDegree_pos (m : MaximalSpectrum A) : 0 < residueDegree K A m := by
  let := Ideal.Quotient.field (coefficientPrime K A m).asIdeal
  let := Ideal.Quotient.field m.asIdeal
  let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
    (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  change 0 < Module.finrank
    (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) (A ⧸ m.asIdeal)
  exact Module.finrank_pos

/-- The absolute closed-point cardinal is the coefficient-prime norm to the relative degree. -/
theorem residue_card_eq_norm_pow (m : MaximalSpectrum A) :
    Nat.card (A ⧸ m.asIdeal) =
      Ideal.absNorm (coefficientPrime K A m).asIdeal ^ residueDegree K A m := by
  let := Ideal.Quotient.field (coefficientPrime K A m).asIdeal
  let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
    (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  change Nat.card (A ⧸ m.asIdeal) =
    Nat.card (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) ^
      Module.finrank (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) (A ⧸ m.asIdeal)
  exact Module.natCard_eq_pow_finrank

/-- Closed points indexed by their actual coefficient prime and relative residue degree. -/
def ClosedPointFiber (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :=
  {m : MaximalSpectrum A // coefficientPrime K A m = p ∧ residueDegree K A m = n}

theorem closedPointFiber_card (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ)
    (m : ClosedPointFiber K A p n) :
    Nat.card (A ⧸ m.1.asIdeal) = Ideal.absNorm p.asIdeal ^ n := by
  rw [residue_card_eq_norm_pow K A m.1, m.2.1, m.2.2]

theorem closedPointFiber_zero_isEmpty (p : HeightOneSpectrum (RingOfIntegers K)) :
    IsEmpty (ClosedPointFiber K A p 0) :=
  ⟨fun m => (Nat.ne_of_gt (residueDegree_pos K A m.1)) m.2.2⟩

theorem closedPointFiber_finite (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :
    Finite (ClosedPointFiber K A p n) := by
  let : Finite {m : MaximalSpectrum A //
      Nat.card (A ⧸ m.asIdeal) = Ideal.absNorm p.asIdeal ^ n} :=
    Decomposition.finite_closedPointsOfNorm A (Arithmetic.finite_closed_residue A)
      (Ideal.absNorm p.asIdeal ^ n)
  let f : ClosedPointFiber K A p n →
      {m : MaximalSpectrum A // Nat.card (A ⧸ m.asIdeal) = Ideal.absNorm p.asIdeal ^ n} :=
    fun m => ⟨m.1, closedPointFiber_card K A p n m⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : {m : MaximalSpectrum A //
    Nat.card (A ⧸ m.asIdeal) = Ideal.absNorm p.asIdeal ^ n} => z.1) h

/-- A genuine reindexing of every closed point by coefficient prime and relative degree. -/
noncomputable def closedPointFiberEquiv :
    (Σ p : HeightOneSpectrum (RingOfIntegers K), Σ n : ℕ, ClosedPointFiber K A p n) ≃
      MaximalSpectrum A where
  toFun x := x.2.2.1
  invFun m := ⟨coefficientPrime K A m, residueDegree K A m, m, rfl, rfl⟩
  left_inv := by
    rintro ⟨p, n, m, hp, hn⟩
    cases hp
    cases hn
    rfl
  right_inv _ := rfl

end ProfiniteDomain.ArithmeticCoefficientFibers


namespace ProfiniteDomain.ArithmeticCoefficientFibers

open NumberField IsDedekindDomain

/-- Closed points of a quotient are exactly the closed points containing its defining ideal. -/
noncomputable def quotientClosedPointsEquiv (A : Type*) [CommRing A] (I : Ideal A) :
    MaximalSpectrum (A ⧸ I) ≃ {m : MaximalSpectrum A // I ≤ m.asIdeal} where
  toFun M :=
    ⟨⟨M.asIdeal.comap (Ideal.Quotient.mk I),
      Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective⟩, by
      intro x hx
      change Ideal.Quotient.mk I x ∈ M.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact M.asIdeal.zero_mem⟩
  invFun m :=
    ⟨m.1.asIdeal.map (Ideal.Quotient.mk I),
      Ideal.IsMaximal.map_of_surjective_of_ker_le
        (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
        (by simpa only [Ideal.mk_ker] using m.2)⟩
  left_inv M := by
    apply MaximalSpectrum.ext
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective M.asIdeal
  right_inv m := by
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact Ideal.comap_map_mk m.2

/-- The residue-field identification across a quotient retains the coefficient quotient algebra. -/
noncomputable def quotientResidueAlgEquiv (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (p : Ideal R) (m : Ideal A)
    (h : p ≤ m.comap (algebraMap R A)) :
    let : Algebra (R ⧸ p) (A ⧸ m) := Ideal.Quotient.algebraQuotientOfLEComap h
    ((A ⧸ p.map (algebraMap R A)) ⧸
      m.map (Ideal.Quotient.mk (p.map (algebraMap R A)))) ≃ₐ[R ⧸ p] (A ⧸ m) := by
  let : Algebra (R ⧸ p) (A ⧸ m) := Ideal.Quotient.algebraQuotientOfLEComap h
  refine
    { __ := (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_le_iff_le_comap.mpr h))
      commutes' := ?_ }
  rintro ⟨r⟩
  rfl

variable (K A : Type*) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

/-- The finite-field fiber ring over the actual coefficient prime. -/
abbrev coefficientQuotientRing (p : HeightOneSpectrum (RingOfIntegers K)) :=
  A ⧸ p.asIdeal.map (algebraMap (RingOfIntegers K) A)

omit [NumberField K] in
theorem coefficientQuotientRing_finiteType (p : HeightOneSpectrum (RingOfIntegers K)) :
    Algebra.FiniteType (RingOfIntegers K ⧸ p.asIdeal) (coefficientQuotientRing K A p) := by
  let : Algebra.FiniteType (RingOfIntegers K) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ (RingOfIntegers K) A
  exact Algebra.FiniteType.of_restrictScalars_finiteType (RingOfIntegers K)
    (RingOfIntegers K ⧸ p.asIdeal) (coefficientQuotientRing K A p)

theorem coefficientPrime_eq_iff_map_le (p : HeightOneSpectrum (RingOfIntegers K))
    (m : MaximalSpectrum A) :
    coefficientPrime K A m = p ↔
      p.asIdeal.map (algebraMap (RingOfIntegers K) A) ≤ m.asIdeal := by
  constructor
  · intro h
    apply Ideal.map_le_iff_le_comap.mpr
    change p.asIdeal ≤ (coefficientPrime K A m).asIdeal
    rw [h]
  · intro h
    apply HeightOneSpectrum.ext
    exact (p.isMaximal.eq_of_le (coefficientPrime K A m).isPrime.ne_top
      (Ideal.map_le_iff_le_comap.mp h)).symm

abbrev CoefficientPrimeFiber (p : HeightOneSpectrum (RingOfIntegers K)) :=
  {m : MaximalSpectrum A // coefficientPrime K A m = p}

/-- The actual quotient spectrum coincides with the arithmetic coefficient-prime fiber. -/
noncomputable def coefficientQuotientEquiv (p : HeightOneSpectrum (RingOfIntegers K)) :
    MaximalSpectrum (coefficientQuotientRing K A p) ≃ CoefficientPrimeFiber K A p :=
  (quotientClosedPointsEquiv A (p.asIdeal.map (algebraMap (RingOfIntegers K) A))).trans
    { toFun := fun m => ⟨m.1, (coefficientPrime_eq_iff_map_le K A p m.1).mpr m.2⟩
      invFun := fun m => ⟨m.1, (coefficientPrime_eq_iff_map_le K A p m.1).mp m.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp]
theorem coefficientQuotientEquiv_asIdeal (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    (coefficientQuotientEquiv K A p M).1.asIdeal =
      M.asIdeal.comap (Ideal.Quotient.mk (p.asIdeal.map (algebraMap (RingOfIntegers K) A))) :=
  rfl

/-- The coefficient residue algebra at a point in a fixed prime fiber. -/
noncomputable abbrev coefficientPrimeFiberResidueAlgebra
    (p : HeightOneSpectrum (RingOfIntegers K)) (m : CoefficientPrimeFiber K A p) :
    Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp ((coefficientPrime_eq_iff_map_le K A p m.1).mp m.2))

/-- The quotient-spectrum equivalence preserves the full residue algebra over O_K/p. -/
noncomputable def coefficientQuotientResidueEquiv
    (p : HeightOneSpectrum (RingOfIntegers K)) (m : CoefficientPrimeFiber K A p) :
    let : Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
      coefficientPrimeFiberResidueAlgebra K A p m
    ((coefficientQuotientRing K A p) ⧸
      ((coefficientQuotientEquiv K A p).symm m).asIdeal) ≃ₐ[RingOfIntegers K ⧸ p.asIdeal]
        (A ⧸ m.1.asIdeal) :=
  quotientResidueAlgEquiv (RingOfIntegers K) A p.asIdeal m.1.asIdeal
    (Ideal.map_le_iff_le_comap.mp ((coefficientPrime_eq_iff_map_le K A p m.1).mp m.2))

/-- The relative degree calculated directly in the finite-field fiber ring. -/
noncomputable def coefficientQuotientResidueDegree
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) : ℕ :=
  Module.finrank (RingOfIntegers K ⧸ p.asIdeal)
    ((coefficientQuotientRing K A p) ⧸ M.asIdeal)

theorem coefficientPrimeFiber_finrank (p : HeightOneSpectrum (RingOfIntegers K))
    (m : CoefficientPrimeFiber K A p) :
    let : Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
      coefficientPrimeFiberResidueAlgebra K A p m
    Module.finrank (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) =
      residueDegree K A m.1 := by
  rcases m with ⟨m, hm⟩
  subst p
  rfl

theorem coefficientQuotientResidueDegree_symm
    (p : HeightOneSpectrum (RingOfIntegers K)) (m : CoefficientPrimeFiber K A p) :
    coefficientQuotientResidueDegree K A p ((coefficientQuotientEquiv K A p).symm m) =
      residueDegree K A m.1 := by
  let : Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
    coefficientPrimeFiberResidueAlgebra K A p m
  exact (coefficientQuotientResidueEquiv K A p m).toLinearEquiv.finrank_eq.trans
    (coefficientPrimeFiber_finrank K A p m)

theorem coefficientQuotientResidueDegree_eq
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    coefficientQuotientResidueDegree K A p M =
      residueDegree K A (coefficientQuotientEquiv K A p M).1 := by
  simpa only [Equiv.symm_apply_apply] using
    coefficientQuotientResidueDegree_symm K A p (coefficientQuotientEquiv K A p M)

theorem coefficientQuotientResidueDegree_pos
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    0 < coefficientQuotientResidueDegree K A p M := by
  rw [coefficientQuotientResidueDegree_eq]
  exact residueDegree_pos K A _

theorem coefficientQuotientResidue_card
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    Nat.card ((coefficientQuotientRing K A p) ⧸ M.asIdeal) =
      Nat.card (A ⧸ (coefficientQuotientEquiv K A p M).1.asIdeal) := by
  let : Algebra (RingOfIntegers K ⧸ p.asIdeal)
    (A ⧸ (coefficientQuotientEquiv K A p M).1.asIdeal) :=
    coefficientPrimeFiberResidueAlgebra K A p (coefficientQuotientEquiv K A p M)
  simpa only [Equiv.symm_apply_apply] using
    Nat.card_congr (coefficientQuotientResidueEquiv K A p
      (coefficientQuotientEquiv K A p M)).toEquiv

abbrev CoefficientQuotientDegreeFiber (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :=
  {M : MaximalSpectrum (coefficientQuotientRing K A p) //
    coefficientQuotientResidueDegree K A p M = n}

/-- Degree-n closed points of the finite-field quotient are the actual arithmetic (p,n) fiber. -/
noncomputable def coefficientDegreeFiberEquiv (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :
    CoefficientQuotientDegreeFiber K A p n ≃ ClosedPointFiber K A p n where
  toFun M :=
    ⟨(coefficientQuotientEquiv K A p M.1).1,
      (coefficientQuotientEquiv K A p M.1).2,
      (coefficientQuotientResidueDegree_eq K A p M.1).symm.trans M.2⟩
  invFun m :=
    ⟨(coefficientQuotientEquiv K A p).symm ⟨m.1, m.2.1⟩,
      (coefficientQuotientResidueDegree_symm K A p ⟨m.1, m.2.1⟩).trans m.2.2⟩
  left_inv M := by
    apply Subtype.ext
    exact (coefficientQuotientEquiv K A p).symm_apply_apply M.1
  right_inv m := by
    apply Subtype.ext
    exact congrArg (fun x : CoefficientPrimeFiber K A p => x.1)
      ((coefficientQuotientEquiv K A p).apply_symm_apply ⟨m.1, m.2.1⟩)

theorem coefficientDegreeFiber_card (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :
    Nat.card (CoefficientQuotientDegreeFiber K A p n) =
      Nat.card (ClosedPointFiber K A p n) :=
  Nat.card_congr (coefficientDegreeFiberEquiv K A p n)

theorem coefficientDegreeFiber_finite (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :
    Finite (CoefficientQuotientDegreeFiber K A p n) := by
  let : Finite (ClosedPointFiber K A p n) := closedPointFiber_finite K A p n
  exact Finite.of_injective (coefficientDegreeFiberEquiv K A p n)
    (coefficientDegreeFiberEquiv K A p n).injective

/-- Reindexing first by coefficient prime and then by residue degree. -/
noncomputable def coefficientQuotientFiberSigmaEquiv :
    (Σ p : HeightOneSpectrum (RingOfIntegers K), Σ n : ℕ,
      CoefficientQuotientDegreeFiber K A p n) ≃ MaximalSpectrum A :=
  (Equiv.sigmaCongrRight fun p => Equiv.sigmaCongrRight fun n =>
    coefficientDegreeFiberEquiv K A p n).trans (closedPointFiberEquiv K A)

/-- The same arithmetic closed points can be indexed first by degree and then by prime. -/
noncomputable def coefficientQuotientDegreeSigmaEquiv :
    (Σ n : ℕ, Σ p : HeightOneSpectrum (RingOfIntegers K),
      CoefficientQuotientDegreeFiber K A p n) ≃ MaximalSpectrum A :=
  (show (Σ n : ℕ, Σ p : HeightOneSpectrum (RingOfIntegers K),
      CoefficientQuotientDegreeFiber K A p n) ≃
    (Σ p : HeightOneSpectrum (RingOfIntegers K), Σ n : ℕ,
      CoefficientQuotientDegreeFiber K A p n) from
    { toFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
      invFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
      left_inv := by rintro ⟨n, p, M⟩; rfl
      right_inv := by rintro ⟨p, n, M⟩; rfl }).trans
    (coefficientQuotientFiberSigmaEquiv K A)

end ProfiniteDomain.ArithmeticCoefficientFibers

namespace ProfiniteDomain.ClosedPointDegree

/-- The residue extension degree of an actual closed point over the given field. -/
noncomputable def degree (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    (m : MaximalSpectrum A) : ℕ :=
  Module.finrank k (A ⧸ m.1)

theorem degree_pos (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (m : MaximalSpectrum A) : 0 < degree k A m := by
  letI := Ideal.Quotient.field m.1
  letI : Module.Finite k (A ⧸ m.1) := finite_of_finite_type_of_isJacobsonRing k _
  exact Module.finrank_pos

theorem residue_card_eq (k A : Type*) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : MaximalSpectrum A) :
    Nat.card (A ⧸ m.1) = Nat.card k ^ degree k A m := by
  letI := Ideal.Quotient.field m.1
  letI : Module.Finite k (A ⧸ m.1) := finite_of_finite_type_of_isJacobsonRing k _
  letI : Finite (A ⧸ m.1) := Module.finite_of_finite k
  exact Module.natCard_eq_pow_finrank

/-- Finite type gives a finite set of maps into every finite coefficient algebra. -/
theorem finite_algHom (k A K : Type*) [CommRing k] [CommRing A] [CommRing K]
    [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [Finite K] :
    Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  let restriction : (A →ₐ[k] K) → (Fin n → K) :=
    fun f i => f (g (MvPolynomial.X i))
  apply Finite.of_injective restriction
  intro f h he
  have hc : f.comp g = h.comp g := MvPolynomial.algHom_ext fun i =>
    congrFun he i
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := hg a
  exact DFunLike.congr_fun hc p

/-- Closed points of a fixed residue degree inject into points over an extension
of that degree. No choice of embeddings changes the recovered closed kernel. -/
theorem card_degree_le_points (k A K : Type*) [Field k] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [Finite K]
    (n : ℕ) (hK : Module.finrank k K = n) :
    Finite {m : MaximalSpectrum A // degree k A m = n} ∧
      Nat.card {m : MaximalSpectrum A // degree k A m = n} ≤ Nat.card (A →ₐ[k] K) := by
  classical
  letI : Finite (A →ₐ[k] K) := finite_algHom k A K
  let point := {m : MaximalSpectrum A // degree k A m = n}
  have chooseHom (m : point) : Nonempty ((A ⧸ m.1.1) →ₐ[k] K) := by
    letI := Ideal.Quotient.field m.1.1
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    change degree k A m.1 ∣ Module.finrank k K
    rw [m.2, hK]
  let f (m : point) : A →ₐ[k] K :=
    (Classical.choice (chooseHom m)).comp (Ideal.Quotient.mkₐ k m.1.1)
  have hker (m : point) : RingHom.ker (f m).toRingHom = m.1.1 := by
    letI := Ideal.Quotient.field m.1.1
    exact (RingHom.ker_comp_of_injective _
      (Classical.choice (chooseHom m)).injective).trans Ideal.mk_ker
  have hi : Function.Injective f := by
    intro m l he
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact (hker m).symm.trans
      ((congrArg (fun h : A →ₐ[k] K => RingHom.ker h.toRingHom) he).trans (hker l))
  exact ⟨Finite.of_injective f hi, Nat.card_le_card_of_injective f hi⟩

/-- A point over the coefficient field is surjective. -/
theorem base_point_surjective (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    (f : A →ₐ[k] k) : Function.Surjective f :=
  fun x => ⟨algebraMap k A x, f.commutes x⟩

/-- Kernels distinguish maps into the coefficient field itself. -/
theorem base_point_kernel_injective (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    Function.Injective (fun f : A →ₐ[k] k => RingHom.ker f.toRingHom) := by
  intro f g he
  change RingHom.ker f.toRingHom = RingHom.ker g.toRingHom at he
  apply AlgHom.ext
  intro a
  have hm : a - algebraMap k A (f a) ∈ RingHom.ker f.toRingHom := by
    change f (a - algebraMap k A (f a)) = 0
    simp only [map_sub, f.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [he] at hm
  change g (a - algebraMap k A (f a)) = 0 at hm
  simp only [map_sub, g.commutes, Algebra.algebraMap_self_apply] at hm
  exact (sub_eq_zero.mp hm).symm

/-- Degree-one closed points are exactly rational points, with multiplicity one. -/
noncomputable def degreeOneEquiv (k A : Type*) [Field k] [Finite k] [CommRing A]
    [Algebra k A] :
    (A →ₐ[k] k) ≃ {m : MaximalSpectrum A // degree k A m = 1} := by
  classical
  let kernelPoint (f : A →ₐ[k] k) : MaximalSpectrum A :=
    ⟨RingHom.ker f.toRingHom,
      RingHom.ker_isMaximal_of_surjective f.toRingHom (base_point_surjective k A f)⟩
  have hk (f : A →ₐ[k] k) : degree k A (kernelPoint f) = 1 := by
    change Module.finrank k (A ⧸ RingHom.ker f.toRingHom) = 1
    let e : (A ⧸ RingHom.ker f.toRingHom) ≃ₐ[k] k :=
      Ideal.quotientKerAlgEquivOfSurjective (base_point_surjective k A f)
    simpa only [Module.finrank_self] using e.toLinearEquiv.finrank_eq
  let toPoint (f : A →ₐ[k] k) := (⟨kernelPoint f, hk f⟩ :
    {m : MaximalSpectrum A // degree k A m = 1})
  apply Equiv.ofBijective toPoint
  constructor
  · intro f g he
    apply base_point_kernel_injective k A
    exact congrArg (fun m : {m : MaximalSpectrum A // degree k A m = 1} => m.1.1) he
  · intro m
    letI := Ideal.Quotient.field m.1.1
    have hh : Nonempty ((A ⧸ m.1.1) →ₐ[k] k) := by
      apply FiniteField.nonempty_algHom_of_finrank_dvd
      change degree k A m.1 ∣ Module.finrank k k
      rw [m.2, Module.finrank_self]
    let g := Classical.choice hh
    let f := g.comp (Ideal.Quotient.mkₐ k m.1.1)
    refine ⟨f, ?_⟩
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact (RingHom.ker_comp_of_injective _ g.injective).trans Ideal.mk_ker

theorem card_degree_one (k A : Type*) [Field k] [Finite k] [CommRing A] [Algebra k A] :
    Nat.card {m : MaximalSpectrum A // degree k A m = 1} = Nat.card (A →ₐ[k] k) :=
  Nat.card_congr (degreeOneEquiv k A).symm

end ProfiniteDomain.ClosedPointDegree

namespace ProfiniteDomain.FiniteExtensions

/-- Every positive degree occurs over the actual given finite coefficient field.
The algebra structure is constructed, rather than replacing the coefficient field
by an abstract field of the same cardinality. -/
theorem exists_extension (k : Type) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (_field : Field K) (_algebra : Algebra k K),
      Finite K ∧ Module.finrank k K = n ∧ Nat.card K = Nat.card k ^ n := by
  classical
  letI := Fintype.ofFinite k
  obtain ⟨p, hchar, _r, hp, _hc⟩ := FiniteField.card' k
  letI : CharP k p := hchar
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let r := Module.finrank (ZMod p) k
  have hr : 0 < r := Module.finrank_pos
  let K := GaloisField p (r * n)
  have hK : Module.finrank (ZMod p) K = r * n :=
    GaloisField.finrank p (mul_ne_zero (Nat.ne_of_gt hr) (Nat.ne_of_gt hn))
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod p) (K := k) (L := K) (by rw [hK]; exact dvd_mul_right r n)
  letI : Algebra k K := f.toRingHom.toAlgebra
  letI : IsScalarTower (ZMod p) k K :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hdegree : Module.finrank k K = n := by
    have hmul := Module.finrank_mul_finrank (ZMod p) k K
    rw [hK] at hmul
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  refine ⟨K, inferInstance, inferInstance, inferInstance, hdegree, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := k), hdegree]

end ProfiniteDomain.FiniteExtensions

namespace ProfiniteDomain.ClosedPointCounts

open ProfiniteDomain.ClosedPointDegree

theorem finite_degree_stratum (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (n : ℕ) :
    Finite {m : MaximalSpectrum A // degree k A m = n} := by
  classical
  by_cases hn : n = 0
  · subst n
    haveI : IsEmpty {m : MaximalSpectrum A // degree k A m = 0} :=
      ⟨fun m => (Nat.ne_of_gt (degree_pos k A m.1)) m.2⟩
    infer_instance
  · obtain ⟨K, hField, hAlg, hFinite, hdegree, _hcard⟩ :=
      FiniteExtensions.exists_extension k n (Nat.pos_of_ne_zero hn)
    letI : Field K := hField
    letI : Algebra k K := hAlg
    letI : Finite K := hFinite
    exact (card_degree_le_points k A K n hdegree).1

theorem card_degree_zero (k A : Type) [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] :
    Nat.card {m : MaximalSpectrum A // degree k A m = 0} = 0 := by
  classical
  haveI : IsEmpty {m : MaximalSpectrum A // degree k A m = 0} :=
    ⟨fun m => (Nat.ne_of_gt (degree_pos k A m.1)) m.2⟩
  letI := Fintype.ofFinite {m : MaximalSpectrum A // degree k A m = 0}
  simp [Nat.card_eq_fintype_card]

/-- A uniform point bound over all finite extensions bounds every actual
closed-point degree stratum, with the same exponent and constant. -/
theorem degree_count_upper (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) (n : ℕ) :
    Nat.card {m : MaximalSpectrum A // degree k A m = n} ≤ M * Nat.card k ^ (n * d) := by
  by_cases hn : n = 0
  · subst n
    rw [card_degree_zero k A]
    exact Nat.zero_le _
  · obtain ⟨K, hField, hAlg, hFinite, hdegree, hcard⟩ :=
      FiniteExtensions.exists_extension k n (Nat.pos_of_ne_zero hn)
    letI : Field K := hField
    letI : Algebra k K := hAlg
    letI : Finite K := hFinite
    calc
      _ ≤ Nat.card (A →ₐ[k] K) := (card_degree_le_points k A K n hdegree).2
      _ ≤ M * Nat.card K ^ d := pointBound K
      _ = _ := by rw [hcard, pow_mul]

/-- The leading-dimensional normalization of the actual closed-point degree count. -/
noncomputable def coefficient (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (d n : ℕ) : ℝ :=
  (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) /
    ((Nat.card k : ℝ) ^ d) ^ n

theorem coefficient_zero (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (d : ℕ) : coefficient k A d 0 = 0 := by
  simp only [coefficient, card_degree_zero k A, Nat.cast_zero, zero_div]

theorem coefficient_one (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] (d : ℕ) :
    coefficient k A d 1 = (Nat.card (A →ₐ[k] k) : ℝ) / (Nat.card k : ℝ) ^ d := by
  simp only [coefficient, card_degree_one k A, pow_one]

theorem coefficient_bounds (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) (n : ℕ) :
    0 ≤ coefficient k A d n ∧ coefficient k A d n ≤ (M : ℝ) := by
  have hq : 0 < (Nat.card k : ℝ) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card k)
  have hd : 0 < ((Nat.card k : ℝ) ^ d) ^ n := pow_pos (pow_pos hq d) n
  refine ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_iff₀ hd).2 ?_⟩
  have h : (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) ≤
      (M : ℝ) * (Nat.card k : ℝ) ^ (n * d) := by
    exact_mod_cast degree_count_upper k A d M pointBound n
  have hp : (Nat.card k : ℝ) ^ (n * d) = ((Nat.card k : ℝ) ^ d) ^ n := by
    rw [Nat.mul_comm n d, pow_mul]
  rwa [hp] at h

/-- An actual closed-point norm weight is exactly the geometric weight at its
positive residue extension degree. -/
theorem residue_weight_eq (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (s : ℝ) (m : MaximalSpectrum A) :
    (Nat.card (A ⧸ m.1) : ℝ) ^ s =
      ((Nat.card k : ℝ) ^ s) ^ degree k A m := by
  rw [residue_card_eq k A m, Nat.cast_pow]
  exact (Real.rpow_pow_comm (Nat.cast_nonneg _) s (degree k A m)).symm

/-- Normalizing the count cancels precisely the leading-dimensional part of the
actual residue-norm exponent. -/
theorem coefficient_weight (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] (d n : ℕ) (t : ℝ) :
    (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) *
        ((Nat.card k : ℝ) ^ (-((d : ℝ) + 1 + t))) ^ n =
      coefficient k A d n * ((Nat.card k : ℝ) ^ (-(1 + t))) ^ n := by
  let q := (Nat.card k : ℝ)
  have hq : 0 < q := by
    change 0 < (Nat.card k : ℝ)
    exact_mod_cast (Nat.card_pos : 0 < Nat.card k)
  have hscale : q ^ d * q ^ (-((d : ℝ) + 1 + t)) = q ^ (-(1 + t)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hq]
    congr 1
    ring
  have hden : (q ^ d) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero d hq.ne')
  change _ * (q ^ (-((d : ℝ) + 1 + t))) ^ n =
    _ / (q ^ d) ^ n * (q ^ (-(1 + t))) ^ n
  rw [← hscale, mul_pow, ← mul_assoc, div_mul_cancel₀ _ hden]

end ProfiniteDomain.ClosedPointCounts

namespace ProfiniteDomain.DegreeMass

/-- Summation by a discrete degree is legitimate once the finite strata have a
summable nonnegative total. This records convergence before reindexing. -/
theorem sum_by_degree {ι : Type*} (degree : ι → ℕ)
    (finiteStratum : ∀ n, Finite {i : ι // degree i = n})
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (Nat.card {i : ι // degree i = n} : ℝ) * w n)) :
    Summable (fun i : ι => w (degree i)) ∧
      (∑' i : ι, w (degree i)) =
        ∑' n : ℕ, (Nat.card {i : ι // degree i = n} : ℝ) * w n := by
  classical
  letI (n : ℕ) : Finite {i : ι // degree i = n} := finiteStratum n
  have stratum (n : ℕ) :
      (∑' i : {i : ι // degree i = n}, w (degree i.1)) =
        (Nat.card {i : ι // degree i = n} : ℝ) * w n := by
    letI := Fintype.ofFinite {i : ι // degree i = n}
    simp only [show (fun i : {i : ι // degree i = n} => w (degree i.1)) =
      (fun _ => w n) from funext fun i => congrArg w i.2]
    simp [tsum_fintype, Nat.card_eq_fintype_card]
  have summable : Summable (fun i : ι => w (degree i)) := by
    apply (summable_partition (fun i => hw (degree i))
      (s := fun n => {i : ι | degree i = n}) ?_).2
    · refine ⟨?_, ?_⟩
      · intro n
        change Summable (fun i : {i : ι // degree i = n} => w (degree i.1))
        letI : Finite {i : ι // degree i = n} := finiteStratum n
        exact Summable.of_finite
      · change Summable (fun n : ℕ => ∑' i : {i : ι // degree i = n}, w (degree i.1))
        simpa only [stratum] using hs
    · intro i
      exact ⟨degree i, rfl, fun n hn => hn.symm⟩
  refine ⟨summable, ?_⟩
  calc
    _ = ∑' n : ℕ, ∑' i : {i : ι // degree i = n}, w (degree i.1) :=
      (summable.hasSum.tsum_fiberwise degree).tsum_eq.symm
    _ = _ := tsum_congr stratum

/-- Positive degrees split the actual point sum into degree one and the complete
higher-degree tail, without leaving a degree-zero term. -/
theorem split_degree_one {ι : Type*} (degree : ι → ℕ)
    (finiteStratum : ∀ n, Finite {i : ι // degree i = n})
    (positive : ∀ i, 0 < degree i)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (Nat.card {i : ι // degree i = n} : ℝ) * w n)) :
    (∑' i : ι, w (degree i)) =
      (Nat.card {i : ι // degree i = 1} : ℝ) * w 1 +
        ∑' n : ℕ, (Nat.card {i : ι // degree i = n + 2} : ℝ) * w (n + 2) := by
  classical
  haveI : IsEmpty {i : ι // degree i = 0} :=
    ⟨fun i => (Nat.ne_of_gt (positive i.1)) i.2⟩
  letI := Fintype.ofFinite {i : ι // degree i = 0}
  have hzero : Nat.card {i : ι // degree i = 0} = 0 := by
    simp [Nat.card_eq_fintype_card]
  rw [(sum_by_degree degree finiteStratum w hw hs).2]
  have h := hs.sum_add_tsum_nat_add 2
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, hzero, Nat.cast_zero, zero_mul] using h.symm

/-- A bounded sequence multiplying a geometric tail admits a uniform quadratic
bound when the ratio is at most one half. -/
theorem bounded_geometric_tail (x M : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hM : 0 ≤ M) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) :
    Summable (fun n : ℕ => a n * x ^ (n + 2)) ∧
      0 ≤ (∑' n : ℕ, a n * x ^ (n + 2)) ∧
      (∑' n : ℕ, a n * x ^ (n + 2)) ≤ 2 * M * x ^ 2 := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    linarith
  have hgeom : Summable (fun n : ℕ => x ^ (n + 2)) := by
    simpa only [pow_add] using (summable_geometric_of_norm_lt_one hnorm).mul_right (x ^ 2)
  have h0 (n : ℕ) : 0 ≤ a n * x ^ (n + 2) :=
    mul_nonneg (ha n).1 (pow_nonneg hx _)
  have hle (n : ℕ) : a n * x ^ (n + 2) ≤ M * x ^ (n + 2) :=
    mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx _)
  have hs := Summable.of_nonneg_of_le h0 hle (hgeom.mul_left M)
  have hinv : (1 - x)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith)).2 (by linarith)
  have htail : (∑' n : ℕ, x ^ (n + 2)) ≤ 2 * x ^ 2 := by
    calc
      _ = (1 - x)⁻¹ * x ^ 2 := by
        simp_rw [pow_add]
        rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hnorm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv (sq_nonneg x)
  refine ⟨hs, tsum_nonneg h0, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, M * x ^ (n + 2) :=
      hs.tsum_le_tsum hle (hgeom.mul_left M)
    _ = M * ∑' n : ℕ, x ^ (n + 2) := tsum_mul_left
    _ ≤ M * (2 * x ^ 2) := mul_le_mul_of_nonneg_left htail hM
    _ = _ := by ring


/-- Normalized point-count coefficients with a square-root first-degree error
give a summable arithmetic fiber and the exact prime-norm error majorant. -/
theorem normalized_coefficients_error (q t C M : ℝ) (hq : 2 ≤ q) (ht : 0 < t)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) (ha0 : a 0 = 0)
    (ha1 : |a 1 - 1| ≤ C * q ^ (-(1 / 2 : ℝ))) :
    Summable (fun n : ℕ => a n * (q ^ (-(1 + t))) ^ n) ∧
      |(∑' n : ℕ, a n * (q ^ (-(1 + t))) ^ n) - q ^ (-(1 + t))| ≤
        C * q ^ (-(3 / 2 : ℝ)) + 2 * M * q ^ (-2 : ℝ) := by
  let x := q ^ (-(1 + t))
  have hqpos : 0 < q := by linarith
  have hx : 0 ≤ x := Real.rpow_nonneg hqpos.le _
  have hxinv : x ≤ q ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hxhalf : x ≤ 1 / 2 := by
    calc
      _ ≤ q ^ (-1 : ℝ) := hxinv
      _ = q⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hqpos).2 (by nlinarith)
  have hx2 : x ^ 2 ≤ q ^ (-2 : ℝ) := by
    change (q ^ (-(1 + t))) ^ 2 ≤ q ^ (-2 : ℝ)
    rw [← Real.rpow_mul_natCast hqpos.le (-(1 + t)) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    linarith
  have hs : Summable (fun n : ℕ => a n * x ^ n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (ha n).1 (pow_nonneg hx n))
      (fun n => mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx n))
      ((summable_geometric_of_norm_lt_one hnorm).mul_left M)
  obtain ⟨htail, htail0, htailBound⟩ :=
    bounded_geometric_tail x M hx hxhalf hM (fun n => a (n + 2)) (fun n => ha (n + 2))
  have hsum :
      (∑' n : ℕ, a n * x ^ n) =
        a 1 * x + ∑' n : ℕ, a (n + 2) * x ^ (n + 2) := by
    have h := hs.sum_add_tsum_nat_add 2
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, ha0, zero_mul, pow_one] using h.symm
  have hfirst : |a 1 - 1| * x ≤ C * q ^ (-(3 / 2 : ℝ)) := by
    calc
      _ ≤ (C * q ^ (-(1 / 2 : ℝ))) * x :=
        mul_le_mul_of_nonneg_right ha1 hx
      _ ≤ (C * q ^ (-(1 / 2 : ℝ))) * q ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left hxinv
          (mul_nonneg hC (Real.rpow_nonneg hqpos.le _))
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hqpos]
        norm_num
  have htailBound' :
      (∑' n : ℕ, a (n + 2) * x ^ (n + 2)) ≤ 2 * M * q ^ (-2 : ℝ) :=
    htailBound.trans (mul_le_mul_of_nonneg_left hx2 (mul_nonneg (by norm_num) hM))
  refine ⟨hs, ?_⟩
  change |(∑' n : ℕ, a n * x ^ n) - x| ≤ _
  rw [hsum]
  calc
    _ = |(a 1 - 1) * x + ∑' n : ℕ, a (n + 2) * x ^ (n + 2)| := by
      congr 1
      ring
    _ ≤ |(a 1 - 1) * x| + |∑' n : ℕ, a (n + 2) * x ^ (n + 2)| :=
      abs_add_le _ _
    _ = |a 1 - 1| * x + ∑' n : ℕ, a (n + 2) * x ^ (n + 2) := by
      rw [abs_mul, abs_of_nonneg hx, abs_of_nonneg htail0]
    _ ≤ _ := add_le_add hfirst htailBound'

end ProfiniteDomain.DegreeMass

namespace ProfiniteDomain.ClosedPointFiberMass

open ProfiniteDomain.ClosedPointDegree ProfiniteDomain.ClosedPointCounts

/-- Uniform point bounds over all finite extensions, together with a square-root
relative error over the coefficient field, imply the required estimate for the
sum over the actual closed residue fields of this fiber. -/
theorem actual_fiber_mass_error (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ) (C t : ℝ)
    (hC : 0 ≤ C) (ht : 0 < t)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d)
    (firstDegreeError :
      |(Nat.card (A →ₐ[k] k) : ℝ) / (Nat.card k : ℝ) ^ d - 1| ≤
        C * (Nat.card k : ℝ) ^ (-(1 / 2 : ℝ))) :
    Summable (fun m : MaximalSpectrum A =>
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))) ∧
    |(∑' m : MaximalSpectrum A,
        (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))) -
      (Nat.card k : ℝ) ^ (-(1 + t))| ≤
        C * (Nat.card k : ℝ) ^ (-(3 / 2 : ℝ)) +
          2 * (M : ℝ) * (Nat.card k : ℝ) ^ (-2 : ℝ) := by
  classical
  let q := (Nat.card k : ℝ)
  let a : ℕ → ℝ := coefficient k A d
  let x := q ^ (-(1 + t))
  let y := q ^ (-((d : ℝ) + 1 + t))
  have hq : (2 : ℝ) ≤ q := by
    letI := Fintype.ofFinite k
    have hn : 2 ≤ Nat.card k := by
      simpa only [Nat.card_eq_fintype_card] using
        (Nat.succ_le_of_lt (Fintype.one_lt_card (α := k)))
    change (2 : ℝ) ≤ (Nat.card k : ℝ)
    exact_mod_cast hn
  have ha : ∀ n, 0 ≤ a n ∧ a n ≤ (M : ℝ) :=
    coefficient_bounds k A d M pointBound
  have ha0 : a 0 = 0 := coefficient_zero k A d
  have ha1 : |a 1 - 1| ≤ C * q ^ (-(1 / 2 : ℝ)) := by
    simpa only [a, coefficient_one k A d] using firstDegreeError
  obtain ⟨hs, herr⟩ := DegreeMass.normalized_coefficients_error q t C (M : ℝ)
    hq ht hC (Nat.cast_nonneg M) a ha ha0 ha1
  have heq (n : ℕ) :
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n =
        a n * x ^ n :=
    coefficient_weight k A d n t
  have hseq : Summable (fun n : ℕ =>
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n) :=
    hs.congr fun n => (heq n).symm
  have hy : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hpoints, hsum⟩ := DegreeMass.sum_by_degree (degree k A)
    (finite_degree_stratum k A) (fun n => y ^ n) (fun n => pow_nonneg hy n) hseq
  have hw (m : MaximalSpectrum A) :
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t)) = y ^ degree k A m :=
    residue_weight_eq k A (-((d : ℝ) + 1 + t)) m
  have hsum' :
      (∑' m : MaximalSpectrum A,
        (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))) =
        ∑' n : ℕ, a n * x ^ n := by
    calc
      _ = ∑' m : MaximalSpectrum A, y ^ degree k A m := tsum_congr hw
      _ = ∑' n : ℕ,
          (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n := hsum
      _ = _ := tsum_congr heq
  refine ⟨hpoints.congr (fun m => (hw m).symm), ?_⟩
  rw [hsum']
  exact herr

end ProfiniteDomain.ClosedPointFiberMass

/-
Adapted from AxiomMath/RiemannJensen, commit 99f4e82d63ea2decb9a671d7e49595b7f79dcee6.
Original file: RiemannJensen/Dedekind/EulerProductBridge.lean.
Released under Apache-2.0; full license and original source are preserved with this packet.
Changes: retain the Dirichlet-series Euler identity and prime-log summability only;
replace the newer finite norm-fiber API with the pinned Mathlib theorem.
-/

namespace RiemannJensen


noncomputable section

open NumberField Filter Complex
open scoped Topology Classical

namespace EulerProductBridge

namespace P6B

namespace ZetaNeZero

universe u

variable (K : Type u) [Field K] [NumberField K]

/-- The number of ideals of `𝓞 K` of absolute norm `n`. -/
def idealCount (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

/-- The Dedekind zeta function is the L-series of the ideal-counting function `idealCount K`. -/
theorem dedekindZeta_eq_LSeries (z : ℂ) :
    dedekindZeta K z = LSeries (fun n => (idealCount K n : ℂ)) z := rfl

/-- There are finitely many ideals of `𝓞 K` of a given absolute norm. -/
scoped instance finite_fiber (n : ℕ) : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
  (Ideal.finite_setOfPred_absNorm_eq n).to_subtype

/-- There is exactly one ideal of absolute norm `0`, the zero ideal. -/
@[simp]
theorem idealCount_zero : idealCount K 0 = 1 := by
  rw [idealCount]
  have : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} :=
    { default := ⟨⊥, Ideal.absNorm_eq_zero_iff.mpr rfl⟩
      uniq := fun I => Subtype.ext (Ideal.absNorm_eq_zero_iff.mp I.2) }
  exact Nat.card_unique

/-- The number of nonzero ideals of norm at most `n`, divided by `n`, tends to the residue
`dedekindZeta_residue K`. -/
theorem tendsto_sum_idealCount_div :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  rw [dedekindZeta_residue]
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = idealCount K 0 from (idealCount_zero K).symm,
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le)]
  simp only [idealCount]
  rw [← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-- The number of nonzero ideals of norm at most `n` is `O(n)`. -/
theorem isBigO_sum_idealCount :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
  have h1 : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) =O[atTop]
      fun n => (n : ℝ) := by
    refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ (tendsto_sum_idealCount_div K)
    filter_upwards [eventually_ne_atTop 0] with n hn h0
    exact absurd h0 (Nat.cast_ne_zero.mpr hn)
  exact h1.congr_right fun n => (Real.rpow_one _).symm

/-- The L-series of `idealCount K` converges absolutely for `Re z > 1`. -/
theorem LSeriesSummable_idealCount {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) z := by
  simpa only [Complex.ofReal_natCast] using
    LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (idealCount K n : ℝ))
      (isBigO_sum_idealCount K) (fun n => Nat.cast_nonneg _) zero_le_one hz

/-- For real `σ > 1`, the series `∑ N(I)^(-σ)` over the ideals of `𝓞 K` converges. -/
theorem summable_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-σ) := by
  set e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ) with he
  rw [← e.summable_iff]
  have hnn : ∀ p, 0 ≤ ((fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-σ)) ∘ e) p := fun p =>
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hfib : ∀ (n : ℕ) (c : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}),
      ((fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-σ)) ∘ e) ⟨n, c⟩ = (n : ℝ) ^ (-σ) :=
    fun n c => by simp only [Function.comp_apply, he, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk, c.2]
  refine (summable_sigma_of_nonneg hnn).mpr ⟨fun _ => Summable.of_finite, ?_⟩
  simp_rw [hfib, tsum_const, nsmul_eq_mul]
  have hL : Summable fun n => ‖LSeries.term (fun n => (idealCount K n : ℂ)) σ n‖ :=
    summable_norm_iff.mpr (LSeriesSummable_idealCount K (z := σ) (by simpa using hσ))
  refine hL.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · rw [h0, Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr (by linarith : σ ≠ 0)), mul_zero]
  · rw [Complex.norm_natCast, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n),
      div_eq_mul_inv]
    rfl

/-- For `Re z > 1`, the series `∑ N(I)^(-z)` over the ideals of `𝓞 K` converges absolutely. -/
theorem summable_norm_absNorm_cpow {z : ℂ} (hz : 1 < z.re) :
    Summable fun I : Ideal (𝓞 K) => ‖((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)‖ := by
  have hz0 : -z ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hz)
  refine (summable_absNorm_rpow K hz).congr fun I => ?_
  rcases Nat.eq_zero_or_pos (Ideal.absNorm I) with h | h
  · rw [h, Nat.cast_zero, Nat.cast_zero, Complex.zero_cpow hz0, norm_zero,
      Real.zero_rpow (neg_ne_zero.mpr (by linarith : z.re ≠ 0))]
  · rw [Complex.norm_natCast_cpow_of_pos h, Complex.neg_re]

/-- For `Re z > 1`, the series `∑ N(I)^(-z)` over the ideals of `𝓞 K` is summable. -/
theorem summable_absNorm_cpow {z : ℂ} (hz : 1 < z.re) :
    Summable fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z) :=
  (summable_norm_absNorm_cpow K hz).of_norm

/-- For `Re z > 1`, `dedekindZeta K z` is the sum of `N(I)^(-z)` over the ideals `I` of `𝓞 K`. -/
theorem tsum_absNorm_cpow_eq_dedekindZeta {z : ℂ} (hz : 1 < z.re) :
    ∑' I : Ideal (𝓞 K), ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z) = dedekindZeta K z := by
  have hz0 : -z ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hz)
  set e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ) with he
  have hs : Summable ((fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)) ∘ e) :=
    e.summable_iff.mpr (summable_absNorm_cpow K hz)
  have hfib : ∀ (n : ℕ) (c : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}),
      ((fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)) ∘ e) ⟨n, c⟩ = (n : ℂ) ^ (-z) :=
    fun n c => by simp only [Function.comp_apply, he, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk, c.2]
  rw [← e.tsum_eq, show (fun c => (fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)) (e c))
      = (fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)) ∘ e from rfl, hs.tsum_sigma,
    dedekindZeta_eq_LSeries, LSeries]
  refine tsum_congr fun n => ?_
  simp_rw [hfib]
  rw [tsum_const, ← idealCount, nsmul_eq_mul, LSeries.term_def]
  split_ifs with h0
  · rw [h0, Nat.cast_zero, Complex.zero_cpow hz0, mul_zero]
  · rw [Complex.cpow_neg, div_eq_mul_inv]

/-- The prime ideals of `𝓞 K`. -/
abbrev Primes : Type u := {Q : Ideal (𝓞 K) // Prime Q}

/-- The nonzero ideals of `𝓞 K` all of whose prime divisors lie in the finite set `T`. -/
def primeSet (T : Finset (Primes K)) : Set (Ideal (𝓞 K)) :=
  {I | I ≠ 0 ∧ ∀ Q : Primes K, Q.1 ∣ I → Q ∈ T}

omit [NumberField K] in
/-- An ideal lies in `primeSet K T` iff it is nonzero and all its prime divisors lie in `T`. -/
@[simp]
theorem mem_primeSet_iff {T : Finset (Primes K)} {I : Ideal (𝓞 K)} :
    I ∈ primeSet K T ↔ I ≠ 0 ∧ ∀ Q : Primes K, Q.1 ∣ I → Q ∈ T := Iff.rfl

/-- The only nonzero ideal with no prime divisors is the unit ideal. -/
theorem primeSet_empty : primeSet K ∅ = {⊤} := by
  ext I
  simp only [primeSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hI0, hprime⟩
    by_contra hne
    have hnu : ¬IsUnit I := fun h => hne (Ideal.isUnit_iff.mp h)
    obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_factors hI0 hnu
    exact absurd (hprime ⟨P, UniqueFactorizationMonoid.prime_of_factor P hP⟩
      (UniqueFactorizationMonoid.dvd_of_mem_factors hP)) (Finset.notMem_empty _)
  · rintro rfl
    exact ⟨Ideal.one_eq_top (R := 𝓞 K) ▸ one_ne_zero, fun Q hdvd =>
      absurd (Ideal.isUnit_iff.mpr (top_le_iff.mp (Ideal.dvd_iff_le.mp hdvd))) Q.2.not_isUnit⟩

/-- A prime ideal has absolute norm at least `2`. -/
theorem two_le_absNorm (Q : Primes K) : 2 ≤ Ideal.absNorm Q.1 := by
  have h0 : Ideal.absNorm Q.1 ≠ 0 := fun h =>
    Q.2.ne_zero (by rwa [Ideal.zero_eq_bot, ← Ideal.absNorm_eq_zero_iff])
  have h1 : Ideal.absNorm Q.1 ≠ 1 := fun h =>
    Q.2.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  omega

/-- For a prime ideal `Q` and `Re s > 0`, `‖N(Q)^(-s)‖ < 1`. -/
theorem norm_absNorm_cpow_neg_lt_one {s : ℂ} (hs : 0 < s.re) (Q : Primes K) :
    ‖((Ideal.absNorm Q.1 : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have h2 := two_le_absNorm K Q
  rw [Complex.norm_natCast_cpow_of_pos (by omega) (-s), Complex.neg_re]
  have h1 : (1 : ℝ) < (Ideal.absNorm Q.1 : ℕ) := by exact_mod_cast h2
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)

/-- For a prime ideal `Q` and `Re s > 0`, the Euler factor `1 - N(Q)^(-s)` is nonzero. -/
theorem one_sub_absNorm_cpow_ne_zero {s : ℂ} (hs : 0 < s.re) (Q : Primes K) :
    (1 : ℂ) - ((Ideal.absNorm Q.1 : ℕ) : ℂ) ^ (-s) ≠ 0 := fun h =>
  (norm_absNorm_cpow_neg_lt_one K hs Q).ne' (by rw [← sub_eq_zero.mp h, norm_one])

/-- For natural numbers `m`, `k` and complex `v`, `(m ^ k) ^ v = (m ^ v) ^ k`. -/
theorem cpow_pow_natCast (m k : ℕ) (v : ℂ) :
    ((m ^ k : ℕ) : ℂ) ^ v = ((m : ℂ) ^ v) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

/-- Multiplying an ideal of `primeSet K T` by a power of `P` gives an ideal of
`primeSet K (insert P T)`. -/
theorem pow_mul_mem_primeSet_insert (P : Primes K) {T : Finset (Primes K)} (k : ℕ)
    {c : Ideal (𝓞 K)} (hc : c ∈ primeSet K T) : P.1 ^ k * c ∈ primeSet K (insert P T) := by
  refine ⟨mul_ne_zero (pow_ne_zero k P.2.ne_zero) hc.1, fun Q hdvd => ?_⟩
  rcases (Prime.dvd_mul Q.2).mp hdvd with hQP | hQc
  · obtain rfl : Q = P := Subtype.ext
      (associated_iff_eq.mp (Prime.associated_of_dvd Q.2 P.2 (Q.2.dvd_of_dvd_pow hQP)))
    exact Finset.mem_insert_self _ T
  · exact Finset.mem_insert_of_mem (hc.2 Q hQc)

/-- For `P ∉ T` and `c ∈ primeSet K T`, `P ^ k * c = P ^ k' * c'` with `k ≤ k'` forces
`k = k'` and `c = c'`. -/
theorem eq_of_pow_mul_eq_pow_mul_primeSet (P : Primes K) {T : Finset (Primes K)} (hPT : P ∉ T)
    {k k' : ℕ} {c c' : Ideal (𝓞 K)} (hc : c ∈ primeSet K T) (hkk : k ≤ k')
    (h : P.1 ^ k * c = P.1 ^ k' * c') : k = k' ∧ c = c' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  rw [pow_add, mul_assoc] at h
  have hcc : c = P.1 ^ d * c' := mul_left_cancel₀ (pow_ne_zero k P.2.ne_zero) h
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨rfl, by simpa using hcc⟩
  · exact (hPT (hc.2 P (hcc ▸ dvd_mul_of_dvd_left (dvd_pow_self P.1 hd.ne') c'))).elim

/-- For `P ∉ T`, the map `(k, c) ↦ P ^ k * c` is a bijection from `ℕ × primeSet K T` onto
`primeSet K (insert P T)`. -/
theorem bijective_pow_mul_primeSet (P : Primes K) {T : Finset (Primes K)} (hPT : P ∉ T) :
    Function.Bijective fun kc : ℕ × primeSet K T =>
      (⟨P.1 ^ kc.1 * kc.2.1, pow_mul_mem_primeSet_insert K P kc.1 kc.2.2⟩ :
        primeSet K (insert P T)) := by
  constructor
  · rintro ⟨k, c⟩ ⟨k', c'⟩ hab
    have hval : P.1 ^ k * c.1 = P.1 ^ k' * c'.1 := congrArg Subtype.val hab
    rcases le_total k k' with hkk | hkk
    · obtain ⟨h1, h2⟩ := eq_of_pow_mul_eq_pow_mul_primeSet K P hPT c.2 hkk hval
      exact Prod.ext h1 (Subtype.ext h2)
    · obtain ⟨h1, h2⟩ := eq_of_pow_mul_eq_pow_mul_primeSet K P hPT c'.2 hkk hval.symm
      exact Prod.ext h1.symm (Subtype.ext h2.symm)
  · rintro ⟨J, hJ0, hJmem⟩
    obtain ⟨c, hc, hPc⟩ :=
      (FiniteMultiplicity.of_not_isUnit P.2.not_isUnit hJ0).exists_eq_pow_mul_and_not_dvd
    have hc0 : c ≠ 0 := fun h => hJ0 (by rw [hc, h, mul_zero])
    have hcmem : c ∈ primeSet K T := by
      refine ⟨hc0, fun Q hQc => ?_⟩
      rcases Finset.mem_insert.mp (hJmem Q (hc ▸ dvd_mul_of_dvd_right hQc _)) with rfl | hQT
      · exact absurd hQc hPc
      · exact hQT
    exact ⟨⟨multiplicity P.1 J, ⟨c, hcmem⟩⟩, Subtype.ext hc.symm⟩

/-- For `Re s > 1` and a prime `P ∉ T`, adjoining `P` to `T` multiplies the sum of `N(I)^(-s)`
over `primeSet K T` by the Euler factor `(1 - N(P)^(-s))⁻¹`. -/
theorem tsum_primeSet_insert {s : ℂ} (hs : 1 < s.re) (P : Primes K)
    {T : Finset (Primes K)} (hPT : P ∉ T) :
    ∑' I : primeSet K (insert P T), ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
      = (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹
          * ∑' I : primeSet K T, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  let e := Equiv.ofBijective _ (bijective_pow_mul_primeSet K P hPT)
  calc
    ∑' I : primeSet K (insert P T), ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
        = ∑' kc : ℕ × primeSet K T,
            ((Ideal.absNorm (e kc).1 : ℕ) : ℂ) ^ (-s) :=
      (e.tsum_eq _).symm
    _ = ∑' kc : ℕ × primeSet K T,
          ((((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s)) ^ kc.1
            * ((Ideal.absNorm kc.2.1 : ℕ) : ℂ) ^ (-s)) := by
      refine tsum_congr fun kc => ?_
      rw [show (e kc).1 = P.1 ^ kc.1 * kc.2.1 from rfl, map_mul, map_pow, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, cpow_pow_natCast]
    _ = (∑' k : ℕ, (((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s)) ^ k)
          * ∑' J : primeSet K T, ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s) :=
      (tsum_mul_tsum_of_summable_norm
        (summable_geometric_of_norm_lt_one (norm_absNorm_cpow_neg_lt_one K hs0 P)).norm
        ((summable_norm_absNorm_cpow K hs).subtype _)).symm
    _ = (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹
          * ∑' I : primeSet K T, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
      rw [tsum_geometric_of_norm_lt_one (norm_absNorm_cpow_neg_lt_one K hs0 P)]

/-- For `Re s > 1` and a finite set `T` of primes, the sum of `N(I)^(-s)` over `primeSet K T` is
the product of the Euler factors `(1 - N(P)^(-s))⁻¹` over `P ∈ T`. -/
theorem tsum_primeSet_eq_prod {s : ℂ} (hs : 1 < s.re) (T : Finset (Primes K)) :
    ∑' I : primeSet K T, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
      = ∏ P ∈ T, (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹ := by
  induction T using Finset.induction_on with
  | empty =>
    rw [primeSet_empty,
      tsum_singleton ⊤ (fun J : Ideal (𝓞 K) => ((Ideal.absNorm J : ℕ) : ℂ) ^ (-s)),
      Finset.prod_empty, Ideal.absNorm_top, Nat.cast_one, Complex.one_cpow]
  | insert P T hPT ih =>
    rw [tsum_primeSet_insert K hs P hPT, Finset.prod_insert hPT, ih]

/-- A nonzero ideal whose prime factors all lie in `T` belongs to `primeSet K T`. -/
theorem mem_primeSet_of_factors {I : Ideal (𝓞 K)} (hI : I ≠ 0) {T : Finset (Primes K)}
    (hT : ∀ Q : Primes K, Q.1 ∈ UniqueFactorizationMonoid.factors I → Q ∈ T) :
    I ∈ primeSet K T := by
  refine ⟨hI, fun Q hdvd => ?_⟩
  obtain ⟨R, hR, hQR⟩ :=
    UniqueFactorizationMonoid.exists_mem_factors_of_dvd hI Q.2.irreducible hdvd
  exact hT Q (associated_iff_eq.mp hQR ▸ hR)

omit [NumberField K] in
/-- If every nonzero ideal of `F` lies in `S`, then for a nonnegative `g` with `g 0 = 0`, the
indicator of `g` on `Sᶜ` is bounded by its indicator on `Fᶜ`. -/
theorem indicator_compl_le_of_subset_ne_zero {S F : Set (Ideal (𝓞 K))} {g : Ideal (𝓞 K) → ℝ}
    (hg : ∀ I, 0 ≤ g I) (hg0 : g 0 = 0) (hin : ∀ I ∈ F, I ≠ 0 → I ∈ S) (I : Ideal (𝓞 K)) :
    Sᶜ.indicator g I ≤ Fᶜ.indicator g I := by
  by_cases hI0 : I = 0
  · calc Sᶜ.indicator g I ≤ g I := Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => hg I)
      _ = 0 := by rw [hI0, hg0]
      _ ≤ Fᶜ.indicator g I := Set.indicator_nonneg (fun _ _ => hg _) _
  · by_cases hmem : I ∈ S
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
      exact Set.indicator_nonneg (fun _ _ => hg _) _
    · rw [Set.indicator_of_mem (Set.mem_compl hmem),
        Set.indicator_of_mem (Set.mem_compl fun h => hmem (hin I h hI0))]

/-- For an absolutely summable `f` on ideals with `f 0 = 0`, the sums of `f` over `primeSet K T`
tend to the sum of `f` over all ideals as the finite set `T` of primes grows. -/
theorem tendsto_tsum_primeSet_of_summable {f : Ideal (𝓞 K) → ℂ}
    (hf : Summable fun I => ‖f I‖) (hf0 : f 0 = 0) :
    Tendsto (fun T : Finset (Primes K) => ∑' I : primeSet K T, f I) atTop (𝓝 (∑' I, f I)) := by
  have htail : Tendsto (fun F : Finset (Ideal (𝓞 K)) =>
      ∑' I, ((↑F : Set (Ideal (𝓞 K)))ᶜ).indicator (fun I => ‖f I‖) I) atTop (𝓝 0) :=
    (tendsto_tsum_compl_atTop_zero (fun I => ‖f I‖)).congr fun F =>
      tsum_subtype ((↑F : Set (Ideal (𝓞 K)))ᶜ) (fun I => ‖f I‖)
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp htail ε hε
  refine ⟨F₀.biUnion (fun I =>
      ((UniqueFactorizationMonoid.factors I).toFinset).subtype Prime), fun T hT => ?_⟩
  have hin : ∀ I ∈ F₀, I ≠ 0 → I ∈ primeSet K T := fun I hI hI0 =>
    mem_primeSet_of_factors K hI0 fun Q hQ => hT <|
      Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_subtype.mpr (Multiset.mem_toFinset.mpr hQ)⟩
  have hbound := hF₀ F₀ le_rfl
  rw [Real.dist_0_eq_abs, abs_of_nonneg (tsum_nonneg fun I =>
    Set.indicator_nonneg (fun _ _ => norm_nonneg _) I)] at hbound
  have hsplit := hf.of_norm.tsum_subtype_add_tsum_subtype_compl (primeSet K T)
  rw [dist_eq_norm, show (∑' I : primeSet K T, f I) - ∑' I, f I = -∑' I : ↥(primeSet K T)ᶜ, f I by
    rw [← hsplit, sub_add_cancel_left], norm_neg]
  calc ‖∑' I : ↥(primeSet K T)ᶜ, f I‖
      ≤ ∑' I : ↥(primeSet K T)ᶜ, ‖f I‖ := norm_tsum_le_tsum_norm (hf.subtype _)
    _ = ∑' I, ((primeSet K T)ᶜ).indicator (fun I => ‖f I‖) I :=
      tsum_subtype ((primeSet K T)ᶜ) (fun I => ‖f I‖)
    _ ≤ ∑' I, ((↑F₀ : Set (Ideal (𝓞 K)))ᶜ).indicator (fun I => ‖f I‖) I :=
      Summable.tsum_le_tsum
        (indicator_compl_le_of_subset_ne_zero K (g := fun I => ‖f I‖) (fun _ => norm_nonneg _)
          (by rw [hf0, norm_zero]) fun I hI => hin I (Finset.mem_coe.mp hI))
        (hf.indicator _) (hf.indicator _)
    _ < ε := hbound

/-- For `Re s > 1`, `dedekindZeta K s` is the exponential of the sum of `-log (1 - N(P)^(-s))`
over the prime ideals `P`. -/
theorem dedekindZeta_eq_exp_tsum_neg_log {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      cexp (∑' P : Primes K, -log (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))) := by
  have hsz : -s ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs)
  have hsum : Summable (fun P : Primes K => ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s)) :=
    (summable_absNorm_cpow K hs).comp_injective Subtype.val_injective
  have hlim1 : Tendsto (fun T : Finset (Primes K) =>
      ∏ P ∈ T, (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹) atTop
      (𝓝 (cexp (∑' P : Primes K, -log (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))))) := by
    refine ((Complex.continuous_exp.tendsto _).comp hsum.clog_one_sub.neg.hasSum).congr fun T => ?_
    simp only [Function.comp_apply]
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun P _ => by
      rw [exp_neg, exp_log (one_sub_absNorm_cpow_ne_zero K (zero_lt_one.trans hs) P)]
  have h := tendsto_tsum_primeSet_of_summable K
    (f := fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s))
    (summable_norm_absNorm_cpow K hs)
    (by simp [Complex.zero_cpow hsz])
  rw [tsum_absNorm_cpow_eq_dedekindZeta K hs] at h
  exact tendsto_nhds_unique (h.congr fun T => tsum_primeSet_eq_prod K hs T) hlim1

/-- The Dedekind zeta function does not vanish for `Re s > 1`. -/
theorem dedekindZeta_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  rw [dedekindZeta_eq_exp_tsum_neg_log K hs]
  exact Complex.exp_ne_zero _

end P6B.ZetaNeZero

end EulerProductBridge

/-- The height-one primes of `𝓞 K` are equivalent to its prime ideals. -/
def dedekindPrimesEquiv (K : Type) [Field K] [NumberField K] :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) ≃ EulerProductBridge.P6B.ZetaNeZero.Primes K where
  toFun v := ⟨v.asIdeal, v.prime⟩
  invFun Q := ⟨Q.1, Ideal.isPrime_of_prime Q.2, fun h =>
    Q.2.ne_zero (by rwa [Ideal.zero_eq_bot])⟩
  left_inv v := rfl
  right_inv Q := rfl

/-- The ideal underlying `dedekindPrimesEquiv K v` is `v.asIdeal`. -/
@[simp]
theorem dedekindPrimesEquiv_apply_coe (K : Type) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : (dedekindPrimesEquiv K v).1 = v.asIdeal :=
  rfl

/-- The ideal of the height-one prime `(dedekindPrimesEquiv K).symm Q` is `Q`. -/
@[simp]
theorem dedekindPrimesEquiv_symm_apply_asIdeal (K : Type) [Field K] [NumberField K]
    (Q : EulerProductBridge.P6B.ZetaNeZero.Primes K) :
    ((dedekindPrimesEquiv K).symm Q).asIdeal = Q.1 :=
  rfl

/-- For `Re s > 1`, the series of `-log (1 - N(p)^(-s))` over the height-one primes `p` is
summable. -/
theorem dedekindPrimeLog_summable (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
      -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-s))) :=
  (dedekindPrimesEquiv K).symm.summable_iff.mp
    ((EulerProductBridge.P6B.ZetaNeZero.summable_absNorm_cpow K hs).comp_injective
      Subtype.val_injective).clog_one_sub.neg


end

end RiemannJensen









namespace ProfiniteDomain.LogEulerTail

open Filter Topology

/-- Error when the logarithm of an Euler factor is replaced by its first term. -/
noncomputable def remainder (x : ℝ) : ℝ := -Real.log (1-x) - x

theorem remainder_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    0 ≤ remainder x ∧ remainder x ≤ 2*x^2 := by
  have hp : 0 < 1-x := by linarith
  have hlog := Real.log_le_sub_one_of_pos hp
  have hinv := Real.one_sub_inv_le_log_of_pos hp
  unfold remainder
  constructor
  · linarith
  · have hh : (1-x)⁻¹ ≤ 1+x+2*x^2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      have := mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)
      nlinarith
    linarith

/-- A summable square majorant controls the entire infinite Euler-log tail by a fixed
constant, independently of the real parameter tending to the convergence boundary. -/
theorem tsum_remainder_bounds {ι : Type*} (x b : ι → ℝ)
    (hc : ∀ i, 0 ≤ x i ∧ x i ≤ 1/2) (hb : ∀ i, (x i)^2 ≤ b i) (h : Summable b) :
    0 ≤ ∑' i, remainder (x i) ∧ (∑' i, remainder (x i)) ≤ ∑' i, 2 * b i := by
  have h0 (i : ι) := (remainder_bounds (hc i).1 (hc i).2).1
  have h2 (i : ι) : remainder (x i) ≤ 2*b i :=
    ((remainder_bounds (hc i).1 (hc i).2).2).trans (by linarith [hb i])
  have hs : Summable (fun i => 2*b i) := h.mul_left 2
  have hr : Summable (fun i => remainder (x i)) := .of_nonneg_of_le h0 h2 hs
  exact ⟨tsum_nonneg h0, hr.tsum_le_tsum h2 hs⟩

/-- In particular these higher Euler-log terms contribute zero to logarithmic
component growth. One only needs a common summable square majorant. -/
theorem normalized_remainder_tendsto_zero {ι : Type*} (x : ℝ → ι → ℝ) (b : ι → ℝ)
    (hc : ∀ t > 0, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1/2)
    (hb : ∀ t > 0, ∀ i, (x t i)^2 ≤ b i) (h : Summable b) :
    Tendsto (fun t : ℝ => (∑' i, remainder (x t i)) / Real.log (1/t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hd : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < Real.log (1/t) := hl.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t : ℝ => (∑' i, 2*b i) / Real.log (1/t)) (𝓝[>] 0) (𝓝 0) from
      tendsto_const_nhds.div_atTop hl) ?_ ?_
  · filter_upwards [ht,hd] with t ht hd
    exact div_nonneg (tsum_remainder_bounds (x t) b (hc t ht) (hb t ht) h).1 hd.le
  · filter_upwards [ht,hd] with t ht hd
    exact div_le_div_of_nonneg_right (tsum_remainder_bounds (x t) b (hc t ht) (hb t ht) h).2 hd.le

end ProfiniteDomain.LogEulerTail





namespace ProfiniteDomain.LogEulerTail

open Filter Topology

/-- Only a real-axis leading term is required: t^k exp(L(t)) tending to a
positive constant forces L(t)/log(1/t) to tend to k. -/
theorem normalized_log_of_real_pole (L : ℝ → ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c)
    (pole : Tendsto (fun t : ℝ => t^k * Real.exp (L t)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => L t / Real.log (1/t)) (𝓝[>] 0) (𝓝 (k:ℝ)) := by
  have hd : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp pole
  have hcorr : Tendsto (fun t : ℝ => Real.log (t^k * Real.exp (L t)) / Real.log (1/t))
      (𝓝[>] 0) (𝓝 0) := hlog.div_atTop hd
  have hconst : Tendsto (fun _ : ℝ => (k:ℝ)) (𝓝[>] 0) (𝓝 (k:ℝ)) := tendsto_const_nhds
  have hcomb := hconst.add hcorr
  rw [add_zero] at hcomb
  apply hcomb.congr'
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,hd.eventually (eventually_gt_atTop 0)] with t ht htlog
  simp only [Pi.add_apply, Real.log_mul (pow_ne_zero _ ht.ne') (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp,one_div,Real.log_inv] at *
  have hn : Real.log t ≠ 0 := by linarith
  field_simp
  <;> ring

/-- A positive arithmetic Euler-product pole with summable first terms and a square
majorant gives the leading coefficient of the prime (closed-point) terms alone. -/
theorem first_terms_of_pole {ι : Type*} (x : ℝ → ι → ℝ) (b : ι → ℝ) (k : ℕ) {c : ℝ}
    (hc : 0 < c) (hb : Summable b)
    (small : ∀ t > 0, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1/2)
    (major : ∀ t > 0, ∀ i, (x t i)^2 ≤ b i)
    (sum : ∀ t > 0, Summable (x t))
    (pole : Tendsto (fun t : ℝ => t^k * Real.exp (∑' i, -Real.log (1-x t i)))
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => (∑' i, x t i)/Real.log (1/t)) (𝓝[>] 0) (𝓝 (k:ℝ)) := by
  have full := normalized_log_of_real_pole (fun t => ∑' i, -Real.log (1-x t i)) k hc pole
  have er := normalized_remainder_tendsto_zero x b small major hb
  have h := full.sub er
  rw [sub_zero] at h
  apply h.congr'
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht] with t ht
  have hr : Summable (fun i => remainder (x t i)) := by
    apply Summable.of_nonneg_of_le (fun i => (remainder_bounds (small t ht i).1 (small t ht i).2).1)
      (fun i => ((remainder_bounds (small t ht i).1 (small t ht i).2).2).trans
        (show 2 * (x t i)^2 ≤ 2*b i by linarith [major t ht i])) (hb.mul_left 2)
  have heq : (fun i => -Real.log (1-x t i)) = fun i => x t i + remainder (x t i) := by
    funext i
    unfold remainder
    ring
  simp only [Pi.sub_apply,heq,(sum t ht).tsum_add hr,add_div,add_sub_cancel_right]

end ProfiniteDomain.LogEulerTail





namespace ProfiniteDomain.ArithmeticPole

open Filter Topology

noncomputable def shiftedDedekindReal (K : Type*) [Field K] [NumberField K] (t : ℝ) : ℝ :=
  (NumberField.dedekindZeta K ((t + 1 : ℝ) : ℂ)).re

/-- The existing class number formula gives a positive real-axis residue
after translating the pole from one to zero. -/
theorem dedekind_real_residue (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ => t * shiftedDedekindReal K t) (𝓝[>] 0)
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
  have hshift : Tendsto (fun t : ℝ => t + 1) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous (fun t : ℝ => t + 1) := by fun_prop
      simpa using (h.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 1 < t + 1
      change 0 < t at ht
      linarith
  have h := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp hshift
  have hr := (Complex.continuous_re.tendsto _).comp h
  simpa [Function.comp_def, shiftedDedekindReal, Complex.mul_re] using hr

/-- Every number field contributes one logarithmic pole. This conclusion uses
the proved class number formula and no unproved analytic assumptions. -/
theorem dedekind_log_order_one (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ => Real.log (shiftedDedekindReal K t) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hp := dedekind_real_residue K
  have hc := NumberField.dedekindZeta_residue_pos K
  have hpos := (tendsto_order.1 hp).1 0 hc
  have hpole : Tendsto
      (fun t : ℝ => t ^ (1 : ℕ) * Real.exp (Real.log (shiftedDedekindReal K t)))
      (𝓝[>] 0) (𝓝 (NumberField.dedekindZeta_residue K)) := by
    apply hp.congr'
    filter_upwards [self_mem_nhdsWithin, hpos] with t ht hprod
    have ht' : 0 < t := ht
    have hz : 0 < shiftedDedekindReal K t := pos_of_mul_pos_left (by simpa only [mul_comm] using hprod) ht'.le
    simp only [pow_one, Real.exp_log hz]
  simpa only [Nat.cast_one] using
    (ProfiniteDomain.LogEulerTail.normalized_log_of_real_pole
      (fun t => Real.log (shiftedDedekindReal K t)) 1 hc hpole)

end ProfiniteDomain.ArithmeticPole





namespace ProfiniteDomain.PrimeIdealMass

open Filter Topology IsDedekindDomain
open RiemannJensen.EulerProductBridge.P6B.ZetaNeZero

noncomputable def primeWeight (K : Type) [Field K] [NumberField K]
    (t : ℝ) (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) : ℝ :=
  (Ideal.absNorm p.asIdeal : ℝ) ^ (-(t + 1))

theorem primeIdeal_injective (K : Type) [Field K] [NumberField K] :
    Function.Injective
      (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) => p.asIdeal) := by
  intro p q h
  cases p
  cases q
  cases h
  rfl

theorem primeWeight_small (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    0 ≤ primeWeight K t p ∧ primeWeight K t p ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm K (RiemannJensen.dedekindPrimesEquiv K p)
  have hpos : 0 < (Ideal.absNorm p.asIdeal : ℝ) := by linarith
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
  unfold primeWeight
  calc
    _ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hpos).2 (by nlinarith)

theorem primeWeight_square_le (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (primeWeight K t p)^2 ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm K (RiemannJensen.dedekindPrimesEquiv K p)
  unfold primeWeight
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) (-(t + 1)) 2]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)

theorem primeWeight_summable (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) : Summable (primeWeight K t) :=
  (summable_absNorm_rpow K (show 1 < t + 1 by linarith)).comp_injective
    (primeIdeal_injective K)

theorem primeSquareMajorant_summable (K : Type) [Field K] [NumberField K] :
    Summable (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) :=
  (summable_absNorm_rpow K (σ := 2) (by norm_num)).comp_injective
    (primeIdeal_injective K)

/-- The actual Dedekind function is the exponential of the real Euler logarithm. -/
theorem dedekind_real_euler (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 0 < t) :
    Real.exp (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
      -Real.log (1 - primeWeight K t p)) =
      ProfiniteDomain.ArithmeticPole.shiftedDedekindReal K t := by
  have hs : 1 < (((t + 1 : ℝ) : ℂ)).re := by simpa using (show 1 < t + 1 by linarith)
  have heuler :
      NumberField.dedekindZeta K ((t + 1 : ℝ) : ℂ) =
      Complex.exp (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ)))) := by
    rw [dedekindZeta_eq_exp_tsum_neg_log K hs]
    exact congrArg Complex.exp
      ((RiemannJensen.dedekindPrimesEquiv K).tsum_eq
        (fun P => -Complex.log
          (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ))))).symm
  have hterm (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
      -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ))) =
        ((-Real.log (1 - primeWeight K t p) : ℝ) : ℂ) := by
    have hcp : ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ)) =
        (primeWeight K t p : ℂ) := by
      simpa only [primeWeight, Complex.ofReal_neg, Complex.ofReal_natCast] using
        (Complex.ofReal_cpow (Nat.cast_nonneg (Ideal.absNorm p.asIdeal)) (-(t + 1))).symm
    rw [hcp]
    have hnonneg : 0 ≤ 1 - primeWeight K t p := by
      have h := (primeWeight_small K t ht p).2
      linarith
    simpa only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one] using
      congrArg Neg.neg (Complex.ofReal_log hnonneg).symm
  have hsum :
      (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ)))) =
      ((∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        -Real.log (1 - primeWeight K t p) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [hsum, ← Complex.ofReal_exp] at heuler
  have hr := congrArg Complex.re heuler
  simpa only [Complex.ofReal_re, ProfiniteDomain.ArithmeticPole.shiftedDedekindReal] using hr.symm

/-- Each number field contributes exactly one logarithmic unit of prime-ideal mass. -/
theorem primeIdeal_mass_order_one (K : Type) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ =>
      (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K), primeWeight K t p) /
        Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hpole : Tendsto
      (fun t : ℝ => t ^ (1 : ℕ) * Real.exp
        (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
          -Real.log (1 - primeWeight K t p))) (𝓝[>] 0)
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
    apply (ProfiniteDomain.ArithmeticPole.dedekind_real_residue K).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [pow_one, dedekind_real_euler K t ht]
  simpa only [Nat.cast_one] using
    (ProfiniteDomain.LogEulerTail.first_terms_of_pole
      (primeWeight K)
      (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) 1
      (NumberField.dedekindZeta_residue_pos K)
      (primeSquareMajorant_summable K) (primeWeight_small K)
      (primeWeight_square_le K) (primeWeight_summable K) hpole)

end ProfiniteDomain.PrimeIdealMass

namespace ProfiniteDomain.MassEstimates

open Filter Topology IsDedekindDomain
open ProfiniteDomain.PrimeIdealMass
open RiemannJensen.EulerProductBridge.P6B.ZetaNeZero

/-- A single summable error majorant preserves the logarithmic mass limit. -/
theorem tendsto_normalized_tsum_of_summable_error {ι : Type*}
    (x y : ℝ → ι → ℝ) (b : ι → ℝ) (c : ℝ) (hb : Summable b)
    (hy : ∀ t > 0, Summable (y t))
    (herror : ∀ t > 0, ∀ i, |x t i - y t i| ≤ b i)
    (hlim : Tendsto (fun t : ℝ => (∑' i, y t i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => (∑' i, x t i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 c) := by
  have hd (t : ℝ) (ht : 0 < t) : Summable (fun i => x t i - y t i) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => by simpa only [Real.norm_eq_abs] using herror t ht i) hb
  have hx (t : ℝ) (ht : 0 < t) : Summable (x t) :=
    ((hd t ht).add (hy t ht)).congr (fun i => sub_add_cancel (x t i) (y t i))
  have hbound (t : ℝ) (ht : 0 < t) :
      |(∑' i, x t i) - ∑' i, y t i| ≤ ∑' i, b i := by
    calc
      _ ≤ ∑' i, |x t i - y t i| := by
        simpa only [Real.norm_eq_abs, (hx t ht).tsum_sub (hy t ht)] using
          norm_tsum_le_tsum_norm ((hd t ht).norm)
      _ ≤ ∑' i, b i := by
        have hn := (hd t ht).norm
        simpa only [Real.norm_eq_abs] using
          hn.tsum_le_tsum
            (fun i => by simpa only [Real.norm_eq_abs] using herror t ht i) hb
  have hlog : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hu : Tendsto (fun t : ℝ => (∑' i, b i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |((∑' i, x t i) - ∑' i, y t i) / Real.log (1 / t)| ≤
        (∑' i, b i) / Real.log (1 / t) := by
    filter_upwards [self_mem_nhdsWithin, hlog.eventually (eventually_gt_atTop 0)] with t ht hl
    rw [abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (hbound t ht) hl.le
  have herr : Tendsto
      (fun t : ℝ => ((∑' i, x t i) - ∑' i, y t i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using hu.neg) hu ?_ ?_
    · exact he.mono fun t h => (abs_le.mp h).1
    · exact he.mono fun t h => (abs_le.mp h).2
  have h := herr.add hlim
  rw [zero_add] at h
  apply h.congr
  intro t
  ring

theorem higher_prime_powers_summable (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Summable (fun n : ℕ => primeWeight K t p ^ (n + 2)) := by
  have hs := primeWeight_small K t ht p
  have hn : ‖primeWeight K t p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    linarith [hs.2]
  simpa only [pow_add] using
    (summable_geometric_of_norm_lt_one hn).mul_right (primeWeight K t p ^ 2)

theorem higher_prime_powers_bound (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (∑' n : ℕ, primeWeight K t p ^ (n + 2)) ≤
      2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have hs := primeWeight_small K t ht p
  have hn : ‖primeWeight K t p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    linarith [hs.2]
  have hu : (1 - primeWeight K t p)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith [hs.2])).2 (by linarith [hs.2])
  calc
    _ = (1 - primeWeight K t p)⁻¹ * primeWeight K t p ^ 2 := by
      simp_rw [pow_add]
      rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hn]
    _ ≤ 2 * primeWeight K t p ^ 2 :=
      mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    _ ≤ 2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left (primeWeight_square_le K t ht p) (by norm_num)

/-- Uniformly bounded normalized degree coefficients have a square-norm majorant
for their entire contribution in degrees at least two. -/
theorem bounded_higher_prime_powers (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) :
    Summable (fun n : ℕ => a n * primeWeight K t p ^ (n + 2)) ∧
    0 ≤ (∑' n : ℕ, a n * primeWeight K t p ^ (n + 2)) ∧
    (∑' n : ℕ, a n * primeWeight K t p ^ (n + 2)) ≤
      2 * M * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have hx := (primeWeight_small K t ht p).1
  have h0 (n : ℕ) : 0 ≤ a n * primeWeight K t p ^ (n + 2) :=
    mul_nonneg (ha n).1 (pow_nonneg hx _)
  have hle (n : ℕ) :
      a n * primeWeight K t p ^ (n + 2) ≤ M * primeWeight K t p ^ (n + 2) :=
    mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx _)
  have hm := (higher_prime_powers_summable K t ht p).mul_left M
  have hs := Summable.of_nonneg_of_le h0 hle hm
  refine ⟨hs, tsum_nonneg h0, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, M * primeWeight K t p ^ (n + 2) := hs.tsum_le_tsum hle hm
    _ = M * ∑' n : ℕ, primeWeight K t p ^ (n + 2) := tsum_mul_left
    _ ≤ M * (2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (higher_prime_powers_bound K t ht p) hM
    _ = _ := by ring

/-- A square-root point-count error and the higher-degree square-norm tail are
both summable over the actual primes of a number field. -/
theorem summable_arithmetic_error (K : Type) [Field K] [NumberField K] (C M : ℝ) :
    Summable (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) +
        2 * M * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) := by
  have hhalf := (summable_absNorm_rpow K (σ := (3 / 2 : ℝ)) (by norm_num)).comp_injective
    (primeIdeal_injective K)
  exact (hhalf.mul_left C).add ((primeSquareMajorant_summable K).mul_left (2 * M))

theorem arithmetic_mass_order_one_of_error (K : Type) [Field K] [NumberField K]
    (A : ℝ → HeightOneSpectrum (NumberField.RingOfIntegers K) → ℝ) (C M : ℝ)
    (herror : ∀ t > 0, ∀ p,
      |A t p - primeWeight K t p| ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) +
          2 * M * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) :
    Tendsto (fun t : ℝ => (∑' p, A t p) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) :=
  tendsto_normalized_tsum_of_summable_error A (primeWeight K) _ 1
    (summable_arithmetic_error K C M) (primeWeight_summable K)
    herror (primeIdeal_mass_order_one K)

end ProfiniteDomain.MassEstimates

namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain Filter Topology
open ProfiniteDomain.ArithmeticCoefficientFibers
open ProfiniteDomain.PrimeIdealMass

noncomputable def pointWeight (A : Type) [CommRing A] (d : ℕ) (t : ℝ)
    (m : MaximalSpectrum A) : ℝ :=
  (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))

variable (K A : Type) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

noncomputable def primeFiberMass (d : ℕ) (t : ℝ)
    (p : HeightOneSpectrum (RingOfIntegers K)) : ℝ :=
  ∑' M : MaximalSpectrum (coefficientQuotientRing K A p),
    pointWeight (coefficientQuotientRing K A p) d t M

theorem primeFiberMass_eq_fiber (d : ℕ) (t : ℝ)
    (p : HeightOneSpectrum (RingOfIntegers K)) :
    primeFiberMass K A d t p =
      ∑' m : CoefficientPrimeFiber K A p, pointWeight A d t m.1 := by
  let e := coefficientQuotientEquiv K A p
  unfold primeFiberMass
  calc
    _ = ∑' M : MaximalSpectrum (coefficientQuotientRing K A p),
        pointWeight A d t (e M).1 := by
      apply tsum_congr
      intro M
      simp only [e, Function.comp_apply, pointWeight, coefficientQuotientResidue_card K A p M]
    _ = _ := e.tsum_eq (fun m => pointWeight A d t m.1)

theorem coefficient_fiber_summable (d : ℕ) (t : ℝ)
    (p : HeightOneSpectrum (RingOfIntegers K))
    (hs : Summable (fun M : MaximalSpectrum (coefficientQuotientRing K A p) =>
      pointWeight (coefficientQuotientRing K A p) d t M)) :
    Summable (fun m : CoefficientPrimeFiber K A p => pointWeight A d t m.1) := by
  let e := coefficientQuotientEquiv K A p
  apply e.summable_iff.mp
  exact hs.congr fun M => by
    simp only [e, Function.comp_apply, pointWeight, coefficientQuotientResidue_card K A p M]

/-- The convergent global closed-point sum is the sum of the actual finite-field
fiber sums. Neither reindexing nor convergence is hidden in a formal Euler product. -/
theorem sum_by_coefficient_primes (d : ℕ) (t : ℝ)
    (hf : ∀ p : HeightOneSpectrum (RingOfIntegers K),
      Summable (fun M : MaximalSpectrum (coefficientQuotientRing K A p) =>
        pointWeight (coefficientQuotientRing K A p) d t M))
    (hp : Summable (primeFiberMass K A d t)) :
    Summable (pointWeight A d t) ∧
      (∑' m : MaximalSpectrum A, pointWeight A d t m) =
        ∑' p : HeightOneSpectrum (RingOfIntegers K), primeFiberMass K A d t p := by
  classical
  have hs : Summable (pointWeight A d t) := by
    apply (summable_partition (f := pointWeight A d t)
      (s := fun p : HeightOneSpectrum (RingOfIntegers K) =>
        {m : MaximalSpectrum A | coefficientPrime K A m = p})
      (fun m : MaximalSpectrum A =>
        show 0 ≤ pointWeight A d t m from
          Real.rpow_nonneg (Nat.cast_nonneg (Nat.card (A ⧸ m.1))) _) ?_).2
    · refine ⟨?_, ?_⟩
      · intro p
        change Summable (fun m : CoefficientPrimeFiber K A p => pointWeight A d t m.1)
        exact coefficient_fiber_summable K A d t p (hf p)
      · change Summable (fun p : HeightOneSpectrum (RingOfIntegers K) =>
          ∑' m : CoefficientPrimeFiber K A p, pointWeight A d t m.1)
        simpa only [← primeFiberMass_eq_fiber K A d t] using hp
    · intro m
      exact ⟨coefficientPrime K A m, rfl, fun p h => h.symm⟩
  refine ⟨hs, ?_⟩
  calc
    _ = ∑' p : HeightOneSpectrum (RingOfIntegers K),
        ∑' m : CoefficientPrimeFiber K A p, pointWeight A d t m.1 :=
      (hs.hasSum.tsum_fiberwise (coefficientPrime K A)).tsum_eq.symm
    _ = _ := tsum_congr fun p => (primeFiberMass_eq_fiber K A d t p).symm

theorem prime_fiber_estimate (d M : ℕ) (C t : ℝ)
    (p : HeightOneSpectrum (RingOfIntegers K)) (hC : 0 ≤ C) (ht : 0 < t)
    (pointBound : ∀ (F : Type) [Field F] [Algebra (RingOfIntegers K ⧸ p.asIdeal) F]
      [Finite F], Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) ≤
        M * Nat.card F ^ d)
    (firstDegreeError :
      |(Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal]
        (RingOfIntegers K ⧸ p.asIdeal)) : ℝ) /
          (Ideal.absNorm p.asIdeal : ℝ) ^ d - 1| ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))) :
    Summable (fun m : MaximalSpectrum (coefficientQuotientRing K A p) =>
      pointWeight (coefficientQuotientRing K A p) d t m) ∧
      |primeFiberMass K A d t p - primeWeight K t p| ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) +
          2 * (M : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) := by
  letI : p.asIdeal.IsMaximal := p.isMaximal
  letI := Ideal.Quotient.field p.asIdeal
  letI : Finite (RingOfIntegers K ⧸ p.asIdeal) := inferInstance
  letI : Algebra.FiniteType (RingOfIntegers K ⧸ p.asIdeal)
      (coefficientQuotientRing K A p) := coefficientQuotientRing_finiteType K A p
  have h := ClosedPointFiberMass.actual_fiber_mass_error
    (RingOfIntegers K ⧸ p.asIdeal) (coefficientQuotientRing K A p)
    d M C t hC ht pointBound firstDegreeError
  simpa only [pointWeight, primeFiberMass, primeWeight, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, add_comm t 1] using h

/-- Uniform geometric estimates outside a finite set of empty coefficient fibers
give logarithmic mass one for the actual arithmetic closed points. -/
theorem actual_mass_order_one (d M : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (bad : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (emptyBad : ∀ p ∈ bad, IsEmpty (MaximalSpectrum (coefficientQuotientRing K A p)))
    (pointBound : ∀ p : HeightOneSpectrum (RingOfIntegers K), p ∉ bad →
      ∀ (F : Type) [Field F] [Algebra (RingOfIntegers K ⧸ p.asIdeal) F] [Finite F],
        Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) ≤
          M * Nat.card F ^ d)
    (firstDegreeError : ∀ p : HeightOneSpectrum (RingOfIntegers K), p ∉ bad →
      |(Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal]
        (RingOfIntegers K ⧸ p.asIdeal)) : ℝ) /
          (Ideal.absNorm p.asIdeal : ℝ) ^ d - 1| ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))) :
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d t m) /
      Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  classical
  let base (p : HeightOneSpectrum (RingOfIntegers K)) :=
    C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) +
      2 * (M : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)
  let b (p : HeightOneSpectrum (RingOfIntegers K)) :=
    base p + if p ∈ bad then (1 : ℝ) else 0
  have hbase (p : HeightOneSpectrum (RingOfIntegers K)) : 0 ≤ base p := by
    exact add_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hb : Summable b := by
    apply (MassEstimates.summable_arithmetic_error K C (M : ℝ)).add
    apply summable_of_hasFiniteSupport
    apply bad.finite_toSet.subset
    intro p hp
    change (if p ∈ bad then (1 : ℝ) else 0) ≠ 0 at hp
    by_contra hn
    exact hp (if_neg hn)
  have hz (t : ℝ) (p : HeightOneSpectrum (RingOfIntegers K)) (hp : p ∈ bad) :
      primeFiberMass K A d t p = 0 := by
    letI := emptyBad p hp
    simp [primeFiberMass]
  have herror (t : ℝ) (ht : 0 < t) (p : HeightOneSpectrum (RingOfIntegers K)) :
      |primeFiberMass K A d t p - primeWeight K t p| ≤ b p := by
    by_cases hp : p ∈ bad
    · rw [hz t p hp, zero_sub, abs_neg, abs_of_nonneg (primeWeight_small K t ht p).1]
      simp only [b, if_pos hp]
      linarith [(primeWeight_small K t ht p).2, hbase p]
    · simpa only [b, if_neg hp, add_zero, base] using
        (prime_fiber_estimate K A d M C t p hC ht
          (pointBound p hp) (firstDegreeError p hp)).2
  have houter (t : ℝ) (ht : 0 < t) : Summable (primeFiberMass K A d t) := by
    have hd : Summable (fun p : HeightOneSpectrum (RingOfIntegers K) =>
        primeFiberMass K A d t p - primeWeight K t p) := by
      apply Summable.of_norm
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun p => by simpa only [Real.norm_eq_abs] using herror t ht p) hb
    exact (hd.add (primeWeight_summable K t ht)).congr
      (fun p => sub_add_cancel (primeFiberMass K A d t p) (primeWeight K t p))
  have hfibers (t : ℝ) (ht : 0 < t)
      (p : HeightOneSpectrum (RingOfIntegers K)) :
      Summable (fun m : MaximalSpectrum (coefficientQuotientRing K A p) =>
        pointWeight (coefficientQuotientRing K A p) d t m) := by
    by_cases hp : p ∈ bad
    · letI := emptyBad p hp
      exact Summable.of_finite
    · exact (prime_fiber_estimate K A d M C t p hC ht
        (pointBound p hp) (firstDegreeError p hp)).1
  have hlimit := MassEstimates.tendsto_normalized_tsum_of_summable_error
    (primeFiberMass K A d) (primeWeight K) b 1 hb (primeWeight_summable K)
    herror (primeIdeal_mass_order_one K)
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(sum_by_coefficient_primes K A d t (hfibers t ht) (houter t ht)).2]

end ProfiniteDomain.ArithmeticGlobalMass









namespace ProfiniteDomain.LowerDimensionalMass

open ProfiniteDomain.ClosedPointDegree ProfiniteDomain.ClosedPointCounts

theorem positive_geometric_bound (x M : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hM : 0 ≤ M) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) (ha0 : a 0 = 0) :
    Summable (fun n : ℕ => a n * x ^ n) ∧
      0 ≤ (∑' n : ℕ, a n * x ^ n) ∧
      (∑' n : ℕ, a n * x ^ n) ≤ 2 * M * x := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    linarith
  have hs : Summable (fun n : ℕ => a n * x ^ n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (ha n).1 (pow_nonneg hx n))
      (fun n => mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx n))
      ((summable_geometric_of_norm_lt_one hnorm).mul_left M)
  have hgeom : Summable (fun n : ℕ => M * x ^ (n + 1)) := by
    simpa only [pow_succ] using
      ((summable_geometric_of_norm_lt_one hnorm).mul_right x).mul_left M
  have hinv : (1 - x)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith)).2 (by linarith)
  refine ⟨hs, tsum_nonneg (fun n => mul_nonneg (ha n).1 (pow_nonneg hx n)), ?_⟩
  calc
    _ = ∑' n : ℕ, a (n + 1) * x ^ (n + 1) := by
      have h := hs.sum_add_tsum_nat_add 1
      simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, ha0, zero_mul] using h.symm
    _ ≤ ∑' n : ℕ, M * x ^ (n + 1) :=
      ((summable_nat_add_iff 1).2 hs).tsum_le_tsum
        (fun n => mul_le_mul_of_nonneg_right (ha (n + 1)).2 (pow_nonneg hx _)) hgeom
    _ = M * ((1 - x)⁻¹ * x) := by
      simp_rw [pow_succ]
      rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_norm_lt_one hnorm]
    _ ≤ M * (2 * x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hx) hM
    _ = _ := by ring

/-- One extra norm power makes a finite-field fiber uniformly bounded by a
square-norm majorant. This estimate needs only a point upper bound. -/
theorem actual_fiber_mass_bound (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ) (t : ℝ) (ht : 0 < t)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) :
    Summable (fun m : MaximalSpectrum A =>
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) ∧
    0 ≤ (∑' m : MaximalSpectrum A,
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) ∧
    (∑' m : MaximalSpectrum A,
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) ≤
        2 * (M : ℝ) * (Nat.card k : ℝ) ^ (-2 : ℝ) := by
  classical
  let q := (Nat.card k : ℝ)
  let a : ℕ → ℝ := coefficient k A d
  let x := q ^ (-(1 + (1 + t)))
  let y := q ^ (-((d : ℝ) + 1 + (1 + t)))
  have hq : (2 : ℝ) ≤ q := by
    letI := Fintype.ofFinite k
    have hn : 2 ≤ Nat.card k := by
      simpa only [Nat.card_eq_fintype_card] using
        (Nat.succ_le_of_lt (Fintype.one_lt_card (α := k)))
    change (2 : ℝ) ≤ (Nat.card k : ℝ)
    exact_mod_cast hn
  have hqpos : 0 < q := by linarith
  have hx : 0 ≤ x := Real.rpow_nonneg hqpos.le _
  have hxinv : x ≤ q ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hxhalf : x ≤ 1 / 2 := by
    calc
      _ ≤ q ^ (-1 : ℝ) := hxinv
      _ = q⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hqpos).2 (by nlinarith)
  have hx2 : x ≤ q ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  obtain ⟨hs, hs0, hsbound⟩ := positive_geometric_bound x (M : ℝ) hx hxhalf
    (Nat.cast_nonneg M) a (coefficient_bounds k A d M pointBound) (coefficient_zero k A d)
  have heq (n : ℕ) :
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n =
        a n * x ^ n :=
    coefficient_weight k A d n (1 + t)
  have hseq : Summable (fun n : ℕ =>
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n) :=
    hs.congr fun n => (heq n).symm
  have hy : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hpoints, hsum⟩ := DegreeMass.sum_by_degree (degree k A)
    (finite_degree_stratum k A) (fun n => y ^ n) (fun n => pow_nonneg hy n) hseq
  have hw (m : MaximalSpectrum A) :
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t))) =
        y ^ degree k A m :=
    residue_weight_eq k A (-((d : ℝ) + 1 + (1 + t))) m
  have hsum' :
      (∑' m : MaximalSpectrum A,
        (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) =
        ∑' n : ℕ, a n * x ^ n := by
    calc
      _ = ∑' m : MaximalSpectrum A, y ^ degree k A m := tsum_congr hw
      _ = ∑' n : ℕ,
          (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n := hsum
      _ = _ := tsum_congr heq
  refine ⟨hpoints.congr (fun m => (hw m).symm), ?_, ?_⟩
  · rw [hsum']
    exact hs0
  · rw [hsum']
    exact hsbound.trans
      (mul_le_mul_of_nonneg_left hx2 (mul_nonneg (by norm_num) (Nat.cast_nonneg M)))

end ProfiniteDomain.LowerDimensionalMass








namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain Filter Topology
open ProfiniteDomain.ArithmeticCoefficientFibers
open ProfiniteDomain.PrimeIdealMass

/-- A finite set of exceptions to a real estimate can be absorbed by enlarging
its coefficient, provided the comparison function is strictly positive there. -/
private theorem absorb_finite_exceptions {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 < g i) (h : ∀ i ∉ s, f i ≤ C * g i) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i, f i ≤ D * g i := by
  classical
  let E := ∑ j ∈ s, f j / g j
  have hE : 0 ≤ E := Finset.sum_nonneg fun j _ => div_nonneg (hf j) (hg j).le
  refine ⟨C + E, add_nonneg hC hE, fun i => ?_⟩
  by_cases hi : i ∈ s
  · have hb : f i / g i ≤ E :=
      Finset.single_le_sum (f := fun j => f j / g j) (fun j _ => div_nonneg (hf j) (hg j).le) hi
    exact (div_le_iff₀ (hg i)).mp (le_trans hb (by linarith))
  · exact (h i hi).trans (mul_le_mul_of_nonneg_right (by linarith) (hg i).le)

variable (K A : Type) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

/-- Restriction embeds the points of each coefficient fiber into the ordinary
finite-field points of the entire arithmetic algebra. Thus a point bound from
integer-open normalization works uniformly at every coefficient prime. -/
theorem coefficient_points_le_ambient (p : HeightOneSpectrum (RingOfIntegers K))
    (F : Type) [Field F] [Algebra (RingOfIntegers K ⧸ p.asIdeal) F] [Finite F] :
    Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) ≤
      Nat.card (A →+* F) := by
  let I := p.asIdeal.map (algebraMap (RingOfIntegers K) A)
  let restrict (f : coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) :
      A →+* F := f.toRingHom.comp (Ideal.Quotient.mk I)
  letI : Finite (A →+* F) := Decomposition.finite_homs_to_finite A F
  apply Nat.card_le_card_of_injective restrict
  intro f g h
  have heq : f.toRingHom = g.toRingHom :=
    (RingHom.cancel_right (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).mp h
  exact AlgHom.ext fun x => DFunLike.congr_fun heq x

/-- The exceptional coefficient fibers may be nonempty. Each needs only its own
polynomial upper bound over finite extensions of its residue field. -/
theorem actual_mass_order_one_finite_exceptions (d M : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (bad : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (B : HeightOneSpectrum (RingOfIntegers K) → ℕ)
    (outsideBound : ∀ p ∉ bad, B p ≤ M)
    (pointBound : ∀ p : HeightOneSpectrum (RingOfIntegers K),
      ∀ (F : Type) [Field F] [Algebra (RingOfIntegers K ⧸ p.asIdeal) F] [Finite F],
        Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) ≤
          B p * Nat.card F ^ d)
    (firstDegreeError : ∀ p : HeightOneSpectrum (RingOfIntegers K), p ∉ bad →
      |(Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal]
        (RingOfIntegers K ⧸ p.asIdeal)) : ℝ) /
          (Ideal.absNorm p.asIdeal : ℝ) ^ d - 1| ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))) :
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d t m) /
      Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  classical
  obtain ⟨D, hD, herr⟩ := absorb_finite_exceptions bad _ _ C hC
    (fun _ => abs_nonneg _) (fun p => Real.rpow_pos_of_pos
      (show 0 < (Ideal.absNorm p.asIdeal : ℝ) by
        exact_mod_cast Nat.pos_of_ne_zero (fun hz => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp hz))) _) firstDegreeError
  apply actual_mass_order_one K A d (M + bad.sup B) D hD ∅
  · simp
  · intro p _ F _ _ _
    apply (pointBound p F).trans
    apply Nat.mul_le_mul_right
    by_cases hp : p ∈ bad
    · exact (Finset.le_sup hp).trans (Nat.le_add_left _ _)
    · exact (outsideBound p hp).trans (Nat.le_add_right _ _)
  · exact fun p _ => herr p

/-- A relative-dimension-`d` point-growth bound makes the entire arithmetic
closed-point mass negligible at exponent `d + 2 + t`. This controls closed
boundaries of codimension at least one in the leading term. -/
theorem lower_dimensional_mass_order_zero (d M : ℕ)
    (pointBound : ∀ p : HeightOneSpectrum (RingOfIntegers K),
      ∀ (F : Type) [Field F] [Algebra (RingOfIntegers K ⧸ p.asIdeal) F] [Finite F],
        Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) ≤
          M * Nat.card F ^ d) :
    (∀ t > 0, Summable (pointWeight A d (1 + t))) ∧
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d (1 + t) m) /
      Real.log (1 / t)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  let b (p : HeightOneSpectrum (RingOfIntegers K)) :=
    2 * (M : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)
  have hb : Summable b := (primeSquareMajorant_summable K).mul_left (2 * (M : ℝ))
  have hf (t : ℝ) (ht : 0 < t) (p : HeightOneSpectrum (RingOfIntegers K)) :
      Summable (fun m => pointWeight (coefficientQuotientRing K A p) d (1 + t) m) ∧
      0 ≤ primeFiberMass K A d (1 + t) p ∧ primeFiberMass K A d (1 + t) p ≤ b p := by
    letI : p.asIdeal.IsMaximal := p.isMaximal
    letI := Ideal.Quotient.field p.asIdeal
    letI : Finite (RingOfIntegers K ⧸ p.asIdeal) := inferInstance
    letI : Algebra.FiniteType (RingOfIntegers K ⧸ p.asIdeal)
        (coefficientQuotientRing K A p) := coefficientQuotientRing_finiteType K A p
    simpa only [pointWeight, primeFiberMass, b, Ideal.absNorm_apply, Submodule.cardQuot_apply] using
      LowerDimensionalMass.actual_fiber_mass_bound (RingOfIntegers K ⧸ p.asIdeal)
        (coefficientQuotientRing K A p) d M t ht (pointBound p)
  have hg (t : ℝ) (ht : 0 < t) := sum_by_coefficient_primes K A d (1 + t)
    (fun p => (hf t ht p).1)
    (Summable.of_nonneg_of_le (fun p => (hf t ht p).2.1) (fun p => (hf t ht p).2.2) hb)
  refine ⟨fun t ht => (hg t ht).1, ?_⟩
  have hz := MassEstimates.tendsto_normalized_tsum_of_summable_error
    (fun t p => primeFiberMass K A d (1 + t) p) (fun _ _ => 0) b 0 hb
    (fun _ _ => summable_zero) (fun t ht p => by
      simpa only [sub_zero, abs_of_nonneg (hf t ht p).2.1] using (hf t ht p).2.2)
    (by simpa only [tsum_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0)))
  apply hz.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(hg t ht).2]

end ProfiniteDomain.ArithmeticGlobalMass







namespace ProfiniteDomain.NumberFieldClosedPointMass

open Filter Topology IsDedekindDomain

/-- The height-one and maximal spectra of the ring of integers coincide. -/
noncomputable def heightOneEquivMaximal (K : Type) [Field K] [NumberField K] :
    HeightOneSpectrum (NumberField.RingOfIntegers K) ≃
      MaximalSpectrum (NumberField.RingOfIntegers K) :=
  HeightOneSpectrum.equivMaximalSpectrum (NumberField.RingOfIntegers.not_isField K)

/-- The actual finite residue-field cardinal is used in the closed-point weight.
At a maximal ideal, the residue field is the quotient ring itself. -/
noncomputable def residueWeight (K : Type) [Field K] [NumberField K]
    (t : ℝ) (p : MaximalSpectrum (NumberField.RingOfIntegers K)) : ℝ :=
  (Nat.card (NumberField.RingOfIntegers K ⧸ p.asIdeal) : ℝ) ^ (-(t + 1))

theorem residueWeight_heightOne (K : Type) [Field K] [NumberField K]
    (t : ℝ) (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    residueWeight K t (heightOneEquivMaximal K p) =
      ProfiniteDomain.PrimeIdealMass.primeWeight K t p := by
  rfl

theorem residueWeight_small (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) (p : MaximalSpectrum (NumberField.RingOfIntegers K)) :
    0 ≤ residueWeight K t p ∧ residueWeight K t p ≤ 1 / 2 := by
  obtain ⟨v, rfl⟩ := (heightOneEquivMaximal K).surjective p
  simpa only [residueWeight_heightOne] using
    ProfiniteDomain.PrimeIdealMass.primeWeight_small K t ht v

theorem residueWeight_summable (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) : Summable (residueWeight K t) := by
  apply (heightOneEquivMaximal K).summable_iff.mp
  simpa only [Function.comp_def, residueWeight_heightOne] using
    ProfiniteDomain.PrimeIdealMass.primeWeight_summable K t ht

theorem tsum_residueWeight_eq (K : Type) [Field K] [NumberField K] (t : ℝ) :
    (∑' p : MaximalSpectrum (NumberField.RingOfIntegers K), residueWeight K t p) =
      ∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        ProfiniteDomain.PrimeIdealMass.primeWeight K t p := by
  simpa only [residueWeight_heightOne] using
    ((heightOneEquivMaximal K).tsum_eq (residueWeight K t)).symm

/-- Every number field has logarithmic closed-point mass one, indexed by its actual
maximal ideals and weighted by cardinalities of their finite residue fields. -/
theorem maximal_mass_order_one (K : Type) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ =>
      (∑' p : MaximalSpectrum (NumberField.RingOfIntegers K), residueWeight K t p) /
        Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  simpa only [tsum_residueWeight_eq] using
    ProfiniteDomain.PrimeIdealMass.primeIdeal_mass_order_one K

/-- Any fixed finite family of closed points has zero normalized logarithmic mass. -/
theorem finite_residue_mass_tendsto_zero (K : Type) [Field K] [NumberField K]
    (S : Finset (MaximalSpectrum (NumberField.RingOfIntegers K))) :
    Tendsto (fun t : ℝ =>
      (∑ p ∈ S, residueWeight K t p) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  have hl : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Real.log (1 / t) :=
    hl.eventually (eventually_gt_atTop 0)
  have hbound (t : ℝ) (ht : 0 < t) :
      (∑ p ∈ S, residueWeight K t p) ≤ (S.card : ℝ) * (1 / 2) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun p (_ : p ∈ S) => (residueWeight_small K t ht p).2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t : ℝ => ((S.card : ℝ) * (1 / 2)) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 0) from tendsto_const_nhds.div_atTop hl) ?_ ?_
  · filter_upwards [ht, hd] with t ht hd
    exact div_nonneg (Finset.sum_nonneg fun p _ => (residueWeight_small K t ht p).1) hd.le
  · filter_upwards [ht, hd] with t ht hd
    exact div_le_div_of_nonneg_right (hbound t ht) hd.le

/-- Deleting finitely many maximal ideals does not change the logarithmic mass. -/
theorem maximal_mass_remove_finset (K : Type) [Field K] [NumberField K]
    (S : Finset (MaximalSpectrum (NumberField.RingOfIntegers K))) :
    Tendsto (fun t : ℝ =>
      (∑' p : {p : MaximalSpectrum (NumberField.RingOfIntegers K) // p ∉ S},
        residueWeight K t p.1) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have h := (maximal_mass_order_one K).sub (finite_residue_mass_tendsto_zero K S)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hsplit := (residueWeight_summable K t ht).sum_add_tsum_subtype_compl S
  simp only [Pi.sub_apply, ← hsplit, add_div, add_sub_cancel_left]

/-- The same finite-removal statement for an arbitrary finite set of closed points. -/
theorem maximal_mass_remove_finite (K : Type) [Field K] [NumberField K]
    (S : Set (MaximalSpectrum (NumberField.RingOfIntegers K))) (hS : S.Finite) :
    Tendsto (fun t : ℝ =>
      (∑' p : {p : MaximalSpectrum (NumberField.RingOfIntegers K) // p ∉ S},
        residueWeight K t p.1) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  classical
  rw [← hS.coe_toFinset]
  exact maximal_mass_remove_finset K hS.toFinset

end ProfiniteDomain.NumberFieldClosedPointMass

namespace ProfiniteDomain.NumberFieldClosedPointMass

open NumberField Filter Topology

theorem finite_closed_points_of_dimension_one (A : Type) [CommRing A] [IsNoetherianRing A]
    [Ring.DimensionLEOne A] (a : A) (ha : a ≠ 0) :
    {m : MaximalSpectrum A | a ∈ m.asIdeal}.Finite := by
  let I : Ideal A := Ideal.span {a}
  have hI : I ≠ ⊥ := by
    intro hzero
    have hx : a ∈ I := Ideal.subset_span (by simp)
    rw [hzero] at hx
    exact ha (Ideal.mem_bot.mp hx)
  let f := fun m : MaximalSpectrum A => m.asIdeal
  have hi : Function.Injective f := fun _ _ h => MaximalSpectrum.ext h
  have hfin : (f ⁻¹' I.minimalPrimes).Finite :=
    Set.Finite.preimage hi.injOn (Ideal.finite_minimalPrimes_of_isNoetherianRing A I)
  apply hfin.subset
  intro m hm
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le
    (show I ≤ m.asIdeal from (Ideal.span_singleton_le_iff_mem _).mpr hm)
  have hn : P ≠ ⊥ := fun hz => hI (le_bot_iff.mp (hz ▸ hP.le))
  have he := (hP.isPrime.isMaximal hn).eq_of_le m.isMaximal.ne_top hPm
  change m.asIdeal ∈ I.minimalPrimes
  exact he ▸ hP

end ProfiniteDomain.NumberFieldClosedPointMass


namespace ProfiniteDomain.PointBounds

variable {k A K : Type*} [CommRing k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]

theorem finite_algHom_points [Algebra.FiniteType k A] [Finite K] : Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  let values (f : A →ₐ[k] K) (i : s) := f i.1
  apply Finite.of_injective values
  intro f g h
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro x hx
  exact congrFun h ⟨x, hx⟩

/-- Maps from a principal closed subscheme are exactly the points where its
defining element vanishes. -/
noncomputable def principalClosedPoints (a : A) :
    ((A ⧸ Ideal.span {a}) →ₐ[k] K) ≃ {f : A →ₐ[k] K // f a = 0} := by
  let I := Ideal.span ({a} : Set A)
  have kill (f : A →ₐ[k] K) (ha : f a = 0) : ∀ x ∈ I, f x = 0 := by
    have hker : I ≤ RingHom.ker f.toRingHom := Ideal.span_le.mpr <| by
      intro x hx
      obtain rfl : x = a := hx
      exact ha
    exact fun x hx => hker hx
  let incl (f : (A ⧸ I) →ₐ[k] K) : {f : A →ₐ[k] K // f a = 0} :=
    ⟨f.comp (Ideal.Quotient.mkₐ k I), by
      change f (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a)), map_zero]⟩
  exact
    { toFun := incl
      invFun := fun f => Ideal.Quotient.liftₐ I f.1 (kill f.1 f.2)
      left_inv := fun f => Ideal.Quotient.algHom_ext k (Ideal.Quotient.liftₐ_comp _ _ _)
      right_inv := fun f => Subtype.ext (Ideal.Quotient.liftₐ_comp _ _ _) }

/-- Maps from a principal open are exactly the field-valued points where its
defining element is nonzero. -/
noncomputable def principalOpenPoints (a : A) :
    (Localization.Away a →ₐ[k] K) ≃ {f : A →ₐ[k] K // f a ≠ 0} := by
  let L := Localization.Away a
  let restrict (f : L →ₐ[k] K) : {f : A →ₐ[k] K // f a ≠ 0} :=
    ⟨f.comp (Algebra.algHom k A L), ((IsLocalization.Away.algebraMap_isUnit (S := L) a).map
      f.toRingHom).ne_zero⟩
  let extend (f : {g : A →ₐ[k] K // g a ≠ 0}) : L →ₐ[k] K :=
    IsLocalization.Away.liftAlgHom a (isUnit_iff_ne_zero.mpr f.2)
  have hr (f : {g : A →ₐ[k] K // g a ≠ 0}) : (restrict (extend f)).1 = f.1 := by
    apply AlgHom.ext
    intro x
    exact IsLocalization.Away.lift_eq a (g := f.1.toRingHom) (isUnit_iff_ne_zero.mpr f.2) x
  exact
    { toFun := restrict
      invFun := extend
      left_inv := fun f => IsLocalization.algHom_ext (Submonoid.powers a) (hr (restrict f))
      right_inv := fun f => Subtype.ext (hr f) }

/-- The field-valued points split exactly into a principal closed part and its open complement. -/
noncomputable def principalPointPartition (a : A) :
    (((A ⧸ Ideal.span {a}) →ₐ[k] K) ⊕ (Localization.Away a →ₐ[k] K)) ≃ (A →ₐ[k] K) := by
  classical
  exact (Equiv.sumCongr (principalClosedPoints a) (principalOpenPoints a)).trans
    (Equiv.sumCompl (fun f : A →ₐ[k] K => f a = 0))

theorem point_count_open_add_closed (a : A) [Algebra.FiniteType k A] [Finite K] :
    Nat.card (A →ₐ[k] K) =
      Nat.card ((A ⧸ Ideal.span {a}) →ₐ[k] K) + Nat.card (Localization.Away a →ₐ[k] K) := by
  let : Finite (A →ₐ[k] K) := finite_algHom_points
  let : Finite ((A ⧸ Ideal.span {a}) →ₐ[k] K) :=
    Finite.of_injective (principalClosedPoints a) (principalClosedPoints a).injective
  let : Finite (Localization.Away a →ₐ[k] K) :=
    Finite.of_injective (principalOpenPoints a) (principalOpenPoints a).injective
  exact (Nat.card_congr (principalPointPartition a).symm).trans Nat.card_sum

end ProfiniteDomain.PointBounds



/-! Exact field-valued points of a primitive affine hypersurface.
All declarations below are new proofs using the pinned Mathlib quotient API. -/

namespace ProfiniteDomain.PointBounds

open Polynomial

variable {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
variable {ι : Type*}

/-- The evaluations of the coefficient variables and the adjoined root satisfy
the defining polynomial for every algebra homomorphism out of its quotient. -/
theorem hypersurface_hom_relation (P : Polynomial (MvPolynomial ι k))
    (φ : AdjoinRoot P →ₐ[k] F) :
    Polynomial.eval₂
      (MvPolynomial.eval₂Hom (algebraMap k F)
        (fun i => φ (AdjoinRoot.of P (MvPolynomial.X i))))
      (φ (AdjoinRoot.root P)) P = 0 := by
  have hcoeff :
      (MvPolynomial.aeval (fun i => φ (AdjoinRoot.of P (MvPolynomial.X i))) :
        MvPolynomial ι k →ₐ[k] F) =
      φ.comp (AdjoinRoot.ofAlgHom k P) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  change Polynomial.eval₂
    (MvPolynomial.aeval (fun i => φ (AdjoinRoot.of P (MvPolynomial.X i)))).toRingHom
    (φ (AdjoinRoot.root P)) P = 0
  rw [hcoeff]
  change Polynomial.eval₂ (φ.toRingHom.comp (AdjoinRoot.of P))
    (φ (AdjoinRoot.root P)) P = 0
  exact (Polynomial.hom_eval₂ P (AdjoinRoot.of P) φ.toRingHom
    (AdjoinRoot.root P)).symm.trans (by rw [AdjoinRoot.eval₂_root, map_zero])

/-- Actual algebra maps from the hypersurface quotient correspond bijectively
to its full coordinate/root zero set. No field-size or smoothness assumption is needed. -/
noncomputable def hypersurface_hom_equiv_zeroSet
    (P : Polynomial (MvPolynomial ι k)) :
    (AdjoinRoot P →ₐ[k] F) ≃
      {xy : (ι → F) × F //
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) xy.1) xy.2 P = 0} where
  toFun φ := ⟨((fun i => φ (AdjoinRoot.of P (MvPolynomial.X i))),
    φ (AdjoinRoot.root P)), hypersurface_hom_relation P φ⟩
  invFun xy := AdjoinRoot.liftAlgHom P (MvPolynomial.aeval xy.1.1) xy.1.2 xy.2
  left_inv φ := by
    apply AdjoinRoot.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro i
      change Polynomial.eval₂
        (MvPolynomial.aeval (fun j => φ (AdjoinRoot.of P (MvPolynomial.X j)))).toRingHom
        (φ (AdjoinRoot.root P)) (C (MvPolynomial.X i)) =
          φ (AdjoinRoot.of P (MvPolynomial.X i))
      simp
    · change Polynomial.eval₂
        (MvPolynomial.aeval (fun j => φ (AdjoinRoot.of P (MvPolynomial.X j)))).toRingHom
        (φ (AdjoinRoot.root P)) X = φ (AdjoinRoot.root P)
      rw [Polynomial.eval₂_X]
  right_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change Polynomial.eval₂ (MvPolynomial.aeval xy.1.1).toRingHom
        xy.1.2 (C (MvPolynomial.X i)) = xy.1.1 i
      simp
    · change Polynomial.eval₂ (MvPolynomial.aeval xy.1.1).toRingHom xy.1.2 X = xy.1.2
      rw [Polynomial.eval₂_X]

/-- The coordinate count used by the line-incidence estimate is exactly the
field-valued algebra-hom count of the affine hypersurface. -/
theorem card_hypersurface_hom_eq_zeroSet
    (P : Polynomial (MvPolynomial ι k)) :
    Nat.card (AdjoinRoot P →ₐ[k] F) =
      Nat.card {xy : (ι → F) × F //
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) xy.1) xy.2 P = 0} :=
  Nat.card_congr (hypersurface_hom_equiv_zeroSet P)

/-- The same equality in the literal quotient notation used by the primitive
principal-open chart. -/
theorem card_hypersurface_quotient_hom_eq_zeroSet
    (P : Polynomial (MvPolynomial ι k)) :
    Nat.card ((Polynomial (MvPolynomial ι k) ⧸ Ideal.span {P}) →ₐ[k] F) =
      Nat.card {xy : (ι → F) × F //
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) xy.1) xy.2 P = 0} :=
  card_hypersurface_hom_eq_zeroSet P

end ProfiniteDomain.PointBounds



namespace ProfiniteDomain.PointBounds

open Polynomial

/-- Actual points on the coefficient fiber are exactly points of the original algebra
over the selected coefficient map into the residue extension. -/
noncomputable def coefficient_fiber_points_equiv
    (O A F : Type*) [CommRing O] [CommRing A] [CommRing F] [Algebra O A]
    (p : Ideal O) [Algebra (O ⧸ p) F] [Algebra O F] [IsScalarTower O (O ⧸ p) F] :
    ((A ⧸ p.map (algebraMap O A)) →ₐ[O ⧸ p] F) ≃ (A →ₐ[O] F) := by
  let I := p.map (algebraMap O A)
  let restrict (g : (A ⧸ I) →ₐ[O ⧸ p] F) := (g.restrictScalars O).comp (Ideal.Quotient.mkₐ O I)
  have kills (f : A →ₐ[O] F) : I ≤ RingHom.ker f.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change f (algebraMap O A x) = 0
    rw [f.commutes, IsScalarTower.algebraMap_apply O (O ⧸ p) F]
    change algebraMap (O ⧸ p) F (Ideal.Quotient.mk p x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  let lift (f : A →ₐ[O] F) : (A ⧸ I) →ₐ[O ⧸ p] F :=
    { (Ideal.Quotient.liftₐ I f (kills f)).toRingHom with
      commutes' := fun x => by
        obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
        change f (algebraMap O A r) = algebraMap (O ⧸ p) F (Ideal.Quotient.mk p r)
        rw [f.commutes, IsScalarTower.algebraMap_apply O (O ⧸ p) F] <;> rfl }
  exact { toFun := restrict, invFun := lift,
          left_inv := fun g => AlgHom.ext fun x => by
            obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
            rfl,
          right_inv := fun _ => AlgHom.ext fun _ => rfl }

/-- A coefficient specialization of a monic model has precisely the same points as
the integral model over that coefficient map. Monicity is not needed for this identity. -/
theorem monic_model_specialization_points (O F : Type*) [CommRing O] [Field F]
    [Algebra O F] {ι : Type*} (P : Polynomial (MvPolynomial ι O)) :
    Nat.card ((Polynomial (MvPolynomial ι O) ⧸ Ideal.span {P}) →ₐ[O] F) =
      Nat.card ((Polynomial (MvPolynomial ι F) ⧸ Ideal.span {P.map (MvPolynomial.map (algebraMap O F))}) →ₐ[F] F) := by
  rw [card_hypersurface_quotient_hom_eq_zeroSet, card_hypersurface_quotient_hom_eq_zeroSet]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro v
  rw [Polynomial.eval₂_map]
  have e : (MvPolynomial.eval₂Hom (algebraMap F F) v.1).comp (MvPolynomial.map (algebraMap O F)) =
      MvPolynomial.eval₂Hom (algebraMap O F) v.1 := by
    apply RingHom.ext
    intro f
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_map_hom]
    rfl
  rw [e]

end ProfiniteDomain.PointBounds


namespace ProfiniteDomain.PointBounds

open Polynomial

/-- A monic equation gives a point bound in every characteristic, even on
exceptional fibers where geometric irreducibility can fail. -/
theorem monic_model_points_le (O F : Type*) [CommRing O] [Field F] [Finite F]
    [Algebra O F] (d : ℕ) (P : Polynomial (MvPolynomial (Fin d) O)) (hP : P.Monic) :
    Nat.card ((Polynomial (MvPolynomial (Fin d) O) ⧸ Ideal.span {P}) →ₐ[O] F) ≤
      P.natDegree * Nat.card F ^ d := by
  classical
  letI := Fintype.ofFinite F
  let ev (x : Fin d → F) := MvPolynomial.eval₂Hom (algebraMap O F) x
  let h (x : Fin d → F) := P.map (ev x)
  let T : Finset ((Fin d → F) × F) := Finset.univ.filter fun v => P.eval₂ (ev v.1) v.2 = 0
  have hsub : T ⊆ Finset.univ.biUnion (fun x : Fin d → F => {x} ×ˢ (h x).roots.toFinset) := by
    intro v hv
    apply Finset.mem_biUnion.mpr
    refine ⟨v.1, Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, ?_⟩⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (hP.map (ev v.1)).ne_zero).mpr
    change (P.map (ev v.1)).eval v.2 = 0
    simpa only [Polynomial.eval_map] using (Finset.mem_filter.mp hv).2
  have bound : T.card ≤ (Finset.univ : Finset (Fin d → F)).card * P.natDegree := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    rw [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro x _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  rw [card_hypersurface_quotient_hom_eq_zeroSet, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card, mul_comm] using bound

end ProfiniteDomain.PointBounds



namespace ProfiniteDomain.PointBounds


/-- A monic model over the integer localization of a number ring is of finite
type over the canonical integer algebra, including when presented by AdjoinRoot. -/
theorem number_ring_monic_adjoinRoot_int_finiteType (K : Type) [Field K] [NumberField K]
    (s : ℤ) (d : ℕ)
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : NumberField.RingOfIntegers K))))
    (hQ : Q.Monic) :
    @Algebra.FiniteType ℤ (AdjoinRoot Q) _ _ (Ring.toIntAlgebra _) := by
  let O := NumberField.RingOfIntegers K
  let L := Localization.Away (s : O)
  let V := MvPolynomial (Fin d) L
  let A := AdjoinRoot Q
  have hL : Algebra.FiniteType ℤ L := Algebra.FiniteType.trans (S := O) inferInstance inferInstance
  have hV : Algebra.FiniteType ℤ V := Algebra.FiniteType.trans (S := L) hL inferInstance
  letI : Module.Finite V A := hQ.finite_adjoinRoot
  have hA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (S := V) hV inferInstance
  have transfer {β γ : Algebra ℤ A} (h : @Algebra.FiniteType ℤ A _ _ β) :
      @Algebra.FiniteType ℤ A _ _ γ := (Subsingleton.elim β γ) ▸ h
  exact transfer hA

/-- The AdjoinRoot presentation and the literal principal ideal quotient have
the identical points over every coefficient ring mapping into the polynomial base. -/
def monic_model_quotient_points_equiv (O L F : Type*) [CommRing O] [CommRing L] [CommRing F]
    [Algebra O L] [Algebra O F] {ι : Type*} (Q : Polynomial (MvPolynomial ι L)) :
    (AdjoinRoot Q →ₐ[O] F) ≃ ((Polynomial (MvPolynomial ι L) ⧸ Ideal.span {Q}) →ₐ[O] F) := by
  first
  | exact Equiv.refl _
  | exact { toFun := fun f => { f.toRingHom with commutes' := f.commutes }
            invFun := fun f => { f.toRingHom with commutes' := f.commutes }
            left_inv := fun _ => AlgHom.ext fun _ => rfl
            right_inv := fun _ => AlgHom.ext fun _ => rfl }

/-- After extension of the coefficient map to a field, the count computed with
AdjoinRoot coincides with the count on the literal specialized hypersurface. -/
theorem adjoinRoot_specialization_points (L F : Type*) [CommRing L] [Field F] [Algebra L F]
    {ι : Type*} (Q : Polynomial (MvPolynomial ι L)) :
    Nat.card (AdjoinRoot Q →ₐ[L] F) = Nat.card ((Polynomial (MvPolynomial ι F) ⧸
      Ideal.span {Q.map (MvPolynomial.map (algebraMap L F))}) →ₐ[F] F) :=
  (Nat.card_congr (monic_model_quotient_points_equiv L L F Q)).trans
    (monic_model_specialization_points L F Q)

/-- All field-valued points obey the same monic degree bound in the
AdjoinRoot presentation. -/
theorem adjoinRoot_points_le (L F : Type*) [CommRing L] [Field F] [Finite F] [Algebra L F]
    (d : ℕ) (Q : Polynomial (MvPolynomial (Fin d) L)) (hQ : Q.Monic) :
    Nat.card (AdjoinRoot Q →ₐ[L] F) ≤ Q.natDegree * Nat.card F ^ d :=
  (Nat.card_congr (monic_model_quotient_points_equiv L L F Q)).le.trans
    (monic_model_points_le L F d Q hQ)

end ProfiniteDomain.PointBounds


namespace ProfiniteDomain.PointBounds


/-- A point commutes with all localized coefficients as soon as it commutes with
the old coefficients, by uniqueness of homomorphisms out of a localization. -/
noncomputable def localized_coefficient_hom_equiv
    (O L A F : Type*) [CommRing O] [CommRing L] [CommRing A] [CommRing F]
    [Algebra O L] [Algebra O A] [Algebra L A] [IsScalarTower O L A]
    [Algebra O F] [Algebra L F] [IsScalarTower O L F]
    (s : O) [IsLocalization.Away s L] : (A →ₐ[O] F) ≃ (A →ₐ[L] F) where
  toFun f := { f.toRingHom with
    commutes' := fun x => DFunLike.congr_fun
      ((IsLocalization.algHom_subsingleton (Submonoid.powers s)).elim
        (f.comp (IsScalarTower.toAlgHom O L A)) (IsScalarTower.toAlgHom O L F)) x }
  invFun f := f.restrictScalars O
  left_inv f := AlgHom.ext fun _ => rfl
  right_inv f := AlgHom.ext fun _ => rfl

/-- A prime dividing the coefficient denominator has no points on the model. -/
theorem no_points_of_localized_coefficient_zero
    (O L A F : Type*) [CommRing O] [CommRing L] [CommRing A] [Field F]
    [Algebra O L] [Algebra O A] [Algebra L A] [IsScalarTower O L A] [Algebra O F]
    (s : O) [IsLocalization.Away s L] (hs : algebraMap O F s = 0) : IsEmpty (A →ₐ[O] F) := by
  refine ⟨fun f => ?_⟩
  have hu := ((IsLocalization.Away.algebraMap_isUnit (S := L) s).map (algebraMap L A)).map f.toRingHom
  apply hu.ne_zero
  change f (algebraMap L A (algebraMap O L s)) = 0
  rw [← IsScalarTower.algebraMap_apply O L A, f.commutes, hs]

/-- The canonical coefficient algebra on a monic model, expressed over an
abstract coefficient ring so it can be instantiated without expanding a number ring. -/
noncomputable abbrev localized_monic_coefficient_algebra
    (O : Type*) [CommRing O] (s : O) {d : ℕ}
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away s))) :
    Algebra O (AdjoinRoot Q) := inferInstance

/-- The canonical algebra of localized coefficients on the same model. -/
noncomputable abbrev localized_monic_open_algebra
    (O : Type*) [CommRing O] (s : O) {d : ℕ}
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away s))) :
    Algebra (Localization.Away s) (AdjoinRoot Q) := inferInstance

/-- Both canonical coefficient actions commute through the specified localization. -/
theorem localized_monic_coefficient_tower
    (O : Type*) [CommRing O] (s : O) {d : ℕ}
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away s))) :
    IsScalarTower O (Localization.Away s) (AdjoinRoot Q) := inferInstance

/-- A monic model over an open of the base has degree-times-volume as upper
bound over every finite field on the original base, including excluded primes. -/
theorem monic_localized_model_points_le
    (O F : Type*) [CommRing O] [Field F] [Finite F] [Algebra O F] (s : O)
    (d : ℕ) (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away s))) (hQ : Q.Monic) :
    let L := Localization.Away s
    let A := AdjoinRoot Q
    Nat.card (A →ₐ[O] F) ≤ Q.natDegree * Nat.card F ^ d := by
  let L := Localization.Away s
  let A := AdjoinRoot Q
  by_cases h : algebraMap O F s = 0
  · letI := no_points_of_localized_coefficient_zero O L A F s h
    simp
  · let j : L →+* F := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr h)
    letI : Algebra L F := j.toAlgebra
    letI : IsScalarTower O L F := IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.Away.lift_eq s (isUnit_iff_ne_zero.mpr h) x).symm
    apply (Nat.card_congr (localized_coefficient_hom_equiv O L A F s)).le.trans
    exact monic_model_points_le L F d Q hQ

end ProfiniteDomain.PointBounds


namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain Filter Topology
open ArithmeticCoefficientFibers PointBounds


/-- A uniform geometric estimate over a number ring gives the arithmetic
leading mass, with the integral algebra and its actual coefficient maps. -/
theorem actual_model_mass_of_residue_estimate
    (K A : Type) [Field K] [NumberField K] [CommRing A] [Algebra (RingOfIntegers K) A]
    [Algebra.FiniteType ℤ A] (d M : ℕ) (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (upper : ∀ (F : Type) [Field F] [Finite F] [Algebra (RingOfIntegers K) F],
      Nat.card (A →ₐ[RingOfIntegers K] F) ≤ M * Nat.card F ^ d)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (RingOfIntegers K) F], (z : F) ≠ 0 →
      |(Nat.card (A →ₐ[RingOfIntegers K] F) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤
        C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  classical
  let O := RingOfIntegers K
  let e := NumberFieldClosedPointMass.heightOneEquivMaximal K
  have fin : {p : HeightOneSpectrum O | (z : O) ∈ p.asIdeal}.Finite :=
    Set.Finite.preimage e.injective.injOn
      (NumberFieldClosedPointMass.finite_closed_points_of_dimension_one O (z : O) (Int.cast_ne_zero.mpr hz))
  let bad := fin.toFinset
  apply actual_mass_order_one_finite_exceptions K A d M C hC bad
    (fun _ => M) (fun _ _ => le_rfl)
  · intro p F _ _ _
    let k := O ⧸ p.asIdeal
    letI : Algebra O F := ((algebraMap k F).comp (Ideal.Quotient.mk p.asIdeal)).toAlgebra
    letI : IsScalarTower O k F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (Nat.card_congr (coefficient_fiber_points_equiv O A F p.asIdeal)).le.trans
      (upper F)
  · intro p hp
    let k := O ⧸ p.asIdeal
    letI : p.asIdeal.IsMaximal := p.isMaximal
    letI := Ideal.Quotient.field p.asIdeal
    letI : Fintype k := Fintype.ofFinite _
    have hzF : (z : k) ≠ 0 := by
      intro hh
      apply hp
      apply fin.mem_toFinset.mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_intCast] using hh : Ideal.Quotient.mk p.asIdeal (z : O) = 0)
    have h := good k hzF
    have hc := Nat.card_congr (coefficient_fiber_points_equiv O A k p.asIdeal)
    change Nat.card (coefficientQuotientRing K A p →ₐ[k] k) = Nat.card (A →ₐ[O] k) at hc
    rw [hc]
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using h

set_option maxHeartbeats 2000000 in
/-- For a monic model over a rational integer open of a number ring, the
logarithmic arithmetic mass has leading coefficient one. -/
theorem localized_monic_model_mass_one
    (K : Type) [Field K] [NumberField K] (s : ℤ) (hs : s ≠ 0) (d : ℕ)
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : RingOfIntegers K)))) (hQ : Q.Monic)
    (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (Localization.Away (s : RingOfIntegers K)) F],
      (z : F) ≠ 0 → let Q' := Q.map (MvPolynomial.map (algebraMap (Localization.Away (s : RingOfIntegers K)) F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin d) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^d - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    let L := Localization.Away (s : RingOfIntegers K)
    let A := AdjoinRoot Q
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  let O := RingOfIntegers K
  let L := Localization.Away (s : O)
  let A := AdjoinRoot Q
  letI : Algebra O A := localized_monic_coefficient_algebra O (s : O) Q
  letI : Algebra L A := localized_monic_open_algebra O (s : O) Q
  letI : IsScalarTower O L A := localized_monic_coefficient_tower O (s : O) Q
  letI : Algebra.FiniteType ℤ L := Algebra.FiniteType.trans (R := ℤ) (S := O) (A := L) inferInstance inferInstance
  let V := MvPolynomial (Fin d) L
  letI : Module.Finite V A := hQ.finite_adjoinRoot
  have ftV : Algebra.FiniteType ℤ V := Algebra.FiniteType.trans (R := ℤ) (S := L) (A := V) inferInstance inferInstance
  have ftA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (R := ℤ) (S := V) (A := A) ftV inferInstance
  have rebase (β γ : Algebra ℤ A) (h : @Algebra.FiniteType ℤ A _ _ β) : @Algebra.FiniteType ℤ A _ _ γ := by
    cases Subsingleton.elim β γ
    exact h
  letI : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra _) := rebase _ _ ftA
  apply actual_model_mass_of_residue_estimate K A d Q.natDegree (s*z) (mul_ne_zero hs hz) C hC
  · intro F _ _ _
    exact monic_localized_model_points_le O F (s : O) d Q hQ
  · intro F _ _ _ hn
    have hsz : (s : F) * (z : F) ≠ 0 := by simpa only [Int.cast_mul] using hn
    have hu : IsUnit (algebraMap O F (s : O)) := by
      rw [map_intCast]; exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hsz)
    let j : L →+* F := IsLocalization.Away.lift (s : O) hu
    letI : Algebra L F := j.toAlgebra
    letI : IsScalarTower O L F := IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.Away.lift_eq (s : O) hu x).symm
    rw [Nat.card_congr (localized_coefficient_hom_equiv O L A F (s : O))]
    rw [adjoinRoot_specialization_points L F Q]
    exact good F (right_ne_zero_of_mul hsz)

end ProfiniteDomain.ArithmeticGlobalMass


namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField Filter Topology PointBounds


/-- Mass one persists on every nonempty integer open of the arithmetic model, using the same bounds on the remaining coefficient fibers. -/
theorem actual_model_integer_open_mass_of_residue_estimate
    (K A : Type) [Field K] [NumberField K] [CommRing A] [Algebra (RingOfIntegers K) A]
    [Algebra.FiniteType ℤ A] (d M : ℕ) (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (upper : ∀ (F : Type) [Field F] [Finite F] [Algebra (RingOfIntegers K) F],
      Nat.card (A →ₐ[RingOfIntegers K] F) ≤ M * Nat.card F ^ d)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (RingOfIntegers K) F], (z : F) ≠ 0 →
      |(Nat.card (A →ₐ[RingOfIntegers K] F) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤
        C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    ∀ w : ℤ, w ≠ 0 →
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum (Localization.Away (w : A)),
      pointWeight (Localization.Away (w : A)) d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  intro w hw
  let O := RingOfIntegers K
  let T := Localization.Away (w : A)
  have ftT : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans (R := ℤ) (S := A) (A := T) inferInstance inferInstance
  have rebase (β γ : Algebra ℤ T) (h : @Algebra.FiniteType ℤ T _ _ β) : @Algebra.FiniteType ℤ T _ _ γ := by
    cases Subsingleton.elim β γ
    exact h
  letI : @Algebra.FiniteType ℤ T _ _ (Ring.toIntAlgebra _) := rebase _ _ ftT
  have eq (F : Type) [Field F] [Algebra O F] (hne : (w : F) ≠ 0) :
      Nat.card (T →ₐ[O] F) = Nat.card (A →ₐ[O] F) := by
    let e := principalOpenPoints (k := O) (K := F) (w : A)
    let h (f : A →ₐ[O] F) : f (w : A) ≠ 0 := by simpa only [map_intCast] using hne
    exact Nat.card_congr (e.trans (Equiv.subtypeUnivEquiv h))
  apply actual_model_mass_of_residue_estimate K T d M (w*z) (mul_ne_zero hw hz) C hC
  · intro F _ _ _
    by_cases h : (w : F) = 0
    · let e := principalOpenPoints (k := O) (K := F) (w : A)
      haveI : IsEmpty (T →ₐ[O] F) := ⟨fun x => (e x).2 (by rw [map_intCast, h])⟩
      simp
    · rw [eq F h]
      exact upper F
  · intro F _ _ _ hn
    have h : (w : F) * (z : F) ≠ 0 := by simpa only [Int.cast_mul] using hn
    rw [eq F (left_ne_zero_of_mul h)]
    exact good F (right_ne_zero_of_mul h)

set_option maxHeartbeats 2000000 in
/-- For a monic model over a rational integer open of a number ring, the
logarithmic arithmetic mass has leading coefficient one. -/
theorem localized_monic_model_all_open_mass_one
    (K : Type) [Field K] [NumberField K] (s : ℤ) (hs : s ≠ 0) (d : ℕ)
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : RingOfIntegers K)))) (hQ : Q.Monic)
    (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (Localization.Away (s : RingOfIntegers K)) F],
      (z : F) ≠ 0 → let Q' := Q.map (MvPolynomial.map (algebraMap (Localization.Away (s : RingOfIntegers K)) F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin d) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^d - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    let L := Localization.Away (s : RingOfIntegers K)
    let A := AdjoinRoot Q
    ∀ w : ℤ, w ≠ 0 →
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum (Localization.Away (w : A)),
      pointWeight (Localization.Away (w : A)) d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  let O := RingOfIntegers K
  let L := Localization.Away (s : O)
  let A := AdjoinRoot Q
  letI : Algebra O A := localized_monic_coefficient_algebra O (s : O) Q
  letI : Algebra L A := localized_monic_open_algebra O (s : O) Q
  letI : IsScalarTower O L A := localized_monic_coefficient_tower O (s : O) Q
  letI : Algebra.FiniteType ℤ L := Algebra.FiniteType.trans (R := ℤ) (S := O) (A := L) inferInstance inferInstance
  let V := MvPolynomial (Fin d) L
  letI : Module.Finite V A := hQ.finite_adjoinRoot
  have ftV : Algebra.FiniteType ℤ V := Algebra.FiniteType.trans (R := ℤ) (S := L) (A := V) inferInstance inferInstance
  have ftA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (R := ℤ) (S := V) (A := A) ftV inferInstance
  have rebase (β γ : Algebra ℤ A) (h : @Algebra.FiniteType ℤ A _ _ β) : @Algebra.FiniteType ℤ A _ _ γ := by
    cases Subsingleton.elim β γ
    exact h
  letI : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra _) := rebase _ _ ftA
  apply actual_model_integer_open_mass_of_residue_estimate K A d Q.natDegree (s*z) (mul_ne_zero hs hz) C hC
  · intro F _ _ _
    exact monic_localized_model_points_le O F (s : O) d Q hQ
  · intro F _ _ _ hn
    have hsz : (s : F) * (z : F) ≠ 0 := by simpa only [Int.cast_mul] using hn
    have hu : IsUnit (algebraMap O F (s : O)) := by
      rw [map_intCast]; exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hsz)
    let j : L →+* F := IsLocalization.Away.lift (s : O) hu
    letI : Algebra L F := j.toAlgebra
    letI : IsScalarTower O L F := IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.Away.lift_eq (s : O) hu x).symm
    rw [Nat.card_congr (localized_coefficient_hom_equiv O L A F (s : O))]
    rw [adjoinRoot_specialization_points L F Q]
    exact good F (right_ne_zero_of_mul hsz)


end ProfiniteDomain.ArithmeticGlobalMass
end

theorem OMA.solution : OMA.R_mo_361229_R1_H3_R1_H1_R1.H2 := by
  intro K _ _ s hs k Q hQ z hz C hC hgood w hw
  have h := ProfiniteDomain.ArithmeticGlobalMass.localized_monic_model_all_open_mass_one K s hs (k+1) Q hQ z hz C hC hgood w hw
  apply h.congr
  intro t
  congr 1
  apply tsum_congr
  intro m
  unfold ProfiniteDomain.ArithmeticGlobalMass.pointWeight
  simp only [Nat.cast_add, Nat.cast_one]
