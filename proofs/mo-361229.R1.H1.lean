import OMAReductions.R_mo_361229_R1
namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R : Type} [CommRing R]

abbrev Stalk (m : MaximalSpectrum R) := Localization.AtPrime m.1
abbrev maximal (m : MaximalSpectrum R) := IsLocalRing.maximalIdeal (Stalk m)
abbrev Completed (m : MaximalSpectrum R) := AdicCompletion (maximal m) (Stalk m)

noncomputable def stageEquiv (m : MaximalSpectrum R) (n : ℕ) :
    (R ⧸ m.1 ^ n) ≃+* (Stalk m ⧸ maximal m ^ n) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdealPow m.1 (Stalk m) n).toRingEquiv

theorem stageEquiv_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b)
    (z : R ⧸ m.1 ^ b) :
    Ideal.Quotient.factorPow (maximal m) h (stageEquiv m b z) =
      stageEquiv m a (Ideal.Quotient.factorPow m.1 h z) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem eval_natural {A : Type*} [CommRing A] (I : Ideal A) {a b : ℕ} (h : a ≤ b)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I b x) =
      AdicCompletion.evalₐ I a x := by
  have hk (n : ℕ) : I^n • (⊤ : Ideal A) ≤ I^n := Ideal.mul_le_left
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (hk b),
      ← AdicCompletion.factor_eval_eq_evalₐ I x (hk a)]
  have hx := x.property h
  change Submodule.mapQ _ _ LinearMap.id _ (x.val b) = x.val a at hx
  change Ideal.Quotient.factorPow I h (Submodule.factor (hk b) (x.val b)) =
    Submodule.factor (hk a) (x.val a)
  rw [← hx]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val b)
  rw [← hr]
  rfl

noncomputable def stageValue (m : MaximalSpectrum R) (n : ℕ) (x : Completed m) : R ⧸ m.1 ^ n :=
  (stageEquiv m n).symm (AdicCompletion.evalₐ (maximal m) n x)

theorem stageValue_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b) (x : Completed m) :
    Ideal.Quotient.factorPow m.1 h (stageValue m b x) = stageValue m a x := by
  apply (stageEquiv m a).injective
  rw [← stageEquiv_natural m h]
  simpa [stageValue] using eval_natural (maximal m) h x

variable [IsNoetherianRing R] (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))

def powerIdeal (m : MaximalSpectrum R) (n : ℕ) : FinIdeal R :=
  letI := hres m
  ⟨m.1 ^ n, Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n⟩

def readFinite (I : FinIdeal R) : profCompl R →+* R ⧸ I.1 :=
  (Pi.evalRingHom (fun J : FinIdeal R => R ⧸ J.1) I).comp (profCompl R).subtype

noncomputable def localStage (m : MaximalSpectrum R) (n : ℕ) :
    profCompl R →+* (Stalk m ⧸ maximal m ^ n) :=
  (stageEquiv m n).toRingHom.comp (readFinite (powerIdeal hres m n))

theorem localStage_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b) :
    (Ideal.Quotient.factorPow (maximal m) h).comp (localStage hres m b) = localStage hres m a := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factorPow (maximal m) h (stageEquiv m b (x.val (powerIdeal hres m b))) =
    stageEquiv m a (x.val (powerIdeal hres m a))
  exact (stageEquiv_natural m h (x.val (powerIdeal hres m b))).trans
    (congrArg (stageEquiv m a) (x.property (powerIdeal hres m b) (powerIdeal hres m a)
      (Ideal.pow_le_pow_right h)))

noncomputable def toProduct : profCompl R →+* ∀ m : MaximalSpectrum R, Completed m :=
  RingHom.pi fun m => AdicCompletion.liftRingHom (maximal m)
    (localStage hres m) (fun h => localStage_natural hres m h)

theorem stageValue_toProduct (m : MaximalSpectrum R) (n : ℕ) (x : profCompl R) :
    stageValue m n (toProduct hres x m) = x.val (powerIdeal hres m n) := by
  change (stageEquiv m n).symm (AdicCompletion.evalₐ _ _ (AdicCompletion.liftRingHom (maximal m)
    (localStage hres m) (fun h => localStage_natural hres m h) x)) = _
  rw [AdicCompletion.evalₐ_liftRingHom]
  exact (stageEquiv m n).symm_apply_apply _

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- Every finite-index ideal contains an intersection of powers of maximal
ideals, indexed by the finite maximal spectrum of its quotient. -/
theorem finite_quotient_power_cover {R : Type} [CommRing R] (I : FinIdeal R) :
    ∃ (n : ℕ) (m : MaximalSpectrum (R ⧸ I.1) → MaximalSpectrum R),
      (⨅ j, (m j).1 ^ n) ≤ I.1 := by
  let Q := R ⧸ I.1
  let : Finite Q := I.prop
  let q : R →+* Q := Ideal.Quotient.mk I.1
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let m (j : MaximalSpectrum Q) : MaximalSpectrum R :=
    ⟨j.1.comap q, Ideal.comap_isMaximal_of_surjective q hq⟩
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := Q)
  refine ⟨n, m, ?_⟩
  intro x hx
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  have h : q x ∈ ⨅ j : MaximalSpectrum Q, j.1 ^ n := by
    apply Ideal.mem_iInf.mpr
    intro j
    have hj := Ideal.mem_map_of_mem q (Ideal.mem_iInf.mp hx j)
    change q x ∈ Ideal.map q ((j.1.comap q) ^ n) at hj
    rwa [Ideal.map_pow, Ideal.map_comap_of_surjective q hq] at hj
  rw [← IsArtinianRing.nilradical_pow_eq_iInf Q n, hn] at h
  exact h

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- Consistent prescriptions on any collection of finite quotient coordinates
extend to an element of the full profinite completion. Finite approximation
is provided by a single element of the original ring on each finite list. -/
theorem lift_of_finite_approximation {R T : Type} [CommRing R]
    (J : T → FinIdeal R) (v : (i : T) → R ⧸ (J i).1)
    (approx : ∀ s : Finset T, ∃ r : R, ∀ i ∈ s, Ideal.Quotient.mk (J i).1 r = v i) :
    ∃ x : profCompl R, ∀ i, x.val (J i) = v i := by
  classical
  choose a ha using approx
  let β : FinIdeal R ⊕ T → Type := Sum.elim (fun I => R ⧸ I.1) (fun _ => PUnit)
  have (i : FinIdeal R ⊕ T) : Finite (β i) := by
    cases i with
    | inl I => exact I.prop
    | inr t => exact inferInstanceAs (Finite PUnit)
  let g (s : Finset (FinIdeal R ⊕ T)) : (i : FinIdeal R ⊕ T) → β i
    | .inl I => Ideal.Quotient.mk I.1 (a s.toRight)
    | .inr _ => PUnit.unit
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  let x (I : FinIdeal R) : R ⧸ I.1 := χ (.inl I)
  have hx (I K : FinIdeal R) (hle : I.1 ≤ K.1) : Ideal.Quotient.factor hle (x I) = x K := by
    obtain ⟨t, _, ht⟩ := hχ {Sum.inl I, Sum.inl K}
    change Ideal.Quotient.factor hle (χ (.inl I)) = χ (.inl K)
    rw [ht _ (by simp), ht _ (by simp)]
    rfl
  refine ⟨⟨x, hx⟩, ?_⟩
  intro i
  obtain ⟨t, hst, ht⟩ := hχ {Sum.inl (J i), Sum.inr i}
  change χ (.inl (J i)) = v i
  rw [ht _ (by simp)]
  exact ha _ i (Finset.mem_toRight.mpr (hst (by simp)))

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

/-- Compatible residues at all powers of maximal ideals can be realized on
any finite list by one element of the ring. -/
theorem finite_power_approximation {R : Type} [CommRing R]
    (v : (m : MaximalSpectrum R) → (n : ℕ) → R ⧸ m.1 ^ n)
    (hv : ∀ (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b),
      Ideal.Quotient.factorPow m.1 h (v m b) = v m a)
    (s : Finset (MaximalSpectrum R × ℕ)) :
    ∃ r : R, ∀ p ∈ s, Ideal.Quotient.mk (p.1.1 ^ p.2) r = v p.1 p.2 := by
  classical
  let T := s.image Prod.fst
  let N := s.sup Prod.snd
  let J (m : T) : Ideal R := m.val.1 ^ N
  have hcop : Pairwise (fun i j : T => IsCoprime (J i) (J j)) := by
    intro i j hij
    exact (i.val.isCoprime_of_ne (Subtype.val_injective.ne hij)).pow
  obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective (I := J) hcop (fun m => v m.val N)
  refine ⟨r, ?_⟩
  intro p hp
  have hm : p.1 ∈ T := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hn : p.2 ≤ N := Finset.le_sup (f := Prod.snd) hp
  have htop : Ideal.Quotient.mk (p.1.1 ^ N) r = v p.1 N := hr ⟨p.1, hm⟩
  exact (congrArg (Ideal.Quotient.factorPow p.1.1 hn) htop).trans (hv _ hn)

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))

theorem toProduct_injective : Function.Injective (toProduct hres) := by
  classical
  intro x y h
  have hs (m : MaximalSpectrum R) (n : ℕ) :
      x.val (powerIdeal hres m n) = y.val (powerIdeal hres m n) := by
    change @Eq (R ⧸ m.1 ^ n) _ _
    exact (stageValue_toProduct hres m n x).symm.trans
      ((congrArg (stageValue m n) (congrFun h m)).trans (stageValue_toProduct hres m n y))
  apply Subtype.ext
  funext I
  let Q := R ⧸ I.1
  let : Finite Q := I.prop
  obtain ⟨n, m, hbelow⟩ := finite_quotient_power_cover I
  let F (j : MaximalSpectrum Q) : Ideal R := (m j).1 ^ n
  let : ∀ j : MaximalSpectrum Q, Finite (R ⧸ F j) := fun j => (powerIdeal hres (m j) n).prop
  let U : FinIdeal R := ⟨⨅ j, F j,
    Finite.of_injective (Ideal.quotientInfToPiQuotient F) (Ideal.quotientInfToPiQuotient_inj F)⟩
  have hU : x.val U = y.val U := by
    apply Ideal.quotientInfToPiQuotient_inj F
    funext j
    let J := powerIdeal hres (m j) n
    have hj : U.1 ≤ J.1 := iInf_le F j
    have hf (z : R ⧸ U.1) :
        Ideal.quotientInfToPiQuotient F z j = Ideal.Quotient.factor hj z := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl
    rw [hf, hf, x.property U J hj, y.property U J hj]
    exact hs (m j) n
  exact (x.property U I hbelow).symm.trans ((congrArg (Ideal.Quotient.factor hbelow) hU).trans
    (y.property U I hbelow))

theorem toProduct_surjective : Function.Surjective (toProduct hres) := by
  intro y
  let J (p : MaximalSpectrum R × ℕ) := powerIdeal hres p.1 p.2
  let v (p : MaximalSpectrum R × ℕ) : R ⧸ (J p).1 := stageValue p.1 p.2 (y p.1)
  have happ (s : Finset (MaximalSpectrum R × ℕ)) :
      ∃ r : R, ∀ p ∈ s, Ideal.Quotient.mk (J p).1 r = v p :=
    finite_power_approximation (fun m n => stageValue m n (y m))
      (fun m _ _ h => stageValue_natural m h (y m)) s
  obtain ⟨x, hx⟩ := lift_of_finite_approximation J v happ
  refine ⟨x, ?_⟩
  funext m
  apply AdicCompletion.ext_evalₐ
  intro n
  apply (stageEquiv m n).symm.injective
  change stageValue m n (toProduct hres x m) = stageValue m n (y m)
  rw [stageValue_toProduct]
  exact hx (m, n)

/-- Canonical decomposition of the exact finite-quotient profinite completion
of a Noetherian commutative ring with finite closed residue fields. -/
noncomputable def profiniteEquivCompletedStalks :
    profCompl R ≃+* ∀ m : MaximalSpectrum R, Completed m :=
  RingEquiv.ofBijective (toProduct hres) ⟨toProduct_injective hres, toProduct_surjective hres⟩


end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

variable {R : Type} [CommRing R] [IsNoetherianRing R]

/-- Localization at a maximal ideal followed by completion keeps the closed
point's residue field. -/
noncomputable def closedResidueEquiv (m : MaximalSpectrum R) :
    (R ⧸ m.1) ≃+* IsLocalRing.ResidueField (Completed m) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal m.1 (Stalk m)).trans
    (RingEquiv.ofBijective (IsLocalRing.ResidueField.map (algebraMap (Stalk m) (Completed m)))
      (AdicCompletion.residueField_map_bijective (Stalk m)))


end ProfiniteDomain.Decomposition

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

/-!
# Reading local factors from an abstract product-ring isomorphism

This verifies the local-factor step of the w02 proof for MO 361229. The index
types of the two products can be infinite or empty.
-/


namespace ProfiniteDomain.LocalFactors

/-- An atom among the nonzero idempotents, ordered by multiplication. -/
def Primitive {A : Type*} [CommRing A] (e : A) : Prop :=
  e ≠ 0 ∧ IsIdempotentElem e ∧
    ∀ f : A, IsIdempotentElem f → e * f = f → f = 0 ∨ f = e

theorem local_idempotent_zero_or_one {A : Type*} [CommRing A] [IsLocalRing A]
    {e : A} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit h).mp he)
  · left
    have hc := (IsIdempotentElem.iff_eq_one_of_isUnit h).mp he.one_sub
    simpa using hc

variable {ι κ : Type*}
variable (R : ι → Type*) (S : κ → Type*)
variable [∀ i, CommRing (R i)] [∀ j, CommRing (S j)]

/-- The idempotent of a single coordinate. -/
noncomputable def coordinate (i : ι) : ∀ k, R k := by
  classical exact Pi.single i 1

@[simp] theorem coordinate_same (i : ι) : coordinate R i i = 1 := by
  classical simp [coordinate]

theorem coordinate_other {i k : ι} (h : k ≠ i) : coordinate R i k = 0 := by
  classical simp [coordinate, h]

theorem coordinate_idempotent (i : ι) : IsIdempotentElem (coordinate R i) := by
  classical
  change Pi.single i (1 : R i) * Pi.single i 1 = Pi.single i 1
  rw [← Pi.single_mul, one_mul]

variable [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)]

theorem coordinate_nonzero (i : ι) : coordinate R i ≠ 0 := by
  intro h
  simpa using congrFun h i

theorem coordinate_primitive (i : ι) : Primitive (coordinate R i) := by
  classical
  refine ⟨coordinate_nonzero R i, coordinate_idempotent R i, ?_⟩
  intro f hf h
  have hsingle : Pi.single i (f i) = f := by
    simpa [coordinate] using ((Pi.single_mul_left (f := f) (i := i) (1 : R i)).trans h)
  have hi : IsIdempotentElem (f i) := congrFun hf.eq i
  rcases local_idempotent_zero_or_one hi with hz | ho
  · exact Or.inl (by simpa [hz] using hsingle.symm)
  · exact Or.inr (by simpa [ho, coordinate] using hsingle.symm)

theorem primitive_iff_coordinate (e : ∀ i, R i) :
    Primitive e ↔ ∃ i, e = coordinate R i := by
  classical
  constructor
  · rintro ⟨hne, he, hmin⟩
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    have hoi : e i = 1 :=
      (local_idempotent_zero_or_one (show IsIdempotentElem (e i) from congrFun he.eq i)).resolve_left hi
    have hfix : e * coordinate R i = coordinate R i := by
      simpa [coordinate, hoi] using (Pi.single_mul_right (f := e) (i := i) (1 : R i)).symm
    exact ⟨i, ((hmin _ (coordinate_idempotent R i) hfix).resolve_left (coordinate_nonzero R i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact coordinate_primitive R i

theorem coordinate_injective : Function.Injective (coordinate R) := by
  intro i j h
  by_contra hne
  have h' := congrFun h i
  rw [coordinate_same, coordinate_other R hne] at h'
  exact one_ne_zero h'

/-- All primitive idempotents in the product, indexed without repetition. -/
noncomputable def coordinateEquiv : ι ≃ {e : ∀ i, R i // Primitive e} :=
  Equiv.ofBijective (fun i => ⟨coordinate R i, coordinate_primitive R i⟩)
    ⟨fun _ _ h => coordinate_injective R (congrArg Subtype.val h), by
      intro e
      obtain ⟨i, hi⟩ := (primitive_iff_coordinate R e.val).mp e.property
      exact ⟨i, Subtype.ext hi.symm⟩⟩

section Transport

variable {A B : Type*} [CommRing A] [CommRing B]

theorem Primitive.map (f : A ≃+* B) {e : A} (h : Primitive e) : Primitive (f e) := by
  refine ⟨fun hz => h.1 (f.injective (by simpa using hz)), ?_, ?_⟩
  · change f e * f e = f e
    rw [← map_mul, h.2.1.eq]
  · intro a ha hef
    have hpre : IsIdempotentElem (f.symm a) := by
      change f.symm a * f.symm a = f.symm a
      rw [← map_mul, ha.eq]
    have hfix : e * f.symm a = f.symm a := by
      apply f.injective
      simpa using hef
    rcases h.2.2 _ hpre hfix with hz | he
    · exact Or.inl (by simpa using congrArg f hz)
    · exact Or.inr (by simpa using congrArg f he)

/-- An abstract ring isomorphism carries primitive idempotents bijectively. -/
def primitiveEquiv (f : A ≃+* B) : {e : A // Primitive e} ≃ {e : B // Primitive e} where
  toFun e := ⟨f e.val, e.property.map f⟩
  invFun e := ⟨f.symm e.val, e.property.map f.symm⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)

end Transport

variable (φ : (∀ i, R i) ≃+* (∀ j, S j))

/-- The induced bijection of the indices of the two products. -/
noncomputable def indexEquiv : ι ≃ κ :=
  (coordinateEquiv R).trans ((primitiveEquiv φ).trans (coordinateEquiv S).symm)

theorem map_coordinate (i : ι) :
    φ (coordinate R i) = coordinate S (indexEquiv R S φ i) :=
  congrArg Subtype.val ((coordinateEquiv S).apply_symm_apply
    (primitiveEquiv φ (coordinateEquiv R i))).symm

section Factor

omit [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)] in
open Classical in
theorem eval_single {i : ι} {j : κ}
    (h : φ (coordinate R i) = coordinate S j) (x : ∀ i, R i) :
    φ (Pi.single i (x i)) j = φ x j := by
  have heq : Pi.single i (x i) = coordinate R i * x := by
    simpa [coordinate] using (Pi.single_mul_left (f := x) (i := i) (1 : R i))
  simp [heq, map_mul, h]

/-- The isomorphism on factors cut out by a corresponding pair of idempotents. -/
noncomputable def factorEquivOfCoordinate {i : ι} {j : κ}
    (h : φ (coordinate R i) = coordinate S j) : R i ≃+* S j := by
  classical
  have hh : φ.symm (coordinate S j) = coordinate R i := by rw [← h, φ.symm_apply_apply]
  refine
    { toFun := fun a => φ (Pi.single i a) j
      invFun := fun b => φ.symm (Pi.single j b) i
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      map_add' := ?_ }
  · intro a
    simpa using eval_single S R φ.symm hh (φ (Pi.single i a))
  · intro b
    simpa using eval_single R S φ h (φ.symm (Pi.single j b))
  · intro a b
    simp [Pi.single_mul, map_mul]
  · intro a b
    simp [Pi.single_add, map_add]

/-- An abstract isomorphism between products of commutative local rings
restricts to a ring isomorphism on each corresponding pair of factors. -/
noncomputable def factorEquiv (i : ι) : R i ≃+* S (indexEquiv R S φ i) :=
  factorEquivOfCoordinate R S φ (map_coordinate R S φ i)

/-- Evaluation at the matched coordinate intertwines the original isomorphism
with the recovered factor isomorphism. -/
theorem factorEquiv_eval (i : ι) (x : ∀ i, R i) :
    factorEquiv R S φ i (x i) = φ x (indexEquiv R S φ i) := by
  classical
  exact eval_single R S φ (map_coordinate R S φ i) x

include φ in
/-- Reconstruct the indices and ring isomorphisms at once. -/
theorem exists_factor_equivs :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (R i ≃+* S (σ i)) :=
  ⟨indexEquiv R S φ, fun i => ⟨factorEquiv R S φ i⟩⟩

end Factor

end ProfiniteDomain.LocalFactors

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

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [hNR : IsNoetherianRing R] [hNS : IsNoetherianRing S]
variable (hR : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))
variable (hS : ∀ m : MaximalSpectrum S, Finite (S ⧸ m.1))

include hR hS hNR hNS

/-- An abstract isomorphism of profinite completions matches closed points, identifying
the complete local ring and the original residue field at each pair of points. -/
theorem exists_closedPointMatching_of_finiteResidues (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S, ∀ m,
      Nonempty (Completed m ≃+* Completed (σ m)) ∧
      Nonempty ((R ⧸ m.1) ≃+* (S ⧸ (σ m).1)) := by
  let f := ((profiniteEquivCompletedStalks hR).symm.trans e).trans (profiniteEquivCompletedStalks hS)
  let σ := LocalFactors.indexEquiv (Completed (R := R)) (Completed (R := S)) f
  refine ⟨σ, fun m => ?_⟩
  let g : Completed m ≃+* Completed (σ m) :=
    LocalFactors.factorEquiv (Completed (R := R)) (Completed (R := S)) f m
  exact ⟨⟨g⟩, ⟨((closedResidueEquiv m).trans
    (IsLocalRing.ResidueField.mapEquiv g)).trans (closedResidueEquiv (σ m)).symm⟩⟩

/-- Abstractly isomorphic completions give the same closed-point counts at
every residue-field cardinality (the coefficients determining the Euler factors). -/
theorem closedPointsOfNorm_equiv_of_finiteResidues (e : profCompl R ≃+* profCompl S) (q : ℕ) :
    Nonempty ({m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q} ≃
      {n : MaximalSpectrum S // Nat.card (S ⧸ n.1) = q}) := by
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching_of_finiteResidues hR hS e
  have hcard (m : MaximalSpectrum R) : Nat.card (R ⧸ m.1) = Nat.card (S ⧸ (σ m).1) := by
    obtain ⟨g⟩ := (hσ m).2
    exact Nat.card_congr g.toEquiv
  exact ⟨σ.subtypeEquiv (fun m => by rw [hcard])⟩


end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- The registered profinite completion of a finite-type integer algebra is the product
of its completed local rings at its closed points. -/
noncomputable def finiteTypeProfiniteEquiv (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] :
    profCompl R ≃+* ∀ m : MaximalSpectrum R, Completed m := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  exact profiniteEquivCompletedStalks (Arithmetic.finite_closed_residue R)


end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- An abstract isomorphism of profinite completions matches closed points, identifying
the complete local ring and the original residue field at each pair of points. -/
theorem exists_closedPointMatching (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S, ∀ m,
      Nonempty (Completed m ≃+* Completed (σ m)) ∧
      Nonempty ((R ⧸ m.1) ≃+* (S ⧸ (σ m).1)) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  exact exists_closedPointMatching_of_finiteResidues (Arithmetic.finite_closed_residue R)
    (Arithmetic.finite_closed_residue S) e

/-- Abstractly isomorphic completions give the same closed-point counts at
every residue-field cardinality (the coefficients determining the Euler factors). -/
theorem closedPointsOfNorm_equiv (e : profCompl R ≃+* profCompl S) (q : ℕ) :
    Nonempty ({m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q} ≃
      {n : MaximalSpectrum S // Nat.card (S ⧸ n.1) = q}) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  exact closedPointsOfNorm_equiv_of_finiteResidues (Arithmetic.finite_closed_residue R)
    (Arithmetic.finite_closed_residue S) e q

/-- The finite coefficient of every Euler factor agrees for the two rings. -/
theorem closedPointCount_eq (e : profCompl R ≃+* profCompl S) (q : ℕ) :
    (Finite {m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q}) ∧
    (Finite {m : MaximalSpectrum S // Nat.card (S ⧸ m.1) = q}) ∧
    Nat.card {m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q} =
      Nat.card {m : MaximalSpectrum S // Nat.card (S ⧸ m.1) = q} := by
  obtain ⟨g⟩ := closedPointsOfNorm_equiv e q
  exact ⟨finite_closedPointsOfNorm R (Arithmetic.finite_closed_residue R) q,
    finite_closedPointsOfNorm S (Arithmetic.finite_closed_residue S) q, Nat.card_congr g⟩


end ProfiniteDomain.Decomposition



namespace ProfiniteDomainResearch

open OMA.S_mo_361229

def toCompletion (R : Type) [CommRing R] : R →+* profCompl R where
  toFun r := ⟨fun I => Ideal.Quotient.mk I.1 r, by
    intro I J h
    exact Ideal.Quotient.factor_mk h r⟩
  map_one' := by rfl
  map_mul' _ _ := by rfl
  map_zero' := by rfl
  map_add' _ _ := by rfl

/-- Projection to an actual finite quotient from the registered inverse limit. -/
def projection (R : Type) [CommRing R] (I : FinIdeal R) : profCompl R →+* R ⧸ I.1 where
  toFun f := f.1 I
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem toCompletion_injective_of_finite_residues (R : Type) [CommRing R] [IsNoetherianRing R]
    (residue : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1)) :
    Function.Injective (toCompletion R) := by
  intro x y hxy
  apply MaximalSpectrum.toPiLocalization_injective R
  funext m
  let A := Localization.AtPrime m.1
  let M := IsLocalRing.maximalIdeal A
  change algebraMap R A x = algebraMap R A y
  apply AdicCompletion.of_injective M A
  apply AdicCompletion.ext_evalₐ
  intro n
  simp only [AdicCompletion.evalₐ_of]
  let : Finite (R ⧸ m.1) := residue m
  let J : FinIdeal R := ⟨m.1 ^ n, Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n⟩
  have hJ : Ideal.Quotient.mk (m.1 ^ n) x = Ideal.Quotient.mk (m.1 ^ n) y :=
    congrArg (projection R J) hxy
  simpa only [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk] using
    congrArg (IsLocalization.AtPrime.equivQuotMaximalIdealPow m.1 A n) hJ

/-- Finite-type integer algebras embed into their registered profinite completions. -/
theorem toCompletion_injective_of_finiteType (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] :
    Function.Injective (toCompletion R) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  exact toCompletion_injective_of_finite_residues R (ProfiniteDomain.Arithmetic.finite_closed_residue R)


end ProfiniteDomainResearch




namespace ProfiniteDomain.GenericSmoothOpen

/-- For a characteristic-zero affine integral arithmetic scheme, its function field
is formally smooth even as an integer algebra. This uses the perfect base field of
rationals and the localization from the integers to the rationals. -/
theorem fraction_formallySmooth_int (R : Type) [CommRing R] [IsDomain R]
    [CharZero R] [Algebra.FiniteType ℤ R] : Algebra.FormallySmooth ℤ (FractionRing R) := by
  let : Algebra.EssFiniteType R (FractionRing R) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors R)
  let : Algebra.EssFiniteType ℤ (FractionRing R) :=
    Algebra.EssFiniteType.comp ℤ R _
  letI := IsScalarTower.of_algebraMap_eq' (show algebraMap ℤ (FractionRing R) =
      (algebraMap ℚ (FractionRing R)).comp (algebraMap ℤ ℚ) from Subsingleton.elim _ _)
  let : Algebra.EssFiniteType ℚ (FractionRing R) :=
    Algebra.EssFiniteType.of_comp ℤ ℚ _
  let : Algebra.FormallySmooth ℤ ℚ :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors ℤ)
  exact Algebra.FormallySmooth.comp ℤ ℚ _

/-- There is a nonempty principal open that is smooth over the integers. No
geometric-reducedness spreading theorem is assumed in obtaining this open. -/
theorem exists_nonzero_smooth_open (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] : ∃ f : R, f ≠ 0 ∧ Algebra.Smooth ℤ (Localization.Away f) := by
  let : Algebra.FormallySmooth ℤ (FractionRing R) := fraction_formallySmooth_int R
  let : IsFractionRing R (Localization.AtPrime (⊥ : Ideal R)) := by
    change IsLocalization (nonZeroDivisors R) _
    rw [← Ideal.primeCompl_bot]
    infer_instance
  let : Algebra.IsSmoothAt ℤ (⊥ : Ideal R) := Algebra.FormallySmooth.of_equiv
    ((FractionRing.algEquiv R (Localization.AtPrime (⊥ : Ideal R))).restrictScalars ℤ)
  let : Algebra.FinitePresentation ℤ R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f,hf,s⟩ := Algebra.IsSmoothAt.exists_notMem_smooth ℤ (⊥ : Ideal R)
  exact ⟨f,fun h => hf (h ▸ (⊥ : Ideal R).zero_mem),s⟩

end ProfiniteDomain.GenericSmoothOpen


namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

variable (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]

/-- The map from a finite-type integer algebra to its closed-point completions is faithful. -/
noncomputable def stalkMap : R →+* ∀ m : MaximalSpectrum R, Completed m :=
  RingHom.pi fun m ↦ (algebraMap (Stalk m) (Completed m)).comp (algebraMap R (Stalk m))

theorem stalkMap_injective : Function.Injective (stalkMap R) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  intro x y h
  apply MaximalSpectrum.toPiLocalization_injective R
  funext m
  apply AdicCompletion.of_injective (maximal m) (Stalk m)
  exact congrFun h m

/-- An embedding into the precise completion appearing in the registered statement. -/
noncomputable def faithfulCompletionMap : R →+* profCompl R :=
  (finiteTypeProfiniteEquiv R).symm.toRingHom.comp (stalkMap R)

theorem faithfulCompletionMap_injective : Function.Injective (faithfulCompletionMap R) :=
  (finiteTypeProfiniteEquiv R).symm.injective.comp (stalkMap_injective R)

variable {R} {S : Type} [CommRing S] [Algebra.FiniteType ℤ S]

/-- A finite-type completion remembers each equation between integer constants. -/
theorem intCast_eq_iff (e : profCompl R ≃+* profCompl S) (i j : ℤ) :
    (i : R) = j ↔ (i : S) = j := by
  constructor
  · intro h
    apply faithfulCompletionMap_injective S
    simpa only [map_intCast] using congrArg (fun x : R ↦ e (faithfulCompletionMap R x)) h
  · intro h
    apply faithfulCompletionMap_injective R
    simpa only [map_intCast] using congrArg (fun x : S ↦ e.symm (faithfulCompletionMap S x)) h

/-- A nonzero integer in a source domain acts regularly on each of its completed stalks,
by localization and flatness of Noetherian completion. -/
theorem completed_int_mul_injective [IsDomain R] (m : MaximalSpectrum R) (z : ℤ) (hz : (z : R) ≠ 0) :
    Function.Injective (fun x : Completed m ↦ (z : Completed m) * x) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have loc : Function.Injective (algebraMap R (Stalk m)) :=
    IsLocalization.injective (Stalk m) m.1.primeCompl_le_nonZeroDivisors
  have hn : (z : Stalk m) ≠ 0 := by
    intro h
    apply hz
    apply loc
    simpa only [map_intCast, map_zero] using h
  have reg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Completed m)
    (mem_nonZeroDivisors_of_ne_zero hn)
  intro x y h
  apply reg
  simpa only [Algebra.smul_def, map_intCast] using h

/-- In every characteristic, an integer that is nonzero in the first domain is a
non-zero-divisor in the second ring. No reducedness hypothesis on the latter is used. -/
theorem int_mul_injective_of_equiv [IsDomain R] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) (hz : (z : R) ≠ 0) : Function.Injective (fun x : S ↦ (z : S) * x) := by
  let f := (finiteTypeProfiniteEquiv R).toRingHom.comp
    (e.symm.toRingHom.comp (faithfulCompletionMap S))
  have hf : Function.Injective f :=
    (finiteTypeProfiniteEquiv R).injective.comp
      (e.symm.injective.comp (faithfulCompletionMap_injective S))
  intro x y h
  apply hf
  funext m
  apply completed_int_mul_injective m z hz
  let q := (Pi.evalRingHom (fun m : MaximalSpectrum R ↦ Completed m) m).comp f
  change (z : Completed m) * q x = (z : Completed m) * q y
  simpa only [map_mul, map_intCast] using congrArg q h

/-- In mixed characteristic, every nonzero rational integer acts injectively in the target. -/
theorem charZero_int_mul_injective [IsDomain R] [CharZero R]
    (e : profCompl R ≃+* profCompl S) (z : ℤ) (hz : z ≠ 0) :
    Function.Injective (fun x : S ↦ (z : S) * x) :=
  int_mul_injective_of_equiv e z (Int.cast_ne_zero.mpr hz)

end ProfiniteDomain.Reducedness


namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

/-- If a finite extension is injective, the contractions of extended powers of any ideal
are cofinal below that ideal. This is Artin–Rees applied to the embedded base ring. -/
theorem finite_injection_contracts_power {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] (f : A →+* B) (hfin : f.Finite) (hinj : Function.Injective f)
    (I : Ideal A) : ∃ n : ℕ, ((I ^ n).map f).comap f ≤ I := by
  letI := f.toAlgebra
  letI : Module.Finite A B := hfin
  let g : A →ₗ[A] B := Algebra.linearMap A B
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range g)
  refine ⟨k + 1, ?_⟩
  intro x hx
  have hx' : g x ∈ I ^ (k + 1) • (⊤ : Submodule A B) ⊓ LinearMap.range g := by
    refine ⟨?_, ⟨x, rfl⟩⟩
    rw [Ideal.smul_top_eq_map]
    exact hx
  rw [hk (k + 1) (by omega), show k + 1 - k = 1 by omega, pow_one] at hx'
  have hle : I • (I ^ k • (⊤ : Submodule A B) ⊓ LinearMap.range g) ≤ I • LinearMap.range g :=
    smul_mono_right _ inf_le_right
  have hmem : g x ∈ I • LinearMap.range g := hle hx'
  have hm : Submodule.map g (I • (⊤ : Submodule A A)) = I • LinearMap.range g := by
    rw [Submodule.map_smul'', Submodule.map_top]
  rw [← hm, Ideal.smul_eq_mul, Ideal.mul_top] at hmem
  obtain ⟨a, ha, heq⟩ := hmem
  exact hinj heq ▸ ha

/-- Frobenius is finite for any finite-type integer algebra of positive prime
characteristic. Reducedness is unnecessary for finiteness. -/
theorem finite_frobenius (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    (p : ℕ) [Fact p.Prime] [CharP R p] : (frobenius R p).Finite := by
  let f := frobenius R p
  apply RingHom.IsIntegral.to_finite
  · intro x
    letI := f.toAlgebra
    change IsIntegral R x
    apply IsIntegral.of_pow (n := p) (Fact.out : p.Prime).pos
    exact f.isIntegralElem_map
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ R)
    rw [show (frobenius R p).comp (algebraMap ℤ R) = algebraMap ℤ R by
      exact Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- A finite-index topology that separates one fixed power from zero has reduced
inverse limit. The finite quotients themselves may contain nilpotents. -/
theorem reduced_completion_of_power_detection (R : Type) [CommRing R] (p : ℕ) (hp : 1 < p)
    (detect : ∀ I : FinIdeal R, ∃ J : FinIdeal R, J.1 ≤ I.1 ∧
      ∀ x : R, x ^ p ∈ J.1 → x ∈ I.1) : IsReduced (profCompl R) := by
  apply Ideal.isRadical_bot_iff.mp
  apply (Ideal.isRadical_iff_pow_one_lt (I := (⊥ : Ideal (profCompl R))) p hp).mpr
  intro x hx
  change x ^ p = 0 at hx
  change x = 0
  apply Subtype.ext
  funext I
  obtain ⟨J, hJI, hj⟩ := detect I
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val J)
  have hpJ : (x.val J) ^ p = 0 := congrArg (fun y : profCompl R ↦ y.val J) hx
  have hav : a ^ p ∈ J.1 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, ha, hpJ]
  change x.val I = 0
  rw [← x.property J I hJI, ← ha]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hj a hav)

/-- Frobenius regularity, Artin–Rees, and finite-index ideal powers give power
detection at all cofinite ideals of a finite-type reduced ring in characteristic p. -/
theorem finite_ideal_frobenius_detection (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] (I : FinIdeal R) :
    ∃ J : FinIdeal R, J.1 ≤ I.1 ∧ ∀ x : R, x ^ p ∈ J.1 → x ∈ I.1 := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  letI : Finite (R ⧸ I.1) := I.2
  let f := frobenius R p
  have hi : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply IsReduced.eq_zero
    refine ⟨p, ?_⟩
    change f (x - y) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := finite_injection_contracts_power f (finite_frobenius R p) hi I.1
  have hr : I.1 ≤ ((I.1 ^ k).map f).radical := by
    intro a ha
    refine ⟨k * p, ?_⟩
    rw [pow_mul]
    exact Ideal.mem_map_of_mem f (Ideal.pow_mem_pow ha k)
  obtain ⟨u, hu⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  let J : FinIdeal R := ⟨I.1 ^ (u + 1), Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _⟩
  refine ⟨J, Ideal.pow_le_self (Nat.succ_ne_zero u), ?_⟩
  intro x hx
  apply hk
  exact hu ((Ideal.pow_le_pow_right (Nat.le_succ u) : I.1 ^ (u + 1) ≤ I.1 ^ u) hx)

theorem reduced_completion_of_charP (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] : IsReduced (profCompl R) :=
  reduced_completion_of_power_detection R p (Fact.out : p.Prime).one_lt
    (finite_ideal_frobenius_detection R p)

/-- Reducedness descends under the exact registered completion isomorphism in
positive characteristic, even if the first ring has several minimal primes. -/
theorem reduced_of_completion_equiv_charP {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsReduced R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (e : profCompl R ≃+* profCompl S) :
    IsReduced S := by
  letI : IsReduced (profCompl R) := reduced_completion_of_charP R p
  exact isReduced_of_injective (e.symm.toRingHom.comp (faithfulCompletionMap S))
    (e.symm.injective.comp (faithfulCompletionMap_injective S))

end ProfiniteDomain.Reducedness


namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

variable {A B : Type} [CommRing A] [CommRing B]

/-- Finitely many finite-index ideals have a common finite-index refinement. -/
theorem finite_ideal_refinement (s : Finset (FinIdeal A)) :
    ∃ K : FinIdeal A, ∀ I ∈ s, K.1 ≤ I.1 := by
  classical
  let F (i : s) : Ideal A := i.val.1
  let (i : s) : Finite (A ⧸ F i) := i.val.2
  let K : FinIdeal A := ⟨⨅ i, F i,
    Finite.of_injective (Ideal.quotientInfToPiQuotient F) (Ideal.quotientInfToPiQuotient_inj F)⟩
  exact ⟨K, fun I hI ↦ iInf_le F ⟨I, hI⟩⟩

/-- A single principal divisibility problem on a registered profinite completion can
be solved simultaneously whenever each finite coordinate admits a solution. -/
theorem dvd_of_dvd_all_coordinates (z : ℤ) (x : profCompl A)
    (localSol : ∀ I : FinIdeal A, (z : A ⧸ I.1) ∣ x.val I) : (z : profCompl A) ∣ x := by
  classical
  have approx (s : Finset (FinIdeal A)) : ∃ a : A, ∀ I ∈ s,
      (z : A ⧸ I.1) * Ideal.Quotient.mk I.1 a = x.val I := by
    obtain ⟨K, hk⟩ := finite_ideal_refinement s
    obtain ⟨v, hv⟩ := localSol K
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective v
    refine ⟨a, ?_⟩
    intro I hi
    have heq : Ideal.Quotient.mk K.1 ((z : A) * a) = x.val K := by
      simpa only [map_mul, map_intCast, ha] using hv.symm
    have h := (congrArg (Ideal.Quotient.factor (hk I hi)) heq).trans (x.property K I (hk I hi))
    change Ideal.Quotient.mk I.1 ((z : A) * a) = x.val I at h
    simpa only [map_mul, map_intCast] using h
  choose a ha using approx
  let β (I : FinIdeal A) := A ⧸ I.1
  let (I : FinIdeal A) : Finite (β I) := I.2
  let g (s : Finset (FinIdeal A)) (I : FinIdeal A) : β I := Ideal.Quotient.mk I.1 (a s)
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  have compat (I J : FinIdeal A) (hle : I.1 ≤ J.1) :
      Ideal.Quotient.factor hle (χ I) = χ J := by
    obtain ⟨t, _, ht⟩ := hχ {I, J}
    rw [ht I (by simp), ht J (by simp)]
    rfl
  refine ⟨⟨χ, compat⟩, ?_⟩
  apply Subtype.ext
  funext I
  change x.val I = (z : A ⧸ I.1) * χ I
  obtain ⟨t, hst, ht⟩ := hχ {I}
  rw [ht I (by simp)]
  exact (ha t I (hst (by simp))).symm

/-- Evaluation of a compatible family in any specified finite target ring. -/
def finiteTargetEval [Finite B] (f : A →+* B) : profCompl A →+* B :=
  f.kerLift.comp (readFinite ⟨RingHom.ker f, Finite.of_injective f.kerLift f.kerLift_injective⟩)

theorem finiteTargetEval_of_factor [Finite B] (J : FinIdeal A) (f : A →+* B)
    (g : (A ⧸ J.1) →+* B) (hg : g.comp (Ideal.Quotient.mk J.1) = f) (x : profCompl A) :
    finiteTargetEval f x = g (x.val J) := by
  let K : FinIdeal A := ⟨RingHom.ker f, Finite.of_injective f.kerLift f.kerLift_injective⟩
  have hjk : J.1 ≤ K.1 := by
    intro a ha
    change f a = 0
    rw [← hg, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  change f.kerLift (x.val K) = _
  rw [← x.property J K hjk]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val J)
  rw [← ha]
  change f a = g (Ideal.Quotient.mk J.1 a)
  exact (DFunLike.congr_fun hg a).symm

theorem finiteTargetEval_comp {C : Type} [CommRing C] [Finite B] [Finite C]
    (g : B →+* C) (f : A →+* B) (x : profCompl A) :
    finiteTargetEval (g.comp f) x = g (finiteTargetEval f x) := by
  let K : FinIdeal A := ⟨RingHom.ker f, Finite.of_injective f.kerLift f.kerLift_injective⟩
  apply finiteTargetEval_of_factor K (g.comp f) (g.comp f.kerLift)
  ext a
  rfl

/-- The map on the precise registered inverse limit induced by a ring homomorphism. -/
def mapCompletion (f : A →+* B) : profCompl A →+* profCompl B :=
  ((RingHom.pi fun J : FinIdeal B ↦
    letI : Finite (B ⧸ J.1) := J.2
    finiteTargetEval ((Ideal.Quotient.mk J.1).comp f))).codRestrict (profCompl B) (by
    intro x I J hIJ
    letI : Finite (B ⧸ I.1) := I.2
    letI : Finite (B ⧸ J.1) := J.2
    exact (finiteTargetEval_comp (Ideal.Quotient.factor hIJ) ((Ideal.Quotient.mk I.1).comp f) x).symm)

theorem finiteTargetEval_mapCompletion {C : Type} [CommRing C] [Finite C]
    (f : A →+* B) (g : B →+* C) (x : profCompl A) :
    finiteTargetEval g (mapCompletion f x) = finiteTargetEval (g.comp f) x := by
  let K : FinIdeal B := ⟨RingHom.ker g, Finite.of_injective g.kerLift g.kerLift_injective⟩
  letI : Finite (B ⧸ K.1) := K.2
  change g.kerLift (finiteTargetEval ((Ideal.Quotient.mk K.1).comp f) x) = _
  exact (finiteTargetEval_comp g.kerLift ((Ideal.Quotient.mk K.1).comp f) x).symm

theorem intCast_zero_in_completion (z : ℤ) (h : (z : A) = 0) :
    (z : profCompl A) = 0 := by
  apply Subtype.ext
  funext I
  change (z : A ⧸ I.1) = 0
  simpa only [map_intCast, map_zero] using congrArg (Ideal.Quotient.mk I.1) h

/-- For an integer-generated ideal, the kernel on registered completions is precisely
the ideal generated by the same integer in the completed ring. -/
theorem ker_mapCompletion_quotient_int (A : Type) [CommRing A] (z : ℤ) :
    RingHom.ker (mapCompletion (Ideal.Quotient.mk (Ideal.span {(z : A)}))) =
      Ideal.span {(z : profCompl A)} := by
  let q := Ideal.Quotient.mk (Ideal.span {(z : A)})
  apply le_antisymm
  · intro x hx
    apply Ideal.mem_span_singleton.mpr
    apply dvd_of_dvd_all_coordinates
    intro I
    letI : Finite (A ⧸ I.1) := I.2
    let H : Ideal (A ⧸ I.1) := Ideal.span {(z : A ⧸ I.1)}
    let b := Ideal.Quotient.mk H
    letI : Finite ((A ⧸ I.1) ⧸ H) := Finite.of_surjective b Ideal.Quotient.mk_surjective
    let u := b.comp (Ideal.Quotient.mk I.1)
    have hu : Ideal.span {(z : A)} ≤ RingHom.ker u := by
      apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      change b ((Ideal.Quotient.mk I.1) (z : A)) = 0
      rw [map_intCast]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    let t := Ideal.Quotient.lift (Ideal.span {(z : A)}) u (fun a ha ↦ hu ha)
    have hz : finiteTargetEval u x = 0 := by
      have eqf : t.comp q = u := by ext a; rfl
      rw [← eqf, ← finiteTargetEval_mapCompletion, show mapCompletion q x = 0 from hx, map_zero]
    have heval := finiteTargetEval_of_factor I u b rfl x
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (heval.symm.trans hz))
  · apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change (mapCompletion q) (z : profCompl A) = 0
    rw [map_intCast]
    apply intCast_zero_in_completion
    have hq : q (z : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    simpa only [map_intCast] using hq

/-- Reducedness of the completed finite-type special fiber implies reducedness
of the same fiber of the completion, without needing a comparison of local rings. -/
theorem reduced_completion_mod_int_of_reduced_fiber_completion (A : Type) [CommRing A]
    (z : ℤ) [IsReduced (profCompl (A ⧸ Ideal.span {(z : A)}))] :
    IsReduced ((profCompl A) ⧸ Ideal.span {(z : profCompl A)}) := by
  rw [← ker_mapCompletion_quotient_int A z]
  let f := mapCompletion (Ideal.Quotient.mk (Ideal.span {(z : A)}))
  exact isReduced_of_injective f.kerLift f.kerLift_injective

end ProfiniteDomain.Reducedness


namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomainResearch

theorem mapCompletion_diagonal {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    mapCompletion f (toCompletion A a) = toCompletion B (f a) := by
  apply Subtype.ext
  funext J
  rfl

/-- A finite-type algebra's diagonal embedding reflects divisibility by any integer. -/
theorem diagonal_dvd_int_iff (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (z : ℤ) (a : A) : (z : profCompl A) ∣ toCompletion A a ↔ (z : A) ∣ a := by
  let I := Ideal.span {(z : A)}
  let q := Ideal.Quotient.mk I
  constructor
  · intro h
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply @toCompletion_injective_of_finiteType (A ⧸ I) _
      (Algebra.FiniteType.of_surjective q.toIntAlgHom Ideal.Quotient.mk_surjective)
    change toCompletion (A ⧸ I) (q a) = toCompletion (A ⧸ I) 0
    rw [map_zero, ← mapCompletion_diagonal q]
    have hker : toCompletion A a ∈ RingHom.ker (mapCompletion q) := by
      rw [ker_mapCompletion_quotient_int]
      exact Ideal.mem_span_singleton.mpr h
    exact hker
  · rintro ⟨b, hb⟩
    refine ⟨toCompletion A b, ?_⟩
    rw [hb, map_mul, map_intCast]

/-- Reducedness of the principal quotient of the completion descends to the
corresponding principal quotient of the original finite-type integer algebra. -/
theorem reduced_mod_int_of_reduced_completion_mod_int (A : Type) [CommRing A]
    [Algebra.FiniteType ℤ A] (z : ℤ) [IsReduced ((profCompl A) ⧸ Ideal.span {(z : profCompl A)})] :
    IsReduced (A ⧸ Ideal.span {(z : A)}) := by
  let I := Ideal.span {(z : A)}
  let J := Ideal.span {(z : profCompl A)}
  let f := (Ideal.Quotient.mk J).comp (toCompletion A)
  have ker : RingHom.ker f = I := by
    ext a
    change Ideal.Quotient.mk J (toCompletion A a) = 0 ↔ a ∈ Ideal.span {(z : A)}
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact diagonal_dvd_int_iff A z a
  change IsReduced (A ⧸ I)
  rw [← ker]
  exact isReduced_of_injective f.kerLift f.kerLift_injective

/-- For every rational prime, reducedness of the special fiber of a finite-type
integer algebra passes through an abstract isomorphism of the registered completions. -/
theorem reduced_special_fiber_of_equiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S)
    (p : ℕ) [Fact p.Prime] [IsReduced (R ⧸ Ideal.span {(p : R)})] :
    IsReduced (S ⧸ Ideal.span {(p : S)}) := by
  let I := Ideal.span {(p : R)}
  let CR := profCompl R
  let CS := profCompl S
  let J := Ideal.span {(p : CR)}
  let K := Ideal.span {(p : CS)}
  have hp0 : (p : R ⧸ I) = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (p : R))
    simpa only [map_natCast] using h
  have hcompl : IsReduced (profCompl (R ⧸ I)) := by
    cases subsingleton_or_nontrivial (R ⧸ I) with
    | inl h =>
      letI : Subsingleton (R ⧸ I) := h
      constructor
      intro x _
      apply Subtype.ext
      funext J
      exact Subsingleton.elim _ _
    | inr h =>
      letI : Nontrivial (R ⧸ I) := h
      letI : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp0
      exact @reduced_completion_of_charP (R ⧸ I) _
        (Algebra.FiniteType.of_surjective (Ideal.Quotient.mk I).toIntAlgHom Ideal.Quotient.mk_surjective)
        inferInstance p inferInstance inferInstance
  have span_cast (T : Type) [CommRing T] :
      Ideal.span {((p : ℤ) : T)} = Ideal.span {(p : T)} :=
    congrArg (fun a : T ↦ Ideal.span {a}) (Int.cast_natCast p)
  letI : IsReduced (CR ⧸ J) := by
    have h : IsReduced (profCompl (R ⧸ Ideal.span {((p : ℤ) : R)})) :=
      (span_cast R).symm ▸ hcompl
    letI := h
    exact (congrArg (fun L : Ideal CR ↦ IsReduced (CR ⧸ L)) (span_cast CR)).mp
      (reduced_completion_mod_int_of_reduced_fiber_completion R (p : ℤ))
  let equiv : CR ⧸ J ≃+* CS ⧸ K :=
    Ideal.quotientEquiv J K e (by simp only [J, K, Ideal.map_span, Set.image_singleton, map_natCast])
  letI : IsReduced (CS ⧸ K) := isReduced_of_injective equiv.symm equiv.symm.injective
  have h : IsReduced ((profCompl S) ⧸ Ideal.span {((p : ℤ) : profCompl S)}) :=
    (span_cast CS).symm ▸ (inferInstance : IsReduced (CS ⧸ K))
  letI := h
  exact (congrArg (fun L : Ideal S ↦ IsReduced (S ⧸ L)) (span_cast S)).mp
    (reduced_mod_int_of_reduced_completion_mod_int S (p : ℤ))

end ProfiniteDomain.Reducedness


namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229

/-- When multiplication by p is regular and the p-fiber is reduced, every nilpotent
is p times another nilpotent. -/
theorem nilradical_le_integer_smul (A : Type) [CommRing A] (p : ℕ)
    (reg : Function.Injective (fun x : A ↦ (p : A) * x))
    [IsReduced (A ⧸ Ideal.span {(p : A)})] :
    nilradical A ≤ Ideal.span {(p : A)} • nilradical A := by
  intro x hx
  have hn := mem_nilradical.mp hx
  let q := Ideal.Quotient.mk (Ideal.span {(p : A)})
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hn.map q).eq_zero)
  have powreg (n : ℕ) : Function.Injective (fun a : A ↦ (p : A) ^ n * a) := by
    induction n with
    | zero => intro a b h; simpa only [pow_zero, one_mul] using h
    | succ n ih =>
      intro a b h
      exact ih (reg (by simpa only [pow_succ', mul_assoc] using h))
  obtain ⟨n, he⟩ := hn
  have hy0 : y ^ n = 0 := powreg n (by simpa only [hy, mul_pow, mul_zero] using he)
  rw [hy]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) (mem_nilradical.mpr ⟨n, hy0⟩)

/-- Over a finite-type integer algebra without additive integer torsion, a reduced
fiber at every prime outside one fixed integer suffices for reducedness of the ring.
The annihilator of the nilradical and Nakayama's determinant trick avoid any assertion
about formal fibers or the formal completion at an exceptional prime. -/
theorem reduced_of_good_special_fibers (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (reg : ∀ n : ℕ, n ≠ 0 → Function.Injective (fun x : A ↦ (n : A) * x))
    (d : ℕ) (hd : d ≠ 0)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ d → IsReduced (A ⧸ Ideal.span {(p : A)})) :
    IsReduced A := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  letI : IsJacobsonRing ℤ := ProfiniteDomain.Arithmetic.int_isJacobsonRing
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ)
  let N := nilradical A
  have jac : (d : A) ∈ N.annihilator.jacobson := by
    apply Ideal.mem_sInf.mpr
    rintro J ⟨hann, hmax⟩
    by_contra hbad
    let m : MaximalSpectrum A := ⟨J, hmax⟩
    letI := Ideal.Quotient.field m.1
    letI : Finite (A ⧸ m.1) := ProfiniteDomain.Arithmetic.finite_closed_residue A m
    let p := ringChar (A ⧸ m.1)
    have hp : p.Prime := CharP.prime_ringChar (A ⧸ m.1)
    have hpJ : (p : A) ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_natCast] using (CharP.cast_eq_zero (A ⧸ m.1) p)
    have hpd : ¬ p ∣ d := by
      rintro ⟨b, hb⟩
      apply hbad
      rw [hb, Nat.cast_mul]
      exact J.mul_mem_right _ hpJ
    letI : IsReduced (A ⧸ Ideal.span {(p : A)}) := good p hp hpd
    let I : Ideal A := Ideal.span {(p : A)}
    have hN : N ≤ I • N := nilradical_le_integer_smul A p (reg p hp.ne_zero)
    obtain ⟨r, hr, hmul⟩ :=
      Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I N (IsNoetherian.noetherian _) hN
    have hij : I ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpJ)
    have hrJ : r ∈ J := hij hr
    have ha : 1 - r ∈ N.annihilator := by
      apply Submodule.mem_annihilator.mpr
      intro x hx
      rw [sub_smul, one_smul, hmul x hx, sub_self]
    have h1 : (1 : A) ∈ J := by simpa only [sub_add_cancel] using J.add_mem (hann ha) hrJ
    exact hmax.ne_top ((Ideal.eq_top_iff_one J).mpr h1)
  rw [← Ideal.radical_eq_jacobson] at jac
  obtain ⟨k, hk⟩ := jac
  constructor
  intro x hx
  have h := Submodule.mem_annihilator.mp hk x (mem_nilradical.mpr hx)
  have hx0 : ((d ^ k : ℕ) : A) * x = 0 := by simpa only [Nat.cast_pow, smul_eq_mul] using h
  exact reg (d ^ k) (pow_ne_zero _ hd) (by simpa only [mul_zero] using hx0)

/-- Characteristic-zero reducedness descent is reduced to a good-fiber statement
on the source alone. Every subsequent descent step is expressed for the registered
profinite completion. -/
theorem reduced_of_source_good_fibers {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharZero R]
    (e : profCompl R ≃+* profCompl S) (d : ℕ) (hd : d ≠ 0)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ d → IsReduced (R ⧸ Ideal.span {(p : R)})) :
    IsReduced S := by
  refine reduced_of_good_special_fibers S ?_ d hd ?_
  · intro n hn
    simpa only [Int.cast_natCast] using
      (charZero_int_mul_injective e (n : ℤ) (Int.natCast_ne_zero.mpr hn))
  · intro p hp hpd
    letI : Fact p.Prime := ⟨hp⟩
    letI : IsReduced (R ⧸ Ideal.span {(p : R)}) := good p hp hpd
    exact reduced_special_fiber_of_equiv e p

end ProfiniteDomain.Reducedness


namespace ProfiniteDomain.Reducedness

/-- The ideal of elements killed by some nonzero rational integer. -/
def integerTorsion (A : Type*) [CommRing A] : Ideal A where
  carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ (n : A) * x = 0}
  zero_mem' := ⟨1, one_ne_zero, mul_zero _⟩
  add_mem' := by
    rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
    refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
    calc
      ((m * n : ℕ) : A) * (a + b) = (n : A) * ((m : A) * a) + (m : A) * ((n : A) * b) := by
        rw [Nat.cast_mul]
        ring
      _ = 0 := by rw [ha, hb, mul_zero, mul_zero, zero_add]
  smul_mem' := by
    rintro a b ⟨n, hn, hb⟩
    refine ⟨n, hn, ?_⟩
    change (n : A) * (a * b) = 0
    rw [mul_left_comm, hb, mul_zero]

/-- A Noetherian ring has bounded additive integer torsion, even when its
underlying abelian group is infinitely generated. -/
theorem integer_torsion_bounded (A : Type*) [CommRing A] [IsNoetherianRing A] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ integerTorsion A, (N : A) * x = 0 := by
  classical
  let T := integerTorsion A
  have finite_bound (s : Finset A) (h : ∀ x ∈ s, x ∈ T) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ s, (N : A) * x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | @insert a s hs ih =>
      obtain ⟨m, hm, ham⟩ := h a (Finset.mem_insert_self _ _)
      obtain ⟨n, hn, hall⟩ := ih (fun x hx ↦ h x (Finset.mem_insert_of_mem hx))
      refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [Nat.cast_mul, mul_comm (m : A) n, mul_assoc, ham, mul_zero]
      · rw [Nat.cast_mul, mul_assoc, hall x hx, mul_zero]
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian T
  have hmem : ∀ x ∈ s, x ∈ T := fun x hx ↦ hs ▸ Submodule.subset_span hx
  obtain ⟨N, hN, hn⟩ := finite_bound s hmem
  refine ⟨N, hN, ?_⟩
  intro x hx
  change x ∈ T at hx
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem a ha => exact hn a ha
  | zero => exact mul_zero _
  | add a b ha hb ha' hb' => rw [mul_add, ha', hb', zero_add]
  | smul a b hb hb' =>
    change (N : A) * (a * b) = 0
    rw [mul_left_comm, hb', mul_zero]

/-- At all but finitely many rational primes, integer multiplication acts regularly
on an arbitrary Noetherian ring. -/
theorem integer_regular_away (A : Type*) [CommRing A] [IsNoetherianRing A] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      Function.Injective (fun x : A ↦ (p : A) * x) := by
  obtain ⟨N, hN, hann⟩ := integer_torsion_bounded A
  refine ⟨N, hN, ?_⟩
  intro p hp hpd a b hab
  let x := a - b
  change (p : A) * a = (p : A) * b at hab
  have hp0 : (p : A) * x = 0 := by
    change (p : A) * (a - b) = 0
    rw [mul_sub, hab, sub_self]
  have hN0 := hann x ⟨p, hp.ne_zero, hp0⟩
  have hg : p.gcd N = 1 := (hp.coprime_iff_not_dvd.mpr hpd).gcd_eq_one
  have hz := Nat.gcd_eq_gcd_ab p N
  rw [hg, Nat.cast_one] at hz
  have he : (1 : A) = (p : A) * (p.gcdA N : ℤ) + (N : A) * (p.gcdB N : ℤ) := by
    simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun i : ℤ ↦ (i : A)) hz
  apply sub_eq_zero.mp
  change x = 0
  calc
    x = (1 : A) * x := (one_mul _).symm
    _ = ((p : A) * (p.gcdA N : ℤ) + (N : A) * (p.gcdB N : ℤ)) * x := by rw [← he]
    _ = (p.gcdA N : ℤ) * ((p : A) * x) + (p.gcdB N : ℤ) * ((N : A) * x) := by ring
    _ = 0 := by rw [hp0, hN0, mul_zero, mul_zero, zero_add]

/-- The reduction of a regular element stays regular outside a finite set of
rational primes. Apply the preceding torsion bound to the quotient by that element. -/
theorem regular_element_spreads (A : Type*) [CommRing A] [IsNoetherianRing A]
    (h : A) (reg : Function.Injective (fun x : A ↦ h * x)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      Function.Injective (fun x : A ⧸ Ideal.span {(p : A)} ↦ Ideal.Quotient.mk _ h * x) := by
  let J := Ideal.span {h}
  let q := Ideal.Quotient.mk J
  obtain ⟨N, hN, hgood⟩ := integer_regular_away (A ⧸ J)
  refine ⟨N, hN, ?_⟩
  intro p hp hpd a b hab
  let I := Ideal.span {(p : A)}
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk I h * Ideal.Quotient.mk I x =
    Ideal.Quotient.mk I h * Ideal.Quotient.mk I y at hab
  have hm : h * (x - y) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_sub, mul_sub, hab, sub_self]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hm
  have ht0 : q t = 0 := by
    apply hgood p hp hpd
    have hq : q h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have he := congrArg q ht
    simpa only [map_mul, map_natCast, hq, zero_mul, mul_zero] using he.symm
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht0)
  have hxy : x - y = (p : A) * v := by
    apply reg
    change h * (x - y) = h * ((p : A) * v)
    rw [ht, hv, mul_left_comm]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨v, hxy⟩)

end ProfiniteDomain.Reducedness


namespace ProfiniteDomain.Reducedness

/-- Frobenius-root detection at an arbitrary ideal of a reduced finite-type
integer algebra of prime characteristic. No finite-index condition is needed here. -/
theorem frobenius_root_bound (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] (I : Ideal R) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ a : R, a ^ p ∈ I ^ k → a ∈ I := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let f := frobenius R p
  have hi : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply IsReduced.eq_zero
    refine ⟨p, ?_⟩
    change f (x - y) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := finite_injection_contracts_power f (finite_frobenius R p) hi I
  have hr : I ≤ ((I ^ k).map f).radical := by
    intro a ha
    refine ⟨k * p, ?_⟩
    rw [pow_mul]
    exact Ideal.mem_map_of_mem f (Ideal.pow_mem_pow ha k)
  obtain ⟨u, hu⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  refine ⟨u + 1, Nat.succ_ne_zero _, fun a ha ↦ hk ?_⟩
  exact hu ((Ideal.pow_le_pow_right (Nat.le_succ u) : I ^ (u + 1) ≤ I ^ u) ha)

/-- A formally smooth quotient of an F-finite reduced algebra is reduced in
characteristic p. Lift the identity through a high nilpotent thickening and use
Frobenius-root detection in the presenting algebra. -/
theorem reduced_of_formallySmooth_presentation {K P A : Type}
    [CommRing K] [CommRing P] [CommRing A] [Algebra K P] [Algebra K A]
    [Algebra.FormallySmooth K A] [Algebra.FiniteType ℤ P] [IsReduced P]
    (p : ℕ) [Fact p.Prime] [CharP P p]
    (f : P →ₐ[K] A) (surj : Function.Surjective f) : IsReduced A := by
  let I := RingHom.ker (f : P →+* A)
  obtain ⟨k, hk, root⟩ := frobenius_root_bound P p I
  have hle : I ^ k ≤ I := Ideal.pow_le_self hk
  let J := I ^ k
  let g := Ideal.Quotient.liftₐ J f (fun x hx ↦ hle hx)
  have gsurj : Function.Surjective g := by
    intro a
    obtain ⟨b, hb⟩ := surj a
    exact ⟨Ideal.Quotient.mk J b, hb⟩
  have hker : RingHom.ker (g : P ⧸ J →+* A) = I.map (Ideal.Quotient.mk J) :=
    Ideal.ker_quotient_lift (I := J) (f : P →+* A) hle
  have nil : IsNilpotent (RingHom.ker (g : P ⧸ J →+* A)) := by
    refine ⟨k, ?_⟩
    rw [hker, ← Ideal.map_pow]
    exact (Ideal.map_eq_bot_iff_le_ker _).mpr (by rw [Ideal.mk_ker])
  let L := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K A) g gsurj nil
  apply Ideal.isRadical_bot_iff.mp
  apply (Ideal.isRadical_iff_pow_one_lt (I := (⊥ : Ideal A)) p (Fact.out : p.Prime).one_lt).mpr
  intro a ha
  change a ^ p = 0 at ha
  change a = 0
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (L a)
  have hbp : b ^ p ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, hb, ← map_pow, ha, map_zero]
  have hba : f b = a := by
    change g (Ideal.Quotient.mk J b) = a
    rw [hb]
    exact Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K A) g gsurj nil a
  exact hba.symm.trans (root b hbp)

/-- Every smooth algebra over the prime field is reduced. -/
theorem reduced_of_smooth_prime_field (p : ℕ) [Fact p.Prime] (A : Type)
    [CommRing A] [Algebra (ZMod p) A] [Algebra.Smooth (ZMod p) A] : IsReduced A := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType (ZMod p) A)
  let P := MvPolynomial (Fin n) (ZMod p)
  have ft : Algebra.FiniteType ℤ P :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ (ZMod p))
      (inferInstance : Algebra.FiniteType (ZMod p) P)
  letI : @Algebra.FiniteType ℤ P _ _ (Ring.toIntAlgebra P) :=
    (congrArg (fun b : Algebra ℤ P ↦ @Algebra.FiniteType ℤ P _ _ b)
      (Subsingleton.elim (inferInstance : Algebra ℤ P) (Ring.toIntAlgebra P))).mp ft
  exact reduced_of_formallySmooth_presentation p f hf

end ProfiniteDomain.Reducedness


namespace ProfiniteDomain.Reducedness

open scoped TensorProduct

/-- The special fiber of a smooth integer algebra at a rational prime is reduced. -/
theorem reduced_mod_prime_of_smooth_int (A : Type) [CommRing A] [Algebra.Smooth ℤ A]
    (p : ℕ) [Fact p.Prime] : IsReduced (A ⧸ Ideal.span {(p : A)}) := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let e : (ℤ ⧸ I) ≃ₐ[ℤ] ZMod p :=
    { __ := Int.quotientSpanNatEquivZMod p
      commutes' := fun x ↦ by simp }
  let T := (ZMod p) ⊗[ℤ] A
  letI : IsReduced T := reduced_of_smooth_prime_field p T
  let eqv := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).toRingEquiv.trans
    (Algebra.TensorProduct.congr e (AlgEquiv.refl : A ≃ₐ[ℤ] A)).toRingEquiv
  have hI : I.map (algebraMap ℤ A) = Ideal.span {(p : A)} := by simp [I, Ideal.map_span]
  rw [← hI]
  exact isReduced_of_injective eqv eqv.injective

/-- If h remains regular on the fiber A/p, then A/p embeds into the fiber of
the principal open A[1/h]. This proof clears a single denominator in the domain A. -/
theorem reduced_mod_prime_of_regular_away (A : Type) [CommRing A] [IsDomain A]
    (h : A) (h0 : h ≠ 0) (p : ℕ)
    (hreg : Function.Injective (fun x : A ⧸ Ideal.span {(p : A)} ↦ Ideal.Quotient.mk _ h * x))
    [IsReduced (Localization.Away h ⧸ Ideal.span {(p : Localization.Away h)})] :
    IsReduced (A ⧸ Ideal.span {(p : A)}) := by
  let B := Localization.Away h
  let g := algebraMap A B
  let I := Ideal.span {(p : A)}
  let q := Ideal.Quotient.mk I
  let J := Ideal.span {(p : B)}
  let f := (Ideal.Quotient.mk J).comp g
  have hginj : Function.Injective g :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  have ker : RingHom.ker f = I := by
    ext a
    constructor
    · intro ha
      change Ideal.Quotient.mk J (g a) = 0 at ha
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj h t
      have hab : a * h ^ k = (p : A) * b := by
        apply hginj
        rw [map_mul, map_pow, ht, mul_assoc, hb, map_mul, map_natCast]
      have hq : q (p : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      have hq0 : q h ^ k * q a = 0 := by
        have he := congrArg q hab
        rwa [map_mul, map_pow, map_mul, hq, zero_mul, mul_comm] at he
      have powreg (n : ℕ) : Function.Injective (fun x : A ⧸ I ↦ q h ^ n * x) := by
        induction n with
        | zero => intro x y hh; simpa only [pow_zero, one_mul] using hh
        | succ n ih =>
          intro x y hh
          exact ih (hreg (by simpa only [pow_succ', mul_assoc] using hh))
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact powreg k (by simpa only [mul_zero] using hq0)
    · intro ha
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
      change Ideal.Quotient.mk J (g a) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      exact ⟨g b, by rw [hb, map_mul, map_natCast]⟩
  change IsReduced (A ⧸ I)
  rw [← ker]
  exact isReduced_of_injective f.kerLift f.kerLift_injective

/-- A nonempty smooth principal open in a finite-type integer domain gives
reduced special fibers at all rational primes outside one integer. -/
theorem good_fibers_of_smooth_principal_open (A : Type) [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] (h : A) (h0 : h ≠ 0) [hs : Algebra.Smooth ℤ (Localization.Away h)] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → IsReduced (A ⧸ Ideal.span {(p : A)}) := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨N, hN, hgood⟩ := regular_element_spreads A h (fun _ _ hh ↦ mul_left_cancel₀ h0 hh)
  refine ⟨N, hN, ?_⟩
  intro p hp hpd
  letI : Fact p.Prime := ⟨hp⟩
  let B := Localization.Away h
  have canon : @Algebra.Smooth ℤ _ B _ (Ring.toIntAlgebra B) :=
    (congrArg (fun a : Algebra ℤ B ↦ @Algebra.Smooth ℤ _ B _ a)
      (Subsingleton.elim (inferInstance : Algebra ℤ B) (Ring.toIntAlgebra B))).mp hs
  letI := @reduced_mod_prime_of_smooth_int B _ canon p inferInstance
  exact reduced_mod_prime_of_regular_away A h h0 p (hgood p hp hpd)

end ProfiniteDomain.Reducedness


namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229

/-- Under the hypotheses of the registered domain-transfer problem, the second
ring is reduced in every characteristic. -/
theorem reduced_of_exact_completion_equiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R]
    (e : profCompl R ≃+* profCompl S) : IsReduced S := by
  rcases CharP.exists' R with hchar | ⟨p, hprime, hchar⟩
  · letI : CharZero R := hchar
    obtain ⟨h, h0, hs⟩ := ProfiniteDomain.GenericSmoothOpen.exists_nonzero_smooth_open R
    letI : Algebra.Smooth ℤ (Localization.Away h) := hs
    obtain ⟨N, hN, hgood⟩ := good_fibers_of_smooth_principal_open R h h0
    exact reduced_of_source_good_fibers e N hN hgood
  · letI : Fact p.Prime := hprime
    letI : CharP R p := hchar
    exact reduced_of_completion_equiv_charP p e

end ProfiniteDomain.Reducedness

theorem OMA.solution : OMA.R_mo_361229_R1.H1 := by
  intro R S _ _ _ _ _ e
  exact ProfiniteDomain.Reducedness.reduced_of_exact_completion_equiv e
