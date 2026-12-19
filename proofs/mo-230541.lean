import OMAStatements.S_mo_230541
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Order.Ring.Rat

open OMA.S_mo_230541 Polynomial

namespace OMA.P_mo_230541

lemma qmonic : (quadratic Base).Monic := by
  simpa [quadratic] using (monic_X_pow_add_C (R := Base) (1 : Base) (n := 2) (by decide))

lemma qdeg : (quadratic Base).natDegree = 2 := by
  simpa [quadratic] using (natDegree_X_pow_add_C (R := Base) (n := 2) (r := 1))

noncomputable def toRat : Base →+* ℚ :=
  IsLocalization.lift (M := primeOverFive.primeCompl) (g := Int.castRingHom ℚ) (fun y => by
    apply isUnit_iff_ne_zero.mpr
    change (↑(y : ℤ) : ℚ) ≠ 0
    exact_mod_cast (show (y : ℤ) ≠ 0 from fun h => y.property (h ▸ primeOverFive.zero_mem)))

lemma noRoot (x : Base) : x ^ 2 + 1 ≠ 0 := by
  intro h
  have hh := congrArg toRat h
  simp only [map_add, map_pow, map_one, map_zero] at hh
  nlinarith [sq_nonneg (toRat x)]

lemma qirr : Irreducible (quadratic Base) := by
  rw [qmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [qdeg]) (by rw [qdeg]; decide)]
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have h := (mem_roots qmonic.ne_zero).mp hx
  exact noRoot x (by simpa [IsRoot, quadratic] using h)

lemma unitTwo : IsUnit (2 : Base) := by
  have h := (IsLocalization.AtPrime.isUnit_to_map_iff Base primeOverFive (2 : ℤ)).mpr (by
    change (2 : ℤ) ∉ primeOverFive
    simp [primeOverFive, Ideal.mem_span_singleton])
  simpa using h

lemma etaleCover : Algebra.Etale Base Cover := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp unitTwo
  let P : StandardEtalePair Base := {
    f := quadratic Base
    monic_f := qmonic
    g := 1
    cond := by
      refine ⟨-C a * X, 1, 0, ?_⟩
      have hh : (2 : Base[X]) * C a = 1 := by
        exact (map_mul C (2 : Base) a).symm.trans (by rw [ha, map_one])
      simp [quadratic, derivative_pow, C_ofNat]
      linear_combination -X^2 * hh }
  have hmap : P.HasMap (AdjoinRoot.root (quadratic Base)) := by
    constructor
    · change aeval _ (quadratic Base) = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    · change IsUnit (aeval (AdjoinRoot.root (quadratic Base)) (1 : Base[X]))
      simp
  let f := P.lift _ hmap
  let g : Cover →ₐ[Base] P.Ring :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId Base P.Ring) P.X (by
      exact P.hasMap_X.1)
  let e : P.Ring ≃ₐ[Base] Cover :=
    AlgEquiv.ofAlgHom f g (by
      apply AdjoinRoot.algHom_ext
      change f (g (AdjoinRoot.root (quadratic Base))) = _
      have hg : g (AdjoinRoot.root (quadratic Base)) = P.X := AdjoinRoot.liftAlgHom_root _ _ _ _
      rw [hg]
      exact P.lift_X _ _) (by
      apply P.hom_ext
      change g (f P.X) = P.X
      rw [show f P.X = AdjoinRoot.root (quadratic Base) from P.lift_X _ _]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _)
  exact Algebra.Etale.of_equiv e

lemma notSurj : ¬ Function.Surjective (algebraMap Base Cover) := by
  intro h
  obtain ⟨x, hx⟩ := h (AdjoinRoot.root (quadratic Base))
  have hi : Function.Injective (algebraMap Base Cover) :=
    AdjoinRoot.of.injective_of_degree_ne_zero (by
      rw [degree_eq_natDegree qmonic.ne_zero, qdeg]; decide)
  apply noRoot x
  apply hi
  have hr := AdjoinRoot.eval₂_root (quadratic Base)
  change ((X : Base[X]) ^ 2 + 1).eval₂ (AdjoinRoot.of (quadratic Base)) (AdjoinRoot.root (quadratic Base)) = 0 at hr
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at hr
  change (AdjoinRoot.of (quadratic Base)) (x ^ 2 + 1) = (AdjoinRoot.of (quadratic Base)) 0
  rw [map_add, map_pow, map_one, map_zero]
  change (algebraMap Base Cover x) ^ 2 + 1 = 0
  rw [hx]
  exact hr

abbrev I := IsLocalRing.maximalIdeal Base
abbrev K := Base ⧸ I

lemma fiveZero : (5 : K) = 0 := by
  have h : algebraMap ℤ Base 5 ∈ IsLocalRing.maximalIdeal Base :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff Base primeOverFive 5).mpr
      (Ideal.subset_span (by simp [primeOverFive]))
  have hh := (Ideal.Quotient.eq_zero_iff_mem).mpr h
  rw [← map_ofNat (Ideal.Quotient.mk I)]
  rw [show (algebraMap ℤ Base) (5 : ℤ) = (5 : Base) from map_ofNat _ 5] at hh
  exact hh

lemma fibreGeneric (R : Type*) [CommRing R] (J₀ : Ideal R)
    (h5 : (5 : R ⧸ J₀) = 0) :
    Nonempty ((AdjoinRoot (quadratic R) ⧸ J₀.map (algebraMap R (AdjoinRoot (quadratic R)))) ≃+*
      (R ⧸ J₀) × (R ⧸ J₀)) := by
  let k := R ⧸ J₀
  letI : CommRing k := Ideal.Quotient.commRing J₀
  have hf : (quadratic R).map (Ideal.Quotient.mk J₀) =
      (X - C (2 : k)) * (X - C (-2 : k)) := by
    simp [quadratic]
    have h : (5 : k[X]) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (C : k →+* k[X]) h5
    simp only [C_ofNat]
    linear_combination h
  have hn : IsUnit ((2 : k) - (-2)) := isUnit_iff_exists_inv.mpr ⟨4, by
    linear_combination 3 * h5⟩
  have hc := isCoprime_X_sub_C_of_isUnit_sub hn
  have hc' := (Ideal.isCoprime_span_singleton_iff _ _).mpr hc
  let J : Ideal k[X] := Ideal.span {X - C (2 : k)}
  let L : Ideal k[X] := Ideal.span {X - C (-2 : k)}
  let M : Ideal k[X] := Ideal.span {(quadratic R).map (Ideal.Quotient.mk J₀)}
  have he : M = J * L := by
    dsimp [M, J, L]
    rw [hf, Ideal.span_singleton_mul_span_singleton]
  have e1 : (AdjoinRoot (quadratic R) ⧸ J₀.map (algebraMap R (AdjoinRoot (quadratic R)))) ≃+*
      (k[X] ⧸ M) :=
    AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot J₀ (quadratic R)
  have e2 := Ideal.quotEquivOfEq he
  have e3 := Ideal.quotientMulEquivQuotientProd J L hc'
  have e4 := RingEquiv.prodCongr (quotientSpanXSubCAlgEquiv (2 : k)).toRingEquiv
      (quotientSpanXSubCAlgEquiv (-2 : k)).toRingEquiv
  exact ⟨e1.trans (e2.trans (e3.trans e4))⟩

lemma fibre : Nonempty ((Cover ⧸ (IsLocalRing.maximalIdeal Base).map (algebraMap Base Cover)) ≃+* K × K) :=
  fibreGeneric Base I fiveZero

end OMA.P_mo_230541

open OMA.P_mo_230541

theorem OMA.solution : type_of% @OMA.S_mo_230541.main := by
  have hd : IsDiscreteValuationRing Base :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
      (P := primeOverFive) (by simp [primeOverFive]) Base
  letI := hd
  have hp : Prime (quadratic Base) := irreducible_iff_prime.mp qirr
  exact ⟨hd, AdjoinRoot.isDomain_of_prime hp, qmonic.finite_adjoinRoot,
    etaleCover, notSurj, fibre⟩
