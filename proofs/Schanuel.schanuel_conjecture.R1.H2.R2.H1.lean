import OMAReductions.R_Schanuel_schanuel_conjecture_R1_H2_R2

/-!
# Hermite-Lindemann via the Lindemann-Weierstrass theorem

`H1` says that no `z : ℂ` with `1 ≤ ‖z‖` has both `z` and `Complex.exp z` algebraic over `ℚ`.
This is the Hermite-Lindemann theorem, a special case of the Lindemann-Weierstrass theorem.

The bulk of this file is a port of the public, machine-checked Lean proof of
Lindemann-Weierstrass by Yuyang Zhao (Apache 2.0, mathlib4,
`Mathlib/NumberTheory/Transcendental/Lindemann/{AlgebraicPart,Basic}.lean`, together with
`Mathlib/Data/Finsupp/Quotient.lean` and `Mathlib/RingTheory/MvPolynomial/Symmetric/Eval.lean`).
The analytic half (`LindemannWeierstrass.exp_polynomial_approx`) is already in the pinned
Mathlib; everything else is reproduced here, preceded by the handful of Mathlib declarations
that postdate the pin.  Only names and a few tactic calls were adapted to the pinned Mathlib.

The final bridge is `Complex.transcendental_exp` plus `IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ`,
which turns `IsAlgebraic ℚ` into `IsAlgebraic ℤ`.
-/


/-
Backported Mathlib declarations that the Lindemann-Weierstrass development uses but that are
missing from the pinned Mathlib (2026-08-21).  Each is copied from mathlib4 master
(Apache 2.0, see the header of this file's submission) with its original proof.
-/

namespace Multiset

lemma esymm_of_card_lt {R : Type*} [CommSemiring R] {s : Multiset R} {n : ℕ} (h : s.card < n) :
    s.esymm n = 0 := by
  simp [esymm, powersetCard_eq_empty _ h]

end Multiset

namespace Polynomial

lemma scaleRoots_aeval_smul {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra S R]
    {p : S[X]} (r : R) (s : S) :
    (p.scaleRoots s).aeval (s • r) = s ^ p.natDegree • p.aeval r := by
  simp_rw [Algebra.smul_def, map_pow]
  exact scaleRoots_eval₂_mul _ _ _

end Polynomial

namespace Ideal

theorem under_ne_bot_of_algebraic_mem {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal S} [IsDomain S] {x : S} (x_ne_zero : x ≠ 0) (x_mem : x ∈ I)
    (hx : IsAlgebraic R x) : I.under R ≠ ⊥ :=
  comap_ne_bot_of_algebraic_mem x_ne_zero x_mem hx

end Ideal

namespace AddMonoidAlgebra

section comapDomAlgAut

variable {R : Type*} {M : Type*} {G : Type*} [Group G] [AddMonoid M]
  [DistribMulAction G M] [CommSemiring R]

variable (R M G) in
/-- An action of `G` on `M` by additive automorphisms induces an action of `G` on `R[M]`
by `R`-algebra automorphisms, through the exponents. -/
noncomputable def comapDomAlgAut : G →* R[M] ≃ₐ[R] R[M] :=
  (AddMonoidHom.toMultiplicative (domCongrAut R R (M := M))).comp (DistribMulAction.toAddAut G M)

theorem comapDomAlgAut_apply (g : G) :
    comapDomAlgAut R M G g = domCongr R R (DistribMulAction.toAddEquiv M g) :=
  rfl

/-- The action of `G` on `R[M]` through the exponents, `(g • x).coeff m = x.coeff (g⁻¹ • m)`.
This is not an instance: for `M = R` it would conflict with actions on the coefficients. -/
noncomputable def comapMulSemiringAction : MulSemiringAction G R[M] :=
  .compHom _ (comapDomAlgAut R M G)

section
noncomputable local instance : MulSemiringAction G R[M] := comapMulSemiringAction

theorem comapSMul_def (g : G) (x : R[M]) : g • x = comapDomAlgAut R M G g x :=
  rfl

@[simp]
theorem coeff_comapSMul (g : G) (x : R[M]) (m : M) : (g • x).coeff m = x.coeff (g⁻¹ • m) := by
  simp [comapSMul_def, comapDomAlgAut_apply]

@[simp]
theorem comapSMul_single (g : G) (m : M) (r : R) : g • single m r = single (g • m) r := by
  simp [comapSMul_def, comapDomAlgAut_apply]

theorem comapSMulCommClass : SMulCommClass G R R[M] where
  smul_comm g r x := by simp [comapSMul_def]

end

end comapDomAlgAut

end AddMonoidAlgebra

namespace ConjRootClass

theorem carrier_nonempty {K L : Type*} [Field K] [Field L] [Algebra K L]
    (c : ConjRootClass K L) : c.carrier.Nonempty := by
  induction c using ConjRootClass.ind with
  | h a => exact ⟨a, mem_carrier.mpr rfl⟩

end ConjRootClass

namespace IsFractionRing

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

open Polynomial nonZeroDivisors

@[simp] theorem coeff_integerNormalization_eq_zero_iff (p : K[X]) (n : ℕ) :
    (IsLocalization.integerNormalization (nonZeroDivisors A) p).coeff n = 0 ↔ p.coeff n = 0 := by
  obtain ⟨b, hb, hbp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) p
  rw [← (IsFractionRing.injective A K).eq_iff, map_zero, ← coeff_map, hbp,
    Polynomial.coeff_smul, Algebra.smul_def, mul_eq_zero,
    or_iff_right (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]

/-- Clearing the denominators of a polynomial does not change its roots. -/
@[simp] theorem aroots_integerNormalization {L : Type*} [CommRing L] [IsDomain L] [Algebra A L]
    [Algebra K L] [IsScalarTower A K L] (p : K[X]) :
    (IsLocalization.integerNormalization (nonZeroDivisors A) p).aroots L = p.aroots L := by
  obtain ⟨b, hb, hbp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) p
  rw [← aroots_map L K, hbp, ← algebraMap_smul K, aroots_smul_nonzero]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

variable (A) in
theorem exists_linearCombination_eq_zero {V ι : Type*} [AddCommMonoid V] [Module A V]
    [Module K V] [IsScalarTower A K V] (f : ι → V) (v : ι →₀ K)
    (h : Finsupp.linearCombination K f v = 0) :
    ∃ b ∈ nonZeroDivisors A, ∃ v' : ι →₀ A, (∀ i, algebraMap A K (v' i) = b • v i) ∧
      Finsupp.linearCombination A f v' = 0 := by
  classical
  obtain ⟨⟨b, hb⟩, hv⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) v.support v
  simp only [IsLocalization.IsInteger, RingHom.mem_rangeS] at hv
  choose a ha using hv
  let v' : ι →₀ A := Finsupp.onFinset v.support
    (fun i ↦ if hi : i ∈ v.support then a i hi else 0) fun i h ↦ by by_contra hi; simp [hi] at h
  have hv' (i : ι) : algebraMap A K (v' i) = b • v i := by
    by_cases hi : i ∈ v.support
    · simp [v', Finsupp.mem_support_iff.mp hi, ha]
    · simp [v', Finsupp.notMem_support_iff.mp hi]
  refine ⟨b, hb, v', hv', ?_⟩
  rw [Finsupp.linearCombination_apply] at h ⊢
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_onFinset_subset) _ (by simp)]
  calc ∑ i ∈ v.support, v' i • f i = b • ∑ i ∈ v.support, v i • f i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← algebraMap_smul K (v' i), hv', smul_assoc]
    _ = 0 := (congrArg (b • ·) h).trans (smul_zero b)

end IsFractionRing

noncomputable local instance instComapMulSemiringActionLW {G M R : Type*} [Group G] [AddMonoid M]
    [DistribMulAction G M] [CommSemiring R] : MulSemiringAction G (AddMonoidAlgebra R M) :=
  AddMonoidAlgebra.comapMulSemiringAction

local instance instComapSMulCommClassLW {G M R : Type*} [Group G] [AddMonoid M]
    [DistribMulAction G M] [CommSemiring R] : SMulCommClass G R (AddMonoidAlgebra R M) :=
  AddMonoidAlgebra.comapSMulCommClass

variable {A B' G : Type*} in
theorem FixedPoints.mem_subalgebra {A B' : Type*} [CommSemiring A] [Semiring B'] [Algebra A B']
    {G : Type*} [Monoid G] [MulSemiringAction G B'] [SMulCommClass G A B'] {x : B'} :
    x ∈ FixedPoints.subalgebra A B' G ↔ ∀ g : G, g • x = x :=
  Iff.rfl

instance isInvariant_fixedPoints_subalgebra {A B G : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra A B] [Group G] [MulSemiringAction G B] [SMulCommClass G A B] :
    Algebra.IsInvariant (FixedPoints.subalgebra A B G) B G :=
  ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩

instance addMonoidAlgebra_isIntegral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] {M : Type*} [AddCommMonoid M]
    [Algebra (AddMonoidAlgebra R M) (AddMonoidAlgebra S M)]
    [IsScalarTower R (AddMonoidAlgebra R M) (AddMonoidAlgebra S M)]
    [Algebra.IsPushout R S (AddMonoidAlgebra R M) (AddMonoidAlgebra S M)] :
    Algebra.IsIntegral (AddMonoidAlgebra R M) (AddMonoidAlgebra S M) :=
  Algebra.IsPushout.isIntegral R _ S _

/- ===== Mathlib.Data.Finsupp.Quotient ===== -/
/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/



/-
# Lifts a `Finsupp` from an underlying type to a `Finsupp` on a quotient
-/


noncomputable section

open Finset Function

variable {α β : Type*}

namespace Quot

variable {r : α → α → Prop} [Zero β] (f : α →₀ β) (h : ∀ a b, r a b → f a = f b)

/-- Lift a function `α →₀ β` to `Quot r →₀ β`. -/
protected def liftFinsupp : Quot r →₀ β := by
  classical
  refine ⟨image (mk r) f.support, Quot.lift f h, fun a => ⟨?_, ?_⟩⟩
  · rw [mem_image]; rintro ⟨b, hb, rfl⟩; exact Finsupp.mem_support_iff.mp hb
  · induction a using Quot.ind
    rw [lift_mk _ h]
    exact fun hb => mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hb)

@[simp]
theorem liftFinsupp_mk (a : α) : Quot.liftFinsupp f h (Quot.mk r a) = f a :=
  rfl

end Quot

namespace Quotient

variable {s : Setoid α} [Zero β] (f : α →₀ β) (h : ∀ a b, s a b → f a = f b)

/-- Lift a function `α →₀ β` to `Quot r →₀ β`. -/
protected def liftFinsupp : Quotient s →₀ β :=
  Quot.liftFinsupp f h

@[simp]
theorem liftFinsupp_mk (a : α) : Quotient.liftFinsupp f h ⟦a⟧ = f a :=
  rfl

end Quotient

namespace Setoid

variable (s : Setoid α) [Zero β]

/-- Finitely supported functions on `α` that are constant on the classes of `s` correspond to
finitely supported functions on `Quotient s`, provided the classes are finite. -/
def liftFinsuppEquiv (hs : ∀ a, {b | s b a}.Finite) :
    {f : α →₀ β // ∀ a b, s a b → f a = f b} ≃ (Quotient s →₀ β) where
  toFun f := Quotient.liftFinsupp f.val f.property
  invFun f := ⟨Finsupp.ofSupportFinite (f ∘ Quotient.mk s) <| by
    rw [Function.support_comp_eq_preimage]
    refine Set.Finite.preimage' (f.fun_support_eq.symm ▸ f.support.finite_toSet) fun q _ ↦ ?_
    induction q using Quotient.inductionOn with | h a => ?_
    convert hs a using 1
    ext b
    simp [Quotient.eq], fun a b h ↦ by
      simpa only [Finsupp.ofSupportFinite_coe, Function.comp_apply] using
        congrArg f (Quotient.sound h)⟩
  left_inv _ := Subtype.ext <| Finsupp.ext fun _ ↦ rfl
  right_inv f := Finsupp.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

variable {s}

@[simp]
theorem liftFinsuppEquiv_apply_mk (hs : ∀ a, {b | s b a}.Finite)
    (f : {f : α →₀ β // ∀ a b, s a b → f a = f b}) (a : α) :
    liftFinsuppEquiv s hs f ⟦a⟧ = f.val a :=
  rfl

@[simp]
theorem liftFinsuppEquiv_symm_apply (hs : ∀ a, {b | s b a}.Finite) (f : Quotient s →₀ β) (a : α) :
    ((liftFinsuppEquiv s hs).symm f).val a = f ⟦a⟧ :=
  rfl

end Setoid
end

/- ===== Mathlib.RingTheory.MvPolynomial.Symmetric.Eval ===== -/
/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/




/-
# Evaluating symmetric polynomials

## Main declarations

* `pow_smul_sum_map_aroots_aeval_mem_range_algebraMap`: Given `k` a multiple of `p.leadingCoeff` and
  `e ≥ q.natDegree`, `k ^ e • ∑ i ∈ p.aroots A, q.aeval i` lies in the base ring.
* `MvPolynomial.symmetricSubalgebra.aevalMultiset` evaluates a symmetric polynomial at the elements
  of a multiset.
* `MvPolynomial.symmetricSubalgebra.sumPolynomial` maps `X` to `∑ i, X i`.

These are used in the proof of Lindemann-Weierstrass.
-/


open Finset
open scoped Polynomial

variable {σ τ R S A : Type*}

namespace MvPolynomial.symmetricSubalgebra

section CommSemiring

variable [Fintype σ] [Fintype τ] [CommRing R] [CommSemiring S] [Algebra R S]

variable (σ R) in
/-- `aevalMultiset` evaluates a symmetric polynomial at the elements of `s`. -/
noncomputable
def aevalMultiset (m : Multiset S) : symmetricSubalgebra σ R →ₐ[R] S :=
  (aeval (fun i : Fin (Fintype.card σ) ↦ m.esymm (i + 1))).comp
    (esymmAlgEquiv (σ := σ) R rfl).symm

theorem aevalMultiset_apply (m : Multiset S) (p : symmetricSubalgebra σ R) :
    aevalMultiset σ R m p =
      aeval (fun i : Fin _ ↦ m.esymm (i + 1)) ((esymmAlgEquiv σ R rfl).symm p) := rfl

theorem aevalMultiset_esymm (m : Multiset S) (i : Fin (Fintype.card σ)) :
    aevalMultiset σ R m ⟨esymm σ R (i + 1), esymm_isSymmetric σ R _⟩ = m.esymm (i + 1) := by
  simp [aevalMultiset_apply, esymmAlgEquiv_symm_apply]

theorem aevalMultiset_map (f : σ → S) (p : symmetricSubalgebra σ R) :
    aevalMultiset σ R (Finset.univ.val.map f) p = aeval f (p : MvPolynomial σ R) := by
  rw [aevalMultiset_apply]
  conv_rhs =>
    rw [← AlgEquiv.apply_symm_apply (esymmAlgEquiv σ R rfl) p]
  simp_rw [esymmAlgEquiv_apply, esymmAlgHom_apply, ← aeval_esymm_eq_multiset_esymm σ R,
    ← comp_aeval, AlgHom.coe_comp, Function.comp_apply]

theorem aevalMultiset_map_of_card_eq (f : τ → S) (p : symmetricSubalgebra σ R)
    (h : Fintype.card σ = Fintype.card τ) :
    aevalMultiset σ R (Finset.univ.val.map f) p =
      aeval (f ∘ Fintype.equivOfCardEq h) (p : MvPolynomial σ R) := by
  rw [← aevalMultiset_map (f ∘ Fintype.equivOfCardEq h) p,
    ← Multiset.map_map f (Fintype.equivOfCardEq h), Multiset.map_univ_val_equiv]

variable (σ) in
/-- `sumPolynomial σ p` is the map sending `X` to `∑ i, X i`. -/
noncomputable
def sumPolynomial (p : R[X]) : symmetricSubalgebra σ R :=
  ⟨∑ i, Polynomial.aeval (X i) p, fun e ↦ by
    simp_rw [map_sum, rename_eq_aeval, ← Polynomial.aeval_algHom_apply, aeval_X, (· ∘ ·)]
    rw [← Equiv.sum_comp e (fun i ↦ Polynomial.aeval (X i) p)]⟩

theorem coe_sumPolynomial (p : R[X]) :
    (sumPolynomial σ p : MvPolynomial σ R) = ∑ i, Polynomial.aeval (X i) p := rfl

theorem aevalMultiset_sumPolynomial
    {m : Multiset S} {p : R[X]} (hm : Multiset.card m = Fintype.card σ) :
    aevalMultiset σ R m (sumPolynomial σ p) = (m.map (fun x ↦ Polynomial.aeval x p)).sum := by
  classical
  conv_lhs => rw [← Multiset.map_univ_coe m]
  rw [aevalMultiset_map_of_card_eq _ _ (by simpa using hm.symm), coe_sumPolynomial, map_sum]
  simp_rw [← Polynomial.aeval_algHom_apply, aeval_X, (· ∘ ·)]
  rw [Equiv.sum_comp _ (fun x : m.ToType ↦ p.aeval x.fst), Finset.sum_eq_multiset_sum,
    ← Function.comp_def (p.aeval ·) (fun x : m.ToType ↦ x.fst), ← Multiset.map_map,
    Multiset.map_univ_coe]

theorem aevalMultiset_mem (B : Subalgebra R S)
    {m : Multiset S} {p : symmetricSubalgebra σ R}
    (h : ∀ i < Fintype.card σ, m.esymm (i + 1) ∈ B) :
    aevalMultiset σ R m p ∈ B := by
  rw [aevalMultiset_apply, MvPolynomial.aeval_def]
  exact MvPolynomial.eval₂_mem (fun _ _ ↦ B.algebraMap_mem _) fun i ↦ h _ i.isLt

end CommSemiring

section CommRing

variable [Fintype σ] [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

theorem esymm_map_smul_aroots_mem_range_algebraMap [IsDomain A] {q : S[X]} {r : ℕ}
    (hsplit : (q.map (algebraMap S A)).Splits) :
    ((q.aroots A).map (q.leadingCoeff • ·)).esymm r ∈ Set.range (algebraMap S A) := by
  rw [← Algebra.mem_bot, ← Multiset.pow_smul_esymm]
  obtain rfl | hr0 := eq_or_ne r 0
  · simp [Multiset.esymm]
  obtain hr | hr := lt_or_ge q.natDegree r
  · simp [Multiset.esymm_of_card_lt ((Polynomial.card_roots_map_le_natDegree _).trans_lt hr)]
  obtain hlc | hlc := eq_or_ne (algebraMap S A q.leadingCoeff) 0
  · simp [Algebra.smul_def, map_pow, hlc, zero_pow hr0]
  have : q.leadingCoeff ^ r • (q.aroots A).esymm r =
      q.leadingCoeff ^ (r - 1) • ((-1) ^ r * (q.map (algebraMap S A)).coeff (q.natDegree - r)) := by
    have : (-1) ^ r * (q.map (algebraMap S A)).coeff (q.natDegree - r) =
        (q.map (algebraMap S A)).leadingCoeff * (q.aroots A).esymm r := by
      rw [Polynomial.coeff_eq_esymm_roots_of_card hsplit.natDegree_eq_card_roots.symm,
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc,
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc,
        tsub_tsub_cancel_of_le hr,
        ← mul_assoc, mul_left_comm, ← mul_pow, ← pow_two, neg_one_sq, one_pow, mul_one]
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc]
      exact Nat.sub_le _ _
    rw [this, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc,
      ← Algebra.smul_def, smul_smul, pow_sub_one_mul hr0]
  rw [this]
  exact SMulMemClass.smul_mem _ (mul_mem (pow_mem (by simp) _) (by simp))

theorem aevalMultiset_map_aroots_mem_range_algebraMap [IsDomain A]
    {q : S[X]} {p : symmetricSubalgebra σ R}
    (hsplit : (q.map (algebraMap S A)).Splits) :
    aevalMultiset σ R ((q.aroots A).map (q.leadingCoeff • ·)) p ∈ Set.range (algebraMap S A) :=
  aevalMultiset_mem (IsScalarTower.toAlgHom R S A).range
    fun _ _ ↦ esymm_map_smul_aroots_mem_range_algebraMap hsplit

end CommRing

end MvPolynomial.symmetricSubalgebra

namespace Polynomial

open MvPolynomial.symmetricSubalgebra

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] (p : R[X]) (q : R[X])

/-- `p.leadingCoeff ^ q.natDegree • ∑ i ∈ p.aroots A, q.aeval i` lies in the base ring. -/
theorem leadingCoeff_pow_natDegree_smul_sum_map_aroots_aeval_mem_range_algebraMap
    (hsplit : (p.map (algebraMap R A)).Splits) :
    p.leadingCoeff ^ q.natDegree • ((p.aroots A).map (q.aeval ·)).sum ∈
      Set.range (algebraMap R A) := by
  have : (fun x : A ↦ p.leadingCoeff ^ q.natDegree • q.aeval x) =
      ((q.scaleRoots p.leadingCoeff).aeval ·) ∘ (p.leadingCoeff • ·) :=
    _root_.funext fun x ↦ (scaleRoots_aeval_smul _ _).symm
  rw [Multiset.smul_sum, Multiset.map_map, Function.comp_def, this,
    ← Multiset.map_map _ fun x => p.leadingCoeff • x]
  rw [← aevalMultiset_sumPolynomial (σ := Fin (p.aroots A).card) (by simp)]
  exact aevalMultiset_map_aroots_mem_range_algebraMap hsplit

/-- Given `k` a multiple of `p.leadingCoeff` and `e ≥ q.natDegree`,
`k ^ e • ∑ i ∈ p.aroots A, q.aeval i` lies in the base ring. -/
theorem pow_smul_sum_map_aroots_aeval_mem_range_algebraMap
    (k : R) (e : ℕ) (hk : p.leadingCoeff ∣ k) (he : q.natDegree ≤ e)
    (hsplit : (p.map (algebraMap R A)).Splits) :
    k ^ e • ((p.aroots A).map (q.aeval ·)).sum ∈ Set.range (algebraMap R A) := by
  obtain ⟨k, rfl⟩ := hk; obtain ⟨e, rfl⟩ := le_iff_exists_add.mp he
  have : (p.leadingCoeff * k) ^ (q.natDegree + e) =
      (p.leadingCoeff * k) ^ e * k ^ q.natDegree * p.leadingCoeff ^ q.natDegree := by
    ring
  rw [this, mul_smul, ← Algebra.mem_bot]
  apply SMulMemClass.smul_mem
  rw [Algebra.mem_bot]
  exact leadingCoeff_pow_natDegree_smul_sum_map_aroots_aeval_mem_range_algebraMap _ _ hsplit

end Polynomial

/- ===== Mathlib.NumberTheory.Transcendental.Lindemann.AlgebraicPart ===== -/
/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/



/-
# The Lindemann-Weierstrass theorem

## References

* [Jacobson, *Basic Algebra I, 4.12*][jacobson1974]
-/

noncomputable section

/-- If `B` is a domain, `x : B` is nonzero and algebraic over `A`, and a ring hom out of `B` kills
`x`, then it also kills `algebraMap A B y` for some nonzero `y : A`. -/
theorem IsAlgebraic.exists_ne_zero_map_algebraMap_eq_zero {A B S : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [IsDomain B] [Semiring S] {x : B} (hx : IsAlgebraic A x)
    (f : B →+* S) (x0 : x ≠ 0) (hfx : f x = 0) : ∃ y : A, y ≠ 0 ∧ f (algebraMap A B y) = 0 := by
  obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <|
    Ideal.under_ne_bot_of_algebraic_mem (I := RingHom.ker f) x0 hfx hx
  exact ⟨y, y0, hy⟩

namespace LindemannWeierstrass

open scoped AddMonoidAlgebra

open Finset


section classSumBasis

variable {F R K : Type*} [Field F] [CommSemiring R] [Field K] [Algebra F K]
  [FiniteDimensional F K] [Normal F K]

omit [FiniteDimensional F K] in
theorem mem_fixedPoints_iff_forall_isConjRoot {x : R[K]} :
    x ∈ FixedPoints.subalgebra R R[K] Gal(K/F) ↔
      ∀ a b, IsConjRoot F a b → x.coeff a = x.coeff b := by
  simp only [FixedPoints.mem_subalgebra, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff,
    AddMonoidAlgebra.coeff_comapSMul, isConjRoot_iff_exists_algEquiv, forall_exists_index]
  exact ⟨by rintro h _ b g rfl; simpa using (h g (g b)).symm, fun h g m ↦ h _ _ g⁻¹ rfl⟩

def classSumReprAux : FixedPoints.subalgebra R R[K] Gal(K/F) ≃ (ConjRootClass F K →₀ R) :=
  (AddMonoidAlgebra.coeffEquiv.subtypeEquiv
    (q := fun f : K →₀ R ↦ ∀ a b, IsConjRoot F a b → f a = f b)
    fun _ ↦ mem_fixedPoints_iff_forall_isConjRoot).trans <|
  Setoid.liftFinsuppEquiv (IsConjRoot.setoid F K) fun a ↦ by
    classical
    exact (ConjRootClass.mk F a).carrier.toFinite.subset fun b hb ↦
      ConjRootClass.mem_carrier.mpr (ConjRootClass.mk_eq_mk.mpr hb)

@[simp]
theorem classSumReprAux_apply_mk (x : FixedPoints.subalgebra R R[K] Gal(K/F)) (i : K) :
    classSumReprAux x (ConjRootClass.mk F i) = x.val.coeff i :=
  rfl

variable (F R K) in
/-- The `Gal(K/F)`-invariant elements of `R[K]` have a basis indexed by `ConjRootClass F K`:
the sums `∑ i ∈ c, X ^ i` of the monomials over a conjugacy class `c`. -/
def classSumBasis : Module.Basis (ConjRootClass F K) R (FixedPoints.subalgebra R R[K] Gal(K/F)) :=
  .ofRepr
    { toEquiv := classSumReprAux
      map_add' x y := by ext i; induction i; simp
      map_smul' r x := by ext i; induction i; simp }

theorem classSumBasis_repr_apply_mk (x : FixedPoints.subalgebra R R[K] Gal(K/F)) (i : K) :
    (classSumBasis F R K).repr x (ConjRootClass.mk F i) = x.val.coeff i :=
  rfl

@[simp]
theorem classSumBasis_repr_apply_zero (x : FixedPoints.subalgebra R R[K] Gal(K/F)) :
    (classSumBasis F R K).repr x 0 = x.val.coeff 0 :=
  rfl

open Classical in
theorem coeff_classSumBasis (c : ConjRootClass F K) (i : K) :
    (classSumBasis F R K c : R[K]).coeff i = if ConjRootClass.mk F i = c then 1 else 0 := by
  rw [← classSumBasis_repr_apply_mk, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

open Classical in
theorem coe_classSumBasis (c : ConjRootClass F K) :
    (classSumBasis F R K c : R[K]) = ∑ i ∈ c.carrier.toFinset, AddMonoidAlgebra.single i 1 := by
  ext i
  simp [coeff_classSumBasis, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, ConjRootClass.mem_carrier]

theorem coeff_coe_mul_classSumBasis_zero
    (x : FixedPoints.subalgebra R R[K] Gal(K/F)) (c : ConjRootClass F K) :
    (x * classSumBasis F R K c : R[K]).coeff 0 =
      (classSumBasis F R K).repr x (-c) * c.carrier.ncard := by
  rw [coe_classSumBasis, mul_sum, AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_mul_single_apply, zero_add, mul_one]
  classical
  calc
    _ = ∑ a ∈ c.carrier, (classSumBasis F R K).repr x (-c) := by
      refine sum_congr rfl fun a ha ↦ ?_
      rw [← classSumBasis_repr_apply_mk, ← ConjRootClass.mk_neg,
        ConjRootClass.mem_carrier.mp (Set.mem_toFinset.mp ha)]
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

open Classical in
theorem lift_eq_sum_classSumBasis_repr (A : Type*) [Semiring A] [Algebra R A]
    (φ : Multiplicative K →* A) (x : FixedPoints.subalgebra R R[K] Gal(K/F)) :
    AddMonoidAlgebra.lift R A K φ x =
      ((classSumBasis F R K).repr x).sum fun c xc ↦ xc • ∑ a ∈ c.carrier, φ (.ofAdd a) := by
  conv_lhs => rw [← (classSumBasis F R K).linearCombination_repr x]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, coe_classSumBasis, map_sum]

end classSumBasis

variable {ι : Type*} [Fintype ι]

theorem exists_ne_zero_lift_eq_zero {K S : Type*}
    [Field K] [Semiring S] [Algebra K S]
    (φ : Multiplicative K →* S)
    (u' : ι → K) (u'_inj : Function.Injective u')
    (v' : ι → K) (v0 : v' ≠ 0)
    (h : ∑ i : ι, algebraMap K S (v' i) * φ (.ofAdd (u' i)) = 0) :
    ∃ (f : K[K]), f ≠ 0 ∧ AddMonoidAlgebra.lift _ _ _ φ f = 0 := by
  refine ⟨(AddMonoidAlgebra.ofCoeff <| Finsupp.equivFunOnFinite.symm v').mapDomain u', ?_, ?_⟩
  · rw [← AddMonoidAlgebra.mapDomain_zero u', (AddMonoidAlgebra.mapDomain_injective u'_inj).ne_iff]
    simpa [Finsupp.ext_iff, funext_iff] using v0
  · rw [AddMonoidAlgebra.lift_apply, ← h, AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.sum_mapDomain_index_inj u'_inj]
    simp [Finsupp.sum_fintype, Algebra.smul_def]

open Classical in
theorem exists_sum_conjRootClass_eq_zero {F K S : Type*}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Normal F K] [CharZero F]
    [Semiring S] [Algebra F S]
    (φ : Multiplicative K →* S)
    (x : FixedPoints.subalgebra F F[K] Gal(K/F)) (x0 : x ≠ 0)
    (hx : AddMonoidAlgebra.lift F _ _ φ x = 0) :
    ∃ v : ConjRootClass F K →₀ F, v 0 ≠ 0 ∧
      Finsupp.linearCombination F
        (fun c : ConjRootClass F K ↦ ∑ x ∈ c.carrier, φ (.ofAdd x)) v = 0 := by
  rw [← (classSumBasis F F K).repr.injective.ne_iff, map_zero, Finsupp.ne_iff] at x0
  obtain ⟨i, hi⟩ := x0
  refine ⟨(classSumBasis F F K).repr (x * classSumBasis F F K (-i)), ?_, ?_⟩
  · rw [classSumBasis_repr_apply_zero, Subalgebra.coe_mul, coeff_coe_mul_classSumBasis_zero,
      neg_neg, mul_ne_zero_iff_left hi, Nat.cast_ne_zero]
    exact (-i).carrier_nonempty.ncard_pos.ne'
  · rw [Finsupp.linearCombination_apply, ← lift_eq_sum_classSumBasis_repr, Subalgebra.coe_mul,
      map_mul, hx, zero_mul]

open Polynomial

open Classical in
theorem exists_sum_conjRootClass_eq_add_sum_map_aroots (A : Type*) {R F K S : Type*}
    [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra F K] [FiniteDimensional F K] [Normal F K] [CharZero F]
    [Field S] [Algebra K S] [Algebra F S] [IsScalarTower F K S] [Algebra A S]
    [IsScalarTower A F S] [CommSemiring R] [Module R S]
    (φ : Multiplicative S →* S) (v : ConjRootClass F K →₀ R) :
    ∃ w : A[X] →₀ R, (∀ p ∈ w.support, p.eval 0 ≠ 0) ∧
      (v.sum fun c vc ↦ vc • ∑ x ∈ c.carrier,
          φ.comp (algebraMap K S).toAddMonoidHom.toMultiplicative (.ofAdd x)) =
        v 0 • 1 + w.sum (fun p c ↦ c • ((p.aroots S).map fun x => φ (.ofAdd x)).sum) := by
  refine ⟨(v.erase 0).mapDomain
    fun c ↦ IsLocalization.integerNormalization (nonZeroDivisors A) c.minpoly, ?_, ?_⟩
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
    rw [← coeff_zero_eq_eval_zero, Ne, IsFractionRing.coeff_integerNormalization_eq_zero_iff]
    have hc0 : c ≠ 0 := Finset.ne_of_mem_erase (by simpa only [Finsupp.support_erase] using hc)
    simpa only [← coeff_zero_eq_aeval_zero', map_eq_zero, ConjRootClass.mk_zero] using
      mt (ConjRootClass.aeval_minpoly_iff (0 : K) c).mp hc0.symm
  · rw [← Finsupp.add_sum_erase' v 0 _ (by simp),
      Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    congr 1
    · simp
    · refine sum_congr rfl fun c _hc ↦ ?_
      dsimp
      rw [IsFractionRing.aroots_integerNormalization, ← c.splits_minpoly.map_aroots_algebraMap,
        c.aroots_minpoly_eq_carrier_val]
      simp

/-- The algebraic part of the proof of the Lindemann-Weierstrass theorem: a nontrivial relation
`∑ i, v i * φ (u i) = 0` (e.g. `φ = exp`) with `ℚ`-algebraic `v i` and pairwise distinct
`ℚ`-algebraic `u i` yields a relation with integer coefficients and a nonzero constant term, in
which `φ` only appears summed over all roots of integer polynomials not vanishing at `0`.
This is the form in which replacing `φ` by an integer polynomial gives integers (up to a power of
the leading coefficient), by the theory of symmetric polynomials. -/
theorem exists_add_sum_map_aroots_eq_zero {S : Type*} [Field S] [CharZero S] [IsAlgClosed S]
    (φ : Multiplicative S →* S)
    (u : ι → S) (hu : ∀ i, IsIntegral ℚ (u i)) (u_inj : Function.Injective u)
    (v : ι → S) (hv : ∀ i, IsIntegral ℚ (v i)) (v0 : v ≠ 0)
    (h : ∑ i, v i * φ (.ofAdd <| u i) = 0) :
    ∃ (w : ℤ), w ≠ 0 ∧ ∃ (w' : ℤ[X] →₀ ℤ), (∀ p ∈ w'.support, p.eval 0 ≠ 0) ∧
      w + w'.sum (fun p c ↦ c • ((p.aroots S).map (φ <| .ofAdd ·)).sum) = 0 := by
  classical
  let s := Set.range u ∪ Set.range v
  have hs : ∀ x ∈ s, IsIntegral ℚ x := by simp [s, or_imp, forall_and, hu, hv]
  let E := IntermediateField.adjoin ℚ (s : Set S)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin hs
  let K := IntermediateField.normalClosure ℚ E S
  have hK : IsNormalClosure ℚ E K :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure fun _ ↦ IsAlgClosed.splits _
  have : Normal ℚ K := hK.normal
  have mem_K {x : S} (hx : x ∈ s) : x ∈ K :=
    IntermediateField.le_normalClosure E (IntermediateField.subset_adjoin ℚ _ hx)
  let u' : ι → K := fun i ↦ ⟨u i, mem_K (by simp [s])⟩
  let v' : ι → K := fun i ↦ ⟨v i, mem_K (by simp [s])⟩
  obtain ⟨f, f0, hf⟩ : ∃ (f : K[K]), f ≠ 0 ∧
    AddMonoidAlgebra.lift _ _ _
      (φ.comp (algebraMap K S).toAddMonoidHom.toMultiplicative) f = 0 := by
    refine exists_ne_zero_lift_eq_zero _ u' ?_ v' ?_ ?_
    · exact fun i j hij ↦ u_inj (Subtype.mk.inj hij)
    · exact fun h ↦ v0 congr(($h ·))
    · simpa [u', v']
  open scoped AlgebraMonoidAlgebra in
  let A := FixedPoints.subalgebra ℚ ℚ[K] Gal(K/ℚ)
  have : Algebra.IsIntegral A ℚ[K] := Algebra.IsInvariant.isIntegral A ℚ[K] Gal(K/ℚ)
  have : Algebra.IsIntegral A K[K] := Algebra.IsIntegral.trans ℚ[K]
  obtain ⟨f, f0, hf⟩ := (Algebra.IsIntegral.isIntegral (R := A) f).isAlgebraic
    |>.exists_ne_zero_map_algebraMap_eq_zero _ f0 hf
  rw [Subalgebra.algebraMap_def, AddMonoidAlgebra.algebraMap_def, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AddMonoidAlgebra.lift_mapRingHom_algebraMap] at hf
  obtain ⟨v, v0, hv⟩ := exists_sum_conjRootClass_eq_zero _ f f0 hf
  obtain ⟨b, hb, v', hbv, hv'⟩ := IsFractionRing.exists_linearCombination_eq_zero ℤ _ v hv
  obtain ⟨w', hw', h⟩ := exists_sum_conjRootClass_eq_add_sum_map_aroots ℤ φ v'
  refine ⟨v' 0, fun h0 ↦ v0 ?_, w', hw', ?_⟩
  · have := hbv 0
    rw [h0, map_zero, eq_comm, smul_eq_zero] at this
    exact this.resolve_left (nonZeroDivisors.ne_zero hb)
  · rwa [Finsupp.linearCombination_apply, h, zsmul_one] at hv'

end LindemannWeierstrass
end

/- ===== Mathlib.NumberTheory.Transcendental.Lindemann.Basic ===== -/
/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/



/-
# The Lindemann-Weierstrass theorem

The Lindemann-Weierstrass theorem has two classical formulations:

* if `α₁, …, αₙ` are algebraic numbers that are linearly independent over `ℚ`, then
  `exp α₁, …, exp αₙ` are algebraically independent over `ℚ` (equivalently, over the field of
  algebraic numbers);
* if `α₁, …, αₙ` are pairwise distinct algebraic numbers, then
  `exp α₁, …, exp αₙ` are linearly independent over the field of algebraic numbers
  (Baker's formulation).

We prove the second formulation and deduce the first from it, along with
classical consequences such as the transcendence of `e` and `π`.

## Main results

* `Complex.linearIndependent_exp`: the exponentials of pairwise distinct algebraic numbers are
  linearly independent over the field of algebraic numbers.
* `Complex.algebraicIndependent_exp`: the exponentials of `ℚ`-linearly independent algebraic
  numbers are algebraically independent over the field of algebraic numbers.
* `Complex.transcendental_exp`: `exp a` is transcendental for every nonzero algebraic number `a`.
* `Complex.transcendental_log`: `log u` is transcendental for every algebraic number `u`,
  unless `log u = 0`.
* `Complex.transcendental_e`: `e` is transcendental.
* `Real.transcendental_pi`: `π` is transcendental.

## Proof outline

The proof of `Complex.linearIndependent_exp` is based on
[Jacobson, *Basic Algebra I, 4.12*][jacobson1974]. Suppose by contradiction that
`∑ i, v i * exp (u i) = 0`, where the `u i` are pairwise distinct algebraic numbers and the `v i`
are algebraic numbers that are not all zero.

1. *Algebraic reduction* (`LindemannWeierstrass.exists_add_sum_map_aroots_eq_zero`, in
   `Mathlib.NumberTheory.Transcendental.Lindemann.AlgebraicPart`). Using Galois invariance in a
   group algebra, one obtains a relation with integer coefficients, a nonzero constant term `w`,
   and `exp` appearing only summed over all complex roots of polynomials `p : ℤ[X]` with nonzero
   constant coefficient.
2. *Analytic estimate* (`LindemannWeierstrass.exp_polynomial_approx`, in
   `Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart`). Let `P` be the product of
   these `p`. There is a constant `c` such that for every sufficiently large prime `q` there exist
   an integer `n` not divisible by `q` and a polynomial `g : ℤ[X]` with
   `‖n * exp r - q * g.aeval r‖ ≤ c ^ q / (q - 1)!` for all complex roots `r` of `P`.
3. *Conclusion*. Scale the relation from step 1 by `n` and a suitable power of the leading
   coefficient `k` of `P`, and replace each `n * exp x` with `q * g.aeval x`. By the fundamental
   theorem of symmetric polynomials, this produces an integer, which is congruent to a power of `k`
   times `n * w` modulo `q`, hence not divisible by `q` once `q` exceeds `|k|` and `|w|`. On the
   other hand, since the scaled relation is `0`, this integer is a combination of the errors bounded
   in step 2, so its absolute value is less than `1` for large `q`, a contradiction.

## References

* [Jacobson, *Basic Algebra I, 4.12*][jacobson1974]
-/


open scoped Nat

open Complex Finset Polynomial

variable {ι : Type*}

namespace Complex

theorem linearIndependent_exp (u : ι → ℂ) (hu : ∀ i, IsAlgebraic ℚ (u i)) (u_inj : u.Injective) :
    LinearIndependent (integralClosure ℚ ℂ) fun i ↦ exp (u i) := by
  -- Start of proof of theorem 4.22 (Jacobson, p. 281).
  refine linearIndependent_iff_finset_linearIndependent.mpr fun s ↦
    Fintype.linearIndependent_iff.mpr fun v h ↦ ?_
  -- Assume v is not identically zero.
  by_contra v0
  -- This implies we have a similar sum `w + ∑ p, w' p • ∑ u ∈ p.aroots ℂ, exp u = 0` where
  -- `w` and `w' p` are integers, `w ≠ 0`, and the `p` in the support of `w'` are integral
  -- polynomials with nonzero constant coefficients.
  obtain ⟨w, w0, w'', p0, h⟩ :=
    LindemannWeierstrass.exists_add_sum_map_aroots_eq_zero (ι := s)
      expMonoidHom (u ·) (hu · |>.isIntegral) (u_inj.comp Subtype.val_injective)
      (v ·) (v · |>.prop) (by simpa [funext_iff] using v0) (by simpa [Algebra.smul_def] using h)
  simp_rw [expMonoidHom_apply, toAdd_ofAdd] at h
  let p : w''.support → ℤ[X] := Subtype.val
  let w' := w'' ∘ p
  -- Let `P` be the product of the `p j`, which has a nonzero constant coefficient as well.
  let P := ∏ j, p j
  have P0 : P.eval 0 ≠ 0 := by
    dsimp only [P]; rw [eval_prod, prod_ne_zero_iff]; exact fun ⟨p, hp⟩ _ => p0 p hp
  have P0' : P ≠ 0 := by intro h; simp [h] at P0
  have mem_aroots {j x} (hx : x ∈ (p j).aroots ℂ) : x ∈ P.aroots ℂ := by
    rw [mem_aroots', Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int] at hx ⊢
    rw [map_prod]
    exact ⟨P0', prod_eq_zero (mem_univ _) hx.2⟩
  replace h : ↑w + ∑ j, w' j • (((p j).aroots ℂ).map exp).sum = 0 := by
    rwa [Finsupp.sum, ← Finset.sum_coe_sort] at h
  -- The following roughly matches Jacobson, p. 286.
  -- Let `k` be the leading coefficient of `P`, i.e. the product of those of the `p j`.
  let k := P.leadingCoeff
  have k0 : k ≠ 0 := leadingCoeff_ne_zero.mpr P0'
  have sz_h (j) : (p j).leadingCoeff ∣ k :=
    leadingCoeff_dvd_leadingCoeff (dvd_prod_of_mem _ (mem_univ j))
  -- Now there exists a constant `c : ℝ`, such that for each prime `p > |P₀|` we have `nₚ : ℤ` and
  -- `gₚ : ℤ[X]` such that
  -- * `p` does not divide `nₚ`
  -- * `deg(gₚ) ≤ p * deg(f) - 1` (`≤ p * deg(f)` is sufficient)
  -- * all complex roots `r` of `P` satisfy `|nₚ * exp r - p * gₚ(r)| ≤ c ^ p / (p - 1)!`
  obtain ⟨c, hc'⟩ := LindemannWeierstrass.exp_polynomial_approx P P0
  -- Let `L` be the sum of the coefficient norms, weighted by the number of roots.
  let L := ∑ j, ‖w' j‖ * ((p j).aroots ℂ).card
  -- Now there exists a sufficiently large prime `q` such that
  -- `L * (‖k‖ ^ P.natDegree * c) ^ q / (q - 1)! < 1`.
  let N := max (P.eval 0).natAbs (max k.natAbs w.natAbs)
  obtain ⟨q, hqN, prime_q, hq⟩ : ∃ q : ℕ, N < q ∧ Nat.Prime q ∧
      L * (‖k‖ ^ P.natDegree * c) ^ q / (q - 1)! < 1 := by
    have (x : ℝ) : Filter.Tendsto (fun n ↦ x ^ n / (n - 1)!) .atTop (nhds 0) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      simpa [pow_succ', mul_div_assoc] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop x).const_mul x
    simpa only [Nat.succ_le_iff, mul_div_assoc] using
      Filter.Frequently.forall_exists_of_atTop
        ((Filter.frequently_atTop.mpr Nat.exists_infinite_primes).and_eventually <|
          Filter.Tendsto.eventually_lt_const (u := 1) (by simp)
            ((this (‖k‖ ^ P.natDegree * c)).const_mul L))
        (N + 1)
  -- And this `q` is in particular large enough to apply `hc'`.
  obtain ⟨n, hn, gp, hgp, hc⟩ := hc' q (by order) prime_q
  replace hgp : gp.natDegree ≤ P.natDegree * q := by rw [mul_comm]; exact hgp.trans tsub_le_self
  clear hc'
  let t := P.natDegree * q
  -- Now `k` is a nonzero integer such that for every `j`,
  -- `k ^ t * ∑ u ∈ (p j).aroots ℂ, gp u` is an integer.
  -- Let `sz` be the vector such that `sz j` is that corresponding integer.
  choose sz hsz using fun j ↦
    pow_smul_sum_map_aroots_aeval_mem_range_algebraMap (A := ℂ)
      (p j) gp k t (sz_h j) hgp (IsAlgClosed.splits _)
  replace hsz : k ^ t • ∑ j, w' j • (((p j).aroots ℂ).map fun x => gp.aeval x).sum =
      algebraMap ℤ ℂ (∑ j, w' j • sz j) := by
    simp_rw [smul_sum, smul_comm (k ^ t), ← hsz, map_sum, map_zsmul]
  -- Then `k ^ t * n * w + q * ∑ j, w' j • sz j
  --  = k ^ t • (∑ j, w' j • ∑ u ∈ (p j).aroots ℂ, q • gp u - n • exp u))`.
  have H' := calc
    ((k ^ t * n * w + q * ∑ j, w' j • sz j : ℤ) : ℂ)
    _ = k ^ t • (n • (w : ℂ) +
          q • ∑ j, w' j • (((p j).aroots ℂ).map fun x => gp.aeval x).sum) := by
      rw [smul_add, smul_comm (k ^ t) q, hsz]
      simp [mul_assoc]
    _ = k ^ t •
        (q • ∑ j, w' j • (((p j).aroots ℂ).map fun x => gp.aeval x).sum -
          n • ∑ j, w' j • (((p j).aroots ℂ).map fun x => exp x).sum) := by
      rw [← eq_neg_iff_add_eq_zero] at h
      rw [h, smul_neg, neg_add_eq_sub]
    _ = k ^ t •
          (∑ j, w' j • (((p j).aroots ℂ).map fun x => q • gp.aeval x).sum -
            ∑ j, w' j • (((p j).aroots ℂ).map fun x => n • exp x).sum) := by
      simp_rw [smul_sum, Multiset.smul_sum, Multiset.map_map, Function.comp,
        smul_comm n, smul_comm q]
    _ = k ^ t • ∑ j, w' j • (((p j).aroots ℂ).map fun x =>
                        q • gp.aeval x - n • exp x).sum := by
      simp only [← smul_sub, ← sum_sub_distrib, ← Multiset.sum_map_sub]
  -- And, as we've taken `q` sufficiently large, `‖k ^ t * n * w + q * ∑ j, w' j • sz j‖ < 1`.
  have H := calc
    ‖((k ^ t * n * w + q * ∑ j, w' j • sz j : ℤ) : ℂ)‖
    _ = ‖k ^ t • ∑ j, w' j • (((p j).aroots ℂ).map fun x => q • gp.aeval x - n • exp x).sum‖ := by
      rw [H']
    _ = ‖k ^ t‖ * ‖∑ j, w' j • (((p j).aroots ℂ).map fun x => q • gp.aeval x - n • exp x).sum‖ := by
      rw [norm_smul]
    _ ≤ ‖k ^ t‖ * ∑ j, ‖w' j‖ *
        (Multiset.map (fun x ↦ ‖q • (aeval x) gp - n • cexp x‖) ((p j).aroots ℂ)).sum := by
      grw [norm_sum_le]
      simp_rw [norm_smul]
      gcongr
      grw [norm_multiset_sum_le]
      rw [Multiset.map_map, Function.comp_def]
    _ ≤ ‖k ^ t‖ * ∑ j, ‖w' j‖ * (((p j).aroots ℂ).map fun _ => c ^ q / ↑(q - 1)!).sum := by
      gcongr
      refine Multiset.sum_map_le_sum_map _ _ fun x hx => ?_
      rw [norm_sub_rev]
      exact hc (mem_aroots hx)
    _ = L * (‖k‖ ^ P.natDegree * c) ^ q / (q - 1)! := by
      simp_rw [norm_pow, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
        ← mul_assoc, ← sum_mul]
      ring
    _ < 1 := hq
  -- The left-hand side is an integer with norm less than one, so is zero. Since the second term
  -- is a multiple of `q`, so is the first term.
  rw [norm_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at H
  replace H : q ∣ (k ^ t * n * w).natAbs := by
    rw [← Int.ofNat_dvd_left, ← Int.dvd_add_self_mul, H]
    exact dvd_zero _
  -- But `q` is prime and divides none of the factors, so we have our contradiction.
  simp_rw [Int.natAbs_mul, prime_q.dvd_mul, Int.natAbs_pow] at H
  obtain (H | H) | H := H
  · order [Nat.le_of_dvd (Int.natAbs_pos.mpr k0) <| prime_q.dvd_of_dvd_pow H]
  · rw [← Int.ofNat_dvd_left] at H
    contradiction
  · order [Nat.le_of_dvd (Int.natAbs_pos.mpr w0) H]

theorem algebraicIndependent_exp (u : ι → integralClosure ℚ ℂ) (hu : LinearIndependent ℕ u) :
    AlgebraicIndependent (integralClosure ℚ ℂ) fun i ↦ exp (u i) := by
  rw [algebraicIndependent_iff]
  intro p hp
  simp_rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← Algebra.smul_def, ← exp_nsmul,
    ← exp_sum] at hp
  norm_cast at hp
  apply AddMonoidAlgebra.ext
  apply linearIndependent_iff.mp (linearIndependent_exp (fun e ↦ ↑(e.linearCombination _ u))
    (by simp [isAlgebraic_iff_isIntegral, ← mem_integralClosure_iff, SetLike.coe_mem]) _)
  exacts [hp, Subtype.val_injective.comp hu]

theorem transcendental_exp {a : ℂ} (a0 : a ≠ 0) (ha : IsAlgebraic ℤ a) :
    Transcendental ℤ (exp a) := by
  intro h
  let expa : integralClosure ℚ ℂ := ⟨_, (h.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral⟩
  have hli := linearIndependent_exp ![a, 0]
    (by simp [ha.extendScalars (algebraMap ℤ ℚ).injective_int, isAlgebraic_zero])
    (by simpa [Subtype.ext_iff])
  have := Fintype.linearIndependent_iff.mp hli ![1, -expa] (by simp [expa, Algebra.smul_def])
  simp at this

theorem transcendental_e : Transcendental ℤ (exp 1) :=
  transcendental_exp one_ne_zero isAlgebraic_one

theorem transcendental_log {u : ℂ} (hu0 : Complex.log u ≠ 0) (hu : IsAlgebraic ℤ u) :
    Transcendental ℤ (Complex.log u) := by
  intro h
  have := transcendental_exp hu0 h
  rw [Complex.exp_log (by aesop)] at this
  contradiction

end Complex

theorem Real.transcendental_pi : Transcendental ℤ Real.pi := by
  intro h
  have hpi : IsAlgebraic ℤ (Real.pi : ℂ) := by
    simpa only [coe_algebraMap] using h.algebraMap (A := ℂ)
  have hexp := transcendental_exp (a := Real.pi * I) (by simp [Real.pi_ne_zero])
    (hpi.mul Complex.isIntegral_int_I.isAlgebraic)
  simp [Transcendental, isAlgebraic_one.neg] at hexp

/-- Hermite-Lindemann: for `z : ℂ` with `1 ≤ ‖z‖`, `z` and `Complex.exp z` cannot both be
algebraic over `ℚ`. -/
theorem OMA.solution : OMA.R_Schanuel_schanuel_conjecture_R1_H2_R2.H1 := by
  intro z hz hz_alg hexp_alg
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hz
    linarith
  exact Complex.transcendental_exp hz0 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hz_alg)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hexp_alg)
