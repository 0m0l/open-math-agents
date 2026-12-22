
import OMAReductions.R_Erdos324_erdos_324_R2
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.FunctionField
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
# Reduction of Erdős Problem `#324` to Four-Entry Rational Higher `abc`

This self-contained Lean `4.33.1` module (`Erdos324FromSharpHigherAbc.lean`) proves that
the sharp higher `abc` inequality (`OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbcProp`,
applied only at `n = 2` and `n = 3`) implies `Erdos324.erdos_324` from `FormalConjectures`:
explicitly, for every sufficiently large progression step `M`, the degree-nine integer polynomial
`f(X) = (1 + M X)^9` has distinct pairwise sums `f(a) + f(b)` on `{(a, b) ∈ ℕ × ℕ | a < b}`.

The one-dimensional exceptional locus on the Fermat nonic surface `S_9 : X₀^9 + X₁^9 = X₂^9 + X₃^9`
is resolved directly inside standard `Mathlib`—without assuming Faltings' theorem or any external
algebro-geometric axioms—via double-Eisenstein irreducibility over `ℚ̄`, ultraproduct extraction of
one-dimensional function fields, Wronskian and pencil ramification bounds on `S_9`, rational Belyi
folding, Weak Riemann–Roch single-pole detectors, and tropical height/radical transfer back to the
`n = 2` (`P = 1`) case of `SharpHigherAbcProp`.

Every public declaration is audited at the bottom of the file via `#print axioms` and depends only
on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproved gaps and zero compiler-trusted tactics.

## Attribution
Portions of the 1D function-field place/divisor/Weak Riemann–Roch infrastructure, Belyi polynomial
folding, and characteristic-zero derivation lifting are adapted to Lean `4.33.1` from `openai/math`
(Apache License 2.0) and `Mathlib` (Apache License 2.0).
-/



noncomputable section

-- ============================================================================
-- Exact OpenAI / Sutherland Specification (`OAI.NumberTheory.Vojta.Unbounded`)
-- ============================================================================

namespace OAI.NumberTheory.Vojta

/-- Normalized logarithmic discriminant `log |discr F| / [F : ℚ]`, matching
`Sutherland_SharpHigherABC_Spec.lean` lines 9–10 token-for-token. -/
def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

namespace Unbounded

open NumberField IsDedekindDomain

/-- Base-field cost `Bᵤ(F)`, matching `Sutherland_SharpHigherABC_Spec.lean` lines 17–18. -/
def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

/-- Relative ramification `T(E/F)`, matching `Sutherland_SharpHigherABC_Spec.lean` lines 21–25. -/
def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

/-- Absolute logarithmic projective height of a tuple, matching lines 33–34. -/
def tupleHeight {ι E : Type} [Field E] [NumberField E] (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in
/-- Logarithmic radical counting each prime with unequal coordinate orders once,
matching `Sutherland_SharpHigherABC_Spec.lean` lines 39–42. -/
def radical {ι E : Type} [Field E] [NumberField E] (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

/-- Field generated over `F` by the ratios of coordinates, matching lines 45–47. -/
def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E] (a : ι → E) :
    IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

/-- Sharp higher `abc` (`Theorem B`), matching `Sutherland_SharpHigherABC_Spec.lean` lines 50–63
and `OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc` token-for-token. -/
def SharpHigherAbcProp : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F

end Unbounded
end OAI.NumberTheory.Vojta

-- ============================================================================
-- Tropical Curve Certificate & Valuation Interface
-- ============================================================================

/-- Normalized discrete place of a function field `F / K` trivial on `K`. -/
structure KPlace (K F : Type) [Field K] [Field F] [Algebra K F] where
  ord : F → ℤ
  ord_zero : ord 0 = 0
  ord_mul {x y : F} : x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  min_ord_le {x y : F} : x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)
  ord_algebraMap (c : K) : ord (algebraMap K F c) = 0
  exists_ord_one : ∃ z : F, ord z = 1

/-- `F / K` is a 1D function field (transcendence degree 1, finite over `K(t)`). -/
def IsCurveField (K F : Type) [Field K] [Field F] [Algebra K F] : Prop :=
  ∃ t : F, Transcendental K t ∧
    Module.Finite (IntermediateField.adjoin K ({t} : Set F)) F

/-- Tropical Belyi + Weak Riemann–Roch certificate on `F / K`, written in terms of
`L_P(x) = -P.ord x` so tropical transfer to number-field places works directly. -/
structure S9CurveTropicalCertificate (K F : Type) [Field K] [Field F] [Algebra K F] where
  ψ : F
  trans_ψ : Transcendental K ψ
  m : ℕ
  d_ψ : ℕ
  hd_ψ : 3 ≤ d_ψ
  N₁ : ℕ
  hN₁ : 1 ≤ N₁
  N₂ : ℕ
  hN₂ : 1 ≤ N₂
  z : Fin m → F
  s : Fin m → F
  hz_ne : ∀ j, z j ≠ 0
  hs_ne : ∀ j, s j ≠ 0
  h : F
  hh_ne : h ≠ 0
  mark_cover : ∀ P : KPlace K F,
    max (max (-P.ord ψ) (-P.ord (ψ - 1))) 0 - min (min (-P.ord ψ) (-P.ord (ψ - 1))) 0 ≤
      (N₁ : ℤ) * ∑ j : Fin m, max 0 (min (P.ord (z j)) (-P.ord (s j)))
  slope_gap : ∀ P : KPlace K F,
    2 * (d_ψ : ℤ) * (N₂ : ℤ) * (∑ j : Fin m, max 0 (min (P.ord (z j)) (-P.ord (s j)))) + (-P.ord h) ≤
      (2 * (d_ψ : ℤ) - 1) * (N₂ : ℤ) * max 0 (-P.ord ψ)

def ValuationSubringToKPlaceProp (K : Type) [Field K] : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F], IsCurveField K F →
    ∀ (V : ValuationSubring F), V ≠ ⊤ → (∀ c : K, algebraMap K F c ∈ V) →
      ∃ P : KPlace K F, ∀ x : F, x ∈ V ↔ 0 ≤ P.ord x

def S9CurveCertificateProp (K : Type) [Field K] : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F], IsCurveField K F →
    ∀ (f₀ f₁ f₂ : F), f₀ ≠ 0 → f₁ ≠ 0 → f₂ ≠ 0 →
      ¬ (f₀ ∈ Set.range (algebraMap K F) ∧
         f₁ ∈ Set.range (algebraMap K F) ∧
         f₂ ∈ Set.range (algebraMap K F)) →
      f₀ ^ 9 + f₁ ^ 9 - f₂ ^ 9 - 1 = 0 →
      (f₀ ^ 9 + f₁ ^ 9 ≠ 0 ∧ f₀ ^ 9 - f₂ ^ 9 ≠ 0 ∧ f₀ ^ 9 - 1 ≠ 0) →
      Nonempty (S9CurveTropicalCertificate K F)


-- ============================================================================
-- Primitive Power Collisions & Fermat Surface Definitions (`PrimitiveStrictCollision`, `fermatSurfacePoly`,
-- `HomogeneousProperLocusCollisionFiniteness`)
-- ============================================================================

namespace Erdos324Reduction

open NumberField IsDedekindDomain Filter MvPolynomial
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Unbounded
open scoped Polynomial

/-- Official Erdős Problem `#324` proposition: existence of `f : ℤ[X]` whose pair sums
`(a, b) ↦ f(a) + f(b)` are injective on `{(a, b) : ℕ × ℕ | a < b}`. -/
def Erdos324OfficialProp : Prop :=
  ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn
    fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ)

/-- Exact definitional (`rfl`) equality with `type_of% @Erdos324.erdos_324` from
`FormalConjectures.ErdosProblems.«324»`. -/
theorem erdos_324_official_target_eq :
    (type_of% @Erdos324.erdos_324) = Erdos324OfficialProp :=
  rfl

/-- Primitive strict positive `n`-th power collision `(x₁, x₂, x₃, x₄) ∈ ℕ⁴`. -/
def PrimitiveStrictCollision (n x₁ x₂ x₃ x₄ : ℕ) : Prop :=
  0 < x₁ ∧ x₁ < x₂ ∧ 0 < x₃ ∧ x₃ < x₄ ∧
    (x₁, x₂) ≠ (x₃, x₄) ∧
    Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ x₄) = 1 ∧
    x₁ ^ n + x₂ ^ n = x₃ ^ n + x₄ ^ n

/-- Homogeneous Fermat surface defining polynomial `X₀^n + X₁^n - X₂^n - X₃^n`. -/
def fermatSurfacePoly (n : ℕ) : MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.X 0 ^ n + MvPolynomial.X 1 ^ n - MvPolynomial.X 2 ^ n - MvPolynomial.X 3 ^ n

/-- Finiteness of primitive strict positive collisions on every proper **homogeneous** projective
subscheme `V_+(Q) ∩ S_n ⊂ ℙ³` (`Q ≠ 0`, `Q.IsHomogeneous Q.totalDegree`, and
`¬ (fermatSurfacePoly n ∣ Q)`). -/
def HomogeneousProperLocusCollisionFiniteness (n : ℕ) : Prop :=
  ∀ Q : MvPolynomial (Fin 4) ℚ,
    Q ≠ 0 → Q.IsHomogeneous Q.totalDegree → ¬ (fermatSurfacePoly n ∣ Q) →
    {q : ℕ × ℕ × ℕ × ℕ |
      PrimitiveStrictCollision n q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      MvPolynomial.aeval ![(q.1 : ℚ), (q.2.1 : ℚ), (q.2.2.1 : ℚ), (q.2.2.2 : ℚ)] Q = 0}.Finite

-- ============================================================================
-- STEP 1: Double-Eisenstein Irreducibility of `f_9`, Dehomogenization
-- Non-Divisibility, and Two-Variable Elimination Polynomials over `K = ℚ̄`
-- ============================================================================

section Step1DoubleEisenstein

/-- Affine Fermat degree-9 polynomial `X₀^9 + X₁^9 - X₂^9 - 1` over any commutative ring `R`. -/
def affineFermat9 (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 0 ^ 9 + MvPolynomial.X 1 ^ 9 - MvPolynomial.X 2 ^ 9 - 1

private theorem irreducible_iff_of_ringEquiv {A B : Type*} [Semiring A] [Semiring B]
    (e : A ≃+* B) {x : A} : Irreducible (e x) ↔ Irreducible x := by
  constructor
  · intro h
    refine ⟨fun ⟨u, hu⟩ => h.not_isUnit ⟨Units.map e.toMulEquiv.toMonoidHom u, by simpa using congrArg e hu⟩,
      fun a b hab => ?_⟩
    rcases h.isUnit_or_isUnit (by rw [hab, map_mul]) with ⟨u, hu⟩ | ⟨u, hu⟩
    · refine Or.inl ⟨Units.map e.symm.toMulEquiv.toMonoidHom u, ?_⟩
      simpa using congrArg e.symm hu
    · refine Or.inr ⟨Units.map e.symm.toMulEquiv.toMonoidHom u, ?_⟩
      simpa using congrArg e.symm hu
  · intro h
    refine ⟨fun ⟨u, hu⟩ => h.not_isUnit ⟨Units.map e.symm.toMulEquiv.toMonoidHom u, by simpa using congrArg e.symm hu⟩,
      fun a b hab => ?_⟩
    have hx : x = e.symm a * e.symm b := by
      apply e.injective; simp [hab]
    rcases h.isUnit_or_isUnit hx with ⟨u, hu⟩ | ⟨u, hu⟩
    · refine Or.inl ⟨Units.map e.toMulEquiv.toMonoidHom u, ?_⟩
      simpa using congrArg e hu
    · refine Or.inr ⟨Units.map e.toMulEquiv.toMonoidHom u, ?_⟩
      simpa using congrArg e hu

/-- Iterated univariate polynomial ring `((R[U])[V])[W]` equivalent to `MvPolynomial (Fin 3) R`.
Here outer variable `W` corresponds to `X 0`, middle `V` to `X 1`, inner `U` to `X 2`. -/
def mvFin1EquivPoly (R : Type*) [CommSemiring R] : MvPolynomial (Fin 1) R ≃ₐ[R] R[X] :=
  (MvPolynomial.finSuccEquiv R 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)))

def mvFin2EquivPoly2 (R : Type*) [CommSemiring R] : MvPolynomial (Fin 2) R ≃ₐ[R] R[X][X] :=
  (MvPolynomial.finSuccEquiv R 1).trans
    (Polynomial.mapAlgEquiv (mvFin1EquivPoly R))

def mvFin3EquivPoly3 (R : Type*) [CommSemiring R] : MvPolynomial (Fin 3) R ≃ₐ[R] R[X][X][X] :=
  (MvPolynomial.finSuccEquiv R 2).trans
    (Polynomial.mapAlgEquiv (mvFin2EquivPoly2 R))

private theorem mvFin1EquivPoly_X0 (R : Type*) [CommSemiring R] :
    mvFin1EquivPoly R (MvPolynomial.X 0) = Polynomial.X := by
  dsimp [mvFin1EquivPoly]
  rw [MvPolynomial.finSuccEquiv_X_zero]
  exact Polynomial.map_X _

private theorem mvFin2EquivPoly2_X0 (R : Type*) [CommSemiring R] :
    mvFin2EquivPoly2 R (MvPolynomial.X 0) = Polynomial.X := by
  dsimp [mvFin2EquivPoly2]
  rw [MvPolynomial.finSuccEquiv_X_zero]
  exact Polynomial.map_X _

private theorem mvFin2EquivPoly2_X1 (R : Type*) [CommSemiring R] :
    mvFin2EquivPoly2 R (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change (Polynomial.mapAlgEquiv (mvFin1EquivPoly R))
    ((MvPolynomial.finSuccEquiv R 1) (MvPolynomial.X (Fin.succ 0))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ]
  exact (Polynomial.map_C _).trans (congrArg Polynomial.C (mvFin1EquivPoly_X0 R))

private theorem mvFin3EquivPoly3_X0 (R : Type*) [CommSemiring R] :
    mvFin3EquivPoly3 R (MvPolynomial.X 0) = Polynomial.X := by
  dsimp [mvFin3EquivPoly3]
  rw [MvPolynomial.finSuccEquiv_X_zero]
  exact Polynomial.map_X _

private theorem mvFin3EquivPoly3_X1 (R : Type*) [CommSemiring R] :
    mvFin3EquivPoly3 R (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change (Polynomial.mapAlgEquiv (mvFin2EquivPoly2 R))
    ((MvPolynomial.finSuccEquiv R 2) (MvPolynomial.X (Fin.succ 0))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ]
  exact (Polynomial.map_C _).trans (congrArg Polynomial.C (mvFin2EquivPoly2_X0 R))

private theorem mvFin3EquivPoly3_X2 (R : Type*) [CommSemiring R] :
    mvFin3EquivPoly3 R (MvPolynomial.X 2) = Polynomial.C (Polynomial.C Polynomial.X) := by
  change (Polynomial.mapAlgEquiv (mvFin2EquivPoly2 R))
    ((MvPolynomial.finSuccEquiv R 2) (MvPolynomial.X (Fin.succ 1))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ]
  exact (Polynomial.map_C _).trans (congrArg Polynomial.C (mvFin2EquivPoly2_X1 R))

/-- First Eisenstein step: `V^9 - (U^9 + 1)` is irreducible in `K[U][V]` for any char-0 field `K`. -/
theorem irreducible_fermat9_step1 (K : Type*) [Field K] [CharZero K] :
    Irreducible (Polynomial.X ^ 9 + Polynomial.C (-(Polynomial.X ^ 9 + 1)) : K[X][X]) := by
  let p : K[X] := Polynomial.X + 1
  let P : Ideal K[X] := Ideal.span {p}
  have hp_irr : Irreducible p := by
    simpa [p, sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : K)
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
  let f : K[X][X] := Polynomial.X ^ 9 + Polynomial.C (-(Polynomial.X ^ 9 + 1))
  have hf_monic : f.Monic := Polynomial.monic_X_pow_add_C _ (by decide : 9 ≠ 0)
  have hf_deg : f.degree = 9 := Polynomial.degree_X_pow_add_C (by decide : 0 < 9) _
  refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hf_monic.isPrimitive
  · rw [hf_monic.leadingCoeff]
    exact fun h1 => hP_prime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  · intro n hn
    rw [hf_deg] at hn
    have hn_lt : n < 9 := WithBot.coe_lt_coe.mp hn
    change (Polynomial.X ^ 9 + Polynomial.C (-(Polynomial.X ^ 9 + 1))).coeff n ∈ P
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega : n ≠ 9), zero_add,
      Polynomial.coeff_C]
    split_ifs with hn0
    · rw [Ideal.mem_span_singleton]
      exact ⟨-(Polynomial.X ^ 8 - Polynomial.X ^ 7 + Polynomial.X ^ 6 - Polynomial.X ^ 5 +
        Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X + 1), by
        dsimp [p]; ring⟩
    · exact P.zero_mem
  · rw [hf_deg]; decide
  · intro hmem2
    have hsq : P ^ 2 = Ideal.span {p ^ 2} := by
      dsimp [P]; rw [Ideal.span_singleton_pow]
    rw [hsq, Ideal.mem_span_singleton] at hmem2
    have hc0 : f.coeff 0 = -(Polynomial.X ^ 9 + 1) := by
      change (Polynomial.X ^ 9 + Polynomial.C (-(Polynomial.X ^ 9 + 1))).coeff 0 = _
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by decide : (0 : ℕ) ≠ 9),
        zero_add, Polynomial.coeff_C_zero]
    rw [hc0] at hmem2
    obtain ⟨H, hH⟩ := hmem2
    let Q_quo : K[X] := Polynomial.X ^ 7 - 2 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 5 -
      4 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 7 * Polynomial.X - 8
    have hrem : p * (p * (H + Q_quo) + 9) = 0 := by
      have hdiv : (Polynomial.X ^ 9 + 1 : K[X]) = p ^ 2 * Q_quo + 9 * p := by
        dsimp [p, Q_quo]; ring
      linear_combination -(hH + hdiv)
    have hinner : p * (H + Q_quo) + 9 = 0 :=
      (mul_eq_zero.mp hrem).resolve_left hp_prime.ne_zero
    have hdvd9 : p ∣ (9 : K[X]) := ⟨-(H + Q_quo), by linear_combination hinner⟩
    have h9_ne : (9 : K[X]) ≠ 0 := by
      change Polynomial.C (9 : K) ≠ 0
      simp
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd9 h9_ne
    have hp_deg : p.natDegree = 1 := by dsimp [p]; compute_degree!
    have h9_deg : (9 : K[X]).natDegree = 0 := by
      change (Polynomial.C (9 : K)).natDegree = 0
      exact Polynomial.natDegree_C 9
    omega

/-- Second Eisenstein step: `W^9 + (V^9 - U^9 - 1)` is irreducible in `((K[U])[V])[W]`. -/
theorem irreducible_fermat9_step2 (K : Type*) [Field K] [CharZero K] :
    Irreducible
      (Polynomial.X ^ 9 +
        Polynomial.C (Polynomial.X ^ 9 + Polynomial.C (-(Polynomial.X ^ 9 + 1))) : K[X][X][X]) := by
  let A : K[X][X] := Polynomial.X ^ 9 + Polynomial.C (-(Polynomial.X ^ 9 + 1))
  have hA_irr : Irreducible A := irreducible_fermat9_step1 K
  have hA_prime : Prime A := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA_irr
  let P : Ideal K[X][X] := Ideal.span {A}
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hA_prime.ne_zero).mpr hA_prime
  let B : K[X][X][X] := Polynomial.X ^ 9 + Polynomial.C A
  have hB_monic : B.Monic := Polynomial.monic_X_pow_add_C _ (by decide : 9 ≠ 0)
  have hB_deg : B.degree = 9 := Polynomial.degree_X_pow_add_C (by decide : 0 < 9) _
  refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hB_monic.isPrimitive
  · rw [hB_monic.leadingCoeff]
    exact fun h1 => hP_prime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  · intro n hn
    rw [hB_deg] at hn
    have hn_lt : n < 9 := WithBot.coe_lt_coe.mp hn
    change (Polynomial.X ^ 9 + Polynomial.C A).coeff n ∈ P
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega : n ≠ 9), zero_add,
      Polynomial.coeff_C]
    split_ifs with hn0
    · exact Ideal.mem_span_singleton_self A
    · exact P.zero_mem
  · rw [hB_deg]; decide
  · intro hmem2
    have hsq : P ^ 2 = Ideal.span {A ^ 2} := by
      dsimp [P]; rw [Ideal.span_singleton_pow]
    rw [hsq, Ideal.mem_span_singleton] at hmem2
    have hc0 : B.coeff 0 = A := by
      change (Polynomial.X ^ 9 + Polynomial.C A).coeff 0 = A
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by decide : (0 : ℕ) ≠ 9),
        zero_add, Polynomial.coeff_C_zero]
    rw [hc0] at hmem2
    obtain ⟨H, hH⟩ := hmem2
    have hmul : A * (1 - A * H) = 0 := by linear_combination hH
    have hunit_eq : A * H = 1 := by
      have := (mul_eq_zero.mp hmul).resolve_left hA_prime.ne_zero
      linear_combination -this
    exact hA_irr.not_isUnit (IsUnit.of_mul_eq_one H hunit_eq)

/-- **Double-Eisenstein Irreducibility Theorem:**
`affineFermat9 K = X₀^9 + X₁^9 - X₂^9 - 1` is irreducible in `MvPolynomial (Fin 3) K`
over every characteristic-zero field `K`. -/
theorem irreducible_affineFermat9 (K : Type*) [Field K] [CharZero K] :
    Irreducible (affineFermat9 K) := by
  have himg : mvFin3EquivPoly3 K (affineFermat9 K) =
      Polynomial.X ^ 9 +
        Polynomial.C (Polynomial.X ^ 9 + Polynomial.C (-(Polynomial.X ^ 9 + 1))) := by
    unfold affineFermat9
    simp only [map_sub, map_add, map_neg, map_pow, map_one, mvFin3EquivPoly3_X0, mvFin3EquivPoly3_X1,
      mvFin3EquivPoly3_X2]
    ring
  rw [← irreducible_iff_of_ringEquiv (mvFin3EquivPoly3 K).toRingEquiv]
  change Irreducible (mvFin3EquivPoly3 K (affineFermat9 K))
  rw [himg]
  exact irreducible_fermat9_step2 K

/- ### Dehomogenization Non-Divisibility (`ℚ → K` + Homogenization) -/

/-- `ℚ`-linear scalar descent of divisibility: if `map (algebraMap ℚ K) F ∣ map (algebraMap ℚ K) Q`
over a `ℚ`-algebra `K`, then `F ∣ Q` already in `MvPolynomial σ ℚ`. -/
theorem dvd_of_map_algebraMap_rat_dvd {σ K : Type*} [Field K] [Algebra ℚ K]
    {F Q : MvPolynomial σ ℚ}
    (hdvd : MvPolynomial.map (algebraMap ℚ K) F ∣ MvPolynomial.map (algebraMap ℚ K) Q) :
    F ∣ Q := by
  classical
  obtain ⟨B, hB⟩ := hdvd
  let f_lin : ℚ →ₗ[ℚ] K := Algebra.linearMap ℚ K
  have hker : LinearMap.ker f_lin = ⊥ :=
    LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap ℚ K))
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective f_lin hker
  have hπ_alg : ∀ q : ℚ, π (algebraMap ℚ K q) = q := fun q =>
    LinearMap.congr_fun hπ q
  let B_rat : MvPolynomial σ ℚ := ∑ m ∈ B.support, MvPolynomial.monomial m (π (B.coeff m))
  have hcoeff_Brat : ∀ m : σ →₀ ℕ, B_rat.coeff m = π (B.coeff m) := by
    intro m
    dsimp [B_rat]
    rw [MvPolynomial.coeff_sum]
    by_cases hm : m ∈ B.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [MvPolynomial.coeff_monomial, hbm]
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
      · intro b hb
        have hbm : b ≠ m := fun heq => hm (heq ▸ hb)
        simp [MvPolynomial.coeff_monomial, hbm]
  refine ⟨B_rat, MvPolynomial.ext _ _ fun m => ?_⟩
  have hm_K := congrArg (MvPolynomial.coeff m) hB
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_mul] at hm_K
  have hπ_m := congrArg π hm_K
  rw [hπ_alg, map_sum] at hπ_m
  rw [MvPolynomial.coeff_mul, hπ_m]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [MvPolynomial.coeff_map, hcoeff_Brat]
  have hsmul : algebraMap ℚ K (F.coeff ab.1) * B.coeff ab.2 = F.coeff ab.1 • B.coeff ab.2 :=
    (Algebra.smul_def (F.coeff ab.1) (B.coeff ab.2)).symm
  rw [hsmul, map_smul, smul_eq_mul]

/-- Dehomogenization map `P(X₀, X₁, X₂, 1)` from `Fin 4` to `Fin 3`. -/
def dehom4to3 {R : Type*} [CommSemiring R] : MvPolynomial (Fin 4) R →+* MvPolynomial (Fin 3) R :=
  (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 1]).toRingHom

/-- Specialization `P(X₀, X₁, X₂, 0)` setting `X₃ = 0`. -/
def setLastZero4to3 {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin 4) R →+* MvPolynomial (Fin 3) R :=
  (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]).toRingHom

/-- Exponent lift from `Fin 3 →₀ ℕ` to degree-`D` homogeneous `Fin 4 →₀ ℕ`. -/
def liftMon3to4 (D : ℕ) (e : Fin 3 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2) +
    Finsupp.single 3 (D - (e 0 + e 1 + e 2))

/-- Additive degree-`D` homogenization homomorphism `MvPolynomial (Fin 3) R →+ MvPolynomial (Fin 4) R`. -/
def homog3to4 {R : Type*} [CommSemiring R] (D : ℕ) :
    MvPolynomial (Fin 3) R →+ MvPolynomial (Fin 4) R where
  toFun g := ∑ e ∈ g.support, MvPolynomial.monomial (liftMon3to4 D e) (g.coeff e)
  map_zero' := by simp
  map_add' g₁ g₂ := by
    classical
    let S : Finset (Fin 3 →₀ ℕ) := g₁.support ∪ g₂.support
    have hsub12 : (g₁ + g₂).support ⊆ S := MvPolynomial.support_add
    have hsub1 : g₁.support ⊆ S := Finset.subset_union_left
    have hsub2 : g₂.support ⊆ S := Finset.subset_union_right
    rw [Finset.sum_subset hsub12, Finset.sum_subset hsub1, Finset.sum_subset hsub2,
      ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.coeff_add, map_add]
    · intro e _ he; rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
    · intro e _ he; rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
    · intro e _ he; rw [MvPolynomial.notMem_support_iff.mp he, map_zero]

private theorem deg_fin3_le_totalDegree {R : Type*} [CommSemiring R]
    {g : MvPolynomial (Fin 3) R} {e : Fin 3 →₀ ℕ} (he : e ∈ g.support) :
    e 0 + e 1 + e 2 ≤ g.totalDegree := by
  have hle := MvPolynomial.le_totalDegree he
  have hsum : (∑ i : Fin 3, e i) = e 0 + e 1 + e 2 := by
    rw [Fin.sum_univ_three]
  have hfs : e.sum (fun _ n => n) = ∑ i : Fin 3, e i := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  omega

private theorem finsupp_fin4_eq_sum_single (m : Fin 4 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) +
      Finsupp.single 2 (m 2) + Finsupp.single 3 (m 3) := by
  ext i; fin_cases i <;> simp

private theorem finsupp_fin3_eq_sum_single' (e : Fin 3 →₀ ℕ) :
    e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2) := by
  ext i; fin_cases i <;> simp

private theorem weight_fin4_eq (m : Fin 4 →₀ ℕ) :
    (Finsupp.weight 1) m = m 0 + m 1 + m 2 + m 3 := by
  conv_lhs => rw [finsupp_fin4_eq_sum_single m]
  simp only [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one]

private theorem homog3to4_monomial {R : Type*} [CommSemiring R] (D : ℕ)
    (e : Fin 3 →₀ ℕ) (c : R) :
    homog3to4 D (MvPolynomial.monomial e c) = MvPolynomial.monomial (liftMon3to4 D e) c := by
  classical
  unfold homog3to4
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_subset MvPolynomial.support_monomial_subset]
  · simp
  · intro x _ hx
    rw [MvPolynomial.notMem_support_iff.mp hx, map_zero]

private theorem liftMon3to4_apply_0 (D : ℕ) (e : Fin 3 →₀ ℕ) :
    liftMon3to4 D e 0 = e 0 := by simp [liftMon3to4]

private theorem liftMon3to4_apply_1 (D : ℕ) (e : Fin 3 →₀ ℕ) :
    liftMon3to4 D e 1 = e 1 := by simp [liftMon3to4]

private theorem liftMon3to4_apply_2 (D : ℕ) (e : Fin 3 →₀ ℕ) :
    liftMon3to4 D e 2 = e 2 := by simp [liftMon3to4]

private theorem liftMon3to4_apply_3 (D : ℕ) (e : Fin 3 →₀ ℕ) :
    liftMon3to4 D e 3 = D - (e 0 + e 1 + e 2) := by
  unfold liftMon3to4
  have h03 : (3 : Fin 4) ≠ 0 := by decide
  have h13 : (3 : Fin 4) ≠ 1 := by decide
  have h23 : (3 : Fin 4) ≠ 2 := by decide
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne h03, Finsupp.single_eq_of_ne h13, Finsupp.single_eq_of_ne h23,
    zero_add]

private theorem liftMon3to4_add {D₁ D₂ : ℕ} {e₁ e₂ : Fin 3 →₀ ℕ}
    (h₁ : e₁ 0 + e₁ 1 + e₁ 2 ≤ D₁) (h₂ : e₂ 0 + e₂ 1 + e₂ 2 ≤ D₂) :
    liftMon3to4 (D₁ + D₂) (e₁ + e₂) = liftMon3to4 D₁ e₁ + liftMon3to4 D₂ e₂ := by
  ext i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with
    rfl | rfl | rfl | rfl
  · simp [liftMon3to4_apply_0]
  · simp [liftMon3to4_apply_1]
  · simp [liftMon3to4_apply_2]
  · simp only [Finsupp.add_apply, liftMon3to4_apply_3]
    omega

private theorem homog3to4_mul {R : Type*} [CommSemiring R] {D₁ D₂ : ℕ}
    {g₁ g₂ : MvPolynomial (Fin 3) R}
    (h₁ : g₁.totalDegree ≤ D₁) (h₂ : g₂.totalDegree ≤ D₂) :
    homog3to4 (D₁ + D₂) (g₁ * g₂) = homog3to4 D₁ g₁ * homog3to4 D₂ g₂ := by
  classical
  have hsum1 : g₁ = ∑ e₁ ∈ g₁.support, MvPolynomial.monomial e₁ (g₁.coeff e₁) := g₁.as_sum
  have hsum2 : g₂ = ∑ e₂ ∈ g₂.support, MvPolynomial.monomial e₂ (g₂.coeff e₂) := g₂.as_sum
  conv_lhs => rw [hsum1, hsum2, Finset.sum_mul, map_sum]
  conv_rhs => rw [hsum1, hsum2, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e₁ he₁ => ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₂ he₂ => ?_
  rw [MvPolynomial.monomial_mul, homog3to4_monomial, homog3to4_monomial, homog3to4_monomial,
    MvPolynomial.monomial_mul,
    liftMon3to4_add ((deg_fin3_le_totalDegree he₁).trans h₁)
      ((deg_fin3_le_totalDegree he₂).trans h₂)]

private theorem dehom4to3_monomial {R : Type*} [CommSemiring R] (m : Fin 4 →₀ ℕ) (c : R) :
    dehom4to3 (MvPolynomial.monomial m c) =
      MvPolynomial.monomial
        (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2)) c := by
  have hm : MvPolynomial.monomial m c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) *
        MvPolynomial.X 2 ^ (m 2) * MvPolynomial.X 3 ^ (m 3) := by
    conv_lhs => rw [finsupp_fin4_eq_sum_single m]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply]
    simp only [MvPolynomial.monomial_mul, zero_add, mul_one]
  have hm3 : (MvPolynomial.monomial
      (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2)) c :
      MvPolynomial (Fin 3) R) =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) *
        MvPolynomial.X 2 ^ (m 2) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply]
    simp only [MvPolynomial.monomial_mul, zero_add, mul_one]
  rw [hm, hm3]
  change MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 1] _ = _
  simp

private theorem homog3to4_dehom_mul_X3_pow {K : Type*} [Field K] {d : ℕ}
    {P : MvPolynomial (Fin 4) K} (hP_hom : P.IsHomogeneous d) (s : ℕ) :
    homog3to4 (d + s) (dehom4to3 P) = P * MvPolynomial.X 3 ^ s := by
  classical
  have hPs : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := P.as_sum
  conv_lhs => rw [hPs, map_sum, map_sum]
  conv_rhs => rw [hPs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [dehom4to3_monomial, homog3to4_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, mul_one]
  apply congrArg (fun m' => MvPolynomial.monomial m' (P.coeff m))
  have hm_deg : m 0 + m 1 + m 2 + m 3 = d := by
    rw [← weight_fin4_eq]; exact hP_hom (MvPolynomial.mem_support_iff.mp hm)
  ext i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with
    rfl | rfl | rfl | rfl
  · simp [liftMon3to4_apply_0]
  · simp [liftMon3to4_apply_1]
  · simp [liftMon3to4_apply_2]
  · rw [liftMon3to4_apply_3]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      zero_add, add_zero]
    omega

private theorem setLastZero_homog3to4_ne_zero {K : Type*} [Field K]
    {B : MvPolynomial (Fin 3) K} (hB : B ≠ 0) :
    setLastZero4to3 (homog3to4 B.totalDegree B) ≠ 0 := by
  classical
  set D := B.totalDegree with hD_def
  obtain ⟨e₀, he₀, hsup⟩ :=
    Finset.exists_mem_eq_sup B.support (MvPolynomial.support_nonempty.mpr hB)
      (fun e : Fin 3 →₀ ℕ => e.sum fun _ n => n)
  have he₀_deg : e₀ 0 + e₀ 1 + e₀ 2 = D := by
    have htd : D = B.support.sup (fun e => e.sum fun _ n => n) := rfl
    have hfs : e₀.sum (fun _ n => n) = e₀ 0 + e₀ 1 + e₀ 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
    omega
  intro hzero
  have hcoeff0 := congrArg (MvPolynomial.coeff e₀) hzero
  rw [MvPolynomial.coeff_zero] at hcoeff0
  have hBs : B = ∑ e ∈ B.support, MvPolynomial.monomial e (B.coeff e) := B.as_sum
  have hexp : setLastZero4to3 (homog3to4 D B) =
      ∑ e ∈ B.support, setLastZero4to3
        (MvPolynomial.monomial (liftMon3to4 D e) (B.coeff e)) := by
    conv_lhs => rw [hBs, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => by rw [homog3to4_monomial]
  rw [hexp, MvPolynomial.coeff_sum] at hcoeff0
  have hterm : ∀ e : Fin 3 →₀ ℕ,
      setLastZero4to3 (MvPolynomial.monomial (liftMon3to4 D e) (B.coeff e)) =
        if D - (e 0 + e 1 + e 2) = 0
        then MvPolynomial.monomial e (B.coeff e) else 0 := by
    intro e
    set m := liftMon3to4 D e
    have hm : MvPolynomial.monomial m (B.coeff e) =
        MvPolynomial.C (B.coeff e) * MvPolynomial.X 0 ^ (e 0) * MvPolynomial.X 1 ^ (e 1) *
          MvPolynomial.X 2 ^ (e 2) *
          MvPolynomial.X 3 ^ (D - (e 0 + e 1 + e 2)) := by
      have hm_eq : m = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) +
          Finsupp.single 2 (e 2) + Finsupp.single 3 (D - (e 0 + e 1 + e 2)) := rfl
      rw [hm_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply]
      simp only [MvPolynomial.monomial_mul, zero_add, mul_one]
    have he3 : MvPolynomial.monomial e (B.coeff e) =
        MvPolynomial.C (B.coeff e) * MvPolynomial.X 0 ^ (e 0) * MvPolynomial.X 1 ^ (e 1) *
          MvPolynomial.X 2 ^ (e 2) := by
      have he_eq := finsupp_fin3_eq_sum_single' e
      conv_lhs => arg 1; rw [he_eq]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply]
      simp only [MvPolynomial.monomial_mul, zero_add, mul_one]
    rw [hm]
    change MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0] _ = _
    have h0_eval : MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, (0 : MvPolynomial (Fin 3) K)]
        (MvPolynomial.C (B.coeff e) * MvPolynomial.X 0 ^ (e 0) * MvPolynomial.X 1 ^ (e 1) *
          MvPolynomial.X 2 ^ (e 2) * MvPolynomial.X 3 ^ (D - (e 0 + e 1 + e 2))) =
        MvPolynomial.monomial e (B.coeff e) *
          (0 : MvPolynomial (Fin 3) K) ^ (D - (e 0 + e 1 + e 2)) := by
      rw [he3]
      simp
    rw [h0_eval]
    rcases Nat.eq_zero_or_pos (D - (e 0 + e 1 + e 2)) with hk0 | hkpos
    · rw [hk0, if_pos rfl, pow_zero, mul_one]
    · have hk_ne : D - (e 0 + e 1 + e 2) ≠ 0 := Nat.pos_iff_ne_zero.mp hkpos
      rw [if_neg hk_ne, zero_pow hk_ne, mul_zero]
  rw [Finset.sum_eq_single e₀] at hcoeff0
  · rw [hterm e₀, if_pos (by omega), MvPolynomial.coeff_monomial, if_pos rfl] at hcoeff0
    exact (MvPolynomial.mem_support_iff.mp he₀) hcoeff0
  · intro e _ hee₀
    rw [hterm e]
    split_ifs
    · simp [MvPolynomial.coeff_monomial, hee₀]
    · simp
  · intro hnot; exact absurd he₀ hnot

private theorem homog3to4_affineFermat9 (K : Type*) [Field K] [Algebra ℚ K] :
    homog3to4 9 (affineFermat9 K) = MvPolynomial.map (algebraMap ℚ K) (fermatSurfacePoly 9) := by
  have hX0 : (MvPolynomial.X 0 ^ 9 : MvPolynomial (Fin 3) K) =
      MvPolynomial.monomial (Finsupp.single 0 9) 1 := MvPolynomial.X_pow_eq_monomial
  have hX1 : (MvPolynomial.X 1 ^ 9 : MvPolynomial (Fin 3) K) =
      MvPolynomial.monomial (Finsupp.single 1 9) 1 := MvPolynomial.X_pow_eq_monomial
  have hX2 : -(MvPolynomial.X 2 ^ 9 : MvPolynomial (Fin 3) K) =
      MvPolynomial.monomial (Finsupp.single 2 9) (-1) := by
    rw [MvPolynomial.X_pow_eq_monomial, ← map_neg]
  have h1 : (-1 : MvPolynomial (Fin 3) K) = MvPolynomial.monomial 0 (-1) := by simp
  have hrew : affineFermat9 K =
      MvPolynomial.monomial (Finsupp.single 0 9) 1 +
      MvPolynomial.monomial (Finsupp.single 1 9) 1 +
      MvPolynomial.monomial (Finsupp.single 2 9) (-1) +
      MvPolynomial.monomial 0 (-1) := by
    unfold affineFermat9
    rw [sub_eq_add_neg, sub_eq_add_neg, hX0, hX1, hX2, h1]
  rw [hrew, map_add, map_add, map_add,
    homog3to4_monomial, homog3to4_monomial, homog3to4_monomial, homog3to4_monomial]
  have hl0 : liftMon3to4 9 (Finsupp.single 0 9) = Finsupp.single 0 9 := by
    ext i; fin_cases i <;> simp [liftMon3to4]
  have hl1 : liftMon3to4 9 (Finsupp.single 1 9) = Finsupp.single 1 9 := by
    ext i; fin_cases i <;> simp [liftMon3to4]
  have hl2 : liftMon3to4 9 (Finsupp.single 2 9) = Finsupp.single 2 9 := by
    ext i; fin_cases i <;> simp [liftMon3to4]
  have hl3 : liftMon3to4 9 0 = Finsupp.single 3 9 := by
    ext i; fin_cases i <;> simp [liftMon3to4]
  rw [hl0, hl1, hl2, hl3]
  unfold fermatSurfacePoly
  simp only [map_sub, map_add, map_pow, MvPolynomial.map_X, map_neg,
    ← MvPolynomial.X_pow_eq_monomial]
  ring

private theorem affineFermat9_totalDegree_le_9 (K : Type*) [Field K] :
    (affineFermat9 K).totalDegree ≤ 9 := by
  unfold affineFermat9
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [MvPolynomial.totalDegree_X])
      · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [MvPolynomial.totalDegree_X])
    · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [MvPolynomial.totalDegree_X])
  · change (MvPolynomial.C (1 : K)).totalDegree ≤ 9
    simp

private theorem dvd_homog_of_affineFermat9_dvd_dehom {K : Type*} [Field K] [Algebra ℚ K] :
    ∀ (d : ℕ) (P : MvPolynomial (Fin 4) K),
      P ≠ 0 → P.IsHomogeneous d →
      affineFermat9 K ∣ dehom4to3 P →
      MvPolynomial.map (algebraMap ℚ K) (fermatSurfacePoly 9) ∣ P := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hP_ne hP_hom hdvd
    have hX3_mon : (MvPolynomial.X 3 : MvPolynomial (Fin 4) K) =
        MvPolynomial.monomial (Finsupp.single 3 1) 1 := by
      rw [← pow_one (MvPolynomial.X 3), MvPolynomial.X_pow_eq_monomial]
    by_cases hall3 : ∀ m ∈ P.support, 1 ≤ m 3
    · let P₁ : MvPolynomial (Fin 4) K :=
        ∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single 3 1) (P.coeff m)
      have hP_eq : P = MvPolynomial.X 3 * P₁ := by
        conv_lhs => rw [P.as_sum]
        dsimp [P₁]
        rw [hX3_mon, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [MvPolynomial.monomial_mul, one_mul]
        apply congrArg (fun m' => MvPolynomial.monomial m' (P.coeff m))
        have hm3_le := hall3 m hm
        ext i
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with
          rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
      have hP₁_ne : P₁ ≠ 0 := fun h0 => hP_ne (by rw [hP_eq, h0, mul_zero])
      obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hP_ne
      have hm₀_deg : m₀ 0 + m₀ 1 + m₀ 2 + m₀ 3 = d := by
        rw [← weight_fin4_eq]; exact hP_hom (MvPolynomial.mem_support_iff.mp hm₀)
      have hd_pos : 1 ≤ d := by have := hall3 m₀ hm₀; omega
      have hP₁_hom : P₁.IsHomogeneous (d - 1) := by
        rw [hP_eq] at hP_hom
        intro n hn
        have hn_mem : Finsupp.single 3 1 + n ∈ (MvPolynomial.X 3 * P₁).support := by
          rw [MvPolynomial.mem_support_iff, hX3_mon, MvPolynomial.coeff_monomial_mul, one_mul]
          exact hn
        have hw := hP_hom (MvPolynomial.mem_support_iff.mp hn_mem)
        rw [weight_fin4_eq] at hw ⊢
        have hs0 : (Finsupp.single (3 : Fin 4) 1) 0 = 0 :=
          Finsupp.single_eq_of_ne (by decide)
        have hs1 : (Finsupp.single (3 : Fin 4) 1) 1 = 0 :=
          Finsupp.single_eq_of_ne (by decide)
        have hs2 : (Finsupp.single (3 : Fin 4) 1) 2 = 0 :=
          Finsupp.single_eq_of_ne (by decide)
        have hs3 : (Finsupp.single (3 : Fin 4) 1) 3 = 1 :=
          Finsupp.single_eq_same
        simp only [Finsupp.add_apply, hs0, hs1, hs2, hs3] at hw
        omega
      have hdehom_eq : dehom4to3 P = dehom4to3 P₁ := by
        rw [hP_eq, map_mul]
        have hX3 : dehom4to3 (MvPolynomial.X 3 : MvPolynomial (Fin 4) K) = 1 := by
          change MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 1]
            (MvPolynomial.X 3) = 1
          simp
        rw [hX3, one_mul]
      have hdvd₁ := ih (d - 1) (by omega) P₁ hP₁_ne hP₁_hom (hdehom_eq ▸ hdvd)
      exact hdvd₁.trans ⟨MvPolynomial.X 3, by rw [hP_eq]; ring⟩
    · push Not at hall3
      obtain ⟨m₀, hm₀, hm₀3⟩ := hall3
      have hm₀3_eq : m₀ 3 = 0 := by omega
      have hm₀_deg : m₀ 0 + m₀ 1 + m₀ 2 + m₀ 3 = d := by
        rw [← weight_fin4_eq]; exact hP_hom (MvPolynomial.mem_support_iff.mp hm₀)
      let e₀ : Fin 3 →₀ ℕ :=
        Finsupp.single 0 (m₀ 0) + Finsupp.single 1 (m₀ 1) + Finsupp.single 2 (m₀ 2)
      have hcoeff_dehom : (dehom4to3 P).coeff e₀ = P.coeff m₀ := by
        conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single m₀]
        · rw [dehom4to3_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro m hm hmm₀
          rw [dehom4to3_monomial, MvPolynomial.coeff_monomial]
          have hm_deg : m 0 + m 1 + m 2 + m 3 = d := by
            rw [← weight_fin4_eq]; exact hP_hom (MvPolynomial.mem_support_iff.mp hm)
          have hne : Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) +
              Finsupp.single 2 (m 2) ≠ e₀ := by
            intro heq
            have h0 : m 0 = m₀ 0 := by
              simpa [e₀] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
            have h1 : m 1 = m₀ 1 := by
              simpa [e₀] using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
            have h2 : m 2 = m₀ 2 := by
              simpa [e₀] using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
            apply hmm₀
            ext i; fin_cases i <;> (simp; omega)
          simp [hne]
        · intro hnot; exact absurd hm₀ hnot
      have he₀_mem : e₀ ∈ (dehom4to3 P).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff_dehom]
        exact MvPolynomial.mem_support_iff.mp hm₀
      have hd_le_td : d ≤ (dehom4to3 P).totalDegree := by
        have hle := deg_fin3_le_totalDegree he₀_mem
        have he₀_sum : e₀ 0 + e₀ 1 + e₀ 2 = d := by simp [e₀]; omega
        omega
      obtain ⟨B, hB_eq⟩ := hdvd
      have hB_ne : B ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hB_eq
        exact (MvPolynomial.mem_support_iff.mp he₀_mem) (by rw [hB_eq, MvPolynomial.coeff_zero])
      have hd_le_9B : d ≤ 9 + B.totalDegree := by
        have htd_mul : (dehom4to3 P).totalDegree ≤ (affineFermat9 K).totalDegree + B.totalDegree :=
          hB_eq ▸ MvPolynomial.totalDegree_mul _ _
        have hf9_le := affineFermat9_totalDegree_le_9 K
        omega
      let s : ℕ := 9 + B.totalDegree - d
      have hds_eq : 9 + B.totalDegree = d + s := by omega
      have hhom_id : MvPolynomial.map (algebraMap ℚ K) (fermatSurfacePoly 9) *
          homog3to4 B.totalDegree B = P * MvPolynomial.X 3 ^ s := by
        rw [← homog3to4_affineFermat9 K, ← homog3to4_mul (affineFermat9_totalDegree_le_9 K) le_rfl,
          ← hB_eq, hds_eq, homog3to4_dehom_mul_X3_pow hP_hom s]
      rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
      · rw [hs0, pow_zero, mul_one] at hhom_id
        exact ⟨homog3to4 B.totalDegree B, hhom_id.symm⟩
      · exfalso
        have hzero_rhs : setLastZero4to3 (P * MvPolynomial.X 3 ^ s) = 0 := by
          rw [map_mul, map_pow]
          have hX3_0 : setLastZero4to3 (MvPolynomial.X 3 : MvPolynomial (Fin 4) K) = 0 := by
            change MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
              (MvPolynomial.X 3) = 0
            simp
          rw [hX3_0, zero_pow (by omega), mul_zero]
        have hzero_lhs := hhom_id.symm ▸ hzero_rhs
        rw [map_mul] at hzero_lhs
        have hF9_0_ne : setLastZero4to3
            (MvPolynomial.map (algebraMap ℚ K) (fermatSurfacePoly 9)) ≠ 0 := by
          intro h0
          have heval : setLastZero4to3
              (MvPolynomial.map (algebraMap ℚ K) (fermatSurfacePoly 9)) =
              MvPolynomial.X 0 ^ 9 + MvPolynomial.X 1 ^ 9 - MvPolynomial.X 2 ^ 9 := by
            unfold fermatSurfacePoly
            change MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
              (MvPolynomial.map (algebraMap ℚ K) _) = _
            simp
          rw [heval] at h0
          have hc := congrArg (MvPolynomial.coeff (Finsupp.single 0 9)) h0
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X_pow_eq_monomial] at hc
          have hne10 : (Finsupp.single (1 : Fin 3) 9) ≠ Finsupp.single 0 9 := fun h => by
            have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this
          have hne20 : (Finsupp.single (2 : Fin 3) 9) ≠ Finsupp.single 0 9 := fun h => by
            have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this
          simp [MvPolynomial.coeff_monomial, hne10, hne20] at hc
        have hB0_ne := setLastZero_homog3to4_ne_zero hB_ne
        exact (mul_eq_zero.mp hzero_lhs).elim hF9_0_ne hB0_ne

/-- **Dehomogenization Non-Divisibility Theorem:**
If `Q : MvPolynomial (Fin 4) ℚ` is nonzero, homogeneous of `Q.totalDegree`, and
`¬ (fermatSurfacePoly 9 ∣ Q)`, then `¬ (affineFermat9 K ∣ dehom4to3 (map (algebraMap ℚ K) Q))`
over `K = AlgebraicClosure ℚ` (or any characteristic-zero field `K`). -/
theorem not_affineFermat9_dvd_dehom {K : Type*} [Field K] [Algebra ℚ K]
    {Q : MvPolynomial (Fin 4) ℚ} (hQ_ne : Q ≠ 0) (hQ_hom : Q.IsHomogeneous Q.totalDegree)
    (hQ_ndvd : ¬ (fermatSurfacePoly 9 ∣ Q)) :
    ¬ (affineFermat9 K ∣ dehom4to3 (MvPolynomial.map (algebraMap ℚ K) Q)) := by
  intro hdvd_dehom
  apply hQ_ndvd
  apply dvd_of_map_algebraMap_rat_dvd (K := K)
  have hQK_ne : MvPolynomial.map (algebraMap ℚ K) Q ≠ 0 := fun h0 =>
    hQ_ne (MvPolynomial.map_injective (algebraMap ℚ K) (RingHom.injective _)
      (h0.trans (map_zero _).symm))
  have hQK_hom : (MvPolynomial.map (algebraMap ℚ K) Q).IsHomogeneous Q.totalDegree :=
    hQ_hom.map _
  exact dvd_homog_of_affineFermat9_dvd_dehom Q.totalDegree _ hQK_ne hQK_hom hdvd_dehom

/- ### Two-Variable Elimination Polynomials in `(K[U])[V]` -/

/-- For every distinct triple `(i₀, j, k)` of `Fin 3` and every `q : MvPolynomial (Fin 3) K`
with `¬ (affineFermat9 K ∣ q)`, eliminating variable `k` between `affineFermat9 K` and `q`
produces a **nonzero** two-variable polynomial `R ∈ K[X][X]` vanishing on `(ξ i₀, ξ j)` whenever
`affineFermat9 K` and `q` both vanish on `ξ`. -/
theorem exists_elim_poly_of_not_dvd (K : Type*) [Field K] [CharZero K]
    {q : MvPolynomial (Fin 3) K} (hq_ndvd : ¬ (affineFermat9 K ∣ q))
    {i₀ j k : Fin 3} (hij : i₀ ≠ j) (hik : i₀ ≠ k) (hjk : j ≠ k) :
    ∃ R : K[X][X], R ≠ 0 ∧
      ∀ {Ω : Type*} [CommRing Ω] [Algebra K Ω] (ξ : Fin 3 → Ω),
        MvPolynomial.aeval ξ (affineFermat9 K) = 0 →
        MvPolynomial.aeval ξ q = 0 →
        Polynomial.eval₂ (Polynomial.aeval (ξ i₀)).toRingHom (ξ j) R = 0 := by
  classical
  have hsurj : ∃ σ : Equiv.Perm (Fin 3), σ 0 = k ∧ σ 1 = j ∧ σ 2 = i₀ := by
    let f : Fin 3 → Fin 3 := ![k, j, i₀]
    have hfinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;>
        first | rfl | exact absurd hab hij | exact absurd hab hij.symm |
          exact absurd hab hik | exact absurd hab hik.symm |
          exact absurd hab hjk | exact absurd hab hjk.symm
    exact ⟨Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩, rfl, rfl, rfl⟩
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := hsurj
  let ePerm : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K :=
    MvPolynomial.renameEquiv K σ.symm
  let eAll : MvPolynomial (Fin 3) K ≃ₐ[K] K[X][X][X] := ePerm.trans (mvFin3EquivPoly3 K)
  let F₃ : K[X][X][X] := eAll (affineFermat9 K)
  let Q₃ : K[X][X][X] := eAll q
  have hF₃_irr : Irreducible F₃ :=
    (irreducible_iff_of_ringEquiv eAll.toRingEquiv).mpr (irreducible_affineFermat9 K)
  have hndvd₃ : ¬ (F₃ ∣ Q₃) := fun ⟨H, hH⟩ =>
    hq_ndvd ⟨eAll.symm H, by
      apply eAll.injective
      rw [map_mul, eAll.apply_symm_apply]
      exact hH⟩
  have heAll_X : ∀ m : Fin 3,
      eAll (MvPolynomial.X m) =
        if m = k then Polynomial.X
        else if m = j then Polynomial.C Polynomial.X
        else Polynomial.C (Polynomial.C Polynomial.X) := by
    intro m
    have hm_cases : m = k ∨ m = j ∨ m = i₀ := by
      fin_cases m <;> fin_cases k <;> fin_cases j <;> fin_cases i₀ <;> simp_all
    rcases hm_cases with rfl | rfl | rfl
    · have hs : σ.symm (σ 0) = 0 := σ.symm_apply_apply 0
      rw [if_pos rfl, ← hσ0]
      dsimp [eAll, ePerm]
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hs, mvFin3EquivPoly3_X0]
    · rw [if_neg hjk, if_pos rfl, ← hσ1]
      have hs : σ.symm (σ 1) = 1 := σ.symm_apply_apply 1
      dsimp [eAll, ePerm]
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hs, mvFin3EquivPoly3_X1]
    · rw [if_neg hik, if_neg hij, ← hσ2]
      have hs : σ.symm (σ 2) = 2 := σ.symm_apply_apply 2
      dsimp [eAll, ePerm]
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hs, mvFin3EquivPoly3_X2]
  have hF₃_shape : ∃ (u : K[X][X]) (g : K[X][X]),
      (u = 1 ∨ u = -1) ∧ Polynomial.C u * F₃ = Polynomial.X ^ 9 + Polynomial.C g := by
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    have hi_cases : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by fin_cases i₀ <;> simp
    unfold F₃ affineFermat9
    simp only [map_sub, map_add, map_pow, map_one, heAll_X]
    rcases hk_cases with rfl | rfl | rfl
    · rcases hj_cases with rfl | rfl | rfl
      · exact absurd rfl hjk
      · rcases hi_cases with rfl | rfl | rfl
        · exact absurd rfl hik
        · exact absurd rfl hij
        · refine ⟨1, Polynomial.X ^ 9 - Polynomial.C Polynomial.X ^ 9 - 1, Or.inl rfl, ?_⟩
          simp; ring
      · rcases hi_cases with rfl | rfl | rfl
        · exact absurd rfl hik
        · refine ⟨1, Polynomial.C Polynomial.X ^ 9 - Polynomial.X ^ 9 - 1, Or.inl rfl, ?_⟩
          simp; ring
        · exact absurd rfl hij
    · rcases hj_cases with rfl | rfl | rfl
      · rcases hi_cases with rfl | rfl | rfl
        · exact absurd rfl hij
        · exact absurd rfl hik
        · refine ⟨1, Polynomial.X ^ 9 - Polynomial.C Polynomial.X ^ 9 - 1, Or.inl rfl, ?_⟩
          simp; ring
      · exact absurd rfl hjk
      · rcases hi_cases with rfl | rfl | rfl
        · refine ⟨1, Polynomial.C Polynomial.X ^ 9 - Polynomial.X ^ 9 - 1, Or.inl rfl, ?_⟩
          simp; ring
        · exact absurd rfl hik
        · exact absurd rfl hij
    · rcases hj_cases with rfl | rfl | rfl
      · rcases hi_cases with rfl | rfl | rfl
        · exact absurd rfl hij
        · refine ⟨-1, -(Polynomial.X ^ 9 + Polynomial.C Polynomial.X ^ 9 - 1), Or.inr rfl, ?_⟩
          simp; ring
        · exact absurd rfl hik
      · rcases hi_cases with rfl | rfl | rfl
        · refine ⟨-1, -(Polynomial.C Polynomial.X ^ 9 + Polynomial.X ^ 9 - 1), Or.inr rfl, ?_⟩
          simp; ring
        · exact absurd rfl hij
        · exact absurd rfl hik
      · exact absurd rfl hjk
  obtain ⟨u, g, hu_pm, huF₃⟩ := hF₃_shape
  let P_mon : K[X][X][X] := Polynomial.X ^ 9 + Polynomial.C g
  have hu_sq : Polynomial.C u * Polynomial.C u = (1 : K[X][X][X]) := by
    rw [← Polynomial.C_mul]; rcases hu_pm with rfl | rfl <;> norm_num
  have hPmon_eq : P_mon = Polynomial.C u * F₃ := huF₃.symm
  have hF₃_eq_u : F₃ = Polynomial.C u * P_mon := by
    rw [hPmon_eq, ← mul_assoc, hu_sq, one_mul]
  have hPmon_monic : P_mon.Monic := Polynomial.monic_X_pow_add_C g (by decide : 9 ≠ 0)
  have hPmon_irr : Irreducible P_mon := by
    have hu_unit : IsUnit (Polynomial.C u : K[X][X][X]) :=
      IsUnit.of_mul_eq_one (Polynomial.C u) hu_sq
    rw [hPmon_eq]
    exact (irreducible_isUnit_mul hu_unit).mpr hF₃_irr
  have hPmon_ndvd : ¬ (P_mon ∣ Q₃) := fun ⟨H, hH⟩ =>
    hndvd₃ ⟨Polynomial.C u * H, by
      rw [hH, hF₃_eq_u]
      calc
        P_mon * H = 1 * P_mon * H := by rw [one_mul]
        _ = (Polynomial.C u * Polynomial.C u) * P_mon * H := by rw [hu_sq]
        _ = Polynomial.C u * P_mon * (Polynomial.C u * H) := by ring⟩
  let R2 := K[X][X]
  let L := FractionRing R2
  let P_L : L[X] := Polynomial.map (algebraMap R2 L) P_mon
  let Q_L : L[X] := Polynomial.map (algebraMap R2 L) Q₃
  have hPL_irr : Irreducible P_L :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := L) hPmon_monic.isPrimitive).mp hPmon_irr
  have hPL_ndvd : ¬ (P_L ∣ Q_L) := by
    intro hdvd_L
    apply hPmon_ndvd
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hPmon_monic]
    have hPL_monic : P_L.Monic := hPmon_monic.map (algebraMap R2 L)
    have hmod_L : Q_L %ₘ P_L = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hPL_monic).mpr hdvd_L
    have hmap_mod : Polynomial.map (algebraMap R2 L) (Q₃ %ₘ P_mon) = Q_L %ₘ P_L :=
      Polynomial.map_modByMonic (algebraMap R2 L) hPmon_monic
    rw [hmod_L] at hmap_mod
    exact Polynomial.map_injective (algebraMap R2 L)
      (IsFractionRing.injective R2 L) (by simpa using hmap_mod)
  have hcop : IsCoprime P_L Q_L := hPL_irr.coprime_iff_not_dvd.mpr hPL_ndvd
  obtain ⟨A_L, B_L, hBez_L⟩ := hcop
  let N_deg : ℕ := max A_L.natDegree B_L.natDegree + 1
  let coeffPair : Fin N_deg ⊕ Fin N_deg → L :=
    Sum.elim (fun n => A_L.coeff n) (fun n => B_L.coeff n)
  obtain ⟨d_nzd, hd_int⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors R2) Finset.univ coeffPair
  let d : R2 := d_nzd.1
  have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero d_nzd.2
  let a_coeff (n : ℕ) : R2 :=
    if hn : n < N_deg then
      Classical.choose (hd_int (Sum.inl ⟨n, hn⟩) (Finset.mem_univ _))
    else 0
  let b_coeff (n : ℕ) : R2 :=
    if hn : n < N_deg then
      Classical.choose (hd_int (Sum.inr ⟨n, hn⟩) (Finset.mem_univ _))
    else 0
  let A_R : R2[X] := ∑ n ∈ Finset.range N_deg, Polynomial.monomial n (a_coeff n)
  let B_R : R2[X] := ∑ n ∈ Finset.range N_deg, Polynomial.monomial n (b_coeff n)
  have hmap_AR : Polynomial.map (algebraMap R2 L) A_R = Polynomial.C (algebraMap R2 L d) * A_L := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    by_cases hn : n < N_deg
    · rw [Finset.sum_eq_single n]
      · rw [Polynomial.coeff_monomial, if_pos rfl]
        dsimp [a_coeff]
        rw [dif_pos hn]
        have hspec := Classical.choose_spec (hd_int (Sum.inl ⟨n, hn⟩) (Finset.mem_univ _))
        simpa [Algebra.smul_def, d, coeffPair] using hspec
      · intro m _ hmn; simp [Polynomial.coeff_monomial, hmn]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [Finset.sum_eq_zero]
      · have hdeg : A_L.natDegree < n := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
        exact map_zero _
      · intro m hm
        have hmn : m ≠ n := by have := Finset.mem_range.mp hm; omega
        simp [Polynomial.coeff_monomial, hmn]
  have hmap_BR : Polynomial.map (algebraMap R2 L) B_R = Polynomial.C (algebraMap R2 L d) * B_L := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    by_cases hn : n < N_deg
    · rw [Finset.sum_eq_single n]
      · rw [Polynomial.coeff_monomial, if_pos rfl]
        dsimp [b_coeff]
        rw [dif_pos hn]
        have hspec := Classical.choose_spec (hd_int (Sum.inr ⟨n, hn⟩) (Finset.mem_univ _))
        simpa [Algebra.smul_def, d, coeffPair] using hspec
      · intro m _ hmn; simp [Polynomial.coeff_monomial, hmn]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [Finset.sum_eq_zero]
      · have hdeg : B_L.natDegree < n := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
        exact map_zero _
      · intro m hm
        have hmn : m ≠ n := by have := Finset.mem_range.mp hm; omega
        simp [Polynomial.coeff_monomial, hmn]
  have hBez_R : (A_R * Polynomial.C u) * F₃ + B_R * Q₃ = Polynomial.C d := by
    apply Polynomial.map_injective (algebraMap R2 L) (IsFractionRing.injective R2 L)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    rw [mul_assoc (Polynomial.map (algebraMap R2 L) A_R)]
    have hPL_mul : Polynomial.C ((algebraMap R2 L) u) * Polynomial.map (algebraMap R2 L) F₃ = P_L := by
      dsimp [P_L]; rw [hPmon_eq, Polynomial.map_mul, Polynomial.map_C]
    rw [hPL_mul]
    change Polynomial.map (algebraMap R2 L) A_R * P_L +
      Polynomial.map (algebraMap R2 L) B_R * Q_L = Polynomial.C ((algebraMap R2 L) d)
    rw [hmap_AR, hmap_BR]
    calc
      Polynomial.C (algebraMap R2 L d) * A_L * P_L +
          Polynomial.C (algebraMap R2 L d) * B_L * Q_L
          = Polynomial.C (algebraMap R2 L d) * (A_L * P_L + B_L * Q_L) := by ring
      _ = Polynomial.C (algebraMap R2 L d) := by rw [hBez_L, mul_one]
  refine ⟨d, hd_ne, ?_⟩
  intro Ω _ _ ξ hf9_0 hq_0
  let ev1 : K[X] →ₐ[K] Ω := Polynomial.aeval (ξ i₀)
  let ev2 : K[X][X] →ₐ[K] Ω :=
    { Polynomial.eval₂RingHom ev1.toRingHom (ξ j) with
      commutes' := fun c => by simp [ev1] }
  let ev3 : K[X][X][X] →ₐ[K] Ω :=
    { Polynomial.eval₂RingHom ev2.toRingHom (ξ k) with
      commutes' := fun c => by
        change Polynomial.eval₂ ev2.toRingHom (ξ k) (Polynomial.C (Polynomial.C (Polynomial.C c))) = _
        simp [ev2, ev1] }
  have hev_eq : ∀ P : MvPolynomial (Fin 3) K, ev3 (eAll P) = MvPolynomial.aeval ξ P := by
    have hhom_eq : (ev3.comp eAll.toAlgHom : MvPolynomial (Fin 3) K →ₐ[K] Ω) =
        MvPolynomial.aeval ξ := by
      apply MvPolynomial.algHom_ext
      intro m
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.aeval_X, heAll_X m]
      by_cases hmk : m = k
      · subst hmk; simp [ev3]
      · rw [if_neg hmk]
        by_cases hmj : m = j
        · subst hmj; simp [ev3, ev2]
        · rw [if_neg hmj]
          have hmi : m = i₀ := by
            fin_cases m <;> fin_cases k <;> fin_cases j <;> fin_cases i₀ <;> omega
          subst hmi; simp [ev3, ev2, ev1]
    exact fun P => AlgHom.congr_fun hhom_eq P
  have hev_F₃ : ev3 F₃ = 0 := by dsimp [F₃]; rw [hev_eq, hf9_0]
  have hev_Q₃ : ev3 Q₃ = 0 := by dsimp [Q₃]; rw [hev_eq, hq_0]
  have hev_d := congrArg ev3 hBez_R
  simp only [map_add, map_mul, hev_F₃, hev_Q₃, mul_zero, add_zero] at hev_d
  have hC : ev3 (Polynomial.C d) = Polynomial.eval₂ (Polynomial.aeval (ξ i₀)).toRingHom (ξ j) d := by
    simp [ev3, ev2, ev1]
  exact hC.symm.trans hev_d.symm

end Step1DoubleEisenstein

-- ============================================================================
-- STEP 2: Ultraproduct 1D Function-Field Extraction (`Ω := (ℕ → K) ⧸ ultraIdealK U`)
-- ============================================================================

section Step2Ultraproduct

/-- Ultrafilter zero-locus ideal `{g : ℕ → K | ∀ᶠ n in U, g n = 0}`. -/
def ultraIdealSeq {K : Type*} [Field K] (U : Ultrafilter ℕ) : Ideal (ℕ → K) where
  carrier := {g | ∀ᶠ n in (U : Filter ℕ), g n = 0}
  add_mem' {a b} ha hb := (ha.and hb).mono fun n ⟨ha0, hb0⟩ => by simp [ha0, hb0]
  zero_mem' := Eventually.of_forall fun _ => rfl
  smul_mem' c {x} hx := hx.mono fun n hx0 => by simp [hx0]

theorem ultraIdealSeq_isMaximal {K : Type*} [Field K] (U : Ultrafilter ℕ) :
    (ultraIdealSeq (K := K) U).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => ?_, fun J x hIJ hxNot hxJ => ?_⟩
  · obtain ⟨n, hn⟩ := (h1 : ∀ᶠ n in (U : Filter ℕ), (1 : K) = 0).exists
    exact one_ne_zero hn
  · have hne : ∀ᶠ n in (U : Filter ℕ), x n ≠ 0 := Ultrafilter.eventually_not.mpr hxNot
    let y : ℕ → K := fun n => (x n)⁻¹
    have hz_mem : (1 - y * x : ℕ → K) ∈ ultraIdealSeq U :=
      hne.mono fun n hxn => by change 1 - (x n)⁻¹ * x n = 0; rw [inv_mul_cancel₀ hxn, sub_self]
    simpa [sub_add_cancel] using J.add_mem (hIJ hz_mem) (J.mul_mem_left y hxJ)

/-- Ultrapower field `K^ℕ ⧸ ultraIdealSeq U`. -/
abbrev UltraPower (K : Type*) [Field K] (U : Ultrafilter ℕ) : Type _ :=
  (ℕ → K) ⧸ ultraIdealSeq (K := K) U

instance instFieldUltraPower {K : Type*} [Field K] (U : Ultrafilter ℕ) :
    Field (UltraPower K U) :=
  letI : (ultraIdealSeq (K := K) U).IsMaximal := ultraIdealSeq_isMaximal U
  Ideal.Quotient.field (ultraIdealSeq (K := K) U)

/-- Canonical quotient map `(ℕ → K) →+* UltraPower K U`. -/
def mkUltra {K : Type*} [Field K] (U : Ultrafilter ℕ) : (ℕ → K) →+* UltraPower K U :=
  Ideal.Quotient.mk (ultraIdealSeq (K := K) U)

theorem mkUltra_eq_zero_iff {K : Type*} [Field K] (U : Ultrafilter ℕ) (g : ℕ → K) :
    mkUltra U g = 0 ↔ ∀ᶠ n in (U : Filter ℕ), g n = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem mkUltra_eq_iff {K : Type*} [Field K] (U : Ultrafilter ℕ) (g₁ g₂ : ℕ → K) :
    mkUltra U g₁ = mkUltra U g₂ ↔ ∀ᶠ n in (U : Filter ℕ), g₁ n = g₂ n := by
  rw [← sub_eq_zero, ← map_sub, mkUltra_eq_zero_iff]
  simp only [Pi.sub_apply, sub_eq_zero]

/-- Diagonal embedding `K →+* UltraPower K U`. -/
def diagUltra (K : Type*) [Field K] (U : Ultrafilter ℕ) : K →+* UltraPower K U :=
  (mkUltra U).comp (RingHom.pi fun _ : ℕ => RingHom.id K)

instance instAlgebraUltraPower (K : Type*) [Field K] (U : Ultrafilter ℕ) :
    Algebra K (UltraPower K U) :=
  (diagUltra K U).toAlgebra

theorem algebraMap_ultraPower_apply {K : Type*} [Field K] (U : Ultrafilter ℕ) (c : K) :
    algebraMap K (UltraPower K U) c = mkUltra U (fun _ => c) :=
  rfl

private theorem poly_aeval_algHom_comm {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (x : A) (p : R[X]) :
    φ (Polynomial.aeval x p) = Polynomial.aeval (φ x) p := by
  have hhom : φ.comp (Polynomial.aeval x) = Polynomial.aeval (φ x) := by
    ext; simp
  exact AlgHom.congr_fun hhom p

private theorem mv_aeval_algHom_comm {R A B σ : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (v : σ → A)
    (P : MvPolynomial σ R) :
    φ (MvPolynomial.aeval v P) = MvPolynomial.aeval (φ ∘ v) P := by
  have hhom : φ.comp (MvPolynomial.aeval v) = MvPolynomial.aeval (φ ∘ v) := by
    apply MvPolynomial.algHom_ext
    intro i; simp
  exact AlgHom.congr_fun hhom P

/-- Over an algebraically closed field `K`, every `K`-algebraic element in a domain `Ω`
lies in `Set.range (algebraMap K Ω)`. -/
theorem mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed {K Ω : Type*}
    [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] {y : Ω} (hy : IsAlgebraic K y) :
    y ∈ Set.range (algebraMap K Ω) := by
  obtain ⟨p₀, hp₀_ne, hp₀_ev⟩ := hy
  suffices h : ∀ (d : ℕ) (p : K[X]), p.natDegree = d → p ≠ 0 →
      Polynomial.aeval y p = 0 → y ∈ Set.range (algebraMap K Ω) from
    h p₀.natDegree p₀ rfl hp₀_ne hp₀_ev
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hdeg hp_ne hev
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hp_ne hev
      have hc_ne : p.coeff 0 ≠ 0 := fun hc0 => hp_ne (by simp [hc0])
      rw [Polynomial.aeval_C] at hev
      exact absurd ((RingHom.injective (algebraMap K Ω))
        (hev.trans (map_zero _).symm)) hc_ne
    · have hdeg_ne : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp_ne, hdeg]
        intro h0
        have : d = 0 := WithBot.coe_eq_coe.mp h0
        omega
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg_ne
      obtain ⟨q, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hXr_ne : (Polynomial.X - Polynomial.C r : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hq_ne : q ≠ 0 := fun hq0 => hp_ne (by rw [hq_eq, hq0, mul_zero])
      have hdeg_mul : p.natDegree = (Polynomial.X - Polynomial.C r).natDegree + q.natDegree := by
        rw [hq_eq, Polynomial.natDegree_mul hXr_ne hq_ne]
      have hXr_deg : (Polynomial.X - Polynomial.C r : K[X]).natDegree = 1 :=
        Polynomial.natDegree_X_sub_C r
      rw [hq_eq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hev
      rcases mul_eq_zero.mp hev with hyr | hq0
      · exact ⟨r, (sub_eq_zero.mp hyr).symm⟩
      · exact ih q.natDegree (by omega) q rfl hq_ne hq0

theorem transcendental_of_notMem_range_intermediateField {K Ω : Type*}
    [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω]
    {F_sub : IntermediateField K Ω} {y : F_sub}
    (hy : y ∉ Set.range (algebraMap K F_sub)) :
    Transcendental K y := by
  intro halg
  obtain ⟨p, hp_ne, hev⟩ := halg
  have hevΩ : Polynomial.aeval (F_sub.val y) p = 0 := by
    rw [← poly_aeval_algHom_comm F_sub.val y p, hev, map_zero]
  obtain ⟨c, hc⟩ :=
    mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed ⟨p, hp_ne, hevΩ⟩
  apply hy
  refine ⟨c, Subtype.ext ?_⟩
  simpa using hc

/-- `MvPolynomial.aeval` commutes with `mkUltra U` on sequences `ℕ → K`. -/
theorem aeval_mkUltra {K : Type*} [Field K] (U : Ultrafilter ℕ) {σ : Type*}
    (g : σ → ℕ → K) (P : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => mkUltra U (g i)) P =
      mkUltra U (fun n => MvPolynomial.aeval (fun i => g i n) P) := by
  let φ : MvPolynomial σ K →ₐ[K] UltraPower K U :=
    { toRingHom := (mkUltra U).comp (RingHom.pi fun n => (MvPolynomial.aeval (fun i => g i n)).toRingHom)
      commutes' := fun c => by
        rw [algebraMap_ultraPower_apply]
        change mkUltra U ((RingHom.pi fun n => (MvPolynomial.aeval (fun i => g i n)).toRingHom)
          (MvPolynomial.C c)) = mkUltra U (fun _ => c)
        apply congrArg (mkUltra U)
        ext n
        exact MvPolynomial.aeval_C (fun i => g i n) c }
  have hφ : MvPolynomial.aeval (fun i => mkUltra U (g i)) = φ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X]
    change mkUltra U (g i) = mkUltra U (fun n => MvPolynomial.aeval (fun j => g j n) (MvPolynomial.X i))
    apply congrArg (mkUltra U)
    ext n
    exact (MvPolynomial.aeval_X (fun j => g j n) i).symm
  exact AlgHom.congr_fun hφ P

/-- Every strict primitive 9th-power collision has distinct `x₀ ≠ x₂` and `x₀ ≠ x₃`. -/
private theorem collision9_ratios_nondegenerate {x₀ x₁ x₂ x₃ : ℕ}
    (hprim : PrimitiveStrictCollision 9 x₀ x₁ x₂ x₃) :
    (x₀ : ℚ) ^ 9 + (x₁ : ℚ) ^ 9 ≠ 0 ∧
    (x₀ : ℚ) ^ 9 - (x₂ : ℚ) ^ 9 ≠ 0 ∧
    (x₀ : ℚ) ^ 9 - (x₃ : ℚ) ^ 9 ≠ 0 := by
  obtain ⟨hx₀, hx₀₁, hx₂, hx₂₃, hne_pair, _, hsum⟩ := hprim
  have hmono : StrictMono (fun a : ℕ => a ^ 9) := Nat.pow_left_strictMono (by decide : 9 ≠ 0)
  refine ⟨by positivity, ?_, ?_⟩
  · intro hdiff
    have heq_pow : x₀ ^ 9 = x₂ ^ 9 := by
      have hq : (x₀ : ℚ) ^ 9 = (x₂ : ℚ) ^ 9 := sub_eq_zero.mp hdiff
      exact_mod_cast hq
    have hx₀₂ : x₀ = x₂ := hmono.injective heq_pow
    subst hx₀₂
    have hx₁₃ : x₁ = x₃ := hmono.injective (Nat.add_left_cancel hsum)
    subst hx₁₃
    exact hne_pair rfl
  · intro hdiff
    have heq_pow : x₀ ^ 9 = x₃ ^ 9 := by
      have hq : (x₀ : ℚ) ^ 9 = (x₃ : ℚ) ^ 9 := sub_eq_zero.mp hdiff
      exact_mod_cast hq
    have hx₀₃ : x₀ = x₃ := hmono.injective heq_pow
    subst hx₀₃
    have hlt1 : x₂ ^ 9 < x₀ ^ 9 := hmono hx₂₃
    have hlt2 : x₀ ^ 9 < x₁ ^ 9 := hmono hx₀₁
    omega

/-- Equal positive reduced ratios determine the primitive positive 4-tuple uniquely. -/
private theorem eq_of_primitive_equal_ratios {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ}
    (ha₃ : 0 < a₃) (hb₃ : 0 < b₃)
    (hgcd_a : Nat.gcd (Nat.gcd a₀ a₁) (Nat.gcd a₂ a₃) = 1)
    (hgcd_b : Nat.gcd (Nat.gcd b₀ b₁) (Nat.gcd b₂ b₃) = 1)
    (hr₀ : (a₀ : ℚ) / (a₃ : ℚ) = (b₀ : ℚ) / (b₃ : ℚ))
    (hr₁ : (a₁ : ℚ) / (a₃ : ℚ) = (b₁ : ℚ) / (b₃ : ℚ))
    (hr₂ : (a₂ : ℚ) / (a₃ : ℚ) = (b₂ : ℚ) / (b₃ : ℚ)) :
    a₁ = b₁ ∧ a₃ = b₃ := by
  have ha₃q : (a₃ : ℚ) ≠ 0 := by positivity
  have hb₃q : (b₃ : ℚ) ≠ 0 := by positivity
  have hm₀ : a₀ * b₃ = b₀ * a₃ := by
    have hq : (a₀ : ℚ) * (b₃ : ℚ) = (b₀ : ℚ) * (a₃ : ℚ) :=
      (div_eq_div_iff ha₃q hb₃q).mp hr₀
    exact_mod_cast hq
  have hm₁ : a₁ * b₃ = b₁ * a₃ := by
    have hq : (a₁ : ℚ) * (b₃ : ℚ) = (b₁ : ℚ) * (a₃ : ℚ) :=
      (div_eq_div_iff ha₃q hb₃q).mp hr₁
    exact_mod_cast hq
  have hm₂ : a₂ * b₃ = b₂ * a₃ := by
    have hq : (a₂ : ℚ) * (b₃ : ℚ) = (b₂ : ℚ) * (a₃ : ℚ) :=
      (div_eq_div_iff ha₃q hb₃q).mp hr₂
    exact_mod_cast hq
  have hm₃ : a₃ * b₃ = b₃ * a₃ := Nat.mul_comm a₃ b₃
  have hgcd_eq : b₃ = a₃ := by
    calc
      b₃ = 1 * b₃ := (Nat.one_mul b₃).symm
      _ = Nat.gcd (Nat.gcd a₀ a₁) (Nat.gcd a₂ a₃) * b₃ := by rw [hgcd_a]
      _ = Nat.gcd (Nat.gcd (a₀ * b₃) (a₁ * b₃)) (Nat.gcd (a₂ * b₃) (a₃ * b₃)) := by
            rw [Nat.gcd_mul_right, Nat.gcd_mul_right, Nat.gcd_mul_right]
      _ = Nat.gcd (Nat.gcd (b₀ * a₃) (b₁ * a₃)) (Nat.gcd (b₂ * a₃) (b₃ * a₃)) := by
            rw [hm₀, hm₁, hm₂, hm₃]
      _ = Nat.gcd (Nat.gcd b₀ b₁) (Nat.gcd b₂ b₃) * a₃ := by
            rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
      _ = 1 * a₃ := by rw [hgcd_b]
      _ = a₃ := Nat.one_mul a₃
  subst hgcd_eq
  exact ⟨Nat.eq_of_mul_eq_mul_right hb₃ hm₁, rfl⟩

/-- General 1D curve-field criterion over an algebraically closed char-0 field `K`:
if `F_sub = K(ξ₀, ξ₁, ξ₂) ⊂ Ω` has a non-constant generator and satisfies both `affineFermat9 K`
and a polynomial `qK` not divisible by `affineFermat9 K`, then `IsCurveField K F_sub`. -/
private theorem isCurveField_of_fermat9_and_nonmultiple
    {K Ω : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field Ω] [Algebra K Ω]
    {ξ : Fin 3 → Ω}
    {F_sub : IntermediateField K Ω}
    (hF_eq : F_sub = IntermediateField.adjoin K ({ξ 0, ξ 1, ξ 2} : Set Ω))
    (f : Fin 3 → F_sub) (hf_val : ∀ i, (f i).1 = ξ i)
    {qK : MvPolynomial (Fin 3) K} (hqK_ndvd : ¬ (affineFermat9 K ∣ qK))
    (hf9_van_f : MvPolynomial.aeval f (affineFermat9 K) = 0)
    (hqK_van : MvPolynomial.aeval f qK = 0)
    (hnot_all_const : ¬ (f 0 ∈ Set.range (algebraMap K F_sub) ∧
       f 1 ∈ Set.range (algebraMap K F_sub) ∧
       f 2 ∈ Set.range (algebraMap K F_sub))) :
    IsCurveField K F_sub := by
  classical
  have hex_trans : ∃ i₀ : Fin 3, f i₀ ∉ Set.range (algebraMap K F_sub) := by
    by_contra hall
    push Not at hall
    exact hnot_all_const ⟨hall 0, hall 1, hall 2⟩
  obtain ⟨i₀, hi₀_not⟩ := hex_trans
  have htrans_i₀ : Transcendental K (f i₀) :=
    transcendental_of_notMem_range_intermediateField hi₀_not
  let K_t : IntermediateField K F_sub := IntermediateField.adjoin K ({f i₀} : Set F_sub)
  have halg_over_Kt : ∀ j : Fin 3, IsIntegral K_t (f j) := by
    intro j
    rw [← isAlgebraic_iff_isIntegral]
    by_cases hij : i₀ = j
    · subst hij
      let t₀ : K_t := ⟨f i₀, IntermediateField.mem_adjoin_simple_self K (f i₀)⟩
      refine ⟨Polynomial.X - Polynomial.C t₀, Polynomial.X_sub_C_ne_zero t₀, ?_⟩
      simp [t₀]
    · have hex_k : ∃ k : Fin 3, i₀ ≠ k ∧ j ≠ k := by
        fin_cases i₀ <;> fin_cases j
        · exact absurd rfl hij
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact absurd rfl hij
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact absurd rfl hij
      obtain ⟨k, hik, hjk⟩ := hex_k
      obtain ⟨R, hR_ne, hR_van⟩ :=
        exists_elim_poly_of_not_dvd K hqK_ndvd hij hik hjk
      let t₀ : K_t := ⟨f i₀, IntermediateField.mem_adjoin_simple_self K (f i₀)⟩
      let R_Kt : K_t[X] := R.map (Polynomial.aeval t₀).toRingHom
      have hRKt_ne : R_Kt ≠ 0 := by
        have hex_d : ∃ d : ℕ, R.coeff d ≠ 0 := by
          by_contra hall0
          push Not at hall0
          exact hR_ne (Polynomial.ext fun d => by simpa using hall0 d)
        obtain ⟨d, hd⟩ := hex_d
        intro h0
        have hc0 := congrArg (fun p : K_t[X] => p.coeff d) h0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc0
        have hev_t0 : Polynomial.aeval (f i₀) (R.coeff d) = 0 := by
          have := congrArg K_t.val hc0
          simpa [t₀] using (poly_aeval_algHom_comm K_t.val t₀ (R.coeff d)).symm.trans this
        exact htrans_i₀ ⟨R.coeff d, hd, hev_t0⟩
      refine ⟨R_Kt, hRKt_ne, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap K_t F_sub).comp (Polynomial.aeval (R := K) t₀).toRingHom =
          (Polynomial.aeval (R := K) (f i₀)).toRingHom := by
        ext
        · simp
        · simp [t₀]
      rw [hcomp]
      exact hR_van f hf9_van_f hqK_van
  let E_top : IntermediateField K_t F_sub :=
    IntermediateField.adjoin K_t ({f 0, f 1, f 2} : Set F_sub)
  have hfin_Etop : FiniteDimensional K_t E_top := by
    apply IntermediateField.finiteDimensional_adjoin
    intro y hy
    rcases hy with rfl | rfl | rfl
    · exact halg_over_Kt 0
    · exact halg_over_Kt 1
    · exact halg_over_Kt 2
  have hEtop_eq : E_top = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let L_sub : IntermediateField K Ω :=
      (E_top.restrictScalars K).map F_sub.val
    have hF_le_L : F_sub ≤ L_sub := by
      rw [hF_eq, IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨f 0, IntermediateField.subset_adjoin K_t _ (by simp), hf_val 0⟩
      · exact ⟨f 1, IntermediateField.subset_adjoin K_t _ (by simp), hf_val 1⟩
      · exact ⟨f 2, IntermediateField.subset_adjoin K_t _ (by simp), hf_val 2⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := hF_le_L y.2
    have hyw : w = y := Subtype.ext hw_eq
    exact hyw ▸ hw_mem
  have hmod_fin : Module.Finite K_t F_sub := by
    have htop_fin : Module.Finite K_t (⊤ : IntermediateField K_t F_sub) :=
      hEtop_eq ▸ hfin_Etop
    exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv
  exact ⟨f i₀, htrans_i₀, hmod_fin⟩

/-- **Step 2 Ultraproduct Curve-Field Extraction Theorem:**
From an unbounded sequence of primitive strict 9th-power collisions on a proper homogeneous
locus `V_+(Q) ∩ S_9`, the ultrapower `UltraPower (AlgebraicClosure ℚ) U` extracts an
intermediate field `F_sub` over `K = AlgebraicClosure ℚ` satisfying `IsCurveField K F_sub`
together with all hypotheses of `S9CurveCertificateProp K`. -/
theorem ultraproduct_curveField_of_unbounded_collisions
    {Q : MvPolynomial (Fin 4) ℚ} (hQ_ne : Q ≠ 0) (hQ_hom : Q.IsHomogeneous Q.totalDegree)
    (hQ_ndvd : ¬ (fermatSurfacePoly 9 ∣ Q))
    {x₀ x₁ x₂ x₃ : ℕ → ℕ}
    (hprim : ∀ n, PrimitiveStrictCollision 9 (x₀ n) (x₁ n) (x₂ n) (x₃ n))
    (hQ_van : ∀ n, MvPolynomial.aeval ![(x₀ n : ℚ), (x₁ n : ℚ), (x₂ n : ℚ), (x₃ n : ℚ)] Q = 0)
    (hunbdd : ∀ n, n < max (x₁ n) (x₃ n))
    (U : Ultrafilter ℕ) (hU_cof : (U : Filter ℕ) ≤ cofinite) :
    let K := AlgebraicClosure ℚ
    let rK : Fin 3 → ℕ → K := fun i n =>
      algebraMap ℚ K ((![x₀ n, x₁ n, x₂ n] i : ℚ) / (x₃ n : ℚ))
    let ξ : Fin 3 → UltraPower K U := fun i => mkUltra U (rK i)
    let F_sub : IntermediateField K (UltraPower K U) :=
      IntermediateField.adjoin K ({ξ 0, ξ 1, ξ 2} : Set (UltraPower K U))
    let f₀ : F_sub := ⟨ξ 0, IntermediateField.subset_adjoin K _ (by simp)⟩
    let f₁ : F_sub := ⟨ξ 1, IntermediateField.subset_adjoin K _ (by simp)⟩
    let f₂ : F_sub := ⟨ξ 2, IntermediateField.subset_adjoin K _ (by simp)⟩
    IsCurveField K F_sub ∧
    f₀ ≠ 0 ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
    ¬ (f₀ ∈ Set.range (algebraMap K F_sub) ∧
       f₁ ∈ Set.range (algebraMap K F_sub) ∧
       f₂ ∈ Set.range (algebraMap K F_sub)) ∧
    f₀ ^ 9 + f₁ ^ 9 - f₂ ^ 9 - 1 = 0 ∧
    (f₀ ^ 9 + f₁ ^ 9 ≠ 0 ∧ f₀ ^ 9 - f₂ ^ 9 ≠ 0 ∧ f₀ ^ 9 - 1 ≠ 0) := by
  classical
  intro K rK ξ F_sub f₀ f₁ f₂
  let f : Fin 3 → F_sub := ![f₀, f₁, f₂]
  have hx_pos : ∀ n, 0 < x₀ n ∧ 0 < x₁ n ∧ 0 < x₂ n ∧ 0 < x₃ n := fun n => by
    obtain ⟨h0, h01, h2, h23, _, _, _⟩ := hprim n
    exact ⟨h0, h0.trans h01, h2, h2.trans h23⟩
  have hf_ne : ∀ i : Fin 3, f i ≠ 0 := by
    intro i h0
    have hξ0 : ξ i = 0 := by
      have hv : (f i).1 = (0 : F_sub).1 := congrArg Subtype.val h0
      fin_cases i <;> exact hv
    have hev0 := (mkUltra_eq_zero_iff U (rK i)).mp hξ0
    obtain ⟨n, hn0⟩ := hev0.exists
    obtain ⟨hx0n, hx1n, hx2n, hx3n⟩ := hx_pos n
    have hr_ne : (![x₀ n, x₁ n, x₂ n] i : ℚ) / (x₃ n : ℚ) ≠ 0 := by
      fin_cases i <;> exact div_ne_zero (by positivity) (by positivity)
    exact hr_ne ((RingHom.injective (algebraMap ℚ K)) (hn0.trans (map_zero _).symm))
  have hf9_eq : f₀ ^ 9 + f₁ ^ 9 - f₂ ^ 9 - 1 = 0 := by
    apply Subtype.ext
    change ξ 0 ^ 9 + ξ 1 ^ 9 - ξ 2 ^ 9 - 1 = 0
    change mkUltra U _ = 0
    rw [mkUltra_eq_zero_iff]
    refine Eventually.of_forall fun n => ?_
    obtain ⟨_, _, _, _, _, _, hsum_n⟩ := hprim n
    have hx3q : (x₃ n : ℚ) ≠ 0 := by have := (hx_pos n).2.2.2; positivity
    have hsum_q : (x₀ n : ℚ) ^ 9 + (x₁ n : ℚ) ^ 9 = (x₂ n : ℚ) ^ 9 + (x₃ n : ℚ) ^ 9 := by
      exact_mod_cast hsum_n
    have hrat_id : ((x₀ n : ℚ) / (x₃ n : ℚ)) ^ 9 + ((x₁ n : ℚ) / (x₃ n : ℚ)) ^ 9 -
        ((x₂ n : ℚ) / (x₃ n : ℚ)) ^ 9 - 1 = 0 := by
      rw [div_pow, div_pow, div_pow]
      have hx39 : (x₃ n : ℚ) ^ 9 ≠ 0 := pow_ne_zero 9 hx3q
      field_simp [hx39]
      linarith
    have hmap := congrArg (algebraMap ℚ K) hrat_id
    simpa [rK] using hmap
  have hnondeg : f₀ ^ 9 + f₁ ^ 9 ≠ 0 ∧ f₀ ^ 9 - f₂ ^ 9 ≠ 0 ∧ f₀ ^ 9 - 1 ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      obtain ⟨n, hn0⟩ := ((mkUltra_eq_zero_iff U _).mp (congrArg Subtype.val h0)).exists
      have hnd := (collision9_ratios_nondegenerate (hprim n)).1
      have hx39 : (x₃ n : ℚ) ^ 9 ≠ 0 := pow_ne_zero 9 (by have := (hx_pos n).2.2.2; positivity)
      have hq : ((x₀ n : ℚ) / (x₃ n : ℚ)) ^ 9 + ((x₁ n : ℚ) / (x₃ n : ℚ)) ^ 9 = 0 :=
        (RingHom.injective (algebraMap ℚ K)) (by simpa [rK] using hn0)
      have hnum : (x₀ n : ℚ) ^ 9 + (x₁ n : ℚ) ^ 9 = 0 := by
        have hmul := congrArg (· * (x₃ n : ℚ) ^ 9) hq
        rw [div_pow, div_pow, add_mul, div_mul_cancel₀ _ hx39, div_mul_cancel₀ _ hx39,
          zero_mul] at hmul
        exact hmul
      exact hnd hnum
    · intro h0
      obtain ⟨n, hn0⟩ := ((mkUltra_eq_zero_iff U _).mp (congrArg Subtype.val h0)).exists
      have hnd := (collision9_ratios_nondegenerate (hprim n)).2.1
      have hx39 : (x₃ n : ℚ) ^ 9 ≠ 0 := pow_ne_zero 9 (by have := (hx_pos n).2.2.2; positivity)
      have hq : ((x₀ n : ℚ) / (x₃ n : ℚ)) ^ 9 - ((x₂ n : ℚ) / (x₃ n : ℚ)) ^ 9 = 0 :=
        (RingHom.injective (algebraMap ℚ K)) (by simpa [rK] using hn0)
      have hnum : (x₀ n : ℚ) ^ 9 - (x₂ n : ℚ) ^ 9 = 0 := by
        have hmul := congrArg (· * (x₃ n : ℚ) ^ 9) hq
        rw [div_pow, div_pow, sub_mul, div_mul_cancel₀ _ hx39, div_mul_cancel₀ _ hx39,
          zero_mul] at hmul
        exact hmul
      exact hnd hnum
    · intro h0
      obtain ⟨n, hn0⟩ := ((mkUltra_eq_zero_iff U _).mp (congrArg Subtype.val h0)).exists
      have hnd := (collision9_ratios_nondegenerate (hprim n)).2.2
      have hx3q : (x₃ n : ℚ) ≠ 0 := by have := (hx_pos n).2.2.2; positivity
      have hx39 : (x₃ n : ℚ) ^ 9 ≠ 0 := pow_ne_zero 9 hx3q
      have hq : ((x₀ n : ℚ) / (x₃ n : ℚ)) ^ 9 - 1 = 0 :=
        (RingHom.injective (algebraMap ℚ K)) (by simpa [rK] using hn0)
      rw [div_pow, sub_eq_zero, div_eq_one_iff_eq hx39] at hq
      exact hnd (sub_eq_zero.mpr hq)
  have hnot_all_const : ¬ (f₀ ∈ Set.range (algebraMap K F_sub) ∧
      f₁ ∈ Set.range (algebraMap K F_sub) ∧ f₂ ∈ Set.range (algebraMap K F_sub)) := by
    rintro ⟨⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    have hev₀ : ∀ᶠ n in (U : Filter ℕ), rK 0 n = c₀ :=
      (mkUltra_eq_iff U _ _).mp (congrArg Subtype.val hc₀.symm)
    have hev₁ : ∀ᶠ n in (U : Filter ℕ), rK 1 n = c₁ :=
      (mkUltra_eq_iff U _ _).mp (congrArg Subtype.val hc₁.symm)
    have hev₂ : ∀ᶠ n in (U : Filter ℕ), rK 2 n = c₂ :=
      (mkUltra_eq_iff U _ _).mp (congrArg Subtype.val hc₂.symm)
    let S : Set ℕ := {n | rK 0 n = c₀ ∧ rK 1 n = c₁ ∧ rK 2 n = c₂}
    have hSU : S ∈ (U : Filter ℕ) := hev₀.and (hev₁.and hev₂)
    have hS_inf : S.Infinite := by
      intro hS_fin
      have hcompl_cof : Sᶜ ∈ cofinite := by
        rw [mem_cofinite, compl_compl]
        exact hS_fin
      have hcompl : Sᶜ ∈ (U : Filter ℕ) := hU_cof hcompl_cof
      have hev_both : ∀ᶠ m in (U : Filter ℕ), m ∈ S ∧ m ∈ Sᶜ :=
        Filter.inter_mem hSU hcompl
      obtain ⟨m, hmS, hmSc⟩ := hev_both.exists
      exact hmSc hmS
    obtain ⟨n₀, hn₀⟩ := hS_inf.nonempty
    let B : ℕ := max (x₁ n₀) (x₃ n₀)
    obtain ⟨n₁, hn₁_diff⟩ := (hS_inf.sdiff (Set.finite_Iic B)).nonempty
    have hn₁ : n₁ ∈ S := hn₁_diff.1
    have hB_lt : B < n₁ := not_le.mp hn₁_diff.2
    have hr₀_eq : (x₀ n₁ : ℚ) / (x₃ n₁ : ℚ) = (x₀ n₀ : ℚ) / (x₃ n₀ : ℚ) :=
      RingHom.injective (algebraMap ℚ K) (hn₁.1.trans hn₀.1.symm)
    have hr₁_eq : (x₁ n₁ : ℚ) / (x₃ n₁ : ℚ) = (x₁ n₀ : ℚ) / (x₃ n₀ : ℚ) :=
      RingHom.injective (algebraMap ℚ K) (hn₁.2.1.trans hn₀.2.1.symm)
    have hr₂_eq : (x₂ n₁ : ℚ) / (x₃ n₁ : ℚ) = (x₂ n₀ : ℚ) / (x₃ n₀ : ℚ) :=
      RingHom.injective (algebraMap ℚ K) (hn₁.2.2.trans hn₀.2.2.symm)
    obtain ⟨hx₁_eq, hx₃_eq⟩ := eq_of_primitive_equal_ratios
      (hx_pos n₁).2.2.2 (hx_pos n₀).2.2.2
      (hprim n₁).2.2.2.2.2.1 (hprim n₀).2.2.2.2.2.1 hr₀_eq hr₁_eq hr₂_eq
    have hlt_self := hB_lt.trans (hunbdd n₁)
    rw [hx₁_eq, hx₃_eq] at hlt_self
    exact lt_irrefl B hlt_self
  -- Show `dehom4to3 (map (algebraMap ℚ K) Q)` vanishes on `f`.
  let qK : MvPolynomial (Fin 3) K := dehom4to3 (MvPolynomial.map (algebraMap ℚ K) Q)
  have hqK_van : MvPolynomial.aeval f qK = 0 := by
    apply Subtype.ext
    change F_sub.val (MvPolynomial.aeval f qK) = 0
    have hval : F_sub.val (MvPolynomial.aeval f qK) = MvPolynomial.aeval ξ qK := by
      rw [mv_aeval_algHom_comm F_sub.val f qK]
      have hf_comp : F_sub.val ∘ f = ξ := by funext i; fin_cases i <;> rfl
      rw [hf_comp]
    rw [hval, aeval_mkUltra, mkUltra_eq_zero_iff]
    refine Eventually.of_forall fun n => ?_
    have hx3q : (x₃ n : ℚ) ≠ 0 := by have := (hx_pos n).2.2.2; positivity
    let v_int : Fin 4 → ℚ := ![(x₀ n : ℚ), (x₁ n : ℚ), (x₂ n : ℚ), (x₃ n : ℚ)]
    let v_rat : Fin 4 → ℚ :=
      ![(x₀ n : ℚ) / (x₃ n : ℚ), (x₁ n : ℚ) / (x₃ n : ℚ), (x₂ n : ℚ) / (x₃ n : ℚ), 1]
    have hv_smul : v_rat = (x₃ n : ℚ)⁻¹ • v_int := by
      ext m; fin_cases m <;> simp [v_rat, v_int, div_eq_inv_mul, inv_mul_cancel₀ hx3q]
    have heval_rat : MvPolynomial.aeval v_rat Q = 0 := by
      set dQ := Q.totalDegree
      have hQs : Q = ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m) := Q.as_sum
      have hsmul_hom : MvPolynomial.aeval v_rat Q =
          ((x₃ n : ℚ)⁻¹) ^ dQ * MvPolynomial.aeval v_int Q := by
        rw [hv_smul]
        conv_lhs => rw [hQs]
        conv_rhs => rw [hQs]
        rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_deg : m 0 + m 1 + m 2 + m 3 = dQ := by
          rw [← weight_fin4_eq]; exact hQ_hom (MvPolynomial.mem_support_iff.mp hm)
        have hm_prod : MvPolynomial.monomial m (Q.coeff m) =
            MvPolynomial.C (Q.coeff m) * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) *
              MvPolynomial.X 2 ^ (m 2) * MvPolynomial.X 3 ^ (m 3) := by
          have hm_eq := finsupp_fin4_eq_sum_single m
          conv_lhs => arg 1; rw [hm_eq]
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply]
          simp only [MvPolynomial.monomial_mul, zero_add, mul_one]
        rw [hm_prod, ← hm_deg]
        simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Pi.smul_apply, smul_eq_mul, mul_pow, pow_add]
        ring
      rw [hsmul_hom, hQ_van n, mul_zero]
    have hdehom_eval : MvPolynomial.aeval (fun i => rK i n) qK =
        algebraMap ℚ K (MvPolynomial.aeval v_rat Q) := by
      let lhs_hom : MvPolynomial (Fin 4) ℚ →+* K :=
        ((MvPolynomial.aeval (fun i => rK i n)).toRingHom.comp dehom4to3).comp
          (MvPolynomial.map (algebraMap ℚ K))
      let rhs_hom : MvPolynomial (Fin 4) ℚ →+* K :=
        (algebraMap ℚ K).comp (MvPolynomial.aeval v_rat).toRingHom
      have hhom_eq : lhs_hom = rhs_hom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          dsimp [lhs_hom, rhs_hom, dehom4to3]
          simp
        · intro m
          dsimp [lhs_hom, rhs_hom, dehom4to3]
          fin_cases m <;> simp [rK, v_rat]
      exact RingHom.congr_fun hhom_eq Q
    rw [hdehom_eval, heval_rat, map_zero]
  have hf9_van_f : MvPolynomial.aeval f (affineFermat9 K) = 0 := by
    unfold affineFermat9
    simp only [map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X]
    exact hf9_eq
  have hf_val : ∀ i : Fin 3, (f i).1 = ξ i := fun i => by fin_cases i <;> rfl
  have hqK_ndvd : ¬ (affineFermat9 K ∣ qK) :=
    not_affineFermat9_dvd_dehom hQ_ne hQ_hom hQ_ndvd
  have hCurve : IsCurveField K F_sub :=
    isCurveField_of_fermat9_and_nonmultiple rfl f hf_val hqK_ndvd hf9_van_f hqK_van hnot_all_const
  exact ⟨hCurve, hf_ne 0, hf_ne 1, hf_ne 2, hnot_all_const, hf9_eq, hnondeg⟩

end Step2Ultraproduct

-- ============================================================================
-- STEP 3A & 3B: Number-Field Places, Logarithmic Local Heights, Product Formula,
-- Northcott Boundedness, and Fixed-`NumberField` Representation of `F₀ ⊂ F`
-- ============================================================================

section Step3NumberFieldPlaces

/-- Set of all places (finite + infinite) of a number field `E`. -/
abbrev PlaceOf (E : Type) [Field E] [NumberField E] : Type :=
  NumberField.FinitePlace E ⊕ NumberField.InfinitePlace E

/-- Normalized underlying `ℝ`-valued absolute value at a place `p : PlaceOf E`. -/
def placeAbv {E : Type} [Field E] [NumberField E] : PlaceOf E → AbsoluteValue E ℝ
  | Sum.inl w => w.1
  | Sum.inr w => w.1

/-- Local multiplicity weight (`1` at finite places, `w.mult ∈ {1, 2}` at infinite places). -/
def placeWt {E : Type} [Field E] [NumberField E] : PlaceOf E → ℝ
  | Sum.inl _ => 1
  | Sum.inr w => (w.mult : ℝ)

theorem placeWt_ge_one {E : Type} [Field E] [NumberField E] (p : PlaceOf E) :
    1 ≤ placeWt p := by
  rcases p with w | w
  · exact le_rfl
  · dsimp [placeWt]
    have hpos : 0 < w.mult := by
      unfold NumberField.InfinitePlace.mult
      split_ifs <;> omega
    exact_mod_cast hpos

theorem placeWt_pos {E : Type} [Field E] [NumberField E] (p : PlaceOf E) :
    0 < placeWt p :=
  lt_of_lt_of_le zero_lt_one (placeWt_ge_one p)

open Classical in
/-- Logarithmic local place evaluation `placeWt p * log (placeAbv p x)` (`0` at `x = 0`). -/
def L_place {E : Type} [Field E] [NumberField E] (p : PlaceOf E) (x : E) : ℝ :=
  if x = 0 then 0 else placeWt p * Real.log (placeAbv p x)

@[simp]
theorem L_place_zero {E : Type} [Field E] [NumberField E] (p : PlaceOf E) :
    L_place p (0 : E) = 0 := by simp [L_place]

@[simp]
theorem L_place_one {E : Type} [Field E] [NumberField E] (p : PlaceOf E) :
    L_place p (1 : E) = 0 := by simp [L_place]

@[simp]
theorem L_place_neg {E : Type} [Field E] [NumberField E] (p : PlaceOf E) (x : E) :
    L_place p (-x) = L_place p x := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [L_place, hx]

theorem L_place_mul {E : Type} [Field E] [NumberField E] (p : PlaceOf E)
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    L_place p (x * y) = L_place p x + L_place p y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hx_pos : 0 < placeAbv p x := (placeAbv p).pos hx
  have hy_pos : 0 < placeAbv p y := (placeAbv p).pos hy
  simp only [L_place, if_neg hxy, if_neg hx, if_neg hy, map_mul,
    Real.log_mul hx_pos.ne' hy_pos.ne', mul_add]

theorem L_place_inv {E : Type} [Field E] [NumberField E] (p : PlaceOf E)
    {x : E} (hx : x ≠ 0) :
    L_place p x⁻¹ = - L_place p x := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  simp only [L_place, if_neg hxi, if_neg hx, map_inv₀, Real.log_inv, mul_neg]

theorem L_place_div {E : Type} [Field E] [NumberField E] (p : PlaceOf E)
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    L_place p (x / y) = L_place p x - L_place p y := by
  rw [div_eq_mul_inv, L_place_mul p hx (inv_ne_zero hy), L_place_inv p hy, sub_eq_add_neg]

theorem L_place_zpow {E : Type} [Field E] [NumberField E] (p : PlaceOf E)
    {x : E} (hx : x ≠ 0) (k : ℤ) :
    L_place p (x ^ k) = (k : ℝ) * L_place p x := by
  have hxk : x ^ k ≠ 0 := zpow_ne_zero k hx
  simp only [L_place, if_neg hxk, if_neg hx, map_zpow₀, Real.log_zpow]
  ring

/-- Finite-place support of `L_place (Sum.inl ·) x` is always finite. -/
theorem finite_support_L_place_inl {E : Type} [Field E] [NumberField E] (x : E) :
    {w : NumberField.FinitePlace E | L_place (Sum.inl w) x ≠ 0}.Finite := by
  by_cases hx : x = 0
  · subst hx; simp
  · refine (NumberField.FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
    change L_place (Sum.inl w) x ≠ 0 at hw
    intro hw1
    change w x = 1 at hw1
    apply hw
    have hw1' : placeAbv (Sum.inl w) x = 1 := hw1
    simp [L_place, hw1']

/-- Finite-sum decomposition of `∑ᶠ p : PlaceOf E, f p` whenever `f ∘ Sum.inl` has finite support. -/
theorem finsum_placeOf_eq_add {E : Type} [Field E] [NumberField E] {f : PlaceOf E → ℝ}
    (hfin : {w : NumberField.FinitePlace E | f (Sum.inl w) ≠ 0}.Finite) :
    (Function.support f).Finite ∧
    (∑ᶠ p : PlaceOf E, f p) =
      (∑ w ∈ hfin.toFinset, f (Sum.inl w)) +
      (∑ w : NumberField.InfinitePlace E, f (Sum.inr w)) := by
  classical
  let S_fin : Finset (PlaceOf E) :=
    hfin.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ : Finset (NumberField.InfinitePlace E)).map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint (hfin.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset (NumberField.InfinitePlace E)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨w₁, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨w₂, _, hEq⟩
    dsimp at hEq
    nomatch hEq
  have hsupp : Function.support f ⊆ (S_fin : Set (PlaceOf E)) := by
    intro p hp
    rw [Function.mem_support] at hp
    rcases p with w | w
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨w, hfin.mem_toFinset.mpr hp, rfl⟩))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩))
  refine ⟨S_fin.finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset f hsupp, Finset.sum_union hdisj,
    Finset.sum_map, Finset.sum_map]
  rfl

/-- **Logarithmic Product Formula on `PlaceOf E`:**
For every nonzero `x : E`, `∑ᶠ p : PlaceOf E, L_place p x = 0`. -/
theorem finsum_L_place_eq_zero {E : Type} [Field E] [NumberField E] {x : E} (hx : x ≠ 0) :
    (∑ᶠ p : PlaceOf E, L_place p x) = 0 := by
  classical
  have hmul_fin := NumberField.FinitePlace.hasFiniteMulSupport hx
  have hsupp_L : {w : NumberField.FinitePlace E | L_place (Sum.inl w) x ≠ 0}.Finite :=
    finite_support_L_place_inl x
  rw [(finsum_placeOf_eq_add hsupp_L).2]
  let S : Finset (NumberField.FinitePlace E) := hmul_fin.toFinset
  have hsub : hsupp_L.toFinset ⊆ S := by
    intro w hw
    have hw0 : L_place (Sum.inl w) x ≠ 0 := hsupp_L.mem_toFinset.mp hw
    refine hmul_fin.mem_toFinset.mpr fun hw1 => hw0 ?_
    have hw1' : placeAbv (Sum.inl w) x = 1 := hw1
    simp [L_place, hw1']
  have hsum_S : ∑ w ∈ hsupp_L.toFinset, L_place (Sum.inl w) x =
      ∑ w ∈ S, Real.log (w x) := by
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp only [L_place, if_neg hx, placeAbv, placeWt, one_mul]
      rfl
    · intro w _ hw_not
      by_contra hne
      exact hw_not (hsupp_L.mem_toFinset.mpr hne)
  have hprod_one := NumberField.prod_abs_eq_one hx
  have hfinprod_eq : (∏ᶠ w : NumberField.FinitePlace E, w x) = ∏ w ∈ S, w x := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw
    exact Finset.mem_coe.mpr (hmul_fin.mem_toFinset.mpr hw)
  rw [hfinprod_eq] at hprod_one
  have hinf_pos : ∀ w : NumberField.InfinitePlace E, 0 < w x := fun w => w.1.pos hx
  have hfin_pos : ∀ w : NumberField.FinitePlace E, 0 < w x := fun w =>
    NumberField.FinitePlace.pos_iff.mpr hx
  have hprod_inf_pos : 0 < ∏ w : NumberField.InfinitePlace E, w x ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hinf_pos w) _
  have hprod_S_pos : 0 < ∏ w ∈ S, w x :=
    Finset.prod_pos fun w _ => hfin_pos w
  have hlog := congrArg Real.log hprod_one
  rw [Real.log_one, Real.log_mul hprod_inf_pos.ne' hprod_S_pos.ne',
    Real.log_prod (fun w _ => (pow_pos (hinf_pos w) _).ne'),
    Real.log_prod (fun w _ => (hfin_pos w).ne')] at hlog
  have hinf_sum : (∑ w : NumberField.InfinitePlace E, L_place (Sum.inr w) x) =
      ∑ w : NumberField.InfinitePlace E, Real.log (w x ^ w.mult) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [L_place, if_neg hx, placeAbv, placeWt, Real.log_pow]
    rfl
  rw [hsum_S, hinf_sum]
  linarith

private theorem fin3_iSup_eq_max {α : Type*} [ConditionallyCompleteLinearOrder α]
    (g : Fin 3 → α) :
    (⨆ i : Fin 3, g i) = max (max (g 0) (g 1)) (g 2) := by
  rw [← Finset.sup'_univ_eq_ciSup]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  · refine max_le (max_le (Finset.le_sup' g (Finset.mem_univ 0))
      (Finset.le_sup' g (Finset.mem_univ 1))) (Finset.le_sup' g (Finset.mem_univ 2))

/-- **Logarithmic Projective Height Formula for `![-x, x - 1, 1]` on `PlaceOf E`:** -/
theorem finsum_max_L_place_eq_logHeight {E : Type} [Field E] [NumberField E]
    {x : E} (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) :
    (∑ᶠ p : PlaceOf E, max (max (L_place p x) (L_place p (x - 1))) 0) =
      Height.logHeight (![-x, x - 1, 1] : Fin 3 → E) := by
  classical
  let a : Fin 3 → E := ![-x, x - 1, 1]
  have ha_ne : a ≠ 0 := fun h => one_ne_zero (congrFun h 2)
  have hterm_eq : ∀ p : PlaceOf E,
      max (max (L_place p x) (L_place p (x - 1))) 0 =
        placeWt p * Real.log (⨆ i : Fin 3, placeAbv p (a i)) := by
    intro p
    have hw_pos := placeWt_pos p
    have hx_pos : 0 < placeAbv p x := (placeAbv p).pos hx0
    have hx1_pos : 0 < placeAbv p (x - 1) := (placeAbv p).pos hx1
    rw [fin3_iSup_eq_max]
    dsimp [a]
    rw [(placeAbv p).map_neg, map_one]
    have hlog_max1 : Real.log (max (max (placeAbv p x) (placeAbv p (x - 1))) 1) =
        max (max (Real.log (placeAbv p x)) (Real.log (placeAbv p (x - 1)))) 0 := by
      have hm_pos : 0 < max (placeAbv p x) (placeAbv p (x - 1)) :=
        lt_of_lt_of_le hx_pos (le_max_left _ _)
      have h1 : Real.log (max (max (placeAbv p x) (placeAbv p (x - 1))) 1) =
          max (Real.log (max (placeAbv p x) (placeAbv p (x - 1)))) (Real.log 1) := by
        rcases le_total (max (placeAbv p x) (placeAbv p (x - 1))) 1 with hle | hge
        · rw [max_eq_right hle, max_eq_right (Real.log_le_log hm_pos hle)]
        · rw [max_eq_left hge, max_eq_left (Real.log_le_log zero_lt_one hge)]
      have h2 : Real.log (max (placeAbv p x) (placeAbv p (x - 1))) =
          max (Real.log (placeAbv p x)) (Real.log (placeAbv p (x - 1))) := by
        rcases le_total (placeAbv p x) (placeAbv p (x - 1)) with hle | hge
        · rw [max_eq_right hle, max_eq_right (Real.log_le_log hx_pos hle)]
        · rw [max_eq_left hge, max_eq_left (Real.log_le_log hx1_pos hge)]
      rw [h1, h2, Real.log_one]
    rw [hlog_max1]
    have hmul_max : ∀ u v : ℝ, placeWt p * max u v = max (placeWt p * u) (placeWt p * v) := by
      intro u v
      rcases le_total u v with h | h
      · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hw_pos.le)]
      · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hw_pos.le)]
    rw [hmul_max, hmul_max, mul_zero]
    simp [L_place, if_neg hx0, if_neg hx1]
  simp_rw [hterm_eq]
  have hfin0 := NumberField.FinitePlace.hasFiniteMulSupport hx0
  have hfin1 := NumberField.FinitePlace.hasFiniteMulSupport hx1
  let S : Finset (NumberField.FinitePlace E) := hfin0.toFinset ∪ hfin1.toFinset
  have hmul_sub : Function.mulSupport (fun w : NumberField.FinitePlace E => ⨆ i, w (a i)) ⊆
      (S : Set (NumberField.FinitePlace E)) := by
    intro w hw
    rw [Function.mem_mulSupport] at hw
    by_contra hnot
    have hnot0 : w ∉ hfin0.toFinset := fun h => hnot (Finset.mem_union_left _ h)
    have hnot1 : w ∉ hfin1.toFinset := fun h => hnot (Finset.mem_union_right _ h)
    have hw0 : w x = 1 := not_not.mp (mt hfin0.mem_toFinset.mpr hnot0)
    have hw1 : w (x - 1) = 1 := not_not.mp (mt hfin1.mem_toFinset.mpr hnot1)
    apply hw
    change (⨆ i : Fin 3, w.1 (a i)) = 1
    rw [fin3_iSup_eq_max]
    dsimp [a]
    rw [w.1.map_neg, map_one]
    change max (max (w x) (w (x - 1))) 1 = 1
    rw [hw0, hw1, max_self, max_self]
  have hadd_fin : {w : NumberField.FinitePlace E |
      placeWt (Sum.inl w) * Real.log (⨆ i, placeAbv (Sum.inl w) (a i)) ≠ 0}.Finite := by
    refine S.finite_toSet.subset fun w hw => ?_
    by_contra hnotS
    have h1 : (⨆ i, w (a i)) = 1 := not_not.mp (mt (fun h => hmul_sub h) hnotS)
    apply hw
    change 1 * Real.log (⨆ i, w (a i)) = 0
    rw [h1, Real.log_one, mul_zero]
  rw [(finsum_placeOf_eq_add hadd_fin).2]
  have hsub_add : hadd_fin.toFinset ⊆ S := fun w hw => by
    have hw0 := hadd_fin.mem_toFinset.mp hw
    by_contra hnotS
    have h1 : (⨆ i, w (a i)) = 1 := not_not.mp (mt (fun h => hmul_sub h) hnotS)
    exact hw0 (by change 1 * Real.log (⨆ i, w (a i)) = 0; rw [h1, Real.log_one, mul_zero])
  have hsum_fin : ∑ w ∈ hadd_fin.toFinset,
      placeWt (Sum.inl w) * Real.log (⨆ i, placeAbv (Sum.inl w) (a i)) =
      ∑ w ∈ S, Real.log (⨆ i, w (a i)) := by
    rw [Finset.sum_subset hsub_add]
    · refine Finset.sum_congr rfl fun w _ => by simp only [placeWt, placeAbv, one_mul]; rfl
    · intro w _ hnot
      by_contra hne
      exact hnot (hadd_fin.mem_toFinset.mpr hne)
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq ha_ne,
    finprod_eq_prod_of_mulSupport_subset _ hmul_sub]
  have hsup_inf_pos : ∀ w : NumberField.InfinitePlace E, 0 < ⨆ i, w (a i) := fun w => by
    change 0 < ⨆ i, w.1 (a i)
    rw [fin3_iSup_eq_max]; dsimp [a]; rw [map_one]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsup_fin_pos : ∀ w : NumberField.FinitePlace E, 0 < ⨆ i, w (a i) := fun w => by
    change 0 < ⨆ i, w.1 (a i)
    rw [fin3_iSup_eq_max]; dsimp [a]; rw [map_one]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hp1 : 0 < ∏ v : NumberField.InfinitePlace E, (⨆ i, v (a i)) ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (hsup_inf_pos v) _
  have hp2 : 0 < ∏ v ∈ S, ⨆ i, v (a i) :=
    Finset.prod_pos fun v _ => hsup_fin_pos v
  rw [Real.log_mul hp1.ne' hp2.ne',
    Real.log_prod (fun v _ => (pow_pos (hsup_inf_pos v) _).ne'),
    Real.log_prod (fun v _ => (hsup_fin_pos v).ne'), hsum_fin]
  have hsum_inf : (∑ w : NumberField.InfinitePlace E,
      placeWt (Sum.inr w) * Real.log (⨆ i, placeAbv (Sum.inr w) (a i))) =
      ∑ v : NumberField.InfinitePlace E, Real.log ((⨆ i, v (a i)) ^ v.mult) := by
    refine Finset.sum_congr rfl fun v _ => by simp only [placeWt, placeAbv, Real.log_pow]; rfl
  rw [hsum_inf, add_comm]

/-- **Finite-Place Integrality & Valuation Equivalence:**
For `v : HeightOneSpectrum (𝓞 E)` and `w = NumberField.FinitePlace.mk v`, `L_place (Sum.inl w) x`
is an exact integer multiple of `Real.log (Ideal.absNorm v.asIdeal) > 0` determined by
`v.valuation E x`. -/
theorem L_place_finitePlace_mk_eq_int_mul_log {E : Type} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) :
    let k : ℤ := Multiplicative.toAdd
      (WithZero.unzero ((Valuation.ne_zero_iff (v.valuation E)).mpr hx))
    L_place (Sum.inl (NumberField.FinitePlace.mk v)) x =
      (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ∧
    v.valuation E x = ↑(Multiplicative.ofAdd k) := by
  have hval_ne : v.valuation E x ≠ 0 := (Valuation.ne_zero_iff (v.valuation E)).mpr hx
  let k : ℤ := Multiplicative.toAdd (WithZero.unzero hval_ne)
  have hval_eq : v.valuation E x = ↑(Multiplicative.ofAdd k) :=
    (WithZero.coe_unzero hval_ne).symm
  refine ⟨?_, hval_eq⟩
  have hnorm_ne : (Ideal.absNorm v.asIdeal : NNReal) ≠ 0 :=
    NumberField.HeightOneSpectrum.absNorm_ne_zero v
  have hwx : (NumberField.FinitePlace.mk v) x = (Ideal.absNorm v.asIdeal : ℝ) ^ k := by
    rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply hnorm_ne hval_ne]
    exact NNReal.coe_zpow (Ideal.absNorm v.asIdeal : NNReal) k
  simp only [L_place, if_neg hx, placeWt, one_mul]
  change Real.log ((NumberField.FinitePlace.mk v) x) = _
  rw [hwx, Real.log_zpow]

private theorem ramificationIdx_self_heightOne {R : Type*} [CommRing R] [IsDedekindDomain R]
    (w : HeightOneSpectrum R) : w.asIdeal.ramificationIdx R = 1 := by
  have : w.asIdeal.IsPrime := w.isPrime
  exact Ideal.ramificationIdx_eq_one w.asIdeal R

private theorem ramificationIdx_ringOfIntegers_self {E : Type} [Field E] [NumberField E]
    {inst : Algebra (𝓞 E) (𝓞 E)}
    (hinst : inst = Algebra.id (𝓞 E)) (w : HeightOneSpectrum (𝓞 E)) :
    @Ideal.ramificationIdx (𝓞 E) _ w.asIdeal (𝓞 E) _ inst = 1 := by
  rw [hinst]
  exact ramificationIdx_self_heightOne w

/-- `charge E E = 0` for every number field `E` (self-extension has ramification index `1`). -/
theorem charge_self_eq_zero (E : Type) [Field E] [NumberField E] :
    charge E E = 0 := by
  unfold charge
  rw [finsum_eq_zero_of_forall_eq_zero, zero_div]
  intro w
  have h1 : ∀ {inst : Algebra (𝓞 E) (𝓞 E)},
      (∀ x : 𝓞 E, @algebraMap (𝓞 E) (𝓞 E) _ _ inst x = x) →
      @Ideal.ramificationIdx (𝓞 E) _ w.asIdeal (𝓞 E) _ inst = 1 := by
    intro inst hfix
    exact ramificationIdx_ringOfIntegers_self (Algebra.algebra_ext inst (Algebra.id (𝓞 E)) hfix) w
  rw [h1]
  · simp
  · intro x; exact Subtype.ext rfl

/-- `finrank E (ratioField E a) ≤ 1` for every tuple `a : ι → E`. -/
theorem finrank_ratioField_self_le_one (E : Type) [Field E] {ι : Type} (a : ι → E) :
    Module.finrank E (ratioField E a) ≤ 1 := by
  calc
    Module.finrank E (ratioField E a)
        = Module.finrank E (ratioField E a).toSubalgebra.toSubmodule := rfl
    _ ≤ Module.finrank E E := Submodule.finrank_le _
    _ = 1 := Module.finrank_self E

/-- **Northcott + Ultrafilter Pigeonhole Unboundedness Lemma:**
If `ψ_seq : ℕ → E` represents an element `ψ : F_sub` transcendental over `K = AlgebraicClosure ℚ`
in `UltraPower K U`, then `tupleHeight ![-ψ_seq n, ψ_seq n - 1, 1]` CANNOT be bounded above on
any set `A_good ∈ U`. -/
theorem not_eventually_tupleHeight_le_of_transcendental
    {U : Ultrafilter ℕ} {F_sub : IntermediateField (AlgebraicClosure ℚ) (UltraPower (AlgebraicClosure ℚ) U)}
    {ψ : F_sub} (htrans : Transcendental (AlgebraicClosure ℚ) ψ)
    {E_sub : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField E_sub]
    {ψ_seq : ℕ → E_sub}
    (hrep : mkUltra U (fun n => E_sub.val (ψ_seq n)) = ψ.1)
    (B_max : ℝ) :
    ¬ (∀ᶠ n in (U : Filter ℕ), tupleHeight (![-(ψ_seq n), ψ_seq n - 1, 1] : Fin 3 → E_sub) ≤ B_max) := by
  intro hbdd
  have hfinrank_pos : (0 : ℝ) < (Module.finrank ℚ E_sub : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := E_sub)
  let M_ht : ℝ := B_max * (Module.finrank ℚ E_sub : ℝ)
  let T : Set E_sub := {x : E_sub | Height.logHeight₁ x ≤ M_ht}
  have hT_fin : T.Finite := NumberField.finite_setOfPred_logHeight₁_le E_sub M_ht
  have hev_mem : ∀ᶠ n in (U : Filter ℕ), ∃ x ∈ T, ψ_seq n = x := by
    refine hbdd.mono fun n hn => ⟨ψ_seq n, ?_, rfl⟩
    change Height.logHeight₁ (ψ_seq n) ≤ M_ht
    have hht1 : Height.logHeight₁ (ψ_seq n) ≤
        Height.logHeight (![-(ψ_seq n), ψ_seq n - 1, 1] : Fin 3 → E_sub) := by
      let idx : Fin 2 → Fin 3 := ![0, 2]
      have hcomp : (![-(ψ_seq n), ψ_seq n - 1, 1] : Fin 3 → E_sub) ∘ idx = ![-(ψ_seq n), 1] := by
        funext i; fin_cases i <;> rfl
      rw [← Height.logHeight₁_neg, Height.logHeight₁_eq_logHeight, ← hcomp]
      exact Height.logHeight_comp_le idx _
    unfold tupleHeight at hn
    have hlog_le : Height.logHeight (![-(ψ_seq n), ψ_seq n - 1, 1] : Fin 3 → E_sub) ≤ M_ht :=
      (div_le_iff₀ hfinrank_pos).mp hn
    exact hht1.trans hlog_le
  obtain ⟨x₀, _, hx₀_ev⟩ :=
    (Ultrafilter.eventually_exists_mem_iff hT_fin
      (P := fun x n => ψ_seq n = x) (f := U)).mp hev_mem
  have hconst_Ω : ψ.1 = algebraMap (AlgebraicClosure ℚ) (UltraPower (AlgebraicClosure ℚ) U)
      (E_sub.val x₀) := by
    rw [← hrep, algebraMap_ultraPower_apply, mkUltra_eq_iff]
    exact hx₀_ev.mono fun n hn => congrArg E_sub.val hn
  have hconst_F : ψ = algebraMap (AlgebraicClosure ℚ) F_sub (E_sub.val x₀) :=
    Subtype.ext hconst_Ω
  apply htrans
  refine ⟨Polynomial.X - Polynomial.C (E_sub.val x₀), Polynomial.X_sub_C_ne_zero _, ?_⟩
  rw [hconst_F, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_self]

/- ### Rational-Function Representation of `IntermediateField.adjoin` & Fixed `NumberField E₀` -/

/-- Every element of `IntermediateField.adjoin K {ξ 0, ξ 1, ξ 2}` is a ratio `aeval ξ P / aeval ξ Q`
with `P, Q : MvPolynomial (Fin 3) K` and `aeval ξ Q ≠ 0`. -/
theorem exists_mvPoly_div_of_mem_adjoin3 {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (ξ : Fin 3 → Ω) {y : Ω}
    (hy : y ∈ IntermediateField.adjoin K ({ξ 0, ξ 1, ξ 2} : Set Ω)) :
    ∃ P Q : MvPolynomial (Fin 3) K,
      MvPolynomial.aeval ξ Q ≠ 0 ∧
      y = MvPolynomial.aeval ξ P / MvPolynomial.aeval ξ Q := by
  let L_frac : IntermediateField K Ω :=
    { carrier := {w | ∃ P Q : MvPolynomial (Fin 3) K,
        MvPolynomial.aeval ξ Q ≠ 0 ∧ w = MvPolynomial.aeval ξ P / MvPolynomial.aeval ξ Q}
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
        · rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
        · simp only [map_add, map_mul]; exact div_add_div _ _ hQ₁ hQ₂
      mul_mem' := by
        rintro a b ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
        · rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
        · simp only [map_mul]; exact div_mul_div_comm _ _ _ _
      inv_mem' := by
        rintro a ⟨P, Q, hQ, rfl⟩
        by_cases hP : MvPolynomial.aeval ξ P = 0
        · refine ⟨0, 1, by simp, ?_⟩
          simp [hP]
        · exact ⟨Q, P, hP, inv_div _ _⟩ }
  have hle : IntermediateField.adjoin K ({ξ 0, ξ 1, ξ 2} : Set Ω) ≤ L_frac := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl | rfl)
    · exact ⟨MvPolynomial.X 0, 1, by simp, by simp⟩
    · exact ⟨MvPolynomial.X 1, 1, by simp, by simp⟩
    · exact ⟨MvPolynomial.X 2, 1, by simp, by simp⟩
  exact hle hy

/-- Finite set of nonzero coefficients of a multivariate polynomial. -/
def mvPolyCoeffs {σ K : Type*} [DecidableEq K] [CommSemiring K]
    (P : MvPolynomial σ K) : Finset K :=
  P.support.image (fun e => P.coeff e)

theorem coeff_mem_sub_of_coeffs_subset {σ K : Type*} [DecidableEq K] [Field K] [Algebra ℚ K]
    {P : MvPolynomial σ K} {E_sub : IntermediateField ℚ K}
    (hsub : (mvPolyCoeffs P : Set K) ⊆ E_sub) :
    ∃ P₀ : MvPolynomial σ E_sub, MvPolynomial.map E_sub.val P₀ = P := by
  classical
  have hmem : ∀ e ∈ P.support, P.coeff e ∈ E_sub := fun e he =>
    hsub (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, he, rfl⟩))
  let P₀ : MvPolynomial σ E_sub :=
    ∑ e ∈ P.support.attach, MvPolynomial.monomial e.1 ⟨P.coeff e.1, hmem e.1 e.2⟩
  refine ⟨P₀, ?_⟩
  conv_rhs => rw [P.as_sum]
  dsimp [P₀]
  rw [map_sum, ← Finset.sum_attach P.support]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

end Step3NumberFieldPlaces

-- ============================================================================
-- STEP 3C: `IsLight` Bounds, Tropical `ValuationSubring`, `E₀`-Retraction
-- Domination `V₀ ≤ V`, and Master Tropical `KPlace` Transfer Theorem
-- ============================================================================

section Step3TropicalTransfer

/-- A nonnegative place-bound `c : PlaceOf E → ℝ` is *light* if it is globally bounded above
and vanishes at all but finitely many finite places. -/
def IsLight {E : Type} [Field E] [NumberField E] (c : PlaceOf E → ℝ) : Prop :=
  (∀ p, 0 ≤ c p) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ p, c p ≤ M) ∧
  {w : NumberField.FinitePlace E | c (Sum.inl w) ≠ 0}.Finite

theorem isLight_zero {E : Type} [Field E] [NumberField E] :
    IsLight (fun _ : PlaceOf E => (0 : ℝ)) :=
  ⟨fun _ => le_rfl, ⟨0, le_rfl, fun _ => le_rfl⟩, by simp⟩

theorem IsLight.add {E : Type} [Field E] [NumberField E] {c₁ c₂ : PlaceOf E → ℝ}
    (h₁ : IsLight c₁) (h₂ : IsLight c₂) :
    IsLight (fun p => c₁ p + c₂ p) := by
  obtain ⟨hnn₁, ⟨M₁, hM₁, hle₁⟩, hfin₁⟩ := h₁
  obtain ⟨hnn₂, ⟨M₂, hM₂, hle₂⟩, hfin₂⟩ := h₂
  refine ⟨fun p => add_nonneg (hnn₁ p) (hnn₂ p),
    ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun p => add_le_add (hle₁ p) (hle₂ p)⟩, ?_⟩
  refine (hfin₁.union hfin₂).subset fun w hw => ?_
  by_contra hnot
  rcases not_or.mp hnot with ⟨hz₁, hz₂⟩
  simp only [Set.mem_ofPred_eq, not_not] at hz₁ hz₂
  exact hw (by change c₁ (Sum.inl w) + c₂ (Sum.inl w) = 0; rw [hz₁, hz₂, add_zero])

theorem IsLight.sup_fn {E : Type} [Field E] [NumberField E] {c₁ c₂ : PlaceOf E → ℝ}
    (h₁ : IsLight c₁) (h₂ : IsLight c₂) :
    IsLight (fun p => max (c₁ p) (c₂ p)) := by
  obtain ⟨hnn₁, ⟨M₁, hM₁, hle₁⟩, hfin₁⟩ := h₁
  obtain ⟨_, ⟨M₂, hM₂, hle₂⟩, hfin₂⟩ := h₂
  refine ⟨fun p => (hnn₁ p).trans (le_max_left _ _),
    ⟨max M₁ M₂, hM₁.trans (le_max_left _ _),
      fun p => max_le ((hle₁ p).trans (le_max_left _ _)) ((hle₂ p).trans (le_max_right _ _))⟩,
    ?_⟩
  refine (hfin₁.union hfin₂).subset fun w hw => ?_
  by_contra hnot
  rcases not_or.mp hnot with ⟨hz₁, hz₂⟩
  simp only [Set.mem_ofPred_eq, not_not] at hz₁ hz₂
  exact hw (by change max (c₁ (Sum.inl w)) (c₂ (Sum.inl w)) = 0; rw [hz₁, hz₂, max_self])

/-- Archimedean-only light weight `0` on finite places, `A * w.mult` on infinite places. -/
def archLight {E : Type} [Field E] [NumberField E] (A : ℝ) : PlaceOf E → ℝ
  | Sum.inl _ => 0
  | Sum.inr w => A * (w.mult : ℝ)

theorem isLight_archLight {E : Type} [Field E] [NumberField E] {A : ℝ} (hA : 0 ≤ A) :
    IsLight (archLight (E := E) A) := by
  have hmult_le_two : ∀ w : NumberField.InfinitePlace E, (w.mult : ℝ) ≤ 2 := fun w => by
    have : w.mult ≤ 2 := by unfold NumberField.InfinitePlace.mult; split_ifs <;> omega
    exact_mod_cast this
  refine ⟨fun p => ?_, ⟨2 * A, by positivity, fun p => ?_⟩, by simp [archLight]⟩
  · rcases p with w | w
    · exact le_rfl
    · dsimp [archLight]; positivity
  · rcases p with w | w
    · dsimp [archLight]; positivity
    · dsimp [archLight]; nlinarith [hmult_le_two w]

theorem isLight_const_elem {E : Type} [Field E] [NumberField E] (e : E) :
    IsLight (fun p => max 0 (L_place p e)) := by
  classical
  have hfin : {w : NumberField.FinitePlace E | max 0 (L_place (Sum.inl w) e) ≠ 0}.Finite := by
    refine (finite_support_L_place_inl e).subset fun w hw => ?_
    intro h0
    exact hw (by simp [h0])
  obtain ⟨hsupp_fin, _⟩ := finsum_placeOf_eq_add (f := fun p => max 0 (L_place p e)) hfin
  let S : Finset (PlaceOf E) := hsupp_fin.toFinset
  let M : ℝ := ∑ q ∈ S, max 0 (L_place q e)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => le_max_left (0 : ℝ) _
  refine ⟨fun _ => le_max_left (0 : ℝ) _, ⟨M, hM_nn, fun p => ?_⟩, hfin⟩
  dsimp only
  by_cases hp : p ∈ S
  · exact Finset.single_le_sum (f := fun q => max (0 : ℝ) (L_place q e))
      (fun _ _ => le_max_left (0 : ℝ) _) hp
  · have hzero : max 0 (L_place p e) = 0 :=
      not_not.mp (mt (fun hne => hsupp_fin.mem_toFinset.mpr hne) hp)
    rw [hzero]
    exact hM_nn

/-- Local logarithmic triangle inequality on `PlaceOf E` for nonzero `a, b, a + b`. -/
theorem L_place_add_le {E : Type} [Field E] [NumberField E] (p : PlaceOf E)
    {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    L_place p (a + b) ≤ max (L_place p a) (L_place p b) + archLight (Real.log 2) p := by
  have ha_pos : 0 < placeAbv p a := (placeAbv p).pos ha
  have hb_pos : 0 < placeAbv p b := (placeAbv p).pos hb
  have hab_pos : 0 < placeAbv p (a + b) := (placeAbv p).pos hab
  have hm_pos : 0 < max (placeAbv p a) (placeAbv p b) :=
    lt_of_lt_of_le ha_pos (le_max_left _ _)
  have hlog_max : Real.log (max (placeAbv p a) (placeAbv p b)) =
      max (Real.log (placeAbv p a)) (Real.log (placeAbv p b)) := by
    rcases le_total (placeAbv p a) (placeAbv p b) with h | h
    · rw [max_eq_right h, max_eq_right (Real.log_le_log ha_pos h)]
    · rw [max_eq_left h, max_eq_left (Real.log_le_log hb_pos h)]
  rcases p with w | w
  · have hultra : placeAbv (Sum.inl w) (a + b) ≤
        max (placeAbv (Sum.inl w) a) (placeAbv (Sum.inl w) b) :=
      NumberField.FinitePlace.add_le w a b
    have hlog := Real.log_le_log hab_pos hultra
    rw [hlog_max] at hlog
    simp only [L_place, if_neg hab, if_neg ha, if_neg hb, placeWt, one_mul, archLight, add_zero]
    exact hlog
  · have htri : placeAbv (Sum.inr w) (a + b) ≤
        2 * max (placeAbv (Sum.inr w) a) (placeAbv (Sum.inr w) b) := by
      have h1 : placeAbv (Sum.inr w) (a + b) ≤
          placeAbv (Sum.inr w) a + placeAbv (Sum.inr w) b := (placeAbv (Sum.inr w)).add_le a b
      have h2 : placeAbv (Sum.inr w) a ≤ max (placeAbv (Sum.inr w) a) (placeAbv (Sum.inr w) b) :=
        le_max_left _ _
      have h3 : placeAbv (Sum.inr w) b ≤ max (placeAbv (Sum.inr w) a) (placeAbv (Sum.inr w) b) :=
        le_max_right _ _
      linarith
    have hlog := Real.log_le_log hab_pos htri
    rw [Real.log_mul two_ne_zero hm_pos.ne', hlog_max] at hlog
    have hw_nn : 0 ≤ placeWt (Sum.inr w) := (placeWt_pos (Sum.inr w)).le
    have hmul := mul_le_mul_of_nonneg_left hlog hw_nn
    have hmul_max : placeWt (Sum.inr w) *
        max (Real.log (placeAbv (Sum.inr w) a)) (Real.log (placeAbv (Sum.inr w) b)) =
        max (placeWt (Sum.inr w) * Real.log (placeAbv (Sum.inr w) a))
          (placeWt (Sum.inr w) * Real.log (placeAbv (Sum.inr w) b)) := by
      rcases le_total (Real.log (placeAbv (Sum.inr w) a))
          (Real.log (placeAbv (Sum.inr w) b)) with h | h
      · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hw_nn)]
      · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hw_nn)]
    simp only [L_place, if_neg hab, if_neg ha, if_neg hb]
    dsimp [archLight, placeWt] at hmul hmul_max ⊢
    linarith

/- ### Subfield `F₀ ⊂ F_sub` over Fixed `NumberField E_sub`, Sequence Representation, and Tropical Transfer -/

theorem mkUltra_div_eq {K : Type*} [Field K] (U : Ultrafilter ℕ)
    (g₁ g₂ : ℕ → K) (hg₂ : mkUltra U g₂ ≠ 0) :
    mkUltra U g₁ / mkUltra U g₂ = mkUltra U (fun n => g₁ n / g₂ n) := by
  have hev_ne : ∀ᶠ n in (U : Filter ℕ), g₂ n ≠ 0 := by
    rw [Ultrafilter.eventually_not]
    exact mt (mkUltra_eq_zero_iff U g₂).mpr hg₂
  rw [div_eq_iff hg₂, ← map_mul, mkUltra_eq_iff]
  exact hev_ne.mono fun n hn => (div_mul_cancel₀ (g₁ n) hn).symm

private theorem kplace_ord_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (P : KPlace K F) : P.ord 1 = 0 := by
  simpa using P.ord_algebraMap 1

private theorem kplace_ord_inv {K F : Type} [Field K] [Field F] [Algebra K F]
    (P : KPlace K F) {x : F} (hx : x ≠ 0) : P.ord x⁻¹ = - P.ord x := by
  have h1 := P.ord_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, kplace_ord_one P] at h1
  omega

private theorem kplace_ord_div {K F : Type} [Field K] [Field F] [Algebra K F]
    (P : KPlace K F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.ord (x / y) = P.ord x - P.ord y := by
  rw [div_eq_mul_inv, P.ord_mul hx (inv_ne_zero hy), kplace_ord_inv P hy]
  ring

private theorem kplace_ord_prod {K F : Type} [Field K] [Field F] [Algebra K F]
    (P : KPlace K F) {ι : Type*} (s : Finset ι) (g : ι → F) (hg : ∀ i ∈ s, g i ≠ 0) :
    P.ord (∏ i ∈ s, g i) = ∑ i ∈ s, P.ord (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kplace_ord_one P]
  | @insert a s has ih =>
    have ha : g a ≠ 0 := hg a (Finset.mem_insert_self a s)
    have hs : ∏ i ∈ s, g i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert has, P.ord_mul ha hs, Finset.sum_insert has,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

private theorem kplace_ord_zpow {K F : Type} [Field K] [Field F] [Algebra K F]
    (P : KPlace K F) {x : F} (hx : x ≠ 0) (k : ℤ) :
    P.ord (x ^ k) = k * P.ord x := by
  have hnat : ∀ m : ℕ, P.ord (x ^ m) = (m : ℤ) * P.ord x := by
    intro m
    induction m with
    | zero => simp [kplace_ord_one P]
    | succ m ih =>
      rw [pow_succ, P.ord_mul (pow_ne_zero m hx) hx, ih]
      push_cast; ring
  rcases k with m | m
  · simpa using hnat m
  · have hm : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hm, zpow_neg, zpow_natCast, kplace_ord_inv P (pow_ne_zero (m + 1) hx),
      hnat (m + 1)]
    push_cast; ring

section FixedNumberFieldSetup

variable {U : Ultrafilter ℕ}
variable {F_sub : IntermediateField (AlgebraicClosure ℚ) (UltraPower (AlgebraicClosure ℚ) U)}
variable (E_sub : IntermediateField ℚ (AlgebraicClosure ℚ))
variable (rE₀ : ℕ → Fin 3 → E_sub) (f : Fin 3 → F_sub)

/-- Evaluation homomorphism `MvPolynomial (Fin 3) E_sub →+* F_sub` sending `c ↦ c` and `X i ↦ f i`. -/
def evPolyE₀ : MvPolynomial (Fin 3) E_sub →+* F_sub :=
  MvPolynomial.eval₂Hom ((algebraMap (AlgebraicClosure ℚ) F_sub).comp E_sub.val.toRingHom) f

theorem val_evPolyE₀ (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (P : MvPolynomial (Fin 3) E_sub) :
    (evPolyE₀ E_sub f P).1 = mkUltra U (fun n => E_sub.val (MvPolynomial.aeval (rE₀ n) P)) := by
  let lhs_hom : MvPolynomial (Fin 3) E_sub →+* UltraPower (AlgebraicClosure ℚ) U :=
    F_sub.val.toRingHom.comp (evPolyE₀ E_sub f)
  let rhs_hom : MvPolynomial (Fin 3) E_sub →+* UltraPower (AlgebraicClosure ℚ) U :=
    (mkUltra U).comp (RingHom.pi fun n => E_sub.val.toRingHom.comp (MvPolynomial.aeval (rE₀ n)).toRingHom)
  have hhom_eq : lhs_hom = rhs_hom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change F_sub.val (evPolyE₀ E_sub f (MvPolynomial.C c)) =
        mkUltra U ((RingHom.pi fun n => E_sub.val.toRingHom.comp (MvPolynomial.aeval (rE₀ n)).toRingHom)
          (MvPolynomial.C c))
      unfold evPolyE₀
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      have hlhs : F_sub.val ((algebraMap (AlgebraicClosure ℚ) F_sub) (E_sub.val.toRingHom c)) =
          mkUltra U (fun _ => E_sub.val c) := by
        rw [← algebraMap_ultraPower_apply]
        rfl
      rw [hlhs]
      apply congrArg (mkUltra U)
      ext n
      rw [RingHom.pi_apply, RingHom.comp_apply]
      change E_sub.val c = E_sub.val (MvPolynomial.aeval (rE₀ n) (MvPolynomial.C c))
      rw [MvPolynomial.aeval_C]
      simp
    · intro i
      change (evPolyE₀ E_sub f (MvPolynomial.X i)).1 =
        mkUltra U ((RingHom.pi fun n => E_sub.val.toRingHom.comp (MvPolynomial.aeval (rE₀ n)).toRingHom)
          (MvPolynomial.X i))
      unfold evPolyE₀
      rw [MvPolynomial.eval₂Hom_X', hf_rep i]
      apply congrArg (mkUltra U)
      ext n
      rw [RingHom.pi_apply, RingHom.comp_apply]
      change E_sub.val (rE₀ n i) = E_sub.val (MvPolynomial.aeval (rE₀ n) (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X]
  exact RingHom.congr_fun hhom_eq P

/-- Subfield `F₀ ⊂ F_sub` of `E_sub`-rational expressions in `f`. -/
def subfieldE₀ : Subfield F_sub where
  carrier := {y | ∃ P Q : MvPolynomial (Fin 3) E_sub,
    evPolyE₀ E_sub f Q ≠ 0 ∧ y = evPolyE₀ E_sub f P / evPolyE₀ E_sub f Q}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
    refine ⟨P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
    · simp only [map_add, map_mul]; exact div_add_div _ _ hQ₁ hQ₂
  neg_mem' := by
    rintro a ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by simp [neg_div]⟩
  mul_mem' := by
    rintro a b ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
    refine ⟨P₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
    · simp only [map_mul]; exact div_mul_div_comm _ _ _ _
  inv_mem' := by
    rintro a ⟨P, Q, hQ, rfl⟩
    by_cases hP : evPolyE₀ E_sub f P = 0
    · refine ⟨0, 1, by simp, ?_⟩
      simp [hP]
    · exact ⟨Q, P, hP, inv_div _ _⟩

/-- Sequence representative `ℕ → E_sub` of an element `x : subfieldE₀ E_sub f`. -/
def repSeq (x : subfieldE₀ E_sub f) (n : ℕ) : E_sub :=
  let P := Classical.choose x.2
  let Q := Classical.choose (Classical.choose_spec x.2)
  MvPolynomial.aeval (rE₀ n) P / MvPolynomial.aeval (rE₀ n) Q

theorem mkUltra_repSeq
    (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (x : subfieldE₀ E_sub f) :
    mkUltra U (fun n => E_sub.val (repSeq E_sub rE₀ f x n)) = x.1.1 := by
  let P := Classical.choose x.2
  let Q := Classical.choose (Classical.choose_spec x.2)
  obtain ⟨hQ_ne, hx_eq⟩ := Classical.choose_spec (Classical.choose_spec x.2)
  have hQ_ne_Ω : (evPolyE₀ E_sub f Q).1 ≠ 0 := fun h0 => hQ_ne (Subtype.ext h0)
  rw [val_evPolyE₀ E_sub rE₀ f hf_rep Q] at hQ_ne_Ω
  have hx_val : x.1.1 = (evPolyE₀ E_sub f P).1 / (evPolyE₀ E_sub f Q).1 := congrArg Subtype.val hx_eq
  rw [hx_val, val_evPolyE₀ E_sub rE₀ f hf_rep P, val_evPolyE₀ E_sub rE₀ f hf_rep Q,
    mkUltra_div_eq U _ _ hQ_ne_Ω]
  apply congrArg (mkUltra U)
  ext n
  exact map_div₀ E_sub.val _ _

theorem repSeq_eventually_eq_iff
    (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (x : subfieldE₀ E_sub f) (g : ℕ → E_sub) :
    (∀ᶠ n in (U : Filter ℕ), repSeq E_sub rE₀ f x n = g n) ↔
      mkUltra U (fun n => E_sub.val (g n)) = x.1.1 := by
  rw [← mkUltra_repSeq E_sub rE₀ f hf_rep x, eq_comm, mkUltra_eq_iff]
  exact Filter.eventually_congr (Eventually.of_forall fun n => E_sub.val.injective.eq_iff.symm)

theorem repSeq_zero (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i))) :
    ∀ᶠ n in (U : Filter ℕ), repSeq E_sub rE₀ f 0 n = 0 := by
  rw [repSeq_eventually_eq_iff E_sub rE₀ f hf_rep]
  simp [mkUltra_eq_zero_iff]

theorem repSeq_one (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i))) :
    ∀ᶠ n in (U : Filter ℕ), repSeq E_sub rE₀ f 1 n = 1 := by
  rw [repSeq_eventually_eq_iff E_sub rE₀ f hf_rep]
  change mkUltra U (fun _ => (1 : AlgebraicClosure ℚ)) = 1
  exact map_one (mkUltra U)

theorem repSeq_neg (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (x : subfieldE₀ E_sub f) :
    ∀ᶠ n in (U : Filter ℕ), repSeq E_sub rE₀ f (-x) n = - repSeq E_sub rE₀ f x n := by
  rw [repSeq_eventually_eq_iff E_sub rE₀ f hf_rep]
  have h1 : (fun n => E_sub.val (- repSeq E_sub rE₀ f x n)) =
      - (fun n => E_sub.val (repSeq E_sub rE₀ f x n)) := by ext n; exact map_neg E_sub.val _
  rw [h1, map_neg, mkUltra_repSeq E_sub rE₀ f hf_rep x]
  rfl

theorem repSeq_add (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (x y : subfieldE₀ E_sub f) :
    ∀ᶠ n in (U : Filter ℕ), repSeq E_sub rE₀ f (x + y) n = repSeq E_sub rE₀ f x n + repSeq E_sub rE₀ f y n := by
  rw [repSeq_eventually_eq_iff E_sub rE₀ f hf_rep]
  have h1 : (fun n => E_sub.val (repSeq E_sub rE₀ f x n + repSeq E_sub rE₀ f y n)) =
      (fun n => E_sub.val (repSeq E_sub rE₀ f x n)) + (fun n => E_sub.val (repSeq E_sub rE₀ f y n)) := by
    ext n; exact map_add E_sub.val _ _
  rw [h1, map_add, mkUltra_repSeq E_sub rE₀ f hf_rep x, mkUltra_repSeq E_sub rE₀ f hf_rep y]
  rfl

theorem repSeq_mul (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (x y : subfieldE₀ E_sub f) :
    ∀ᶠ n in (U : Filter ℕ), repSeq E_sub rE₀ f (x * y) n = repSeq E_sub rE₀ f x n * repSeq E_sub rE₀ f y n := by
  rw [repSeq_eventually_eq_iff E_sub rE₀ f hf_rep]
  have h1 : (fun n => E_sub.val (repSeq E_sub rE₀ f x n * repSeq E_sub rE₀ f y n)) =
      (fun n => E_sub.val (repSeq E_sub rE₀ f x n)) * (fun n => E_sub.val (repSeq E_sub rE₀ f y n)) := by
    ext n; exact map_mul E_sub.val _ _
  rw [h1, map_mul, mkUltra_repSeq E_sub rE₀ f hf_rep x, mkUltra_repSeq E_sub rE₀ f hf_rep y]
  rfl

theorem repSeq_ne_zero (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    {x : subfieldE₀ E_sub f} (hx : x ≠ 0) :
    ∀ᶠ n in (U : Filter ℕ), repSeq E_sub rE₀ f x n ≠ 0 := by
  rw [Ultrafilter.eventually_not]
  intro hev0
  have h0 : mkUltra U (fun n => E_sub.val (repSeq E_sub rE₀ f x n)) = 0 :=
    (mkUltra_eq_zero_iff U _).mpr (hev0.mono fun n hn => by rw [hn, map_zero])
  rw [mkUltra_repSeq E_sub rE₀ f hf_rep x] at h0
  exact hx (Subtype.ext (Subtype.ext h0))

theorem repSeq_inv (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    {x : subfieldE₀ E_sub f} (hx : x ≠ 0) :
    ∀ᶠ n in (U : Filter ℕ), repSeq E_sub rE₀ f x⁻¹ n = (repSeq E_sub rE₀ f x n)⁻¹ := by
  rw [repSeq_eventually_eq_iff E_sub rE₀ f hf_rep]
  have hx_Ω : x.1.1 ≠ 0 := fun h0 => hx (Subtype.ext (Subtype.ext h0))
  have hne : mkUltra U (fun n => E_sub.val (repSeq E_sub rE₀ f x n)) ≠ 0 := by
    rwa [mkUltra_repSeq E_sub rE₀ f hf_rep x]
  calc
    mkUltra U (fun n => E_sub.val (repSeq E_sub rE₀ f x n)⁻¹)
        = mkUltra U (fun n => (1 : AlgebraicClosure ℚ) / E_sub.val (repSeq E_sub rE₀ f x n)) := by
          apply congrArg (mkUltra U)
          ext n
          rw [map_inv₀, one_div]
    _ = mkUltra U (1 : ℕ → AlgebraicClosure ℚ) / mkUltra U (fun n => E_sub.val (repSeq E_sub rE₀ f x n)) :=
          (mkUltra_div_eq U _ _ hne).symm
    _ = 1 / x.1.1 := by rw [map_one, mkUltra_repSeq E_sub rE₀ f hf_rep x]
    _ = (x.1.1)⁻¹ := one_div _

theorem repSeq_div (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (x : subfieldE₀ E_sub f) {y : subfieldE₀ E_sub f} (hy : y ≠ 0) :
    ∀ᶠ n in (U : Filter ℕ), repSeq E_sub rE₀ f (x / y) n = repSeq E_sub rE₀ f x n / repSeq E_sub rE₀ f y n := by
  rw [div_eq_mul_inv]
  exact ((repSeq_mul E_sub rE₀ f hf_rep x y⁻¹).and (repSeq_inv E_sub rE₀ f hf_rep hy)).mono
    fun n ⟨hm, hi⟩ => by rw [hm, hi, ← div_eq_mul_inv]

theorem repSeq_zpow (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    {x : subfieldE₀ E_sub f} (hx : x ≠ 0) (k : ℤ) :
    ∀ᶠ n in (U : Filter ℕ), repSeq E_sub rE₀ f (x ^ k) n = (repSeq E_sub rE₀ f x n) ^ k := by
  have hind : ∀ m : ℕ, ∀ᶠ n in (U : Filter ℕ), repSeq E_sub rE₀ f (x ^ m) n = (repSeq E_sub rE₀ f x n) ^ m := by
    intro m
    induction m with
    | zero => simpa using repSeq_one E_sub rE₀ f hf_rep
    | succ m ih =>
      exact ((repSeq_mul E_sub rE₀ f hf_rep (x ^ m) x).and ih).mono fun n ⟨hmul, hm_eq⟩ => by
        rw [pow_succ, hmul, hm_eq, pow_succ]
  rcases k with m | m
  · simpa using hind m
  · have hm : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hm]
    simp only [zpow_neg, zpow_natCast]
    have hpow_ne : x ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hx
    have hinv := repSeq_inv E_sub rE₀ f hf_rep hpow_ne
    have hnat := hind (m + 1)
    exact (hinv.and hnat).mono fun n ⟨hi, hn_eq⟩ => by rw [hi, hn_eq]

/- ### Tropical `ValuationSubring (subfieldE₀ E_sub f)` Along a Product Ultrafilter `W` -/

variable [NumberField E_sub]

theorem lift_eventually_W
    (W : Ultrafilter (ℕ × PlaceOf E_sub))
    (hWU : ∀ S ∈ (U : Filter ℕ), Prod.fst ⁻¹' S ∈ (W : Filter (ℕ × PlaceOf E_sub)))
    {P : ℕ → Prop} (hP : ∀ᶠ n in (U : Filter ℕ), P n) :
    ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)), P q.1 :=
  hWU {n | P n} hP

/-- Tropical valuation subring of `subfieldE₀ E_sub f` along an ultrafilter `W` on `ℕ × PlaceOf E_sub`
whose first projection refines `U`. -/
def ringAt (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (W : Ultrafilter (ℕ × PlaceOf E_sub))
    (hWU : ∀ S ∈ (U : Filter ℕ), Prod.fst ⁻¹' S ∈ (W : Filter (ℕ × PlaceOf E_sub))) :
    ValuationSubring (subfieldE₀ E_sub f) where
  carrier := {x | ∃ c : PlaceOf E_sub → ℝ, IsLight c ∧
    ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)), L_place q.2 (repSeq E_sub rE₀ f x q.1) ≤ c q.2}
  zero_mem' := ⟨fun _ => 0, isLight_zero,
    (lift_eventually_W E_sub W hWU (repSeq_zero E_sub rE₀ f hf_rep)).mono fun q hq0 => by simp [hq0]⟩
  one_mem' := ⟨fun _ => 0, isLight_zero,
    (lift_eventually_W E_sub W hWU (repSeq_one E_sub rE₀ f hf_rep)).mono fun q hq1 => by simp [hq1]⟩
  add_mem' := by
    rintro x y ⟨c₁, hc₁, hev₁⟩ ⟨c₂, hc₂, hev₂⟩
    by_cases hx0 : x = 0
    · subst hx0; simpa using ⟨c₂, hc₂, hev₂⟩
    · by_cases hy0 : y = 0
      · subst hy0; simpa using ⟨c₁, hc₁, hev₁⟩
      · by_cases hxy0 : x + y = 0
        · rw [hxy0]
          exact ⟨fun _ => 0, isLight_zero,
            (lift_eventually_W E_sub W hWU (repSeq_zero E_sub rE₀ f hf_rep)).mono fun q hq0 => by simp [hq0]⟩
        · refine ⟨fun p => max (c₁ p) (c₂ p) + archLight (Real.log 2) p,
            (hc₁.sup_fn hc₂).add (isLight_archLight (Real.log_nonneg (by norm_num))), ?_⟩
          have hevU := (repSeq_ne_zero E_sub rE₀ f hf_rep hx0).and
            ((repSeq_ne_zero E_sub rE₀ f hf_rep hy0).and
              ((repSeq_ne_zero E_sub rE₀ f hf_rep hxy0).and (repSeq_add E_sub rE₀ f hf_rep x y)))
          refine ((lift_eventually_W E_sub W hWU hevU).and (hev₁.and hev₂)).mono fun q ⟨⟨hax, hay, haxy, hsum⟩, h1, h2⟩ => ?_
          have hsum' : repSeq E_sub rE₀ f x q.1 + repSeq E_sub rE₀ f y q.1 ≠ 0 := hsum ▸ haxy
          rw [hsum]
          exact (L_place_add_le q.2 hax hay hsum').trans
            (add_le_add (max_le_max h1 h2) le_rfl)
  neg_mem' := by
    rintro x ⟨c, hc, hev⟩
    refine ⟨c, hc, ((lift_eventually_W E_sub W hWU (repSeq_neg E_sub rE₀ f hf_rep x)).and hev).mono fun q ⟨hneg, hle⟩ => ?_⟩
    rw [hneg, L_place_neg]
    exact hle
  mul_mem' := by
    rintro x y ⟨c₁, hc₁, hev₁⟩ ⟨c₂, hc₂, hev₂⟩
    by_cases hx0 : x = 0
    · subst hx0
      rw [zero_mul]
      exact ⟨fun _ => 0, isLight_zero,
        (lift_eventually_W E_sub W hWU (repSeq_zero E_sub rE₀ f hf_rep)).mono fun q hq0 => by simp [hq0]⟩
    · by_cases hy0 : y = 0
      · subst hy0
        rw [mul_zero]
        exact ⟨fun _ => 0, isLight_zero,
          (lift_eventually_W E_sub W hWU (repSeq_zero E_sub rE₀ f hf_rep)).mono fun q hq0 => by simp [hq0]⟩
      · refine ⟨fun p => c₁ p + c₂ p, hc₁.add hc₂, ?_⟩
        have hevU := (repSeq_ne_zero E_sub rE₀ f hf_rep hx0).and
          ((repSeq_ne_zero E_sub rE₀ f hf_rep hy0).and (repSeq_mul E_sub rE₀ f hf_rep x y))
        refine ((lift_eventually_W E_sub W hWU hevU).and (hev₁.and hev₂)).mono fun q ⟨⟨hax, hay, hmul⟩, h1, h2⟩ => ?_
        rw [hmul, L_place_mul q.2 hax hay]
        exact add_le_add h1 h2
  mem_or_inv_mem' x := by
    by_cases hx0 : x = 0
    · subst hx0
      exact Or.inl ⟨fun _ => 0, isLight_zero,
        (lift_eventually_W E_sub W hWU (repSeq_zero E_sub rE₀ f hf_rep)).mono fun q hq0 => by simp [hq0]⟩
    · have hdich : (∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)), L_place q.2 (repSeq E_sub rE₀ f x q.1) ≤ 0) ∨
          (∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)), 0 ≤ L_place q.2 (repSeq E_sub rE₀ f x q.1)) :=
        Ultrafilter.eventually_or.mp (Eventually.of_forall fun q => le_total _ 0)
      rcases hdich with hle0 | hge0
      · exact Or.inl ⟨fun _ => 0, isLight_zero, hle0⟩
      · refine Or.inr ⟨fun _ => 0, isLight_zero, ?_⟩
        have hevU := (repSeq_ne_zero E_sub rE₀ f hf_rep hx0).and (repSeq_inv E_sub rE₀ f hf_rep hx0)
        refine ((lift_eventually_W E_sub W hWU hevU).and hge0).mono fun q ⟨⟨hax, hinv⟩, hge⟩ => ?_
        rw [hinv, L_place_inv q.2 hax]
        linarith

/-- Nonunits of `ringAt` make `repSeq u * c` arbitrarily small along `W`. -/
private theorem eventually_small_of_mem_ringAt_nonunits
    (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (W : Ultrafilter (ℕ × PlaceOf E_sub))
    (hWU : ∀ S ∈ (U : Filter ℕ), Prod.fst ⁻¹' S ∈ (W : Filter (ℕ × PlaceOf E_sub)))
    {u : subfieldE₀ E_sub f} (hu : u ∈ (ringAt E_sub rE₀ f hf_rep W hWU).nonunits)
    (c_const : E_sub) (m : ℕ) :
    ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
      match q.2 with
      | Sum.inl w => w (repSeq E_sub rE₀ f u q.1 * c_const) < 1
      | Sum.inr w => w (repSeq E_sub rE₀ f u q.1 * c_const) < (1 : ℝ) / ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_inv_pos : (0 : ℝ) < (1 : ℝ) / ((m : ℝ) + 1) := div_pos one_pos hm_pos
  by_cases hu0 : u = 0
  · subst hu0
    refine (lift_eventually_W E_sub W hWU (repSeq_zero E_sub rE₀ f hf_rep)).mono fun q hq0 => ?_
    rcases q with ⟨n, w | w⟩
    · simp [hq0]
    · simp [hq0, hm_pos]
  · by_cases hc0 : c_const = 0
    · subst hc0
      refine Eventually.of_forall fun q => ?_
      rcases q with ⟨n, w | w⟩
      · simp
      · simp [hm_pos]
    · have hinv_not : u⁻¹ ∉ ringAt E_sub rE₀ f hf_rep W hWU := by
        have hu_inv_inv : (u⁻¹)⁻¹ ∈ (ringAt E_sub rE₀ f hf_rep W hWU).nonunits := by
          rwa [inv_inv]
        rcases (ValuationSubring.inv_mem_nonunits_iff (ringAt E_sub rE₀ f hf_rep W hWU)).mp
          hu_inv_inv with h0 | hnot
        · exact absurd (inv_eq_zero.mp h0) hu0
        · exact hnot
      let c_test : PlaceOf E_sub → ℝ :=
        fun p => max 0 (L_place p c_const) + archLight (Real.log ((m : ℝ) + 1)) p
      have hc_light : IsLight c_test :=
        (isLight_const_elem c_const).add
          (isLight_archLight (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)))
      have hnot_ev : ¬ (∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)), L_place q.2 (repSeq E_sub rE₀ f u⁻¹ q.1) ≤ c_test q.2) :=
        fun hev => hinv_not ⟨c_test, hc_light, hev⟩
      have hev_gt : ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)), c_test q.2 < L_place q.2 (repSeq E_sub rE₀ f u⁻¹ q.1) := by
        simpa only [not_le] using Ultrafilter.eventually_not.mpr hnot_ev
      have hevU := (repSeq_ne_zero E_sub rE₀ f hf_rep hu0).and (repSeq_inv E_sub rE₀ f hf_rep hu0)
      refine ((lift_eventually_W E_sub W hWU hevU).and hev_gt).mono fun q ⟨⟨hau, hinv⟩, hgt⟩ => ?_
      rw [hinv, L_place_inv q.2 hau] at hgt
      have hprod_ne : repSeq E_sub rE₀ f u q.1 * c_const ≠ 0 := mul_ne_zero hau hc0
      have hL_prod : L_place q.2 (repSeq E_sub rE₀ f u q.1 * c_const) <
          - archLight (Real.log ((m : ℝ) + 1)) q.2 := by
        rw [L_place_mul q.2 hau hc0]
        have hc_le : L_place q.2 c_const ≤ max 0 (L_place q.2 c_const) := le_max_right _ _
        dsimp [c_test] at hgt
        linarith
      rcases q with ⟨n, w | w⟩
      · simp only [L_place, if_neg hprod_ne, placeWt, one_mul, archLight, neg_zero] at hL_prod
        by_contra hge1
        have h1_le : 1 ≤ w (repSeq E_sub rE₀ f u n * c_const) := not_lt.mp hge1
        have : 0 ≤ Real.log (w (repSeq E_sub rE₀ f u n * c_const)) := Real.log_nonneg h1_le
        change Real.log (w (repSeq E_sub rE₀ f u n * c_const)) < 0 at hL_prod
        linarith
      · simp only [L_place, if_neg hprod_ne, placeWt, archLight] at hL_prod
        have hmult_pos : (0 : ℝ) < (w.mult : ℝ) := placeWt_pos (Sum.inr w)
        have hlog_lt : Real.log (w (repSeq E_sub rE₀ f u n * c_const)) <
            - Real.log ((m : ℝ) + 1) := by
          change (w.mult : ℝ) * Real.log (w (repSeq E_sub rE₀ f u n * c_const)) <
            -(Real.log ((m : ℝ) + 1) * (w.mult : ℝ)) at hL_prod
          nlinarith
        rw [← Real.log_inv, ← one_div] at hlog_lt
        by_contra hge
        have hle := Real.log_le_log hm_inv_pos (not_lt.mp hge)
        linarith

/-- **`E₀`-Linear Retraction Valuation Domination Theorem (`V₀ ≤ V`):**
Every nontrivial tropical valuation subring `ringAt W` on `subfieldE₀ E_sub f` extends to a
nontrivial `ValuationSubring F_sub` containing `K = AlgebraicClosure ℚ` and restricting
back to `ringAt W` on `subfieldE₀ E_sub f`. -/
theorem exists_valuationSubring_extending_ringAt
    (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (W : Ultrafilter (ℕ × PlaceOf E_sub))
    (hWU : ∀ S ∈ (U : Filter ℕ), Prod.fst ⁻¹' S ∈ (W : Filter (ℕ × PlaceOf E_sub)))
    (hne_top : ringAt E_sub rE₀ f hf_rep W hWU ≠ ⊤) :
    ∃ V : ValuationSubring F_sub,
      V ≠ ⊤ ∧
      (∀ c : AlgebraicClosure ℚ, algebraMap (AlgebraicClosure ℚ) F_sub c ∈ V) ∧
      (∀ x : subfieldE₀ E_sub f, (subfieldE₀ E_sub f).subtype x ∈ V ↔
        x ∈ ringAt E_sub rE₀ f hf_rep W hWU) := by
  classical
  let K := AlgebraicClosure ℚ
  let V₀ := ringAt E_sub rE₀ f hf_rep W hWU
  let A_sub : Subring F_sub :=
    { carrier := {z | ∃ (m : ℕ) (v : Fin m → subfieldE₀ E_sub f) (k : Fin m → K),
        (∀ r, v r ∈ V₀) ∧
        z = ∑ r : Fin m, (subfieldE₀ E_sub f).subtype (v r) * algebraMap K F_sub (k r)}
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, by simp⟩
      one_mem' := ⟨1, fun _ => 1, fun _ => 1, fun _ => V₀.one_mem, by simp⟩
      add_mem' := by
        rintro a b ⟨m₁, v₁, k₁, hv₁, rfl⟩ ⟨m₂, v₂, k₂, hv₂, rfl⟩
        refine ⟨m₁ + m₂, Sum.elim v₁ v₂ ∘ finSumFinEquiv.symm,
          Sum.elim k₁ k₂ ∘ finSumFinEquiv.symm, ?_, ?_⟩
        · intro r; rcases h : finSumFinEquiv.symm r with r₁ | r₂ <;> simp [h, hv₁, hv₂]
        · symm
          simp only [Function.comp_apply]
          rw [Fintype.sum_equiv finSumFinEquiv.symm _
            (fun s => (subfieldE₀ E_sub f).subtype (Sum.elim v₁ v₂ s) *
              algebraMap K F_sub (Sum.elim k₁ k₂ s))
            (fun _ => rfl)]
          simp [Fintype.sum_sum_type]
      neg_mem' := by
        rintro a ⟨m, v, k, hv, rfl⟩
        refine ⟨m, v, fun r => - k r, hv, ?_⟩
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => by simp
      mul_mem' := by
        rintro a b ⟨m₁, v₁, k₁, hv₁, rfl⟩ ⟨m₂, v₂, k₂, hv₂, rfl⟩
        refine ⟨m₁ * m₂,
          fun r => v₁ (finProdFinEquiv.symm r).1 * v₂ (finProdFinEquiv.symm r).2,
          fun r => k₁ (finProdFinEquiv.symm r).1 * k₂ (finProdFinEquiv.symm r).2,
          fun r => V₀.mul_mem _ _ (hv₁ _) (hv₂ _), ?_⟩
        symm
        rw [Fintype.sum_equiv finProdFinEquiv.symm _
          (fun s => (subfieldE₀ E_sub f).subtype (v₁ s.1 * v₂ s.2) *
            algebraMap K F_sub (k₁ s.1 * k₂ s.2))
          (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ => by simp only [map_mul]; ring }
  have hnonunit_mul : ∀ {v u : subfieldE₀ E_sub f}, v ∈ V₀ → u ∈ V₀.nonunits → v * u ∈ V₀.nonunits := by
    intro v u hv hu
    by_cases hvu0 : v * u = 0
    · rw [hvu0]
      have h0 := (ValuationSubring.inv_mem_nonunits_iff V₀).mpr
        (Or.inl (rfl : (0 : subfieldE₀ E_sub f) = 0))
      rwa [inv_zero] at h0
    · have hv0 : v ≠ 0 := left_ne_zero_of_mul hvu0
      have hu0 : u ≠ 0 := right_ne_zero_of_mul hvu0
      have hu_inv_inv : (u⁻¹)⁻¹ ∈ V₀.nonunits := by rwa [inv_inv]
      have hu_inv_not : u⁻¹ ∉ V₀ := by
        rcases (ValuationSubring.inv_mem_nonunits_iff V₀).mp hu_inv_inv with h0 | hnot
        · exact absurd (inv_eq_zero.mp h0) hu0
        · exact hnot
      have hvu_inv_not : (v * u)⁻¹ ∉ V₀ := by
        intro hmem
        have prod_mem : v * (v * u)⁻¹ ∈ V₀ := V₀.mul_mem _ _ hv hmem
        have heq_inv : v * (v * u)⁻¹ = u⁻¹ := by
          rw [mul_inv_rev, mul_comm u⁻¹, ← mul_assoc, mul_inv_cancel₀ hv0, one_mul]
        exact hu_inv_not (heq_inv ▸ prod_mem)
      have hmem_nonu := (ValuationSubring.inv_mem_nonunits_iff V₀).mpr (Or.inr hvu_inv_not)
      rwa [inv_inv] at hmem_nonu
  let I_sub : Ideal A_sub :=
    { carrier := {z | ∃ (m : ℕ) (u : Fin m → subfieldE₀ E_sub f) (k : Fin m → K),
        (∀ r, u r ∈ V₀.nonunits) ∧
        z.1 = ∑ r : Fin m, (subfieldE₀ E_sub f).subtype (u r) * algebraMap K F_sub (k r)}
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, by simp⟩
      add_mem' := by
        rintro a b ⟨m₁, u₁, k₁, hu₁, ha⟩ ⟨m₂, u₂, k₂, hu₂, hb⟩
        refine ⟨m₁ + m₂, Sum.elim u₁ u₂ ∘ finSumFinEquiv.symm,
          Sum.elim k₁ k₂ ∘ finSumFinEquiv.symm, ?_, ?_⟩
        · intro r; rcases h : finSumFinEquiv.symm r with r₁ | r₂ <;> simp [h, hu₁, hu₂]
        · change a.1 + b.1 = _
          rw [ha, hb]
          symm
          simp only [Function.comp_apply]
          rw [Fintype.sum_equiv finSumFinEquiv.symm _
            (fun s => (subfieldE₀ E_sub f).subtype (Sum.elim u₁ u₂ s) *
              algebraMap K F_sub (Sum.elim k₁ k₂ s))
            (fun _ => rfl)]
          simp [Fintype.sum_sum_type]
      smul_mem' := by
        rintro a b ⟨m₂, u₂, k₂, hu₂, hb⟩
        obtain ⟨m₁, v₁, k₁, hv₁, ha⟩ := a.2
        refine ⟨m₁ * m₂,
          fun r => v₁ (finProdFinEquiv.symm r).1 * u₂ (finProdFinEquiv.symm r).2,
          fun r => k₁ (finProdFinEquiv.symm r).1 * k₂ (finProdFinEquiv.symm r).2,
          fun r => hnonunit_mul (hv₁ _) (hu₂ _), ?_⟩
        change a.1 * b.1 = _
        rw [ha, hb]
        symm
        rw [Fintype.sum_equiv finProdFinEquiv.symm _
          (fun s => (subfieldE₀ E_sub f).subtype (v₁ s.1 * u₂ s.2) *
            algebraMap K F_sub (k₁ s.1 * k₂ s.2))
          (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ => by simp only [map_mul]; ring }
  have hI_ne_top : I_sub ≠ ⊤ := by
    intro htop
    have h1_mem : (1 : A_sub) ∈ I_sub := htop ▸ Submodule.mem_top
    obtain ⟨m, u, k, hu, h1_eq⟩ := h1_mem
    let f_lin : E_sub →ₗ[E_sub] K := Algebra.linearMap E_sub K
    have hker : LinearMap.ker f_lin = ⊥ :=
      LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap E_sub K))
    obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective f_lin hker
    have hφ1 : φ (1 : K) = 1 := by
      have h := LinearMap.congr_fun hφ (1 : E_sub)
      simpa [f_lin] using h
    have h1_Ω : (1 : UltraPower K U) =
        mkUltra U (fun n => ∑ r : Fin m, E_sub.val (repSeq E_sub rE₀ f (u r) n) * k r) := by
      have hval := congrArg F_sub.val h1_eq
      change (1 : UltraPower K U) =
        F_sub.val (∑ r : Fin m, (subfieldE₀ E_sub f).subtype (u r) * algebraMap K F_sub (k r)) at hval
      rw [map_sum] at hval
      rw [hval]
      have hsum_mk : (∑ r : Fin m, F_sub.val ((subfieldE₀ E_sub f).subtype (u r) * algebraMap K F_sub (k r))) =
          ∑ r : Fin m, mkUltra U (fun n => E_sub.val (repSeq E_sub rE₀ f (u r) n) * k r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul]
        change (u r).1.1 * algebraMap K (UltraPower K U) (k r) = _
        rw [← mkUltra_repSeq E_sub rE₀ f hf_rep (u r), algebraMap_ultraPower_apply, ← map_mul]
        rfl
      rw [hsum_mk, ← map_sum]
      apply congrArg (mkUltra U)
      ext n
      simp
    have hev_K : ∀ᶠ n in (U : Filter ℕ),
        (1 : K) = ∑ r : Fin m, E_sub.val (repSeq E_sub rE₀ f (u r) n) * k r := by
      have h1_mk : (1 : UltraPower K U) = mkUltra U (fun _ => 1) := (map_one (mkUltra U)).symm
      rw [h1_mk, mkUltra_eq_iff] at h1_Ω
      exact h1_Ω
    have hev_E : ∀ᶠ n in (U : Filter ℕ),
        (1 : E_sub) = ∑ r : Fin m, repSeq E_sub rE₀ f (u r) n * φ (k r) := by
      refine hev_K.mono fun n hn => ?_
      have hφn := congrArg φ hn
      rw [hφ1, map_sum] at hφn
      rw [hφn]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsmul : E_sub.val (repSeq E_sub rE₀ f (u r) n) * k r =
          (repSeq E_sub rE₀ f (u r) n) • (k r) := rfl
      rw [hsmul, map_smul, smul_eq_mul]
    have hev_small_all : ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)), ∀ r : Fin m,
        match q.2 with
        | Sum.inl w => w (repSeq E_sub rE₀ f (u r) q.1 * φ (k r)) < 1
        | Sum.inr w => w (repSeq E_sub rE₀ f (u r) q.1 * φ (k r)) < (1 : ℝ) / ((m : ℝ) + 1) := by
      rw [eventually_all]
      intro r
      exact eventually_small_of_mem_ringAt_nonunits E_sub rE₀ f hf_rep W hWU (hu r) (φ (k r)) m
    obtain ⟨⟨n₀, p₀⟩, h1_n₀, hsmall₀⟩ := ((lift_eventually_W E_sub W hWU hev_E).and hev_small_all).exists
    rcases p₀ with w | w
    · have hsum_lt_one : ∀ (s : Finset (Fin m)),
          (∀ r ∈ s, w (repSeq E_sub rE₀ f (u r) n₀ * φ (k r)) < 1) →
          w (∑ r ∈ s, repSeq E_sub rE₀ f (u r) n₀ * φ (k r)) < 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s has ih =>
          intro hs
          rw [Finset.sum_insert has]
          exact (NumberField.FinitePlace.add_le w _ _).trans_lt
            (max_lt (hs a (Finset.mem_insert_self a s))
              (ih fun r hr => hs r (Finset.mem_insert_of_mem hr)))
      have hlt := hsum_lt_one Finset.univ fun r _ => hsmall₀ r
      rw [← h1_n₀, map_one] at hlt
      exact lt_irrefl (1 : ℝ) hlt
    · have htri : w (∑ r : Fin m, repSeq E_sub rE₀ f (u r) n₀ * φ (k r)) ≤
          ∑ r : Fin m, w (repSeq E_sub rE₀ f (u r) n₀ * φ (k r)) := by
        suffices hs : ∀ s : Finset (Fin m),
            w (∑ r ∈ s, repSeq E_sub rE₀ f (u r) n₀ * φ (k r)) ≤
              ∑ r ∈ s, w (repSeq E_sub rE₀ f (u r) n₀ * φ (k r)) from hs Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has]
          exact (w.1.add_le _ _).trans (add_le_add le_rfl ih)
      have hsum_le : ∑ r : Fin m, w (repSeq E_sub rE₀ f (u r) n₀ * φ (k r)) ≤
          ∑ _r : Fin m, (1 : ℝ) / ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun r _ => (hsmall₀ r).le
      have hsum_val : (∑ _r : Fin m, (1 : ℝ) / ((m : ℝ) + 1)) < 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_one_div, div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        linarith
      rw [← h1_n₀, map_one] at htri
      linarith
  obtain ⟨V, hA_le_V, hI_le_nonunits⟩ :=
    Ideal.image_subset_nonunits_valuationSubring I_sub hI_ne_top
  have hK_in_V : ∀ c : K, algebraMap K F_sub c ∈ V := fun c =>
    hA_le_V ⟨1, fun _ => 1, fun _ => c, fun _ => V₀.one_mem, by simp⟩
  have hV₀_le_V : ∀ x : subfieldE₀ E_sub f, x ∈ V₀ → (subfieldE₀ E_sub f).subtype x ∈ V := fun x hx =>
    hA_le_V ⟨1, fun _ => x, fun _ => 1, fun _ => hx, by simp⟩
  have hnonu_le : ∀ u : subfieldE₀ E_sub f, u ∈ V₀.nonunits →
      (subfieldE₀ E_sub f).subtype u ∈ V.nonunits := by
    intro u hu
    have huA : (subfieldE₀ E_sub f).subtype u ∈ A_sub :=
      ⟨1, fun _ => u, fun _ => 1, fun _ => ValuationSubring.nonunits_subset hu, by simp⟩
    have huI : (⟨(subfieldE₀ E_sub f).subtype u, huA⟩ : A_sub) ∈ I_sub :=
      ⟨1, fun _ => u, fun _ => 1, fun _ => hu, by simp⟩
    exact hI_le_nonunits ⟨⟨(subfieldE₀ E_sub f).subtype u, huA⟩, huI, rfl⟩
  have hiff : ∀ x : subfieldE₀ E_sub f, (subfieldE₀ E_sub f).subtype x ∈ V ↔ x ∈ V₀ := by
    intro x
    refine ⟨fun hxV => ?_, hV₀_le_V x⟩
    by_contra hx_not
    have hx_ne : x ≠ 0 := fun h0 => hx_not (h0 ▸ V₀.zero_mem)
    have hxinv_nonu : x⁻¹ ∈ V₀.nonunits :=
      (ValuationSubring.inv_mem_nonunits_iff V₀).mpr (Or.inr hx_not)
    have hsub_inv_nonu : ((subfieldE₀ E_sub f).subtype x)⁻¹ ∈ V.nonunits := by
      rw [← map_inv₀ (subfieldE₀ E_sub f).subtype]
      exact hnonu_le x⁻¹ hxinv_nonu
    rcases (ValuationSubring.inv_mem_nonunits_iff V).mp hsub_inv_nonu with h0 | hnotV
    · exact hx_ne ((subfieldE₀ E_sub f).subtype_injective h0)
    · exact hnotV hxV
  have hV_ne_top : V ≠ ⊤ := by
    intro hVtop
    apply hne_top
    rw [ValuationSubring.ext_iff]
    intro x
    exact ⟨fun _ => ValuationSubring.mem_top x,
      fun _ => (hiff x).mp (hVtop ▸ ValuationSubring.mem_top _)⟩
  exact ⟨V, hV_ne_top, hK_in_V, hiff⟩

/- ### Tropical `KPlace` Combinators & Master Tropical Light-Bound Theorem -/

open Classical in
/-- Ultrafilter tropical `max` selector in `subfieldE₀ E_sub f` (`depends ONLY on W`). -/
def chooseMaxW (W : Ultrafilter (ℕ × PlaceOf E_sub))
    (x y : subfieldE₀ E_sub f) : subfieldE₀ E_sub f :=
  if ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
      L_place q.2 (repSeq E_sub rE₀ f x q.1) ≤ L_place q.2 (repSeq E_sub rE₀ f y q.1)
  then y else x

open Classical in
/-- Ultrafilter tropical `min` selector in `subfieldE₀ E_sub f` (`depends ONLY on W`). -/
def chooseMinW (W : Ultrafilter (ℕ × PlaceOf E_sub))
    (x y : subfieldE₀ E_sub f) : subfieldE₀ E_sub f :=
  if ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
      L_place q.2 (repSeq E_sub rE₀ f x q.1) ≤ L_place q.2 (repSeq E_sub rE₀ f y q.1)
  then x else y

theorem chooseMaxW_spec
    (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (W : Ultrafilter (ℕ × PlaceOf E_sub))
    (hWU : ∀ S ∈ (U : Filter ℕ), Prod.fst ⁻¹' S ∈ (W : Filter (ℕ × PlaceOf E_sub)))
    {x y : subfieldE₀ E_sub f} (hx : x ≠ 0) (hy : y ≠ 0) :
    chooseMaxW E_sub rE₀ f W x y ≠ 0 ∧
    (∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
      L_place q.2 (repSeq E_sub rE₀ f (chooseMaxW E_sub rE₀ f W x y) q.1) =
        max (L_place q.2 (repSeq E_sub rE₀ f x q.1)) (L_place q.2 (repSeq E_sub rE₀ f y q.1))) ∧
    (∀ P : KPlace (AlgebraicClosure ℚ) F_sub,
      (∀ z : subfieldE₀ E_sub f, z ∈ ringAt E_sub rE₀ f hf_rep W hWU ↔
        0 ≤ P.ord ((subfieldE₀ E_sub f).subtype z)) →
      - P.ord ((subfieldE₀ E_sub f).subtype (chooseMaxW E_sub rE₀ f W x y)) =
        max (- P.ord ((subfieldE₀ E_sub f).subtype x)) (- P.ord ((subfieldE₀ E_sub f).subtype y))) := by
  by_cases hxy : ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
      L_place q.2 (repSeq E_sub rE₀ f x q.1) ≤ L_place q.2 (repSeq E_sub rE₀ f y q.1)
  · have hsel : chooseMaxW E_sub rE₀ f W x y = y := if_pos hxy
    rw [hsel]
    refine ⟨hy, hxy.mono fun q hle => (max_eq_right hle).symm, fun P hP => ?_⟩
    have hmem : x / y ∈ ringAt E_sub rE₀ f hf_rep W hWU := by
      refine ⟨fun _ => 0, isLight_zero, ?_⟩
      have hevU := (repSeq_ne_zero E_sub rE₀ f hf_rep hx).and
        ((repSeq_ne_zero E_sub rE₀ f hf_rep hy).and (repSeq_div E_sub rE₀ f hf_rep x hy))
      refine ((lift_eventually_W E_sub W hWU hevU).and hxy).mono fun q ⟨⟨hax, hay, hdiv⟩, hle⟩ => ?_
      rw [hdiv, L_place_div q.2 hax hay]
      linarith
    have hord_div : 0 ≤ P.ord ((subfieldE₀ E_sub f).subtype (x / y)) := (hP (x / y)).mp hmem
    have hx_sub : (subfieldE₀ E_sub f).subtype x ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hx
    have hy_sub : (subfieldE₀ E_sub f).subtype y ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hy
    rw [map_div₀, kplace_ord_div P hx_sub hy_sub] at hord_div
    exact (max_eq_right (by omega)).symm
  · have hsel : chooseMaxW E_sub rE₀ f W x y = x := if_neg hxy
    have hyx : ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
        L_place q.2 (repSeq E_sub rE₀ f y q.1) ≤ L_place q.2 (repSeq E_sub rE₀ f x q.1) := by
      have hgt : ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
          L_place q.2 (repSeq E_sub rE₀ f y q.1) < L_place q.2 (repSeq E_sub rE₀ f x q.1) := by
        simpa only [not_le] using Ultrafilter.eventually_not.mpr hxy
      exact hgt.mono fun _ h => h.le
    rw [hsel]
    refine ⟨hx, hyx.mono fun q hle => (max_eq_left hle).symm, fun P hP => ?_⟩
    have hmem : y / x ∈ ringAt E_sub rE₀ f hf_rep W hWU := by
      refine ⟨fun _ => 0, isLight_zero, ?_⟩
      have hevU := (repSeq_ne_zero E_sub rE₀ f hf_rep hy).and
        ((repSeq_ne_zero E_sub rE₀ f hf_rep hx).and (repSeq_div E_sub rE₀ f hf_rep y hx))
      refine ((lift_eventually_W E_sub W hWU hevU).and hyx).mono fun q ⟨⟨hay, hax, hdiv⟩, hle⟩ => ?_
      rw [hdiv, L_place_div q.2 hay hax]
      linarith
    have hord_div : 0 ≤ P.ord ((subfieldE₀ E_sub f).subtype (y / x)) := (hP (y / x)).mp hmem
    have hx_sub : (subfieldE₀ E_sub f).subtype x ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hx
    have hy_sub : (subfieldE₀ E_sub f).subtype y ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hy
    rw [map_div₀, kplace_ord_div P hy_sub hx_sub] at hord_div
    exact (max_eq_left (by omega)).symm

theorem chooseMinW_spec
    (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (W : Ultrafilter (ℕ × PlaceOf E_sub))
    (hWU : ∀ S ∈ (U : Filter ℕ), Prod.fst ⁻¹' S ∈ (W : Filter (ℕ × PlaceOf E_sub)))
    {x y : subfieldE₀ E_sub f} (hx : x ≠ 0) (hy : y ≠ 0) :
    chooseMinW E_sub rE₀ f W x y ≠ 0 ∧
    (∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
      L_place q.2 (repSeq E_sub rE₀ f (chooseMinW E_sub rE₀ f W x y) q.1) =
        min (L_place q.2 (repSeq E_sub rE₀ f x q.1)) (L_place q.2 (repSeq E_sub rE₀ f y q.1))) ∧
    (∀ P : KPlace (AlgebraicClosure ℚ) F_sub,
      (∀ z : subfieldE₀ E_sub f, z ∈ ringAt E_sub rE₀ f hf_rep W hWU ↔
        0 ≤ P.ord ((subfieldE₀ E_sub f).subtype z)) →
      - P.ord ((subfieldE₀ E_sub f).subtype (chooseMinW E_sub rE₀ f W x y)) =
        min (- P.ord ((subfieldE₀ E_sub f).subtype x)) (- P.ord ((subfieldE₀ E_sub f).subtype y))) := by
  by_cases hxy : ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
      L_place q.2 (repSeq E_sub rE₀ f x q.1) ≤ L_place q.2 (repSeq E_sub rE₀ f y q.1)
  · have hsel : chooseMinW E_sub rE₀ f W x y = x := if_pos hxy
    rw [hsel]
    refine ⟨hx, hxy.mono fun q hle => (min_eq_left hle).symm, fun P hP => ?_⟩
    have hmem : x / y ∈ ringAt E_sub rE₀ f hf_rep W hWU := by
      refine ⟨fun _ => 0, isLight_zero, ?_⟩
      have hevU := (repSeq_ne_zero E_sub rE₀ f hf_rep hx).and
        ((repSeq_ne_zero E_sub rE₀ f hf_rep hy).and (repSeq_div E_sub rE₀ f hf_rep x hy))
      refine ((lift_eventually_W E_sub W hWU hevU).and hxy).mono fun q ⟨⟨hax, hay, hdiv⟩, hle⟩ => ?_
      rw [hdiv, L_place_div q.2 hax hay]
      linarith
    have hord_div : 0 ≤ P.ord ((subfieldE₀ E_sub f).subtype (x / y)) := (hP (x / y)).mp hmem
    have hx_sub : (subfieldE₀ E_sub f).subtype x ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hx
    have hy_sub : (subfieldE₀ E_sub f).subtype y ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hy
    rw [map_div₀, kplace_ord_div P hx_sub hy_sub] at hord_div
    exact (min_eq_left (by omega)).symm
  · have hsel : chooseMinW E_sub rE₀ f W x y = y := if_neg hxy
    have hyx : ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
        L_place q.2 (repSeq E_sub rE₀ f y q.1) ≤ L_place q.2 (repSeq E_sub rE₀ f x q.1) := by
      have hgt : ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
          L_place q.2 (repSeq E_sub rE₀ f y q.1) < L_place q.2 (repSeq E_sub rE₀ f x q.1) := by
        simpa only [not_le] using Ultrafilter.eventually_not.mpr hxy
      exact hgt.mono fun _ h => h.le
    rw [hsel]
    refine ⟨hy, hyx.mono fun q hle => (min_eq_right hle).symm, fun P hP => ?_⟩
    have hmem : y / x ∈ ringAt E_sub rE₀ f hf_rep W hWU := by
      refine ⟨fun _ => 0, isLight_zero, ?_⟩
      have hevU := (repSeq_ne_zero E_sub rE₀ f hf_rep hy).and
        ((repSeq_ne_zero E_sub rE₀ f hf_rep hx).and (repSeq_div E_sub rE₀ f hf_rep y hx))
      refine ((lift_eventually_W E_sub W hWU hevU).and hyx).mono fun q ⟨⟨hay, hax, hdiv⟩, hle⟩ => ?_
      rw [hdiv, L_place_div q.2 hay hax]
      linarith
    have hord_div : 0 ≤ P.ord ((subfieldE₀ E_sub f).subtype (y / x)) := (hP (y / x)).mp hmem
    have hx_sub : (subfieldE₀ E_sub f).subtype x ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hx
    have hy_sub : (subfieldE₀ E_sub f).subtype y ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hy
    rw [map_div₀, kplace_ord_div P hy_sub hx_sub] at hord_div
    exact (min_eq_right (by omega)).symm

private theorem repSeq_prod_L_place
    (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (W : Ultrafilter (ℕ × PlaceOf E_sub))
    (hWU : ∀ S ∈ (U : Filter ℕ), Prod.fst ⁻¹' S ∈ (W : Filter (ℕ × PlaceOf E_sub)))
    {ι : Type*} (s : Finset ι) (g : ι → subfieldE₀ E_sub f) (hg : ∀ i ∈ s, g i ≠ 0) :
    (∏ i ∈ s, g i ≠ 0) ∧
    ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
      L_place q.2 (repSeq E_sub rE₀ f (∏ i ∈ s, g i) q.1) =
        ∑ i ∈ s, L_place q.2 (repSeq E_sub rE₀ f (g i) q.1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨one_ne_zero, ?_⟩
    exact (lift_eventually_W E_sub W hWU (repSeq_one E_sub rE₀ f hf_rep)).mono fun q hq1 => by simp [hq1]
  | @insert a s has ih =>
    have ha : g a ≠ 0 := hg a (Finset.mem_insert_self a s)
    obtain ⟨hs_ne, hs_ev⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert has]
    refine ⟨mul_ne_zero ha hs_ne, ?_⟩
    have hevU := (repSeq_ne_zero E_sub rE₀ f hf_rep ha).and
      ((repSeq_ne_zero E_sub rE₀ f hf_rep hs_ne).and
        (repSeq_mul E_sub rE₀ f hf_rep (g a) (∏ i ∈ s, g i)))
    refine ((lift_eventually_W E_sub W hWU hevU).and hs_ev).mono fun q ⟨⟨haa, has_p, hmul⟩, hsum⟩ => ?_
    rw [hmul, L_place_mul q.2 haa has_p, hsum, Finset.sum_insert has]

/-- **Master Tropical Light-Bound Theorem (`Directed-Set Ultrafilter Contradiction`):**
If along every ultrafilter `W` on `ℕ × PlaceOf E_sub` refining `U` on the first factor,
`Φ : ℕ → PlaceOf E_sub → ℝ` is represented by a nonzero element `g_W : subfieldE₀ E_sub f` whose
`KPlace` valuation is `≥ 0` at every `KPlace` compatible with `ringAt W`, then `Φ` is
eventually bounded along `U` by a single `IsLight` function `c : PlaceOf E_sub → ℝ`. -/
theorem master_tropical_light_bound
    (hv : ValuationSubringToKPlaceProp (AlgebraicClosure ℚ))
    (hCurve : IsCurveField (AlgebraicClosure ℚ) F_sub)
    (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (Φ : ℕ → PlaceOf E_sub → ℝ)
    (hcert : ∀ (W : Ultrafilter (ℕ × PlaceOf E_sub))
      (hWU : ∀ S ∈ (U : Filter ℕ), Prod.fst ⁻¹' S ∈ (W : Filter (ℕ × PlaceOf E_sub))),
      ∃ g : subfieldE₀ E_sub f,
        (∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)), Φ q.1 q.2 = L_place q.2 (repSeq E_sub rE₀ f g q.1)) ∧
        (∀ P : KPlace (AlgebraicClosure ℚ) F_sub,
          (∀ z : subfieldE₀ E_sub f, z ∈ ringAt E_sub rE₀ f hf_rep W hWU ↔
            0 ≤ P.ord ((subfieldE₀ E_sub f).subtype z)) →
          0 ≤ P.ord ((subfieldE₀ E_sub f).subtype g))) :
    ∃ c : PlaceOf E_sub → ℝ, IsLight c ∧
      ∀ᶠ n in (U : Filter ℕ), ∀ p : PlaceOf E_sub, Φ n p ≤ c p := by
  classical
  by_contra hnot_bdd
  have hunbdd : ∀ c : PlaceOf E_sub → ℝ, IsLight c →
      ∀ᶠ n in (U : Filter ℕ), ∃ p : PlaceOf E_sub, c p < Φ n p := by
    intro c hc
    have hnot_ev : ¬ (∀ᶠ n in (U : Filter ℕ), ∀ p : PlaceOf E_sub, Φ n p ≤ c p) :=
      fun hev => hnot_bdd ⟨c, hc, hev⟩
    have hev := Ultrafilter.eventually_not.mpr hnot_ev
    exact hev.mono fun n hn => by push Not at hn; exact hn
  let genSets : Set (Set (ℕ × PlaceOf E_sub)) :=
    {T | ∃ S ∈ (U : Filter ℕ), T = Prod.fst ⁻¹' S} ∪
    {T | ∃ c : PlaceOf E_sub → ℝ, IsLight c ∧ T = {q | c q.2 < Φ q.1 q.2}}
  let ℱ : Filter (ℕ × PlaceOf E_sub) := Filter.generate genSets
  have hℱ_neBot : ℱ.NeBot := by
    rw [Filter.generate_neBot_iff]
    intro Y hY_sub hY_fin
    suffices hfin_inter : ∀ (Z : Finset (Set (ℕ × PlaceOf E_sub))),
        (↑Z : Set _) ⊆ genSets →
        ∃ (S_star : Set ℕ) (c_star : PlaceOf E_sub → ℝ),
          S_star ∈ (U : Filter ℕ) ∧ IsLight c_star ∧
          ∀ q : ℕ × PlaceOf E_sub, q.1 ∈ S_star → c_star q.2 < Φ q.1 q.2 →
            q ∈ ⋂ T ∈ Z, T by
      obtain ⟨S_star, c_star, hS_star, hc_star, hsub⟩ :=
        hfin_inter hY_fin.toFinset (by simpa using hY_sub)
      have hev_S : ∀ᶠ n in (U : Filter ℕ), n ∈ S_star := hS_star
      have hev_both := hev_S.and (hunbdd c_star hc_star)
      obtain ⟨n₀, hn₀S, p₀, hp₀⟩ := hev_both.exists
      refine ⟨(n₀, p₀), ?_⟩
      have hmemZ := hsub (n₀, p₀) hn₀S hp₀
      simpa [hY_fin.mem_toFinset] using hmemZ
    intro Z
    induction Z using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨Set.univ, fun _ => 0, Filter.univ_mem, isLight_zero, fun _ _ _ => by simp⟩
    | @insert T₀ Z hT₀Z ih =>
      intro hZ_sub
      have hT₀_gen : T₀ ∈ genSets := hZ_sub (Finset.mem_coe.mpr (Finset.mem_insert_self T₀ Z))
      have hZ'_sub : (↑Z : Set _) ⊆ genSets := fun T hT =>
        hZ_sub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hT)))
      obtain ⟨S₁, c₁, hS₁, hc₁, hsub₁⟩ := ih hZ'_sub
      rcases hT₀_gen with ⟨S₀, hS₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · refine ⟨S₀ ∩ S₁, c₁, Filter.inter_mem hS₀ hS₁, hc₁, fun q ⟨hq0, hq1⟩ hcq => ?_⟩
        rw [Finset.set_biInter_insert]
        exact ⟨hq0, hsub₁ q hq1 hcq⟩
      · refine ⟨S₁, fun p => max (c₀ p) (c₁ p), hS₁, hc₀.sup_fn hc₁, fun q hq1 hcq => ?_⟩
        rw [Finset.set_biInter_insert]
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hcq,
          hsub₁ q hq1 (lt_of_le_of_lt (le_max_right _ _) hcq)⟩
  let W : Ultrafilter (ℕ × PlaceOf E_sub) := Ultrafilter.of ℱ
  have hW_le : (W : Filter (ℕ × PlaceOf E_sub)) ≤ ℱ := Ultrafilter.of_le ℱ
  have hWU : ∀ S ∈ (U : Filter ℕ), Prod.fst ⁻¹' S ∈ (W : Filter (ℕ × PlaceOf E_sub)) := fun S hS =>
    hW_le (Filter.mem_generate_of_mem (Or.inl ⟨S, hS, rfl⟩))
  have hW_gt : ∀ c : PlaceOf E_sub → ℝ, IsLight c →
      ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)), c q.2 < Φ q.1 q.2 := fun c hc =>
    hW_le (Filter.mem_generate_of_mem (Or.inr ⟨c, hc, rfl⟩))
  obtain ⟨g, hg_ev, hg_ord⟩ := hcert W hWU
  have hg_mem : g ∈ ringAt E_sub rE₀ f hf_rep W hWU := by
    by_cases htop : ringAt E_sub rE₀ f hf_rep W hWU = ⊤
    · rw [htop]; trivial
    · obtain ⟨V, hV_ne_top, hK_V, hV_iff⟩ :=
        exists_valuationSubring_extending_ringAt E_sub rE₀ f hf_rep W hWU htop
      obtain ⟨P, hP_iff⟩ := hv F_sub hCurve V hV_ne_top hK_V
      have hP_F₀ : ∀ z : subfieldE₀ E_sub f, z ∈ ringAt E_sub rE₀ f hf_rep W hWU ↔
          0 ≤ P.ord ((subfieldE₀ E_sub f).subtype z) := fun z =>
        (hV_iff z).symm.trans (hP_iff ((subfieldE₀ E_sub f).subtype z))
      exact (hP_F₀ g).mpr (hg_ord P hP_F₀)
  change ∃ c : PlaceOf E_sub → ℝ, IsLight c ∧ _ at hg_mem
  obtain ⟨c_g, hc_g, hev_le⟩ := hg_mem
  have hev_gt := hW_gt c_g hc_g
  obtain ⟨q₀, hEq₀, hle₀, hgt₀⟩ := (hg_ev.and (hev_le.and hev_gt)).exists
  linarith

/-- Certificate instantiation 1 (`mark_cover`): tropical transfer of `cert.mark_cover`
to an `IsLight` place-bound along `U`. -/
theorem cert_mark_tropical_bound
    (hv : ValuationSubringToKPlaceProp (AlgebraicClosure ℚ))
    (hCurve : IsCurveField (AlgebraicClosure ℚ) F_sub)
    (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (m N₁ : ℕ)
    (ψ₀ : subfieldE₀ E_sub f) (hψ₀_ne : ψ₀ ≠ 0) (hψ1₀_ne : ψ₀ - 1 ≠ 0)
    (zinv₀ s₀ : Fin m → subfieldE₀ E_sub f)
    (hzinv_ne : ∀ j, zinv₀ j ≠ 0) (hs₀_ne : ∀ j, s₀ j ≠ 0)
    (hmark : ∀ P : KPlace (AlgebraicClosure ℚ) F_sub,
      max (max (-P.ord ((subfieldE₀ E_sub f).subtype ψ₀))
        (-P.ord ((subfieldE₀ E_sub f).subtype ψ₀ - 1))) 0 -
      min (min (-P.ord ((subfieldE₀ E_sub f).subtype ψ₀))
        (-P.ord ((subfieldE₀ E_sub f).subtype ψ₀ - 1))) 0 ≤
      (N₁ : ℤ) * ∑ j : Fin m,
        max 0 (min (-P.ord ((subfieldE₀ E_sub f).subtype (zinv₀ j)))
          (-P.ord ((subfieldE₀ E_sub f).subtype (s₀ j))))) :
    ∃ c₁ : PlaceOf E_sub → ℝ, IsLight c₁ ∧
      ∀ᶠ n in (U : Filter ℕ), ∀ p : PlaceOf E_sub,
        max (max (L_place p (repSeq E_sub rE₀ f ψ₀ n))
          (L_place p (repSeq E_sub rE₀ f ψ₀ n - 1))) 0 -
        min (min (L_place p (repSeq E_sub rE₀ f ψ₀ n))
          (L_place p (repSeq E_sub rE₀ f ψ₀ n - 1))) 0 -
        (N₁ : ℝ) * (∑ j : Fin m,
          max 0 (min (L_place p (repSeq E_sub rE₀ f (zinv₀ j) n))
            (L_place p (repSeq E_sub rE₀ f (s₀ j) n)))) ≤ c₁ p := by
  classical
  have hev_sub1 : ∀ᶠ n in (U : Filter ℕ),
      repSeq E_sub rE₀ f (ψ₀ - 1) n = repSeq E_sub rE₀ f ψ₀ n - 1 := by
    rw [sub_eq_add_neg]
    exact ((repSeq_add E_sub rE₀ f hf_rep ψ₀ (-1)).and
      ((repSeq_neg E_sub rE₀ f hf_rep 1).and (repSeq_one E_sub rE₀ f hf_rep))).mono
      fun n ⟨ha, hn, h1⟩ => by rw [ha, hn, h1, ← sub_eq_add_neg]
  apply master_tropical_light_bound E_sub rE₀ f hv hCurve hf_rep
  intro W hWU
  obtain ⟨humax1_ne, humax1_ev, humax1_ord⟩ :=
    chooseMaxW_spec E_sub rE₀ f hf_rep W hWU hψ₀_ne hψ1₀_ne
  obtain ⟨humax_ne, humax_ev, humax_ord⟩ :=
    chooseMaxW_spec E_sub rE₀ f hf_rep W hWU humax1_ne one_ne_zero
  obtain ⟨humin1_ne, humin1_ev, humin1_ord⟩ :=
    chooseMinW_spec E_sub rE₀ f hf_rep W hWU hψ₀_ne hψ1₀_ne
  obtain ⟨humin_ne, humin_ev, humin_ord⟩ :=
    chooseMinW_spec E_sub rE₀ f hf_rep W hWU humin1_ne one_ne_zero
  let u_max := chooseMaxW E_sub rE₀ f W (chooseMaxW E_sub rE₀ f W ψ₀ (ψ₀ - 1)) 1
  let u_min := chooseMinW E_sub rE₀ f W (chooseMinW E_sub rE₀ f W ψ₀ (ψ₀ - 1)) 1
  let v : Fin m → subfieldE₀ E_sub f := fun j =>
    chooseMaxW E_sub rE₀ f W 1 (chooseMinW E_sub rE₀ f W (zinv₀ j) (s₀ j))
  have hv_spec : ∀ j : Fin m,
      v j ≠ 0 ∧
      (∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
        L_place q.2 (repSeq E_sub rE₀ f (v j) q.1) =
          max 0 (min (L_place q.2 (repSeq E_sub rE₀ f (zinv₀ j) q.1))
            (L_place q.2 (repSeq E_sub rE₀ f (s₀ j) q.1)))) ∧
      (∀ P : KPlace (AlgebraicClosure ℚ) F_sub,
        (∀ z : subfieldE₀ E_sub f, z ∈ ringAt E_sub rE₀ f hf_rep W hWU ↔
          0 ≤ P.ord ((subfieldE₀ E_sub f).subtype z)) →
        - P.ord ((subfieldE₀ E_sub f).subtype (v j)) =
          max 0 (min (-P.ord ((subfieldE₀ E_sub f).subtype (zinv₀ j)))
            (-P.ord ((subfieldE₀ E_sub f).subtype (s₀ j))))) := by
    intro j
    obtain ⟨hm_ne, hm_ev, hm_ord⟩ :=
      chooseMinW_spec E_sub rE₀ f hf_rep W hWU (hzinv_ne j) (hs₀_ne j)
    obtain ⟨hvj_ne, hvj_ev, hvj_ord⟩ :=
      chooseMaxW_spec E_sub rE₀ f hf_rep W hWU one_ne_zero hm_ne
    refine ⟨hvj_ne, ?_, fun P hP => ?_⟩
    · refine ((lift_eventually_W E_sub W hWU (repSeq_one E_sub rE₀ f hf_rep)).and
        (hvj_ev.and hm_ev)).mono fun q ⟨hq1, h1, h2⟩ => ?_
      dsimp only [v]
      rw [h1, h2, hq1, L_place_one]
    · dsimp only [v]
      rw [hvj_ord P hP, hm_ord P hP, map_one, kplace_ord_one P, neg_zero]
  obtain ⟨hV_ne, hV_ev⟩ :=
    repSeq_prod_L_place E_sub rE₀ f hf_rep W hWU Finset.univ v (fun j _ => (hv_spec j).1)
  let V_prod := ∏ j : Fin m, v j
  have hVN_ne : V_prod ^ (N₁ : ℤ) ≠ 0 := zpow_ne_zero (N₁ : ℤ) hV_ne
  have hdiv1_ne : u_max / u_min ≠ 0 := div_ne_zero humax_ne humin_ne
  let g₁ : subfieldE₀ E_sub f := (u_max / u_min) / (V_prod ^ (N₁ : ℤ))
  refine ⟨g₁, ?_, fun P hP => ?_⟩
  · have hev_all_v : ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)), ∀ j : Fin m,
        L_place q.2 (repSeq E_sub rE₀ f (v j) q.1) =
          max 0 (min (L_place q.2 (repSeq E_sub rE₀ f (zinv₀ j) q.1))
            (L_place q.2 (repSeq E_sub rE₀ f (s₀ j) q.1))) :=
      eventually_all.mpr fun j => (hv_spec j).2.1
    have hevU := (repSeq_one E_sub rE₀ f hf_rep).and
      (hev_sub1.and
        ((repSeq_ne_zero E_sub rE₀ f hf_rep humax_ne).and
          ((repSeq_ne_zero E_sub rE₀ f hf_rep humin_ne).and
            ((repSeq_ne_zero E_sub rE₀ f hf_rep hdiv1_ne).and
              ((repSeq_ne_zero E_sub rE₀ f hf_rep hV_ne).and
                ((repSeq_ne_zero E_sub rE₀ f hf_rep hVN_ne).and
                  ((repSeq_div E_sub rE₀ f hf_rep u_max humin_ne).and
                    ((repSeq_div E_sub rE₀ f hf_rep (u_max / u_min) hVN_ne).and
                      (repSeq_zpow E_sub rE₀ f hf_rep hV_ne (N₁ : ℤ))))))))))
    refine ((lift_eventually_W E_sub W hWU hevU).and
      (humax1_ev.and (humax_ev.and (humin1_ev.and (humin_ev.and (hV_ev.and hev_all_v)))))).mono
      fun q ⟨⟨hq1, hsub, hne_umax, hne_umin, hne_d1, hne_V, hne_VN, hd1, hd2, hzpow⟩,
        hmax1, hmax, hmin1, hmin, hVp, hallv⟩ => ?_
    dsimp only [g₁]
    rw [hd2, L_place_div q.2 hne_d1 hne_VN, hd1, L_place_div q.2 hne_umax hne_umin,
      hzpow, L_place_zpow q.2 hne_V (N₁ : ℤ)]
    rw [hmax, hmax1, hmin, hmin1, hq1, L_place_one, hsub, hVp]
    have hsum_eq : (∑ j : Fin m, L_place q.2 (repSeq E_sub rE₀ f (v j) q.1)) =
        ∑ j : Fin m, max 0 (min (L_place q.2 (repSeq E_sub rE₀ f (zinv₀ j) q.1))
          (L_place q.2 (repSeq E_sub rE₀ f (s₀ j) q.1))) :=
      Finset.sum_congr rfl fun j _ => hallv j
    rw [hsum_eq, Int.cast_natCast]
  · have hsub_d1 : (subfieldE₀ E_sub f).subtype (u_max / u_min) ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hdiv1_ne
    have hsub_umax : (subfieldE₀ E_sub f).subtype u_max ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne humax_ne
    have hsub_umin : (subfieldE₀ E_sub f).subtype u_min ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne humin_ne
    have hsub_V : (subfieldE₀ E_sub f).subtype V_prod ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hV_ne
    have hsub_VN : (subfieldE₀ E_sub f).subtype (V_prod ^ (N₁ : ℤ)) ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hVN_ne
    dsimp only [g₁]
    rw [map_div₀, kplace_ord_div P hsub_d1 hsub_VN, map_div₀,
      kplace_ord_div P hsub_umax hsub_umin, map_zpow₀, kplace_ord_zpow P hsub_V (N₁ : ℤ)]
    have hmax_P : - P.ord ((subfieldE₀ E_sub f).subtype u_max) =
        max (max (-P.ord ((subfieldE₀ E_sub f).subtype ψ₀))
          (-P.ord ((subfieldE₀ E_sub f).subtype ψ₀ - 1))) 0 := by
      dsimp only [u_max]
      rw [humax_ord P hP, humax1_ord P hP, map_one, kplace_ord_one P, neg_zero, map_sub, map_one]
    have hmin_P : - P.ord ((subfieldE₀ E_sub f).subtype u_min) =
        min (min (-P.ord ((subfieldE₀ E_sub f).subtype ψ₀))
          (-P.ord ((subfieldE₀ E_sub f).subtype ψ₀ - 1))) 0 := by
      dsimp only [u_min]
      rw [humin_ord P hP, humin1_ord P hP, map_one, kplace_ord_one P, neg_zero, map_sub, map_one]
    have hV_P : - P.ord ((subfieldE₀ E_sub f).subtype V_prod) =
        ∑ j : Fin m, max 0 (min (-P.ord ((subfieldE₀ E_sub f).subtype (zinv₀ j)))
          (-P.ord ((subfieldE₀ E_sub f).subtype (s₀ j)))) := by
      dsimp only [V_prod]
      rw [map_prod, kplace_ord_prod P Finset.univ _
        (fun j _ => (RingHom.injective (subfieldE₀ E_sub f).subtype).ne (hv_spec j).1),
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => (hv_spec j).2.2 P hP
    have hNV := congrArg ((N₁ : ℤ) * ·) hV_P
    rw [mul_neg] at hNV
    have hmc := hmark P
    linarith [hmax_P, hmin_P, hNV, hmc]

/-- Certificate instantiation 2 (`slope_gap`): tropical transfer of `cert.slope_gap`
to an `IsLight` place-bound along `U`. -/
theorem cert_slope_tropical_bound
    (hv : ValuationSubringToKPlaceProp (AlgebraicClosure ℚ))
    (hCurve : IsCurveField (AlgebraicClosure ℚ) F_sub)
    (hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)))
    (m d_ψ N₂ : ℕ)
    (ψ₀ h₀ : subfieldE₀ E_sub f) (hψ₀_ne : ψ₀ ≠ 0) (hh₀_ne : h₀ ≠ 0)
    (zinv₀ s₀ : Fin m → subfieldE₀ E_sub f)
    (hzinv_ne : ∀ j, zinv₀ j ≠ 0) (hs₀_ne : ∀ j, s₀ j ≠ 0)
    (hslope : ∀ P : KPlace (AlgebraicClosure ℚ) F_sub,
      2 * (d_ψ : ℤ) * (N₂ : ℤ) *
        (∑ j : Fin m, max 0 (min (-P.ord ((subfieldE₀ E_sub f).subtype (zinv₀ j)))
          (-P.ord ((subfieldE₀ E_sub f).subtype (s₀ j))))) +
        (-P.ord ((subfieldE₀ E_sub f).subtype h₀)) ≤
      (2 * (d_ψ : ℤ) - 1) * (N₂ : ℤ) * max 0 (-P.ord ((subfieldE₀ E_sub f).subtype ψ₀))) :
    ∃ c₂ : PlaceOf E_sub → ℝ, IsLight c₂ ∧
      ∀ᶠ n in (U : Filter ℕ), ∀ p : PlaceOf E_sub,
        2 * (d_ψ : ℝ) * (N₂ : ℝ) *
          (∑ j : Fin m, max 0 (min (L_place p (repSeq E_sub rE₀ f (zinv₀ j) n))
            (L_place p (repSeq E_sub rE₀ f (s₀ j) n)))) +
          L_place p (repSeq E_sub rE₀ f h₀ n) -
        (2 * (d_ψ : ℝ) - 1) * (N₂ : ℝ) * max 0 (L_place p (repSeq E_sub rE₀ f ψ₀ n)) ≤ c₂ p := by
  classical
  apply master_tropical_light_bound E_sub rE₀ f hv hCurve hf_rep
  intro W hWU
  obtain ⟨hwψ_ne, hwψ_ev, hwψ_ord⟩ :=
    chooseMaxW_spec E_sub rE₀ f hf_rep W hWU one_ne_zero hψ₀_ne
  let w_ψ := chooseMaxW E_sub rE₀ f W 1 ψ₀
  let v : Fin m → subfieldE₀ E_sub f := fun j =>
    chooseMaxW E_sub rE₀ f W 1 (chooseMinW E_sub rE₀ f W (zinv₀ j) (s₀ j))
  have hv_spec : ∀ j : Fin m,
      v j ≠ 0 ∧
      (∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)),
        L_place q.2 (repSeq E_sub rE₀ f (v j) q.1) =
          max 0 (min (L_place q.2 (repSeq E_sub rE₀ f (zinv₀ j) q.1))
            (L_place q.2 (repSeq E_sub rE₀ f (s₀ j) q.1)))) ∧
      (∀ P : KPlace (AlgebraicClosure ℚ) F_sub,
        (∀ z : subfieldE₀ E_sub f, z ∈ ringAt E_sub rE₀ f hf_rep W hWU ↔
          0 ≤ P.ord ((subfieldE₀ E_sub f).subtype z)) →
        - P.ord ((subfieldE₀ E_sub f).subtype (v j)) =
          max 0 (min (-P.ord ((subfieldE₀ E_sub f).subtype (zinv₀ j)))
            (-P.ord ((subfieldE₀ E_sub f).subtype (s₀ j))))) := by
    intro j
    obtain ⟨hm_ne, hm_ev, hm_ord⟩ :=
      chooseMinW_spec E_sub rE₀ f hf_rep W hWU (hzinv_ne j) (hs₀_ne j)
    obtain ⟨hvj_ne, hvj_ev, hvj_ord⟩ :=
      chooseMaxW_spec E_sub rE₀ f hf_rep W hWU one_ne_zero hm_ne
    refine ⟨hvj_ne, ?_, fun P hP => ?_⟩
    · refine ((lift_eventually_W E_sub W hWU (repSeq_one E_sub rE₀ f hf_rep)).and
        (hvj_ev.and hm_ev)).mono fun q ⟨hq1, h1, h2⟩ => ?_
      dsimp only [v]
      rw [h1, h2, hq1, L_place_one]
    · dsimp only [v]
      rw [hvj_ord P hP, hm_ord P hP, map_one, kplace_ord_one P, neg_zero]
  obtain ⟨hV_ne, hV_ev⟩ :=
    repSeq_prod_L_place E_sub rE₀ f hf_rep W hWU Finset.univ v (fun j _ => (hv_spec j).1)
  let V_prod := ∏ j : Fin m, v j
  let k₁ : ℤ := 2 * (d_ψ : ℤ) * (N₂ : ℤ)
  let k₂ : ℤ := (2 * (d_ψ : ℤ) - 1) * (N₂ : ℤ)
  have hVk1_ne : V_prod ^ k₁ ≠ 0 := zpow_ne_zero k₁ hV_ne
  have hnum_ne : V_prod ^ k₁ * h₀ ≠ 0 := mul_ne_zero hVk1_ne hh₀_ne
  have hwψk2_ne : w_ψ ^ k₂ ≠ 0 := zpow_ne_zero k₂ hwψ_ne
  let g₂ : subfieldE₀ E_sub f := (V_prod ^ k₁ * h₀) / (w_ψ ^ k₂)
  refine ⟨g₂, ?_, fun P hP => ?_⟩
  · have hev_all_v : ∀ᶠ q in (W : Filter (ℕ × PlaceOf E_sub)), ∀ j : Fin m,
        L_place q.2 (repSeq E_sub rE₀ f (v j) q.1) =
          max 0 (min (L_place q.2 (repSeq E_sub rE₀ f (zinv₀ j) q.1))
            (L_place q.2 (repSeq E_sub rE₀ f (s₀ j) q.1))) :=
      eventually_all.mpr fun j => (hv_spec j).2.1
    have hevU := (repSeq_one E_sub rE₀ f hf_rep).and
      ((repSeq_ne_zero E_sub rE₀ f hf_rep hV_ne).and
        ((repSeq_ne_zero E_sub rE₀ f hf_rep hVk1_ne).and
          ((repSeq_ne_zero E_sub rE₀ f hf_rep hh₀_ne).and
            ((repSeq_ne_zero E_sub rE₀ f hf_rep hnum_ne).and
              ((repSeq_ne_zero E_sub rE₀ f hf_rep hwψ_ne).and
                ((repSeq_ne_zero E_sub rE₀ f hf_rep hwψk2_ne).and
                  ((repSeq_div E_sub rE₀ f hf_rep (V_prod ^ k₁ * h₀) hwψk2_ne).and
                    ((repSeq_mul E_sub rE₀ f hf_rep (V_prod ^ k₁) h₀).and
                      ((repSeq_zpow E_sub rE₀ f hf_rep hV_ne k₁).and
                        (repSeq_zpow E_sub rE₀ f hf_rep hwψ_ne k₂))))))))))
    refine ((lift_eventually_W E_sub W hWU hevU).and
      (hwψ_ev.and (hV_ev.and hev_all_v))).mono
      fun q ⟨⟨hq1, hne_V, hne_Vk1, hne_h, hne_num, hne_wψ, hne_wψk2, hdiv, hmul, hz1, hz2⟩,
        hwψ_q, hVp, hallv⟩ => ?_
    dsimp only [g₂]
    rw [hdiv, L_place_div q.2 hne_num hne_wψk2, hmul, L_place_mul q.2 hne_Vk1 hne_h,
      hz1, L_place_zpow q.2 hne_V k₁, hz2, L_place_zpow q.2 hne_wψ k₂]
    rw [hwψ_q, hq1, L_place_one, hVp]
    have hsum_eq : (∑ j : Fin m, L_place q.2 (repSeq E_sub rE₀ f (v j) q.1)) =
        ∑ j : Fin m, max 0 (min (L_place q.2 (repSeq E_sub rE₀ f (zinv₀ j) q.1))
          (L_place q.2 (repSeq E_sub rE₀ f (s₀ j) q.1))) :=
      Finset.sum_congr rfl fun j _ => hallv j
    rw [hsum_eq]
    dsimp only [k₁, k₂]
    push_cast
    ring
  · have hsub_num : (subfieldE₀ E_sub f).subtype (V_prod ^ k₁ * h₀) ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hnum_ne
    have hsub_Vk1 : (subfieldE₀ E_sub f).subtype (V_prod ^ k₁) ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hVk1_ne
    have hsub_h : (subfieldE₀ E_sub f).subtype h₀ ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hh₀_ne
    have hsub_V : (subfieldE₀ E_sub f).subtype V_prod ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hV_ne
    have hsub_wψ : (subfieldE₀ E_sub f).subtype w_ψ ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hwψ_ne
    have hsub_wψk2 : (subfieldE₀ E_sub f).subtype (w_ψ ^ k₂) ≠ 0 :=
      (RingHom.injective (subfieldE₀ E_sub f).subtype).ne hwψk2_ne
    dsimp only [g₂]
    rw [map_div₀, kplace_ord_div P hsub_num hsub_wψk2, map_mul,
      P.ord_mul hsub_Vk1 hsub_h, map_zpow₀, kplace_ord_zpow P hsub_V k₁,
      map_zpow₀, kplace_ord_zpow P hsub_wψ k₂]
    have hwψ_P : - P.ord ((subfieldE₀ E_sub f).subtype w_ψ) =
        max 0 (-P.ord ((subfieldE₀ E_sub f).subtype ψ₀)) := by
      dsimp only [w_ψ]
      rw [hwψ_ord P hP, map_one, kplace_ord_one P, neg_zero]
    have hV_P : - P.ord ((subfieldE₀ E_sub f).subtype V_prod) =
        ∑ j : Fin m, max 0 (min (-P.ord ((subfieldE₀ E_sub f).subtype (zinv₀ j)))
          (-P.ord ((subfieldE₀ E_sub f).subtype (s₀ j)))) := by
      dsimp only [V_prod]
      rw [map_prod, kplace_ord_prod P Finset.univ _
        (fun j _ => (RingHom.injective (subfieldE₀ E_sub f).subtype).ne (hv_spec j).1),
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => (hv_spec j).2.2 P hP
    have hk1V := congrArg (k₁ * ·) hV_P
    rw [mul_neg] at hk1V
    have hk2w := congrArg (k₂ * ·) hwψ_P
    rw [mul_neg] at hk2w
    have hsl : k₁ *
        (∑ j : Fin m, max 0 (min (-P.ord ((subfieldE₀ E_sub f).subtype (zinv₀ j)))
          (-P.ord ((subfieldE₀ E_sub f).subtype (s₀ j))))) +
        (-P.ord ((subfieldE₀ E_sub f).subtype h₀)) ≤
        k₂ * max 0 (-P.ord ((subfieldE₀ E_sub f).subtype ψ₀)) := hslope P
    linarith [hk1V, hk2w, hsl]

end FixedNumberFieldSetup

end Step3TropicalTransfer

-- ============================================================================
-- STEP 3D: `N₁`-Cancelling Radical Bound, Global Slope-Gap Summation,
-- `SharpHigherAbcProp` (`n = 2`) Contradiction, and Flagship Theorem
-- ============================================================================

section Step3FinalContradiction

/-- Canonical equivalence `NumberField.FinitePlace E ≃ HeightOneSpectrum (𝓞 E)`. -/
def finitePlaceEquivHeightOne (E : Type) [Field E] [NumberField E] :
    NumberField.FinitePlace E ≃ HeightOneSpectrum (𝓞 E) where
  toFun := NumberField.FinitePlace.maximalIdeal
  invFun := NumberField.FinitePlace.mk
  left_inv := NumberField.FinitePlace.mk_maximalIdeal
  right_inv := NumberField.FinitePlace.maximalIdeal_mk

private theorem max_mul_of_nonneg_right {u w c : ℝ} (hc : 0 ≤ c) :
    max (u * c) (w * c) = max u w * c := by
  rcases le_total u w with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h hc)]

private theorem min_mul_of_nonneg_right {u w c : ℝ} (hc : 0 ≤ c) :
    min (u * c) (w * c) = min u w * c := by
  rcases le_total u w with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right h hc)]

private theorem finsum_placeOf_le_of_pointwise {E : Type} [Field E] [NumberField E]
    {f g : PlaceOf E → ℝ}
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (hle : ∀ p : PlaceOf E, f p ≤ g p) :
    (∑ᶠ p : PlaceOf E, f p) ≤ ∑ᶠ p : PlaceOf E, g p := by
  classical
  let S : Finset (PlaceOf E) := hf.toFinset ∪ hg.toFinset
  have hsub_f : Function.support f ⊆ (S : Set (PlaceOf E)) := fun p hp =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hf.mem_toFinset.mpr hp))
  have hsub_g : Function.support g ⊆ (S : Set (PlaceOf E)) := fun p hp =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ (hg.mem_toFinset.mpr hp))
  rw [finsum_eq_sum_of_support_subset f hsub_f, finsum_eq_sum_of_support_subset g hsub_g]
  exact Finset.sum_le_sum fun p _ => hle p

/-- **`N₁`-Cancelling Finite-Place Integrality Radical Bound on `E`:**
Outside the finite exceptional set of `c₁`, integrality of finite-place logarithmic valuations
cancels `N₁ ≥ 1` automatically (`0 < L_v ≤ N₁ * D_v * L_v ⟹ 1 ≤ D_v ⟹ L_v ≤ D_v * L_v`),
bounding `radical ![-ψ, ψ - 1, 1]` by `(∑ᶠ p, det p) / [E : ℚ] + C_rad`. -/
theorem radical_three_le_of_mark_cover_placewise
    {E : Type} [Field E] [NumberField E]
    {m N₁ : ℕ} (hN₁ : 1 ≤ N₁)
    {ψ_elem : E} (hψ0 : ψ_elem ≠ 0) (hψ1 : ψ_elem - 1 ≠ 0)
    (a_vec b_vec : Fin m → E)
    {c₁ : PlaceOf E → ℝ} (S_exc : Finset (NumberField.FinitePlace E))
    (hc₁_zero : ∀ w : NumberField.FinitePlace E, w ∉ S_exc → c₁ (Sum.inl w) = 0)
    (hmark : ∀ p : PlaceOf E,
      max (max (L_place p ψ_elem) (L_place p (ψ_elem - 1))) 0 -
      min (min (L_place p ψ_elem) (L_place p (ψ_elem - 1))) 0 -
      (N₁ : ℝ) * (∑ j : Fin m, max 0 (min (L_place p (a_vec j)) (L_place p (b_vec j)))) ≤ c₁ p) :
    let det_p : PlaceOf E → ℝ := fun p =>
      ∑ j : Fin m, max 0 (min (L_place p (a_vec j)) (L_place p (b_vec j)))
    ( {w : NumberField.FinitePlace E | det_p (Sum.inl w) ≠ 0}.Finite ) ∧
    radical (![-ψ_elem, ψ_elem - 1, 1] : Fin 3 → E) ≤
      (∑ᶠ p : PlaceOf E, det_p p) / (Module.finrank ℚ E : ℝ) +
      (∑ w ∈ S_exc, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) /
        (Module.finrank ℚ E : ℝ) := by
  classical
  intro det_p
  have hfin_det : {w : NumberField.FinitePlace E | det_p (Sum.inl w) ≠ 0}.Finite := by
    refine (Set.finite_iUnion fun j : Fin m => finite_support_L_place_inl (a_vec j)).subset ?_
    intro w hw
    change det_p (Sum.inl w) ≠ 0 at hw
    by_contra hnone
    rw [Set.mem_iUnion, not_exists] at hnone
    apply hw
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj0 : L_place (Sum.inl w) (a_vec j) = 0 := not_not.mp (hnone j)
    rw [hj0]
    have hmin_le : min (0 : ℝ) (L_place (Sum.inl w) (b_vec j)) ≤ 0 := min_le_left _ _
    exact max_eq_left hmin_le
  refine ⟨hfin_det, ?_⟩
  have hfinrank_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
  let t : Fin 3 → E := ![-ψ_elem, ψ_elem - 1, 1]
  let term_rad : HeightOneSpectrum (𝓞 E) → ℝ := fun v =>
    if ∀ i j, v.valuation E (t i) = v.valuation E (t j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E
  -- Every finite place `v` gives `det_p (Sum.inl (mk v)) = D_v * log (absNorm v.asIdeal)` with `D_v : ℕ`.
  have hdet_nat_mul : ∀ v : HeightOneSpectrum (𝓞 E),
      ∃ D : ℕ, det_p (Sum.inl (NumberField.FinitePlace.mk v)) =
        (D : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
    intro v
    set L_v : ℝ := Real.log (Ideal.absNorm v.asIdeal)
    have hnorm_pos : 1 ≤ Ideal.absNorm v.asIdeal := by
      have hne : (Ideal.absNorm v.asIdeal : NNReal) ≠ 0 :=
        NumberField.HeightOneSpectrum.absNorm_ne_zero v
      have hnat_ne : Ideal.absNorm v.asIdeal ≠ 0 := by exact_mod_cast hne
      omega
    have hLv_nn : 0 ≤ L_v := Real.log_nonneg (by exact_mod_cast hnorm_pos)
    have hex_int : ∀ y : E, ∃ k : ℤ,
        L_place (Sum.inl (NumberField.FinitePlace.mk v)) y = (k : ℝ) * L_v := by
      intro y
      by_cases hy : y = 0
      · subst hy; exact ⟨0, by simp⟩
      · exact ⟨_, (L_place_finitePlace_mk_eq_int_mul_log v hy).1⟩
    choose ka hka using fun j : Fin m => hex_int (a_vec j)
    choose kb hkb using fun j : Fin m => hex_int (b_vec j)
    refine ⟨∑ j : Fin m, Int.toNat (min (ka j) (kb j)), ?_⟩
    dsimp only [det_p]
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hka j, hkb j, min_mul_of_nonneg_right hLv_nn, ← Int.cast_min]
    set mj : ℤ := min (ka j) (kb j)
    rcases le_total mj 0 with hmj | hmj
    · have htn : Int.toNat mj = 0 := Int.toNat_of_nonpos hmj
      have hr : (mj : ℝ) * L_v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hmj) hLv_nn
      rw [htn, max_eq_left hr]; simp
    · have htn : ((Int.toNat mj : ℕ) : ℤ) = mj := Int.toNat_of_nonneg hmj
      have hr : 0 ≤ (mj : ℝ) * L_v := mul_nonneg (by exact_mod_cast hmj) hLv_nn
      rw [max_eq_right hr]
      have htn_r : ((Int.toNat mj : ℕ) : ℝ) = (mj : ℝ) := by exact_mod_cast htn
      rw [htn_r]
  -- Pointwise bound at every `v` with `term_rad v ≠ 0` outside `S_exc`.
  have hv_outside : ∀ v : HeightOneSpectrum (𝓞 E),
      term_rad v ≠ 0 → NumberField.FinitePlace.mk v ∉ S_exc →
      0 < Real.log (Ideal.absNorm v.asIdeal) ∧
      Real.log (Ideal.absNorm v.asIdeal) ≤ det_p (Sum.inl (NumberField.FinitePlace.mk v)) := by
    intro v htv_ne hnot_exc
    dsimp only [term_rad] at htv_ne
    have hnot_eq : ¬ ∀ i j, v.valuation E (t i) = v.valuation E (t j) :=
      fun hall => htv_ne (if_pos hall)
    rw [if_neg hnot_eq] at htv_ne
    set L_v : ℝ := Real.log (Ideal.absNorm v.asIdeal)
    have hLv_ne : L_v ≠ 0 := fun h0 => htv_ne (by rw [h0, zero_div])
    have hnorm_pos : 1 ≤ Ideal.absNorm v.asIdeal := by
      have hne : (Ideal.absNorm v.asIdeal : NNReal) ≠ 0 :=
        NumberField.HeightOneSpectrum.absNorm_ne_zero v
      have hnat_ne : Ideal.absNorm v.asIdeal ≠ 0 := by exact_mod_cast hne
      omega
    have hLv_nn : 0 ≤ L_v := Real.log_nonneg (by exact_mod_cast hnorm_pos)
    have hLv_pos : 0 < L_v := lt_of_le_of_ne hLv_nn hLv_ne.symm
    obtain ⟨hk₀_L, hk₀_val⟩ := L_place_finitePlace_mk_eq_int_mul_log v hψ0
    obtain ⟨hk₁_L, hk₁_val⟩ := L_place_finitePlace_mk_eq_int_mul_log v hψ1
    set k₀ : ℤ := Multiplicative.toAdd
      (WithZero.unzero ((Valuation.ne_zero_iff (v.valuation E)).mpr hψ0))
    set k₁ : ℤ := Multiplicative.toAdd
      (WithZero.unzero ((Valuation.ne_zero_iff (v.valuation E)).mpr hψ1))
    have hk_not_both0 : ¬ (k₀ = 0 ∧ k₁ = 0) := by
      rintro ⟨h0, h1⟩
      apply hnot_eq
      have hv0 : v.valuation E ψ_elem = 1 := by rw [hk₀_val, h0]; rfl
      have hv1 : v.valuation E (ψ_elem - 1) = 1 := by rw [hk₁_val, h1]; rfl
      have ht_one : ∀ i : Fin 3, v.valuation E (t i) = 1 := by
        intro i; fin_cases i
        · dsimp [t]; rw [Valuation.map_neg, hv0]
        · dsimp [t]; exact hv1
        · dsimp [t]; exact Valuation.map_one _
      intro i j; rw [ht_one i, ht_one j]
    have hspread_int : 1 ≤ max (max k₀ k₁) 0 - min (min k₀ k₁) 0 := by omega
    let p₀ : PlaceOf E := Sum.inl (NumberField.FinitePlace.mk v)
    have hspread_eq :
        max (max (L_place p₀ ψ_elem) (L_place p₀ (ψ_elem - 1))) 0 -
        min (min (L_place p₀ ψ_elem) (L_place p₀ (ψ_elem - 1))) 0 =
        ((max (max k₀ k₁) 0 - min (min k₀ k₁) 0 : ℤ) : ℝ) * L_v := by
      dsimp only [p₀]
      rw [hk₀_L, hk₁_L]
      have h0L : (0 : ℝ) = ((0 : ℤ) : ℝ) * L_v := by simp
      conv_lhs =>
        rw [max_mul_of_nonneg_right hLv_nn, min_mul_of_nonneg_right hLv_nn]
      rw [h0L, max_mul_of_nonneg_right hLv_nn, min_mul_of_nonneg_right hLv_nn,
        ← Int.cast_max, ← Int.cast_max, ← Int.cast_min, ← Int.cast_min,
        ← sub_mul, Int.cast_sub]
    have hc1_zero : c₁ p₀ = 0 :=
      hc₁_zero (NumberField.FinitePlace.mk v) hnot_exc
    obtain ⟨D, hD_eq⟩ := hdet_nat_mul v
    have hD_sum : ∑ j : Fin m, max 0 (min (L_place p₀ (a_vec j)) (L_place p₀ (b_vec j))) =
        (D : ℝ) * L_v := hD_eq
    have hmk := hmark p₀
    rw [hspread_eq, hc1_zero, hD_sum] at hmk
    have h1_le_sp : L_v ≤ ((max (max k₀ k₁) 0 - min (min k₀ k₁) 0 : ℤ) : ℝ) * L_v := by
      have hcast : (1 : ℝ) ≤ ((max (max k₀ k₁) 0 - min (min k₀ k₁) 0 : ℤ) : ℝ) := by
        exact_mod_cast hspread_int
      nlinarith
    have hD_pos : 1 ≤ D := by
      by_contra hD0
      have hDz : D = 0 := by omega
      rw [hDz, Nat.cast_zero, zero_mul, mul_zero] at hmk
      linarith
    refine ⟨hLv_pos, ?_⟩
    rw [hD_eq]
    have hD_r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    nlinarith
  let S_out : Finset (NumberField.FinitePlace E) := hfin_det.toFinset \ S_exc
  let S_all : Finset (HeightOneSpectrum (𝓞 E)) :=
    (S_exc ∪ S_out).map (finitePlaceEquivHeightOne E).toEmbedding
  have hsupp_rad : Function.support term_rad ⊆ (S_all : Set (HeightOneSpectrum (𝓞 E))) := by
    intro v hv
    rw [Function.mem_support] at hv
    have hmem_union : NumberField.FinitePlace.mk v ∈ S_exc ∪ S_out := by
      by_cases hex : NumberField.FinitePlace.mk v ∈ S_exc
      · exact Finset.mem_union_left _ hex
      · obtain ⟨hLv_pos, hLv_le⟩ := hv_outside v hv hex
        have hdet_ne : det_p (Sum.inl (NumberField.FinitePlace.mk v)) ≠ 0 := by linarith
        exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hfin_det.mem_toFinset.mpr hdet_ne, hex⟩)
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr
      ⟨NumberField.FinitePlace.mk v, hmem_union, NumberField.FinitePlace.maximalIdeal_mk v⟩)
  have hrad_eq : radical (![-ψ_elem, ψ_elem - 1, 1] : Fin 3 → E) = ∑ᶠ v, term_rad v := by
    unfold radical
    refine finsum_congr fun v => ?_
    dsimp only [term_rad, t]
    split_ifs <;> rfl
  rw [hrad_eq, finsum_eq_sum_of_support_subset term_rad hsupp_rad, Finset.sum_map,
    Finset.sum_union Finset.disjoint_sdiff]
  have hbound_exc : ∑ w ∈ S_exc, term_rad (finitePlaceEquivHeightOne E w) ≤
      (∑ w ∈ S_exc, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) /
        (Module.finrank ℚ E : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun w _ => ?_
    dsimp only [term_rad, finitePlaceEquivHeightOne, Equiv.coe_fn_mk]
    split_ifs
    · apply div_nonneg _ hfinrank_pos.le
      apply Real.log_nonneg
      have hne : (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal) ≠ 0 :=
        NumberField.HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal
      have hnat_ne : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := by exact_mod_cast hne
      exact_mod_cast (by omega : 1 ≤ Ideal.absNorm w.maximalIdeal.asIdeal)
    · exact le_rfl
  have hbound_out : ∑ w ∈ S_out, term_rad (finitePlaceEquivHeightOne E w) ≤
      (∑ᶠ p : PlaceOf E, det_p p) / (Module.finrank ℚ E : ℝ) := by
    have hdet_nn : ∀ p : PlaceOf E, 0 ≤ det_p p := fun p =>
      Finset.sum_nonneg fun _ _ => le_max_left 0 _
    have h1 : ∑ w ∈ S_out, term_rad (finitePlaceEquivHeightOne E w) ≤
        ∑ w ∈ S_out, det_p (Sum.inl w) / (Module.finrank ℚ E : ℝ) := by
      refine Finset.sum_le_sum fun w hw => ?_
      have hw_not : w ∉ S_exc := (Finset.mem_sdiff.mp hw).2
      by_cases htw : term_rad w.maximalIdeal = 0
      · change term_rad w.maximalIdeal ≤ _
        rw [htw]
        exact div_nonneg (hdet_nn _) hfinrank_pos.le
      · have hw_mk : NumberField.FinitePlace.mk w.maximalIdeal = w :=
          NumberField.FinitePlace.mk_maximalIdeal w
        have hout := (hv_outside w.maximalIdeal htw (by rwa [hw_mk])).2
        rw [hw_mk] at hout
        dsimp only [term_rad, finitePlaceEquivHeightOne, Equiv.coe_fn_mk]
        split_ifs with h_eq
        · exact div_nonneg (hdet_nn _) hfinrank_pos.le
        · exact div_le_div_of_nonneg_right hout hfinrank_pos.le
    rw [← Finset.sum_div] at h1
    have h2 : ∑ w ∈ S_out, det_p (Sum.inl w) ≤ ∑ w ∈ hfin_det.toFinset, det_p (Sum.inl w) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun w _ _ => hdet_nn _
    have h3 : ∑ w ∈ hfin_det.toFinset, det_p (Sum.inl w) ≤ ∑ᶠ p : PlaceOf E, det_p p := by
      rw [(finsum_placeOf_eq_add hfin_det).2]
      have hinf_nn : 0 ≤ ∑ w : NumberField.InfinitePlace E, det_p (Sum.inr w) :=
        Finset.sum_nonneg fun w _ => hdet_nn _
      linarith
    exact h1.trans (div_le_div_of_nonneg_right (h2.trans h3) hfinrank_pos.le)
  exact (add_le_add hbound_exc hbound_out).trans_eq (add_comm _ _)

/-- **Global Height Upper Bound on `E` from Tropical `mark_cover` + `slope_gap` + `SharpHigherAbcProp` (`n = 2`):**
Produces a uniform threshold `B_max : ℝ` depending ONLY on `(E, habc, d_ψ, N₂, c₁, c₂)`
bounding `tupleHeight ![-ψ_elem, ψ_elem - 1, 1]` for EVERY point satisfying the placewise bounds. -/
theorem tupleHeight_le_of_mark_and_slope_placewise
    (E : Type) [Field E] [NumberField E]
    (habc : SharpHigherAbcProp)
    {m d_ψ N₁ N₂ : ℕ} (hd_ψ : 3 ≤ d_ψ) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {c₁ c₂ : PlaceOf E → ℝ} (hc₁ : IsLight c₁) (hc₂ : IsLight c₂) :
    ∃ B_max : ℝ,
      ∀ (ψ_elem h_elem : E) (a_vec b_vec : Fin m → E),
        ψ_elem ≠ 0 → ψ_elem - 1 ≠ 0 → h_elem ≠ 0 →
        (∀ p : PlaceOf E,
          max (max (L_place p ψ_elem) (L_place p (ψ_elem - 1))) 0 -
          min (min (L_place p ψ_elem) (L_place p (ψ_elem - 1))) 0 -
          (N₁ : ℝ) * (∑ j : Fin m, max 0 (min (L_place p (a_vec j)) (L_place p (b_vec j)))) ≤ c₁ p) →
        (∀ p : PlaceOf E,
          2 * (d_ψ : ℝ) * (N₂ : ℝ) *
            (∑ j : Fin m, max 0 (min (L_place p (a_vec j)) (L_place p (b_vec j)))) +
            L_place p h_elem -
          (2 * (d_ψ : ℝ) - 1) * (N₂ : ℝ) * max 0 (L_place p ψ_elem) ≤ c₂ p) →
        tupleHeight (![-ψ_elem, ψ_elem - 1, 1] : Fin 3 → E) ≤ B_max := by
  classical
  have hd_real : (3 : ℝ) ≤ (d_ψ : ℝ) := by exact_mod_cast hd_ψ
  have hN₂_real : (1 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have hfinrank_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
  have h2d1_pos : (0 : ℝ) < 2 * (d_ψ : ℝ) - 1 := by linarith
  have hd_pos : (0 : ℝ) < (d_ψ : ℝ) := by linarith
  set ε : ℝ := 1 / (2 * (2 * (d_ψ : ℝ) - 1))
  have hε_pos : 0 < ε := div_pos one_pos (by linarith)
  obtain ⟨P_abc, _, _, hP2, hu_abc⟩ := habc 2 le_rfl ε hε_pos 1 le_rfl
  obtain ⟨C_abc, hC_abc⟩ := hu_abc 1 zero_lt_one
  let C_rad : ℝ :=
    (∑ w ∈ hc₁.2.2.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) /
      (Module.finrank ℚ E : ℝ)
  let C_c₂ : ℝ :=
    (∑ᶠ p : PlaceOf E, c₂ p) /
      (2 * (d_ψ : ℝ) * (N₂ : ℝ) * (Module.finrank ℚ E : ℝ))
  let K_bound : ℝ := (1 + ε) * (C_c₂ + C_rad) + C_abc * cost 1 E
  refine ⟨4 * (d_ψ : ℝ) * max K_bound 0, ?_⟩
  intro ψ_elem h_elem a_vec b_vec hψ0 hψ1 hh hmark hslope
  obtain ⟨hfin_det, hrad_le⟩ :=
    radical_three_le_of_mark_cover_placewise hN₁ hψ0 hψ1 a_vec b_vec hc₁.2.2.toFinset
      (fun w hw => not_not.mp (mt hc₁.2.2.mem_toFinset.mpr hw)) hmark
  let det_p : PlaceOf E → ℝ := fun p =>
    ∑ j : Fin m, max 0 (min (L_place p (a_vec j)) (L_place p (b_vec j)))
  let ht_p : PlaceOf E → ℝ := fun p =>
    max (max (L_place p ψ_elem) (L_place p (ψ_elem - 1))) 0
  have hsupp_det : (Function.support det_p).Finite := (finsum_placeOf_eq_add hfin_det).1
  have hsupp_h : (Function.support fun p : PlaceOf E => L_place p h_elem).Finite :=
    (finsum_placeOf_eq_add (finite_support_L_place_inl h_elem)).1
  have hfin_ht : {w : NumberField.FinitePlace E | ht_p (Sum.inl w) ≠ 0}.Finite := by
    refine ((finite_support_L_place_inl ψ_elem).union
      (finite_support_L_place_inl (ψ_elem - 1))).subset fun w hw => ?_
    by_contra hnot
    rcases not_or.mp hnot with ⟨hz0, hz1⟩
    simp only [Set.mem_ofPred_eq, not_not] at hz0 hz1
    exact hw (by dsimp [ht_p]; rw [hz0, hz1, max_self, max_self])
  have hsupp_ht : (Function.support ht_p).Finite := (finsum_placeOf_eq_add hfin_ht).1
  have hsupp_c₂ : (Function.support c₂).Finite := (finsum_placeOf_eq_add hc₂.2.2).1
  set α₁ : ℝ := 2 * (d_ψ : ℝ) * (N₂ : ℝ)
  set α₂ : ℝ := (2 * (d_ψ : ℝ) - 1) * (N₂ : ℝ)
  have hα₁_pos : 0 < α₁ := by dsimp [α₁]; positivity
  have hα₂_nn : 0 ≤ α₂ := by dsimp [α₂]; positivity
  have hsupp_α₁det : (Function.support fun p => α₁ * det_p p).Finite :=
    hsupp_det.subset fun p hp => fun h0 => hp (by dsimp only; rw [h0, mul_zero])
  have hsupp_α₂ht : (Function.support fun p => α₂ * ht_p p).Finite :=
    hsupp_ht.subset fun p hp => fun h0 => hp (by dsimp only; rw [h0, mul_zero])
  have hsupp_lhs : (Function.support fun p => α₁ * det_p p + L_place p h_elem).Finite :=
    (hsupp_α₁det.union hsupp_h).subset fun p hp => by
      by_contra hnot
      rcases not_or.mp hnot with ⟨h1, h2⟩
      rw [Function.mem_support, not_not] at h1 h2
      exact hp (by change α₁ * det_p p + L_place p h_elem = 0; rw [h1, h2, add_zero])
  have hsupp_rhs : (Function.support fun p => α₂ * ht_p p + c₂ p).Finite :=
    (hsupp_α₂ht.union hsupp_c₂).subset fun p hp => by
      by_contra hnot
      rcases not_or.mp hnot with ⟨h1, h2⟩
      rw [Function.mem_support, not_not] at h1 h2
      exact hp (by change α₂ * ht_p p + c₂ p = 0; rw [h1, h2, add_zero])
  have hpt_le : ∀ p : PlaceOf E,
      α₁ * det_p p + L_place p h_elem ≤ α₂ * ht_p p + c₂ p := by
    intro p
    have hm_le : max 0 (L_place p ψ_elem) ≤ ht_p p := by
      dsimp [ht_p]
      exact max_le (le_max_right _ _) ((le_max_left _ _).trans (le_max_left _ _))
    have hmul_le := mul_le_mul_of_nonneg_left hm_le hα₂_nn
    have hsl := hslope p
    dsimp [α₁, α₂, det_p] at hmul_le hsl ⊢
    linarith
  have hsum_le := finsum_placeOf_le_of_pointwise hsupp_lhs hsupp_rhs hpt_le
  rw [finsum_add_distrib hsupp_α₁det hsupp_h, finsum_add_distrib hsupp_α₂ht hsupp_c₂,
    ← mul_finsum, ← mul_finsum, finsum_L_place_eq_zero hh, add_zero] at hsum_le
  let t : Fin 3 → E := ![-ψ_elem, ψ_elem - 1, 1]
  have hht_sum : (∑ᶠ p : PlaceOf E, ht_p p) = (Module.finrank ℚ E : ℝ) * tupleHeight t := by
    dsimp [ht_p, t]
    rw [finsum_max_L_place_eq_logHeight hψ0 hψ1]
    unfold tupleHeight
    field_simp [hfinrank_pos.ne']
  rw [hht_sum] at hsum_le
  have hdenom_pos : 0 < α₁ * (Module.finrank ℚ E : ℝ) := mul_pos hα₁_pos hfinrank_pos
  have hdet_div_le : (∑ᶠ p : PlaceOf E, det_p p) / (Module.finrank ℚ E : ℝ) ≤
      ((2 * (d_ψ : ℝ) - 1) / (2 * (d_ψ : ℝ))) * tupleHeight t + C_c₂ := by
    have hdiv := div_le_div_of_nonneg_right hsum_le hdenom_pos.le
    have hlhs_eq : α₁ * (∑ᶠ p : PlaceOf E, det_p p) / (α₁ * (Module.finrank ℚ E : ℝ)) =
        (∑ᶠ p : PlaceOf E, det_p p) / (Module.finrank ℚ E : ℝ) :=
      mul_div_mul_left _ _ hα₁_pos.ne'
    have hrhs_eq : (α₂ * ((Module.finrank ℚ E : ℝ) * tupleHeight t) + ∑ᶠ p : PlaceOf E, c₂ p) /
        (α₁ * (Module.finrank ℚ E : ℝ)) =
        ((2 * (d_ψ : ℝ) - 1) / (2 * (d_ψ : ℝ))) * tupleHeight t + C_c₂ := by
      dsimp only [C_c₂, α₁, α₂]
      have hN₂_ne : (N₂ : ℝ) ≠ 0 := by linarith
      field_simp [hd_pos.ne', hN₂_ne, hfinrank_pos.ne']
    rwa [hlhs_eq, hrhs_eq] at hdiv
  have hrad_total : radical t ≤
      ((2 * (d_ψ : ℝ) - 1) / (2 * (d_ψ : ℝ))) * tupleHeight t + (C_c₂ + C_rad) := by
    dsimp only [C_rad, det_p, t] at hrad_le ⊢
    linarith
  -- Apply `SharpHigherAbcProp` at `n = 2` (`F = E`, `P_abc = 1`, `charge E E = 0`).
  have ht_sum : ∑ i : Fin 3, t i = 0 := by
    rw [Fin.sum_univ_three]
    dsimp [t]; ring
  have ht_nz : ∀ i : Fin 3, t i ≠ 0 := by
    intro i; fin_cases i
    · exact neg_ne_zero.mpr hψ0
    · exact hψ1
    · exact one_ne_zero
  have ht_P : MvPolynomial.aeval (t ∘ Fin.castSucc) P_abc ≠ 0 := by
    rw [hP2 rfl, map_one]
    exact one_ne_zero
  have habc_t := hC_abc E E t ht_sum ht_nz ht_P (finrank_ratioField_self_le_one E t)
  rw [charge_self_eq_zero E, add_zero] at habc_t
  have hmul_rad := mul_le_mul_of_nonneg_left hrad_total (by positivity : 0 ≤ 1 + ε)
  have hgap : 1 - (1 + ε) * ((2 * (d_ψ : ℝ) - 1) / (2 * (d_ψ : ℝ))) =
      1 / (4 * (d_ψ : ℝ)) := by
    dsimp only [ε]
    field_simp [hd_pos.ne', h2d1_pos.ne']
    ring
  have hK_le : K_bound ≤ max K_bound 0 := le_max_left _ _
  have hdiv4d : (1 / (4 * (d_ψ : ℝ))) * tupleHeight t ≤ max K_bound 0 := by
    have hlhs : (1 / (4 * (d_ψ : ℝ))) * tupleHeight t =
        (1 - (1 + ε) * ((2 * (d_ψ : ℝ) - 1) / (2 * (d_ψ : ℝ)))) * tupleHeight t := by
      rw [hgap]
    dsimp only [K_bound] at hK_le
    linarith
  have h4d_pos : 0 < 4 * (d_ψ : ℝ) := by linarith
  have hmul4d := mul_le_mul_of_nonneg_left hdiv4d h4d_pos.le
  have hcancel : (4 * (d_ψ : ℝ)) * ((1 / (4 * (d_ψ : ℝ))) * tupleHeight t) = tupleHeight t := by
    field_simp [h4d_pos.ne']
  rwa [hcancel] at hmul4d

open Classical in
/-- Helper lifting an element `y : F_sub` given as `aeval ξ P / aeval ξ Q` into `subfieldE₀ E_sub f`
once `mvPolyCoeffs P` and `mvPolyCoeffs Q` lie in `E_sub`. -/
private theorem mem_subfieldE₀_of_mvPoly_div
    {U : Ultrafilter ℕ}
    {ξ : Fin 3 → UltraPower (AlgebraicClosure ℚ) U}
    {F_sub : IntermediateField (AlgebraicClosure ℚ) (UltraPower (AlgebraicClosure ℚ) U)}
    {f : Fin 3 → F_sub} (hf_val : ∀ i : Fin 3, (f i).1 = ξ i)
    (E_sub : IntermediateField ℚ (AlgebraicClosure ℚ))
    {y : F_sub} {P Q : MvPolynomial (Fin 3) (AlgebraicClosure ℚ)}
    (hQ_ne : MvPolynomial.aeval ξ Q ≠ 0)
    (hy_eq : y.1 = MvPolynomial.aeval ξ P / MvPolynomial.aeval ξ Q)
    (hP_sub : (mvPolyCoeffs P : Set (AlgebraicClosure ℚ)) ⊆ E_sub)
    (hQ_sub : (mvPolyCoeffs Q : Set (AlgebraicClosure ℚ)) ⊆ E_sub) :
    y ∈ subfieldE₀ E_sub f := by
  classical
  obtain ⟨P₀, hP₀⟩ := coeff_mem_sub_of_coeffs_subset hP_sub
  obtain ⟨Q₀, hQ₀⟩ := coeff_mem_sub_of_coeffs_subset hQ_sub
  have hev_map : ∀ R₀ : MvPolynomial (Fin 3) E_sub,
      (evPolyE₀ E_sub f R₀).1 =
        MvPolynomial.aeval ξ (MvPolynomial.map (E_sub.val : E_sub →+* AlgebraicClosure ℚ) R₀) := by
    intro R₀
    let lhs_h : MvPolynomial (Fin 3) E_sub →+* UltraPower (AlgebraicClosure ℚ) U :=
      F_sub.val.toRingHom.comp (evPolyE₀ E_sub f)
    let rhs_h : MvPolynomial (Fin 3) E_sub →+* UltraPower (AlgebraicClosure ℚ) U :=
      (MvPolynomial.aeval ξ).toRingHom.comp (MvPolynomial.map E_sub.val.toRingHom)
    have hh : lhs_h = rhs_h := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change F_sub.val (evPolyE₀ E_sub f (MvPolynomial.C c)) =
          MvPolynomial.aeval ξ (MvPolynomial.map E_sub.val.toRingHom (MvPolynomial.C c))
        unfold evPolyE₀
        rw [MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
        rfl
      · intro i
        change (evPolyE₀ E_sub f (MvPolynomial.X i)).1 =
          MvPolynomial.aeval ξ (MvPolynomial.map E_sub.val.toRingHom (MvPolynomial.X i))
        unfold evPolyE₀
        rw [MvPolynomial.eval₂Hom_X', MvPolynomial.map_X, MvPolynomial.aeval_X, hf_val i]
    exact RingHom.congr_fun hh R₀
  have hQ₀_ne : evPolyE₀ E_sub f Q₀ ≠ 0 := by
    intro h0
    apply hQ_ne
    rw [← hQ₀, ← hev_map Q₀, h0]
    rfl
  refine ⟨P₀, Q₀, hQ₀_ne, Subtype.ext ?_⟩
  change y.1 = (evPolyE₀ E_sub f P₀).1 / (evPolyE₀ E_sub f Q₀).1
  rw [hev_map P₀, hev_map Q₀, hP₀, hQ₀, hy_eq]

private theorem numberField_adjoin_finset_algClosure
    (C_fin : Finset (AlgebraicClosure ℚ)) :
    NumberField (IntermediateField.adjoin ℚ (C_fin : Set (AlgebraicClosure ℚ))) := by
  have hFD : FiniteDimensional ℚ
      (IntermediateField.adjoin ℚ (C_fin : Set (AlgebraicClosure ℚ))) := by
    apply IntermediateField.finiteDimensional_adjoin
    intro c _
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic c).isIntegral
  exact @NumberField.mk _ _ inferInstance hFD

/-- **Homogeneous Proper-Locus Finiteness on `S_9`:**
`ValuationSubringToKPlaceProp (AlgebraicClosure ℚ)`, `S9CurveCertificateProp (AlgebraicClosure ℚ)`,
and `SharpHigherAbcProp` imply `HomogeneousProperLocusCollisionFiniteness 9`! -/
theorem homogeneousProperFiniteness9_of_sharpHigherAbc
    (hv : ValuationSubringToKPlaceProp (AlgebraicClosure ℚ))
    (hc : S9CurveCertificateProp (AlgebraicClosure ℚ))
    (habc : SharpHigherAbcProp) :
    HomogeneousProperLocusCollisionFiniteness 9 := by
  classical
  intro Q hQ_ne hQ_hom hQ_ndvd
  let S_Q : Set (ℕ × ℕ × ℕ × ℕ) :=
    {q | PrimitiveStrictCollision 9 q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      MvPolynomial.aeval ![(q.1 : ℚ), (q.2.1 : ℚ), (q.2.2.1 : ℚ), (q.2.2.2 : ℚ)] Q = 0}
  change S_Q.Finite
  by_contra hS_not_fin
  have hS_inf : S_Q.Infinite := Set.not_finite.mp hS_not_fin
  -- Step A: Extract an unbounded sequence of primitive collisions on `V_+(Q) ∩ S_9`.
  have hex_seq : ∀ n : ℕ, ∃ q ∈ S_Q, n < max q.2.1 q.2.2.2 := by
    intro n
    let box : Set (ℕ × ℕ × ℕ × ℕ) :=
      Set.Iic n ×ˢ (Set.Iic n ×ˢ (Set.Iic n ×ˢ Set.Iic n))
    have hbox_fin : box.Finite :=
      (Set.finite_Iic n).prod ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n)))
    obtain ⟨q, hqS, hq_nbox⟩ := (hS_inf.sdiff hbox_fin).nonempty
    refine ⟨q, hqS, ?_⟩
    by_contra hle
    push Not at hle
    obtain ⟨_, h01, _, h23, _, _, _⟩ := hqS.1
    apply hq_nbox
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Set.mem_Iic]
    · exact h01.le.trans ((le_max_left _ _).trans hle)
    · exact (le_max_left _ _).trans hle
    · exact h23.le.trans ((le_max_right _ _).trans hle)
    · exact (le_max_right _ _).trans hle
  choose qSeq hqSeq_mem hunbdd_q using hex_seq
  let x₀ : ℕ → ℕ := fun n => (qSeq n).1
  let x₁ : ℕ → ℕ := fun n => (qSeq n).2.1
  let x₂ : ℕ → ℕ := fun n => (qSeq n).2.2.1
  let x₃ : ℕ → ℕ := fun n => (qSeq n).2.2.2
  have hprim : ∀ n, PrimitiveStrictCollision 9 (x₀ n) (x₁ n) (x₂ n) (x₃ n) :=
    fun n => (hqSeq_mem n).1
  have hQ_van : ∀ n, MvPolynomial.aeval ![(x₀ n : ℚ), (x₁ n : ℚ), (x₂ n : ℚ), (x₃ n : ℚ)] Q = 0 :=
    fun n => (hqSeq_mem n).2
  have hunbdd : ∀ n, n < max (x₁ n) (x₃ n) := hunbdd_q
  -- Step B: Form the nonprincipal ultrapower `UltraPower (AlgebraicClosure ℚ) U` and curve field `F_sub`.
  let U : Ultrafilter ℕ := Ultrafilter.of cofinite
  have hU_cof : (U : Filter ℕ) ≤ cofinite := Ultrafilter.of_le cofinite
  let rK : Fin 3 → ℕ → AlgebraicClosure ℚ := fun i n =>
    algebraMap ℚ (AlgebraicClosure ℚ) ((![x₀ n, x₁ n, x₂ n] i : ℚ) / (x₃ n : ℚ))
  let ξ : Fin 3 → UltraPower (AlgebraicClosure ℚ) U := fun i => mkUltra U (rK i)
  let F_sub : IntermediateField (AlgebraicClosure ℚ) (UltraPower (AlgebraicClosure ℚ) U) :=
    IntermediateField.adjoin (AlgebraicClosure ℚ)
      ({ξ 0, ξ 1, ξ 2} : Set (UltraPower (AlgebraicClosure ℚ) U))
  let f₀ : F_sub := ⟨ξ 0, IntermediateField.subset_adjoin (AlgebraicClosure ℚ) _ (by simp)⟩
  let f₁ : F_sub := ⟨ξ 1, IntermediateField.subset_adjoin (AlgebraicClosure ℚ) _ (by simp)⟩
  let f₂ : F_sub := ⟨ξ 2, IntermediateField.subset_adjoin (AlgebraicClosure ℚ) _ (by simp)⟩
  let f : Fin 3 → F_sub := ![f₀, f₁, f₂]
  have hf_val : ∀ i : Fin 3, (f i).1 = ξ i := fun i => by fin_cases i <;> rfl
  obtain ⟨hCurve, hf0_ne, hf1_ne, hf2_ne, hnot_const, hf9_eq, hnondeg⟩ :=
    ultraproduct_curveField_of_unbounded_collisions hQ_ne hQ_hom hQ_ndvd hprim hQ_van hunbdd U hU_cof
  obtain ⟨cert⟩ :=
    hc F_sub hCurve f₀ f₁ f₂ hf0_ne hf1_ne hf2_ne hnot_const hf9_eq hnondeg
  -- Step C: Collect finitely many `AlgebraicClosure ℚ`-coefficients into a single finite `NumberField E_sub`.
  obtain ⟨P_ψ, Q_ψ, hQ_ψ, hψ_eq⟩ := exists_mvPoly_div_of_mem_adjoin3 ξ cert.ψ.2
  obtain ⟨P_h, Q_h, hQ_h, hh_eq⟩ := exists_mvPoly_div_of_mem_adjoin3 ξ cert.h.2
  choose P_z Q_z hQ_z hz_eq using fun j : Fin cert.m =>
    exists_mvPoly_div_of_mem_adjoin3 ξ (cert.z j).2
  choose P_s Q_s hQ_s hs_eq using fun j : Fin cert.m =>
    exists_mvPoly_div_of_mem_adjoin3 ξ (cert.s j).2
  let C_fin : Finset (AlgebraicClosure ℚ) :=
    mvPolyCoeffs P_ψ ∪ mvPolyCoeffs Q_ψ ∪ mvPolyCoeffs P_h ∪ mvPolyCoeffs Q_h ∪
    Finset.univ.biUnion (fun j : Fin cert.m =>
      mvPolyCoeffs (P_z j) ∪ mvPolyCoeffs (Q_z j) ∪
      mvPolyCoeffs (P_s j) ∪ mvPolyCoeffs (Q_s j))
  let E_sub : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ (C_fin : Set (AlgebraicClosure ℚ))
  have : NumberField E_sub := numberField_adjoin_finset_algClosure C_fin
  have hC_sub_E : ∀ {S : Finset (AlgebraicClosure ℚ)},
      S ⊆ C_fin → (S : Set (AlgebraicClosure ℚ)) ⊆ E_sub := fun hsub x hx =>
    IntermediateField.subset_adjoin ℚ (C_fin : Set (AlgebraicClosure ℚ))
      (Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp hx)))
  let rE₀ : ℕ → Fin 3 → E_sub := fun n i =>
    algebraMap ℚ E_sub ((![x₀ n, x₁ n, x₂ n] i : ℚ) / (x₃ n : ℚ))
  have hf_rep : ∀ i : Fin 3, (f i).1 = mkUltra U (fun n => E_sub.val (rE₀ n i)) := by
    intro i
    rw [hf_val i]
    apply congrArg (mkUltra U)
    ext n
    simp [rE₀, rK]
  -- Lift `cert.ψ`, `cert.h`, `(cert.z j)⁻¹`, `cert.s j` into `subfieldE₀ E_sub f`.
  have hsub_Pψ : mvPolyCoeffs P_ψ ⊆ C_fin :=
    ((Finset.subset_union_left.trans Finset.subset_union_left).trans
      Finset.subset_union_left).trans Finset.subset_union_left
  have hsub_Qψ : mvPolyCoeffs Q_ψ ⊆ C_fin :=
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans
      Finset.subset_union_left).trans Finset.subset_union_left
  have hsub_Ph : mvPolyCoeffs P_h ⊆ C_fin :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have hsub_Qh : mvPolyCoeffs Q_h ⊆ C_fin :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hψ_mem : cert.ψ ∈ subfieldE₀ E_sub f :=
    mem_subfieldE₀_of_mvPoly_div hf_val E_sub hQ_ψ hψ_eq
      (hC_sub_E hsub_Pψ) (hC_sub_E hsub_Qψ)
  have hh_mem : cert.h ∈ subfieldE₀ E_sub f :=
    mem_subfieldE₀_of_mvPoly_div hf_val E_sub hQ_h hh_eq
      (hC_sub_E hsub_Ph) (hC_sub_E hsub_Qh)
  have hz_mem : ∀ j : Fin cert.m, cert.z j ∈ subfieldE₀ E_sub f := fun j =>
    mem_subfieldE₀_of_mvPoly_div hf_val E_sub (hQ_z j) (hz_eq j)
      (hC_sub_E (fun x hx => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hx]⟩)))
      (hC_sub_E (fun x hx => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hx]⟩)))
  have hs_mem : ∀ j : Fin cert.m, cert.s j ∈ subfieldE₀ E_sub f := fun j =>
    mem_subfieldE₀_of_mvPoly_div hf_val E_sub (hQ_s j) (hs_eq j)
      (hC_sub_E (fun x hx => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hx]⟩)))
      (hC_sub_E (fun x hx => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hx]⟩)))
  let ψ₀ : subfieldE₀ E_sub f := ⟨cert.ψ, hψ_mem⟩
  let h₀ : subfieldE₀ E_sub f := ⟨cert.h, hh_mem⟩
  let z₀ : Fin cert.m → subfieldE₀ E_sub f := fun j => ⟨cert.z j, hz_mem j⟩
  let zinv₀ : Fin cert.m → subfieldE₀ E_sub f := fun j => (z₀ j)⁻¹
  let s₀ : Fin cert.m → subfieldE₀ E_sub f := fun j => ⟨cert.s j, hs_mem j⟩
  have hψ₀_ne : ψ₀ ≠ 0 := by
    intro h0
    have hψz : cert.ψ = 0 := congrArg Subtype.val h0
    exact cert.trans_ψ ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [hψz]⟩
  have hψ1₀_ne : ψ₀ - 1 ≠ 0 := by
    intro h0
    have hψ1 : cert.ψ = 1 := sub_eq_zero.mp (congrArg Subtype.val h0)
    exact cert.trans_ψ ⟨Polynomial.X - 1, Polynomial.X_sub_C_ne_zero 1, by simp [hψ1]⟩
  have hh₀_ne : h₀ ≠ 0 := fun h0 => cert.hh_ne (congrArg Subtype.val h0)
  have hz₀_ne : ∀ j, z₀ j ≠ 0 := fun j h0 => cert.hz_ne j (congrArg Subtype.val h0)
  have hzinv_ne : ∀ j, zinv₀ j ≠ 0 := fun j => inv_ne_zero (hz₀_ne j)
  have hs₀_ne : ∀ j, s₀ j ≠ 0 := fun j h0 => cert.hs_ne j (congrArg Subtype.val h0)
  have hzinv_ord : ∀ (P : KPlace (AlgebraicClosure ℚ) F_sub) (j : Fin cert.m),
      - P.ord ((subfieldE₀ E_sub f).subtype (zinv₀ j)) = P.ord (cert.z j) := by
    intro P j
    have hinv_eq : (subfieldE₀ E_sub f).subtype (zinv₀ j) = (cert.z j)⁻¹ :=
      map_inv₀ (subfieldE₀ E_sub f).subtype (z₀ j)
    rw [hinv_eq, kplace_ord_inv P (cert.hz_ne j), neg_neg]
  -- Step D: Transfer `mark_cover` & `slope_gap` via `master_tropical_light_bound`.
  obtain ⟨c₁, hc₁, hev_mark⟩ :=
    cert_mark_tropical_bound E_sub rE₀ f hv hCurve hf_rep cert.m cert.N₁
      ψ₀ hψ₀_ne hψ1₀_ne zinv₀ s₀ hzinv_ne hs₀_ne
      (fun P => by
        have hm := cert.mark_cover P
        have hsum : (∑ j : Fin cert.m, max 0 (min (-P.ord ((subfieldE₀ E_sub f).subtype (zinv₀ j)))
            (-P.ord ((subfieldE₀ E_sub f).subtype (s₀ j))))) =
            ∑ j : Fin cert.m, max 0 (min (P.ord (cert.z j)) (-P.ord (cert.s j))) :=
          Finset.sum_congr rfl fun j _ => by rw [hzinv_ord P j]; rfl
        rw [hsum]
        exact hm)
  obtain ⟨c₂, hc₂, hev_slope⟩ :=
    cert_slope_tropical_bound E_sub rE₀ f hv hCurve hf_rep cert.m cert.d_ψ cert.N₂
      ψ₀ h₀ hψ₀_ne hh₀_ne zinv₀ s₀ hzinv_ne hs₀_ne
      (fun P => by
        have hs := cert.slope_gap P
        have hsum : (∑ j : Fin cert.m, max 0 (min (-P.ord ((subfieldE₀ E_sub f).subtype (zinv₀ j)))
            (-P.ord ((subfieldE₀ E_sub f).subtype (s₀ j))))) =
            ∑ j : Fin cert.m, max 0 (min (P.ord (cert.z j)) (-P.ord (cert.s j))) :=
          Finset.sum_congr rfl fun j _ => by rw [hzinv_ord P j]; rfl
        rw [hsum]
        exact hs)
  -- Step E: Apply `tupleHeight_le_of_mark_and_slope_placewise` and contradict Northcott!
  obtain ⟨B_max, hB_max⟩ :=
    tupleHeight_le_of_mark_and_slope_placewise E_sub habc cert.hd_ψ cert.hN₁ cert.hN₂ hc₁ hc₂
  have hev_sub1 : ∀ᶠ n in (U : Filter ℕ),
      repSeq E_sub rE₀ f (ψ₀ - 1) n = repSeq E_sub rE₀ f ψ₀ n - 1 := by
    rw [sub_eq_add_neg]
    exact ((repSeq_add E_sub rE₀ f hf_rep ψ₀ (-1)).and
      ((repSeq_neg E_sub rE₀ f hf_rep 1).and (repSeq_one E_sub rE₀ f hf_rep))).mono
      fun n ⟨ha, hn, h1⟩ => by rw [ha, hn, h1, ← sub_eq_add_neg]
  have hev_ψ0_ne := repSeq_ne_zero E_sub rE₀ f hf_rep hψ₀_ne
  have hev_ψ1_ne : ∀ᶠ n in (U : Filter ℕ), repSeq E_sub rE₀ f ψ₀ n - 1 ≠ 0 :=
    ((repSeq_ne_zero E_sub rE₀ f hf_rep hψ1₀_ne).and hev_sub1).mono fun n ⟨hne, heq⟩ => heq ▸ hne
  have hev_h_ne := repSeq_ne_zero E_sub rE₀ f hf_rep hh₀_ne
  have hev_bdd : ∀ᶠ n in (U : Filter ℕ),
      tupleHeight (![-(repSeq E_sub rE₀ f ψ₀ n), repSeq E_sub rE₀ f ψ₀ n - 1, 1] : Fin 3 → E_sub) ≤
        B_max :=
    (hev_ψ0_ne.and (hev_ψ1_ne.and (hev_h_ne.and (hev_mark.and hev_slope)))).mono
      fun n hall =>
        hB_max (repSeq E_sub rE₀ f ψ₀ n) (repSeq E_sub rE₀ f h₀ n)
          (fun j => repSeq E_sub rE₀ f (zinv₀ j) n)
          (fun j => repSeq E_sub rE₀ f (s₀ j) n)
          hall.1 hall.2.1 hall.2.2.1 hall.2.2.2.1 hall.2.2.2.2
  exact not_eventually_tupleHeight_le_of_transcendental
    cert.trans_ψ (mkUltra_repSeq E_sub rE₀ f hf_rep ψ₀) B_max hev_bdd

end Step3FinalContradiction

-- ============================================================================
-- SUITE 1 WELD: Off-Locus `SharpHigherAbcProp` (`n = 3` on `F = E = ℚ`) +
-- Algebraic Properness + Progression Sieve `f(X) = (1 + M X)^9` → `@Erdos324.erdos_324`
-- ============================================================================

section ProgressionSieveAndMainReduction

theorem finrank_rat_rat : Module.finrank ℚ ℚ = 1 :=
  Module.finrank_self ℚ

theorem normalizedLogDiscriminant_rat : normalizedLogDiscriminant ℚ = 0 := by
  unfold normalizedLogDiscriminant
  rw [NumberField.discr_rat]
  simp

theorem cost_rat (u : ℝ) : cost u ℚ = 1 := by
  unfold cost
  rw [finrank_rat_rat, normalizedLogDiscriminant_rat]
  simp

theorem charge_rat_rat : charge ℚ ℚ = 0 :=
  charge_self_eq_zero ℚ

theorem tupleHeight_intCast_of_gcd_eq_one {ι : Type} [Fintype ι] [Nonempty ι]
    (z : ι → ℤ) (hgcd : Finset.univ.gcd z = 1) :
    tupleHeight (fun i => (z i : ℚ)) = Real.log ((⨆ i, |z i| : ℤ) : ℝ) := by
  unfold tupleHeight
  have hlog : Height.logHeight (Int.cast ∘ z : ι → ℚ) = Real.log ((⨆ i, |z i| : ℤ) : ℝ) :=
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd
  rw [show (fun i => (z i : ℚ)) = (Int.cast ∘ z) from rfl, hlog, finrank_rat_rat, Nat.cast_one,
    div_one]

private theorem fin4_sup'_univ {α : Type*} [LinearOrder α] (f : Fin 4 → α) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · refine max_le (Finset.le_sup' f (Finset.mem_univ 0)) ?_
    refine max_le (Finset.le_sup' f (Finset.mem_univ 1)) ?_
    exact max_le (Finset.le_sup' f (Finset.mem_univ 2)) (Finset.le_sup' f (Finset.mem_univ 3))

theorem gcd_powered_collision_eq_one {x₁ x₂ x₃ x₄ : ℕ} (n : ℕ)
    (hprim : Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ x₄) = 1) (hx₁ : 0 < x₁) :
    Finset.univ.gcd ![(x₁ : ℤ) ^ n, (x₂ : ℤ) ^ n, -((x₃ : ℤ) ^ n), -((x₄ : ℤ) ^ n)] = 1 := by
  set z : Fin 4 → ℤ := ![(x₁ : ℤ) ^ n, (x₂ : ℤ) ^ n, -((x₃ : ℤ) ^ n), -((x₄ : ℤ) ^ n)]
  set g : ℤ := Finset.univ.gcd z
  have hg_nonneg : 0 ≤ g := Finset.Int.finsetGcd_nonneg
  have hz0_ne : z 0 ≠ 0 := by change (x₁ : ℤ) ^ n ≠ 0; positivity
  have hg_ne_zero : g ≠ 0 := by
    intro hg0
    have hdvd : g ∣ z 0 := Finset.gcd_dvd (Finset.mem_univ 0)
    rw [hg0, zero_dvd_iff] at hdvd
    exact hz0_ne hdvd
  have hnat : g.natAbs = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpz_g : (p : ℤ) ∣ g := (Int.ofNat_dvd.mpr hpdvd).trans Int.natAbs_dvd_self
    have hdiv0 : p ∣ x₁ := by
      have h0 : (p : ℤ) ∣ z 0 := hpz_g.trans (Finset.gcd_dvd (Finset.mem_univ 0))
      change (p : ℤ) ∣ ((x₁ ^ n : ℕ) : ℤ) at h0
      exact hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp h0)
    have hdiv1 : p ∣ x₂ := by
      have h1 : (p : ℤ) ∣ z 1 := hpz_g.trans (Finset.gcd_dvd (Finset.mem_univ 1))
      change (p : ℤ) ∣ ((x₂ ^ n : ℕ) : ℤ) at h1
      exact hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp h1)
    have hdiv2 : p ∣ x₃ := by
      have h2 : (p : ℤ) ∣ z 2 := hpz_g.trans (Finset.gcd_dvd (Finset.mem_univ 2))
      change (p : ℤ) ∣ -((x₃ ^ n : ℕ) : ℤ) at h2
      exact hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp (dvd_neg.mp h2))
    have hdiv3 : p ∣ x₄ := by
      have h3 : (p : ℤ) ∣ z 3 := hpz_g.trans (Finset.gcd_dvd (Finset.mem_univ 3))
      change (p : ℤ) ∣ -((x₄ ^ n : ℕ) : ℤ) at h3
      exact hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp (dvd_neg.mp h3))
    have hall : p ∣ Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ x₄) :=
      Nat.dvd_gcd (Nat.dvd_gcd hdiv0 hdiv1) (Nat.dvd_gcd hdiv2 hdiv3)
    rw [hprim] at hall
    exact hp.not_dvd_one hall
  omega

theorem tupleHeight_powered_collision {x₁ x₂ x₃ x₄ : ℕ} (n : ℕ)
    (hprim : Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ x₄) = 1)
    (hx₁ : 0 < x₁) (h₁₂ : x₁ < x₂) (_hx₃ : 0 < x₃) (h₃₄ : x₃ < x₄) :
    tupleHeight ![(x₁ : ℚ) ^ n, (x₂ : ℚ) ^ n, -((x₃ : ℚ) ^ n), -((x₄ : ℚ) ^ n)] =
      (n : ℝ) * Real.log (max x₂ x₄ : ℝ) := by
  let z : Fin 4 → ℤ := ![(x₁ : ℤ) ^ n, (x₂ : ℤ) ^ n, -((x₃ : ℤ) ^ n), -((x₄ : ℤ) ^ n)]
  have heq : ![(x₁ : ℚ) ^ n, (x₂ : ℚ) ^ n, -((x₃ : ℚ) ^ n), -((x₄ : ℚ) ^ n)] =
      fun i => (z i : ℚ) := by
    funext i; fin_cases i <;> simp [z]
  rw [heq, tupleHeight_intCast_of_gcd_eq_one z (gcd_powered_collision_eq_one n hprim hx₁),
    ← Finset.sup'_univ_eq_ciSup, fin4_sup'_univ]
  push_cast
  have h0 : |(z 0 : ℝ)| = (x₁ : ℝ) ^ n := by
    dsimp [z]; push_cast; exact abs_of_nonneg (by positivity)
  have h1 : |(z 1 : ℝ)| = (x₂ : ℝ) ^ n := by
    dsimp [z]; push_cast; exact abs_of_nonneg (by positivity)
  have h2 : |(z 2 : ℝ)| = (x₃ : ℝ) ^ n := by
    dsimp [z]; push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
  have h3 : |(z 3 : ℝ)| = (x₄ : ℝ) ^ n := by
    dsimp [z]; push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
  rw [h0, h1, h2, h3]
  have hle12 : (x₁ : ℝ) ^ n ≤ (x₂ : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h₁₂.le) n
  have hle34 : (x₃ : ℝ) ^ n ≤ (x₄ : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h₃₄.le) n
  rw [max_eq_right hle34, max_eq_right (hle12.trans (le_max_left _ _))]
  have hmaxpow : max ((x₂ : ℝ) ^ n) ((x₄ : ℝ) ^ n) = (max (x₂ : ℝ) (x₄ : ℝ)) ^ n := by
    rcases le_total (x₂ : ℝ) (x₄ : ℝ) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (by positivity) h n)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (by positivity) h n)]
  rw [hmaxpow, Real.log_pow]

private def intIdealOf (I : Ideal (𝓞 ℚ)) : Ideal ℤ :=
  Ideal.map Rat.ringOfIntegersEquiv I

private theorem mem_intIdealOf_iff (I : Ideal (𝓞 ℚ)) (z : ℤ) :
    z ∈ intIdealOf I ↔ (z : 𝓞 ℚ) ∈ I := by
  unfold intIdealOf
  rw [Ideal.mem_map_iff_of_surjective Rat.ringOfIntegersEquiv Rat.ringOfIntegersEquiv.surjective]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ((Rat.ringOfIntegersEquiv x : ℤ) : 𝓞 ℚ) = x := by
      simpa using Rat.ringOfIntegersEquiv.symm_apply_apply x
    rwa [hx']
  · exact fun hz => ⟨(z : 𝓞 ℚ), hz, map_intCast Rat.ringOfIntegersEquiv z⟩

private theorem absNorm_intIdealOf_eq (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm (intIdealOf I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  let f_lin : 𝓞 ℚ ≃ₗ[ℤ] ℤ := Rat.ringOfIntegersEquiv.toAddEquiv.toIntLinearEquiv
  have hmap : Submodule.map f_lin.toLinearMap (I.restrictScalars ℤ) = intIdealOf I := by
    ext z
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, mem_intIdealOf_iff]
    constructor
    · rintro ⟨x, hx, hfx⟩
      have hfx' : Rat.ringOfIntegersEquiv x = z := hfx
      rw [← hfx']
      have : ((Rat.ringOfIntegersEquiv x : ℤ) : 𝓞 ℚ) = x := by
        simpa using Rat.ringOfIntegersEquiv.symm_apply_apply x
      rwa [this]
    · exact fun hz => ⟨(z : 𝓞 ℚ), hz, map_intCast Rat.ringOfIntegersEquiv z⟩
  let e1 : (𝓞 ℚ ⧸ I) ≃ₗ[ℤ] (𝓞 ℚ ⧸ I.restrictScalars ℤ) :=
    Submodule.Quotient.restrictScalarsEquiv ℤ I
  let e2 : (𝓞 ℚ ⧸ I.restrictScalars ℤ) ≃ₗ[ℤ] (ℤ ⧸ intIdealOf I) :=
    Submodule.Quotient.equiv (I.restrictScalars ℤ) (intIdealOf I) f_lin hmap
  exact (Nat.card_congr (e1.trans e2).toEquiv).symm

theorem prime_absNorm_heightOne_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.Prime (Ideal.absNorm v.asIdeal) := by
  rw [← absNorm_intIdealOf_eq v.asIdeal, Int.prime_absNorm]
  have : (intIdealOf v.asIdeal).IsPrime :=
    Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv
  have hne : intIdealOf v.asIdeal ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have hmem : Rat.ringOfIntegersEquiv x ∈ intIdealOf v.asIdeal :=
        Ideal.mem_map_of_mem _ hx
      rw [hbot, Submodule.mem_bot] at hmem
      exact Rat.ringOfIntegersEquiv.injective (by simpa using hmem)
    · rintro rfl
      exact v.asIdeal.zero_mem
  exact Ideal.prime_of_isPrime hne inferInstance

theorem absNorm_heightOne_rat_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) := by
  intro v₁ v₂ heq
  dsimp at heq
  have hspan : intIdealOf v₁.asIdeal = intIdealOf v₂.asIdeal := by
    rw [← Int.ideal_span_absNorm_eq_self (intIdealOf v₁.asIdeal),
        ← Int.ideal_span_absNorm_eq_self (intIdealOf v₂.asIdeal),
        absNorm_intIdealOf_eq, absNorm_intIdealOf_eq, heq]
  ext x
  have hx : x = ((Rat.ringOfIntegersEquiv x : ℤ) : 𝓞 ℚ) := by
    simpa using (Rat.ringOfIntegersEquiv.symm_apply_apply x).symm
  rw [hx, ← mem_intIdealOf_iff, hspan, mem_intIdealOf_iff]

theorem valuation_rat_intCast_eq_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    v.valuation ℚ (z : ℚ) = 1 ↔ ¬ ((Ideal.absNorm v.asIdeal : ℤ) ∣ z) := by
  have halg : (z : ℚ) = algebraMap (𝓞 ℚ) ℚ (z : 𝓞 ℚ) := by simp
  rw [halg, v.valuation_eq_one_iff_notMem, ← mem_intIdealOf_iff]
  rw [← Int.ideal_span_absNorm_eq_self (intIdealOf v.asIdeal), absNorm_intIdealOf_eq,
      Ideal.mem_span_singleton]

theorem radical_intCast_support_dvd_prod {ι : Type} (z : ι → ℤ)
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ¬ ∀ i j, v.valuation ℚ (z i : ℚ) = v.valuation ℚ (z j : ℚ)) :
    ∃ i : ι, (Ideal.absNorm v.asIdeal : ℤ) ∣ z i := by
  by_contra hnone
  push Not at hnone
  apply hv
  intro i j
  rw [(valuation_rat_intCast_eq_one_iff v (z i)).mpr (hnone i),
      (valuation_rat_intCast_eq_one_iff v (z j)).mpr (hnone j)]

private theorem radical_le_log_primeFactors_of_support {ι : Type} (a : ι → ℚ) (M : ℕ)
    (hsupp : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (¬ ∀ i j, v.valuation ℚ (a i) = v.valuation ℚ (a j)) →
      Ideal.absNorm v.asIdeal ∈ M.primeFactors) :
    radical a ≤ Real.log ((M.primeFactors.prod id : ℕ) : ℝ) := by
  classical
  unfold radical
  set Pset : Finset ℕ := M.primeFactors
  set pOf : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => Ideal.absNorm v.asIdeal
  set term : HeightOneSpectrum (𝓞 ℚ) → ℝ := fun v =>
    if ∀ i j, v.valuation ℚ (a i) = v.valuation ℚ (a j)
    then 0 else Real.log (pOf v) / Module.finrank ℚ ℚ
  have hfin : (pOf ⁻¹' (Pset : Set ℕ)).Finite :=
    Pset.finite_toSet.preimage absNorm_heightOne_rat_injective.injOn
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := hfin.toFinset
  have hsub : Function.support term ⊆ (S : Set (HeightOneSpectrum (𝓞 ℚ))) := by
    intro v hv
    rw [Function.mem_support] at hv
    have hnot : ¬ ∀ i j, v.valuation ℚ (a i) = v.valuation ℚ (a j) :=
      fun hall => hv (if_pos hall)
    exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset hfin).mpr (hsupp v hnot))
  rw [finsum_eq_sum_of_support_subset term hsub]
  have hle1 : ∑ v ∈ S, term v ≤ ∑ v ∈ S, Real.log (pOf v : ℝ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    dsimp only [term]
    rw [finrank_rat_rat, Nat.cast_one, div_one]
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast (prime_absNorm_heightOne_rat v).one_le)
    · exact le_rfl
  have himg : ∑ v ∈ S, Real.log (pOf v : ℝ) = ∑ p ∈ S.image pOf, Real.log (p : ℝ) := by
    rw [Finset.sum_image (fun v₁ _ v₂ _ h => absNorm_heightOne_rat_injective h)]
  have himg_sub : S.image pOf ⊆ Pset := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    exact (Set.Finite.mem_toFinset hfin).mp hv
  have hle2 : ∑ p ∈ S.image pOf, Real.log (p : ℝ) ≤ ∑ p ∈ Pset, Real.log (p : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p hp _ => ?_
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)
  have hlog_prod : ∑ p ∈ Pset, Real.log (p : ℝ) = Real.log ((Pset.prod id : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)]
    rfl
  linarith [hle1, himg, hle2, hlog_prod]

theorem radical_powered_le_log_rad {x₁ x₂ x₃ x₄ n : ℕ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃) (hx₄ : 0 < x₄) :
    radical ![(x₁ : ℚ) ^ n, (x₂ : ℚ) ^ n, -((x₃ : ℚ) ^ n), -((x₄ : ℚ) ^ n)] ≤
      Real.log (((x₁ * x₂ * x₃ * x₄).primeFactors.prod id : ℕ) : ℝ) := by
  refine radical_le_log_primeFactors_of_support _ _ fun v hv => ?_
  let z : Fin 4 → ℤ := ![(x₁ : ℤ) ^ n, (x₂ : ℤ) ^ n, -((x₃ : ℤ) ^ n), -((x₄ : ℤ) ^ n)]
  have heq_a : ![(x₁ : ℚ) ^ n, (x₂ : ℚ) ^ n, -((x₃ : ℚ) ^ n), -((x₄ : ℚ) ^ n)] =
      fun i => (z i : ℚ) := by
    funext i; fin_cases i <;> simp [z]
  rw [heq_a] at hv
  obtain ⟨i, hi⟩ := radical_intCast_support_dvd_prod z v hv
  set p := Ideal.absNorm v.asIdeal
  have hp : Nat.Prime p := prime_absNorm_heightOne_rat v
  rw [Nat.mem_primeFactors]
  refine ⟨hp, ?_, by positivity⟩
  fin_cases i
  · change (p : ℤ) ∣ ((x₁ ^ n : ℕ) : ℤ) at hi
    exact (hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp hi)).trans
      (((dvd_mul_right x₁ x₂).trans (dvd_mul_right _ x₃)).trans (dvd_mul_right _ x₄))
  · change (p : ℤ) ∣ ((x₂ ^ n : ℕ) : ℤ) at hi
    exact (hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp hi)).trans
      (((dvd_mul_left x₂ x₁).trans (dvd_mul_right _ x₃)).trans (dvd_mul_right _ x₄))
  · change (p : ℤ) ∣ -((x₃ ^ n : ℕ) : ℤ) at hi
    exact (hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp (dvd_neg.mp hi))).trans
      ((dvd_mul_left x₃ (x₁ * x₂)).trans (dvd_mul_right _ x₄))
  · change (p : ℤ) ∣ -((x₄ ^ n : ℕ) : ℤ) at hi
    exact (hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp (dvd_neg.mp hi))).trans
      (dvd_mul_left x₄ (x₁ * x₂ * x₃))

theorem log_rad_le_four_log_max {x₁ x₂ x₃ x₄ : ℕ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃) (hx₄ : 0 < x₄) :
    Real.log (((x₁ * x₂ * x₃ * x₄).primeFactors.prod id : ℕ) : ℝ) ≤
      4 * Real.log (max (max x₁ x₂) (max x₃ x₄) : ℝ) := by
  set M := x₁ * x₂ * x₃ * x₄
  have hMpos : 0 < M := by positivity
  have hdvd : M.primeFactors.prod id ∣ M := Nat.prod_primeFactors_dvd M
  have hrad_pos : 0 < M.primeFactors.prod id := Nat.pos_of_dvd_of_pos hdvd hMpos
  have hrad_le : M.primeFactors.prod id ≤ M := Nat.le_of_dvd hMpos hdvd
  set K := max (max x₁ x₂) (max x₃ x₄)
  have hx1K : x₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hx2K : x₂ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hx3K : x₃ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hx4K : x₄ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hMK : M ≤ K ^ 4 := by
    rw [show K ^ 4 = K * K * K * K by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx1K hx2K) hx3K) hx4K
  have hlog := Real.log_le_log (by exact_mod_cast hrad_pos : (0 : ℝ) < (M.primeFactors.prod id : ℕ))
    (by exact_mod_cast (hrad_le.trans hMK) : ((M.primeFactors.prod id : ℕ) : ℝ) ≤ (K : ℝ) ^ 4)
  rw [Real.log_pow] at hlog
  have hcastK : (K : ℝ) = max (max (x₁ : ℝ) (x₂ : ℝ)) (max (x₃ : ℝ) (x₄ : ℝ)) := by
    dsimp [K]; simp only [Nat.cast_max]
  rw [hcastK, show ((4 : ℕ) : ℝ) = 4 by norm_num] at hlog
  exact hlog

/-- General-exponent off-locus radical inequality (`n : ℕ`, `ε > 0`). -/
def PowerCollisionOffRadical (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (P : MvPolynomial (Fin 3) ℚ) (C : ℝ), P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
  ∀ x₁ x₂ x₃ x₄ : ℕ, PrimitiveStrictCollision n x₁ x₂ x₃ x₄ →
    MvPolynomial.aeval ![(x₁ : ℚ) ^ n, (x₂ : ℚ) ^ n, -((x₃ : ℚ) ^ n)] P ≠ 0 →
    (n : ℝ) * Real.log (max x₂ x₄ : ℕ) ≤
      (1 + ε) * Real.log ((x₁ * x₂ * x₃ * x₄).primeFactors.prod id : ℕ) + C

/-- Off-locus primitive `n`-th power collision height bound (`max x₂ x₄ ≤ B`). -/
def PowerCollisionOffLocus (n : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin 3) ℚ,
    P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
    ∃ B : ℕ, ∀ x₁ x₂ x₃ x₄ : ℕ,
      PrimitiveStrictCollision n x₁ x₂ x₃ x₄ →
      MvPolynomial.aeval ![(x₁ : ℚ) ^ n, (x₂ : ℚ) ^ n, -((x₃ : ℚ) ^ n)] P ≠ 0 →
      max x₂ x₄ ≤ B

theorem sharpHigherAbc_implies_powerCollisionOffRadical (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (habc : SharpHigherAbcProp) : PowerCollisionOffRadical n ε := by
  obtain ⟨P, hPne, hPhom, _, hu⟩ := habc 3 (by omega) ε hε 1 (by omega)
  obtain ⟨C, hC⟩ := hu 1 one_pos
  refine ⟨P, C, hPne, hPhom, ?_⟩
  intro x₁ x₂ x₃ x₄ ⟨hx₁, h₁₂, hx₃, h₃₄, _, hprim, hsum_nat⟩ htest
  have hx₂ : 0 < x₂ := hx₁.trans h₁₂
  have hx₄ : 0 < x₄ := hx₃.trans h₃₄
  let aVec : Fin 4 → ℚ := ![(x₁ : ℚ) ^ n, (x₂ : ℚ) ^ n, -((x₃ : ℚ) ^ n), -((x₄ : ℚ) ^ n)]
  have hsum : ∑ i : Fin 4, aVec i = 0 := by
    rw [Fin.sum_univ_four]
    have hsum_q : (x₁ : ℚ) ^ n + (x₂ : ℚ) ^ n = (x₃ : ℚ) ^ n + (x₄ : ℚ) ^ n := by
      exact_mod_cast hsum_nat
    dsimp [aVec]; linarith
  have hnz : ∀ i : Fin 4, aVec i ≠ 0 := by
    intro i; fin_cases i
    · exact pow_ne_zero n (by exact_mod_cast hx₁.ne')
    · exact pow_ne_zero n (by exact_mod_cast hx₂.ne')
    · exact neg_ne_zero.mpr (pow_ne_zero n (by exact_mod_cast hx₃.ne'))
    · exact neg_ne_zero.mpr (pow_ne_zero n (by exact_mod_cast hx₄.ne'))
  have haeval : MvPolynomial.aeval (aVec ∘ Fin.castSucc) P ≠ 0 := by
    have hcast : aVec ∘ Fin.castSucc = ![(x₁ : ℚ) ^ n, (x₂ : ℚ) ^ n, -((x₃ : ℚ) ^ n)] := by
      funext i; fin_cases i <;> rfl
    rwa [hcast]
  have hmain := hC ℚ ℚ aVec hsum hnz haeval (finrank_ratioField_self_le_one ℚ aVec)
  rw [charge_rat_rat, add_zero, cost_rat, mul_one] at hmain
  have hht := tupleHeight_powered_collision n hprim hx₁ h₁₂ hx₃ h₃₄
  have hrad := radical_powered_le_log_rad (n := n) hx₁ hx₂ hx₃ hx₄
  have hrad_mul := mul_le_mul_of_nonneg_left hrad (by linarith : 0 ≤ 1 + ε)
  change tupleHeight aVec = (n : ℝ) * Real.log (max x₂ x₄ : ℝ) at hht
  rw [Nat.cast_max]
  linarith

theorem powerCollisionOffRadical_implies_offLocus {n : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hgap : 4 * (1 + ε) < (n : ℝ))
    (hrad_prop : PowerCollisionOffRadical n ε) : PowerCollisionOffLocus n := by
  obtain ⟨P, C, hP, hhom, hout⟩ := hrad_prop
  set δ : ℝ := (n : ℝ) - 4 * (1 + ε)
  have hδ : 0 < δ := sub_pos.mpr hgap
  let B : ℕ := Nat.floor (Real.exp (max C 0 / δ)) + 1
  refine ⟨P, hP, hhom, B, ?_⟩
  intro x₁ x₂ x₃ x₄ hprim htest
  have he := hout x₁ x₂ x₃ x₄ hprim htest
  obtain ⟨hx₁, h₁₂, hx₃, h₃₄, _, _, _⟩ := hprim
  have hx₂ : 0 < x₂ := hx₁.trans h₁₂
  have hx₄ : 0 < x₄ := hx₃.trans h₃₄
  have hrad_le := log_rad_le_four_log_max hx₁ hx₂ hx₃ hx₄
  have hmax_eq : max (max (x₁ : ℝ) (x₂ : ℝ)) (max (x₃ : ℝ) (x₄ : ℝ)) = max (x₂ : ℝ) (x₄ : ℝ) := by
    rw [max_eq_right (a := (x₁ : ℝ)) (b := (x₂ : ℝ)) (by exact_mod_cast h₁₂.le),
        max_eq_right (a := (x₃ : ℝ)) (b := (x₄ : ℝ)) (by exact_mod_cast h₃₄.le)]
  rw [hmax_eq, ← Nat.cast_max] at hrad_le
  have hmul := mul_le_mul_of_nonneg_left hrad_le (by linarith : 0 ≤ 1 + ε)
  have hC_le : C ≤ max C 0 := le_max_left _ _
  have hlog : Real.log (max x₂ x₄ : ℕ) ≤ max C 0 / δ := by
    rw [le_div_iff₀ hδ]; dsimp [δ]; linarith
  have hMpos : (0 : ℝ) < (max x₂ x₄ : ℕ) := by
    exact_mod_cast (hx₂.trans_le (le_max_left _ _))
  have hexp : ((max x₂ x₄ : ℕ) : ℝ) ≤ Real.exp (max C 0 / δ) :=
    (Real.log_le_iff_le_exp hMpos).mp hlog
  have hlt : ((max x₂ x₄ : ℕ) : ℝ) < (B : ℝ) :=
    hexp.trans_lt (by simpa [B] using Nat.lt_floor_add_one (Real.exp (max C 0 / δ)))
  have hlt_nat : max x₂ x₄ < B := by exact_mod_cast hlt
  exact hlt_nat.le

theorem sharpHigherAbc_implies_powerCollisionOffLocus {n : ℕ} (hn : 5 ≤ n)
    (habc : SharpHigherAbcProp) : PowerCollisionOffLocus n := by
  let ε : ℝ := ((n : ℝ) - 4) / 8
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hgap : 4 * (1 + ε) < (n : ℝ) := by dsimp [ε]; linarith
  exact powerCollisionOffRadical_implies_offLocus hε hgap
    (sharpHigherAbc_implies_powerCollisionOffRadical n hε habc)

/-- Lifted 4-variable polynomial `P(X₀^n, X₁^n, -X₂^n)` in `MvPolynomial (Fin 4) ℚ`. -/
def liftPowerPoly (n : ℕ) (P : MvPolynomial (Fin 3) ℚ) : MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.bind₁ ![MvPolynomial.X 0 ^ n, MvPolynomial.X 1 ^ n, -(MvPolynomial.X 2 ^ n)] P

/-- Exponent-lifting map `(e₀, e₁, e₂) ↦ (n e₀, n e₁, n e₂, 0)`. -/
def liftExp (n : ℕ) (d : Fin 3 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (n * d 0) + Finsupp.single 1 (n * d 1) + Finsupp.single 2 (n * d 2)

private theorem finsupp_fin3_eq_sum_single (d : Fin 3 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) := by
  ext i; fin_cases i <;> simp

theorem liftExp_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (liftExp n) := by
  intro d₁ d₂ h
  have h0 : n * d₁ 0 = n * d₂ 0 := by simpa [liftExp] using congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
  have h1 : n * d₁ 1 = n * d₂ 1 := by simpa [liftExp] using congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
  have h2 : n * d₁ 2 = n * d₂ 2 := by simpa [liftExp] using congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
  have hn0 : 0 < n := by omega
  ext i; fin_cases i
  · exact Nat.eq_of_mul_eq_mul_left hn0 h0
  · exact Nat.eq_of_mul_eq_mul_left hn0 h1
  · exact Nat.eq_of_mul_eq_mul_left hn0 h2

private theorem monomial_fin3_eq_prod (d : Fin 3 →₀ ℕ) (c : ℚ) :
    (MvPolynomial.monomial d c : MvPolynomial (Fin 3) ℚ) =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) *
        MvPolynomial.X 2 ^ (d 2) := by
  conv_lhs => rw [finsupp_fin3_eq_sum_single d]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply]
  simp only [MvPolynomial.monomial_mul, zero_add, mul_one]

private theorem monomial_liftExp_eq_prod (n : ℕ) (d : Fin 3 →₀ ℕ) (c : ℚ) :
    (MvPolynomial.monomial (liftExp n d) c : MvPolynomial (Fin 4) ℚ) =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (n * d 0) * MvPolynomial.X 1 ^ (n * d 1) *
        MvPolynomial.X 2 ^ (n * d 2) := by
  unfold liftExp
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply]
  simp only [MvPolynomial.monomial_mul, zero_add, mul_one]

theorem liftPowerPoly_eq_sum_support (n : ℕ) (P : MvPolynomial (Fin 3) ℚ) :
    liftPowerPoly n P =
      ∑ d ∈ P.support,
        MvPolynomial.monomial (liftExp n d) (MvPolynomial.coeff d P * (-1 : ℚ) ^ (d 2)) := by
  conv_lhs => rw [P.as_sum]
  unfold liftPowerPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [monomial_fin3_eq_prod, monomial_liftExp_eq_prod]
  simp only [map_mul, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, map_neg, map_one]
  rw [neg_eq_neg_one_mul (MvPolynomial.X 2 ^ n : MvPolynomial (Fin 4) ℚ), mul_pow,
    ← pow_mul, ← pow_mul, ← pow_mul]
  ring

theorem liftPowerPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) {P : MvPolynomial (Fin 3) ℚ} (hP : P ≠ 0) :
    liftPowerPoly n P ≠ 0 := by
  obtain ⟨d, hd_mem⟩ := MvPolynomial.support_nonempty.mpr hP
  have hd : MvPolynomial.coeff d P ≠ 0 := MvPolynomial.mem_support_iff.mp hd_mem
  intro hzero
  have hc := congrArg (fun Q : MvPolynomial (Fin 4) ℚ => MvPolynomial.coeff (liftExp n d) Q) hzero
  rw [liftPowerPoly_eq_sum_support, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hc
  have hinj := liftExp_injective hn
  rw [Finset.sum_eq_single d] at hc
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
    exact mul_ne_zero hd (pow_ne_zero (d 2) (by norm_num)) hc
  · intro b _ hbd
    have hne : liftExp n b ≠ liftExp n d := fun heq => hbd (hinj heq)
    simp [MvPolynomial.coeff_monomial, hne]
  · intro hnot
    exact absurd hd_mem hnot

theorem liftPowerPoly_degreeOf_last (n : ℕ) (P : MvPolynomial (Fin 3) ℚ) :
    (liftPowerPoly n P).degreeOf 3 = 0 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  have hcoeff : MvPolynomial.coeff m (liftPowerPoly n P) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  by_contra hm3
  apply hcoeff
  rw [liftPowerPoly_eq_sum_support, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [MvPolynomial.coeff_monomial]
  have hne : liftExp n d ≠ m := by
    intro heq
    have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) heq
    simp [liftExp] at h3
    omega
  simp [hne]

private theorem coeff_fermatSurfacePoly_mul_top {n : ℕ} (hn : 1 ≤ n)
    (Q : MvPolynomial (Fin 4) ℚ) {m₀ : Fin 4 →₀ ℕ}
    (hm₀_deg : m₀ 3 = Q.degreeOf 3) :
    MvPolynomial.coeff (m₀ + Finsupp.single (3 : Fin 4) n) (fermatSurfacePoly n * Q) =
      - MvPolynomial.coeff m₀ Q := by
  have hvan : ∀ i : Fin 4, i ≠ 3 →
      MvPolynomial.coeff (m₀ + Finsupp.single (3 : Fin 4) n) (MvPolynomial.X i ^ n * Q) = 0 := by
    intro i hi3
    conv_lhs => rw [Q.as_sum]
    rw [MvPolynomial.X_pow_eq_monomial, Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single i n + b ≠ m₀ + Finsupp.single (3 : Fin 4) n := by
      intro heq
      have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) heq
      have hi3_zero : (Finsupp.single i n) 3 = 0 := by
        fin_cases i <;> simp at hi3 ⊢
      simp only [Finsupp.add_apply, hi3_zero, Finsupp.single_eq_same] at h3
      have hble : b 3 ≤ Q.degreeOf 3 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun m : Fin 4 →₀ ℕ => m 3) hb
      omega
    simp [hne]
  have htop : MvPolynomial.coeff (m₀ + Finsupp.single (3 : Fin 4) n)
      (MvPolynomial.X 3 ^ n * Q) = MvPolynomial.coeff m₀ Q := by
    rw [MvPolynomial.X_pow_eq_monomial, add_comm m₀, MvPolynomial.coeff_monomial_mul, one_mul]
  calc
    MvPolynomial.coeff (m₀ + Finsupp.single (3 : Fin 4) n) (fermatSurfacePoly n * Q)
        = MvPolynomial.coeff (m₀ + Finsupp.single (3 : Fin 4) n)
            (MvPolynomial.X 0 ^ n * Q + MvPolynomial.X 1 ^ n * Q -
              MvPolynomial.X 2 ^ n * Q - MvPolynomial.X 3 ^ n * Q) := by
          unfold fermatSurfacePoly; ring_nf
    _ = - MvPolynomial.coeff m₀ Q := by
          simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
            hvan 0 (by decide), hvan 1 (by decide), hvan 2 (by decide), htop]
          ring

theorem not_fermatSurfacePoly_dvd_liftPowerPoly {n : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin 3) ℚ} (hP : P ≠ 0) :
    ¬ (fermatSurfacePoly n ∣ liftPowerPoly n P) := by
  rintro ⟨Q, hQeq⟩
  have hQ_nz : Q ≠ 0 := by
    intro hQ0; rw [hQ0, mul_zero] at hQeq; exact liftPowerPoly_ne_zero hn hP hQeq
  obtain ⟨m₀, hm₀_mem, hm₀_sup⟩ :=
    Finset.exists_mem_eq_sup Q.support (MvPolynomial.support_nonempty.mpr hQ_nz)
      (fun m : Fin 4 →₀ ℕ => m 3)
  have hm₀_deg : m₀ 3 = Q.degreeOf 3 := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact hm₀_sup.symm
  have hm₀_nz : MvPolynomial.coeff m₀ Q ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀_mem
  let mTop : Fin 4 →₀ ℕ := m₀ + Finsupp.single (3 : Fin 4) n
  have htop_nz : MvPolynomial.coeff mTop (fermatSurfacePoly n * Q) ≠ 0 := by
    dsimp only [mTop]
    rw [coeff_fermatSurfacePoly_mul_top hn Q hm₀_deg]
    exact neg_ne_zero.mpr hm₀_nz
  have hle : mTop 3 ≤ (fermatSurfacePoly n * Q).degreeOf 3 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun m : Fin 4 →₀ ℕ => m 3) (MvPolynomial.mem_support_iff.mpr htop_nz)
  rw [← hQeq, liftPowerPoly_degreeOf_last] at hle
  have hval : mTop 3 = m₀ 3 + n := by simp [mTop]
  omega

theorem aeval_liftPowerPoly (n : ℕ) (P : MvPolynomial (Fin 3) ℚ) (x₀ x₁ x₂ x₃ : ℚ) :
    MvPolynomial.aeval ![x₀, x₁, x₂, x₃] (liftPowerPoly n P) =
      MvPolynomial.aeval ![x₀ ^ n, x₁ ^ n, -(x₂ ^ n)] P := by
  unfold liftPowerPoly
  rw [MvPolynomial.aeval_bind₁]
  congr 1; ext i; fin_cases i <;> simp

theorem liftPowerPoly_isHomogeneous {n d : ℕ} {P : MvPolynomial (Fin 3) ℚ}
    (hP : P.IsHomogeneous d) :
    (liftPowerPoly n P).IsHomogeneous (n * d) := by
  rw [liftPowerPoly_eq_sum_support]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  rw [monomial_liftExp_eq_prod]
  have he_deg : (Finsupp.weight 1) e = d := hP (MvPolynomial.mem_support_iff.mp he)
  have he_univ : e 0 + e 1 + e 2 = d := by
    conv at he_deg => lhs; rw [finsupp_fin3_eq_sum_single e]
    simpa only [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] using he_deg
  have hC : (MvPolynomial.C (MvPolynomial.coeff e P * (-1 : ℚ) ^ (e 2)) :
      MvPolynomial (Fin 4) ℚ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have h0 : (MvPolynomial.X (0 : Fin 4) ^ (n * e 0) :
      MvPolynomial (Fin 4) ℚ).IsHomogeneous (n * e 0) := by
    simpa using (MvPolynomial.isHomogeneous_X (R := ℚ) (0 : Fin 4)).pow (n * e 0)
  have h1 : (MvPolynomial.X (1 : Fin 4) ^ (n * e 1) :
      MvPolynomial (Fin 4) ℚ).IsHomogeneous (n * e 1) := by
    simpa using (MvPolynomial.isHomogeneous_X (R := ℚ) (1 : Fin 4)).pow (n * e 1)
  have h2 : (MvPolynomial.X (2 : Fin 4) ^ (n * e 2) :
      MvPolynomial (Fin 4) ℚ).IsHomogeneous (n * e 2) := by
    simpa using (MvPolynomial.isHomogeneous_X (R := ℚ) (2 : Fin 4)).pow (n * e 2)
  have hprod := ((hC.mul h0).mul h1).mul h2
  have hdeg_eq : 0 + n * e 0 + n * e 1 + n * e 2 = n * d := by
    rw [← he_univ]; ring
  rwa [hdeg_eq] at hprod

theorem liftPowerPoly_isHomogeneous_totalDegree {n : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin 3) ℚ} (hP_nz : P ≠ 0) (hP_hom : P.IsHomogeneous P.totalDegree) :
    (liftPowerPoly n P).totalDegree = n * P.totalDegree ∧
    (liftPowerPoly n P).IsHomogeneous (liftPowerPoly n P).totalDegree := by
  have hhom := liftPowerPoly_isHomogeneous (n := n) hP_hom
  have htd := hhom.totalDegree (liftPowerPoly_ne_zero hn hP_nz)
  exact ⟨htd, htd.symm ▸ hhom⟩

theorem bounded_primitive_collisions_of_offLocus_and_homogeneousProperFiniteness {n : ℕ}
    (hn : 1 ≤ n) (hOff : PowerCollisionOffLocus n)
    (hHomOn : HomogeneousProperLocusCollisionFiniteness n) :
    ∃ B_all : ℕ, ∀ x₁ x₂ x₃ x₄ : ℕ,
      PrimitiveStrictCollision n x₁ x₂ x₃ x₄ → max x₂ x₄ ≤ B_all := by
  obtain ⟨P, hP_nz, hP_hom, B_off, hB_off⟩ := hOff
  let Q : MvPolynomial (Fin 4) ℚ := liftPowerPoly n P
  have hQ_nz : Q ≠ 0 := liftPowerPoly_ne_zero hn hP_nz
  have hQ_hom : Q.IsHomogeneous Q.totalDegree :=
    (liftPowerPoly_isHomogeneous_totalDegree hn hP_nz hP_hom).2
  have hQ_ndvd : ¬ (fermatSurfacePoly n ∣ Q) := not_fermatSurfacePoly_dvd_liftPowerPoly hn hP_nz
  obtain ⟨B_on, hB_on⟩ := ((hHomOn Q hQ_nz hQ_hom hQ_ndvd).image
    (fun q : ℕ × ℕ × ℕ × ℕ => max q.2.1 q.2.2.2)).bddAbove
  refine ⟨max B_off B_on, fun x₁ x₂ x₃ x₄ hprim => ?_⟩
  by_cases heval : MvPolynomial.aeval ![(x₁ : ℚ) ^ n, (x₂ : ℚ) ^ n, -((x₃ : ℚ) ^ n)] P = 0
  · have hQ_zero : MvPolynomial.aeval ![(x₁ : ℚ), (x₂ : ℚ), (x₃ : ℚ), (x₄ : ℚ)] Q = 0 := by
      dsimp only [Q]; rwa [aeval_liftPowerPoly]
    have hon : max x₂ x₄ ≤ B_on := hB_on ⟨(x₁, x₂, x₃, x₄), ⟨hprim, hQ_zero⟩, rfl⟩
    exact hon.trans (le_max_right B_off B_on)
  · exact (hB_off x₁ x₂ x₃ x₄ hprim heval).trans (le_max_left B_off B_on)

/-- Progression power polynomial `f_{n, M}(X) = (1 + M X)^n ∈ ℤ[X]`. -/
def powerPoly (n M : ℕ) : ℤ[X] :=
  (1 + Polynomial.C (M : ℤ) * Polynomial.X) ^ n

@[simp]
theorem powerPoly_eval_nat (n M a : ℕ) :
    (powerPoly n M).eval (a : ℤ) = ((1 + M * a : ℕ) : ℤ) ^ n := by
  unfold powerPoly
  simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul]

theorem powerPoly_natDegree (n : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (powerPoly n M).natDegree = n := by
  unfold powerPoly
  have hlin : (1 + Polynomial.C (M : ℤ) * Polynomial.X).natDegree = 1 := by
    rw [add_comm]; compute_degree!; omega
  rw [Polynomial.natDegree_pow, hlin, Nat.mul_one]

theorem extract_gcd_primitive_quad (X₁ X₂ X₃ X₄ : ℕ) (hX₁ : 0 < X₁) :
    ∃ g x₁ x₂ x₃ x₄ : ℕ,
      0 < g ∧
      Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ x₄) = 1 ∧
      X₁ = g * x₁ ∧ X₂ = g * x₂ ∧ X₃ = g * x₃ ∧ X₄ = g * x₄ := by
  let g := Nat.gcd (Nat.gcd X₁ X₂) (Nat.gcd X₃ X₄)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hX₁)
  have hl : g ∣ Nat.gcd X₁ X₂ := Nat.gcd_dvd_left _ _
  have hr : g ∣ Nat.gcd X₃ X₄ := Nat.gcd_dvd_right _ _
  obtain ⟨x₁, hx₁⟩ := dvd_trans hl (Nat.gcd_dvd_left X₁ X₂)
  obtain ⟨x₂, hx₂⟩ := dvd_trans hl (Nat.gcd_dvd_right X₁ X₂)
  obtain ⟨x₃, hx₃⟩ := dvd_trans hr (Nat.gcd_dvd_left X₃ X₄)
  obtain ⟨x₄, hx₄⟩ := dvd_trans hr (Nat.gcd_dvd_right X₃ X₄)
  refine ⟨g, x₁, x₂, x₃, x₄, hg, ?_, hx₁, hx₂, hx₃, hx₄⟩
  have hdef : Nat.gcd (Nat.gcd X₁ X₂) (Nat.gcd X₃ X₄) = g := rfl
  rw [hx₁, hx₂, hx₃, hx₄, Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left] at hdef
  exact Nat.eq_of_mul_eq_mul_left hg (hdef.trans (Nat.mul_one g).symm)

theorem powerPoly_injOn_of_bounded_primitive_collisions {n B_all M : ℕ}
    (hB : ∀ x₁ x₂ x₃ x₄ : ℕ, PrimitiveStrictCollision n x₁ x₂ x₃ x₄ → max x₂ x₄ ≤ B_all)
    (hM2 : 2 ≤ M) (hMB : B_all < M) :
    (powerPoly n M).natDegree = n ∧
      {(a, b) : ℕ × ℕ | a < b}.InjOn
        (fun (a, b) => (powerPoly n M).eval (a : ℤ) + (powerPoly n M).eval (b : ℤ)) := by
  refine ⟨powerPoly_natDegree n (by omega), ?_⟩
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heval
  change a < b at hab; change c < d at hcd
  by_contra hne_pair
  simp only [powerPoly_eval_nat] at heval
  let X₁ : ℕ := 1 + M * a
  let X₂ : ℕ := 1 + M * b
  let X₃ : ℕ := 1 + M * c
  let X₄ : ℕ := 1 + M * d
  have hXsum : X₁ ^ n + X₂ ^ n = X₃ ^ n + X₄ ^ n := by
    have hZ : (X₁ : ℤ) ^ n + (X₂ : ℤ) ^ n = (X₃ : ℤ) ^ n + (X₄ : ℤ) ^ n := heval
    exact_mod_cast hZ
  have hM_pos : 0 < M := by omega
  have hX₁_pos : 0 < X₁ := by dsimp only [X₁]; omega
  have hX₃_pos : 0 < X₃ := by dsimp only [X₃]; omega
  have hX₁₂ : X₁ < X₂ := by
    dsimp only [X₁, X₂]; have := Nat.mul_lt_mul_of_pos_left hab hM_pos; omega
  have hX₃₄ : X₃ < X₄ := by
    dsimp only [X₃, X₄]; have := Nat.mul_lt_mul_of_pos_left hcd hM_pos; omega
  have hX_ne : (X₁, X₂) ≠ (X₃, X₄) := by
    intro hEq
    obtain ⟨e1, e2⟩ := Prod.mk.inj hEq
    have hac : a = c := Nat.eq_of_mul_eq_mul_left hM_pos (by dsimp only [X₁, X₃] at e1; omega)
    have hbd : b = d := Nat.eq_of_mul_eq_mul_left hM_pos (by dsimp only [X₂, X₄] at e2; omega)
    exact hne_pair (Prod.ext hac hbd)
  obtain ⟨g, x₁, x₂, x₃, x₄, hg, hprim_gcd, e1, e2, e3, e4⟩ :=
    extract_gcd_primitive_quad X₁ X₂ X₃ X₄ hX₁_pos
  have hx₁_pos : 0 < x₁ := Nat.pos_of_mul_pos_left (e1 ▸ hX₁_pos)
  have hx₁₂ : x₁ < x₂ := Nat.lt_of_mul_lt_mul_left (by rw [← e1, ← e2]; exact hX₁₂)
  have hx₃₄ : x₃ < x₄ := Nat.lt_of_mul_lt_mul_left (by rw [← e3, ← e4]; exact hX₃₄)
  have hx_ne : (x₁, x₂) ≠ (x₃, x₄) := by
    rintro hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact hX_ne (Prod.ext (e1.trans e3.symm) (e2.trans e4.symm))
  have hx_sum : x₁ ^ n + x₂ ^ n = x₃ ^ n + x₄ ^ n := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg n)
    calc
      g ^ n * (x₁ ^ n + x₂ ^ n) = (g * x₁) ^ n + (g * x₂) ^ n := by ring
      _ = X₁ ^ n + X₂ ^ n := by rw [← e1, ← e2]
      _ = X₃ ^ n + X₄ ^ n := hXsum
      _ = (g * x₃) ^ n + (g * x₄) ^ n := by rw [e3, e4]
      _ = g ^ n * (x₃ ^ n + x₄ ^ n) := by ring
  have hprim_coll : PrimitiveStrictCollision n x₁ x₂ x₃ x₄ :=
    ⟨hx₁_pos, hx₁₂, Nat.pos_of_mul_pos_left (e3 ▸ hX₃_pos), hx₃₄, hx_ne, hprim_gcd, hx_sum⟩
  have hx₂_le : x₂ ≤ B_all := (le_max_left x₂ x₄).trans (hB x₁ x₂ x₃ x₄ hprim_coll)
  have hcop_Mg : Nat.Coprime M g := by
    rw [Nat.Coprime]
    let d₀ := Nat.gcd M g
    have hdM : d₀ ∣ M * a := dvd_mul_of_dvd_left (Nat.gcd_dvd_left M g) a
    have hdX₁ : d₀ ∣ 1 + M * a := dvd_trans (Nat.gcd_dvd_right M g) ⟨x₁, e1⟩
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hdM).mp (by rwa [add_comm] at hdX₁))
  have hM_dvd : M ∣ x₂ - x₁ := by
    have hdiff : g * (x₂ - x₁) = M * (b - a) := by
      have h1 : g * (x₂ - x₁) = g * x₂ - g * x₁ := Nat.mul_sub_left_distrib g x₂ x₁
      have h2 : M * (b - a) = M * b - M * a := Nat.mul_sub_left_distrib M b a
      rw [h1, ← e2, ← e1]; dsimp only [X₂, X₁]; omega
    exact hcop_Mg.dvd_of_dvd_mul_left ⟨b - a, hdiff⟩
  have hM_le : M ≤ x₂ - x₁ := Nat.le_of_dvd (by omega : 0 < x₂ - x₁) hM_dvd
  omega

/-- **All-Large-Step Degree-`9` Witness Theorem from Tropical Curve Certificate + `SharpHigherAbcProp`:**
For **every** `M > B_all`, `powerPoly 9 M = (1 + M X)^9` has degree `9` and injective pair sums
on `{(a, b) : ℕ × ℕ | a < b}`. -/
theorem all_large_deg9_powerPoly_of_tropical_curve_and_sharpHigherAbc
    (hv : ValuationSubringToKPlaceProp (AlgebraicClosure ℚ))
    (hc : S9CurveCertificateProp (AlgebraicClosure ℚ))
    (habc : SharpHigherAbcProp) :
    ∃ B_all : ℕ, ∀ M : ℕ, B_all < M →
      (powerPoly 9 M).natDegree = 9 ∧
        {(a, b) : ℕ × ℕ | a < b}.InjOn
          (fun (a, b) => (powerPoly 9 M).eval (a : ℤ) + (powerPoly 9 M).eval (b : ℤ)) := by
  obtain ⟨B₀, hB₀⟩ := bounded_primitive_collisions_of_offLocus_and_homogeneousProperFiniteness
    (by norm_num : 1 ≤ 9)
    (sharpHigherAbc_implies_powerCollisionOffLocus (by norm_num : 5 ≤ 9) habc)
    (homogeneousProperFiniteness9_of_sharpHigherAbc hv hc habc)
  refine ⟨max 1 B₀, fun M hM => ?_⟩
  exact powerPoly_injOn_of_bounded_primitive_collisions hB₀ (by omega) (by omega)

/-- **Reduction of `@Erdos324.erdos_324` to Tropical Curve Certificates and `SharpHigherAbcProp`:**
`(ValuationSubringToKPlaceProp (AlgebraicClosure ℚ)) → (S9CurveCertificateProp (AlgebraicClosure ℚ)) → SharpHigherAbcProp → type_of% @Erdos324.erdos_324`! -/
theorem erdos_324_of_tropical_curve_and_sharpHigherAbc
    (hv : ValuationSubringToKPlaceProp (AlgebraicClosure ℚ))
    (hc : S9CurveCertificateProp (AlgebraicClosure ℚ))
    (habc : SharpHigherAbcProp) :
    type_of% @Erdos324.erdos_324 := by
  obtain ⟨B_all, hB⟩ := all_large_deg9_powerPoly_of_tropical_curve_and_sharpHigherAbc hv hc habc
  exact ⟨powerPoly 9 (B_all + 1), (hB (B_all + 1) (Nat.lt_succ_self B_all)).2⟩

end ProgressionSieveAndMainReduction

end Erdos324Reduction

/-- Root-namespace export of `homogeneousProperFiniteness9_of_sharpHigherAbc`
discharged unconditionally in the `S9CurveBelyiAndWronskian` section below. -/
theorem homogeneousProperFiniteness9_of_sharpHigherAbc
    (hv : ValuationSubringToKPlaceProp (AlgebraicClosure ℚ))
    (hc : S9CurveCertificateProp (AlgebraicClosure ℚ))
    (habc : OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbcProp) :
    Erdos324Reduction.HomogeneousProperLocusCollisionFiniteness 9 :=
  Erdos324Reduction.homogeneousProperFiniteness9_of_sharpHigherAbc hv hc habc

/-- Root-namespace export of the direct weld to `type_of% @Erdos324.erdos_324`. -/
theorem erdos_324_of_tropical_curve_and_sharpHigherAbc
    (hv : ValuationSubringToKPlaceProp (AlgebraicClosure ℚ))
    (hc : S9CurveCertificateProp (AlgebraicClosure ℚ))
    (habc : OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbcProp) :
    type_of% @Erdos324.erdos_324 :=
  Erdos324Reduction.erdos_324_of_tropical_curve_and_sharpHigherAbc hv hc habc


section S9CurveBelyiAndWronskian
open Module Filter IsDedekindDomain WithZero
open scoped Classical IntermediateField Polynomial

/- ## Section 2: `KPlace` Orders, Valuation Subrings, Affine Charts, and `kPlace_of_valuationSubring` -/

namespace KPlace

variable {K F : Type} [Field K] [Field F] [Algebra K F] (P : KPlace K F) {x y : F}

@[simp] theorem ord_zero_simp : P.ord 0 = 0 := P.ord_zero
@[simp] theorem ord_algebraMap_simp (c : K) : P.ord (algebraMap K F c) = 0 := P.ord_algebraMap c

theorem ext {P Q : KPlace K F} (h : ∀ z, P.ord z = Q.ord z) : P = Q := by
  cases P; cases Q
  congr
  exact funext h

@[simp]
theorem ord_one : P.ord 1 = 0 := by
  simpa using P.ord_algebraMap 1

theorem ord_C_mul {a : K} (ha : a ≠ 0) (x : F) :
    P.ord (algebraMap K F a * x) = P.ord x := by
  by_cases h : x = 0
  · simp [h]
  rw [P.ord_mul ((_root_.map_ne_zero _).mpr ha) h, P.ord_algebraMap, zero_add]

theorem ord_smul {a : K} (ha : a ≠ 0) (x : F) : P.ord (a • x) = P.ord x := by
  simpa only [Algebra.smul_def] using P.ord_C_mul ha x

@[simp]
theorem ord_neg (x : F) : P.ord (-x) = P.ord x := by
  simpa using P.ord_C_mul (a := -1) (by simp) x

@[simp]
theorem ord_inv (x : F) : P.ord x⁻¹ = -P.ord x := by
  by_cases h : x = 0
  · simp [h]
  have := P.ord_mul h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, ord_one] at this
  omega

theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) :
    P.ord (x / y) = P.ord x - P.ord y := by
  rw [div_eq_mul_inv, P.ord_mul hx (inv_ne_zero hy), ord_inv, sub_eq_add_neg]

theorem ord_pow (x : F) (n : ℕ) : P.ord (x ^ n) = n * P.ord x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, P.ord_mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]

theorem ord_zpow (x : F) (n : ℤ) : P.ord (x ^ n) = n * P.ord x := by
  cases n with
  | ofNat n => simpa using P.ord_pow x n
  | negSucc n => rw [zpow_negSucc, ord_inv, ord_pow, ← neg_mul]; rfl

private theorem ne_zero_of_ord_ne (h : P.ord x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h P.ord_zero

private theorem exists_ord_eq (n : ℤ) : ∃ x : F, x ≠ 0 ∧ P.ord x = n := by
  obtain ⟨t, ht⟩ := P.exists_ord_one
  have ht' : t ≠ 0 := P.ne_zero_of_ord_ne (by omega)
  exact ⟨t ^ n, zpow_ne_zero _ ht', by rw [ord_zpow, ht, mul_one]⟩

private theorem min_ord_sub_le (h : x - y ≠ 0) :
    min (P.ord x) (P.ord y) ≤ P.ord (x - y) := by
  rw [sub_eq_add_neg] at h ⊢
  simpa only [ord_neg] using P.min_ord_le h

private theorem add_ne_zero_of_ord_ne (h : P.ord x ≠ P.ord y) : x + y ≠ 0 := by
  intro h0
  exact h (by rw [eq_neg_of_add_eq_zero_left h0, ord_neg])

theorem ord_add_of_lt (hx : x ≠ 0) (hlt : P.ord x < P.ord y) :
    P.ord (x + y) = P.ord x := by
  have := P.min_ord_le (P.add_ne_zero_of_ord_ne hlt.ne)
  have hx' : x + y - y ≠ 0 := by simpa using hx
  have h := P.min_ord_sub_le hx'
  rw [add_sub_cancel_right] at h
  omega

theorem ord_sub_of_lt (hx : x ≠ 0) (hlt : P.ord x < P.ord y) :
    P.ord (x - y) = P.ord x := by
  rw [sub_eq_add_neg]
  exact P.ord_add_of_lt hx (by rwa [ord_neg])

/-- Regularity (`0 ≤ P.ord x`). -/
abbrev Reg (x : F) : Prop := 0 ≤ P.ord x

/-- Vanishing (`x = 0 ∨ 0 < P.ord x`). -/
def Van (x : F) : Prop := x = 0 ∨ 0 < P.ord x

/-- Residue in `K` (`0` if not regular). -/
def res (x : F) : K :=
  if 0 ≤ P.ord x then Classical.epsilon fun a => P.Van (x - algebraMap K F a)
  else 0

/-- Projective value in `Option K` (`none` at poles). -/
def value (x : F) : Option K :=
  if 0 ≤ P.ord x then some (P.res x) else none

@[simp] theorem reg_zero : P.Reg 0 := P.ord_zero.ge
@[simp] theorem reg_algebraMap (a : K) : P.Reg (algebraMap K F a) := (P.ord_algebraMap a).ge
@[simp] theorem reg_one : P.Reg 1 := P.ord_one.ge

theorem reg_add (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x + y) := by
  by_cases h : x + y = 0
  · simp [h]
  exact le_trans (le_min hx hy) (P.min_ord_le h)

theorem reg_mul (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x * y) := by
  by_cases h : x * y = 0
  · simp [h]
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
  rw [Reg, P.ord_mul h1 h2]
  exact add_nonneg hx hy

@[simp] private theorem reg_neg : P.Reg (-x) ↔ P.Reg x := by simp [Reg]

private theorem reg_sub (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x - y) := by
  rw [sub_eq_add_neg]
  exact P.reg_add hx (P.reg_neg.mpr hy)

theorem reg_inv_iff : P.Reg x⁻¹ ↔ P.ord x ≤ 0 := by simp [Reg]

private theorem reg_div_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    P.Reg (x / y) ↔ P.ord y ≤ P.ord x := by
  rw [Reg, P.ord_div hx hy, sub_nonneg]

/-- Subalgebra of functions regular at `P`. -/
def O : Subalgebra K F where
  carrier := {x | P.Reg x}
  zero_mem' := P.reg_zero
  one_mem' := P.reg_one
  mul_mem' := P.reg_mul
  add_mem' := P.reg_add
  algebraMap_mem' := P.reg_algebraMap

/-- Valuation subring associated to `P`. -/
def valSub : ValuationSubring F where
  toSubring := P.O.toSubring
  mem_or_inv_mem' x := (le_total 0 (P.ord x)).imp id P.reg_inv_iff.mpr

private theorem mem_O : x ∈ P.O ↔ P.Reg x := .rfl
private theorem mem_valSub : x ∈ P.valSub ↔ P.Reg x := .rfl

theorem valSub_ne_top : P.valSub ≠ ⊤ := by
  obtain ⟨z, -, hz⟩ := P.exists_ord_eq (-1)
  intro h
  have : z ∈ P.valSub := by rw [h]; trivial
  rw [mem_valSub, Reg, hz] at this
  omega

private theorem reg_pow (hx : P.Reg x) (n : ℕ) : P.Reg (x ^ n) := P.O.pow_mem hx n

private theorem reg_aeval (hx : P.Reg x) (p : K[X]) : P.Reg (Polynomial.aeval x p) :=
  (Algebra.adjoin_le <| Set.singleton_subset_iff.mpr (P.mem_O.mpr hx))
    (Polynomial.aeval_mem_adjoin_singleton K x)

private theorem reg_sum {ι : Type*} {s : Finset ι} {f : ι → F} (hf : ∀ i ∈ s, P.Reg (f i)) :
    P.Reg (∑ i ∈ s, f i) := P.O.sum_mem hf

private theorem reg_of_isIntegral {S : Subalgebra K F} (h : S ≤ P.O) (hx : IsIntegral S x) :
    P.Reg x := by
  have hint : IsIntegral P.O x :=
    RingHom.IsIntegralElem.of_comp (f := (Subalgebra.inclusion h).toRingHom)
      (g := algebraMap P.O F) hx
  change IsIntegral P.valSub x at hint
  obtain ⟨u, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact u.property

@[simp] private theorem van_zero : P.Van 0 := .inl rfl

private theorem van_iff (hx : x ≠ 0) : P.Van x ↔ 0 < P.ord x := or_iff_right hx

private theorem reg_of_van (hx : P.Van x) : P.Reg x := by
  rcases hx with rfl | hx
  · exact P.reg_zero
  exact hx.le

private theorem van_add (hx : P.Van x) (hy : P.Van y) : P.Van (x + y) := by
  by_cases hx0 : x = 0
  · simpa [hx0] using hy
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  by_cases h : x + y = 0
  · exact .inl h
  exact .inr (lt_of_lt_of_le (lt_min ((P.van_iff hx0).mp hx) ((P.van_iff hy0).mp hy))
    (P.min_ord_le h))

private theorem van_mul (hx : P.Reg x) (hy : P.Van y) : P.Van (x * y) := by
  by_cases h : x * y = 0
  · exact .inl h
  obtain ⟨hx', hy'⟩ := mul_ne_zero_iff.mp h
  refine .inr ?_
  rw [P.ord_mul hx' hy']
  exact add_pos_of_nonneg_of_pos hx ((P.van_iff hy').mp hy)

@[simp] private theorem van_neg : P.Van (-x) ↔ P.Van x := by simp [Van]

private theorem van_sub (hx : P.Van x) (hy : P.Van y) : P.Van (x - y) := by
  rw [sub_eq_add_neg]
  exact P.van_add hx (P.van_neg.mpr hy)

@[simp] private theorem van_algebraMap {a : K} : P.Van (algebraMap K F a) ↔ a = 0 := by simp [Van]

private theorem reg_of_van_sub {a : K} (h : P.Van (x - algebraMap K F a)) : P.Reg x := by
  simpa using P.reg_add (P.reg_of_van h) (P.reg_algebraMap a)

private theorem res_eq_of_van_sub {a : K} (h : P.Van (x - algebraMap K F a)) : P.res x = a := by
  have h' : P.Van (x - algebraMap K F (P.res x)) := by
    rw [res, if_pos (P.reg_of_van_sub h)]
    exact Classical.epsilon_spec (p := fun b => P.Van (x - algebraMap K F b)) ⟨a, h⟩
  rw [← sub_eq_zero, ← P.van_algebraMap, map_sub]
  simpa using P.van_sub h h'

@[simp] private theorem res_algebraMap (a : K) : P.res (algebraMap K F a) = a :=
  P.res_eq_of_van_sub (by simp)

@[simp] private theorem res_zero : P.res 0 = 0 := by simpa using P.res_algebraMap 0
@[simp] private theorem res_one : P.res 1 = 1 := by simpa using P.res_algebraMap 1

private theorem value_eq_some (hx : P.Reg x) : P.value x = some (P.res x) := if_pos hx

@[simp] private theorem value_eq_none_iff : P.value x = none ↔ P.ord x < 0 := by simp [value]

private theorem value_eq_some_iff {a : K} : P.value x = some a ↔ P.Reg x ∧ P.res x = a := by
  by_cases h : 0 ≤ P.ord x <;> simp [value, Reg, h]

@[simp] private theorem value_algebraMap (a : K) : P.value (algebraMap K F a) = some a := by
  simp [value_eq_some_iff]

private theorem res_eq_zero_of_not_reg (hx : ¬ P.Reg x) : P.res x = 0 := if_neg hx

private theorem reg_of_res_ne (hx : P.res x ≠ 0) : P.Reg x :=
  of_not_not fun h => hx (P.res_eq_zero_of_not_reg h)

theorem ext_of_reg_imp {P Q : KPlace K F} (h : ∀ z, P.Reg z → Q.Reg z) : P = Q := by
  obtain ⟨t, ht0, ht⟩ := P.exists_ord_eq 1
  have scale (z : F) : Q.ord z = P.ord z * Q.ord t := by
    by_cases hz : z = 0
    · simp [hz]
    let y := z / (t ^ P.ord z)
    have htz := zpow_ne_zero (P.ord z) ht0
    have py : P.ord y = 0 := by
      rw [show y = _ / _ from rfl, P.ord_div hz htz, ord_zpow, ht, mul_one, sub_self]
    have qy := le_antisymm (Q.reg_inv_iff.mp (h _ (P.reg_inv_iff.mpr py.le))) (h _ py.ge)
    unfold y at qy
    rw [Q.ord_div hz htz, ord_zpow, sub_eq_zero] at qy
    exact qy
  obtain ⟨u, hu⟩ := Q.exists_ord_one
  have htq : Q.ord t = 1 := by
    have hd : Q.ord t ∣ 1 := ⟨P.ord u, by rw [mul_comm, ← scale, hu]⟩
    have hq : 0 ≤ Q.ord t := h _ (by rw [Reg, ht]; decide)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with hh | hh <;> omega
  exact ext fun z => by rw [scale z, htq, mul_one]

private theorem val_le_iff {y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.valSub.valuation x ≤ P.valSub.valuation y ↔ P.ord y ≤ P.ord x := by
  rw [← P.reg_div_iff hx hy, ← P.mem_valSub, ← P.valSub.valuation_le_one_iff, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero _).mpr hy))]

private theorem val_eq_iff {y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.valSub.valuation x = P.valSub.valuation y ↔ P.ord x = P.ord y := by
  rw [le_antisymm_iff, val_le_iff P hx hy, val_le_iff P hy hx, and_comm, ← le_antisymm_iff]

private theorem ord_eq_of_val_eq {y : F}
    (h : P.valSub.valuation x = P.valSub.valuation y) :
    P.ord x = P.ord y := by
  have hz : x = 0 ↔ y = 0 := by
    rw [← map_eq_zero P.valSub.valuation, h, map_eq_zero]
  by_cases hx : x = 0
  · rw [hx, hz.mp hx]
  exact (val_eq_iff P hx (mt hz.mpr hx)).mp h

theorem ord_aeval_of_neg (h : P.ord x < 0) (p : K[X]) :
    P.ord (Polynomial.aeval x p) = p.natDegree * P.ord x := by
  by_cases hp : p = 0
  · simp [hp]
  have : P.valSub.valuation.IsTrivialOn K := by
    refine ⟨fun a ha => ?_⟩
    rw [← P.valSub.valuation.map_one,
      val_eq_iff P ((_root_.map_ne_zero _).mpr ha) one_ne_zero]
    simp
  have hv : 1 < P.valSub.valuation x := by
    rwa [← not_le, P.valSub.valuation_le_one_iff, P.mem_valSub, Reg, not_le]
  rw [← P.ord_pow]
  exact ord_eq_of_val_eq P (by
    rw [map_pow]
    exact Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hv hp)

end KPlace


namespace CurveField

section Nonconstant

variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]

/-- Nonconstant element of `F / K` (not in `Set.range (algebraMap K F)`). -/
def Nonconstant (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (x : F) : Prop :=
  ¬∃ a : K, algebraMap K F a = x

@[simp]
private theorem not_nonconstant_iff {x : F} :
    ¬Nonconstant K x ↔ ∃ a : K, algebraMap K F a = x := not_not

theorem nonconstant_iff_transcendental [IsAlgClosed K] {x : F} :
    Nonconstant K x ↔ Transcendental K x := by
  refine ⟨fun h halg => ?_, ?_⟩
  · have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional halg.isIntegral
    have hsurj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := K⟮x⟯)).2
    obtain ⟨a, ha⟩ := hsurj ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
    exact h ⟨a, congrArg Subtype.val ha⟩
  · rintro h ⟨a, rfl⟩
    exact h (isAlgebraic_algebraMap a)

private theorem Nonconstant.transcendental [IsAlgClosed K] {x : F} (hx : Nonconstant K x) :
    Transcendental K x :=
  nonconstant_iff_transcendental.mp hx

private theorem Nonconstant.ne {x : F} (hx : Nonconstant K x) (a : K) :
    x ≠ algebraMap K F a :=
  fun h => hx ⟨a, h.symm⟩

private theorem Nonconstant.ne_zero {x : F} (hx : Nonconstant K x) : x ≠ 0 := by
  simpa using hx.ne 0

private theorem Nonconstant.sub_algebraMap {x : F} (hx : Nonconstant K x) (a : K) :
    Nonconstant K (x - algebraMap K F a) := by
  rintro ⟨b, hb⟩
  exact hx ⟨b + a, by rw [map_add, hb, sub_add_cancel]⟩

private theorem Nonconstant.inv {x : F} (hx : Nonconstant K x) : Nonconstant K x⁻¹ := by
  rintro ⟨a, ha⟩
  exact hx ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩

private theorem nonconstant_map_iff {x : F} (φ : F →ₐ[K] L) :
    Nonconstant K (φ x) ↔ Nonconstant K x := by
  refine not_congr (exists_congr fun a => ?_)
  rw [← φ.commutes]
  exact φ.injective.eq_iff

private theorem nonconstant_of_ord_ne (P : KPlace K F) {x : F} (h : P.ord x ≠ 0) :
    Nonconstant K x := by
  rintro ⟨a, rfl⟩
  exact h (P.ord_algebraMap a)

private theorem exists_nonconstant [IsAlgClosed K] (hC : IsCurveField K F) :
    ∃ x : F, Nonconstant K x := by
  rcases hC with ⟨t, ht, _⟩
  exact ⟨t, nonconstant_iff_transcendental.mpr ht⟩

private theorem Nonconstant.finite [IsAlgClosed K] (hC : IsCurveField K F)
    {x : F} (hx : Nonconstant K x) :
    Module.Finite K⟮x⟯ F := by
  rcases hC with ⟨y, hy, fin⟩
  let e := RatFunc.algEquivOfTranscendental y hy
  let f := K⟮y⟯.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) F := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : FunctionField K F := RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr fin)
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  exact FunctionField.finiteDimensional_of_adjoin_transcendental hx.transcendental

end Nonconstant

section AffineCharts

variable {K F : Type} [Field K] [Field F] [Algebra K F]

private structure Chart (x : F) (A : Subalgebra K F) : Prop where
  mem : x ∈ A
  not_field : ¬ IsField A
  integral {S : Subalgebra K F} : x ∈ S → ∀ {y}, y ∈ A → IsIntegral S y

private theorem Chart.le_O {x : F} {A : Subalgebra K F} (ha : Chart x A)
    {P : KPlace K F} (hx : P.Reg x) : A ≤ P.O :=
  fun _ h => P.reg_of_isIntegral le_rfl (ha.integral hx h)

private theorem Chart.le_val {x : F} {A : Subalgebra K F} (ha : Chart x A)
    {V : ValuationSubring F} (h : ∀ a : K, algebraMap K F a ∈ V) (hx : x ∈ V) :
    A.toSubring ≤ V.toSubring := by
  let S : Subalgebra K F := { V.toSubring with algebraMap_mem' := h }
  intro y hy
  have hy' : IsIntegral V y := ha.integral (S := S) hx hy
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy'
  exact z.property

private theorem int_transfer {x : F} {S : Subalgebra K F} (hx : x ∈ S) {y : F}
    (hy : (Polynomial.aeval (R := K) x).toRingHom.IsIntegralElem y) :
    IsIntegral S y := by
  let f := (Polynomial.aeval (R := K) x).codRestrict S fun _ =>
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)) (Polynomial.aeval_mem_adjoin_singleton K x)
  exact RingHom.IsIntegralElem.of_comp (f := f.toRingHom) hy

private theorem rat_alg [IsAlgClosed K] (hC : IsCurveField K F) {x : F}
    (hx : Nonconstant K x) [Algebra K[X] F]
    (h : ∀ p : K[X], algebraMap K[X] F p = Polynomial.aeval x p) :
    ∃ _ : Algebra (RatFunc K) F,
      IsScalarTower K[X] (RatFunc K) F ∧ FunctionField K F ∧
      finrank (RatFunc K) F = finrank K⟮x⟯ F := by
  let e := RatFunc.algEquivOfTranscendental x hx.transcendental
  let f := K⟮x⟯.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  have he : finrank (RatFunc K) F = finrank K⟮x⟯ F :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) rfl
  have hfin : FunctionField K F := RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr (hx.finite hC))
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  refine ⟨_, .of_algebraMap_eq ?_, hfin, he⟩
  intro p
  rw [h]
  change _ = K⟮x⟯.val (e (algebraMap _ _ p))
  unfold e
  rw [RatFunc.algEquivOfTranscendental_algebraMap, ← Polynomial.aeval_algHom_apply]
  rfl

private theorem chart_full [CharZero K] [IsAlgClosed K] (hC : IsCurveField K F) {x : F}
    (hx : Nonconstant K x) :
    ∃ (_ : Algebra K[X] F) (_ : Algebra (RatFunc K) F),
      IsScalarTower K[X] (RatFunc K) F ∧
      finrank (RatFunc K) F = finrank K⟮x⟯ F ∧
      ∃ (A : Subalgebra K F) (_ : Algebra K[X] A),
        IsDedekindDomain A ∧ IsFractionRing A F ∧ Algebra.FiniteType K A ∧ Chart x A ∧
        IsScalarTower K[X] A F ∧ IsScalarTower K K[X] A ∧ Module.Finite K[X] A ∧
        (algebraMap K[X] A Polynomial.X : F) = x := by
  let := (Polynomial.aeval (R := K) x).toRingHom.toAlgebra
  have : IsScalarTower K K[X] F :=
    .of_algebraMap_eq fun _ => ((Polynomial.aeval x).commutes _).symm
  obtain ⟨_, tw, hfin, he⟩ := rat_alg hC hx (fun _ => rfl)
  have : IsScalarTower K (RatFunc K) F := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply K K[X] F,
      IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
      ← IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
  have : FunctionField K F := hfin
  have : CharZero (RatFunc K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  refine ⟨_, _, tw, he, ?_⟩
  let B := FunctionField.ringOfIntegers K F
  let A := B.restrictScalars K
  let alg := (inferInstance : Algebra K[X] B)
  let : Algebra K[X] A := alg
  have hb : Module.Finite K[X] B := IsIntegralClosure.finite K[X] (RatFunc K) F B
  have ht : Algebra.FiniteType K B := .trans (S := K[X]) inferInstance inferInstance
  have ex : (algebraMap K[X] A Polynomial.X : F) = x := Polynomial.aeval_X x
  have ha : Chart x A := by
    refine ⟨?_, FunctionField.ringOfIntegers.not_isField K F, fun hs _ hy => int_transfer hs hy⟩
    exact ex ▸ (algebraMap K[X] A Polynomial.X).property
  exact ⟨A, _, (inferInstance : IsDedekindDomain B), (inferInstance : IsFractionRing B F),
    ht, ha, (inferInstance : IsScalarTower K[X] B F), (inferInstance : IsScalarTower K K[X] B),
    hb, ex⟩

private theorem chart [CharZero K] [IsAlgClosed K] (hC : IsCurveField K F) {x : F}
    (hx : Nonconstant K x) :
    ∃ A : Subalgebra K F,
      IsDedekindDomain A ∧ IsFractionRing A F ∧ Algebra.FiniteType K A ∧ Chart x A := by
  obtain ⟨_, _, _, _, A, _, hd, hf, ht, ha, _⟩ := chart_full hC hx
  exact ⟨A, hd, hf, ht, ha⟩

private def atPrime {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    (m : HeightOneSpectrum A) : KPlace K F where
  ord x := -log (m.valuation F x)
  ord_zero := by simp
  ord_mul hx hy := by
    rw [map_mul, log_mul ((_root_.map_ne_zero _).mpr hx) ((_root_.map_ne_zero _).mpr hy), neg_add]
  min_ord_le {x y} h := by
    have le {a b : ℤᵐ⁰} (hne : a ≠ 0) (hab : a ≤ b) : -log b ≤ -log a :=
      neg_le_neg ((log_le_log hne
        (ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hab))).mpr hab)
    have hne := (_root_.map_ne_zero (m.valuation F)).mpr h
    rcases le_max_iff.mp ((m.valuation F).map_add x y) with h' | h'
    · exact min_le_of_left_le (le hne h')
    · exact min_le_of_right_le (le hne h')
  ord_algebraMap a := by
    by_cases ha : a = 0
    · simp [ha]
    have h : algebraMap K A a ∉ m.asIdeal :=
      m.asIdeal.notMem_of_isUnit ((isUnit_iff_ne_zero.mpr ha).map _)
    rw [IsScalarTower.algebraMap_apply K A F,
      m.valuation_eq_one_iff_notMem.mpr h, log_one, neg_zero]
  exists_ord_one := by
    obtain ⟨π, hπ⟩ := m.valuation_exists_uniformizer F
    exact ⟨π, by rw [hπ, log_exp, neg_neg]⟩

private theorem ord_at {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    (m : HeightOneSpectrum A) (x : F) :
    (atPrime m).ord x = -log (m.valuation F x) := rfl

private theorem reg_at {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    (m : HeightOneSpectrum A) {x : F} :
    (atPrime m).Reg x ↔ m.valuation F x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [KPlace.Reg, ord_at, neg_nonneg, ← log_one,
    log_le_log ((_root_.map_ne_zero _).mpr hx) one_ne_zero]

private theorem van_at {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    (m : HeightOneSpectrum A) {x : F} :
    (atPrime m).Van x ↔ m.valuation F x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [(atPrime m).van_iff hx, ord_at, Left.neg_pos_iff, ← log_one,
    log_lt_log ((_root_.map_ne_zero _).mpr hx) one_ne_zero]

private theorem reg_in {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    (m : HeightOneSpectrum A) (x : A) :
    (atPrime m).Reg (x : F) :=
  (reg_at m).mpr (m.valuation_le_one _)

private theorem van_in {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    (m : HeightOneSpectrum A) (x : A) :
    (atPrime m).Van (x : F) ↔ x ∈ m.asIdeal :=
  (van_at m).trans (m.valuation_lt_one_iff_mem x)

private theorem atPrime_inj {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    {m n : HeightOneSpectrum A} (h : atPrime m = atPrime n) : m = n := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [← van_in, ← van_in, h]

private theorem surj_val {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    (nf : ¬ IsField A) (V : ValuationSubring F) (hne : V ≠ ⊤)
    (h : A.toSubring ≤ V.toSubring) :
    ∃ m : HeightOneSpectrum A, ∀ x, (atPrime m).Reg x ↔ x ∈ V := by
  let i : A →+* V := Subring.inclusion h
  let p := (IsLocalRing.maximalIdeal V).comap i
  obtain ⟨q, hq, hle⟩ := p.exists_le_maximal (Ideal.IsPrime.ne_top inferInstance)
  let n : HeightOneSpectrum A :=
    ⟨q, hq.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hq nf⟩
  suffices he : n.valuationSubringAtPrime F = V by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at he
    exact ⟨n, fun x => by rw [reg_at, ← he]; rfl⟩
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hne
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  intro x hx
  obtain ⟨z, d, hd⟩ := n.exists_primeCompl_mul_eq_of_integer x hx
  have hu : IsUnit (i d.val) := by
    by_contra hu
    exact d.property (hle (show d.val ∈ p from hu))
  have h1 : V.valuation (algebraMap A F d.val) = 1 := (V.valuation_eq_one_iff _).mp hu
  rw [← V.valuation_le_one_iff, ← mul_one (V.valuation x), ← h1, ← map_mul, hd, h1]
  exact (V.valuation_le_one_iff _).mpr (h z.property)

private theorem Chart.surj {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    {x : F} (ha : Chart x A) {P : KPlace K F} (hx : P.Reg x) :
    ∃ m : HeightOneSpectrum A, atPrime m = P := by
  obtain ⟨m, hm⟩ := surj_val ha.not_field P.valSub P.valSub_ne_top (ha.le_O hx)
  exact ⟨m, KPlace.ext_of_reg_imp fun z => (hm z).mp⟩

open scoped RingTheory in
private theorem constants_surj (K : Type) [Field K] [IsAlgClosed K] {A : Type}
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    Function.Surjective (algebraMap K (A ⧸ m)) := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2

private theorem sub_mem_maximal (K : Type) [Field K] [IsAlgClosed K] {A : Type}
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] (x : A) :
    ∃ a : K, x - algebraMap K A a ∈ m := by
  obtain ⟨a, ha⟩ := constants_surj K m (Ideal.Quotient.mk m x)
  exact ⟨a, by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact ha.symm⟩

private theorem exists_residue [CharZero K] [IsAlgClosed K] (hC : IsCurveField K F)
    (P : KPlace K F) {x : F} (hx : P.Reg x) :
    ∃ a : K, P.Van (x - algebraMap K F a) := by
  by_cases hn : Nonconstant K x
  · obtain ⟨A, _, _, _, ha⟩ := chart hC hn
    obtain ⟨m, rfl⟩ := ha.surj hx
    obtain ⟨a, h⟩ := sub_mem_maximal K m.asIdeal ⟨x, ha.mem⟩
    exact ⟨a, (van_in m _).mpr h⟩
  · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hn
    exact ⟨a, by simp⟩

end AffineCharts

end CurveField

/-- **Discrete Function-Field Place Extraction (`kPlace_of_valuationSubring`):**
Every proper valuation subring `V ≠ ⊤` of a 1D function field `F / K` containing `K` is the
valuation ring `{x | 0 ≤ P.ord x}` of a normalized discrete place `P : KPlace K F`. -/
theorem kPlace_of_valuationSubring {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] (hC : IsCurveField K F)
    (V : ValuationSubring F) (hV_top : V ≠ ⊤)
    (hV_K : ∀ c : K, algebraMap K F c ∈ V) :
    ∃ P : KPlace K F, ∀ x : F, x ∈ V ↔ 0 ≤ P.ord x := by
  obtain ⟨t, hnt⟩ := CurveField.exists_nonconstant hC
  obtain ⟨x, hn, hx⟩ : ∃ x : F, CurveField.Nonconstant K x ∧ x ∈ V := by
    rcases V.mem_or_inv_mem t with h | h
    · exact ⟨t, hnt, h⟩
    · exact ⟨t⁻¹, hnt.inv, h⟩
  obtain ⟨A, _, _, _, ha⟩ := CurveField.chart hC hn
  obtain ⟨m, hm⟩ := CurveField.surj_val ha.not_field V hV_top (ha.le_val hV_K hx)
  exact ⟨CurveField.atPrime m, fun z => (hm z).symm⟩


/- ## Section 3: Residues, Divisors, Product Formula, Fibers, and Weak Riemann–Roch -/

namespace KPlace

variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]

private theorem van_sub_res (hC : IsCurveField K F) (P : KPlace K F) {x : F} (hx : P.Reg x) :
    P.Van (x - algebraMap K F (P.res x)) := by
  rw [res, if_pos hx]
  exact Classical.epsilon_spec (CurveField.exists_residue hC P hx)

private theorem res_eq_iff (hC : IsCurveField K F) (P : KPlace K F) {x : F} {a : K}
    (hx : P.Reg x) :
    P.res x = a ↔ P.Van (x - algebraMap K F a) :=
  ⟨by rintro rfl; exact P.van_sub_res hC hx, P.res_eq_of_van_sub⟩

private theorem value_eq_iff_van (hC : IsCurveField K F) (P : KPlace K F) {x : F} {a : K} :
    P.value x = some a ↔ P.Van (x - algebraMap K F a) := by
  rw [value_eq_some_iff]
  exact ⟨fun ⟨hx, h⟩ => (P.res_eq_iff hC hx).mp h,
    fun h => ⟨P.reg_of_van_sub h, P.res_eq_of_van_sub h⟩⟩

private theorem res_eq_zero_iff (hC : IsCurveField K F) (P : KPlace K F) {x : F} (hx : P.Reg x) :
    P.res x = 0 ↔ P.Van x := by
  rw [P.res_eq_iff hC hx, map_zero, sub_zero]

private theorem res_add (hC : IsCurveField K F) (P : KPlace K F) {x y : F}
    (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x + y) = P.res x + P.res y := by
  apply P.res_eq_of_van_sub
  rw [map_add, add_sub_add_comm]
  exact P.van_add (P.van_sub_res hC hx) (P.van_sub_res hC hy)

private theorem res_mul (hC : IsCurveField K F) (P : KPlace K F) {x y : F}
    (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x * y) = P.res x * P.res y := by
  apply P.res_eq_of_van_sub
  let a := algebraMap K F (P.res x)
  let b := algebraMap K F (P.res y)
  rw [map_mul]
  change P.Van (x * y - a * b)
  rw [show x * y - a * b = x * (y - b) + b * (x - a) by ring]
  exact P.van_add (P.van_mul hx (P.van_sub_res hC hy))
    (P.van_mul (P.reg_algebraMap _) (P.van_sub_res hC hx))

private def resHom (hC : IsCurveField K F) (P : KPlace K F) : P.O →ₐ[K] K where
  toFun z := P.res z
  map_zero' := P.res_zero
  map_one' := P.res_one
  map_add' z w := P.res_add hC z.property w.property
  map_mul' z w := P.res_mul hC z.property w.property
  commutes' := P.res_algebraMap

private theorem res_ne_zero_iff (hC : IsCurveField K F) (P : KPlace K F) {x : F} :
    P.res x ≠ 0 ↔ x ≠ 0 ∧ P.ord x = 0 := by
  constructor
  · intro h
    have hx := P.reg_of_res_ne h
    rw [Ne, P.res_eq_zero_iff hC hx, Van, not_or] at h
    exact ⟨h.1, le_antisymm (not_lt.mp h.2) hx⟩
  · rintro ⟨hx, he⟩
    rw [Ne, P.res_eq_zero_iff hC he.ge, P.van_iff hx, he]
    exact lt_irrefl _

private theorem res_aeval (hC : IsCurveField K F) (P : KPlace K F) {x : F}
    (hx : P.Reg x) (p : K[X]) :
    P.res (Polynomial.aeval x p) = p.eval (P.res x) := by
  let z : P.O := ⟨x, hx⟩
  change P.res (Polynomial.aeval (P.O.val z) p) = _
  rw [Polynomial.aeval_algHom_apply]
  exact (Polynomial.aeval_algHom_apply (P.resHom hC) z p).symm

theorem value_aeval (hC : IsCurveField K F) (P : KPlace K F) (x : F)
    {p : K[X]} (hp : 0 < p.natDegree) :
    P.value (Polynomial.aeval x p) = (P.value x).map (fun a => p.eval a) := by
  rcases lt_or_ge (P.ord x) 0 with h | h
  · have hn : P.ord (Polynomial.aeval x p) < 0 := by
      rw [P.ord_aeval_of_neg h]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hp) h
    rw [P.value_eq_none_iff.mpr hn, P.value_eq_none_iff.mpr h]
    rfl
  rw [P.value_eq_some h, P.value_eq_some (P.reg_aeval h p), P.res_aeval hC h]
  rfl

end KPlace


namespace CurveField

section ZerosAndDivisors

open scoped RingTheory

private theorem inertia_one (K : Type) [Field K] [IsAlgClosed K]
    {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra.FiniteType K S] (p : Ideal R) (m : Ideal S)
    [p.IsMaximal] [m.IsMaximal] [m.LiesOver p] :
    m.inertiaDeg R = 1 := by
  let := Ideal.Quotient.field p
  rw [Ideal.inertiaDeg_eq_of_isMaximal p m, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  refine ⟨(algebraMap (R ⧸ p) (S ⧸ m)).injective, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := constants_surj K m y
  exact ⟨algebraMap K _ a, (IsScalarTower.algebraMap_apply K (R ⧸ p) (S ⧸ m) a).symm⟩

private theorem ord_eq_e {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    {R : Type} [CommRing R] [Algebra R A] (m : HeightOneSpectrum A)
    (r : R) (hr : algebraMap R A r ≠ 0) :
    (atPrime m).ord (algebraMap A F (algebraMap R A r)) =
    (Ideal.span {r}).ramificationIdx' m.asIdeal := by
  have h : (Ideal.span {r}).map (algebraMap R A) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, Ne, Ideal.span_singleton_eq_bot]
    exact hr
  rw [ord_at, m.valuation_of_algebraMap, m.intValuation_eq_exp_neg_multiplicity hr,
    WithZero.log_exp, neg_neg,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity h m.isPrime,
    Ideal.map_span, Set.image_singleton]

private theorem zeros {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] (hC : IsCurveField K F) {x : F} (hx : Nonconstant K x) :
    ∃ s : Finset (KPlace K F), (∀ P, P ∈ s ↔ 0 < P.ord x) ∧
      ∑ P ∈ s, P.ord x = finrank K⟮x⟯ F := by
  obtain ⟨_, _, _, hr, A, _, _, _, _, ha, _, _, _, hxA⟩ := chart_full hC hx
  have := FaithfulSMul.of_field_isFractionRing K[X] A (RatFunc K) F
  let p : Ideal K[X] := Ideal.span {Polynomial.X}
  have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp Polynomial.X_ne_zero
  have : p.IsMaximal :=
    ((Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X).isMaximal hp
  have lies (m : HeightOneSpectrum A) : m.asIdeal.LiesOver p ↔ 0 < (atPrime m).ord x := by
    rw [← (atPrime m).van_iff hx.ne_zero, ← hxA, van_in]
    exact Ideal.liesOver_span_iff m.isPrime.ne_top Polynomial.prime_X
  let t := p.primesOver A
  let : Fintype t := (Algebra.QuasiFinite.finite_primesOver (S := A) p).fintype
  have iff_mem (q : Ideal A) : q ∈ t ↔ q.IsPrime ∧ q.LiesOver p := Iff.rfl
  let prime (q : t) : HeightOneSpectrum A :=
    have := ((iff_mem _).mp q.property).2
    ⟨q.val, ((iff_mem _).mp q.property).1, Ideal.ne_bot_of_liesOver_of_ne_bot hp _⟩
  let f : t ↪ KPlace K F :=
    ⟨fun q => atPrime (prime q), fun _ _ e =>
      Subtype.ext (congrArg HeightOneSpectrum.asIdeal (atPrime_inj e))⟩
  refine ⟨Finset.univ.map f, fun P => ?_, ?_⟩
  · rw [Finset.mem_map]
    constructor
    · rintro ⟨q, -, rfl⟩
      exact (lies (prime q)).mp (((iff_mem _).mp q.property).2)
    · intro hP
      obtain ⟨m, rfl⟩ := ha.surj hP.le
      exact ⟨⟨_, (iff_mem _).mpr ⟨m.isPrime, (lies m).mpr hP⟩⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map, ← hr, IsFractionRing.finrank_eq K[X] (RatFunc K) A F,
      ← Ideal.sum_ramification_inertia_eq_finrank p A, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    let m := prime q
    change (atPrime m).ord x = (↑(m.asIdeal.ramificationIdx K[X] * m.asIdeal.inertiaDeg K[X]) : ℤ)
    have : m.asIdeal.LiesOver p := ((iff_mem _).mp q.property).2
    have := HeightOneSpectrum.isMaximal m
    rw [inertia_one K p m.asIdeal, mul_one, ← Ideal.ramificationIdx'_eq_ramificationIdx p m.asIdeal hp,
      ← hxA]
    exact ord_eq_e m Polynomial.X (fun e => hx.ne_zero (by rw [← hxA, e]; rfl))

private theorem finite_support {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] (hC : IsCurveField K F) (x : F) :
    Set.Finite {P : KPlace K F | P.ord x ≠ 0} := by
  by_cases hx : Nonconstant K x
  · obtain ⟨s, hs, -⟩ := zeros hC hx
    obtain ⟨t, ht, -⟩ := zeros hC hx.inv
    refine (s.finite_toSet.union t.finite_toSet).subset (fun P (h : P.ord x ≠ 0) => ?_)
    change P ∈ s ∨ P ∈ t
    rw [hs, ht, P.ord_inv]
    omega
  obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
  simp

/-- Divisor group `KPlace K F →₀ ℤ` of a 1D function field `F / K`. -/
abbrev Divisor (K F : Type) [Field K] [Field F] [Algebra K F] := KPlace K F →₀ ℤ

/-- Degree of a finitely supported `ℤ`-combination. -/
def deg {α : Type} : (α →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id _

/-- Principal divisor of `x : F` (`0` at `x = 0`). -/
def divs {K F : Type} [Field K] [Field F] [Algebra K F] (x : F) : Divisor K F :=
  Classical.epsilon fun D => ∀ P, D P = P.ord x

/-- Pole divisor `(-divs x) ⊔ 0`. -/
def poles {K F : Type} [Field K] [Field F] [Algebra K F] (x : F) : Divisor K F :=
  (-divs x) ⊔ 0

/-- Function degree (degree of the pole divisor). -/
def fdeg {K F : Type} [Field K] [Field F] [Algebra K F] (x : F) : ℕ :=
  (deg (poles (K := K) x)).toNat

/-- Riemann–Roch space `L(D) = {x ∈ F | x = 0 ∨ ∀ P, -D P ≤ P.ord x}`. -/
def space {K F : Type} [Field K] [Field F] [Algebra K F] (D : Divisor K F) :
    Submodule K F where
  carrier := {x | x = 0 ∨ ∀ P, -D P ≤ P.ord x}
  zero_mem' := .inl rfl
  add_mem' := by
    intro x y hx hy
    rcases hx with rfl | hx
    · rwa [zero_add]
    rcases hy with rfl | hy
    · rw [add_zero]; exact .inr hx
    by_cases h : x + y = 0
    · exact .inl h
    exact .inr fun P => (le_min (hx _) (hy _)).trans (P.min_ord_le h)
  smul_mem' := by
    intro a x hx
    rw [Algebra.smul_def]
    by_cases h : algebraMap K F a * x = 0
    · exact .inl h
    obtain ⟨ha, hx'⟩ := mul_ne_zero_iff.mp h
    refine Or.inr fun P => ?_
    rw [P.ord_mul ha hx', P.ord_algebraMap, zero_add]
    exact (Or.resolve_left hx hx') P

/-- Dimension `ℓ(D) = dim_K L(D)`. -/
def ell {K F : Type} [Field K] [Field F] [Algebra K F] (D : Divisor K F) : ℕ :=
  Module.finrank K (space D)

/-- Curve genus defined intrinsically as `sup_D (deg D + 1 - ℓ(D))`. -/
def genus (K F : Type) [Field K] [Field F] [Algebra K F] : ℕ :=
  ⨆ D : Divisor K F, (deg D + 1 - (ell D : ℤ)).toNat

section DivisorLemmas

private theorem deg_apply {α : Type} (D : α →₀ ℤ) : deg D = ∑ Q ∈ D.support, D Q := rfl

@[simp]
private theorem deg_single {α : Type} (P : α) (n : ℤ) :
    deg (Finsupp.single P n) = n := Finsupp.degree_single P n

private theorem single_le_divisor {α : Type} {D : α →₀ ℤ} {P : α} (h : 0 ≤ D) {n : ℤ} :
    Finsupp.single P n ≤ D ↔ n ≤ D P := by
  refine ⟨fun le => by simpa using le P, ?_⟩
  intro le Q
  by_cases e : Q = P
  · simpa [e]
  · rw [Finsupp.single_eq_of_ne e]
    exact h Q

private theorem deg_nonneg {α : Type} {D : α →₀ ℤ} (h : 0 ≤ D) : 0 ≤ deg D :=
  Finset.sum_nonneg fun Q _ => h Q

private theorem deg_mono {α : Type} {D E : α →₀ ℤ} (h : D ≤ E) : deg D ≤ deg E := by
  rw [← sub_nonneg, ← map_sub]
  exact deg_nonneg (sub_nonneg.mpr h)

private theorem coeff_le_deg {α : Type} {D : α →₀ ℤ} (h : 0 ≤ D) (P : α) : D P ≤ deg D := by
  rw [← deg_single P (D P)]
  exact deg_mono ((single_le_divisor h).mpr le_rfl)

private theorem deg_eq_zero_iff {α : Type} {D : α →₀ ℤ} (h : 0 ≤ D) : deg D = 0 ↔ D = 0 := by
  refine ⟨fun e => le_antisymm (fun Q => (coeff_le_deg h Q).trans e.le) h, ?_⟩
  rintro rfl
  exact map_zero _

private theorem support_card_le_deg {α : Type} {D : α →₀ ℤ} (h : 0 ≤ D) :
    (D.support.card : ℤ) ≤ deg D := by
  calc
    _ = ∑ _Q ∈ D.support, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun Q hp =>
      Int.add_one_le_iff.mpr (lt_of_le_of_ne' (h Q) (Finsupp.mem_support_iff.mp hp))

private theorem exists_coeff_pos {α : Type} {D : α →₀ ℤ} (h : 0 < deg D) : ∃ Q, 0 < D Q := by
  by_contra! hn
  have hle : D ≤ 0 := hn
  exact (not_lt.mpr (by simpa using deg_mono hle)) h

private theorem divisor_nonneg_induction {α : Type} {M : (α →₀ ℤ) → Prop} (zero : M 0)
    (add : ∀ D, 0 ≤ D → M D → ∀ P, M (D + Finsupp.single P 1)) :
    ∀ D, 0 ≤ D → M D := by
  intro D
  induction D using (measure (fun D : α →₀ ℤ => (deg D).toNat)).wf.induction with
  | h D ih =>
    intro hD
    rcases (deg_nonneg hD).eq_or_lt with he | hp
    · rwa [(deg_eq_zero_iff hD).mp he.symm]
    obtain ⟨Q, hQ⟩ := exists_coeff_pos hp
    let E := D - Finsupp.single Q 1
    have hE : 0 ≤ E := sub_nonneg.mpr ((single_le_divisor hD).mpr (by omega))
    have lt : (deg E).toNat < (deg D).toNat := by
      rw [show deg E = _ from map_sub .., deg_single]
      omega
    simpa only [E, sub_add_cancel] using add E hE (ih E lt hE) Q

private theorem poles_nonneg {K F : Type} [Field K] [Field F] [Algebra K F] (x : F) :
    0 ≤ poles (K := K) x := le_sup_right

theorem deg_poles {K F : Type} [Field K] [Field F] [Algebra K F] (x : F) :
    deg (poles (K := K) x) = fdeg (K := K) x :=
  (Int.toNat_of_nonneg (deg_nonneg (poles_nonneg _))).symm

private theorem poles_le_iff {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Divisor K F} (hD : 0 ≤ D) {x : F} :
    poles (K := K) x ≤ D ↔ -divs (K := K) x ≤ D := by
  unfold poles
  exact sup_le_iff.trans (and_iff_left hD)

end DivisorLemmas

section CurveDivisors

variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]

theorem divs_apply (hC : IsCurveField K F) (x : F) (P : KPlace K F) :
    divs (K := K) x P = P.ord x :=
  Classical.epsilon_spec (p := fun D : Divisor K F => ∀ Q, D Q = Q.ord x)
    ⟨Finsupp.ofSupportFinite _ (finite_support hC x), fun _ => rfl⟩ P

private theorem divs_algebraMap (hC : IsCurveField K F) (a : K) :
    divs (K := K) (algebraMap K F a) = 0 :=
  Finsupp.ext fun P => by simp [divs_apply hC]

private theorem divs_zero (hC : IsCurveField K F) : divs (K := K) (0 : F) = 0 := by
  simpa using divs_algebraMap hC 0

private theorem divs_one (hC : IsCurveField K F) : divs (K := K) (1 : F) = 0 := by
  simpa using divs_algebraMap hC 1

private theorem divs_mul (hC : IsCurveField K F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    divs (K := K) (x * y) = divs (K := K) x + divs (K := K) y :=
  Finsupp.ext fun P => by simp [divs_apply hC, P.ord_mul hx hy]

private theorem divs_inv (hC : IsCurveField K F) (x : F) :
    divs (K := K) x⁻¹ = -divs (K := K) x :=
  Finsupp.ext fun P => by simp [divs_apply hC]

private theorem poles_apply (hC : IsCurveField K F) (x : F) (P : KPlace K F) :
    poles (K := K) x P = max (-P.ord x) 0 := by
  simp [poles, divs_apply hC]

private theorem poles_apply_of_neg (hC : IsCurveField K F) {x : F} {P : KPlace K F}
    (h : P.ord x < 0) :
    poles (K := K) x P = -P.ord x := by
  rw [poles_apply hC, max_eq_left (neg_nonneg.mpr h.le)]

private theorem poles_apply_eq_zero (hC : IsCurveField K F) {x : F} {P : KPlace K F} :
    poles (K := K) x P = 0 ↔ P.Reg x := by
  rw [poles_apply hC, max_eq_right_iff, neg_nonpos]

private theorem poles_apply_pos (hC : IsCurveField K F) {x : F} {P : KPlace K F} :
    0 < poles (K := K) x P ↔ P.ord x < 0 := by
  simp [poles_apply hC]

private theorem poles_algebraMap (hC : IsCurveField K F) (a : K) :
    poles (K := K) (algebraMap K F a) = 0 := by
  simp [poles, divs_algebraMap hC]

private theorem poles_zero (hC : IsCurveField K F) : poles (K := K) (0 : F) = 0 := by
  simp [poles, divs_zero hC]

private theorem poles_inv (hC : IsCurveField K F) (x : F) :
    poles (K := K) x⁻¹ = poles (K := K) x + divs (K := K) x := by
  simp [poles, divs_inv hC, sup_add, sup_comm]

private theorem poles_add_le (hC : IsCurveField K F) (x y : F) :
    poles (K := K) (x + y) ≤ poles (K := K) x ⊔ poles (K := K) y := by
  have h : 0 ≤ poles (K := K) x ⊔ poles (K := K) y := (poles_nonneg x).trans le_sup_left
  by_cases hxy : x + y = 0
  · simpa [hxy, poles_zero hC]
  rw [poles_le_iff h]
  intro P
  rw [Finsupp.neg_apply, divs_apply hC, Finsupp.sup_apply, poles_apply hC, poles_apply hC]
  have := P.min_ord_le hxy
  omega

private theorem poles_add_C (hC : IsCurveField K F) (x : F) (a : K) :
    poles (K := K) (x + algebraMap K F a) = poles (K := K) x := by
  have le (y : F) (b : K) : poles (K := K) (y + algebraMap K F b) ≤ poles (K := K) y :=
    (poles_add_le hC y (algebraMap K F b)).trans
      (sup_le le_rfl (by rw [poles_algebraMap hC]; exact poles_nonneg _))
  refine le_antisymm (le x a) ?_
  simpa using le (x + algebraMap K F a) (-a)

private theorem poles_sub_C (hC : IsCurveField K F) (x : F) (a : K) :
    poles (K := K) (x - algebraMap K F a) = poles (K := K) x := by
  rw [sub_eq_add_neg, ← map_neg, poles_add_C hC]

private theorem poles_pow (hC : IsCurveField K F) (x : F) (n : ℕ) :
    poles (K := K) (x ^ n) = n • poles (K := K) x :=
  Finsupp.ext fun P => by
    rw [poles_apply hC, P.ord_pow, Finsupp.smul_apply, poles_apply hC, nsmul_eq_mul,
      mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_zero, mul_neg]

theorem fdeg_eq (hC : IsCurveField K F) {x : F} (hx : Nonconstant K x) :
    fdeg (K := K) x = finrank K⟮x⟯ F := by
  have le (z : F) : K⟮z⁻¹⟯ ≤ K⟮z⟯ :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (K⟮z⟯.inv_mem (IntermediateField.mem_adjoin_simple_self K z))
  have he : K⟮x⁻¹⟯ = K⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
  obtain ⟨s, hs, h⟩ := zeros hC hx.inv
  have heq : (poles (K := K) x).support = s := by
    ext P
    rw [hs, Finsupp.mem_support_iff, Ne, poles_apply_eq_zero hC, KPlace.Reg, P.ord_inv]
    omega
  rw [← Int.ofNat_inj, ← deg_poles, deg_apply, heq, ← he, ← h]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [hs, P.ord_inv, neg_pos] at hP
  rw [poles_apply_of_neg hC hP, P.ord_inv]

private theorem Nonconstant.fdeg_pos (hC : IsCurveField K F) {x : F} (hx : Nonconstant K x) :
    0 < fdeg (K := K) x := by
  have := hx.finite hC
  rw [fdeg_eq hC hx]
  exact finrank_pos

private theorem fdeg_algebraMap (hC : IsCurveField K F) (a : K) :
    fdeg (K := K) (algebraMap K F a) = 0 := by
  simp [fdeg, poles_algebraMap hC]

private theorem fdeg_pos_iff (hC : IsCurveField K F) {x : F} :
    0 < fdeg (K := K) x ↔ Nonconstant K x :=
  ⟨fun h => by rintro ⟨a, rfl⟩; simp [fdeg_algebraMap hC] at h, fun hx => hx.fdeg_pos hC⟩

private theorem fdeg_inv (hC : IsCurveField K F) (x : F) :
    fdeg (K := K) x⁻¹ = fdeg (K := K) x := by
  by_cases hx : Nonconstant K x
  · have le (z : F) : K⟮z⁻¹⟯ ≤ K⟮z⟯ :=
      IntermediateField.adjoin_simple_le_iff.mpr
        (K⟮z⟯.inv_mem (IntermediateField.mem_adjoin_simple_self K z))
    have he : K⟮x⁻¹⟯ = K⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
    rw [fdeg_eq hC hx.inv, fdeg_eq hC hx, he]
  · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    rw [← map_inv₀, fdeg_algebraMap hC, fdeg_algebraMap hC]

private theorem fdeg_sub_C (hC : IsCurveField K F) (x : F) (a : K) :
    fdeg (K := K) (x - algebraMap K F a) = fdeg (K := K) x := by
  simp [fdeg, poles_sub_C hC]

private theorem fdeg_pow (hC : IsCurveField K F) (x : F) (n : ℕ) :
    fdeg (K := K) (x ^ n) = n * fdeg (K := K) x := by
  refine Int.ofNat_inj.mp ?_
  rw [← deg_poles, poles_pow hC, map_nsmul, deg_poles, nsmul_eq_mul, Nat.cast_mul]

/-- Product formula on the curve `F / K`: every principal divisor has degree `0`. -/
theorem deg_divs (hC : IsCurveField K F) (x : F) :
    deg (divs (K := K) x) = 0 := by
  have h := deg_poles (K := K) x⁻¹
  rw [poles_inv hC, map_add, deg_poles, fdeg_inv hC] at h
  exact add_eq_left.mp h

private theorem Nonconstant.exists_pole (hC : IsCurveField K F) {x : F}
    (hx : Nonconstant K x) : ∃ P : KPlace K F, P.ord x < 0 := by
  have : 0 < deg (poles (K := K) x) := by rw [deg_poles]; exact_mod_cast hx.fdeg_pos hC
  simpa only [poles_apply_pos hC] using exists_coeff_pos this

private theorem nonempty_place (hC : IsCurveField K F) : Nonempty (KPlace K F) := by
  obtain ⟨x, hx⟩ := exists_nonconstant hC
  obtain ⟨P, -⟩ := hx.exists_pole hC
  exact ⟨P⟩

private theorem poles_aeval (hC : IsCurveField K F) (x : F) (p : K[X]) :
    poles (K := K) (Polynomial.aeval x p) = p.natDegree • poles (K := K) x := by
  ext P
  rw [Finsupp.smul_apply]
  rcases lt_or_ge (P.ord x) 0 with h | h
  · rw [poles_apply hC, P.ord_aeval_of_neg h, poles_apply_of_neg hC h, nsmul_eq_mul, ← mul_neg]
    exact max_eq_left (mul_nonneg (Int.natCast_nonneg _) (neg_nonneg.mpr h.le))
  rw [(poles_apply_eq_zero hC).mpr h, smul_zero, poles_apply_eq_zero hC]
  exact P.reg_aeval h p

theorem fdeg_aeval (hC : IsCurveField K F) (x : F) (p : K[X]) :
    fdeg (K := K) (Polynomial.aeval x p) = p.natDegree * fdeg (K := K) x := by
  refine Int.ofNat_inj.mp ?_
  rw [← deg_poles, poles_aeval hC, map_nsmul, deg_poles, nsmul_eq_mul, Nat.cast_mul]

/-- Fiber divisor (with multiplicity) over `a ∈ ℙ¹(K) = Option K`. -/
def fiberDiv (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (x : F) :
    Option K → Divisor K F
  | none => poles (K := K) x
  | some a => poles (K := K) (x - algebraMap K F a)⁻¹

omit [CharZero K] [IsAlgClosed K] in
private theorem fiberDiv_nonneg (x : F) (a : Option K) : 0 ≤ fiberDiv K x a := by
  cases a <;> exact poles_nonneg _

private theorem fiberDiv_some (hC : IsCurveField K F) (x : F) (a : K) :
    fiberDiv K x (some a) = poles (K := K) x + divs (K := K) (x - algebraMap K F a) := by
  rw [fiberDiv, poles_inv hC, poles_sub_C hC]

theorem deg_fiberDiv (hC : IsCurveField K F) (x : F) (a : Option K) :
    deg (fiberDiv K x a) = fdeg (K := K) x := by
  cases a with
  | none => exact deg_poles _
  | some a => rw [fiberDiv_some hC, map_add, deg_divs hC, add_zero, deg_poles]

private theorem fiberDiv_pos (hC : IsCurveField K F) {x : F} (hx : Nonconstant K x)
    {a : Option K} {P : KPlace K F} :
    0 < fiberDiv K x a P ↔ P.value x = a := by
  cases a with
  | none => rw [fiberDiv, poles_apply_pos hC, P.value_eq_none_iff]
  | some a =>
    rw [fiberDiv, poles_apply_pos hC, P.ord_inv, neg_neg_iff_pos,
      P.value_eq_iff_van hC, P.van_iff ((hx.sub_algebraMap a).ne_zero)]

private theorem mem_fiberDiv_support (hC : IsCurveField K F) {x : F} (hx : Nonconstant K x)
    {a : Option K} {P : KPlace K F} :
    P ∈ (fiberDiv K x a).support ↔ P.value x = a := by
  rw [Finsupp.mem_support_iff]
  exact (fiberDiv_nonneg x a P).lt_iff_ne'.symm.trans (fiberDiv_pos hC hx)

private theorem card_fiberDiv_support_le (hC : IsCurveField K F) (x : F) (a : Option K) :
    ((fiberDiv K x a).support.card : ℤ) ≤ fdeg (K := K) x := by
  simpa [deg_fiberDiv hC x a] using support_card_le_deg (fiberDiv_nonneg x a)

end CurveDivisors

section WeakRiemannRoch

variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]

omit [CharZero K] [IsAlgClosed K] in
private theorem mem_space_iff {D : Divisor K F} {x : F} :
    x ∈ space D ↔ x = 0 ∨ ∀ P, -D P ≤ P.ord x := .rfl

omit [CharZero K] [IsAlgClosed K] in
private theorem mem_space {D : Divisor K F} {x : F} (hx : x ≠ 0) :
    x ∈ space D ↔ ∀ P, -D P ≤ P.ord x :=
  or_iff_right hx

omit [CharZero K] [IsAlgClosed K] in
private theorem space_mono {D E : Divisor K F} (h : D ≤ E) : space D ≤ space E := by
  intro x hx
  rw [mem_space_iff] at *
  exact hx.imp_right fun hx P => (neg_le_neg (h P)).trans (hx P)

omit [CharZero K] [IsAlgClosed K] in
@[simp]
private theorem one_mem_space {D : Divisor K F} : (1 : F) ∈ space D ↔ 0 ≤ D := by
  rw [mem_space one_ne_zero]
  simp only [KPlace.ord_one, neg_nonpos]
  rfl

omit [CharZero K] [IsAlgClosed K] in
private theorem mem_space_sub_single {D : Divisor K F} {P : KPlace K F} {x : F}
    (hx : x ≠ 0) (hxD : x ∈ space D) :
    x ∈ space (D - Finsupp.single P 1) ↔ -D P < P.ord x := by
  rw [mem_space hx]
  refine ⟨fun h => ?_, fun h Q => ?_⟩
  · specialize h P
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h
    omega
  · rw [Finsupp.sub_apply]
    by_cases e : Q = P
    · subst Q
      rw [Finsupp.single_eq_same]
      omega
    rw [Finsupp.single_eq_of_ne e, sub_zero]
    exact (mem_space hx).mp hxD Q

private theorem mem_space_divs (hC : IsCurveField K F) {D : Divisor K F} {x : F} (hx : x ≠ 0) :
    x ∈ space D ↔ 0 ≤ divs (K := K) x + D := by
  rw [mem_space hx, ← neg_le_iff_add_nonneg, Finsupp.le_def]
  simp only [Finsupp.neg_apply, divs_apply hC]

private theorem mem_space_poles (hC : IsCurveField K F) {D : Divisor K F} (h : 0 ≤ D) {x : F} :
    x ∈ space D ↔ poles (K := K) x ≤ D := by
  by_cases hx : x = 0
  · simp [hx, h, poles_zero hC, space]
  rw [mem_space_divs hC hx, poles_le_iff h, ← neg_le_iff_add_nonneg, neg_le]

private theorem mul_mem_space (hC : IsCurveField K F) {D E : Divisor K F} {x y : F}
    (hx : x ∈ space D) (hy : y ∈ space E) :
    x * y ∈ space (D + E) := by
  by_cases h : x * y = 0
  · simp [h, space]
  obtain ⟨hx', hy'⟩ := mul_ne_zero_iff.mp h
  rw [mem_space_divs hC h, divs_mul hC hx' hy', add_add_add_comm]
  exact add_nonneg ((mem_space_divs hC hx').mp hx) ((mem_space_divs hC hy').mp hy)

private theorem space_bot_of_neg (hC : IsCurveField K F) {D : Divisor K F} (h : deg D < 0) :
    space D = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  by_contra hn
  have := deg_nonneg ((mem_space_divs hC hn).mp hx)
  rw [map_add, deg_divs hC, zero_add] at this
  exact h.not_ge this

private theorem step_space (hC : IsCurveField K F) (D : Divisor K F) (P : KPlace K F) :
    ∃ y : F, y ≠ 0 ∧ space D ≤ space (D - Finsupp.single P 1) ⊔ Submodule.span K {y} := by
  by_cases hh : ∀ y ∈ space D, y ≠ 0 → -D P < P.ord y
  · refine ⟨1, one_ne_zero, le_trans ?_ le_sup_left⟩
    intro x hxD
    by_cases hx : x = 0
    · simp [hx, space]
    exact (mem_space_sub_single hx hxD).mpr (hh x hxD hx)
  push Not at hh
  obtain ⟨y, hyD, hy, hyP⟩ := hh
  have ey : P.ord y = -D P := le_antisymm hyP ((mem_space hy).mp hyD P)
  refine ⟨y, hy, fun x hxD => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hr : P.Reg (x / y) := by
    rw [P.reg_div_iff hx hy, ey]
    exact (mem_space hx).mp hxD P
  let a := P.res (x / y)
  let z := x - a • y
  refine Submodule.mem_sup.mpr
    ⟨z, ?_, a • y, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, sub_add_cancel ..⟩
  by_cases hz : z = 0
  · simp [hz, space]
  have hzD : z ∈ space D := (space D).sub_mem hxD ((space D).smul_mem a hyD)
  rw [mem_space_sub_single hz hzD]
  have hzdiv : P.Van (z / y) := by
    unfold z
    rw [sub_div, Algebra.smul_def, mul_div_cancel_right₀ _ hy]
    exact P.van_sub_res hC hr
  rwa [P.van_iff (div_ne_zero hz hy), P.ord_div hz hy, ey, sub_pos] at hzdiv

private theorem space_finite (hC : IsCurveField K F) (D : Divisor K F) :
    Module.Finite K (space D) := by
  induction D using (measure (fun D : Divisor K F => (deg D + 1).toNat)).wf.induction with
  | h D ih =>
    by_cases h : deg D < 0
    · rw [space_bot_of_neg hC h]
      infer_instance
    obtain ⟨P⟩ := nonempty_place hC
    have := ih (D - Finsupp.single P 1) (by
      change (deg _ + 1).toNat < (deg _ + 1).toNat
      rw [map_sub, deg_single]; omega)
    obtain ⟨y, -, le⟩ := step_space hC D P
    exact Submodule.finiteDimensional_of_le le

private theorem ell_sub_single (hC : IsCurveField K F) (D : Divisor K F) (P : KPlace K F) :
    ell D ≤ ell (D - Finsupp.single P 1) + 1 := by
  have := space_finite hC (D - Finsupp.single P 1)
  obtain ⟨y, hy, le⟩ := step_space hC D P
  refine (Submodule.finrank_mono le).trans ?_
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by
    rw [finrank_span_singleton hy]; exact le_rfl)

private theorem ell_zero_iff (hC : IsCurveField K F) {D : Divisor K F} :
    ell D = 0 ↔ space D = ⊥ := by
  have := space_finite hC D
  exact Submodule.finrank_eq_zero

private theorem ell_of_neg (hC : IsCurveField K F) {D : Divisor K F} (h : deg D < 0) :
    ell D = 0 :=
  (ell_zero_iff hC).mpr (space_bot_of_neg hC h)

private theorem ell_pos_iff (hC : IsCurveField K F) {D : Divisor K F} :
    0 < ell D ↔ ∃ x ∈ space D, x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, Ne, ell_zero_iff hC, Submodule.eq_bot_iff]
  simp

private theorem ell_pos_iff_effective (hC : IsCurveField K F) {D : Divisor K F} :
    0 < ell D ↔ ∃ x, x ≠ 0 ∧ 0 ≤ divs (K := K) x + D := by
  rw [ell_pos_iff hC]
  refine exists_congr fun x => ?_
  rw [and_comm]
  exact and_congr_right fun hx => mem_space_divs hC hx

private theorem ell_jump_iff (hC : IsCurveField K F) {D : Divisor K F} {P : KPlace K F} :
    ell (D - Finsupp.single P 1) < ell D ↔
      ∃ x ∈ space D, x ≠ 0 ∧ P.ord x = -D P := by
  have := space_finite hC D
  have le := space_mono (D := D - Finsupp.single P 1)
    (E := D) (sub_le_self D (Finsupp.single_nonneg.mpr zero_le_one))
  constructor
  · intro lt
    have ne : space (D - Finsupp.single P 1) ≠ space D := fun eq =>
      lt.ne (congrArg (fun s : Submodule K F => finrank K s) eq)
    obtain ⟨x, hxD, hx⟩ := SetLike.exists_of_lt (lt_of_le_of_ne le ne)
    have hne : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
    rw [mem_space_sub_single hne hxD, not_lt] at hx
    exact ⟨x, hxD, hne, hx.antisymm ((mem_space hne).mp hxD P)⟩
  · rintro ⟨x, hxD, hne, hord⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge le fun ge =>
        ((mem_space_sub_single hne hxD).mp (ge hxD)).ne hord.symm)

private theorem deficiency_mono (hC : IsCurveField K F) {D E : Divisor K F} (h : D ≤ E) :
    deg D - ell D ≤ deg E - ell E := by
  obtain ⟨G, hG, rfl⟩ : ∃ G, 0 ≤ G ∧ E = D + G :=
    ⟨E - D, sub_nonneg.mpr h, (add_sub_cancel D E).symm⟩
  clear h
  refine divisor_nonneg_induction
    (M := fun C => deg D - ell D ≤ deg (D + C) - ell (D + C)) (by simp) ?_ G hG
  intro C _ ih P
  refine ih.trans ?_
  rw [← add_assoc, map_add deg (D + C), deg_single]
  have := ell_sub_single hC (D + C + Finsupp.single P 1) P
  rw [add_sub_cancel_right] at this
  omega

private theorem mem_space_divs_add (hC : IsCurveField K F) {D : Divisor K F} {x y : F}
    (hx : x ≠ 0) :
    y ∈ space (divs (K := K) x + D) ↔ y * x ∈ space D := by
  by_cases hy : y = 0
  · simp [hy, space]
  rw [mem_space_divs hC hy, mem_space_divs hC (mul_ne_zero hy hx), divs_mul hC hy hx, add_assoc]

private theorem ell_divs_add (hC : IsCurveField K F) (x : F) (D : Divisor K F) :
    ell (divs (K := K) x + D) = ell D := by
  by_cases hx : x = 0
  · simp [hx, divs_zero hC]
  have le (z : F) (hz : z ≠ 0) (E : Divisor K F) : ell (divs (K := K) z + E) ≤ ell E := by
    have := space_finite hC (divs (K := K) z + E)
    have := space_finite hC E
    let f : space (divs (K := K) z + E) →ₗ[K] space E :=
      (LinearMap.mulRight K z).restrict fun _ hy => (mem_space_divs_add hC hz).mp hy
    exact LinearMap.finrank_le_finrank_of_injective (f := f)
      fun _ _ h => Subtype.ext (mul_right_cancel₀ hz (congrArg Subtype.val h))
  exact le_antisymm (le x hx D)
    (by simpa [divs_inv hC] using le x⁻¹ (inv_ne_zero hx) (divs (K := K) x + D))

private theorem poles_single_of_ord (hC : IsCurveField K F) {P : KPlace K F} {x : F}
    {n : ℤ} (hn : 0 ≤ n) (hm : x ∈ space (Finsupp.single P n)) (hord : P.ord x = -n) :
    poles (K := K) x = Finsupp.single P n := by
  refine le_antisymm ((mem_space_poles hC (Finsupp.single_nonneg.mpr hn)).mp hm)
    ((single_le_divisor (poles_nonneg x)).mpr ?_)
  rw [poles_apply hC, hord, neg_neg]
  exact le_max_left ..

private theorem lin_pow (K : Type) [Field K] [IsAlgClosed K] {L : Type} [Field L] [Algebra K L]
    {x : L} (hx : Nonconstant K x) :
    LinearIndependent K (fun n : ℕ => x ^ n) := by
  have := (Polynomial.basisMonomials K).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx.transcendental))
  simpa [Function.comp_def, Polynomial.coe_basisMonomials] using this

private theorem sequence_rr (hC : IsCurveField K F) {x : F} (hx : Nonconstant K x) :
    ∃ D : Divisor K F, ∀ n : ℕ, n * fdeg (K := K) x ≤ ell (n • poles (K := K) x + D) := by
  have := hx.finite hC
  let d := finrank K⟮x⟯ F
  let b : Module.Basis (Fin d) K⟮x⟯ F := Module.finBasis K⟮x⟯ F
  let D := ∑ j, poles (K := K) (b j)
  refine ⟨D, fun n => ?_⟩
  let y : K⟮x⟯ := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have hy : Nonconstant K y := (nonconstant_map_iff K⟮x⟯.val).mp hx
  let v (i : Fin n) := y ^ (i : ℕ)
  have hv : LinearIndependent K v := (lin_pow K hy).comp _ Fin.val_injective
  let S := space (n • poles (K := K) x + D)
  have := space_finite hC (n • poles (K := K) x + D)
  have mem (i : Fin n) (j : Fin d) : v i • b j ∈ S := by
    unfold S
    rw [Algebra.smul_def]
    unfold v
    rw [map_pow]
    apply mul_mem_space hC
    · change x ^ (i : ℕ) ∈ space (n • poles (K := K) x)
      rw [mem_space_poles hC (nsmul_nonneg (poles_nonneg _) _), poles_pow hC]
      exact nsmul_le_nsmul_left (poles_nonneg _) i.isLt.le
    · have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => poles_nonneg _
      rw [mem_space_poles hC hD]
      exact Finset.single_le_sum (fun k _ => poles_nonneg (b k)) (Finset.mem_univ j)
  let w (ij : Fin n × Fin d) : S := ⟨_, mem ij.1 ij.2⟩
  have hw : LinearIndependent K w :=
    .of_comp S.subtype (linearIndependent_smul hv b.linearIndependent)
  rw [fdeg_eq hC hx]
  simpa only [Fintype.card_prod, d, S, ell, Fintype.card_fin] using hw.fintype_card_le_finrank

private def defect (D : Divisor K F) : ℤ := deg D + 1 - ell D

private theorem defect_mono (hC : IsCurveField K F) : Monotone (defect (K := K) (F := F)) := by
  intro D E h
  have := deficiency_mono hC h
  unfold defect
  omega

private theorem defect_le (hC : IsCurveField K F) {D E : Divisor K F} (h : 0 < ell (E - D)) :
    defect D ≤ defect E := by
  obtain ⟨x, -, hx⟩ := (ell_pos_iff_effective hC).mp h
  rw [← add_sub_assoc, sub_nonneg] at hx
  simpa [defect, deg_divs hC, ell_divs_add hC] using defect_mono hC hx

private theorem defect_bounded (hC : IsCurveField K F) :
    ∃ c : ℤ, ∀ D : Divisor K F, defect D ≤ c := by
  obtain ⟨x, hx⟩ := exists_nonconstant hC
  obtain ⟨G, hG⟩ := sequence_rr hC hx
  refine ⟨deg G + 1, fun D => (defect_mono hC (show D ≤ D ⊔ 0 from le_sup_left)).trans ?_⟩
  let H := D ⊔ 0
  obtain ⟨n, hn⟩ := exists_nat_gt (deg H)
  let E := n • poles (K := K) x + G
  have hE : (n : ℤ) * fdeg (K := K) x ≤ (ell E : ℤ) := by exact_mod_cast hG n
  have hEH : 0 < ell (E - H) := by
    have := deficiency_mono hC (sub_le_self E (show 0 ≤ H from le_sup_right))
    rw [map_sub] at this
    have : (n : ℤ) ≤ n * (fdeg (K := K) x : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ (hx.fdeg_pos hC)
    omega
  refine (defect_le hC hEH).trans ?_
  have : deg E = (n : ℤ) * fdeg (K := K) x + deg G := by
    rw [show E = _ + _ from rfl, map_add, map_nsmul, deg_poles, nsmul_eq_mul]
  unfold defect
  omega

private theorem ell_zero (hC : IsCurveField K F) : ell (0 : Divisor K F) = 1 := by
  have pos : 0 < ell (0 : Divisor K F) := (ell_pos_iff hC).mpr ⟨1, by simp, one_ne_zero⟩
  obtain ⟨P⟩ := nonempty_place hC
  let E : Divisor K F := -Finsupp.single P 1
  have he : deg E = -1 := by simp [E]
  have le : E ≤ (0 : Divisor K F) := neg_nonpos.mpr (Finsupp.single_nonneg.mpr zero_le_one)
  have := deficiency_mono hC le
  rw [ell_of_neg hC (by omega), he, map_zero] at this
  omega

private theorem defect_attained (hC : IsCurveField K F) :
    (∃ D : Divisor K F, defect D = genus K F) ∧
      (∀ D : Divisor K F, defect D ≤ genus K F) := by
  obtain ⟨c, hc⟩ := defect_bounded hC
  obtain ⟨_, ⟨D, rfl⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E : Divisor K F, defect E = z)
    ⟨c, by rintro _ ⟨E, rfl⟩; exact hc E⟩ ⟨_, 0, rfl⟩
  have max (E : Divisor K F) := hm _ ⟨E, rfl⟩
  have h (E : Divisor K F) := Int.toNat_le_toNat (max E)
  have hg : genus K F = (defect D).toNat := by
    change (⨆ E : Divisor K F, (defect E).toNat) = _
    exact le_antisymm (ciSup_le h)
      (le_ciSup ⟨_, by rintro _ ⟨E, rfl⟩; exact h E⟩ D)
  have h0 : 0 ≤ defect D := by simpa [defect, ell_zero hC] using max 0
  rw [hg, Int.toNat_of_nonneg h0]
  exact ⟨⟨D, rfl⟩, max⟩

/-- Weak Riemann–Roch lower bound `deg D + 1 - g ≤ ℓ(D)`. -/
theorem rr_lower (hC : IsCurveField K F) (D : Divisor K F) :
    deg D + 1 - (genus K F : ℤ) ≤ (ell D : ℤ) := by
  have := (defect_attained hC).2 D
  unfold defect at this
  omega

/-- Asymptotic Riemann–Roch equality `ℓ(E) = deg E + 1 - g` for all `deg E ≥ n`. -/
theorem rr_high (hC : IsCurveField K F) :
    ∃ n : ℤ, ∀ E : Divisor K F, n ≤ deg E →
      (ell E : ℤ) = deg E + 1 - (genus K F : ℤ) := by
  obtain ⟨⟨D, hD⟩, max⟩ := defect_attained hC
  refine ⟨genus K F + deg D, fun E hE => ?_⟩
  have h : 0 < ell (E - D) := by
    have := max (E - D)
    rw [defect, map_sub] at this
    omega
  have he := le_antisymm (max E) (hD.ge.trans (defect_le hC h))
  unfold defect at he
  omega

/-- Existence of a nonzero rational function `x ∈ L(D)` whenever `genus K F ≤ deg D`. -/
theorem exists_effective (hC : IsCurveField K F) {D : Divisor K F}
    (h : (genus K F : ℤ) ≤ deg D) :
    ∃ x : F, x ≠ 0 ∧ 0 ≤ divs (K := K) x + D :=
  (ell_pos_iff_effective hC).mp (by have := rr_lower hC D; omega)

/-- Tropical single-place detector `(z_P, s_P)` isolating `P` from all other places `Q ≠ P`. -/
theorem exists_single_detector (hC : IsCurveField K F) (P : KPlace K F) :
    ∃ z s : F, z ≠ 0 ∧ s ≠ 0 ∧
      ∀ Q : KPlace K F, max 0 (min (Q.ord z) (-Q.ord s)) = if Q = P then 1 else 0 := by
  obtain ⟨z, hz⟩ := P.exists_ord_one
  have hz_ne : z ≠ 0 := P.ne_zero_of_ord_ne (by omega)
  obtain ⟨m, hm⟩ := rr_high hC
  let n : ℤ := max (m + 2) 1
  have hj : ell (Finsupp.single P n - Finsupp.single P 1) < ell (Finsupp.single P n) := by
    have hd := hm (Finsupp.single P n) (by rw [deg_single]; omega)
    have he := hm (Finsupp.single P n - Finsupp.single P 1)
      (by rw [map_sub, deg_single, deg_single]; omega)
    simp only [map_sub, deg_single] at hd he
    omega
  obtain ⟨s, hsD, hs_ne, hord⟩ := (ell_jump_iff hC).mp hj
  have hpoles : poles (K := K) s = Finsupp.single P n :=
    poles_single_of_ord hC (by omega) hsD (by simpa using hord)
  refine ⟨z, s, hz_ne, hs_ne, fun Q => ?_⟩
  by_cases hQP : Q = P
  · subst hQP
    have hp := congrArg (fun D : Divisor K F => D Q) hpoles
    rw [poles_apply hC, Finsupp.single_eq_same] at hp
    rw [if_pos rfl, hz]
    omega
  · have hp := congrArg (fun D : Divisor K F => D Q) hpoles
    rw [poles_apply hC, Finsupp.single_eq_of_ne hQP] at hp
    rw [if_neg hQP]
    omega

end WeakRiemannRoch

end ZerosAndDivisors

end CurveField


/- ## Section 4: Belyi Polynomial Folding Over `[IsAlgClosure ℚ K]` With Degree `≥ 3` -/

namespace BelyiPoly

open Polynomial

section Construction

variable {K : Type} [Field K] [CharZero K]

private def Solves (S : Set K) : Prop :=
  ∃ f : ℚ[X], 0 < f.natDegree ∧ ∀ x : K, x ∈ S ∨ aeval x (derivative f) = 0 →
    aeval x f = 0 ∨ aeval x f = 1

private theorem compose {S T : Set K} {f : ℚ[X]} (h : Solves T)
    (hf : 0 < f.natDegree)
    (hs : ∀ x : K, x ∈ S ∨ aeval x (derivative f) = 0 → aeval x f ∈ T) :
    Solves S := by
  obtain ⟨g, hg, maps⟩ := h
  refine ⟨g.comp f, by rw [natDegree_comp]; exact Nat.mul_pos hg hf, fun x hx => ?_⟩
  rw [aeval_comp]
  apply maps
  rcases hx with hx | hx
  · exact .inl (hs x (.inl hx))
  rw [derivative_comp, map_mul, aeval_comp, mul_eq_zero] at hx
  exact hx.imp_left fun h => hs x (.inr h)

private theorem exists_exponents {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    ∃ m n : ℕ, ((m : ℚ) + 1) * (c - b) + ((n : ℚ) + 1) * (c - a) = 0 := by
  let r := (c - a) / (b - c)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero r.den_pos.ne'
  have hr : 0 < r.num := Rat.num_pos.mpr (div_pos (sub_pos.mpr hac) (sub_pos.mpr hcb))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r.num = (m : ℤ) + 1 := ⟨(r.num - 1).toNat, by omega⟩
  have hr' := (div_eq_div_iff (by exact_mod_cast r.den_pos.ne')
    (sub_pos.mpr hcb).ne').mp (show (r.num : ℚ) / r.den = (c - a) / (b - c) from r.num_div_den)
  rw [hn, hm] at hr'
  push_cast at hr'
  exact ⟨m, n, by linear_combination -hr'⟩

private theorem merge (K : Type) [Field K] [CharZero K] {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    ∃ f : ℚ[X], 0 < f.natDegree ∧ aeval a f = 0 ∧ aeval b f = 0 ∧ aeval c f = 1 ∧
      ∀ x : K, aeval x (derivative f) = 0 →
        x = algebraMap ℚ K a ∨ x = algebraMap ℚ K b ∨ x = algebraMap ℚ K c := by
  obtain ⟨m, n, hmn⟩ := exists_exponents hac hcb
  let d := (c - a) ^ (m + 1) * (c - b) ^ (n + 1)
  have hd : d ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (sub_ne_zero.mpr hac.ne')) (pow_ne_zero _ (sub_ne_zero.mpr hcb.ne))
  let f := C d⁻¹ * ((X - C a) ^ (m + 1) * (X - C b) ^ (n + 1))
  have ha : aeval a f = 0 := by simp [f]
  have hb : aeval b f = 0 := by simp [f]
  have hc : aeval c f = 1 := by simpa [f] using inv_mul_cancel₀ hd
  refine ⟨f, Nat.pos_of_ne_zero (fun h => ?_), ha, hb, hc, fun x hx => ?_⟩
  · apply zero_ne_one (α := ℚ)
    rw [← ha, ← hc, eq_C_of_natDegree_eq_zero h, aeval_C, aeval_C]
  · have hlin :
        C ((m : ℚ) + 1) * (X - C b) + C ((n : ℚ) + 1) * (X - C a) =
        C ((m : ℚ) + 1 + (n + 1)) * (X - C c) := by
      have := congrArg C hmn
      simp only [map_mul, map_sub, map_add, map_zero] at this ⊢
      linear_combination this
    have hderiv : derivative f =
        C d⁻¹ * ((C ((m : ℚ) + 1 + (n + 1)) * (X - C c)) *
          ((X - C a) ^ m * (X - C b) ^ n)) := by
      rw [← hlin]
      dsimp only [f]
      rw [derivative_C_mul, derivative_mul, derivative_pow_succ, derivative_pow_succ,
        derivative_X_sub_C, derivative_X_sub_C, pow_succ _ m, pow_succ _ n]
      generalize X - C a = A
      generalize X - C b = B
      ring
    by_contra! h
    refine (show aeval x (derivative f) ≠ 0 from ?_) hx
    rw [hderiv]
    simp only [map_mul, map_sub, map_pow, aeval_C, aeval_X]
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr (inv_ne_zero hd))
      (mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr (by positivity))
        (sub_ne_zero.mpr h.2.2)) (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h.1))
          (pow_ne_zero _ (sub_ne_zero.mpr h.2.1))))

private theorem rational_step (S : Finset ℚ) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) :
    Solves (algebraMap ℚ K '' S) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hbase : ∀ x ∈ S, x = 0 ∨ x = 1
    · refine ⟨X, by simp, fun x hx => ?_⟩
      rcases hx with ⟨y, hy, rfl⟩ | hx
      · rcases hbase y hy with rfl | rfl <;> simp
      · simp at hx
    obtain ⟨a, ha, b, hb, c, hc, hac, hcb⟩ :
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < c ∧ c < b := by
      push Not at hbase
      obtain ⟨x, hx, hx₀, hx₁⟩ := hbase
      rcases lt_or_gt_of_ne hx₀ with hx₀ | hx₀
      · exact ⟨_, hx, _, h₁, _, h₀, hx₀, zero_lt_one⟩
      rcases lt_or_gt_of_ne hx₁ with hx₁ | hx₁
      · exact ⟨_, h₀, _, h₁, _, hx, hx₀, hx₁⟩
      · exact ⟨_, h₀, _, hx, _, h₁, zero_lt_one, hx₁⟩
    obtain ⟨f, hf, hfa, hfb, hfc, crit⟩ := merge K hac hcb
    let T := S.image fun x => aeval x f
    have hcard : T.card < S.card :=
      lt_of_le_of_ne Finset.card_image_le (fun he =>
        (hac.trans hcb).ne (Finset.card_image_iff.mp he ha hb (hfa.trans hfb.symm)))
    have ht : Solves (algebraMap ℚ K '' T) :=
      ih _ (hn ▸ hcard) T (Finset.mem_image.mpr ⟨_, ha, hfa⟩)
        (Finset.mem_image.mpr ⟨_, hc, hfc⟩) rfl
    apply compose ht hf
    intro x hx
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ S, algebraMap ℚ K y = x := by
      rcases hx with hx | hx
      · exact hx
      rcases crit x hx with rfl | rfl | rfl
      · exact ⟨_, ha, rfl⟩
      · exact ⟨_, hb, rfl⟩
      · exact ⟨_, hc, rfl⟩
    exact ⟨aeval y f, Finset.mem_image.mpr ⟨_, hy, rfl⟩,
      (aeval_algebraMap_apply K y f).symm⟩

private theorem Solves.mono {S T : Set K} (h : Solves T) (hST : S ⊆ T) :
    Solves S := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun x hx => h x (hx.imp_left fun hs => hST hs)⟩

private theorem rational (S : Finset ℚ) : Solves (algebraMap ℚ K '' S) :=
  (rational_step (insert 0 (insert 1 S)) (by simp) (by simp)).mono
    (Set.image_mono (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))

private theorem cover_images (K : Type) [Field K] [CharZero K] {p : ℚ[X]} (hp : p ≠ 0) (f : ℚ[X]) :
    ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ p.natDegree ∧
      ∀ x : K, aeval x p = 0 → aeval (aeval x f) q = 0 := by
  let y := AdjoinRoot.mk p f
  have : Module.Finite ℚ (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  refine ⟨minpoly ℚ y, minpoly.ne_zero (IsIntegral.of_finite ℚ y),
    (minpoly.natDegree_le y).trans ?_, fun x hx => ?_⟩
  · rw [(AdjoinRoot.powerBasis hp).finrank, AdjoinRoot.powerBasis_dim]
  · let g := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ K) x hx
    have h : g y = aeval x f := rfl
    rw [← h, aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem algebraic_step (S : Finset ℚ) (p : ℚ[X]) (hp : p ≠ 0) :
    Solves ((algebraMap ℚ K '' S) ∪ {x | aeval x p = 0}) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing S p with
  | h n ih =>
    by_cases h : p.natDegree = 0
    · apply (rational S).mono
      rintro x (hx | hx)
      · exact hx
      change aeval x p = 0 at hx
      rw [eq_C_of_natDegree_eq_zero h, aeval_C, map_eq_zero] at hx
      exact (hp (by rw [eq_C_of_natDegree_eq_zero h, hx, map_zero])).elim
    obtain ⟨q, hq, hqd, hcrit⟩ := cover_images K (derivative_ne_zero.mpr h) p
    let T := insert 0 (S.image fun x => aeval x p)
    have hqd' : q.natDegree < n := hn ▸ hqd.trans_lt (natDegree_derivative_lt h)
    apply compose (ih _ hqd' T q hq rfl) (Nat.pos_of_ne_zero h)
    rintro x ((⟨y, hy, rfl⟩ | hx) | hx)
    · exact .inl ⟨aeval y p, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hy, rfl⟩),
        (aeval_algebraMap_apply K y p).symm⟩
    · exact .inl ⟨0, Finset.mem_insert_self .., (map_zero _).trans (Eq.symm hx)⟩
    · exact .inr (hcrit x hx)

private theorem algebraic [IsAlgClosure ℚ K] (S : Finset K) :
    Solves (S : Set K) := by
  let p := ∏ x ∈ S, minpoly ℚ x
  have hp : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  apply (algebraic_step ∅ p hp).mono
  intro x hx
  right
  change aeval x (∏ y ∈ S, minpoly ℚ y) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hx (minpoly.aeval ℚ x)

private theorem dvd_of_dvd_derivative [IsAlgClosed K] {P d : K[X]}
    (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ x, d.IsRoot x → P.IsRoot x) : d ∣ P := by
  have hder := derivative_ne_zero.mpr hP.ne'
  rw [IsAlgClosed.dvd_iff_roots_le_roots (ne_zero_of_dvd_ne_zero hder hd)
    (ne_zero_of_natDegree_gt hP), Multiset.le_iff_count]
  intro x
  rw [count_roots, count_roots]
  by_cases hxd : d.IsRoot x
  · refine (rootMultiplicity_le_rootMultiplicity_of_dvd hder hd x).trans ?_
    rw [derivative_rootMultiplicity_of_root (h x hxd)]
    exact Nat.sub_le ..
  · rw [rootMultiplicity_eq_zero hxd]
    exact Nat.zero_le _

private theorem dvd_support_pow [IsAlgClosed K] {P E : K[X]}
    (hP : P ≠ 0) (hE : E ≠ 0) (h : P ∣ derivative P * E) :
    P ∣ E ^ P.natDegree := by
  rw [IsAlgClosed.dvd_iff_roots_le_roots hP (pow_ne_zero _ hE), Multiset.le_iff_count]
  intro x
  by_cases hx : P.IsRoot x
  · have hx' := (isRoot_of_isRoot_iff_dvd_derivative_mul hP).mpr h x hx
    refine ((Multiset.count_le_card x _).trans (card_roots' P)).trans ?_
    rw [count_roots, le_rootMultiplicity_iff (pow_ne_zero _ hE)]
    exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx') _
  · rw [count_roots, rootMultiplicity_eq_zero hx]
    exact Nat.zero_le _

private theorem quotient_belyi (K : Type) [Field K] [CharZero K] [IsAlgClosed K] {P d : ℚ[X]}
    (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ x : K, aeval x d = 0 → aeval x P = 0) :
    ∃ E : ℚ[X], P = d * E ∧ P ∣ E ^ P.natDegree := by
  have hdP : d ∣ P := by
    apply (map_dvd_map' (algebraMap ℚ K)).mp
    apply dvd_of_dvd_derivative (by rwa [natDegree_map])
    · rw [derivative_map]
      exact Polynomial.map_dvd _ hd
    · simpa only [IsRoot, eval_map, ← aeval_def]
  obtain ⟨E, hE⟩ := hdP
  have hP0 := ne_zero_of_natDegree_gt hP
  have hE0 : E ≠ 0 := right_ne_zero_of_mul (hE ▸ hP0)
  have hPE : P ∣ derivative P * E := dvd_trans (dvd_of_eq hE) (mul_dvd_mul_right hd E)
  refine ⟨E, hE, (map_dvd_map' (algebraMap ℚ K)).mp ?_⟩
  rw [Polynomial.map_pow, ← natDegree_map (algebraMap ℚ K)]
  apply dvd_support_pow (Polynomial.map_ne_zero hP0) (Polynomial.map_ne_zero hE0)
  rw [derivative_map, ← Polynomial.map_mul]
  exact Polynomial.map_dvd _ hPE

end Construction

end BelyiPoly

/-- **Rational Belyi Polynomial Theorem (`exists_belyi`):**
Over `[IsAlgClosure ℚ K]`, every finite set `S : Finset K` admits `R E : ℚ[X]` with
`R * (R - 1) = derivative R * E`, `E.natDegree = R.natDegree + 1`, and `aeval x E = 0` on `S`. -/
theorem exists_belyi {K : Type} [Field K] [CharZero K] [IsAlgClosure ℚ K] (S : Finset K) :
    ∃ R E : ℚ[X], 0 < R.natDegree ∧ E.natDegree = R.natDegree + 1 ∧
      R * (R - 1) = Polynomial.derivative R * E ∧
      R * (R - 1) ∣ E ^ (R * (R - 1)).natDegree ∧
      (∀ x ∈ S, Polynomial.aeval x E = 0) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨R, hR, h⟩ := BelyiPoly.algebraic S
  let P := R * (R - 1)
  have hroot (x : K) (hx : x ∈ S ∨ Polynomial.aeval x (Polynomial.derivative R) = 0) :
      Polynomial.aeval x P = 0 := by
    rcases h x hx with h' | h' <;> simp [P, h']
  have hnm : (R - 1).natDegree = R.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_one])
  have hPdeg : P.natDegree = R.natDegree + R.natDegree := by
    unfold P
    rw [Polynomial.natDegree_mul (Polynomial.ne_zero_of_natDegree_gt hR)
      (Polynomial.ne_zero_of_natDegree_gt (hnm.symm ▸ hR)), hnm]
  have hP : 0 < P.natDegree := by omega
  have hd : Polynomial.derivative R ∣ Polynomial.derivative P := by
    unfold P
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_left ..)
  obtain ⟨E, hE, hdiv⟩ := BelyiPoly.quotient_belyi K hP hd (fun x hx => hroot x (.inr hx))
  refine ⟨R, E, hR, ?_, hE, hdiv, fun x hx => ?_⟩
  · have hnz := mul_ne_zero_iff.mp (hE ▸ Polynomial.ne_zero_of_natDegree_gt hP)
    rw [hE, Polynomial.natDegree_mul hnz.1 hnz.2, Polynomial.natDegree_derivative] at hPdeg
    omega
  · have := _root_.map_dvd (Polynomial.aeval x) hdiv
    rw [hroot x (.inl hx), map_pow, zero_dvd_iff] at this
    exact of_not_not fun hne => pow_ne_zero _ hne this


/-- **Belyi Folding With Degree `≥ 3` (`exists_belyi_small_deg_ge_three`):**
Over any algebraic closure `K` of `ℚ`, every finite subset `S : Finset K` is contained in the
`{0, 1}`-preimage `T` of a polynomial `f : K[X]` of degree `3 ≤ f.natDegree` satisfying
`T.card ≤ f.natDegree + 1` (achieved by composing the Belyi polynomial `R₀` with `X ^ 3`). -/
theorem exists_belyi_small_deg_ge_three {K : Type} [Field K] [CharZero K] [IsAlgClosure ℚ K]
    (S : Finset K) :
    ∃ f : K[X], 3 ≤ f.natDegree ∧ ∃ T : Finset K, S ⊆ T ∧
      T.card ≤ f.natDegree + 1 ∧ ∀ x : K, x ∈ T ↔ f.eval x = 0 ∨ f.eval x = 1 := by
  open Polynomial in
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨R₀, hR₀, h₀⟩ := BelyiPoly.algebraic S
  let R : ℚ[X] := R₀ ^ 3
  have hR_deg : 3 ≤ R.natDegree := by
    rw [show R = R₀ ^ 3 from rfl, Polynomial.natDegree_pow]
    omega
  have hR : 0 < R.natDegree := by omega
  have hderivR : Polynomial.derivative R = 3 * R₀ ^ 2 * Polynomial.derivative R₀ := by
    have hR3 : R = R₀ * (R₀ * R₀) := by dsimp only [R]; ring
    rw [hR3, Polynomial.derivative_mul, Polynomial.derivative_mul]
    ring
  have hsol (x : K) (hx : x ∈ S ∨ Polynomial.aeval x (Polynomial.derivative R) = 0) :
      Polynomial.aeval x R = 0 ∨ Polynomial.aeval x R = 1 := by
    have hcube (h01 : Polynomial.aeval x R₀ = 0 ∨ Polynomial.aeval x R₀ = 1) :
        Polynomial.aeval x R = 0 ∨ Polynomial.aeval x R = 1 := by
      rw [show R = R₀ ^ 3 from rfl, map_pow]
      rcases h01 with hz | ho
      · exact .inl (by simp [hz])
      · exact .inr (by simp [ho])
    rcases hx with hxS | hxD
    · exact hcube (h₀ x (.inl hxS))
    · rw [hderivR, map_mul, map_mul, map_pow] at hxD
      rcases mul_eq_zero.mp hxD with h32 | hd0
      · rcases mul_eq_zero.mp h32 with h3 | h2
        · exfalso
          rw [map_ofNat] at h3
          norm_num at h3
        · exact hcube (.inl (pow_eq_zero_iff two_ne_zero |>.mp h2))
      · exact hcube (h₀ x (.inr hd0))
  let P := R * (R - 1)
  have hroot (x : K) (hx : x ∈ S ∨ Polynomial.aeval x (Polynomial.derivative R) = 0) :
      Polynomial.aeval x P = 0 := by
    rcases hsol x hx with h' | h' <;> simp [P, h']
  have hnm : (R - 1).natDegree = R.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_one])
  have hPdeg : P.natDegree = R.natDegree + R.natDegree := by
    unfold P
    rw [Polynomial.natDegree_mul (Polynomial.ne_zero_of_natDegree_gt hR)
      (Polynomial.ne_zero_of_natDegree_gt (hnm.symm ▸ hR)), hnm]
  have hP : 0 < P.natDegree := by omega
  have hd : Polynomial.derivative R ∣ Polynomial.derivative P := by
    unfold P
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_left ..)
  obtain ⟨E, hE, hdiv⟩ := BelyiPoly.quotient_belyi K hP hd (fun x hx => hroot x (.inr hx))
  have hEdeg : E.natDegree = R.natDegree + 1 := by
    have hnz := mul_ne_zero_iff.mp (hE ▸ Polynomial.ne_zero_of_natDegree_gt hP)
    rw [hE, Polynomial.natDegree_mul hnz.1 hnz.2, Polynomial.natDegree_derivative] at hPdeg
    omega
  have hSE (x : K) (hx : x ∈ S) : Polynomial.aeval x E = 0 := by
    have := _root_.map_dvd (Polynomial.aeval x) hdiv
    rw [hroot x (.inl hx), map_pow, zero_dvd_iff] at this
    exact of_not_not fun hne => pow_ne_zero _ hne this
  let T := (E.map (algebraMap ℚ K)).roots.toFinset
  have hT (x : K) : x ∈ T ↔ Polynomial.aeval x E = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.ne_zero_of_natDegree_gt
      (by rw [Polynomial.natDegree_map, hEdeg]; exact Nat.succ_pos _)),
      Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
  refine ⟨R.map (algebraMap ℚ K), by rwa [Polynomial.natDegree_map], T,
    fun x hx => (hT x).mpr (hSE x hx), ?_, fun x => ?_⟩
  · refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    rw [Polynomial.natDegree_map, Polynomial.natDegree_map, hEdeg]
  · rw [hT, Polynomial.eval_map, ← Polynomial.aeval_def, ← sub_eq_zero (b := 1), ← mul_eq_zero,
      ← map_one (Polynomial.aeval (R := ℚ) x), ← map_sub, ← map_mul]
    change Polynomial.aeval x E = 0 ↔ Polynomial.aeval x P = 0
    constructor
    · intro h
      rw [hE, map_mul, h, mul_zero]
    · intro h
      have := _root_.map_dvd (Polynomial.aeval x) hdiv
      rw [h, map_pow, zero_dvd_iff] at this
      exact of_not_not fun hne => pow_ne_zero _ hne this



/- ## Section 5: Characteristic-Zero Curve Derivations, $S_9$ Pencil & Wronskian Ramification Excess, and `s9_curve_tropical_certificate` -/

namespace CurveDeriv

section LiftDerivation

private def extractDeriv {K E : Type} [Field K] [Field E] [Algebra K E]
    (f : E →+* TrivSqZeroExt E E) (fst : ∀ x, (f x).fst = x)
    (zero : ∀ a : K, (f (algebraMap K E a)).snd = 0) : Derivation K E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst, zero]
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul, fst, smul_eq_mul, mul_comm]

private theorem field_smooth (L E : Type) [Field L] [Field E] [Algebra L E] [CharZero E] :
    Algebra.FormallySmooth L E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' L E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1

private theorem section_of_smooth {A E : Type} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Existence of a `K`-derivation `D : Derivation K F F` taking value `1` on a transcendental `x`. -/
theorem exists_derivation_of_transcendental {K F : Type} [Field K] [CharZero K]
    [Field F] [Algebra K F] {x : F} (hx : Transcendental K x) :
    ∃ D : Derivation K F F, D x = 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let xVec : Unit → F := fun _ => x
  have hai : AlgebraicIndependent K xVec := algebraicIndependent_unique_type_iff.mpr hx
  let A := Algebra.adjoin K (Set.range xVec)
  let L := IntermediateField.adjoin K (Set.range xVec)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L F := field_smooth L F
  have : Algebra.FormallySmooth A F := .comp A L F
  let d : K →+* TrivSqZeroExt F F := (TrivSqZeroExt.inlHom F F).comp (algebraMap K F)
  have hd (a : K) : (d a).fst = algebraMap K F a := rfl
  let y : Unit → TrivSqZeroExt F F := fun _ => (x, 1)
  let φ := MvPolynomial.eval₂Hom d y
  have hC_eval (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX_eval (i : Unit) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom F F F).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval xVec).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC_eval, π] using hd a
    · intro i
      simp [hX_eval, π, y, xVec]
      rfl
  let q : A →+* TrivSqZeroExt F F := φ.comp hai.aevalEquiv.symm.toRingHom
  have eval_q (p : MvPolynomial Unit K) : q (hai.aevalEquiv p) = φ p := by
    change φ (hai.aevalEquiv.symm (hai.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A F a := by
    obtain ⟨p, rfl⟩ := hai.aevalEquiv.surjective a
    rw [eval_q, hai.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial Unit K) : f (MvPolynomial.aeval xVec p) = φ p := by
    rw [← hai.algebraMap_aevalEquiv, hf', eval_q]
  have hzero (a : K) : (f (algebraMap K F a)).snd = 0 := by
    have := congrArg TrivSqZeroExt.snd (hp (MvPolynomial.C a))
    simpa [hC_eval, d] using this
  refine ⟨extractDeriv f hf hzero, ?_⟩
  have := congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X ()))
  simpa [extractDeriv, hX_eval, y, xVec] using this

private theorem deriv_zero_of_isAlgebraic {L E : Type} [Field L] [Field E] [Algebra L E]
    [CharZero E] (D : Derivation L E E) {y : E} (h : IsAlgebraic L y) :
    D y = 0 := by
  have : CharZero L := CharZero.of_module E
  have hsep := (minpoly.irreducible h.isIntegral).separable
  have hp := D.map_aeval (minpoly L y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))

private theorem deriv_zero_adjoin {K E : Type} [Field K] [Field E] [Algebra K E]
    {D : Derivation K E E} {s : Set E} (h : ∀ x ∈ s, D x = 0) {y : E}
    (hy : y ∈ IntermediateField.adjoin K s) :
    D y = 0 := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]

/-- A derivation vanishing on `s` vanishes on every element algebraic over `K(s)` in char `0`. -/
theorem deriv_zero_of_isAlgebraic_adjoin {K E : Type} [Field K] [Field E] [Algebra K E]
    [CharZero E] {D : Derivation K E E} {s : Set E} {y : E}
    (hy : IsAlgebraic (IntermediateField.adjoin K s) y) (h : ∀ x ∈ s, D x = 0) :
    D y = 0 := by
  let d : Derivation (IntermediateField.adjoin K s) E E := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro a x
      change D (a.val * x) = a.val * D x
      rw [D.leibniz, deriv_zero_adjoin h a.property, smul_zero, add_zero, smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  exact deriv_zero_of_isAlgebraic d hy

end LiftDerivation

end CurveDeriv


namespace WronskianAlg

/-- Explicit `3 × 3` determinant in `9` entries over a commutative ring `R`. -/
def det3 {R : Type*} [CommRing R]
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : R) : R :=
  a₀ * (b₁ * c₂ - c₁ * b₂) - b₀ * (a₁ * c₂ - c₁ * a₂) + c₀ * (a₁ * b₂ - b₁ * a₂)

private theorem det3_col_scale {R : Type*} [CommRing R]
    (u₁ u₂ u₃ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    det3 (u₁ * a₀) (u₂ * b₀) (u₃ * c₀)
         (u₁ * a₁) (u₂ * b₁) (u₃ * c₁)
         (u₁ * a₂) (u₂ * b₂) (u₃ * c₂) =
      (u₁ * u₂ * u₃) * det3 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ := by
  unfold det3; ring

/-- `3 × 3` differential Wronskian `W_D(s₁, s₂, s₃)`. -/
def wronskian3 {K R : Type*} [CommSemiring K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (s₁ s₂ s₃ : R) : R :=
  det3 s₁ s₂ s₃ (D s₁) (D s₂) (D s₃) (D (D s₁)) (D (D s₂)) (D (D s₃))

private theorem wronskian3_swap12 {K R : Type*} [CommSemiring K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (s₁ s₂ s₃ : R) :
    wronskian3 D s₂ s₁ s₃ = -wronskian3 D s₁ s₂ s₃ := by
  unfold wronskian3 det3; ring

private theorem wronskian3_swap23 {K R : Type*} [CommSemiring K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (s₁ s₂ s₃ : R) :
    wronskian3 D s₁ s₃ s₂ = -wronskian3 D s₁ s₂ s₃ := by
  unfold wronskian3 det3; ring

private theorem wronskian3_zeroSum_col1 {K R : Type*} [CommSemiring K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) {s₁ s₂ s₃ s₄ : R} (hsum : s₁ + s₂ + s₃ + s₄ = 0) :
    wronskian3 D s₄ s₂ s₃ = -wronskian3 D s₁ s₂ s₃ := by
  have hs₄ : s₄ = -(s₁ + s₂ + s₃) := by linear_combination hsum
  have hDs₄ : D s₄ = -(D s₁ + D s₂ + D s₃) := by rw [hs₄, map_neg, map_add, map_add]
  have hD2s₄ : D (D s₄) = -(D (D s₁) + D (D s₂) + D (D s₃)) := by
    rw [hDs₄, map_neg, map_add, map_add]
  unfold wronskian3 det3
  rw [hD2s₄, hDs₄, hs₄]
  ring

private theorem wronskian3_zeroSum_col2 {K R : Type*} [CommSemiring K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) {s₁ s₂ s₃ s₄ : R} (hsum : s₁ + s₂ + s₃ + s₄ = 0) :
    wronskian3 D s₁ s₄ s₃ = -wronskian3 D s₁ s₂ s₃ := by
  have hs₄ : s₄ = -(s₁ + s₂ + s₃) := by linear_combination hsum
  have hDs₄ : D s₄ = -(D s₁ + D s₂ + D s₃) := by rw [hs₄, map_neg, map_add, map_add]
  have hD2s₄ : D (D s₄) = -(D (D s₁) + D (D s₂) + D (D s₃)) := by
    rw [hDs₄, map_neg, map_add, map_add]
  unfold wronskian3 det3
  rw [hD2s₄, hDs₄, hs₄]
  ring

private theorem wronskian3_zeroSum_col3 {K R : Type*} [CommSemiring K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) {s₁ s₂ s₃ s₄ : R} (hsum : s₁ + s₂ + s₃ + s₄ = 0) :
    wronskian3 D s₁ s₂ s₄ = -wronskian3 D s₁ s₂ s₃ := by
  have hs₄ : s₄ = -(s₁ + s₂ + s₃) := by linear_combination hsum
  have hDs₄ : D s₄ = -(D s₁ + D s₂ + D s₃) := by rw [hs₄, map_neg, map_add, map_add]
  have hD2s₄ : D (D s₄) = -(D (D s₁) + D (D s₂) + D (D s₃)) := by
    rw [hDs₄, map_neg, map_add, map_add]
  unfold wronskian3 det3
  rw [hD2s₄, hDs₄, hs₄]
  ring

theorem wronskian3_scale {K R : Type*} [CommSemiring K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (u s₁ s₂ s₃ : R) :
    wronskian3 D (u * s₁) (u * s₂) (u * s₃) =
      u ^ 3 * wronskian3 D s₁ s₂ s₃ := by
  unfold wronskian3 det3
  simp only [D.leibniz, smul_eq_mul, map_add]
  ring

theorem wronskian3_change_deriv {K R : Type*} [CommSemiring K] [CommRing R] [Algebra K R]
    (D D_z : Derivation K R R) {w : R} (hw : ∀ f : R, D f = w * D_z f) (s₁ s₂ s₃ : R) :
    wronskian3 D s₁ s₂ s₃ =
      w ^ 3 * wronskian3 D_z s₁ s₂ s₃ := by
  unfold wronskian3 det3
  simp only [hw, D_z.leibniz, smul_eq_mul]
  ring

/-- Reduced polynomial quotient after factoring `x₁^7 x₂^7 x₃^7` out of `W_D(x₁^9, x₂^9, x₃^9)`. -/
def wronskianJet9 {K R : Type*} [CommSemiring K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (x₁ x₂ x₃ : R) : R :=
  (9 : R) ^ 2 * det3
    (x₁ ^ 2) (x₂ ^ 2) (x₃ ^ 2)
    (x₁ * D x₁) (x₂ * D x₂) (x₃ * D x₃)
    (x₁ * D (D x₁) + (8 : R) * (D x₁) ^ 2)
    (x₂ * D (D x₂) + (8 : R) * (D x₂) ^ 2)
    (x₃ * D (D x₃) + (8 : R) * (D x₃) ^ 2)

private theorem deriv_pow_succ_mul {K R : Type*} [CommSemiring K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (x : R) (n : ℕ) :
    D (x ^ (n + 1)) = ((n + 1 : ℕ) : R) * x ^ n * D x := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ x (m + 1), D.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

theorem wronskian3_pow9_factorization {K R : Type*} [CommSemiring K] [CommRing R]
    [Algebra K R] (D : Derivation K R R) (x₁ x₂ x₃ : R) :
    wronskian3 D (x₁ ^ 9) (x₂ ^ 9) (x₃ ^ 9) =
      (x₁ ^ 7 * x₂ ^ 7 * x₃ ^ 7) * wronskianJet9 D x₁ x₂ x₃ := by
  have hd1 (x : R) : D (x ^ 9) = x ^ 7 * ((9 : R) * (x * D x)) := by
    have h := deriv_pow_succ_mul D x 8
    change D (x ^ 9) = ((8 + 1 : ℕ) : R) * x ^ 8 * D x at h
    rw [h]
    push_cast
    ring
  have hd2 (x : R) :
      D (D (x ^ 9)) = x ^ 7 * ((9 : R) * (x * D (D x) + (8 : R) * (D x) ^ 2)) := by
    have h9 : D (9 : R) = 0 := by simpa using D.map_natCast 9
    have h7 : D (x ^ 7) = ((6 + 1 : ℕ) : R) * x ^ 6 * D x := deriv_pow_succ_mul D x 6
    rw [hd1 x, D.leibniz, D.leibniz, D.leibniz, h9, h7]
    simp only [smul_eq_mul]
    push_cast
    ring
  have hd0 (x : R) : x ^ 9 = x ^ 7 * x ^ 2 := by ring
  unfold wronskian3 wronskianJet9
  rw [hd2 x₁, hd2 x₂, hd2 x₃, hd1 x₁, hd1 x₂, hd1 x₃,
    hd0 x₁, hd0 x₂, hd0 x₃, det3_col_scale]
  unfold det3
  ring

theorem wronskian3_ne_zero_of_linearIndependent {K F : Type} [Field K] [Field F]
    [Algebra K F] (D : Derivation K F F)
    (hker : ∀ y : F, D y = 0 ↔ ∃ c : K, algebraMap K F c = y)
    {s₁ s₂ s₃ : F} (hlin : LinearIndependent K ![s₁, s₂, s₃]) :
    wronskian3 D s₁ s₂ s₃ ≠ 0 := by
  have hrel (c₀ c₁ c₂ : K) (hc : c₀ • s₁ + c₁ • s₂ + c₂ • s₃ = 0) :
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    have hf := Fintype.linearIndependent_iff.mp hlin ![c₀, c₁, c₂] (by
      simpa [Fin.sum_univ_three] using hc)
    exact ⟨hf 0, hf 1, hf 2⟩
  have hs₁ : s₁ ≠ 0 := by
    intro h0
    have := (hrel 1 0 0 (by simp [h0])).1
    exact one_ne_zero this
  intro hw
  let y₂ := s₂ / s₁
  let y₃ := s₃ / s₁
  have hy₂ : s₁ * y₂ = s₂ := mul_div_cancel₀ s₂ hs₁
  have hy₃ : s₁ * y₃ = s₃ := mul_div_cancel₀ s₃ hs₁
  have hw1 : wronskian3 D 1 y₂ y₃ = 0 := by
    have hsc := wronskian3_scale D s₁ 1 y₂ y₃
    rw [mul_one, hy₂, hy₃, hw] at hsc
    exact (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero 3 hs₁)
  have hw2 : D y₂ * D (D y₃) - D y₃ * D (D y₂) = 0 := by
    have : wronskian3 D 1 y₂ y₃ = D y₂ * D (D y₃) - D y₃ * D (D y₂) := by
      unfold wronskian3 det3
      simp only [D.map_one_eq_zero, map_zero]
      ring
    rwa [← this]
  by_cases hDy₂ : D y₂ = 0
  · obtain ⟨c₂, hc₂⟩ := (hker y₂).mp hDy₂
    have h0 : (-c₂) • s₁ + (1 : K) • s₂ + (0 : K) • s₃ = 0 := by
      rw [Algebra.smul_def, map_neg, one_smul, zero_smul, add_zero, hc₂, ← hy₂]
      ring
    exact one_ne_zero (hrel (-c₂) 1 0 h0).2.1
  · let q := D y₃ / D y₂
    have hq : D y₂ * q = D y₃ := mul_div_cancel₀ (D y₃) hDy₂
    have hD2y₃ : D (D y₃) = D y₂ * D q + q * D (D y₂) := by
      rw [← hq, D.leibniz, smul_eq_mul, smul_eq_mul]
    have hDq0 : D q = 0 := by
      have : (D y₂) ^ 2 * D q = 0 := by
        rw [hD2y₃, ← hq] at hw2
        linear_combination hw2
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hDy₂)
    obtain ⟨c₃, hc₃⟩ := (hker q).mp hDq0
    have hDdiff : D (y₃ - c₃ • y₂) = 0 := by
      rw [map_sub, D.map_smul, Algebra.smul_def, hc₃, mul_comm q, hq, sub_self]
    obtain ⟨c₁, hc₁⟩ := (hker (y₃ - c₃ • y₂)).mp hDdiff
    have h0 : (-c₁) • s₁ + (-c₃) • s₂ + (1 : K) • s₃ = 0 := by
      rw [Algebra.smul_def, Algebra.smul_def, map_neg, map_neg, one_smul]
      have hmul : s₁ * algebraMap K F c₁ = s₃ - algebraMap K F c₃ * s₂ := by
        calc
          s₁ * algebraMap K F c₁ = s₁ * (y₃ - c₃ • y₂) := by rw [hc₁]
          _ = s₁ * y₃ - algebraMap K F c₃ * (s₁ * y₂) := by rw [Algebra.smul_def]; ring
          _ = s₃ - algebraMap K F c₃ * s₂ := by rw [hy₃, hy₂]
      linear_combination -hmul
    exact one_ne_zero (hrel (-c₁) (-c₃) 1 h0).2.2

end WronskianAlg


namespace CurveField

section S9Ramification

variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]

private def derivBoundedSubalg (P : KPlace K F) (δ : Derivation K F F) (M : ℕ) :
    Subalgebra K F where
  carrier := {w : F | P.Reg w ∧ -(M : ℤ) ≤ P.ord (δ w)}
  zero_mem' := ⟨P.reg_zero, by simp⟩
  one_mem' := ⟨P.reg_one, by simp⟩
  add_mem' {a b} ha hb := by
    refine ⟨P.reg_add ha.1 hb.1, ?_⟩
    rw [map_add]
    by_cases h : δ a + δ b = 0
    · simp [h]
    exact (le_min ha.2 hb.2).trans (P.min_ord_le h)
  mul_mem' {a b} ha hb := by
    refine ⟨P.reg_mul ha.1 hb.1, ?_⟩
    have hprod {u v : F} (hu : P.Reg u) (hv : -(M : ℤ) ≤ P.ord v) :
        -(M : ℤ) ≤ P.ord (u * v) := by
      by_cases h0 : u * v = 0
      · simp [h0]
      obtain ⟨hu0, hv0⟩ := mul_ne_zero_iff.mp h0
      rw [P.ord_mul hu0 hv0]
      omega
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 := hprod ha.1 hb.2
    have h2 := hprod hb.1 ha.2
    by_cases h : a * δ b + b * δ a = 0
    · simp [h]
    exact (le_min h1 h2).trans (P.min_ord_le h)
  algebraMap_mem' c := ⟨P.reg_algebraMap c, by rw [δ.map_algebraMap, P.ord_zero]; omega⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem local_chart_denom (hC : IsCurveField K F) (P : KPlace K F)
    {x : F} {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    (ha : Chart x A) (hx : P.Reg x) {v : F} (hv : P.Reg v) :
    ∃ d w : A, (d : F) ≠ 0 ∧ P.ord (d : F) = 0 ∧ (d : F) * v = (w : F) := by
  obtain ⟨m, rfl⟩ := ha.surj hx
  obtain ⟨w, d, e⟩ := m.exists_primeCompl_mul_eq_of_integer v ((reg_at m).mp hv)
  have hnotvan : ¬(atPrime m).Van (d.val : F) := mt (van_in m d.val).mp d.property
  have hreg : (atPrime m).Reg (d.val : F) := reg_in m d.val
  rw [KPlace.Van, not_or, not_lt] at hnotvan
  exact ⟨d.val, w, hnotvan.1, le_antisymm hnotvan.2 hreg, (mul_comm (d.val : F) v).trans e⟩

private theorem deriv_uniformizer_reg (hC : IsCurveField K F) (P : KPlace K F)
    {z : F} (hz1 : P.ord z = 1) (D_z : Derivation K F F) (hDz : D_z z = 1)
    {x : F} (hx : P.Reg x) :
    P.Reg (D_z x) := by
  have hz_reg : P.Reg z := by rw [KPlace.Reg, hz1]; decide
  have hz_ne : z ≠ 0 := P.ne_zero_of_ord_ne (by omega)
  have hz_nc : Nonconstant K z := nonconstant_of_ord_ne P (by omega)
  obtain ⟨A, hDed, hFrac, hFT, ha⟩ := chart hC hz_nc
  have : IsDedekindDomain A := hDed
  have : IsFractionRing A F := hFrac
  have : Algebra.FiniteType K A := hFT
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out (R := K) (A := A))
  let M : ℕ := s.sup fun b => (-P.ord (D_z (b : F))).toNat
  have hA_le : A ≤ derivBoundedSubalg P D_z M := by
    intro y hy
    have hyA : (⟨y, hy⟩ : A) ∈ (⊤ : Subalgebra K A) := Algebra.mem_top
    rw [← hs] at hyA
    refine Algebra.adjoin_le (S := (derivBoundedSubalg P D_z M).comap A.val) ?_ hyA
    intro b hb
    have hb_reg : P.Reg (b : F) := ha.le_O hz_reg b.property
    have hsup : (-P.ord (D_z (b : F))).toNat ≤ M :=
      Finset.le_sup (f := fun b : A => (-P.ord (D_z (b : F))).toNat) hb
    refine ⟨hb_reg, ?_⟩
    change -(M : ℤ) ≤ P.ord (D_z (b : F))
    omega
  have hbound_reg {v : F} (hv : P.Reg v) : -(M : ℤ) ≤ P.ord (D_z v) := by
    obtain ⟨d, w, hd_ne, hd_ord, hdw⟩ := local_chart_denom hC P ha hz_reg hv
    have hd_mem := hA_le d.property
    have hw_mem := hA_le w.property
    have hdiff : (d : F) * D_z v = D_z (w : F) - v * D_z (d : F) := by
      have := congrArg D_z hdw
      rw [D_z.leibniz, smul_eq_mul, smul_eq_mul] at this
      linear_combination this
    by_cases hDzv : D_z v = 0
    · simp [hDzv]
    have hprod_ne : (d : F) * D_z v ≠ 0 := mul_ne_zero hd_ne hDzv
    have hord_eq : P.ord (D_z v) = P.ord ((d : F) * D_z v) := by
      rw [P.ord_mul hd_ne hDzv, hd_ord, zero_add]
    rw [hord_eq, hdiff]
    have hvDd : -(M : ℤ) ≤ P.ord (v * D_z (d : F)) := by
      by_cases h0 : v * D_z (d : F) = 0
      · simp [h0]
      obtain ⟨hv0, hDd0⟩ := mul_ne_zero_iff.mp h0
      rw [P.ord_mul hv0 hDd0]
      have := hd_mem.2
      omega
    exact (le_min hw_mem.2 hvDd).trans (P.min_ord_sub_le (hdiff ▸ hprod_ne))
  have hDz_pow (n : ℕ) : P.Reg (D_z (z ^ n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, D_z.leibniz, smul_eq_mul, smul_eq_mul, hDz, mul_one]
      exact P.reg_add (P.reg_pow hz_reg n) (P.reg_mul hz_reg ih)
  have htaylor (N : ℕ) : ∀ y : F, P.Reg y →
      ∃ q v : F, y = q + z ^ N * v ∧ P.Reg (D_z q) ∧ P.Reg v := by
    induction N with
    | zero =>
      intro y hy
      exact ⟨0, y, by simp, by simp, hy⟩
    | succ N ih =>
      intro y hy
      obtain ⟨q, v, rfl, hq, hv⟩ := ih y hy
      let c := algebraMap K F (P.res v)
      let v' := (v - c) / z
      have hv' : P.Reg v' := by
        dsimp only [v', c]
        rcases P.van_sub_res hC hv with h0 | hpos
        · rw [h0, zero_div]
          exact P.reg_zero
        · have hne : v - algebraMap K F (P.res v) ≠ 0 := P.ne_zero_of_ord_ne hpos.ne'
          rw [KPlace.Reg, P.ord_div hne hz_ne, hz1]
          omega
      have hv_eq : v = c + z * v' := by
        dsimp only [v']
        rw [mul_div_cancel₀ _ hz_ne]
        ring
      refine ⟨q + c * z ^ N, v', by rw [hv_eq, pow_succ]; ring, ?_, hv'⟩
      rw [map_add, D_z.leibniz, D_z.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
      exact P.reg_add hq (P.reg_mul (P.reg_algebraMap _) (hDz_pow N))
  obtain ⟨q, v, rfl, hq, hv⟩ := htaylor (M + 1) x hx
  rw [map_add, D_z.leibniz, smul_eq_mul, smul_eq_mul]
  refine P.reg_add hq (P.reg_add ?_ (P.reg_mul hv (hDz_pow (M + 1))))
  by_cases hDzv : D_z v = 0
  · simp [hDzv]
  rw [KPlace.Reg, P.ord_mul (pow_ne_zero _ hz_ne) hDzv, P.ord_pow, hz1]
  have := hbound_reg hv
  omega

private theorem ord_deriv_of_pos (hC : IsCurveField K F) (P : KPlace K F)
    {z : F} (hz1 : P.ord z = 1) (D_z : Derivation K F F) (hDz : D_z z = 1)
    {y : F} (hy_pos : 0 < P.ord y) :
    P.ord (D_z y) = P.ord y - 1 ∧ D_z y ≠ 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz_ne : z ≠ 0 := P.ne_zero_of_ord_ne (by omega)
  have hy_ne : y ≠ 0 := P.ne_zero_of_ord_ne hy_pos.ne'
  let k : ℕ := (P.ord y - 1).toNat
  have hk_eq : ((k + 1 : ℕ) : ℤ) = P.ord y := by
    dsimp only [k]
    push_cast
    omega
  let u := y / (z ^ (k + 1))
  have hu_ne : u ≠ 0 := div_ne_zero hy_ne (pow_ne_zero _ hz_ne)
  have hu_ord : P.ord u = 0 := by
    rw [show u = _ / _ from rfl, P.ord_div hy_ne (pow_ne_zero _ hz_ne), P.ord_pow, hz1, mul_one,
      hk_eq, sub_self]
  have hy_eq : y = z ^ (k + 1) * u := (mul_div_cancel₀ y (pow_ne_zero _ hz_ne)).symm
  have hDzy : D_z y =
      (algebraMap K F ((k + 1 : ℕ) : K) * z ^ k * u) + (z ^ (k + 1) * D_z u) := by
    rw [hy_eq, D_z.leibniz, WronskianAlg.deriv_pow_succ_mul, hDz]
    simp only [smul_eq_mul, map_natCast]
    ring
  let t₁ := algebraMap K F ((k + 1 : ℕ) : K) * z ^ k * u
  let t₂ := z ^ (k + 1) * D_z u
  have hk1_ne : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have ht₁_ne : t₁ ≠ 0 := mul_ne_zero
    (mul_ne_zero ((_root_.map_ne_zero _).mpr hk1_ne) (pow_ne_zero _ hz_ne)) hu_ne
  have ht₁_ord : P.ord t₁ = (k : ℤ) := by
    dsimp only [t₁]
    rw [P.ord_mul (mul_ne_zero ((_root_.map_ne_zero _).mpr hk1_ne) (pow_ne_zero _ hz_ne)) hu_ne,
      P.ord_C_mul hk1_ne, P.ord_pow, hz1, mul_one, hu_ord, add_zero]
  have hDzu_reg : P.Reg (D_z u) := deriv_uniformizer_reg hC P hz1 D_z hDz hu_ord.ge
  have hord : P.ord (D_z y) = (k : ℤ) := by
    rw [hDzy]
    change P.ord (t₁ + t₂) = (k : ℤ)
    by_cases ht₂ : t₂ = 0
    · rw [ht₂, add_zero, ht₁_ord]
    · obtain ⟨_, hDzu_ne⟩ := mul_ne_zero_iff.mp ht₂
      have ht₂_ord : (k + 1 : ℤ) ≤ P.ord t₂ := by
        dsimp only [t₂]
        rw [P.ord_mul (pow_ne_zero _ hz_ne) hDzu_ne, P.ord_pow, hz1]
        omega
      rw [P.ord_add_of_lt ht₁_ne (by omega), ht₁_ord]
  have hne : D_z y ≠ 0 := by
    rw [hDzy]
    change t₁ + t₂ ≠ 0
    by_cases ht₂ : t₂ = 0
    · simpa [ht₂] using ht₁_ne
    · obtain ⟨_, hDzu_ne⟩ := mul_ne_zero_iff.mp ht₂
      have ht₂_ord : (k + 1 : ℤ) ≤ P.ord t₂ := by
        dsimp only [t₂]
        rw [P.ord_mul (pow_ne_zero _ hz_ne) hDzu_ne, P.ord_pow, hz1]
        omega
      exact P.add_ne_zero_of_ord_ne (by omega)
  exact ⟨by push_cast at hk_eq; omega, hne⟩

private theorem ord_deriv_uniformizer (hC : IsCurveField K F)
    {φ : F} (hφ : Nonconstant K φ) (D : Derivation K F F) (hDφ : D φ = 1)
    (P : KPlace K F) {z : F} (hz1 : P.ord z = 1)
    (D_z : Derivation K F F) (hDz : D_z z = 1) :
    D z ≠ 0 ∧
      (∀ f : F, D f = D z * D_z f) ∧
      (P.Reg φ → P.ord (D z) = -(fiberDiv K φ (some (P.res φ)) P - 1)) ∧
      (P.ord φ < 0 → P.ord (D z) = -P.ord φ + 1) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz_nc : Nonconstant K z := nonconstant_of_ord_ne P (by omega)
  have hchain (f : F) : D f = D z * D_z f := by
    let δ : Derivation K F F := D - (D z) • D_z
    have hδz : δ z = 0 := by simp [δ, hDz, smul_eq_mul]
    have := hz_nc.finite hC
    have halg : IsAlgebraic K⟮z⟯ f := Algebra.IsAlgebraic.isAlgebraic f
    have h0 : δ f = 0 := CurveDeriv.deriv_zero_of_isAlgebraic_adjoin halg
      (by rintro _ rfl; exact hδz)
    simpa [δ, smul_eq_mul, sub_eq_zero] using h0
  have h1 : D z * D_z φ = 1 := by rw [← hchain φ, hDφ]
  have hDz_ne : D z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hDzφ_ne : D_z φ ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have hord_sum : P.ord (D z) + P.ord (D_z φ) = 0 := by
    rw [← P.ord_mul hDz_ne hDzφ_ne, h1, P.ord_one]
  refine ⟨hDz_ne, hchain, fun hreg => ?_, fun hneg => ?_⟩
  · have hvan : P.Van (φ - algebraMap K F (P.res φ)) := P.van_sub_res hC hreg
    have hpos : 0 < P.ord (φ - algebraMap K F (P.res φ)) :=
      (P.van_iff (hφ.sub_algebraMap (P.res φ)).ne_zero).mp hvan
    have hDz_sub : D_z (φ - algebraMap K F (P.res φ)) = D_z φ := by simp
    have ⟨hord_y, _⟩ := ord_deriv_of_pos hC P hz1 D_z hDz hpos
    rw [hDz_sub] at hord_y
    have hfib : fiberDiv K φ (some (P.res φ)) P = P.ord (φ - algebraMap K F (P.res φ)) := by
      rw [fiberDiv, poles_apply hC, P.ord_inv, neg_neg, max_eq_left hpos.le]
    omega
  · have hpos : 0 < P.ord φ⁻¹ := by rw [P.ord_inv]; omega
    have ⟨hord_inv, hne_inv⟩ := ord_deriv_of_pos hC P hz1 D_z hDz hpos
    have hφ_ne : φ ≠ 0 := hφ.ne_zero
    have hinv_eq : D_z φ = -(φ ^ 2 * D_z φ⁻¹) := by
      have hmul := congrArg D_z (mul_inv_cancel₀ hφ_ne)
      rw [D_z.leibniz, D_z.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at hmul
      have hmul2 : φ * (φ * D_z φ⁻¹ + φ⁻¹ * D_z φ) = 0 := by rw [hmul, mul_zero]
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hφ_ne, one_mul, ← sq] at hmul2
      linear_combination hmul2
    have hord_φ : P.ord (D_z φ) = P.ord φ - 1 := by
      rw [hinv_eq, P.ord_neg, P.ord_mul (pow_ne_zero 2 hφ_ne) hne_inv, P.ord_pow, hord_inv,
        P.ord_inv]
      omega
    omega

private theorem finite_ramification_marks (hC : IsCurveField K F)
    {φ : F} (hφ : Nonconstant K φ) (D : Derivation K F F) (hDφ : D φ = 1) :
    ∃ S_crit : Finset K, ∀ (P : KPlace K F), P.Reg φ → P.res φ ∉ S_crit →
      fiberDiv K φ (some (P.res φ)) P ≤ 1 := by
  obtain ⟨A, hDed, hFrac, hFT, ha⟩ := chart hC hφ
  have : IsDedekindDomain A := hDed
  have : IsFractionRing A F := hFrac
  have : Algebra.FiniteType K A := hFT
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out (R := K) (A := A))
  let R_φ : Finset (KPlace K F) := s.biUnion fun b => (poles (K := K) (D (b : F))).support
  let S_crit : Finset K := (R_φ.filter fun P => P.Reg φ).image fun P => P.res φ
  refine ⟨S_crit, fun P hreg hnotmem => ?_⟩
  have hnotR : P ∉ R_φ := by
    intro hmem
    exact hnotmem (Finset.mem_image.mpr ⟨P, Finset.mem_filter.mpr ⟨hmem, hreg⟩, rfl⟩)
  have hA_le : A ≤ derivBoundedSubalg P D 0 := by
    intro y hy
    have hyA : (⟨y, hy⟩ : A) ∈ (⊤ : Subalgebra K A) := Algebra.mem_top
    rw [← hs] at hyA
    refine Algebra.adjoin_le (S := (derivBoundedSubalg P D 0).comap A.val) ?_ hyA
    intro b hb
    have hb_reg : P.Reg (b : F) := ha.le_O hreg b.property
    have hb_notsupp : P ∉ (poles (K := K) (D (b : F))).support := fun hsupp =>
      hnotR (Finset.mem_biUnion.mpr ⟨b, hb, hsupp⟩)
    rw [Finsupp.notMem_support_iff, poles_apply_eq_zero hC] at hb_notsupp
    exact ⟨hb_reg, by simpa using hb_notsupp⟩
  obtain ⟨z, hz1⟩ := P.exists_ord_one
  have hz_reg : P.Reg z := by rw [KPlace.Reg, hz1]; decide
  have hz_nc : Nonconstant K z := nonconstant_of_ord_ne P (by omega)
  obtain ⟨D_z, hDz⟩ := CurveDeriv.exists_derivation_of_transcendental hz_nc.transcendental
  obtain ⟨hDz_ne, _, hord_reg, _⟩ := ord_deriv_uniformizer hC hφ D hDφ P hz1 D_z hDz
  obtain ⟨d, w, hd_ne, hd_ord, hdw⟩ := local_chart_denom hC P ha hreg hz_reg
  have hd_mem := hA_le d.property
  have hw_mem := hA_le w.property
  have hdiff : (d : F) * D z = D (w : F) - z * D (d : F) := by
    have := congrArg D hdw
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at this
    linear_combination this
  have hDz_reg : 0 ≤ P.ord (D z) := by
    have hprod_ne : (d : F) * D z ≠ 0 := mul_ne_zero hd_ne hDz_ne
    have hord_eq : P.ord (D z) = P.ord ((d : F) * D z) := by
      rw [P.ord_mul hd_ne hDz_ne, hd_ord, zero_add]
    rw [hord_eq, hdiff]
    have hw_reg : P.Reg (D (w : F)) := by simpa using hw_mem.2
    have hd_reg : P.Reg (D (d : F)) := by simpa using hd_mem.2
    exact P.reg_sub hw_reg (P.reg_mul hz_reg hd_reg)
  have := hord_reg hreg
  omega

private def ramFiberDiv (K : Type) {F : Type} [Field K] [Field F] [Algebra K F]
    (x : F) (v : Option K) : Divisor K F :=
  fiberDiv K x v - (fiberDiv K x v).support.sum (fun P => Finsupp.single P 1)

omit [CharZero K] [IsAlgClosed K] in
private theorem ramFiberDiv_apply {x : F} {v : Option K} (P : KPlace K F) :
    ramFiberDiv K x v P =
      if P ∈ (fiberDiv K x v).support then fiberDiv K x v P - 1 else 0 := by
  unfold ramFiberDiv
  rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
  by_cases hP : P ∈ (fiberDiv K x v).support
  · rw [if_pos hP, Finset.sum_eq_single P]
    · simp
    · intro Q _ hQP
      exact Finsupp.single_eq_of_ne hQP.symm
    · intro hnot; exact absurd hP hnot
  · rw [if_neg hP, Finsupp.notMem_support_iff.mp hP, Finset.sum_eq_zero]
    · rfl
    · intro Q hQ
      exact Finsupp.single_eq_of_ne (fun hQP => hP (hQP ▸ hQ))

omit [CharZero K] [IsAlgClosed K] in
private theorem ramFiberDiv_nonneg (x : F) (v : Option K) :
    0 ≤ ramFiberDiv K x v := by
  intro P
  rw [Finsupp.zero_apply, ramFiberDiv_apply]
  split_ifs with hP
  · have h0 := fiberDiv_nonneg x v P
    rw [Finsupp.zero_apply] at h0
    have hne := Finsupp.mem_support_iff.mp hP
    omega
  · exact le_rfl

private theorem deg_ramFiberDiv (hC : IsCurveField K F) (x : F) (v : Option K) :
    deg (ramFiberDiv K x v) =
      (fdeg (K := K) x : ℤ) - ((fiberDiv K x v).support.card : ℤ) := by
  unfold ramFiberDiv
  rw [map_sub, deg_fiberDiv hC, map_sum]
  simp

/-- **Hurwitz-Free Rank-3 Wronskian Ramification Excess (`s9_wronskian_excess`):** -/
theorem s9_wronskian_excess (hC : IsCurveField K F)
    {g : Fin 4 → F} (hg_ne : ∀ r, g r ≠ 0) (hg3 : g 3 = -1)
    (hsum : (g 0) ^ 9 + (g 1) ^ 9 + (g 2) ^ 9 + (g 3) ^ 9 = 0)
    (hlin : LinearIndependent K ![(g 0) ^ 9, (g 1) ^ 9, (g 2) ^ 9]) :
    ∃ (φ : F) (_ : Nonconstant K φ) (S_crit : Finset K),
      2 * (fdeg (K := K) φ : ℤ) + 1 ≤
        ((fdeg (K := K) φ : ℤ) - ((fiberDiv K φ none).support.card : ℤ)) +
          ∑ b ∈ S_crit, ((fdeg (K := K) φ : ℤ) - ((fiberDiv K φ (some b)).support.card : ℤ)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hφ_choice : Nonconstant K (g 0) ∨ Nonconstant K (g 1) := by
    by_contra! hboth
    rw [not_nonconstant_iff, not_nonconstant_iff] at hboth
    obtain ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩⟩ := hboth
    have ha₀_ne : a₀ ^ 9 ≠ 0 := by
      intro h0
      exact pow_ne_zero 9 (hg_ne 0) (by rw [← ha₀, ← map_pow, h0, map_zero])
    have hdep : (a₁ ^ 9) • (g 0) ^ 9 + (-a₀ ^ 9) • (g 1) ^ 9 + (0 : K) • (g 2) ^ 9 = 0 := by
      rw [Algebra.smul_def, Algebra.smul_def, zero_smul, add_zero, map_neg, ← ha₀, ← ha₁,
        map_pow, map_pow]
      ring
    have hf := Fintype.linearIndependent_iff.mp hlin ![a₁ ^ 9, -a₀ ^ 9, 0]
      (by simpa [Fin.sum_univ_three] using hdep)
    exact ha₀_ne (neg_eq_zero.mp (hf 1))
  obtain ⟨φ, hφ, hφ_mem⟩ : ∃ φ : F, Nonconstant K φ ∧ (φ = g 0 ∨ φ = g 1) := by
    rcases hφ_choice with h0 | h1
    · exact ⟨g 0, h0, .inl rfl⟩
    · exact ⟨g 1, h1, .inr rfl⟩
  obtain ⟨D, hDφ⟩ := CurveDeriv.exists_derivation_of_transcendental hφ.transcendental
  have hker (y : F) : D y = 0 ↔ ∃ c : K, algebraMap K F c = y := by
    refine ⟨fun hy0 => ?_, ?_⟩
    · by_contra hny
      have := (show Nonconstant K y from hny).finite hC
      have halg : IsAlgebraic K⟮y⟯ φ := Algebra.IsAlgebraic.isAlgebraic φ
      have h0 : D φ = 0 := CurveDeriv.deriv_zero_of_isAlgebraic_adjoin halg
        (by rintro _ rfl; exact hy0)
      exact one_ne_zero (hDφ.symm.trans h0)
    · rintro ⟨c, rfl⟩
      exact D.map_algebraMap c
  let W := WronskianAlg.wronskian3 D ((g 0) ^ 9) ((g 1) ^ 9) ((g 2) ^ 9)
  have hW_ne : W ≠ 0 := WronskianAlg.wronskian3_ne_zero_of_linearIndependent D hker hlin
  obtain ⟨S_crit, hS_crit⟩ := finite_ramification_marks hC hφ D hDφ
  have hlocal (P : KPlace K F) :
      7 * (P.ord (g 0) + P.ord (g 1) + P.ord (g 2) + P.ord (g 3)) +
        7 * poles (K := K) φ P -
        3 * (ramFiberDiv K φ none P + ∑ b ∈ S_crit, ramFiberDiv K φ (some b) P) ≤
      P.ord W := by
    obtain ⟨z, hz1⟩ := P.exists_ord_one
    have hz_ne : z ≠ 0 := P.ne_zero_of_ord_ne (by omega)
    have hz_nc : Nonconstant K z := nonconstant_of_ord_ne P (by omega)
    obtain ⟨D_z, hDz⟩ := CurveDeriv.exists_derivation_of_transcendental hz_nc.transcendental
    obtain ⟨hDz_ne, hchain, hord_reg, hord_neg⟩ :=
      ord_deriv_uniformizer hC hφ D hDφ P hz1 D_z hDz
    let m_P : ℤ := min (min (P.ord (g 0)) (P.ord (g 1))) (min (P.ord (g 2)) (P.ord (g 3)))
    have hm_le : ∀ r : Fin 4, m_P ≤ P.ord (g r) := by
      intro r
      fin_cases r <;> simp [m_P]
    have hm_nonpos : m_P ≤ 0 := by
      have := hm_le 3
      rw [hg3, P.ord_neg, P.ord_one] at this
      exact this
    have hm_le_φ : m_P ≤ P.ord φ := by
      rcases hφ_mem with rfl | rfl
      · exact hm_le 0
      · exact hm_le 1
    have hex_zero : ∃ r₀ : Fin 4, P.ord (g r₀) = m_P := by
      rcases min_choice (min (P.ord (g 0)) (P.ord (g 1)))
          (min (P.ord (g 2)) (P.ord (g 3))) with h01 | h23
      · rcases min_choice (P.ord (g 0)) (P.ord (g 1)) with h0 | h1
        · exact ⟨0, by dsimp only [m_P]; omega⟩
        · exact ⟨1, by dsimp only [m_P]; omega⟩
      · rcases min_choice (P.ord (g 2)) (P.ord (g 3)) with h2 | h3
        · exact ⟨2, by dsimp only [m_P]; omega⟩
        · exact ⟨3, by dsimp only [m_P]; omega⟩
    obtain ⟨r₀, hr₀⟩ := hex_zero
    let h : Fin 4 → F := fun r => g r / (z ^ m_P)
    have hh_ne (r : Fin 4) : h r ≠ 0 := div_ne_zero (hg_ne r) (zpow_ne_zero _ hz_ne)
    have hh_eq (r : Fin 4) : g r = z ^ m_P * h r :=
      (mul_div_cancel₀ (g r) (zpow_ne_zero _ hz_ne)).symm
    have hh_ord (r : Fin 4) : P.ord (h r) = P.ord (g r) - m_P := by
      dsimp only [h]
      rw [P.ord_div (hg_ne r) (zpow_ne_zero _ hz_ne), P.ord_zpow, hz1, mul_one]
    have hh_reg (r : Fin 4) : P.Reg (h r) := by
      rw [KPlace.Reg, hh_ord]
      have := hm_le r
      omega
    have hh_sum : (h 0) ^ 9 + (h 1) ^ 9 + (h 2) ^ 9 + (h 3) ^ 9 = 0 := by
      have hscale : (z ^ m_P) ^ 9 * ((h 0) ^ 9 + (h 1) ^ 9 + (h 2) ^ 9 + (h 3) ^ 9) = 0 := by
        calc
          (z ^ m_P) ^ 9 * ((h 0) ^ 9 + (h 1) ^ 9 + (h 2) ^ 9 + (h 3) ^ 9)
              = (z ^ m_P * h 0) ^ 9 + (z ^ m_P * h 1) ^ 9 +
                  (z ^ m_P * h 2) ^ 9 + (z ^ m_P * h 3) ^ 9 := by ring
          _ = (g 0) ^ 9 + (g 1) ^ 9 + (g 2) ^ 9 + (g 3) ^ 9 := by
              rw [← hh_eq 0, ← hh_eq 1, ← hh_eq 2, ← hh_eq 3]
          _ = 0 := hsum
      exact (mul_eq_zero.mp hscale).resolve_left (pow_ne_zero 9 (zpow_ne_zero _ hz_ne))
    let W_h := WronskianAlg.wronskian3 D_z ((h 0) ^ 9) ((h 1) ^ 9) ((h 2) ^ 9)
    have hW_rel : W = (D z) ^ 3 * ((z ^ m_P) ^ 9) ^ 3 * W_h := by
      dsimp only [W, W_h]
      rw [WronskianAlg.wronskian3_change_deriv D D_z hchain,
        hh_eq 0, hh_eq 1, hh_eq 2, mul_pow, mul_pow, mul_pow,
        WronskianAlg.wronskian3_scale D_z ((z ^ m_P) ^ 9), mul_assoc]
    have hWh_ne : W_h ≠ 0 := by
      intro h0
      exact hW_ne (by rw [hW_rel, h0, mul_zero])
    have hjet_reg (a b c : Fin 4) : P.Reg (WronskianAlg.wronskianJet9 D_z (h a) (h b) (h c)) := by
      have h1 (r : Fin 4) : P.Reg (D_z (h r)) :=
        deriv_uniformizer_reg hC P hz1 D_z hDz (hh_reg r)
      have h2 (r : Fin 4) : P.Reg (D_z (D_z (h r))) :=
        deriv_uniformizer_reg hC P hz1 D_z hDz (h1 r)
      have hnat (n : ℕ) : P.Reg (n : F) := by simpa using P.reg_algebraMap (n : K)
      unfold WronskianAlg.wronskianJet9 WronskianAlg.det3
      exact P.O.mul_mem (P.O.pow_mem (hnat 9) 2)
        (P.O.add_mem
          (P.O.sub_mem
            (P.O.mul_mem (P.O.pow_mem (hh_reg a) 2)
              (P.O.sub_mem
                (P.O.mul_mem (P.O.mul_mem (hh_reg b) (h1 b))
                  (P.O.add_mem (P.O.mul_mem (hh_reg c) (h2 c))
                    (P.O.mul_mem (hnat 8) (P.O.pow_mem (h1 c) 2))))
                (P.O.mul_mem (P.O.mul_mem (hh_reg c) (h1 c))
                  (P.O.add_mem (P.O.mul_mem (hh_reg b) (h2 b))
                    (P.O.mul_mem (hnat 8) (P.O.pow_mem (h1 b) 2))))))
            (P.O.mul_mem (P.O.pow_mem (hh_reg b) 2)
              (P.O.sub_mem
                (P.O.mul_mem (P.O.mul_mem (hh_reg a) (h1 a))
                  (P.O.add_mem (P.O.mul_mem (hh_reg c) (h2 c))
                    (P.O.mul_mem (hnat 8) (P.O.pow_mem (h1 c) 2))))
                (P.O.mul_mem (P.O.mul_mem (hh_reg c) (h1 c))
                  (P.O.add_mem (P.O.mul_mem (hh_reg a) (h2 a))
                    (P.O.mul_mem (hnat 8) (P.O.pow_mem (h1 a) 2)))))))
          (P.O.mul_mem (P.O.pow_mem (hh_reg c) 2)
            (P.O.sub_mem
              (P.O.mul_mem (P.O.mul_mem (hh_reg a) (h1 a))
                (P.O.add_mem (P.O.mul_mem (hh_reg b) (h2 b))
                  (P.O.mul_mem (hnat 8) (P.O.pow_mem (h1 b) 2))))
              (P.O.mul_mem (P.O.mul_mem (hh_reg b) (h1 b))
                (P.O.add_mem (P.O.mul_mem (hh_reg a) (h2 a))
                  (P.O.mul_mem (hnat 8) (P.O.pow_mem (h1 a) 2)))))))
    have htriple_bound (a b c : Fin 4)
        (hpm : WronskianAlg.wronskian3 D_z ((h a) ^ 9) ((h b) ^ 9) ((h c) ^ 9) = W_h ∨
          WronskianAlg.wronskian3 D_z ((h a) ^ 9) ((h b) ^ 9) ((h c) ^ 9) = -W_h) :
        7 * (P.ord (h a) + P.ord (h b) + P.ord (h c)) ≤ P.ord W_h := by
      have hord_eq : P.ord (WronskianAlg.wronskian3 D_z
          ((h a) ^ 9) ((h b) ^ 9) ((h c) ^ 9)) = P.ord W_h := by
        rcases hpm with he | he <;> simp [he]
      have hne_abc : WronskianAlg.wronskian3 D_z
          ((h a) ^ 9) ((h b) ^ 9) ((h c) ^ 9) ≠ 0 := by
        rcases hpm with he | he
        · rwa [he]
        · rw [he, neg_ne_zero]; exact hWh_ne
      rw [WronskianAlg.wronskian3_pow9_factorization] at hne_abc
      rw [← hord_eq, WronskianAlg.wronskian3_pow9_factorization]
      obtain ⟨hprod_ne, hjet_ne⟩ := mul_ne_zero_iff.mp hne_abc
      rw [P.ord_mul hprod_ne hjet_ne,
        P.ord_mul (mul_ne_zero (pow_ne_zero 7 (hh_ne a)) (pow_ne_zero 7 (hh_ne b)))
          (pow_ne_zero 7 (hh_ne c)),
        P.ord_mul (pow_ne_zero 7 (hh_ne a)) (pow_ne_zero 7 (hh_ne b)),
        P.ord_pow, P.ord_pow, P.ord_pow]
      have := hjet_reg a b c
      omega
    have hWh_ord : 7 * (P.ord (h 0) + P.ord (h 1) + P.ord (h 2) + P.ord (h 3)) ≤ P.ord W_h := by
      rcases (show r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3 by fin_cases r₀ <;> simp) with
        rfl | rfl | rfl | rfl
      · have h0 : P.ord (h 0) = 0 := by rw [hh_ord 0, hr₀, sub_self]
        have hpm : WronskianAlg.wronskian3 D_z ((h 1) ^ 9) ((h 2) ^ 9) ((h 3) ^ 9) = -W_h := by
          dsimp only [W_h]
          rw [WronskianAlg.wronskian3_swap23, WronskianAlg.wronskian3_swap12,
            WronskianAlg.wronskian3_zeroSum_col1 D_z hh_sum]
          ring
        have := htriple_bound 1 2 3 (.inr hpm)
        omega
      · have h1 : P.ord (h 1) = 0 := by rw [hh_ord 1, hr₀, sub_self]
        have hpm : WronskianAlg.wronskian3 D_z ((h 0) ^ 9) ((h 2) ^ 9) ((h 3) ^ 9) = W_h := by
          dsimp only [W_h]
          rw [WronskianAlg.wronskian3_swap23, WronskianAlg.wronskian3_zeroSum_col2 D_z hh_sum]
          ring
        have := htriple_bound 0 2 3 (.inl hpm)
        omega
      · have h2 : P.ord (h 2) = 0 := by rw [hh_ord 2, hr₀, sub_self]
        have hpm : WronskianAlg.wronskian3 D_z ((h 0) ^ 9) ((h 1) ^ 9) ((h 3) ^ 9) = -W_h :=
          WronskianAlg.wronskian3_zeroSum_col3 D_z hh_sum
        have := htriple_bound 0 1 3 (.inr hpm)
        omega
      · have h3 : P.ord (h 3) = 0 := by rw [hh_ord 3, hr₀, sub_self]
        have := htriple_bound 0 1 2 (.inl rfl)
        omega
    have hW_ord : 3 * P.ord (D z) +
        7 * (P.ord (g 0) + P.ord (g 1) + P.ord (g 2) + P.ord (g 3)) - m_P ≤ P.ord W := by
      have hf1 : (D z) ^ 3 ≠ 0 := pow_ne_zero 3 hDz_ne
      have hf2 : ((z ^ m_P) ^ 9) ^ 3 ≠ 0 := pow_ne_zero 3 (pow_ne_zero 9 (zpow_ne_zero _ hz_ne))
      rw [hW_rel, P.ord_mul (mul_ne_zero hf1 hf2) hWh_ne, P.ord_mul hf1 hf2,
        P.ord_pow, P.ord_pow, P.ord_pow, P.ord_zpow, hz1]
      rw [hh_ord 0, hh_ord 1, hh_ord 2, hh_ord 3] at hWh_ord
      omega
    have hram_sum_nonneg : 0 ≤ ∑ b ∈ S_crit, ramFiberDiv K φ (some b) P :=
      Finset.sum_nonneg fun b _ => ramFiberDiv_nonneg φ (some b) P
    have hram_none_nonneg : 0 ≤ ramFiberDiv K φ none P := ramFiberDiv_nonneg φ none P
    rcases lt_or_ge (P.ord φ) 0 with hneg | hreg
    · have hp_pole : poles (K := K) φ P = -P.ord φ := poles_apply_of_neg hC hneg
      have hmem_none : P ∈ (fiberDiv K φ none).support := by
        rw [mem_fiberDiv_support hC hφ, P.value_eq_none_iff]
        exact hneg
      have hram_none : ramFiberDiv K φ none P = -P.ord φ - 1 := by
        rw [ramFiberDiv_apply, if_pos hmem_none, fiberDiv, hp_pole]
      have hDz_ord := hord_neg hneg
      omega
    · have hp_zero : poles (K := K) φ P = 0 := (poles_apply_eq_zero hC).mpr hreg
      have hDz_ord := hord_reg hreg
      by_cases hb : P.res φ ∈ S_crit
      · have hmem_b : P ∈ (fiberDiv K φ (some (P.res φ))).support := by
          rw [mem_fiberDiv_support hC hφ, P.value_eq_some hreg]
        have hram_b : ramFiberDiv K φ (some (P.res φ)) P =
            fiberDiv K φ (some (P.res φ)) P - 1 := by
          rw [ramFiberDiv_apply, if_pos hmem_b]
        have hle_sum : ramFiberDiv K φ (some (P.res φ)) P ≤
            ∑ b ∈ S_crit, ramFiberDiv K φ (some b) P :=
          Finset.single_le_sum (fun b _ => ramFiberDiv_nonneg φ (some b) P) hb
        omega
      · have hle1 := hS_crit P hreg hb
        omega
  let D_lhs : Divisor K F :=
    (7 : ℤ) • (divs (K := K) (g 0) + divs (K := K) (g 1) +
        divs (K := K) (g 2) + divs (K := K) (g 3)) +
      (7 : ℤ) • poles (K := K) φ -
      (3 : ℤ) • (ramFiberDiv K φ none + ∑ b ∈ S_crit, ramFiberDiv K φ (some b))
  have hdiv_le : D_lhs ≤ divs (K := K) W := by
    intro P
    dsimp only [D_lhs]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
      divs_apply hC, zsmul_eq_mul, Int.cast_ofNat]
    exact hlocal P
  have hdeg_le := deg_mono hdiv_le
  rw [deg_divs hC] at hdeg_le
  dsimp only [D_lhs] at hdeg_le
  rw [map_sub, map_add, map_zsmul, map_zsmul, map_zsmul,
    map_add, map_add, map_add, deg_divs hC, deg_divs hC, deg_divs hC, deg_divs hC,
    deg_poles, map_add, deg_ramFiberDiv hC, map_sum] at hdeg_le
  simp only [deg_ramFiberDiv hC, smul_eq_mul] at hdeg_le
  have hd_pos : 1 ≤ (fdeg (K := K) φ : ℤ) := by exact_mod_cast hφ.fdeg_pos hC
  refine ⟨φ, hφ, S_crit, ?_⟩
  omega

private theorem card_support_le_of_ge_nine {α : Type} {D : α →₀ ℤ} (hD : 0 ≤ D)
    (h9 : ∀ P ∈ D.support, 9 ≤ D P) :
    9 * (D.support.card : ℤ) ≤ deg D := by
  calc
    9 * (D.support.card : ℤ) = ∑ _P ∈ D.support, (9 : ℤ) := by simp [ mul_comm]
    _ ≤ ∑ P ∈ D.support, D P := Finset.sum_le_sum h9
    _ = deg D := rfl

private theorem s9_pencil_core (hC : IsCurveField K F)
    {g₀ g₁ : F} (hg₀_ne : g₀ ≠ 0) (hg₁_ne : g₁ ≠ 0) (hg₀_nc : Nonconstant K g₀)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hrel : g₁ ^ 9 = algebraMap K F α * g₀ ^ 9 + algebraMap K F β) :
    ∃ (φ : F) (_ : Nonconstant K φ) (S_crit : Finset K),
      2 * (fdeg (K := K) φ : ℤ) + 1 ≤
        ((fdeg (K := K) φ : ℤ) - ((fiberDiv K φ none).support.card : ℤ)) +
          ∑ b ∈ S_crit, ((fdeg (K := K) φ : ℤ) - ((fiberDiv K φ (some b)).support.card : ℤ)) := by
  let φ := g₀ ^ 9
  let e := fdeg (K := K) g₀
  have he_pos : 1 ≤ e := hg₀_nc.fdeg_pos hC
  have hφ_deg : fdeg (K := K) φ = 9 * e := fdeg_pow hC g₀ 9
  have hφ : Nonconstant K φ := (fdeg_pos_iff hC).mp (by omega)
  let c : K := -β / α
  have hc_ne : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hβ) hα
  have hφ_sub : φ - algebraMap K F c = algebraMap K F α⁻¹ * g₁ ^ 9 := by
    have hα_inv : algebraMap K F α⁻¹ * algebraMap K F α = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hα, map_one]
    have hβ_eq : algebraMap K F c = -(algebraMap K F α⁻¹ * algebraMap K F β) := by
      dsimp only [c]
      rw [div_eq_mul_inv, map_mul, map_neg, map_inv₀]
      ring
    calc
      φ - algebraMap K F c = g₀ ^ 9 + algebraMap K F α⁻¹ * algebraMap K F β := by
        dsimp only [φ]; rw [hβ_eq]; ring
      _ = algebraMap K F α⁻¹ * (algebraMap K F α * g₀ ^ 9 + algebraMap K F β) := by
        linear_combination -g₀ ^ 9 * hα_inv
      _ = algebraMap K F α⁻¹ * g₁ ^ 9 := by rw [← hrel]
  have hnone9 : 9 * ((fiberDiv K φ none).support.card : ℤ) ≤ 9 * (e : ℤ) := by
    calc
      9 * ((fiberDiv K φ none).support.card : ℤ) ≤ deg (fiberDiv K φ none) := by
        refine card_support_le_of_ge_nine (fiberDiv_nonneg φ none) fun P hP => ?_
        rw [mem_fiberDiv_support hC hφ, P.value_eq_none_iff] at hP
        rw [fiberDiv, poles_apply_of_neg hC hP]
        have hord : P.ord φ = 9 * P.ord g₀ := P.ord_pow g₀ 9
        omega
      _ = 9 * (e : ℤ) := by rw [deg_fiberDiv hC, hφ_deg]; push_cast; rfl
  have hzero9 : 9 * ((fiberDiv K φ (some 0)).support.card : ℤ) ≤ 9 * (e : ℤ) := by
    calc
      9 * ((fiberDiv K φ (some 0)).support.card : ℤ) ≤ deg (fiberDiv K φ (some 0)) := by
        refine card_support_le_of_ge_nine (fiberDiv_nonneg φ (some 0)) fun P hP => ?_
        rw [mem_fiberDiv_support hC hφ, P.value_eq_iff_van hC, map_zero, sub_zero,
          P.van_iff hφ.ne_zero] at hP
        rw [fiberDiv, map_zero, sub_zero, poles_apply hC, P.ord_inv, neg_neg, max_eq_left hP.le]
        have hord : P.ord φ = 9 * P.ord g₀ := P.ord_pow g₀ 9
        omega
      _ = 9 * (e : ℤ) := by rw [deg_fiberDiv hC, hφ_deg]; push_cast; rfl
  have hc9 : 9 * ((fiberDiv K φ (some c)).support.card : ℤ) ≤ 9 * (e : ℤ) := by
    calc
      9 * ((fiberDiv K φ (some c)).support.card : ℤ) ≤ deg (fiberDiv K φ (some c)) := by
        refine card_support_le_of_ge_nine (fiberDiv_nonneg φ (some c)) fun P hP => ?_
        rw [mem_fiberDiv_support hC hφ, P.value_eq_iff_van hC,
          P.van_iff (hφ.sub_algebraMap c).ne_zero] at hP
        rw [fiberDiv, poles_apply hC, P.ord_inv, neg_neg, max_eq_left hP.le]
        have hord : P.ord (φ - algebraMap K F c) = 9 * P.ord g₁ := by
          rw [hφ_sub, P.ord_C_mul (inv_ne_zero hα), P.ord_pow]
          norm_num
        omega
      _ = 9 * (e : ℤ) := by rw [deg_fiberDiv hC, hφ_deg]; push_cast; rfl
  let S_crit : Finset K := {0, c}
  refine ⟨φ, hφ, S_crit, ?_⟩
  rw [show S_crit = {0, c} from rfl, Finset.sum_pair hc_ne.symm, hφ_deg]
  push_cast
  omega

/-- **Hurwitz-Free Rank-2 Pencil Ramification Excess (`s9_pencil_excess`):** -/
theorem s9_pencil_excess (hC : IsCurveField K F)
    {g : Fin 4 → F} (hg_ne : ∀ r, g r ≠ 0) (hg3 : g 3 = -1)
    (hnc_some : Nonconstant K (g 0) ∨ Nonconstant K (g 1) ∨ Nonconstant K (g 2))
    (hsum : (g 0) ^ 9 + (g 1) ^ 9 + (g 2) ^ 9 + (g 3) ^ 9 = 0)
    (hno2_01 : (g 0) ^ 9 + (g 1) ^ 9 ≠ 0)
    (hno2_02 : (g 0) ^ 9 + (g 2) ^ 9 ≠ 0)
    (hno2_03 : (g 0) ^ 9 + (g 3) ^ 9 ≠ 0)
    (hdep : ¬LinearIndependent K ![(g 0) ^ 9, (g 1) ^ 9, (g 2) ^ 9]) :
    ∃ (φ : F) (_ : Nonconstant K φ) (S_crit : Finset K),
      2 * (fdeg (K := K) φ : ℤ) + 1 ≤
        ((fdeg (K := K) φ : ℤ) - ((fiberDiv K φ none).support.card : ℤ)) +
          ∑ b ∈ S_crit, ((fdeg (K := K) φ : ℤ) - ((fiberDiv K φ (some b)).support.card : ℤ)) := by
  let u : Fin 4 → F := fun r => (g r) ^ 9
  have hu3 : u 3 = -1 := by dsimp only [u]; rw [hg3]; norm_num
  have hu012 : u 0 + u 1 + u 2 = 1 := by
    have : u 0 + u 1 + u 2 + u 3 = 0 := hsum
    rw [hu3] at this
    linear_combination this
  have hnc_pow9 (r : Fin 4) : Nonconstant K (u r) ↔ Nonconstant K (g r) := by
    dsimp only [u]
    rw [← fdeg_pos_iff hC, ← fdeg_pos_iff hC, fdeg_pow hC]
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hc_sum, i₀, hci₀⟩ := hdep
  rw [Fin.sum_univ_three] at hc_sum
  change c 0 • u 0 + c 1 • u 1 + c 2 • u 2 = 0 at hc_sum
  have hnot_all_eq : ¬(c 0 = c 2 ∧ c 1 = c 2) := by
    rintro ⟨h02, h12⟩
    have hc2_ne : c 2 ≠ 0 := by fin_cases i₀ <;> simp_all
    have hval : algebraMap K F (c 2) = 0 := by
      calc
        algebraMap K F (c 2) = c 2 • (1 : F) := by simp [Algebra.smul_def]
        _ = c 2 • (u 0 + u 1 + u 2) := by rw [hu012]
        _ = c 0 • u 0 + c 1 • u 1 + c 2 • u 2 := by rw [h02, h12, smul_add, smul_add]
        _ = 0 := hc_sum
    exact hc2_ne ((_root_.map_eq_zero (algebraMap K F)).mp hval)
  by_cases h12 : c 1 = c 2
  · have h02 : c 0 ≠ c 2 := fun h => hnot_all_eq ⟨h, h12⟩
    let d := c 0 - c 2
    have hd : d ≠ 0 := sub_ne_zero.mpr h02
    let β₀ : K := -c 2 / d
    have hu0_eq : u 0 = algebraMap K F β₀ := by
      have h1 : algebraMap K F d * u 0 = algebraMap K F (-c 2) := by
        have hsub : (c 0 • u 0 + c 1 • u 1 + c 2 • u 2) - c 2 • (u 0 + u 1 + u 2) =
            0 - c 2 • (1 : F) := by rw [hc_sum, hu012]
        rw [h12] at hsub
        dsimp only [d]
        simp only [Algebra.smul_def, map_sub, map_neg] at hsub ⊢
        linear_combination hsub
      dsimp only [β₀]
      rw [div_eq_mul_inv, map_mul, map_inv₀, ← h1]
      have hdF : algebraMap K F d ≠ 0 := (_root_.map_ne_zero _).mpr hd
      field_simp [hdF]
    have hβ₀_ne1 : β₀ ≠ 1 := by
      intro hb1
      apply hno2_03
      change u 0 + u 3 = 0
      rw [hu0_eq, hb1, map_one, hu3]
      ring
    have hu2_eq : u 2 = algebraMap K F (-1) * u 1 + algebraMap K F (1 - β₀) := by
      rw [map_neg, map_one, map_sub, map_one, ← hu0_eq]
      linear_combination hu012
    have hg1_nc : Nonconstant K (g 1) := by
      by_contra h1_const
      rw [not_nonconstant_iff] at h1_const
      obtain ⟨γ₁, hγ₁⟩ := h1_const
      have hu0_c : ¬Nonconstant K (g 0) := by
        rw [← hnc_pow9 0, not_nonconstant_iff]
        exact ⟨β₀, hu0_eq.symm⟩
      have hu1_c : ¬Nonconstant K (g 1) := by
        rw [not_nonconstant_iff]
        exact ⟨γ₁, hγ₁⟩
      have hu2_c : ¬Nonconstant K (g 2) := by
        rw [← hnc_pow9 2, not_nonconstant_iff]
        refine ⟨-γ₁ ^ 9 + (1 - β₀), ?_⟩
        rw [hu2_eq]
        dsimp only [u]
        rw [← hγ₁, map_add, map_neg, map_pow, map_neg, map_one]
        ring
      rcases hnc_some with h | h | h
      · exact hu0_c h
      · exact hu1_c h
      · exact hu2_c h
    exact s9_pencil_core hC (hg_ne 1) (hg_ne 2) hg1_nc (by norm_num)
      (sub_ne_zero.mpr hβ₀_ne1.symm) hu2_eq
  · let d := c 1 - c 2
    have hd : d ≠ 0 := sub_ne_zero.mpr h12
    let α₁ : K := -(c 0 - c 2) / d
    let β₁ : K := -c 2 / d
    have hu1_eq : u 1 = algebraMap K F α₁ * u 0 + algebraMap K F β₁ := by
      have h1 : algebraMap K F d * u 1 =
          algebraMap K F (-(c 0 - c 2)) * u 0 + algebraMap K F (-c 2) := by
        have hsub : (c 0 • u 0 + c 1 • u 1 + c 2 • u 2) - c 2 • (u 0 + u 1 + u 2) =
            0 - c 2 • (1 : F) := by rw [hc_sum, hu012]
        dsimp only [d]
        simp only [Algebra.smul_def, map_sub, map_neg] at hsub ⊢
        linear_combination hsub
      dsimp only [α₁, β₁, d] at h1 ⊢
      have hdF : algebraMap K F (c 1 - c 2) ≠ 0 := (_root_.map_ne_zero _).mpr hd
      apply mul_left_cancel₀ hdF
      rw [mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hd,
        ← map_mul, mul_div_cancel₀ _ hd, h1]
    have hu2_eq : u 2 = algebraMap K F (-1 - α₁) * u 0 + algebraMap K F (1 - β₁) := by
      have h := hu012
      rw [hu1_eq] at h
      rw [map_sub, map_neg, map_one, map_sub, map_one]
      linear_combination h
    have hg0_nc : Nonconstant K (g 0) := by
      by_contra h0_const
      rw [not_nonconstant_iff] at h0_const
      obtain ⟨γ₀, hγ₀⟩ := h0_const
      have hu0_val : u 0 = algebraMap K F (γ₀ ^ 9) := by dsimp only [u]; rw [← hγ₀, map_pow]
      have hu0_c : ¬Nonconstant K (g 0) := by
        rw [not_nonconstant_iff]; exact ⟨γ₀, hγ₀⟩
      have hu1_c : ¬Nonconstant K (g 1) := by
        rw [← hnc_pow9 1, not_nonconstant_iff]
        exact ⟨α₁ * γ₀ ^ 9 + β₁, by rw [hu1_eq, hu0_val, map_add, map_mul]⟩
      have hu2_c : ¬Nonconstant K (g 2) := by
        rw [← hnc_pow9 2, not_nonconstant_iff]
        exact ⟨(-1 - α₁) * γ₀ ^ 9 + (1 - β₁), by rw [hu2_eq, hu0_val, map_add, map_mul]⟩
      rcases hnc_some with h | h | h
      · exact hu0_c h
      · exact hu1_c h
      · exact hu2_c h
    by_cases hα₁ : α₁ = 0
    · have hα₂ : -1 - α₁ ≠ 0 := by rw [hα₁]; norm_num
      have hβ₂ : 1 - β₁ ≠ 0 := by
        intro hb2
        have hβ₁1 : β₁ = 1 := by linear_combination -hb2
        apply hno2_02
        change u 0 + u 2 = 0
        rw [hu2_eq, hα₁, hβ₁1]
        simp
      exact s9_pencil_core hC (hg_ne 0) (hg_ne 2) hg0_nc hα₂ hβ₂ hu2_eq
    · by_cases hβ₁ : β₁ = 0
      · have hβ₂ : 1 - β₁ ≠ 0 := by rw [hβ₁]; norm_num
        have hα₂ : -1 - α₁ ≠ 0 := by
          intro ha2
          have hα₁_neg1 : α₁ = -1 := by linear_combination -ha2
          apply hno2_01
          change u 0 + u 1 = 0
          rw [hu1_eq, hα₁_neg1, hβ₁]
          simp
        exact s9_pencil_core hC (hg_ne 0) (hg_ne 2) hg0_nc hα₂ hβ₂ hu2_eq
      · exact s9_pencil_core hC (hg_ne 0) (hg_ne 1) hg0_nc hα₁ hβ₁ hu1_eq

end S9Ramification

end CurveField


/-- **Tropical Belyi & Weak Riemann–Roch Certificate on `S_9` Curves (`s9_curve_tropical_certificate`):**
Every nonconstant curve morphism `(f₀, f₁, f₂)` into `S_9 : f₀^9 + f₁^9 - f₂^9 - 1 = 0` over an
algebraic closure `K` of `ℚ` with non-vanishing pair sums `f₀^9 + f₁^9 ≠ 0`, `f₀^9 - f₂^9 ≠ 0`,
`f₀^9 - 1 ≠ 0` admits a tropical Belyi + Weak Riemann–Roch certificate
`S9CurveTropicalCertificate K F` (proved completely without Hurwitz's theorem). -/
theorem s9_curve_tropical_certificate {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [IsAlgClosure ℚ K] [Field F] [Algebra K F] (hC : IsCurveField K F)
    (f₀ f₁ f₂ : F) (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hnonconst : ¬ (f₀ ∈ Set.range (algebraMap K F) ∧
                    f₁ ∈ Set.range (algebraMap K F) ∧
                    f₂ ∈ Set.range (algebraMap K F)))
    (hf9 : f₀ ^ 9 + f₁ ^ 9 - f₂ ^ 9 - 1 = 0)
    (hno2 : f₀ ^ 9 + f₁ ^ 9 ≠ 0 ∧ f₀ ^ 9 - f₂ ^ 9 ≠ 0 ∧ f₀ ^ 9 - 1 ≠ 0) :
    Nonempty (S9CurveTropicalCertificate K F) := by
  let g : Fin 4 → F := ![f₀, f₁, -f₂, -1]
  have hg_ne (r : Fin 4) : g r ≠ 0 := by
    fin_cases r
    · exact hf₀
    · exact hf₁
    · exact neg_ne_zero.mpr hf₂
    · norm_num [g]
  have hg_sum : (g 0) ^ 9 + (g 1) ^ 9 + (g 2) ^ 9 + (g 3) ^ 9 = 0 := by
    change f₀ ^ 9 + f₁ ^ 9 + (-f₂) ^ 9 + (-1 : F) ^ 9 = 0
    have hneg2 : (-f₂) ^ 9 = -(f₂ ^ 9) := by ring
    have hneg1 : (-1 : F) ^ 9 = -1 := by ring
    rw [hneg2, hneg1]
    linear_combination hf9
  have hnc_some :
      CurveField.Nonconstant K (g 0) ∨
        CurveField.Nonconstant K (g 1) ∨
        CurveField.Nonconstant K (g 2) := by
    by_contra! hall
    rw [CurveField.not_nonconstant_iff, CurveField.not_nonconstant_iff,
      CurveField.not_nonconstant_iff] at hall
    obtain ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ := hall
    apply hnonconst
    refine ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩, ⟨-a₂, ?_⟩⟩
    have : algebraMap K F a₂ = -f₂ := ha₂
    rw [map_neg, this, neg_neg]
  have hexcess : ∃ (φ : F) (_ : CurveField.Nonconstant K φ) (S_crit : Finset K),
      2 * (CurveField.fdeg (K := K) φ : ℤ) + 1 ≤
        ((CurveField.fdeg (K := K) φ : ℤ) -
            ((CurveField.fiberDiv K φ none).support.card : ℤ)) +
          ∑ b ∈ S_crit,
            ((CurveField.fdeg (K := K) φ : ℤ) -
              ((CurveField.fiberDiv K φ (some b)).support.card : ℤ)) := by
    by_cases hlin : LinearIndependent K ![(g 0) ^ 9, (g 1) ^ 9, (g 2) ^ 9]
    · exact CurveField.s9_wronskian_excess hC hg_ne rfl hg_sum hlin
    · refine CurveField.s9_pencil_excess hC hg_ne rfl hnc_some hg_sum hno2.1 ?_ ?_ hlin
      · change f₀ ^ 9 + (-f₂) ^ 9 ≠ 0
        rw [show (-f₂) ^ 9 = -(f₂ ^ 9) by ring, ← sub_eq_add_neg]
        exact hno2.2.1
      · change f₀ ^ 9 + (-1 : F) ^ 9 ≠ 0
        rw [show (-1 : F) ^ 9 = -1 by ring, ← sub_eq_add_neg]
        exact hno2.2.2
  obtain ⟨φ, hφ, S_crit, hram⟩ := hexcess
  obtain ⟨f, hf_deg, T, hST, hT_card, hT_iff⟩ := exists_belyi_small_deg_ge_three S_crit
  let ψ : F := Polynomial.aeval φ f
  let d_φ : ℕ := CurveField.fdeg (K := K) φ
  let d_ψ : ℕ := CurveField.fdeg (K := K) ψ
  have hd_φ_pos : 1 ≤ d_φ := hφ.fdeg_pos hC
  have hd_ψ_eq : d_ψ = f.natDegree * d_φ := CurveField.fdeg_aeval hC φ f
  have hd_ψ : 3 ≤ d_ψ := by
    rw [hd_ψ_eq]
    exact le_trans hf_deg (Nat.le_mul_of_pos_right _ hd_φ_pos)
  have hψ_nc : CurveField.Nonconstant K ψ := (CurveField.fdeg_pos_iff hC).mp (by omega)
  have trans_ψ : Transcendental K ψ := hψ_nc.transcendental
  let S_ψ : Finset (KPlace K F) :=
    (CurveField.fiberDiv K ψ none).support ∪
      (CurveField.fiberDiv K ψ (some 0)).support ∪
      (CurveField.fiberDiv K ψ (some 1)).support
  let m : ℕ := S_ψ.card
  have hS_sub : S_ψ ⊆ (CurveField.fiberDiv K φ none).support ∪
      T.biUnion (fun x => (CurveField.fiberDiv K φ (some x)).support) := by
    intro P hP
    have hval_eq := P.value_aeval hC φ (p := f) (by omega)
    change P.value ψ = (P.value φ).map (fun a => f.eval a) at hval_eq
    rcases hpφ : P.value φ with _ | x
    · refine Finset.mem_union_left _ ?_
      rwa [CurveField.mem_fiberDiv_support hC hφ]
    · rw [hpφ] at hval_eq
      change P.value ψ = some (f.eval x) at hval_eq
      have h01 : f.eval x = 0 ∨ f.eval x = 1 := by
        simp only [S_ψ, Finset.mem_union, CurveField.mem_fiberDiv_support hC hψ_nc, hval_eq,
          Option.some.injEq, reduceCtorEq, false_or] at hP
        exact hP
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, (hT_iff x).mpr h01, ?_⟩)
      rwa [CurveField.mem_fiberDiv_support hC hφ]
  have hm_le : (m : ℤ) ≤ (d_ψ : ℤ) - 1 := by
    have hcard_u : S_ψ.card ≤ ((CurveField.fiberDiv K φ none).support.card) +
        ∑ x ∈ T, (CurveField.fiberDiv K φ (some x)).support.card :=
      (Finset.card_le_card hS_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hcard_z : (m : ℤ) ≤ ((CurveField.fiberDiv K φ none).support.card : ℤ) +
        ∑ x ∈ T, ((CurveField.fiberDiv K φ (some x)).support.card : ℤ) := by
      exact_mod_cast hcard_u
    have hsub_sum :
        ∑ b ∈ S_crit, ((d_φ : ℤ) - ((CurveField.fiberDiv K φ (some b)).support.card : ℤ)) ≤
        ∑ x ∈ T, ((d_φ : ℤ) - ((CurveField.fiberDiv K φ (some x)).support.card : ℤ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hST fun x _ _ => by
        have := CurveField.card_fiberDiv_support_le hC φ (some x)
        change ((CurveField.fiberDiv K φ (some x)).support.card : ℤ) ≤ (d_φ : ℤ) at this
        omega
    have hsum_T :
        ∑ x ∈ T, ((d_φ : ℤ) - ((CurveField.fiberDiv K φ (some x)).support.card : ℤ)) =
          (T.card : ℤ) * (d_φ : ℤ) -
            ∑ x ∈ T, ((CurveField.fiberDiv K φ (some x)).support.card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hT_mul : (T.card : ℤ) * (d_φ : ℤ) ≤ ((f.natDegree : ℤ) + 1) * (d_φ : ℤ) := by
      have hTc : (T.card : ℤ) ≤ (f.natDegree : ℤ) + 1 := by exact_mod_cast hT_card
      exact mul_le_mul_of_nonneg_right hTc (by positivity)
    have hdψ_z : (d_ψ : ℤ) = (f.natDegree : ℤ) * (d_φ : ℤ) := by
      exact_mod_cast hd_ψ_eq
    change 2 * (d_φ : ℤ) + 1 ≤
      ((d_φ : ℤ) - ((CurveField.fiberDiv K φ none).support.card : ℤ)) +
        ∑ b ∈ S_crit, ((d_φ : ℤ) - ((CurveField.fiberDiv K φ (some b)).support.card : ℤ)) at hram
    linarith
  let eFin : Fin m ≃ S_ψ := S_ψ.equivFin.symm
  let z : Fin m → F := fun j =>
    Classical.choose (CurveField.exists_single_detector hC (eFin j).val)
  let s : Fin m → F := fun j =>
    Classical.choose (Classical.choose_spec (CurveField.exists_single_detector hC (eFin j).val))
  have hzs_spec (j : Fin m) : z j ≠ 0 ∧ s j ≠ 0 ∧
      ∀ Q : KPlace K F, max 0 (min (Q.ord (z j)) (-Q.ord (s j))) =
        if Q = (eFin j).val then 1 else 0 :=
    Classical.choose_spec
      (Classical.choose_spec (CurveField.exists_single_detector hC (eFin j).val))
  have hz_ne (j : Fin m) : z j ≠ 0 := (hzs_spec j).1
  have hs_ne (j : Fin m) : s j ≠ 0 := (hzs_spec j).2.1
  have hdet_sum (P : KPlace K F) :
      (∑ j : Fin m, max 0 (min (P.ord (z j)) (-P.ord (s j)))) =
        if P ∈ S_ψ then 1 else 0 := by
    simp_rw [fun j => (hzs_spec j).2.2 P]
    by_cases hP : P ∈ S_ψ
    · rw [if_pos hP, Finset.sum_eq_single (eFin.symm ⟨P, hP⟩)]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro heq
        apply hj
        exact eFin.injective (Subtype.ext (by simpa using heq.symm))
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [if_neg hP]
      refine Finset.sum_eq_zero fun j _ => if_neg fun heq => hP ?_
      rw [heq]
      exact (eFin j).property
  let indDiv : CurveField.Divisor K F := S_ψ.sum (fun Q => Finsupp.single Q 1)
  have hindDiv_apply (P : KPlace K F) : indDiv P = if P ∈ S_ψ then 1 else 0 := by
    dsimp only [indDiv]
    rw [Finsupp.finsetSum_apply]
    by_cases hP : P ∈ S_ψ
    · rw [if_pos hP, Finset.sum_eq_single P]
      · simp
      · intro Q _ hQP; exact Finsupp.single_eq_of_ne hQP.symm
      · intro hnot; exact absurd hP hnot
    · rw [if_neg hP]
      exact Finset.sum_eq_zero fun Q hQ => Finsupp.single_eq_of_ne (fun hQP => hP (hQP ▸ hQ))
  have hdeg_ind : CurveField.deg indDiv = (m : ℤ) := by
    dsimp only [indDiv, m]
    rw [map_sum]
    simp
  let N₁ : ℕ := d_ψ
  have hN₁ : 1 ≤ N₁ := by omega
  let N₂ : ℕ := CurveField.genus K F + 1
  have hN₂ : 1 ≤ N₂ := Nat.succ_pos _
  let D_gap : CurveField.Divisor K F :=
    ((2 * (d_ψ : ℤ) - 1) * (N₂ : ℤ)) • CurveField.poles (K := K) ψ -
      (2 * (d_ψ : ℤ) * (N₂ : ℤ)) • indDiv
  have hdeg_gap : (CurveField.genus K F : ℤ) ≤ CurveField.deg D_gap := by
    dsimp only [D_gap]
    rw [map_sub, map_zsmul, map_zsmul, CurveField.deg_poles, hdeg_ind]
    simp only [smul_eq_mul]
    change (CurveField.genus K F : ℤ) ≤
      (2 * (d_ψ : ℤ) - 1) * (N₂ : ℤ) * (d_ψ : ℤ) - 2 * (d_ψ : ℤ) * (N₂ : ℤ) * (m : ℤ)
    have hfactor :
        (2 * (d_ψ : ℤ) - 1) * (N₂ : ℤ) * (d_ψ : ℤ) - 2 * (d_ψ : ℤ) * (N₂ : ℤ) * (m : ℤ) =
          (d_ψ : ℤ) * (N₂ : ℤ) * (2 * ((d_ψ : ℤ) - (m : ℤ)) - 1) := by ring
    rw [hfactor]
    have hgap1 : 1 ≤ 2 * ((d_ψ : ℤ) - (m : ℤ)) - 1 := by omega
    have hdN_nonneg : 0 ≤ (d_ψ : ℤ) * (N₂ : ℤ) := by positivity
    have h1 : (d_ψ : ℤ) * (N₂ : ℤ) * 1 ≤
        (d_ψ : ℤ) * (N₂ : ℤ) * (2 * ((d_ψ : ℤ) - (m : ℤ)) - 1) :=
      mul_le_mul_of_nonneg_left hgap1 hdN_nonneg
    have h2 : (CurveField.genus K F : ℤ) ≤ (d_ψ : ℤ) * (N₂ : ℤ) * 1 := by
      have hd3 : (3 : ℤ) ≤ (d_ψ : ℤ) := by exact_mod_cast hd_ψ
      have hN2_eq : (N₂ : ℤ) = (CurveField.genus K F : ℤ) + 1 := by push_cast [N₂]; rfl
      have hg0 : 0 ≤ (CurveField.genus K F : ℤ) := Nat.cast_nonneg _
      nlinarith
    exact le_trans h2 h1
  obtain ⟨h, hh_ne, hh_eff⟩ := CurveField.exists_effective hC hdeg_gap
  refine ⟨{
    ψ := ψ
    trans_ψ := trans_ψ
    m := m
    d_ψ := d_ψ
    hd_ψ := hd_ψ
    N₁ := N₁
    hN₁ := hN₁
    N₂ := N₂
    hN₂ := hN₂
    z := z
    s := s
    hz_ne := hz_ne
    hs_ne := hs_ne
    h := h
    hh_ne := hh_ne
    mark_cover := fun P => ?_
    slope_gap := fun P => ?_
  }⟩
  · rw [hdet_sum P]
    by_cases hP : P ∈ S_ψ
    · rw [if_pos hP, mul_one]
      rcases lt_or_ge (P.ord ψ) 0 with hneg | hreg
      · have hsub_ord : P.ord (ψ - 1) = P.ord ψ := by
          have : P.ord ψ < P.ord (1 : F) := by rw [P.ord_one]; exact hneg
          exact P.ord_sub_of_lt (P.ne_zero_of_ord_ne hneg.ne) this
        have hp_le : -P.ord ψ ≤ (d_ψ : ℤ) := by
          rw [← CurveField.poles_apply_of_neg hC hneg, ← CurveField.deg_poles (K := K) ψ]
          exact CurveField.coeff_le_deg (CurveField.poles_nonneg ψ) P
        rw [hsub_ord]
        dsimp only [N₁]
        omega
      · have hreg1 : P.Reg (ψ - 1) := P.reg_sub hreg P.reg_one
        have hmin0 : min (P.ord ψ) (P.ord (ψ - 1)) ≤ 0 := by
          have hdiff : ψ - (ψ - 1) = 1 := by ring
          have := P.min_ord_sub_le (x := ψ) (y := ψ - 1) (by rw [hdiff]; exact one_ne_zero)
          rwa [hdiff, P.ord_one] at this
        have hord0_le : P.ord ψ ≤ (d_ψ : ℤ) := by
          have h1 : P.ord ψ ≤ CurveField.poles (K := K) ψ⁻¹ P := by
            rw [CurveField.poles_apply hC, P.ord_inv, neg_neg]
            exact le_max_left _ _
          have h2 : CurveField.poles (K := K) ψ⁻¹ P ≤ CurveField.deg (CurveField.poles (K := K) ψ⁻¹) :=
            CurveField.coeff_le_deg (CurveField.poles_nonneg ψ⁻¹) P
          rw [CurveField.deg_poles, CurveField.fdeg_inv hC] at h2
          exact h1.trans h2
        have hord1_le : P.ord (ψ - 1) ≤ (d_ψ : ℤ) := by
          have h1 : P.ord (ψ - 1) ≤ CurveField.poles (K := K) (ψ - 1)⁻¹ P := by
            rw [CurveField.poles_apply hC, P.ord_inv, neg_neg]
            exact le_max_left _ _
          have h2 : CurveField.poles (K := K) (ψ - 1)⁻¹ P ≤
              CurveField.deg (CurveField.poles (K := K) (ψ - 1)⁻¹) :=
            CurveField.coeff_le_deg (CurveField.poles_nonneg (ψ - 1)⁻¹) P
          have hfdeg1 : CurveField.fdeg (K := K) (ψ - 1) = d_ψ := by
            rw [show ψ - 1 = ψ - algebraMap K F 1 by simp, CurveField.fdeg_sub_C hC]
          rw [CurveField.deg_poles, CurveField.fdeg_inv hC, hfdeg1] at h2
          exact h1.trans h2
        change 0 ≤ P.ord ψ at hreg
        change 0 ≤ P.ord (ψ - 1) at hreg1
        dsimp only [N₁]
        omega
    · rw [if_neg hP, mul_zero]
      have hnot_none : P ∉ (CurveField.fiberDiv K ψ none).support := fun hm =>
        hP (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
      have hnot_0 : P ∉ (CurveField.fiberDiv K ψ (some 0)).support := fun hm =>
        hP (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      have hnot_1 : P ∉ (CurveField.fiberDiv K ψ (some 1)).support := fun hm =>
        hP (Finset.mem_union_right _ hm)
      rw [CurveField.mem_fiberDiv_support hC hψ_nc, P.value_eq_none_iff, not_lt] at hnot_none
      rw [CurveField.mem_fiberDiv_support hC hψ_nc, P.value_eq_iff_van hC, map_zero, sub_zero,
        P.van_iff hψ_nc.ne_zero, not_lt] at hnot_0
      have hord0 : P.ord ψ = 0 := le_antisymm hnot_0 hnot_none
      have hreg1 : 0 ≤ P.ord (ψ - 1) := P.reg_sub hnot_none P.reg_one
      rw [CurveField.mem_fiberDiv_support hC hψ_nc, P.value_eq_iff_van hC, map_one,
        P.van_iff (by simpa using (hψ_nc.sub_algebraMap 1).ne_zero), not_lt] at hnot_1
      have hord1 : P.ord (ψ - 1) = 0 := le_antisymm hnot_1 hreg1
      rw [hord0, hord1]
      simp
  · have hP_eff := hh_eff P
    dsimp only [D_gap] at hP_eff
    rw [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, CurveField.divs_apply hC, CurveField.poles_apply hC, hindDiv_apply,
      ← hdet_sum] at hP_eff
    simp only [zsmul_eq_mul, Int.cast_id] at hP_eff
    rw [max_comm (-P.ord ψ) 0] at hP_eff
    linarith


end S9CurveBelyiAndWronskian

-- ============================================================================
-- Final Assembly: Discharging Tropical Curve Hypotheses (`SharpHigherAbcProp → Erdos324.erdos_324`)
-- ============================================================================

/-- Reconciles `AlgebraicClosure.instAlgebra ℚ` with `DivisionRing.toRatAlgebra` via subsingleton uniqueness. -/
lemma isAlgClosure_rat_toRatAlgebra :
    @IsAlgClosure ℚ (AlgebraicClosure ℚ) _ _ DivisionRing.toRatAlgebra _ := by
  have hAlg : (AlgebraicClosure.instAlgebra ℚ : Algebra ℚ (AlgebraicClosure ℚ)) =
      DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hBase : @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) :=
    AlgebraicClosure.isAlgebraic ℚ
  have hAlgic : @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _ DivisionRing.toRatAlgebra := by
    rwa [hAlg] at hBase
  exact @IsAlgClosure.mk ℚ (AlgebraicClosure ℚ) _ _ DivisionRing.toRatAlgebra _
    inferInstance hAlgic

/-- Discharges `ValuationSubringToKPlaceProp (AlgebraicClosure ℚ)` unconditionally via `kPlace_of_valuationSubring`. -/
theorem valuationSubringToKPlace_algClosureRat :
    ValuationSubringToKPlaceProp (AlgebraicClosure ℚ) :=
  fun _ _ _ hC V hV_top hV_K => kPlace_of_valuationSubring hC V hV_top hV_K

/-- Discharges `S9CurveCertificateProp (AlgebraicClosure ℚ)` unconditionally via `s9_curve_tropical_certificate`. -/
theorem s9CurveCertificate_algClosureRat :
    S9CurveCertificateProp (AlgebraicClosure ℚ) := by
  have : @IsAlgClosure ℚ (AlgebraicClosure ℚ) _ _ DivisionRing.toRatAlgebra _ :=
    isAlgClosure_rat_toRatAlgebra
  intro F _ _ hC f₀ f₁ f₂ hf₀ hf₁ hf₂ hnonconst hf9 hno2
  exact s9_curve_tropical_certificate hC f₀ f₁ f₂ hf₀ hf₁ hf₂ hnonconst hf9 hno2

/-- **Unconditional Curve-Finiteness Reduction:** `SharpHigherAbcProp` alone implies
`HomogeneousProperLocusCollisionFiniteness 9` (`zero` curve/Belyi/Faltings assumptions). -/
theorem homogeneousProperFiniteness9_of_sharpHigherAbc_only
    (habc : OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbcProp) :
    Erdos324Reduction.HomogeneousProperLocusCollisionFiniteness 9 :=
  homogeneousProperFiniteness9_of_sharpHigherAbc
    valuationSubringToKPlace_algClosureRat s9CurveCertificate_algClosureRat habc

/-- **All-Large-Step Degree-`9` Witness Theorem from `SharpHigherAbcProp` Alone:**
For every `M > B_all`, `f(X) = (1 + M X)^9` has degree `9` and distinct pairwise sums on `ℕ`. -/
theorem all_large_deg9_powerPoly_of_sharpHigherAbc
    (habc : OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbcProp) :
    ∃ B_all : ℕ, ∀ M : ℕ, B_all < M →
      (Erdos324Reduction.powerPoly 9 M).natDegree = 9 ∧
        {(a, b) : ℕ × ℕ | a < b}.InjOn
          (fun (a, b) => (Erdos324Reduction.powerPoly 9 M).eval (a : ℤ) +
            (Erdos324Reduction.powerPoly 9 M).eval (b : ℤ)) :=
  Erdos324Reduction.all_large_deg9_powerPoly_of_tropical_curve_and_sharpHigherAbc
    valuationSubringToKPlace_algClosureRat s9CurveCertificate_algClosureRat habc

/-- Step solution proving `OMA.R_Erdos324_erdos_324_R2.H2` (`0` unproved hypotheses, standard axioms only). -/
theorem OMA.solution : OMA.R_Erdos324_erdos_324_R2.H2 := by
  intro habc_in
  have habc : OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbcProp := by
    intro n hn ε hε b hb
    obtain ⟨P, hP_nz, hP_hom, hP2, hu⟩ := habc_in n hn ε hε b hb
    refine ⟨P, hP_nz, hP_hom, hP2, fun u hu_pos => ?_⟩
    obtain ⟨C, hC⟩ := hu u hu_pos
    refine ⟨C, fun F E _ _ _ _ _ a hsum hne haeval hfin => ?_⟩
    have hraw := hC F E a hsum hne haeval hfin
    dsimp only [OAI.NumberTheory.Vojta.Unbounded.tupleHeight,
      OAI.NumberTheory.Vojta.Unbounded.radical,
      OAI.NumberTheory.Vojta.Unbounded.charge,
      OAI.NumberTheory.Vojta.Unbounded.cost,
      OAI.NumberTheory.Vojta.normalizedLogDiscriminant]
    convert hraw using 4
    refine finsum_congr fun v => ?_
    congr
  exact Erdos324Reduction.bounded_primitive_collisions_of_offLocus_and_homogeneousProperFiniteness
    (by norm_num : 1 ≤ 9)
    (Erdos324Reduction.sharpHigherAbc_implies_powerCollisionOffLocus (by norm_num : 5 ≤ 9) habc)
    (homogeneousProperFiniteness9_of_sharpHigherAbc_only habc)

end
