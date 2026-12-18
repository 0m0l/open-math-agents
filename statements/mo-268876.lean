import Mathlib

/-!
# Gauge equivalence between operators

Source: https://mathoverflow.net/questions/268876
Asked by raizen
Credit: @evnsnclr

For a third-order linear differential operator over the complex rational function field,
suppose its Picard–Vessiot Galois group acts on solutions through
SO(3, ℂ) × ℂˣ. Then the operator is gauge equivalent over the rational function field
to the symmetric square of a second-order operator over that field.

The question's first sentence specifies ℂ(X), with its ordinary X-derivative.
The companion system uses the jet coordinates y, Dy, D²y. Its coefficients are obtained
by dividing by the nonzero leading coefficient, which preserves the equation L(y) = 0.
The associated Picard–Vessiot extension has constants ℂ and is generated as a field
by the entries of an invertible solution matrix of the companion system.
The inclusion of G is read in its action on the solution space, with SO(3, ℂ)
acting in its standard representation and ℂˣ acting by scalar multiplication.
The fundamental matrix can be chosen in the solution basis exhibiting this inclusion.
The requested gauge equivalence uses an invertible change of system coordinates over
ℂ(X). The second-order operator is represented by its monic form. Its symmetric
square is the monic scalar operator on products of pairs of solutions, expressed
using the same companion convention.

At X = 2 and X = 3, exact rational checks compared the symmetric-square operator
against the products of solutions with exponent pairs (0, 1), (0, 2), and
(1/6, 13/6), after dividing each evaluation by the corresponding power of X.
The last pair gives third-order powers with a common nontrivial scalar Galois action.
At the same points, a check of the gauge matrix identity compared D³ to the
operator annihilating X, X², X³ using the change of dependent variable y = X z.

The MathOverflow answer considers only the SO(3, ℂ) case. The general criterion
in van Hoeij and van der Put, Descent for differential modules and skew fields,
§3.1, applies to the full scalar-multiple group via its invariant nondegenerate
quadratic line. https://www.math.fsu.edu/~hoeij/papers/descent/descent.pdf#page=29
-/

namespace OMA.S_mo_268876

open scoped Differential

abbrev Base := RatFunc ℂ

noncomputable def rationalDeriv (f : Base) : Base :=
  let embed := algebraMap (Polynomial ℂ) Base
  (embed f.num.derivative * embed f.denom - embed f.num * embed f.denom.derivative) /
    (embed f.denom)^2

noncomputable def companion (a₂ a₁ a₀ : Base) : Matrix (Fin 3) (Fin 3) Base :=
  !![0, 1, 0; 0, 0, 1; -a₀, -a₁, -a₂]

noncomputable def symmetricSquare (p q : Base) : Matrix (Fin 3) (Fin 3) Base :=
  companion (3 * p) (rationalDeriv p + 2 * p^2 + 4 * q) (2 * rationalDeriv q + 4 * p * q)

def IsPicardVessiot {K : Type*} [Field K] [Algebra Base K] [Differential K]
    (A : Matrix (Fin 3) (Fin 3) Base) (Y : Matrix (Fin 3) (Fin 3) K) : Prop :=
  (∀ a : Base, (algebraMap Base K a)′ = algebraMap Base K (rationalDeriv a)) ∧
  (∀ x : K, x′ = 0 ↔ ∃ c : ℂ, algebraMap Base K (RatFunc.C c) = x) ∧
  Y.det ≠ 0 ∧
  Y.map Differential.deriv = A.map (algebraMap Base K) * Y ∧
  IntermediateField.adjoin Base (Set.range fun ij : Fin 3 × Fin 3 => Y ij.1 ij.2) = ⊤

def GaloisInScalarSpecialOrthogonal {K : Type*} [Field K] [Algebra Base K] [Differential K]
    (Y : Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∀ σ : K ≃ₐ[Base] K, (∀ x : K, σ (x′) = (σ x)′) →
    ∃ (c : ℂˣ) (R : Matrix (Fin 3) (Fin 3) ℂ),
      R.transpose * R = 1 ∧ R.det = 1 ∧
        Y.map σ = Y * (((c : ℂ) • R).map fun z => algebraMap Base K (RatFunc.C z))

def GaugeEquivalent (A B : Matrix (Fin 3) (Fin 3) Base) : Prop :=
  ∃ P : Matrix (Fin 3) (Fin 3) Base, P.det ≠ 0 ∧ P.map rationalDeriv + P * B = A * P

theorem main :
    ∀ {K : Type*} [Field K] [Algebra Base K] [Differential K]
      (a₃ a₂ a₁ a₀ : Base), a₃ ≠ 0 →
      (∃ Y : Matrix (Fin 3) (Fin 3) K,
        IsPicardVessiot (companion (a₂ / a₃) (a₁ / a₃) (a₀ / a₃)) Y ∧
        GaloisInScalarSpecialOrthogonal Y) →
      ∃ p q : Base, GaugeEquivalent (companion (a₂ / a₃) (a₁ / a₃) (a₀ / a₃))
        (symmetricSquare p q) := by
  sorry

end OMA.S_mo_268876
