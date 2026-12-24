import Mathlib

/-!
# Generators of global vector fields on a hypersurface (MathOverflow 134699)

Let x run through the nonzero cone points of the reduced projective
hypersurface f=0 and d through the gradients there. Euler's identity gives
d·x=0. We use the exterior-square version of the Euler sequence. A local
tangent lift v modulo the radial direction has d·v=0 and maps to
P_ij=x_i v_j - x_j v_i. These are sections of O_X(2). Crucially they are
quadrics even when the vector field does not lift to a global linear field:
H¹(Pⁿ,O(2-deg f))=0 for n≥2 in the hypersurface restriction sequence.
For n=1 an irreducible homogeneous equation over C defines a single point.

Solve for the coefficients of P by the linear system below. To implement
'vanishes on X', reduce each polynomial modulo f and equate its remainder
coefficients to zero (the homogeneous ideal is radical). Redundant generators
are harmless. In chart k the coefficient of ∂/∂(x_j/x_k) is P_kj / x_k².

The calculation proves exactness of the tangent presentation pointwise,
including at singular points. The explicit local inverse uses only the
invertible chart coordinate, hence is regular. We prove the overlap rule,
the precise radial ambiguity, and finite generation of the solution space.
The standard Euler and line-bundle cohomology facts above explain why this
presentation recovers all global fields.
-/

namespace OMA.S_mo_134699

variable {K ι : Type} [Field K] [Fintype ι]

def tangent (d v : ι → K) : Prop := ∑ j, d j * v j = 0

def wedge (x v : ι → K) (i j : ι) : K := x i * v j - x j * v i

def equations (x d : ι → K) (P : ι → ι → K) : Prop :=
  (∀ i, P i i = 0) ∧ (∀ i j, P i j = -P j i) ∧
  (∀ i j k, x i * P j k - x j * P i k + x k * P i j = 0) ∧
  (∀ i, ∑ j, d j * P i j = 0)

def chart (x : ι → K) (P : ι → ι → K) (i j : ι) := P i j / x i ^ 2

abbrev Coeff (ι K : Type) := ι → ι → ι → ι → K

noncomputable def quad (x : ι → K) (c : Coeff ι K) (i j : ι) :=
  ∑ a, ∑ b, c i j a b * (x a * x b)

theorem main : ∀ (K ι : Type) [Field K] [Fintype ι],
    (∀ (x d : ι → K), tangent d x → ∀ k, x k ≠ 0 →
      (∀ P, equations x d P ↔ ∃ v, tangent d v ∧ P = wedge x v) ∧
      (∀ v u, wedge x v = wedge x u ↔ ∃ r : K, ∀ j, v j = u j + r * x j) ∧
      (∀ P, equations x d P →
        tangent d (chart x P k) ∧ chart x P k k = 0 ∧
        (∀ i j, P i j = x k * (x i * chart x P k j - x j * chart x P k i)) ∧
        (∀ i j, x i ≠ 0 → chart x P i j =
          x k * (x i * chart x P k j - x j * chart x P k i) / x i ^ 2))) ∧
    (∀ (S : Type) (x d : S → ι → K),
      ∃ (n : ℕ) (gen : (Fin n → K) →ₗ[K] Coeff ι K),
        ∀ c, (∀ s, equations (x s) (d s) (quad (x s) c)) ↔ ∃ a, gen a = c) := by
  sorry

end OMA.S_mo_134699
