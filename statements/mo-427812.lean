import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Poincaré series of deloopings of finite complexes

MathOverflow 427812 asks: if a topological space `X` has loop space `ΩX` homotopy equivalent to a
finite CW-complex, must its rational Poincaré series `P_X(t) = ∑_{j=0}^∞ dim_ℚ H_j(X; ℚ) t^j` be
a rational function?

The answer is **yes**:
- When `ΩX` is connected, `ΩX` is a finite loop space so by Hopf's theorem `H*(ΩX; ℚ)` is a finite
  exterior algebra on odd-degree generators, and hence `H*(X; ℚ)` is a free weighted polynomial
  algebra `ℚ[y_1, …, y_r]` on finitely many generators of positive even degrees `w_1, …, w_r`.
  Its Poincaré series satisfies `(∏_i (1 - t^{w_i})) · P_X(t) = 1`, hence is rational.
- In general, since `ΩX` is a finite CW-complex, `G = π_0(ΩX) = π_1(X)` is a finite group acting
  by graded automorphisms on the rational cohomology `H*(X̃; ℚ) ≅ ℚ[y_1, …, y_r]` of the universal
  cover `X̃`, and `H*(X; ℚ) ≅ H*(X̃; ℚ)^G` is the invariant subring. By Reynolds averaging and
  diagonalizing each finite-order element over `ℂ`, `(∏_i (1 - t^{|G| w_i})) · P_{X}(t)` is a
  polynomial over `ℚ`, so `P_X(t)` is always a rational function.
-/

namespace OMA.S_mo_427812

/-- The Poincaré series `∑_{n=0}^∞ dim_ℚ(𝒜_n) X^n` of a `ℕ`-graded `ℚ`-vector space. -/
noncomputable def poincareSeries {V : Type*} [AddCommGroup V] [Module ℚ V]
    (𝒜 : ℕ → Submodule ℚ V) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (Module.finrank ℚ (𝒜 n) : ℚ)

/-- A formal power series `S ∈ ℚ⟦X⟧` is rational if `Q · S = P` for polynomials `P, Q ∈ ℚ[X]`
with `Q ≠ 0`. -/
def IsRationalSeries (S : PowerSeries ℚ) : Prop :=
  ∃ (P Q : Polynomial ℚ), Q ≠ 0 ∧ (Q : PowerSeries ℚ) * S = (P : PowerSeries ℚ)

/-- The `ℚ`-algebra endomorphism of `ℚ[X_1, …, X_r]` induced by a linear automorphism of the
generating space `Fin r → ℚ`. -/
noncomputable def linearPolyAction {r : ℕ} (g : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)) :
    MvPolynomial (Fin r) ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ :=
  MvPolynomial.aeval fun i => ∑ j : Fin r, (g (Pi.single i 1) j) • MvPolynomial.X j

/-- The degree-`n` invariant subspace `H^n(X̃; ℚ)^G` of a weighted polynomial algebra
`ℚ[y_1, …, y_r]` under a finite group action `ρ`. -/
noncomputable def invariantHomog {r : ℕ} (w : Fin r → ℕ) {G : Type*} [Group G]
    (ρ : G →* ((Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ))) (n : ℕ) :
    Submodule ℚ (MvPolynomial (Fin r) ℚ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℚ w n ⊓
    ⨅ g : G, LinearMap.ker ((linearPolyAction (ρ g)).toLinearMap - LinearMap.id)

/-- Main theorem resolving MathOverflow 427812:
1. For any weighted polynomial algebra `ℚ[y_1, …, y_r]` with positive generator degrees `w_i > 0`,
   its Poincaré series satisfies `(∏_i (1 - X^{w_i})) · P(X) = 1` and is therefore rational.
2. For any finite group `G` acting by weight-preserving linear automorphisms on the generators of
   `ℚ[y_1, …, y_r]` (`w_i > 0`), the Poincaré series of the invariant graded subalgebra
   `ℚ[y_1, …, y_r]^G` is a rational function. -/
theorem main :
    (∀ (r : ℕ) (w : Fin r → ℕ), (∀ i : Fin r, 0 < w i) →
      ((∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ w i) : Polynomial ℚ) : PowerSeries ℚ) *
          poincareSeries (MvPolynomial.weightedHomogeneousSubmodule ℚ w) = 1 ∧
      IsRationalSeries (poincareSeries (MvPolynomial.weightedHomogeneousSubmodule ℚ w))) ∧
    (∀ (r : ℕ) (w : Fin r → ℕ), (∀ i : Fin r, 0 < w i) →
      ∀ (G : Type*) [Group G] [Fintype G]
        (ρ : G →* ((Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ))),
        (∀ (g : G) (i j : Fin r), w j ≠ w i → ρ g (Pi.single i 1) j = 0) →
        IsRationalSeries (poincareSeries (invariantHomog w ρ))) := by
  sorry

end OMA.S_mo_427812
