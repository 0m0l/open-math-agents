import Mathlib

/-!
# Very weak solutions with a second derivative on the right-hand side

Source: https://mathoverflow.net/questions/471534 (Tian LAN, 2024-05-18; CC BY-SA).
Credit: @Toolbloxindex

For bounded, uniformly elliptic coefficient entries in $W^{1,n}$ on the unit ball, the claim is existence of a very weak solution. “But for $f\in L^p(B^1)$, $\frac n{n-1}<p<\infty$, is it always possible to find a "very weak" solution $u\in L^p_{loc}(B^1)$ of the equation $\partial_i(a^{ij}\partial_j u)=\partial_k \partial_l f$ in the distributional sense (i.e. $$\int_{B^1} u\,\partial_j(a^{ij}\partial_i \phi)=\int_{B^1}f\, \partial_k\partial_l\phi,$$ for any $\phi\in C_c^\infty(B^1)$)?”

Conventions: The dimension $n$ is a natural number at least two, the range in which the stated lower bound $n/(n-1)$ is finite. For $n=1$ the conjugate exponent is infinite and admits no finite $p$. The domain is the open Euclidean unit ball centered at zero in `EuclideanSpace ℝ (Fin n)`, with Lebesgue measure. The coefficient matrix is a general real matrix. Upper and lower matrix indices denote the same entries in the Euclidean coordinates. The indices $i,j$ are summed, whereas $k,l$ are arbitrary fixed coordinate indices and may coincide. The exponent $p$ is finite and real, and `MemLp` uses its nonnegative extended real image. Membership in $W^{1,n}$ requires an $L^n$ entry and $L^n$ weak coordinate derivatives defined by integration against Mathlib's smooth real `TestFunction`s supported compactly in the ball. Local $L^p$ membership means `MemLp` for Lebesgue measure restricted to each compact subset of the ball. The integral on the left uses the product rule for the adjoint expression and representatives of the weak derivatives.

Not stated here: The background Dirichlet existence, uniqueness and estimate for a first derivative on the right-hand side, and the background implication from $W^{1,n}$ to VMO.
-/

namespace OMA.S_mo_471534

open MeasureTheory
open scoped BigOperators ENNReal

/-- The ambient Euclidean space with its standard coordinate basis. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The open unit ball centered at the origin. -/
def unitBall (n : ℕ) : TopologicalSpace.Opens (Space n) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The classical derivative of a smooth function in a coordinate direction. -/
noncomputable def coordinateDerivative {n : ℕ} (j : Fin n) (φ : Space n → ℝ) (x : Space n) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

/-- The $L^n$ weak coordinate derivatives of a coefficient entry on the ball. -/
def IsSobolevGradient {n : ℕ} (v : Space n → ℝ) (g : Fin n → Space n → ℝ) : Prop :=
  ∀ j, MemLp (g j) (n : ℝ≥0∞) (volume.restrict (unitBall n)) ∧
    ∀ φ : TestFunction (unitBall n) ℝ ⊤,
      (∫ x in (unitBall n : Set (Space n)), g j x * φ x) =
        -(∫ x in (unitBall n : Set (Space n)), v x * coordinateDerivative j φ x)

/-- Boundedness and $W^{1,n}$ membership for each coefficient entry. -/
def IsBoundedSobolev {n : ℕ} (a : Fin n → Fin n → Space n → ℝ) : Prop :=
  ∀ i j, MemLp (a i j) ⊤ (volume.restrict (unitBall n)) ∧
    MemLp (a i j) (n : ℝ≥0∞) (volume.restrict (unitBall n)) ∧
    ∃ g, IsSobolevGradient (a i j) g

/-- A common positive lower bound and finite upper bound for the quadratic forms. -/
def UniformlyElliptic {n : ℕ} (a : Fin n → Fin n → Space n → ℝ) : Prop :=
  ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧
    ∀ᵐ x ∂(volume.restrict (unitBall n)), ∀ ξ : Space n,
      let q := ∑ i, ∑ j, a i j x * ξ i * ξ j
      lower * ‖ξ‖ ^ 2 ≤ q ∧ q ≤ upper * ‖ξ‖ ^ 2

/-- Local $L^p$ membership on the ball, tested on all compact subsets. -/
def LocallyLp {n : ℕ} (p : ℝ) (u : Space n → ℝ) : Prop :=
  ∀ K : Set (Space n), (IsCompact K → (K ⊆ (unitBall n : Set (Space n)) →
    MemLp u (ENNReal.ofReal p) (volume.restrict K)))

/-- The adjoint expression on a test function, expanded by the weak product rule. -/
noncomputable def adjoint {n : ℕ} (a : Fin n → Fin n → Space n → ℝ)
    (ha : IsBoundedSobolev a) (φ : TestFunction (unitBall n) ℝ ⊤) (x : Space n) : ℝ :=
  ∑ i, ∑ j,
    (Classical.choose (ha i j).2.2 j x * coordinateDerivative i φ x +
      a i j x * coordinateDerivative j (coordinateDerivative i φ) x)

theorem main :
    ∀ n : ℕ, (2 ≤ n →
      ∀ (a : Fin n → Fin n → Space n → ℝ) (ha : IsBoundedSobolev a),
        (UniformlyElliptic a →
          ∀ (k l : Fin n) (p : ℝ), ((n : ℝ) / ((n : ℝ) - 1) < p →
            ∀ f : Space n → ℝ,
              (MemLp f (ENNReal.ofReal p) (volume.restrict (unitBall n)) →
                ∃ u : Space n → ℝ, LocallyLp p u ∧
                  ∀ φ : TestFunction (unitBall n) ℝ ⊤,
                    (∫ x in (unitBall n : Set (Space n)), u x * adjoint a ha φ x) =
                    (∫ x in (unitBall n : Set (Space n)), f x * coordinateDerivative k (coordinateDerivative l φ) x))))) := by
  sorry

end OMA.S_mo_471534
