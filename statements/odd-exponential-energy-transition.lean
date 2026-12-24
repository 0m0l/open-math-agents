import Mathlib

namespace OMA.S_odd_exponential_energy_transition

/-- Labelled points in the closed unit interval, allowing coincidences. -/
abbrev Configuration (k : ℕ) := Fin k → Set.Icc (0 : ℝ) 1

variable {k : ℕ}

/-- The exponential energy, counting each unordered index pair exactly once. -/
noncomputable def energy (q : ℝ) (x : Configuration k) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
    Real.exp (-(|(x i : ℝ) - (x j : ℝ)| ^ q))

/-- Global minimality among all configurations of the same cardinality. -/
def IsMinimizer (q : ℝ) (x : Configuration k) : Prop :=
  ∀ y : Configuration k, energy q x ≤ energy q y

def EndpointsOnly (x : Configuration k) : Prop :=
  ∀ i, (x i : ℝ) = 0 ∨ (x i : ℝ) = 1

/-- The two endpoint multiplicities differ by at most one. -/
def IsBalancedEndpoint (x : Configuration k) : Prop :=
  EndpointsOnly x ∧
    let n₀ := (Finset.univ.filter fun i => (x i : ℝ) = 0).card
    let n₁ := (Finset.univ.filter fun i => (x i : ℝ) = 1).card
    n₀ ≤ n₁ + 1 ∧ n₁ ≤ n₀ + 1

/-- The equation determining the universal transition exponent. -/
def Crossing (q : ℝ) : Prop :=
  2 * Real.exp (-((2 : ℝ) ^ (-q))) = 1 + Real.exp (-1)

/-
Informal mathematical argument, not formalized below.

The left side of the crossing equation is continuous and strictly
increasing in q, with the unique crossing p lying in (1, 2).

Write g(t) = 1 - exp(-t^p). For 0 < s ≤ 1 and 0 ≤ t ≤ 1/2, put
F(t) = g(st) + g(s(1-t)). On the open interval the sign of F'(t)
is the sign of
  L(t) = (p-1) log(t/(1-t)) + s^p ((1-t)^p - t^p).
Since 1 < p < 2, both terms have strictly negative second derivative
on (0, 1/2). Thus L is concave, and L(1/2) = 0. Once L becomes
nonnegative it remains nonnegative up to 1/2. Consequently F attains
its maximum at 0 or 1/2.

By the crossing equation and concavity of z ↦ z^(s^p),
  exp(-(s/2)^p) = ((1 + exp(-1))/2)^(s^p)
                ≥ (1 + exp(-s^p))/2.
Hence F(1/2) ≤ F(0), proving superadditivity of g on [0,1].

For ordered points x ≤ y this yields g(y-x) ≤ g(y)-g(x).
Summing over pairs of sorted points bounds the total gain by
⌊k²/4⌋ g(1), attained by balanced endpoints. For q > p the gain
1 - exp(-t^q) strictly decreases at every distance 0 < t < 1,
so every minimizer must use only endpoints.

For k = 2m+1 and 0 < q < p, placing m points at each endpoint and
one at the midpoint strictly improves on the balanced endpoint
configuration, by the strict reverse of the crossing inequality.
-/

/-- The global endpoint transition for every odd number of points at least three. -/
theorem main :
    ∃ qStar : ℝ, 0 < qStar ∧ Crossing qStar ∧
      (∀ r : ℝ, Crossing r → r = qStar) ∧
      ∀ k : ℕ, 3 ≤ k → Odd k →
        ∀ q : ℝ, 0 < q →
          (∀ x : Configuration k, IsBalancedEndpoint x →
            (IsMinimizer q x ↔ qStar ≤ q)) ∧
          (qStar < q → ∀ x : Configuration k, IsMinimizer q x → EndpointsOnly x) := by
  sorry

end OMA.S_odd_exponential_energy_transition
