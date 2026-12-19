import Mathlib

/-!
# Quantitative comparison of interior NTA conditions

Source: https://mathoverflow.net/questions/500004

As usual the chain length is bounded above by `M * k`, with `k` a positive
integer. On a bounded domain the comparison uses a bound for the diameter
relative to the corkscrew scale, as well as one value of the Harnack length
profile. The reverse implication holds at the prescribed scale with a
corkscrew constant depending on its ratio to the depth of an interior
reference point. The depth parameter is unnecessary when the domain has two
points separated by more than half the prescribed scale.

For an interior point of an open Euclidean domain, distance to the complement
equals distance to the boundary: a segment from the point to any exterior
point first meets the boundary. For an interior ball of radius `r` and center
`c`, the triangle inequality bounds the distance from the ball to the boundary
below by the depth of `c` minus `r`. Approaching the sphere along segments
toward boundary points with distances tending to the depth gives equality.

The long rectangles have a common local corkscrew constant and a common Harnack
length profile, but they do not have a common global strengthened constant.
Conversely, the open square satisfies the strengthened condition with one fixed
constant, but its corkscrew constant must grow at least linearly in the scale.
On domains of unbounded diameter the global equivalence uses corkscrews at
all scales. The infinite strip shows why a single finite corkscrew scale is
not enough for that global conclusion.
-/

namespace OMA.S_mo_500004

open Set Metric

noncomputable def depth {E : Type*} [MetricSpace E] (U : Set E) (x : E) : ℝ :=
  infDist x Uᶜ

def Corkscrew {E : Type*} [MetricSpace E] (U : Set E) (M r₀ : ℝ) : Prop :=
  ∀ q ∈ frontier U, ∀ r, 0 < r → r < r₀ →
    ∃ a ∈ U, r / M < depth U a ∧ dist a q < r

def NTBall {E : Type*} [MetricSpace E] (U : Set E) (M : ℝ) (c : E) (r : ℝ) : Prop :=
  0 < r ∧ ball c r ⊆ U ∧ r / M < depth U c - r ∧ depth U c - r < r * M

/-- Consecutive steps share a point belonging to both of their open balls. -/
inductive BallWalk {E : Type*} [MetricSpace E] (P : E → ℝ → Prop) :
    ℕ → E → E → Prop
  | nil (x) : BallWalk P 0 x x
  | cons {n x y z} (c : E) (r : ℝ) :
      P c r → x ∈ ball c r → y ∈ ball c r →
      BallWalk P n y z → BallWalk P (n + 1) x z

def HarnackAt {E : Type*} [MetricSpace E] (U : Set E) (M C : ℝ) (N : ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ ε, 0 < ε → ε < depth U x → ε < depth U y →
    dist x y < C * ε →
    ∃ n, 0 < n ∧ n ≤ N ∧ BallWalk (NTBall U M) n x y

def Star {E : Type*} [MetricSpace E] (U : Set E) (M : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ ε, 0 < ε → ε < depth U x → ε < depth U y →
    ∀ k : ℕ, 0 < k → dist x y < (2 : ℝ)^k * ε →
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ M * k ∧
      BallWalk (fun c r => NTBall U M c r ∧
        min (infDist x (ball c r)) (infDist y (ball c r)) < M * r) n x y

/-- Positive `L` gives a rectangle of horizontal half-length `L`; `L = 0`
gives the infinite strip. The complex plane has its Euclidean metric. -/
def strip (L : ℝ) : Set ℂ :=
  {z | |z.im| < 1 ∧ (L = 0 ∨ |z.re| < L)}

noncomputable def chainBudget (C : ℝ) : ℕ := ⌈2 * C⌉₊ + 1

theorem main :
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (U : Set E) (M r₀ D : ℝ) (N : ℕ),
      IsOpen U → 1 < M → 0 < r₀ → 2 ≤ D → Uᶜ.Nonempty →
      (∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D * (r₀ / 2)) →
      Corkscrew U M r₀ → HarnackAt U M ((D + 10) * M) N →
      Star U (max (3 * (N : ℝ)) (((M + 4)^2)^(N + 2)))) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (U : Set E) (M r₀ : ℝ) (p : E),
      IsOpen U → Uᶜ.Nonempty → p ∈ U → 1 < M → 0 < r₀ →
      Star U M →
      Corkscrew U (max (16 * M * (M + 2)) (r₀ / depth U p)) r₀ ∧
      ((∃ x ∈ U, ∃ y ∈ U, r₀ / 2 < dist x y) →
        Corkscrew U (16 * M * (M + 2)) r₀) ∧
      (∀ C : ℝ, ∃ N, HarnackAt U M C N)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E),
      IsOpen U → Uᶜ.Nonempty →
      (∀ t : ℝ, ∃ x ∈ U, ∃ y ∈ U, t < dist x y) →
      ((∃ M : ℝ, 1 < M ∧ (∀ R > 0, Corkscrew U M R) ∧
        (∀ C : ℝ, ∃ N, HarnackAt U M C N)) ↔
        ∃ K : ℝ, 1 < K ∧ Star U K)) ∧
    (IsOpen (strip 1) ∧ IsConnected (strip 1) ∧
      (∃ K : ℝ, 1 < K ∧ Star (strip 1) K) ∧
      ∀ K r₀ : ℝ, 0 < K → K < r₀ → ¬ Corkscrew (strip 1) K r₀) ∧
    (∀ K : ℝ, 1 ≤ K → ∃ L : ℝ, 1 ≤ L ∧
      IsOpen (strip L) ∧ IsConnected (strip L) ∧ Corkscrew (strip L) 4 1 ∧
      (∀ C : ℝ, HarnackAt (strip L) 4 C (chainBudget C)) ∧ ¬ Star (strip L) K) ∧
    (IsOpen (strip 0) ∧ IsConnected (strip 0) ∧ Corkscrew (strip 0) 4 1 ∧
      (∀ C : ℝ, HarnackAt (strip 0) 4 C (chainBudget C)) ∧
      ∀ K : ℝ, 1 ≤ K → ¬ Star (strip 0) K) := by
  sorry

end OMA.S_mo_500004
