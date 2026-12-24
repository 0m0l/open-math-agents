import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Pathwise exhaustion for the one-dimensional stochastic cubic heat equation
Source: https://mathoverflow.net/questions/455357

On any finite time strip subtract Z, the stochastic convolution plus
the free heat evolution of the initial datum (e.g. zero or bounded
continuous initial data). In one space dimension this is a continuous,
locally Hölder field at positive times with almost surely at most
quadratic growth on the strip. One can use Gaussian increment bounds
on unit boxes and Borel–Cantelli. The remainder solves
  (∂t − ∂xx)u = −(u+Z)³,  u(0)=0.
We prove the pathwise global construction given the following local
PDE and noise facts. No spatial stationarity of the solution is assumed.

X is the strip. Q n cuts it at |x| ≤ n+1 and edge n consists of
the bottom and sides. P n u means a local solution on this cylinder
with zero initial value but no specified side values. Use the classical
bounded-cylinder solutions with zero sides as approximants. There is
no finite-time obstruction there by comparison with ±sup |Z| on
that cylinder. The local input for passage to the limit follows from
interior parabolic estimates on each larger cylinder (including the
flat initial face, with zero data): locally bounded solutions are
locally precompact, and pointwise convergence identifies the limit.
The two maximum tests below are just differentiation at a positive
maximum after subtracting a strict supersolution.

Take W = C exp(3t)(1+x²) dominating |Z|, V = exp(13t)(1+x²)².
Both have strictly positive heat operator. For differences, εV
dominates any fixed multiple of W on distant sides and the difference
is zero at the bottom. We encode this geometric edge estimate for
solutions with the W bound. We derive that bound for the approximants,
prove they are Cauchy, and prove uniqueness of the global remainder
in this growth class. Increasing C compares any two quadratically
bounded solutions. Hence the finite strips glue.
-/

open Filter Set
open scoped Topology
namespace OMA.S_mo_455357

theorem main : ∀ {X : Type} (Q : ℕ → Set X) (P : ℕ → (X → ℝ) → Prop)
    (u : ℕ → X → ℝ) (Z W V : X → ℝ),
    Monotone Q → (∀ x, ∃ n, x ∈ Q n) →
    (∀ n m, n ≤ m → ∀ f, P m f → P n f) →
    (∀ n, P n (u n)) → (∀ x, |Z x| ≤ W x ∧ 0 < V x) →
    (∀ n (s : ℝ), s = 1 ∨ s = -1 →
      (∃ x ∈ Q n, W x < s * u n x) →
      ∃ p ∈ Q n, W p < s * u n p ∧ 0 < -s * (u n p + Z p)^3) →
    (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ f g, P n f → P n g →
      (∀ x ∈ Q n, |f x| ≤ W x) → (∀ x ∈ Q n, |g x| ≤ W x) →
      (∃ x ∈ Q n, ε * V x < f x - g x) →
      ∃ p ∈ Q n, ε * V p < f p - g p ∧ 0 < (g p + Z p)^3 - (f p + Z p)^3) →
    (∀ f, (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) →
      (∀ n x, x ∈ Q n → |u n x| ≤ W x) → ∀ n, P n f) →
    (∀ n x, x ∈ Q n → |u n x| ≤ W x) ∧
    ∃ f, (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) ∧
      (∀ n, P n f) ∧ (∀ x, |f x| ≤ W x) ∧
      ∀ g, (∀ n, P n g) → (∀ x, |g x| ≤ W x) → g = f := by
  sorry

end OMA.S_mo_455357
