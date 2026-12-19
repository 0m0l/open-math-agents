import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Int.Cast.Basic

/-!
# Ruin of a jump-only compound Poisson reserve

MathOverflow question https://mathoverflow.net/questions/279167

Write S_k = X_1 + ... + X_k. For positive arrival rate the Poisson counter
visits every nonnegative integer almost surely, so ultimate ruin of the reserve
a + S_{N(t)} is exactly the event that some a + S_k is strictly negative.
In particular the arrival rate does not enter this probability. For the
classical reserve with positive drift c between claims, the minimum before
the next claim is at the preceding claim time. Its ultimate ruin is governed
by the increment law cT_i - B_i at the claims, regardless of the dependence
between those increments and the counter. This identifies a special increment
law. An arbitrary X_i can be treated directly by the same random-walk method.

For iid increments, let gamma > 0 solve E exp(-gamma X)=1. Tilt the increment
law by the factor exp(-gamma X) and denote the new law by Q. If the first
strictly negative reserve is at time tau and the deficit is D_a, the original
path weight at that time is the tilted path weight times
exp(-gamma a) exp(-gamma D_a). Summing over finite first-passage times gives

    psi(a) = exp(-gamma a) E_Q[exp(-gamma D_a); tau < infinity].

Under Q the walk has negative drift when the exponential moment is finite
around gamma. The nonlattice Cramér–Lundberg constant is obtained from the
strict descending ladder heights of the negatively drifting walk. If the
first ladder height H has positive finite mean and a nonarithmetic law, the
renewal theorem gives the limiting deficit tail through the equilibrium
residual life of its ladder height renewal process. It follows that

    psi(a) ~ C exp(-gamma a),
    C = (1 - E_Q exp(-gamma H)) / (gamma E_Q H).

The question's survival probability is 1 - psi(a). For the exponential
tilt and renewal step see Blanchet and Glynn, Annals of Applied Probability
(2006), Sections 1–2, https://doi.org/10.1214/105051606000000042.
Positive mean alone allows slower decay. For instance, let X be 4 with
probability 1/2 and minus a Pareto variable Y with probability 1/2, where
P(Y>a)=(1+a)^(-2) for a≥0. The mean of X is 3/2, and the first jump already
forces psi(a) ≥ (1+a)^(-2)/2.

The Lean theorem gives the exact finite-support version. The recursive
stopped reward conditions on the next iid increment and stops at the first
negative reserve. Its value at reward one is the finite-horizon ruin
probability, and its supremum is the ultimate probability. The code checks
the exact tilted reward formula at finite and infinite horizons, existence
and uniqueness of the root for positive mean and an active negative
increment, and an exponential bound on survival under the tilted law using
E_Q exp(gamma X/2)<1. If each loss is at most B, the deficit lies in (0,B],
giving the two-sided bound exp(-gamma(a+B)) ≤ psi(a) ≤ exp(-gamma a) and the
exact logarithmic rate. For integer increments with losses of at most one
and integer starting reserve, the deficit is always one and the ultimate
ruin probability is exactly exp(-gamma(a+1)). The nonlattice prefactor
uses the classical renewal theorem described above.
-/

namespace OMA.S_mo_279167

noncomputable section

open Filter Set
open scoped BigOperators Topology

section

variable {A : Type*} [Fintype A]

def stoppedReward (p x : A → ℝ) (H : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, a => if a < 0 then H (-a) else 0
  | n + 1, a => if a < 0 then H (-a) else ∑ i : A, p i * stoppedReward p x H n (a + x i)

def tiltedWeight (p x : A → ℝ) (γ : ℝ) (i : A) : ℝ :=
  p i * Real.exp (-γ * x i)

def ruinBy (p x : A → ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  stoppedReward p x (fun _ => 1) n a

def ruinProbability (p x : A → ℝ) (a : ℝ) : ℝ :=
  ⨆ n : ℕ, ruinBy p x n a

def exponentialMoment (p x : A → ℝ) (θ : ℝ) : ℝ :=
  ∑ i : A, p i * Real.exp (θ * x i)

end

theorem main :
    (∀ (T : Type*) (N : T → ℕ), Function.Surjective N → ∀ reserve : ℕ → ℝ,
      (∃ t : T, reserve (N t) < 0) ↔ ∃ k : ℕ, reserve k < 0) ∧
    (∀ (A : Type*) [Fintype A] (p x : A → ℝ), (∀ i, 0 ≤ p i) →
      (∑ i, p i = 1) → 0 < ∑ i, p i * x i → (∃ i, 0 < p i ∧ x i < 0) →
      ∃! γ : ℝ, 0 < γ ∧ ∑ i, tiltedWeight p x γ i = 1) ∧
    (∀ (A : Type*) [Fintype A] (p x : A → ℝ) (γ : ℝ) (H : ℝ → ℝ) (n : ℕ) (a : ℝ),
      stoppedReward p x H n a =
        Real.exp (-γ * a) *
          stoppedReward (tiltedWeight p x γ) x (fun d => Real.exp (-γ * d) * H d) n a) ∧
    (∀ (A : Type*) [Fintype A] (p x : A → ℝ), (∀ i, 0 ≤ p i) →
      (∑ i, p i = 1) → ∀ γ : ℝ, 0 < γ → (∑ i, tiltedWeight p x γ i = 1) →
      (∃ i, 0 < p i ∧ x i ≠ 0) →
      exponentialMoment (tiltedWeight p x γ) x (γ / 2) < 1 ∧
        ∀ (n : ℕ) (a : ℝ),
          1 - ruinBy (tiltedWeight p x γ) x n a ≤
            Real.exp ((γ / 2) * a) * exponentialMoment (tiltedWeight p x γ) x (γ / 2) ^ n) ∧
    (∀ (A : Type*) [Fintype A] (p x : A → ℝ), (∀ i, 0 ≤ p i) →
      ∀ γ : ℝ, 0 ≤ γ → (∑ i, tiltedWeight p x γ i = 1) →
      ∀ B : ℝ, 0 ≤ B → (∀ i, -B ≤ x i) → ∀ a : ℝ, 0 ≤ a →
      ruinProbability p x a =
        Real.exp (-γ * a) *
          (⨆ n : ℕ, stoppedReward (tiltedWeight p x γ) x (fun d => Real.exp (-γ * d)) n a)) ∧
    (∀ (A : Type*) [Fintype A] (p x : A → ℝ), (∀ i, 0 ≤ p i) →
      (∑ i, p i = 1) → ∀ γ : ℝ, 0 < γ → (∑ i, tiltedWeight p x γ i = 1) →
      (∃ i, 0 < p i ∧ x i ≠ 0) → ∀ B : ℝ, 0 ≤ B → (∀ i, -B ≤ x i) →
      (∀ a : ℝ, 0 ≤ a →
        Real.exp (-γ * (a + B)) ≤ ruinProbability p x a ∧
          ruinProbability p x a ≤ Real.exp (-γ * a)) ∧
      Tendsto (fun a : ℝ => Real.log (ruinProbability p x a) / a) atTop (𝓝 (-γ))) ∧
    (∀ (A : Type*) [Fintype A] (p : A → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      ∀ x : A → ℤ, (∀ i, -1 ≤ x i) → ∀ γ : ℝ, 0 < γ →
      (∑ i, tiltedWeight p (fun j => (x j : ℝ)) γ i = 1) →
      (∃ i, 0 < p i ∧ x i ≠ 0) → ∀ a : ℤ, 0 ≤ a →
      ruinProbability p (fun i => (x i : ℝ)) (a : ℝ) = Real.exp (-γ * ((a : ℝ) + 1))) := by
  sorry

end

end OMA.S_mo_279167
