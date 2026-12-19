import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Optimal common and separate binary sensor operating points

Source: https://mathoverflow.net/questions/293294

The convex tradeoff curve is the graph of the false-negative probability as a function of
the false-positive probability, as in the source diagram. The two hypotheses have equal prior
probabilities and the sensors are independent conditional on each hypothesis. The optimal
Bayes error sums the smaller joint mass for every observation, covering both tie conventions.
For each threshold, the theorem characterizes whether the worst-case gap reaches it. This
also determines the supremum if the maximum over admissible curves is not attained.
-/

namespace OMA.S_mo_293294
open Finset
noncomputable section

/-- A false-positive probability and the probability of a Boolean observation. -/
def bern (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

def mass {n : ℕ} (p : Fin n → ℝ) (u : Fin n → Bool) : ℝ := ∏ i, bern (p i) (u i)

/-- Equal-prior optimal testing error for the n conditionally independent sensors. -/
def risk {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  (∑ u : Fin n → Bool, min (mass p u) (mass (fun i => 1 - q i) u)) / 2

abbrev Rate := Set.Icc (0:ℝ) 1

/-- A convex graph in the unit square through the three points specified in the question. -/
def Curve (θ : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < θ ∧ θ < 1/2 ∧ ContinuousOn f (Set.Icc 0 1) ∧ ConvexOn ℝ (Set.Icc 0 1) f ∧
  f 0 = 1 ∧ f θ = θ ∧ f 1 = 0 ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x ∧ f x ≤ 1

def envelope (L : Finset (ℝ × ℝ)) (x : ℝ) : ℝ := by
  classical exact (insert (0,0) L).sup' (by simp) (fun l => l.1*x + l.2)

def commonError (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  sInf (Set.range fun x : Rate => risk (fun _ : Fin n => (x:ℝ)) (fun _ => f x))

def separateError (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  sInf (Set.range fun x : Fin n → Rate => risk (fun i => (x i:ℝ)) (fun i => f (x i)))

def gain (n : ℕ) (f : ℝ → ℝ) := commonError n f - separateError n f

end
end OMA.S_mo_293294

namespace OMA.S_mo_293294
/-- The bounded finite set supplies slopes and intercepts; the only interval universally
    quantified in the comparison is the common false-positive rate. -/
def finiteTest (n : ℕ) (t : ℝ) : Prop :=
  ∃ (θ : ℝ) (L : Finset (ℝ×ℝ)) (x : Fin n → Rate),
    0 < θ ∧ θ < 1/2 ∧ L.card ≤ n+2 ∧
    envelope L 0 = 1 ∧ envelope L θ = θ ∧ envelope L 1 = 0 ∧
    ∀ z : Rate, t + risk (fun i => (x i:ℝ)) (fun i => envelope L (x i)) ≤
      risk (fun _ : Fin n => (z:ℝ)) (fun _ => envelope L z)
end OMA.S_mo_293294

namespace OMA.S_mo_293294

/-- The gap threshold is achievable exactly when a finite-dimensional real test holds.
At most n+2 affine functions are needed for n sensors. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ,
    (∃ (θ : ℝ) (f : ℝ → ℝ), Curve θ f ∧ t ≤ gain n f) ↔ finiteTest n t := by
  sorry

end OMA.S_mo_293294
