import Mathlib

namespace OMA.S_mo_259339

open Set Filter MeasureTheory
open scoped Topology ContDiff

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Phase (d n : ℕ) := (Fin n → Space d) × (Fin n → Space d)

variable {d n : ℕ}

-- Newtonian equations in units with gravitational constant one.
def solution (m : Fin n → ℝ) (I : Set ℝ) (x : ℝ → Phase d n) : Prop :=
  ∀ t ∈ I, Function.Injective (x t).1 ∧ ∀ i,
    HasDerivAt (fun s => (x s).1 i) ((x t).2 i) t ∧
    HasDerivAt (fun s => (x s).2 i)
      (∑ j : Fin n, (m j / ‖(x t).1 j - (x t).1 i‖ ^ 3) • ((x t).1 j - (x t).1 i)) t

def relative (z : Phase d (n + 1)) : Phase d n :=
  (fun i => z.1 i.succ - z.1 0, fun i => z.2 i.succ - z.2 0)

-- An embedded invariant torus carrying an irrational linear flow.
def onTorus (m : Fin (n + 1) → ℝ) (U : Set (Phase d n)) (z : Phase d n) : Prop :=
  ∃ (k : ℕ) (freq : Fin k → ℝ) (f : (Fin k → ℝ) → Phase d n),
    0 < k ∧ LinearIndependent ℚ freq ∧ ContDiff ℝ ∞ f ∧
    (∀ a b, f a = f b ↔ ∀ i, ∃ l : ℤ, a i - b i = l) ∧
    (∀ a, Function.Injective (fderiv ℝ f a)) ∧ z ∈ range f ∧ range f ⊆ U ∧
    ∀ a, ∃ x : ℝ → Phase d (n + 1), solution m univ x ∧
      ∀ t, relative (x t) = f (a + t • freq)

-- Density-one formulation of KAM stability in relative phase space.
def kamStable (m : Fin (n + 1) → ℝ) (S : Set (Phase d n)) : Prop :=
  ∀ U : Set (Phase d n), IsOpen U → S ⊆ U → ∀ z ∈ S,
    Tendsto (fun r : ℝ =>
      volume.real (Metric.ball z r \ {y | onTorus m U y}) /
        volume.real (Metric.ball z r)) (𝓝[>] 0) (𝓝 0)

def maximalSolution (m : Fin n → ℝ) (I : Set ℝ) (x : ℝ → Phase d n) : Prop :=
  I.Nonempty ∧ IsOpen I ∧ IsPreconnected I ∧ solution m I x ∧
  ∀ (J : Set ℝ) (y : ℝ → Phase d n), IsOpen J → IsPreconnected J →
    I ⊆ J → EqOn y x I → solution m J y → J ⊆ I

theorem main :
    ∀ (d n : ℕ) (m : Fin (n + 1) → ℝ), 0 < d → 0 < n → (∀ i, 0 < m i) →
    ∀ (I : Set ℝ) (x : ℝ → Phase d (n + 1)),
      maximalSolution m I x → kamStable m (closure ((relative ∘ x) '' I)) →
      I = univ ∧ ∀ i, ContDiff ℝ ∞ (fun t => (x t).1 i) := by sorry

end OMA.S_mo_259339
