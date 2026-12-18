import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact sparse feasibility and l1 recovery on a Euclidean ball

Source: https://mathoverflow.net/questions/375881

A prescribed support is feasible exactly when the squared norm of the discarded
coordinates of the center is inside the squared radius. Minimizing the l1 norm
on the ball instead uses the soft-thresholded center. For the top coordinates,
the cutoff magnitude gives a second exact feasibility threshold. The criteria diverge
in every dimension at least two: a smooth ball can have exactly one feasible
one-sparse point while its unique l1 minimizer has every coordinate nonzero.
-/

namespace OMA.S_mo_375881

open Finset
open scoped BigOperators

def sqDist {I : Type} [Fintype I] (x y : I → ℝ) : ℝ :=
  ∑ i, (x i-y i)^2

def l1 {I : Type} [Fintype I] (x : I → ℝ) : ℝ := ∑ i, |x i|

noncomputable def soft (t y : ℝ) : ℝ :=
  if t < y then y-t else if y < -t then y+t else 0

def thresholdSq {I : Type} [Fintype I] (y : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (min |y i| t)^2

def discardedSq {I : Type} [Fintype I] [DecidableEq I] (S : Finset I) (y : I → ℝ) : ℝ :=
  ∑ i, if i ∈ S then 0 else (y i)^2

def exampleCenter (n : ℕ) (i : Fin (n+2)) : ℝ :=
  if i=0 then 2 else 1

def exampleSpike (n : ℕ) (i : Fin (n+2)) : ℝ :=
  if i=0 then 2 else 0

theorem main :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (S : Finset I) (y : I → ℝ) (r₂ : ℝ),
      (∃ x : I → ℝ, (∀ i ∉ S, x i=0) ∧ sqDist x y ≤ r₂) ↔ discardedSq S y ≤ r₂) ∧
    (∀ (I : Type) [Fintype I] (y : I → ℝ) (t : ℝ), 0 ≤ t →
      let z : I → ℝ := fun i => soft t (y i)
      sqDist z y = thresholdSq y t ∧ (∀ i, z i=0 ↔ |y i|≤t) ∧
      (∀ x : I → ℝ, sqDist z y+2*t*l1 z+sqDist x z ≤ sqDist x y+2*t*l1 x)) ∧
    (∀ (I : Type) [Fintype I] (y : I → ℝ) (r₂ : ℝ), 0 < r₂ → r₂ < sqDist 0 y →
      ∃! t : ℝ, 0 ≤ t ∧ thresholdSq y t = r₂) ∧
    (∀ (I : Type) [Fintype I] (y : I → ℝ) (t r₂ : ℝ), 0 ≤ t → thresholdSq y t = r₂ →
      let z : I → ℝ := fun i => soft t (y i)
      sqDist z y ≤ r₂ ∧ ∀ x : I → ℝ, sqDist x y ≤ r₂ → x ≠ z → l1 z < l1 x) ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I] (S : Finset I) (y : I → ℝ) (t k : ℝ),
      0 ≤ t → (∀ i ∈ S, k ≤ |y i|) → (∀ i ∉ S, |y i| ≤ k) →
      (∃ j ∉ S, |y j|=k) →
      ((∀ i ∉ S, soft t (y i)=0) ↔ (S.card:ℝ)*k^2+discardedSq S y ≤ thresholdSq y t)) ∧
    (∀ n : ℕ,
      let y := exampleCenter n
      let r₂ := (n:ℝ)+1
      let t := Real.sqrt (((n:ℝ)+1)/((n:ℝ)+2))
      let z : Fin (n+2) → ℝ := fun i => soft t (y i)
      sqDist (exampleSpike n) y ≤ r₂ ∧
      (∀ x : Fin (n+2) → ℝ, sqDist x y ≤ r₂ →
        (∃ i : Fin (n+2), ∀ j, j ≠ i → x j=0) → x=exampleSpike n) ∧
      sqDist z y ≤ r₂ ∧ (∀ i, 0 < z i) ∧
      (∀ x : Fin (n+2) → ℝ, sqDist x y ≤ r₂ → x ≠ z → l1 z < l1 x)) := by
  sorry

end OMA.S_mo_375881
