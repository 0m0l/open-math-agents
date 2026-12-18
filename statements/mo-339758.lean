import Mathlib

/-!
# Optimal covering of subsegments by a given family of disks

Source: https://mathoverflow.net/questions/339758 .
The selected disks must cover precisely the same portions of each input line
segment as the complete family. The endpoints of the disk intersections and a
sample from every open gap give a finite set-cover instance. Isolated tangencies,
uncovered portions, and point segments are allowed.
-/
namespace OMA.S_mo_339758
open Set
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def hit (a b center : Plane) (r t : ℝ) : Prop :=
  t ∈ Icc 0 1 ∧ AffineMap.lineMap a b t ∈ Metric.closedBall center r

def preserves {k m : ℕ} (a b : Fin k → Plane) (center : Fin m → Plane) (r : Fin m → ℝ)
    (chosen : Finset (Fin m)) : Prop :=
  ∀ i t, (∃ j, hit (a i) (b i) (center j) (r j) t) →
    ∃ j ∈ chosen, hit (a i) (b i) (center j) (r j) t

def passes {k m : ℕ} (a b : Fin k → Plane) (center : Fin m → Plane) (r : Fin m → ℝ)
    (sample : Fin k → Finset ℝ) (chosen : Finset (Fin m)) : Prop :=
  ∀ i, ∀ t ∈ sample i, (∃ j, hit (a i) (b i) (center j) (r j) t) →
    ∃ j ∈ chosen, hit (a i) (b i) (center j) (r j) t

theorem main : ∀ (k m : ℕ) (a b : Fin k → Plane) (center : Fin m → Plane) (r : Fin m → ℝ),
    ∃ sample : Fin k → Finset ℝ,
      (∀ i, (sample i).card ≤ 4*m + 3 ∧ ∀ t ∈ sample i, t ∈ Icc (0:ℝ) 1) ∧
      (∀ chosen, preserves a b center r chosen ↔ passes a b center r sample chosen) ∧
      ∃ chosen, passes a b center r sample chosen ∧
        ∀ other, preserves a b center r other → chosen.card ≤ other.card := by
  sorry

end OMA.S_mo_339758
