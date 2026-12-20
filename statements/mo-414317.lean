import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Basic

/-!
# Maximizing mean centralness at prescribed diameter
Source: https://mathoverflow.net/questions/414317
Nandakumar R and K Sheshadri, question (2a), maximization.
Credit: @PianothShaveck

Use Cartesian coordinates with Lebesgue area and squared Euclidean distances.
For 0 < t < 1 the shorter/longer ratio is at least t on every chord
through p precisely when p + t • (p - q) belongs to K for every q in K.
Indeed, taking q at either endpoint gives both opposite length inequalities,
and the rest of each chord follows by convexity. This also excludes boundary
points by a supporting line. Thus the layer integral below is exactly the
area average on a unit area region (Cavalieri's principle).

For each feasible diameter we exhibit a maximizing ellipse. More strongly,
it simultaneously maximizes every superlevel area among ALL unit area bodies.
The minimization, perimeter and depth questions are separate.
-/

namespace OMA.S_mo_414317
open Set MeasureTheory

abbrev Plane := ℝ × ℝ

def euclidSq (p : Plane) := p.1 ^ 2 + p.2 ^ 2

def Body (K : Set Plane) : Prop := IsCompact K ∧ Convex ℝ K ∧ volume K = 1

def HasDiameter (K : Set Plane) (d : ℝ) : Prop :=
  0 ≤ d ∧ (∀ p ∈ K, ∀ q ∈ K, euclidSq (p - q) ≤ d ^ 2) ∧
  ∃ p ∈ K, ∃ q ∈ K, euclidSq (p - q) = d ^ 2

def level (K : Set Plane) (t : ℝ) : Set Plane :=
  {p ∈ K | ∀ q ∈ K, (1+t) • p - t • q ∈ K}

noncomputable def average (K : Set Plane) :=
  ∫⁻ t in Ioo (0 : ℝ) 1, volume (level K t)

def ellipse (d s : ℝ) : Set Plane :=
  (fun p : Plane => (p.1, s * p.2)) '' {p | euclidSq p ≤ (d / 2)^2}

theorem main : ∀ (d : ℝ), (∃ K, Body K ∧ HasDiameter K d) →
    ∃ s ∈ Ioc (0 : ℝ) 1, Body (ellipse d s) ∧ HasDiameter (ellipse d s) d ∧
      ∀ K, Body K → average K ≤ average (ellipse d s) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, volume (level K t) ≤ volume (level (ellipse d s) t) := by
  sorry

end OMA.S_mo_414317
