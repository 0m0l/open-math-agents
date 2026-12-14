import Mathlib

/-!
# Expansion of a set in a hemisphere

Source: https://mathoverflow.net/questions/321955 (Emile, CC BY-SA 4.0).
Formalization credit: @brownjasonlee.
The source gives two whole-sphere estimates and asks whether their bound also
applies to a half-area set in a hemisphere with its intrinsic spherical distance.
The first conclusion gives an unconditional exact transfer at every radius:
one whole-sphere set has the same normalized area and expansion profile.
The second applies the two whole-sphere lemmas explicitly supplied in the question:
spherical isoperimetry at half area, and the estimate for a round hemisphere.
-/
namespace OMA.S_mo_321955
open Set MeasureTheory Metric Real
open scoped RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Space d) 1

noncomputable def area {d : ℕ} (S : Set (Sphere d)) : ℝ :=
  (volume : Measure (Space d)).toSphere.real S

def dome {d : ℕ} (p : Sphere d) : Set (Sphere d) :=
  {z | 0 ≤ inner ℝ (p : Space d) (z : Space d)}

/-- Closed angular neighborhood, including limit points of a nonclosed set.
On a closed hemisphere, its intrinsic geodesic distances agree with the spherical ones. -/
noncomputable def expand {d : ℕ} (S : Set (Sphere d)) (ε : ℝ) : Set (Sphere d) :=
  ⋂ m : ℕ, ⋃ y ∈ S, {z | arccos (inner ℝ (z : Space d) (y : Space d)) < ε + 1/((m:ℝ)+1)}

noncomputable def bound (d : ℕ) (ε : ℝ) := 1 - sqrt (π/8) * exp (-(d:ℝ)*ε^2/2)

theorem main : ∀ (d : ℕ) (_ : 0 < d) (p : Sphere d) (S : Set (Sphere d)),
    MeasurableSet S → S ⊆ dome p →
    (∃ B : Set (Sphere d), MeasurableSet B ∧
      area B / area (d := d) univ = area S / area (dome p) ∧
      ∀ ε : ℝ, 0 ≤ ε → area (expand B ε) / area (d := d) univ =
        area (dome p ∩ expand S ε) / area (dome p)) ∧
    ((∀ (B : Set (Sphere d)), MeasurableSet B → area B / area (d := d) univ = 1/2 →
        ∀ ε : ℝ, 0 ≤ ε → area (expand (dome p) ε) ≤ area (expand B ε)) →
      (∀ ε : ℝ, 0 ≤ ε → bound d ε ≤ area (expand (dome p) ε) / area (d := d) univ) →
      area S / area (dome p) = 1/2 → ∀ ε : ℝ, 0 ≤ ε →
        bound d ε ≤ area (dome p ∩ expand S ε) / area (dome p)) := by
  sorry

end OMA.S_mo_321955
