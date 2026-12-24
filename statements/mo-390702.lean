import Mathlib

/-!
# Conditional convergence and disconnected domains for ordered Hahn series
Source: https://mathoverflow.net/questions/390702

For Q1, one ordered series is conditionally convergent at every point of
the slit plane. The set of such points has positive planar Lebesgue measure.
For Q2, another ordered series converges at all points of the slit plane in
the open unit disk and at the isolated point three. Its convergence set has
nonempty interior and is path-disconnected.

The index starts at zero for the same order as the question's positive
integer indexing. Mathlib's complex power uses the principal branch
on the slit plane. Convergence is tested on ordinary prefix sums in the
given enumeration. The discussion proposes a related paired-series idea
for conditional convergence.
-/

namespace OMA.S_mo_390702

open Filter Topology Finset MeasureTheory

abbrev PositiveRat := { q : ℚ // 0 < q }

noncomputable def term (f : ℕ ≃ PositiveRat) (c : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  c n * z ^ (((f n).1 : ℚ) : ℂ)

def convergenceSet (f : ℕ ≃ PositiveRat) (c : ℕ → ℂ) : Set ℂ :=
  {z | z ∈ Complex.slitPlane ∧
    ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ range N, term f c z n) atTop (𝓝 L)}

theorem main :
    (∃ (f : ℕ ≃ PositiveRat) (c : ℕ → ℂ),
      convergenceSet f c = Complex.slitPlane ∧
      (∀ z ∈ Complex.slitPlane, ¬ Summable (fun n ↦ ‖term f c z n‖)) ∧
      0 < volume {z | z ∈ convergenceSet f c ∧ ¬ Summable (fun n ↦ ‖term f c z n‖)}) ∧
    (∃ (f : ℕ ≃ PositiveRat) (c : ℕ → ℂ),
      convergenceSet f c = {z | z ∈ Complex.slitPlane ∧ (‖z‖ < 1 ∨ z = 3)} ∧
      (interior (convergenceSet f c)).Nonempty ∧ ¬ IsPathConnected (convergenceSet f c)) := by
  sorry

end OMA.S_mo_390702
