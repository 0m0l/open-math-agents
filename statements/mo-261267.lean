import Mathlib

/-!
# A subset of plane that meets every line at length one

Source: https://mathoverflow.net/questions/261267
Credit: @MBMMurad

The question: "Is there a subset of plane whose intersection with every line has length one?"
The asker notes that such a set is easy to construct under the continuum hypothesis and that no
such set is Lebesgue measurable (Kolountzakis and Papadimitrakis). In the comments the asker
clarifies that the intersection with each line must be measurable and of length one (with outer
measure one instead, the answer is yes in ZFC). No answer has been posted.

Formalization notes:
* Every line of the plane is `{linePt p θ t | t : ℝ}` for some point `p` and angle `θ`, and
  `t ↦ linePt p θ t` is an isometry of `ℝ` onto that line for the Euclidean metric. So `S ∩ L` is
  measurable of length one iff `{t | linePt p θ t ∈ S}` is Lebesgue measurable (null-measurable
  for `volume`) of Lebesgue measure one.
* `main` is the plain existence statement: no extra set-theoretic axiom such as CH is assumed.
-/

namespace OMA.S_mo_261267

open MeasureTheory

/-- The point at signed distance `t` from `p` on the line through `p` in direction `θ`. -/
noncomputable def linePt (p : ℝ × ℝ) (θ t : ℝ) : ℝ × ℝ :=
  (p.1 + t * Real.cos θ, p.2 + t * Real.sin θ)

/-- Some subset of the plane meets every line in a measurable set of length one. -/
theorem main :
    ∃ S : Set (ℝ × ℝ), ∀ (p : ℝ × ℝ) (θ : ℝ),
      NullMeasurableSet {t : ℝ | linePt p θ t ∈ S} ∧ volume {t : ℝ | linePt p θ t ∈ S} = 1 := by
  sorry

end OMA.S_mo_261267
