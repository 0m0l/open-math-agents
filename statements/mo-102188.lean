import Mathlib

/-!
# Limiting distribution of the cardinal of a Markovian set

Source: https://mathoverflow.net/questions/102188
Author of the question: Fred jouneau sion
Credit: @rantech-za

We read “proper normalisation” as deterministic centering and positive scaling with
a nondegenerate limit, as suggested by the comparison with the limiting law for
longest increasing subsequences. The source's observations about particular scales
are not hypotheses of the question.
-/

namespace OMA.S_mo_102188

open Filter MeasureTheory
open scoped unitInterval

/-- Insert the new point, then erase the least point strictly above the deletion draw,
if one exists. When the deletion draw equals the maximum, we keep the inserted set;
this tie has probability zero under the independent continuous draws. -/
def update {α : Type*} [LinearOrder α] (s : Finset α) (u v : α) : Finset α :=
  let t := insert u s
  let right := t.filter (fun x => v < x)
  if h : right.Nonempty then t.erase (right.min' h) else t

/-- `configuration draws n` is the source's `S_{n+1}`. The draw coordinates are used in order:
`u₁, u₂, v₂, u₃, v₃, …`. -/
def configuration {α : Type*} [LinearOrder α] (draws : ℕ → α) : ℕ → Finset α
  | 0 => {draws 0}
  | n + 1 => update (configuration draws n) (draws (2 * n + 1)) (draws (2 * n + 2))

/-- Independent uniform draws from the closed unit interval. -/
noncomputable abbrev drawLaw : Measure (ℕ → I) :=
  Measure.infinitePi (fun _ : ℕ => (volume : Measure I))

/-- The affirmative answer to the question of existence of a nondegenerate limiting law. -/
theorem main :
    ∃ (center scale : ℕ → ℝ) (ν : ProbabilityMeasure ℝ),
      (∀ n, 0 < scale n) ∧
      (∀ x : ℝ, (ν : Measure ℝ) ≠ Measure.dirac x) ∧
      TendstoInDistribution
        (fun n draws => (((configuration draws n).card : ℝ) - center n) / scale n)
        atTop (id : ℝ → ℝ) (fun _ => drawLaw) (ν : Measure ℝ) := by
  sorry

end OMA.S_mo_102188
