import Mathlib

/-!
# Random greedy transport with disjoint interval supports

Source: https://mathoverflow.net/questions/478543 (question 2).

Draw equally many independent red and blue points from their respective probability laws
on the real line. Process the blue points in a uniformly random order. For each blue point,
match it to a closest unused red point for the cost `|r - b|^α`, where `α > 1`.

The claim in question 2 is that if the two closed interval supports are disjoint, then the
absolute difference between the mean matching cost and the optimal transport value tends
to a nonzero limit. We interpret the limit as convergence in probability. The general
claim allows point masses because the density assumption in the post is optional.
-/

namespace OMA.S_mo_478543

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

/-- The sample consists of `n + 1` red points and `n + 1` blue points, indexed by draw.
An independent uniform permutation of the blue draws has the same law as the draw order,
so we use the second coordinates in index order as the blue arrival sequence. -/
abbrev Sample (n : ℕ) := Fin (n + 1) → ℝ × ℝ

noncomputable def sampleLaw (n : ℕ) (red blue : Measure ℝ) : Measure (Sample n) :=
  Measure.pi (fun _ : Fin (n + 1) => red.prod blue)

noncomputable def cost (α r b : ℝ) : ℝ :=
  Real.rpow |r - b| α

/-- The permutation assigns each blue arrival index its matched red draw index.
A red point is still available at arrival `i` if its assigned arrival is at least `i`. -/
def IsGreedy {n : ℕ} (α : ℝ) (s : Sample n) (σ : Equiv.Perm (Fin (n + 1))) : Prop :=
  ∀ i j, i ≤ σ.symm j → cost α (s (σ i)).1 (s i).2 ≤ cost α (s j).1 (s i).2

noncomputable def meanCost {n : ℕ} (α : ℝ) (s : Sample n)
    (σ : Equiv.Perm (Fin (n + 1))) : ℝ :=
  (∑ i, cost α (s (σ i)).1 (s i).2) / (n + 1 : ℝ)

def IsCoupling (red blue : Measure ℝ) (π : Measure (ℝ × ℝ)) : Prop :=
  π.map Prod.fst = red ∧ π.map Prod.snd = blue

noncomputable def optimalCost (α : ℝ) (red blue : Measure ℝ) : ℝ :=
  sInf {v | ∃ π : Measure (ℝ × ℝ),
    IsCoupling red blue π ∧ v = ∫ p, cost α p.1 p.2 ∂π}

/-- Part 2 asks whether disjoint interval supports force a nonzero limit for the gap. -/
theorem main :
    ∀ (α : ℝ), 1 < α →
    ∀ (aR bR aB bB : ℝ) (red blue : Measure ℝ)
      [IsProbabilityMeasure red] [IsProbabilityMeasure blue],
      red.support = Icc aR bR →
      blue.support = Icc aB bB →
      Disjoint (Icc aR bR) (Icc aB bB) →
      ∀ (matching : ∀ n, Sample n → Equiv.Perm (Fin (n + 1))),
        (∀ n i, Measurable fun s => matching n s i) →
        (∀ n, ∀ᵐ s ∂sampleLaw n red blue, IsGreedy α s (matching n s)) →
        ∃ L : ℝ, L ≠ 0 ∧
          ∀ ε : ℝ, 0 < ε →
            Tendsto
              (fun n => sampleLaw n red blue
                {s | ε < abs (abs (meanCost α s (matching n s) - optimalCost α red blue) - L)})
              atTop (𝓝 (0 : ℝ≥0∞)) := by
  sorry

end OMA.S_mo_478543
