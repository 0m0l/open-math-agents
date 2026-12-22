import Mathlib

/-!
# Expectation and sample time averages for a regenerative process
Source: https://mathoverflow.net/questions/298505
Credit: @dzako

Without a finite mean cycle length, expected time averages do not imply
the proposed sample conclusion. Construct a one-dimensional regenerative
process with independent, identically distributed cycles. The levels of
successive cycles are independent geometric random variables and their labels
are independent fair bits, independent of all levels. A cycle of level k has
positive integer duration L k and stays at its label throughout its duration.
The sample paths concatenate these cycles in continuous time. Each marginal
law is the fair probability on zero and one, so the premise holds for every
bounded continuous test. A bounded continuous test equal to the identity on
these two states fails the proposed conclusion almost surely.
-/
noncomputable section
namespace OMA.S_mo_298505
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
def half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
abbrev Levels := ℕ → ℕ
abbrev Labels := ℕ → Bool
abbrev Sample := Levels × Labels
def lawLevel : Measure ℕ := geometricMeasure half
def lawLabel : Measure Bool := bernoulliMeasure true false half
instance : IsProbabilityMeasure lawLevel := inferInstanceAs (IsProbabilityMeasure (geometricMeasure half))
instance : IsProbabilityMeasure lawLabel := inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false half))
def levels : Measure Levels := Measure.infinitePi (fun _ : ℕ => lawLevel)
def labels : Measure Labels := Measure.infinitePi (fun _ : ℕ => lawLabel)
instance : IsProbabilityMeasure levels := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
instance : IsProbabilityMeasure labels := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
def samples : Measure Sample := levels.prod labels
def start (L : ℕ → ℕ) (u : Levels) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, L (u i)
def slot (L : ℕ → ℕ) (u : Levels) (n : ℕ) :=
  Nat.findGreatest (fun j => start L u j ≤ n) n
def path (L : ℕ → ℕ) (ω : Sample) (t : ℝ) : ℝ :=
  if ω.2 (slot L ω.1 ⌊t⌋₊) then 1 else 0
def avg (X : ℝ → ℝ) (t : ℝ) := (∫ s in (0:ℝ)..t, X s)/t

theorem main : ∃ L : ℕ → ℕ, StrictMono L ∧ (∀ n, 0<L n) ∧
    (∀ f : ℝ →ᵇ ℝ,
      (∀ t : ℝ, (∫ ω, f (path L ω t) ∂samples) = (f 0+f 1)/2) ∧
      Tendsto (avg (fun s => ∫ ω, f (path L ω s) ∂samples)) atTop (𝓝 ((f 0+f 1)/2))) ∧
    ∃ f : ℝ →ᵇ ℝ, f 0=0 ∧ f 1=1 ∧ ∀ᵐ ω ∂samples,
      ¬ Tendsto (avg (fun t => f (path L ω t))) atTop (𝓝 ((f 0+f 1)/2)) := by
  sorry
end OMA.S_mo_298505
end
