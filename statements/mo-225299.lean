import Mathlib

/-!
# Large deviations for minimum-weight rooted subtrees

Source: https://mathoverflow.net/questions/225299
Credit: @shingokmg

The subgraphs in the question are read as connected subtrees containing
the root. Nonempty words encode edges by their child endpoint. The proposed
speed is n, as in the source's normalized log moment generating function.
The statement also includes the almost-sure convergence asked about there.
-/

namespace OMA.S_mo_225299

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

abbrev Edge (d : ℕ) := {w : List (Fin d) // w ≠ []}

def Rooted {d : ℕ} (T : Finset (Edge d)) : Prop :=
  ∀ e ∈ T, ∀ h : e.val.dropLast ≠ [], ⟨e.val.dropLast, h⟩ ∈ T

noncomputable def minAverage {d : ℕ} {Ω : Type*}
    (weight : Edge d → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sInf {x | ∃ T : Finset (Edge d), T.card = n ∧ Rooted T ∧
    x = (∑ e ∈ T, weight e ω) / (n : ℝ)}

noncomputable def scaledLog (n : ℕ) (p : ℝ≥0∞) : EReal :=
  if p = 0 then ⊥ else (((n : ℝ)⁻¹ * Real.log p.toReal : ℝ) : EReal)

def GoodRate (I : ℝ → EReal) : Prop :=
  (∀ x, 0 ≤ I x) ∧ LowerSemicontinuous I ∧ ∀ a : ℝ, IsCompact {x | I x ≤ a}

def LargeDeviations {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (I : ℝ → EReal) : Prop :=
  (∀ G : Set ℝ, IsOpen G →
    -sInf (I '' G) ≤ liminf (fun n => scaledLog n (μ (X n ⁻¹' G))) atTop) ∧
  (∀ F : Set ℝ, IsClosed F →
    limsup (fun n => scaledLog n (μ (X n ⁻¹' F))) atTop ≤ -sInf (I '' F))

theorem main : ∀ (d : ℕ), 0 < d → ∀ (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (weight : Edge d → Ω → ℝ),
    iIndepFun weight μ →
    (∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) →
    ∃ (I : ℝ → EReal) (c : ℝ), GoodRate I ∧ LargeDeviations μ (minAverage weight) I ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => minAverage weight n ω) atTop (nhds c)) := by
  sorry

end OMA.S_mo_225299
