import Mathlib

/-!
# A smooth time change of a Feller–Dynkin process can fail to be Feller

MathOverflow 86873 asks for a time change that destroys the Feller–Dynkin
property, with particular interest in smooth time changes. The deterministic
case on the real line already supplies an example. For a deterministic
flow, the transition operators are pullbacks, so positivity, linearity
and sup norm contractivity follow from the pointwise pullback formula.
https://mathoverflow.net/questions/86873
-/

namespace OMA.S_mo_86873

open Filter Set
open scoped NNReal Topology ZeroAtInfty ContDiff

def IsFlow (flow : ℝ≥0 → ℝ → ℝ) : Prop :=
  (∀ x, flow 0 x = x) ∧ ∀ s t x, flow (s + t) x = flow t (flow s x)

def IsFellerFlow (flow : ℝ≥0 → ℝ → ℝ) : Prop :=
  IsFlow flow ∧ ∀ f : C₀(ℝ, ℝ), ∃ orbit : ℝ≥0 → C₀(ℝ, ℝ),
    Continuous orbit ∧ ∀ t x, orbit t x = f (flow t x)

theorem main :
    ∃ (flow : ℝ≥0 → ℝ → ℝ) (clock : ℝ × ℝ → ℝ),
      IsFellerFlow flow ∧ ContDiffOn ℝ ∞ clock (Ici 0 ×ˢ univ) ∧
      (∀ x, clock (0, x) = 0 ∧ StrictMono (fun t : ℝ≥0 => clock (t, x)) ∧
        Tendsto (fun t : ℝ≥0 => clock (t, x)) atTop atTop) ∧
      ∃ changed : ℝ≥0 → ℝ → ℝ,
        (∀ (t : ℝ≥0) x, ∃ s : ℝ≥0, (s : ℝ) = clock (t, x) ∧ changed t x = flow s x) ∧
        IsFlow changed ∧ (∀ t, Continuous (changed t)) ∧ ¬ IsFellerFlow changed := by
  sorry

end OMA.S_mo_86873
