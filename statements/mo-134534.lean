import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.Martingale.Basic

/-!
# Predictable covariation when only one local martingale is continuous
Source: https://mathoverflow.net/questions/134534

Write the arbitrary local martingale N as C + D, its continuous and purely
discontinuous parts. For continuous M the product MD is a local martingale
by strong orthogonality. M ± C are continuous and hence locally square
integrable (with the usual zero initialization). Apply the diagonal
bracket theorem to those two processes only. These three standard
local martingale inputs are given on a common localizing sequence.

We construct the predictable compensator by polarization, give the
finite variation estimate on every ordered partition and prove the
stopped martingale identities for MN minus the compensator. In
particular no square integrability of the jumps of N is needed.
-/

open Filter MeasureTheory
open scoped NNReal

namespace OMA.S_mo_134534

variable {Ω : Type} [m : MeasurableSpace Ω]

def Diagonal (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (τ : ℕ → Ω → WithTop ℝ≥0) (Y A : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable F A ∧ (∀ ω, A 0 ω = 0) ∧ (∀ ω, Monotone (fun t => A t ω)) ∧
  (∀ ω, Continuous (fun t => A t ω)) ∧
  ∀ n, Martingale (stoppedProcess (fun t ω => Y t ω ^ 2 - A t ω) (τ n)) F P

theorem main : ∀ (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (τ : ℕ → Ω → WithTop ℝ≥0) (M C D A B : ℝ≥0 → Ω → ℝ),
    Monotone τ → (∀ n, IsStoppingTime F (τ n)) →
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) ≤ τ n ω) →
    Diagonal P F τ (M+C) A → Diagonal P F τ (M-C) B →
    (∀ n, Martingale (stoppedProcess (fun t ω => M t ω * D t ω) (τ n)) F P) →
    ∃ V : ℝ≥0 → Ω → ℝ, IsStronglyPredictable F V ∧ (∀ ω, V 0 ω = 0) ∧
      (∀ ω, Continuous (fun t => V t ω)) ∧
      (∀ ω (t : ℕ → ℝ≥0), Monotone t → ∀ k : ℕ,
        ∑ i ∈ Finset.range k, |V (t (i+1)) ω - V (t i) ω| ≤
          (A (t k) ω + B (t k) ω) / 4) ∧
      ∀ n, Martingale (stoppedProcess (fun t ω => M t ω * (C t ω + D t ω) - V t ω)
        (τ n)) F P := by
  sorry

end OMA.S_mo_134534
