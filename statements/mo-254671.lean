import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A coefficient test for Stratonovich integrability
Source: https://mathoverflow.net/questions/254671

One sufficient condition on the random coefficient alone is Φ(t,ω,x)
= c x + b(t,ω), with c constant and b an adapted continuous process
of finite variation. The test works on the entire class of candidate
continuous semimartingales. It does not presuppose a solution of either
equation. The theorem verifies the three integrand requirements from
the question, including an explicit localized martingale plus finite
variation decomposition. The usual semimartingale bracket theorem
then applies to the pair with the driving Brownian motion.

Use continuous versions extended constantly outside [0,T] and a
localizing sequence for the martingale part. The drift integral has
its own integrability requirement. No existence or uniqueness of the
equation for an arbitrary drift is asserted.
-/

open Filter MeasureTheory Set

namespace OMA.S_mo_254671

def FinitePart {Ω : Type} [m : MeasurableSpace Ω] (F : Filtration ℝ m)
    (T : ℝ) (D : ℝ → Ω → ℝ) : Prop :=
  StronglyAdapted F D ∧ (∀ ω, Continuous (fun t => D t ω)) ∧
    ∀ ω, BoundedVariationOn (fun t => D t ω) (Icc 0 T)

def Semi {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ m) (T : ℝ) (X : ℝ → Ω → ℝ) : Prop :=
  ∃ (M D : ℝ → Ω → ℝ) (τ : ℕ → Ω → WithTop ℝ),
    X = M + D ∧ StronglyAdapted F M ∧ (∀ ω, Continuous (fun t => M t ω)) ∧
    FinitePart F T D ∧ Monotone τ ∧ (∀ n, IsStoppingTime F (τ n)) ∧
    (∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ) ≤ τ n ω) ∧
    ∀ n, Martingale (stoppedProcess M (τ n)) F P

theorem main : ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ m) (T c : ℝ) (b : ℝ → Ω → ℝ),
    FinitePart F T b → ∀ X, Semi P F T X →
    let Y := fun t ω => c * X t ω + b t ω
    IsStronglyProgressive F Y ∧
    (∀ ω, IntegrableOn (fun t => (Y t ω)^2) (Icc 0 T) volume) ∧
    Semi P F T Y := by
  sorry

end OMA.S_mo_254671
