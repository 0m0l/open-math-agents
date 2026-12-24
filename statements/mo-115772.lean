import Mathlib

/-!
Source: https://mathoverflow.net/questions/115772

The question asks how to obtain stopping times for the raw observation filtration in
the localization step of the filtering proof. Its answer constructs the hitting times
from the continuous accumulated process in the augmented filtration, then takes
almost surely equal versions in the raw filtration.

In precise terms, let (A_t) be the accumulated real process tested against a positive
level, such as the integral of the norm of the projected drift, or the absolute value
of the integral of the projected drift. Assume it starts at zero, has continuous paths
almost surely, and is adapted to the usual augmentation of the raw filtration.
For each positive level, the first time (A) reaches or exceeds that level, with
value infinity if it never does, agrees almost surely with a raw stopping time.
A raw stopping time here means that its event of occurring by time (t) belongs to
the raw sigma algebra at (t), including on exceptional paths.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace OMA.S_mo_115772

/-- Adaptedness to the intersection of the completed raw sigma algebras at
times strictly later than the observation time. A set is in the completion
when it agrees almost surely with a raw measurable event. -/
def AugmentedAdapted {Ω : Type} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (P : Measure Ω) (A : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t u : ℝ≥0, t < u → ∀ B : Set ℝ, MeasurableSet B →
    ∃ E : Set Ω, MeasurableSet[F u] E ∧ E =ᵐ[P] (A t ⁻¹' B)

/-- First entrance into the closed upper ray, in nonnegative extended time. -/
noncomputable def firstHit (x : ℝ≥0 → ℝ) (a : ℝ) : ℝ≥0∞ := by
  classical
  exact if ({t | a ≤ x t} : Set ℝ≥0).Nonempty then
    (↑(sInf {t : ℝ≥0 | a ≤ x t}) : ℝ≥0∞) else ⊤

theorem main : ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (A : ℝ≥0 → Ω → ℝ)
    (hA : AugmentedAdapted F P A)
    (hpaths : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Continuous (fun t => A t ω))
    (a : ℝ) (ha : 0 < a),
    ∃ S : Ω → ℝ≥0∞, IsStoppingTime F S ∧
      S =ᵐ[P] (fun ω => firstHit (fun t => A t ω) a) := by
  sorry

end OMA.S_mo_115772
