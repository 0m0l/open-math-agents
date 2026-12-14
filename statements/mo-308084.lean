import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.LocalProperty

/-!
# Local martingales under a possibly discontinuous time change

Source: https://mathoverflow.net/questions/308084

A sufficient condition is compatible localization: at each stopped horizon in
the new time scale, the clock is bounded by a deterministic old time and has
not passed a stopping time at which the original local martingale was stopped
to obtain a true martingale. This condition allows clock jumps, including
jumps over intervals on which the original path varies. An integrable terminal
variable closes a martingale when the martingale is its conditional expectation
at each time. This condition covers
arbitrary finite stopping-time horizons. The one-jump clock below gives
discontinuous sampled martingales whenever the original martingale has a
nonzero increment.
-/

namespace OMA.S_mo_308084

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω}

def liftTime (T : Ω → ℝ≥0) : Ω → WithTop ℝ≥0 :=
  fun ω => T ω

def clockFiltration (F : Filtration ℝ≥0 m) (C : ℝ≥0 → Ω → ℝ≥0)
    (hC : ∀ t, IsStoppingTime F (liftTime (C t)))
    (hmono : ∀ ω, Monotone (fun t => C t ω)) : Filtration ℝ≥0 m where
  seq t := (hC t).measurableSpace
  mono' _ _ h := (hC _).measurableSpace_mono (hC _) (fun ω => by
    exact WithTop.coe_le_coe.2 (hmono ω h))
  le' t := (hC t).measurableSpace_le

/-- Right-continuity of the clock paths, allowing jumps from the left. -/
def RightContinuousClock (C : ℝ≥0 → Ω → ℝ≥0) : Prop :=
  ∀ ω t, ContinuousWithinAt (fun u => C u ω) (Ici t) t

/-- The finite time obtained by stopping at the clock-time horizon `t`. -/
noncomputable def cut (R : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (t : WithTop ℝ≥0) (R ω)).untopA

/-- Compatible localization preserves the local martingale property under a
right-continuous clock. For a true martingale, deterministic bounds on each
sampled horizon suffice. A martingale closed by an integrable terminal variable
permits all finite clock values. A one-jump clock gives a discontinuity exactly
when its sampled increment is nonzero. -/
theorem main : ∀ (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration ℝ≥0 m),
    (F.IsRightContinuous →
      ∀ (X : ℝ≥0 → Ω → ℝ), StronglyAdapted F X →
        (∀ ω, Continuous (fun t => X t ω)) →
      ∀ (C : ℝ≥0 → Ω → ℝ≥0) (hC : ∀ t, IsStoppingTime F (liftTime (C t)))
        (hmono : ∀ ω, Monotone (fun t => C t ω)),
      RightContinuousClock C →
      ∀ (S R : ℕ → Ω → WithTop ℝ≥0),
        IsLocalizingSequence F S P →
        (∀ n, Martingale (stoppedProcess X (S n)) F P) →
        IsLocalizingSequence (clockFiltration F C hC hmono) R P →
        (∀ n t, ∃ b, ∀ ω, C (cut (R n) t ω) ω ≤ b) →
        (∀ n t, ∀ᵐ ω ∂P, ⊥ < R n ω →
          liftTime (fun x => C (cut (R n) t x) x) ω ≤ S n ω) →
        Locally (fun Y => Martingale Y (clockFiltration F C hC hmono) P)
          (clockFiltration F C hC hmono) (fun t ω => X (C t ω) ω) P) ∧
    (∀ (X : ℝ≥0 → Ω → ℝ), Martingale X F P →
      (∀ ω, Continuous (fun t => X t ω)) →
      ∀ (C : ℝ≥0 → Ω → ℝ≥0) (hC : ∀ t, IsStoppingTime F (liftTime (C t)))
        (hmono : ∀ ω, Monotone (fun t => C t ω)),
      (∀ t, ∃ b, ∀ ω, C t ω ≤ b) →
      Martingale (fun t ω => X (C t ω) ω) (clockFiltration F C hC hmono) P) ∧
    (∀ (X : ℝ≥0 → Ω → ℝ), StronglyAdapted F X →
      (∀ ω, Continuous (fun t => X t ω)) →
      ∀ (G : Ω → ℝ), Integrable G P → (∀ u, X u =ᵐ[P] P[G | F u]) →
      ∀ (C : ℝ≥0 → Ω → ℝ≥0) (hC : ∀ t, IsStoppingTime F (liftTime (C t)))
        (hmono : ∀ ω, Monotone (fun t => C t ω)),
      Martingale (fun t ω => X (C t ω) ω) (clockFiltration F C hC hmono) P) ∧
    (∀ (X : ℝ≥0 → Ω → ℝ), Martingale X F P →
      (∀ ω, Continuous (fun t => X t ω)) → ∀ b : ℝ≥0,
      ∃ (C : ℝ≥0 → Ω → ℝ≥0) (hC : ∀ t, IsStoppingTime F (liftTime (C t)))
        (hmono : ∀ ω, Monotone (fun t => C t ω)),
        (∀ t ω, C t ω = if t < 1 then 0 else b) ∧
        RightContinuousClock C ∧
        Martingale (fun t ω => X (C t ω) ω) (clockFiltration F C hC hmono) P ∧
        ∀ ω, (¬ ContinuousAt (fun t => X (C t ω) ω) 1) ↔ X b ω ≠ X 0 ω) := by sorry

end OMA.S_mo_308084
