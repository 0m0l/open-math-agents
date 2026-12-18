import Mathlib

/-!
Source: https://mathoverflow.net/questions/300231

The question asks whether an Itō formula for the composition `f(t, X_t)` follows from
the two Itō-process representations (1) and (2) on `[0,T]` in separable real Hilbert spaces.
The stated hypotheses require the integrals in those representations to exist. They give
no spatial regularity hypothesis on `f`.

We formalize a negative answer by a counterexample with state space ℓ²(ℕ; ℝ), real
zero-covariance Wiener noise, and a complete one-point filtered probability space.
Both diffusion coefficients are identically zero, so their elementary stochastic integrals
are zero. The two remaining equations are (1) and (2) with actual Bochner drift integrals.
The composition has no almost surely continuous modification. Such a modification would
exist if the usual Itō–Wentzell representation by a time integral and a Wiener integral
held. The example addresses the sufficiency of the written hypotheses.
-/

namespace OMA.S_mo_300231

open MeasureTheory ProbabilityTheory

abbrev H := lp (fun _ : ℕ => ℝ) 2

noncomputable def P : Measure PUnit := Measure.dirac PUnit.unit

def F : Filtration ℝ (inferInstance : MeasurableSpace PUnit) := ⊤

/-- The Wiener conditions for real noise with covariance zero, on the given time interval. -/
def ZeroCovarianceWiener (T : ℝ) (W : ℝ → PUnit → ℝ) : Prop :=
  (∀ ω, W 0 ω = 0) ∧
  (∀ t ∈ Set.Icc 0 T, Measurable[F t] (W t)) ∧
  (∀ ω, ContinuousOn (fun t => W t ω) (Set.Icc 0 T)) ∧
  ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, s ≤ t →
    P.map (fun ω => W t ω - W s ω) = gaussianReal 0 0 ∧
    Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P

/-- A modification agrees at each fixed time almost surely and has continuous paths
almost surely on the given interval. -/
def HasContinuousModification (T : ℝ) (Y : ℝ → PUnit → ℝ) : Prop :=
  ∃ Z : ℝ → PUnit → ℝ,
    (∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] Z t) ∧
    (∀ᵐ ω ∂P, ContinuousOn (fun t => Z t ω) (Set.Icc 0 T))

theorem main :
    Nonempty (HilbertBasis ℕ ℝ H) ∧ IsProbabilityMeasure P ∧ P.IsComplete ∧
      F.IsRightContinuous ∧
    ∃ T : ℝ, 0 < T ∧
      ∃ (W : ℝ → PUnit → ℝ) (X : ℝ → PUnit → H)
        (f : ℝ → H → PUnit → ℝ) (φ : ℝ → PUnit → H) (g : ℝ → H → PUnit → ℝ),
        ZeroCovarianceWiener T W ∧
        (∀ t ∈ Set.Icc 0 T, ∀ ω,
          IntervalIntegrable (fun s => φ s ω) volume 0 t ∧
          X t ω = X 0 ω + ∫ s in 0..t, φ s ω) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x ω,
          IntervalIntegrable (fun s => g s x ω) volume 0 t ∧
          f t x ω = f 0 x ω + ∫ s in 0..t, g s x ω) ∧
        ¬ HasContinuousModification T (fun t ω => f t (X t ω) ω) := by
  sorry

end OMA.S_mo_300231
