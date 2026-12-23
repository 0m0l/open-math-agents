import Mathlib

/-! # Christoffel symbols of a moduli of smooth curves
Source: https://mathoverflow.net/questions/230591

The proposed pairing cannot in general induce a Riemannian metric: a nonzero
parameter tangent can have zero squared length. This formalizes that claimed
necessary positivity fails even for smooth embedded one-parameter families,
under the natural integrability side condition.
-/

namespace OMA.S_mo_230591

noncomputable def tangent (F : ℝ → ℝ → ℝ) (t : ℝ) : ℝ → ℝ :=
  fun x => deriv (fun s => F s x) t

noncomputable def energyDensity (v w : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv v x * deriv w x * Real.exp (-x)

theorem main :
    ∀ (F : ℝ → ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) →
      Topology.IsEmbedding F →
      (∀ s t, MeasureTheory.Integrable (energyDensity (tangent F s) (tangent F t))) →
      ∀ t, tangent F t ≠ 0 →
        0 < ∫ x, energyDensity (tangent F t) (tangent F t) x := by
  sorry

end OMA.S_mo_230591
