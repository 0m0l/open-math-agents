import Mathlib

namespace OMA.S_mo_239092

noncomputable def caputoDeriv (α : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma (1 - α))⁻¹ * ∫ s in (0 : ℝ)..t, deriv g s / (t - s) ^ α

theorem main :
    ∀ (α : ℝ), 0 < α → α < 1 →
    ∀ (p : Polynomial ℝ),
    let u : ℝ → ℝ → ℝ := fun t x =>
      ∑ k ∈ Finset.range (p.natDegree + 1),
        (-1 : ℝ) ^ k * (t ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) *
          (Polynomial.derivative^[k] p).eval x
    (∀ x : ℝ, u 0 x = p.eval x) ∧
    (∀ t : ℝ, 0 < t → ∀ x : ℝ,
      caputoDeriv α (fun s => u s x) t + deriv (fun y => u t y) x = 0) := by
  sorry

end OMA.S_mo_239092
