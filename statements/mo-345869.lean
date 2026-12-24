import Mathlib

namespace OMA.S_mo_345869

/-- The C^1 matching conditions at x = 0 and x = a for the 1D rectangular potential
barrier scattering state:
  ψ(x) = e^{ipx} + B e^{-ipx}  for x < 0,
  ψ(x) = C e^{ikx} + D e^{-ikx} for x ∈ [0, a],
  ψ(x) = A e^{ipx}              for x > a. -/
def IsBarrierScattering (a p k : ℝ) (A B C D : ℂ) : Prop :=
  (1 + B = C + D) ∧
  ((p : ℂ) * (1 - B) = (k : ℂ) * (C - D)) ∧
  (C * Complex.exp (Complex.I * k * a) + D * Complex.exp (-Complex.I * k * a) =
    A * Complex.exp (Complex.I * p * a)) ∧
  ((k : ℂ) * (C * Complex.exp (Complex.I * k * a) - D * Complex.exp (-Complex.I * k * a)) =
    (p : ℂ) * A * Complex.exp (Complex.I * p * a))

noncomputable def denom (a p k : ℝ) : ℂ :=
  2 * (p : ℂ) * (k : ℂ) * Complex.cos ((k * a : ℝ) : ℂ) -
    Complex.I * ((p : ℂ) ^ 2 + (k : ℂ) ^ 2) * Complex.sin ((k * a : ℝ) : ℂ)

noncomputable def transCoeff (a p k : ℝ) : ℂ :=
  (2 * (p : ℂ) * (k : ℂ) * Complex.exp (-Complex.I * p * a)) / denom a p k

noncomputable def reflCoeff (a p k : ℝ) : ℂ :=
  (-Complex.I * ((p : ℂ) ^ 2 - (k : ℂ) ^ 2) * Complex.sin ((k * a : ℝ) : ℂ)) / denom a p k

theorem main :
    ∀ (a p k : ℝ), p > 0 → k ≠ 0 →
      (∃ C D : ℂ, IsBarrierScattering a p k (transCoeff a p k) (reflCoeff a p k) C D) ∧
      (∀ A B C D : ℂ, IsBarrierScattering a p k A B C D →
        A = transCoeff a p k ∧ B = reflCoeff a p k) ∧
      ‖transCoeff a p k‖ ^ 2 + ‖reflCoeff a p k‖ ^ 2 = 1 := by
  sorry

end OMA.S_mo_345869
