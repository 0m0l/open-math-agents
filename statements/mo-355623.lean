import Mathlib

namespace OMA.S_mo_355623

noncomputable def omega (f p : ℝ) : ℂ :=
  ((f * p : ℝ) : ℂ) / 2 + Complex.I * (((Real.sqrt p : ℝ) : ℂ) / 2)

noncomputable def detNum (f p k : ℝ) : ℂ :=
  Matrix.det !![(f ^ 2 : ℂ), ((f * k : ℝ) : ℂ) - (f : ℂ) * omega f p;
                (f ^ 2 : ℂ), ((f * k : ℝ) : ℂ) - (f : ℂ) * star (omega f p)]

noncomputable def detDen (f p : ℝ) : ℂ :=
  Matrix.det !![(1 : ℂ), - (f : ℂ) * omega f p;
                (1 : ℂ), - (f : ℂ) * star (omega f p)]

theorem main :
    ∀ (f p k : ℝ), 0 < p → f ≠ 0 →
      (1 / f ^ 2) * (‖detNum f p k‖ / ‖detDen f p‖) = 1 := by
  sorry

end OMA.S_mo_355623
