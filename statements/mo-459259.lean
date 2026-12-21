import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace OMA.S_mo_459259

noncomputable def thetaNull00 (w : ℝ) : ℝ :=
  ∏' n : ℕ, (1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * n + 1)) ^ 2

noncomputable def thetaNull01 (w : ℝ) : ℝ :=
  ∏' n : ℕ, (1 - w ^ (2 * (n + 1))) * (1 - w ^ (2 * n + 1)) ^ 2

noncomputable def ellipticF (φ k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..φ, 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)

noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi / 2, 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)

noncomputable def ellipticNome (k : ℝ) : ℝ :=
  Real.exp (-Real.pi * ellipticK (Real.sqrt (1 - k ^ 2)) / ellipticK k)

noncomputable def jacobiSn (u k : ℝ) : ℝ :=
  Real.sin (sInf {φ : ℝ | u ≤ ellipticF φ k})

noncomputable def thetanullVec {m : ℕ} (d : Fin m → ℕ) (k : ℝ) : Fin m ⊕ Fin m → ℝ :=
  Sum.elim
    (fun j => thetaNull00 (ellipticNome k ^ d j))
    (fun j => thetaNull01 (ellipticNome k ^ d j))

def IsThetanullRational (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ) (P Q : MvPolynomial (Fin m ⊕ Fin m) ℝ),
    (∀ j : Fin m, 0 < d j) ∧
    (∃ k₀ ∈ Set.Ioo (0 : ℝ) 1, MvPolynomial.eval (thetanullVec d k₀) Q ≠ 0) ∧
    ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval (thetanullVec d k) Q * f k = MvPolynomial.eval (thetanullVec d k) P

theorem main :
    ∀ (a : ℤ) (b : ℕ), b.Prime → Odd b → Int.gcd a b = 1 →
      IsThetanullRational (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k) := by
  sorry

end OMA.S_mo_459259
