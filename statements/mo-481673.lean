import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace OMA.S_mo_481673

noncomputable def theta3 (z : ℂ) : ℂ :=
  ∑' n : ℤ, z ^ (n ^ 2)

noncomputable def theta4 (z : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * z ^ (n ^ 2)

noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 / Real.sqrt ((1 - t ^ 2) * (1 - k ^ 2 * t ^ 2))

noncomputable def ellipticTau (k : ℝ) : ℂ :=
  (ellipticK (Real.sqrt (1 - k ^ 2)) / ellipticK k : ℝ) * Complex.I

noncomputable def nome (k : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ellipticTau k)

noncomputable def nomeFifth (k : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ellipticTau k / 5)

noncomputable def zeta5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

noncomputable def thetaParamDenom (θ : ℂ → ℂ) (q15 q : ℂ) (n : Fin 5) : ℂ :=
  θ (zeta5 ^ (n : ℕ) * q15) ^ 2 - 4 * θ q ^ 2 + 5 * θ (q ^ 5) ^ 2

noncomputable def thetaParam (θ : ℂ → ℂ) (q15 q : ℂ) (n : Fin 5) : ℂ :=
  (θ (zeta5 ^ (n : ℕ) * q15) * θ (q ^ 5) - θ q ^ 2) / thetaParamDenom θ q15 q n

noncomputable def bringFactor (u : ℂ) : ℂ :=
  (5 * u ^ 3 - 5 * u ^ 2 + u) / (10 * u ^ 2 - 6 * u + 1)

noncomputable def bringOctic (c k : ℝ) : Prop :=
  256 * k ^ 8 - 512 * k ^ 6 + (384 + c ^ 4) * k ^ 4 - (128 + c ^ 4) * k ^ 2 + 16 = 0

noncomputable def modulusI (c : ℝ) : ℝ :=
  Real.sqrt (1 / 2 + c * Real.sqrt (-c ^ 2 + Real.sqrt (c ^ 4 + 256)) / (16 * Real.sqrt 2))

noncomputable def rootI (c k : ℝ) (n : Fin 5) : ℂ :=
  -(c : ℂ) * bringFactor (thetaParam theta3 (nomeFifth k) (nome k) n)

noncomputable def bringQuartic (c k : ℝ) : Prop :=
  k ^ 4 + (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 - (c / 2) ^ 2 * k + 1 = 0

noncomputable def modulusIITrig (c : ℝ) : ℝ :=
  Real.tan (1 / 4 * Real.arcsin (16 / c ^ 2))

noncomputable def modulusIIRad (c : ℝ) : ℝ :=
  Real.sqrt
    ((Real.sqrt 2 * c - Real.sqrt (c ^ 2 + Real.sqrt (c ^ 4 - 256))) /
      (Real.sqrt 2 * c + Real.sqrt (c ^ 2 + Real.sqrt (c ^ 4 - 256))))

noncomputable def rootII (c k : ℝ) (n : Fin 5) : ℂ :=
  (c : ℂ) * bringFactor (thetaParam theta4 (nomeFifth k) (nome k) n)

theorem main :
    (∀ c : ℝ, c ≠ 0 →
      modulusI c ∈ Set.Ioo (0 : ℝ) 1 ∧
        bringOctic c (modulusI c) ∧
        ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → bringOctic c k →
          (∀ n : Fin 5, thetaParamDenom theta3 (nomeFifth k) (nome k) n ≠ 0) ∧
          (∀ n : Fin 5,
            10 * thetaParam theta3 (nomeFifth k) (nome k) n ^ 2 -
              6 * thetaParam theta3 (nomeFifth k) (nome k) n + 1 ≠ 0) ∧
          ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootI c k n)) =
            Polynomial.X ^ 5 + 5 * Polynomial.X + Polynomial.C (c : ℂ)) ∧
    (∀ c : ℝ, 4 ≤ |c| →
      modulusIITrig c ∈ Set.Ioo (0 : ℝ) 1 ∧
        bringQuartic c (modulusIITrig c) ∧
        (4 ≤ c → modulusIIRad c = modulusIITrig c) ∧
        ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → bringQuartic c k →
          (∀ n : Fin 5, thetaParamDenom theta4 (nomeFifth k) (nome k) n ≠ 0) ∧
          (∀ n : Fin 5,
            10 * thetaParam theta4 (nomeFifth k) (nome k) n ^ 2 -
              6 * thetaParam theta4 (nomeFifth k) (nome k) n + 1 ≠ 0) ∧
          ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootII c k n)) =
            Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C (c : ℂ)) := by
  sorry

end OMA.S_mo_481673
