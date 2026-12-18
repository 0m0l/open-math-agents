import Mathlib

/-!
# Squared-loss learning in an additive regression model

Source: https://mathoverflow.net/questions/342988
Regression construction: https://mathoverflow.net/a/346301

Let `X : Ω → ℝ^m` be measurable on a probability space. Let
`ε : Ω → ℝ^n` be measurable, independent of `X`, centered in each
coordinate, and have finite second moments. For each measurable
regression function `f : ℝ^m → ℝ^n`, set `Y_f = f(X) + ε`. The joint
law `P_f` of `(X, Y_f)` is a probability measure on `ℝ^m × ℝ^n`.
For each measurable candidate `g`, its expected squared Euclidean loss
under `P_f` equals the risk on the original space, and is the sum of
the noise risk and the expected squared distance from `g(X)` to
`f(X)`. In particular, `f` minimizes the risk in any class of
measurable functions that contains it.

Nonnegative integrals allow infinite risk for a candidate. They agree
with the real expectation when that expectation is finite.
-/

namespace OMA.S_mo_342988

open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Vec (d : ℕ) := Fin d → ℝ

def sqDist {n : ℕ} (a b : Vec n) : ℝ :=
  ∑ i, (a i - b i) ^ 2

noncomputable def modelLaw {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) (X : Ω → Vec m) (ε : Ω → Vec n)
    (f : Vec m → Vec n) : Measure (Vec m × Vec n) :=
  μ.map (fun ω => (X ω, f (X ω) + ε ω))

noncomputable def modelRisk {m n : ℕ} (P : Measure (Vec m × Vec n))
    (g : Vec m → Vec n) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (sqDist (g z.1) z.2) ∂P

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Vec m) (ε : Ω → Vec n)
    (hX : Measurable X) (hε : Measurable ε)
    (hindep : IndepFun X ε μ)
    (hsecond : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hcenter : ∀ i, (∫ ω, ε ω i ∂μ) = 0)
    (f : Vec m → Vec n) (hf : Measurable f),
    IsProbabilityMeasure (modelLaw μ X ε f) ∧
      ∀ (g : Vec m → Vec n), Measurable g →
        modelRisk (modelLaw μ X ε f) g =
          (∫⁻ ω, ENNReal.ofReal (sqDist (g (X ω)) (f (X ω) + ε ω)) ∂μ) ∧
        modelRisk (modelLaw μ X ε f) g =
          (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) +
          (∫⁻ ω, ENNReal.ofReal (sqDist (g (X ω)) (f (X ω))) ∂μ) ∧
        modelRisk (modelLaw μ X ε f) f ≤ modelRisk (modelLaw μ X ε f) g := by
  sorry

end OMA.S_mo_342988
