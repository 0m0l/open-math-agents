import Mathlib

/-!
# Uniform occupation outside a ball for an SDE with locally Lipschitz drift

Source: https://mathoverflow.net/questions/388562
Credit: @shingokmg

The standard vector Brownian motion has independent standard real coordinates.
With additive noise, the equation is written pathwise with ordinary time integrals.
Local Lipschitz continuity gives pathwise uniqueness among continuous solutions
driven by the same path, so the existence hypothesis supplies continuous solutions
on the entire interval for every deterministic initial point and smooth forcing.
See @davidNbreslauer's Left to Solve note 867422 for a proposed counterexample.
-/

namespace OMA.S_mo_388562

open MeasureTheory ProbabilityTheory
open scoped NNReal

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Independent standard Brownian motions in the coordinate directions. -/
def IsVectorBrownian {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (W : ℝ≥0 → Ω → E d) : Prop :=
  (∀ i : Fin d, IsBrownianReal (fun t ω => W t ω i) P) ∧
    iIndepFun (fun (i : Fin d) (ω : Ω) (t : ℝ≥0) => W t ω i) P

/-- A jointly measurable solution of the pathwise integral equation on `[0, 1]`. -/
def IsSolution {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (W : ℝ≥0 → Ω → E d) (drift : E d → E d)
    (x : E d) (f : ℝ → E d) (X : ℝ → Ω → E d) : Prop :=
  Measurable (Function.uncurry X) ∧
    ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        X t ω = x + (∫ s in (0 : ℝ)..t, drift (X s ω)) +
          (∫ s in (0 : ℝ)..t, f s) + W t.toNNReal ω

theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → E d) (drift : E d → E d),
      IsVectorBrownian P W → LocallyLipschitz drift →
      (∀ (x : E d) (f : ℝ → E d), ContDiffOn ℝ ⊤ f (Set.Icc 0 1) →
        ∃ X, IsSolution P W drift x f X) →
      ∀ R : ℝ, 0 < R → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        ∀ (x : E d) (f : ℝ → E d), ContDiffOn ℝ ⊤ f (Set.Icc 0 1) →
        ∀ X, IsSolution P W drift x f X →
          a ≤ (P {ω | b ≤ ∫ t in (0 : ℝ)..1, if R < ‖X t ω‖ then (1 : ℝ) else 0}).toReal := by
  sorry

end OMA.S_mo_388562
