import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Matrix.Mul

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_471281

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
def euclidSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (v i) ^ 2

/-- Squared Frobenius norm of a `d × m` real matrix. -/
def frobSq {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin m, (A i j) ^ 2

/-- A filtration `ℱ` on `(Ω, mΩ, ℙ)` satisfies the usual conditions if each `ℱ t ≤ mΩ`,
`ℱ` is monotone, right-continuous, and `ℱ 0` contains all `ℙ`-null sets. -/
structure UsualConditions {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω)
    (ℱ : ℝ → MeasurableSpace Ω) : Prop where
  le : ∀ t : ℝ, ℱ t ≤ mΩ
  mono : ∀ s t : ℝ, s ≤ t → ℱ s ≤ ℱ t
  right_continuous : ∀ t : ℝ, ℱ t = ⨅ u > t, ℱ u
  complete : ∀ s : Set Ω, ℙ s = 0 → MeasurableSet[ℱ 0] s

/-- An `m`-dimensional `ℱ`-Brownian motion on `(Ω, mΩ, ℙ)`. -/
structure IsBrownianMotion {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (ℱ : ℝ → MeasurableSpace Ω) (m : ℕ) (B : ℝ → Ω → (Fin m → ℝ)) : Prop where
  zero : ∀ ω, B 0 ω = 0
  continuous_paths : ∀ ω, Continuous (fun t => B t ω)
  adapted : ∀ t : ℝ, 0 ≤ t → Measurable[ℱ t] (B t)
  indep_increments : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) ℙ
  integrable_increment_mul : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ j k : Fin m,
    Integrable (fun ω => (B t ω j - B s ω j) * (B t ω k - B s ω k)) ℙ
  mean_zero : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ j : Fin m,
    ∫ ω, (B t ω j - B s ω j) ∂ℙ = 0
  cov_increment : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ j k : Fin m,
    ∫ ω, (B t ω j - B s ω j) * (B t ω k - B s ω k) ∂ℙ = if j = k then t - s else 0

/-- A deterministic piecewise-constant integrand on `[0, T]` taking values in `d × m` matrices. -/
structure SimpleIntegrand (T : ℝ) (d m : ℕ) where
  pieces : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)
  valid : ∀ p ∈ pieces, 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ T

/-- Pointwise evaluation of a deterministic simple integrand as a sum of `M · 1_{(a, b]}`. -/
noncomputable def SimpleIntegrand.eval {T : ℝ} {d m : ℕ} (g : SimpleIntegrand T d m) (s : ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  (g.pieces.map fun p => if p.1 < s ∧ s ≤ p.2.1 then p.2.2 else 0).sum

/-- Elementary Itô integral of a deterministic simple integrand up to time `t`. -/
noncomputable def SimpleIntegrand.itoSum {Ω : Type*} {T : ℝ} {d m : ℕ}
    (g : SimpleIntegrand T d m) (B : ℝ → Ω → (Fin m → ℝ)) (t : ℝ) (ω : Ω) : Fin d → ℝ :=
  (g.pieces.map fun p => p.2.2.mulVec (B (min t p.2.1) ω - B (min t p.1) ω)).sum

/-- `Z` is the Itô (Wiener) integral `∫₀ᵗ g(s) dB_s` in `L²(ℙ)`: `Z` is square-integrable,
and for every sequence of deterministic simple integrands `g_n → g` in `L²([0, t])`,
the elementary Itô sums `I(g_n, t)` converge to `Z` in `L²(ℙ)`. -/
def IsItoIntegral {Ω : Type*} [MeasurableSpace Ω] (T : ℝ) {d m : ℕ}
    (B : ℝ → Ω → (Fin m → ℝ)) (ℙ : Measure Ω)
    (g : ℝ → Matrix (Fin d) (Fin m) ℝ) (t : ℝ) (Z : Ω → (Fin d → ℝ)) : Prop :=
  Integrable (fun ω => euclidSq (Z ω)) ℙ ∧
  ∀ g_n : ℕ → SimpleIntegrand T d m,
    Filter.Tendsto
      (fun n => ∫ s in Set.Icc 0 t, frobSq ((g_n n).eval s - g s) ∂volume)
      Filter.atTop (nhds 0) →
    Filter.Tendsto
      (fun n => ∫ ω, euclidSq ((g_n n).itoSum B t ω - Z ω) ∂ℙ)
      Filter.atTop (nhds 0)

/-- For any bounded uniformly elliptic measurable matrix field `σ : [0, T] × ℝᵈ → ℝᵈˣᵐ` and any
`m`-dimensional `ℱ`-Brownian motion `B` on a filtered probability space satisfying the usual
conditions, the parameter-dependent Itô integral `F(t, x, ·) = x + ∫₀ᵗ σ(s, x) dB_s` admits
a version `F : [0, T] × ℝᵈ × Ω → ℝᵈ` that is jointly measurable with respect to the product
`σ`-algebra `ℬ([0, T]) ⊗ ℬ(ℝᵈ) ⊗ 𝒜`, `ℱ`-adapted, and `ℙ`-a.s. continuous in `t` for every `x`. -/
theorem main :
    ∀ {T : ℝ} (_ : 0 < T) {d m : ℕ}
      (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
      (_ : ∀ (i : Fin d) (j : Fin m), Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
      (_ : ∃ C : ℝ, 0 < C ∧ ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
        (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
        ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
      {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (ℱ : ℝ → MeasurableSpace Ω) (_ : UsualConditions ℙ ℱ)
      (B : ℝ → Ω → (Fin m → ℝ)) (_ : IsBrownianMotion ℙ ℱ m B),
    ∃ F : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Ω → (Fin d → ℝ),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω => F p.1 p.2.1 p.2.2) ∧
      (∀ (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ), Measurable[ℱ t.1] (fun ω => F t x ω)) ∧
      (∀ x : Fin d → ℝ, ∀ᵐ ω ∂ℙ, Continuous (fun t : Set.Icc (0 : ℝ) T => F t x ω)) ∧
      (∀ (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ),
        IsItoIntegral T B ℙ (fun s => if hs : s ∈ Set.Icc 0 T then σ ⟨s, hs⟩ x else 0)
          t.1 (fun ω => F t x ω - x)) := by
  sorry

end OMA.S_mo_471281
