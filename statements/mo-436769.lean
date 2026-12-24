import Mathlib

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace OMA.S_mo_436769
namespace DD

/-- The driftless geometric Brownian motion in exponential form. -/
def price (σ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (σ * w t - σ^2 * (t : ℝ) / 2)

def peak (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := sSup (f '' Icc 0 t)
def hit (f : ℝ≥0 → ℝ) (a : ℝ) : Set ℝ≥0 := {t | 0 < t ∧ peak f t - f t = a}

/-- Strict joint CDF event on the finite part. Empty hit sets are excluded. -/
def below (f : ℝ≥0 → ℝ) (a : ℝ) (T : ℝ≥0) (x : ℝ) : Prop :=
  (hit f a).Nonempty ∧ sInf (hit f a) < T ∧ f (sInf (hit f a)) < x

/-- Enumerate candidate horizons and upper barriers. -/
def box (l : ℕ) := denseSeq (ℝ≥0 × ℝ) l
def grid (i : ℕ) := denseSeq ℝ≥0 i
def sample (l i : ℕ) := min (grid i) (box l).1

/-- Finite test. The drawdown tolerance tends to zero from above. -/
def test (a : ℝ) (T : ℝ≥0) (x : ℝ) (L n m : ℕ) (f : ℝ≥0 → ℝ) : Prop :=
  ∃ l ≤ L, (box l).1 < T ∧ (box l).2 < x + a ∧
    (∀ k ≤ n, f (sample l k) ≤ (box l).2) ∧
    ∃ i ≤ m, ∃ j ≤ m,
      a - 1 / ((n : ℝ) + 1) < f (min (sample l i) (sample l j)) - f (sample l j)

def times (L n m : ℕ) : Finset ℝ≥0 :=
  (Finset.range (L+1)).biUnion fun l =>
    (Finset.range (max n m + 1)).image (sample l)

def extend (I : Finset ℝ≥0) (z : I → ℝ) (t : ℝ≥0) : ℝ :=
  if h : t ∈ I then z ⟨t,h⟩ else 0

def gaussianTest (σ a : ℝ) (T : ℝ≥0) (x : ℝ) (L n m : ℕ) : ℝ≥0∞ :=
  BrownianReal.projectiveFamily (times L n m)
    {z | test a T x L n m (price σ (extend (times L n m) z))}

def cdf (σ a : ℝ) (T : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ⨆ L : ℕ, ⨅ n : ℕ, ⨆ m : ℕ, gaussianTest σ a T x L n m

end DD
open DD

/-- Joint law of first drawdown time and stopped price, with a cemetery
atom for τ = ∞. Only finite centered Gaussian integrals enter the RHS. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P →
    ∀ σ a : ℝ, 0 < σ → 0 < a →
    (∀ (T : ℝ≥0) (x : ℝ),
      NullMeasurableSet {ω | below (price σ (W · ω)) a T x} P ∧
      P {ω | below (price σ (W · ω)) a T x} = DD.cdf σ a T x) ∧
    P {ω | hit (price σ (W · ω)) a = ∅} =
      1 - ⨆ k : ℕ, DD.cdf σ a k k := by sorry

end OMA.S_mo_436769
