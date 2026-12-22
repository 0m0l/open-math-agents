import Mathlib

/-!
# Density of Strictly Ergodic Measures in the d-bar Topology

Problem: `mo-85984`
Reference: https://mathoverflow.net/questions/85984

On the full two-sided shift `X = {0, 1}^ℤ` (`ℤ → Bool`) with left shift `σ(x)_n = x_{n+1}`:
- A shift-invariant Borel probability measure `μ` is strictly ergodic if its topological
  support is uniquely ergodic (i.e., `μ` is the unique shift-invariant Borel probability
  measure supported on `supp(μ)`).
- Ornstein's `d̄`-metric between two shift-invariant Borel probability measures `μ, ν` is
  `d̄(μ, ν) = inf_{λ ∈ J(μ, ν)} λ({(x, y) | x 0 ≠ y 0})`, where `J(μ, ν)` is the set of
  `(σ × σ)`-invariant Borel probability measures on `X × X` with marginals `μ` and `ν`.

Question: Are strictly ergodic measures dense in the set of ergodic shift-invariant Borel
probability measures on `{0, 1}^ℤ` in the `d̄`-metric?
-/

namespace OMA.S_mo_85984

open MeasureTheory

/-- The left shift on the full two-sided two-symbol shift `{0, 1}^ℤ`. -/
def leftShift (x : ℤ → Bool) : ℤ → Bool :=
  fun n => x (n + 1)

/-- The topological support of a Borel measure `μ` on `{0, 1}^ℤ`. -/
def measureSupport (μ : Measure (ℤ → Bool)) : Set (ℤ → Bool) :=
  {x | ∀ U : Set (ℤ → Bool), IsOpen U → x ∈ U → 0 < μ U}

/-- A shift-invariant Borel probability measure `μ` is strictly ergodic if its topological
support is uniquely ergodic: `μ` is the unique shift-invariant Borel probability measure
concentrated on `measureSupport μ`. -/
def IsStrictlyErgodic (μ : Measure (ℤ → Bool)) : Prop :=
  IsProbabilityMeasure μ ∧
  MeasurePreserving leftShift μ μ ∧
  ∀ ν : Measure (ℤ → Bool),
    IsProbabilityMeasure ν →
    MeasurePreserving leftShift ν ν →
    ν (measureSupport μ)ᶜ = 0 →
    ν = μ

/-- A joining of two shift-invariant probability measures `μ, ν` on `{0, 1}^ℤ` is a
`(σ × σ)`-invariant Borel probability measure `λ` on `{0, 1}^ℤ × {0, 1}^ℤ` whose marginals
are `μ` and `ν`. -/
def IsJoining (μ ν : Measure (ℤ → Bool)) (lam : Measure ((ℤ → Bool) × (ℤ → Bool))) : Prop :=
  IsProbabilityMeasure lam ∧
  MeasurePreserving (Prod.map leftShift leftShift) lam lam ∧
  lam.map Prod.fst = μ ∧
  lam.map Prod.snd = ν

/-- Ornstein's `d̄`-distance between two shift-invariant Borel probability measures `μ, ν`. -/
noncomputable def dBar (μ ν : Measure (ℤ → Bool)) : ℝ :=
  sInf {r : ℝ | ∃ lam : Measure ((ℤ → Bool) × (ℤ → Bool)),
    IsJoining μ ν lam ∧ r = (lam {p | p.1 0 ≠ p.2 0}).toReal}

theorem main :
    ∀ (μ : Measure (ℤ → Bool)) [IsProbabilityMeasure μ],
      Ergodic leftShift μ →
      ∀ ε : ℝ, 0 < ε →
        ∃ ν : Measure (ℤ → Bool), IsStrictlyErgodic ν ∧ dBar μ ν < ε := by
  sorry

end OMA.S_mo_85984
