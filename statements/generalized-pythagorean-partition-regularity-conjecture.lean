import Mathlib

/-!
# Generalized Pythagorean partition regularity for multiplicative actions

Source: https://arxiv.org/abs/2508.09778 (Conjecture 2, the ergodic variant of Conjecture 1,
in the latest revision v3)

Frantzikinakis and Mountakis call `(a, b, c) ∈ ℕ³` a *Rado triple* if `a = c`, `b = c` or
`a + b = c`, where `ℕ = {1, 2, …}`. A *multiplicative action* is a quadruple `(X, 𝒳, μ, T_n)`
where `(X, 𝒳, μ)` is a probability space and, for `n ∈ ℕ`, the transformations `T_n : X → X`
are invertible and measure-preserving, have measurable inverses, and satisfy `T_1 = id` and
`T_m ∘ T_n = T_{mn}` for all `m, n ∈ ℕ`.

Conjecture 2: Let `(a, b, c)` be a Rado triple. Then for every multiplicative action
`(X, 𝒳, μ, T_n)` and every set `A ∈ 𝒳` with `X = ⋃_{j=1}^k T_j⁻¹ A` for some `k ∈ ℕ`, there
exist distinct `x, y, z ∈ ℕ` such that `μ(T_x⁻¹ A ∩ T_y⁻¹ A ∩ T_z⁻¹ A) > 0` and
`a x² + b y² = c z²`.

The appendix of the paper shows that this is equivalent to the sufficiency half of its
Conjecture 1: for a Rado triple, `a x² + b y² = c z²` is partition regular (every finite
partition of `ℕ` has a cell containing distinct `x, y, z` that solve it).

Conventions:
- The paper's `ℕ = {1, 2, …}` is `ℕ+` throughout: the coefficients `a, b, c`, the index `n` of
  `T n`, the covering bound `k` and the solutions `x, y, z`. The equation is checked in `ℕ`
  after casting; it involves no subtraction or division.
- The probability space is a type `X` in an arbitrary universe with a `MeasurableSpace` (the
  σ-algebra `𝒳`) and a measure `μ` with `IsProbabilityMeasure μ`; `A ∈ 𝒳` is `MeasurableSet A`.
- Measure-preserving is Mathlib's `MeasurePreserving (T n) μ μ` (`T n` is measurable and the
  push-forward of `μ` under it is `μ`). Invertible with measurable inverse: some measurable
  `S : X → X` is a two-sided inverse of `T n` (`Function.LeftInverse S (T n)` and
  `Function.RightInverse S (T n)`), everywhere on `X`, not only up to null sets.
- `T 1 = id` and `T m ∘ T n = T (m * n)` hold everywhere, as in the definition.
- The covering `X = ⋃_{j=1}^k T_j⁻¹ A` is `Set.univ = ⋃ j ∈ Finset.Icc 1 k, T j ⁻¹' A`,
  exactly (not up to a null set), as in the conjecture.
- Distinct means pairwise distinct. Measures take values in `ℝ≥0∞`, so `> 0` is `0 < μ (…)`.
- The conjecture is stated as the positive claim, for every Rado triple at once.
- The site's summary of the problem drops invertibility and `T_1 = id`; the paper's definition
  has them in every revision, so they are kept here. The v3 appendix proves the equivalence with
  partition regularity both for all (possibly non-invertible) actions and for invertible ones,
  so this choice does not change the conjecture.

Not stated here: Conjecture 1 itself (the partition-regularity form, whose necessity half is
known), and the appendix variant in which the covering holds only up to a null set.

Credit: @cenyejinxi
-/

namespace OMA.S_generalized_pythagorean_partition_regularity_conjecture

/-- `(a, b, c)` is a Rado triple: `a = c`, `b = c`, or `a + b = c`. -/
def IsRadoTriple (a b c : ℕ+) : Prop :=
  a = c ∨ b = c ∨ a + b = c

/-- `T` is a multiplicative action on the probability space `(X, μ)`: every `T n` is
measure-preserving and invertible with a measurable inverse, `T 1 = id`, and
`T m ∘ T n = T (m * n)` for all `m n`. -/
def IsMultiplicativeAction {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (T : ℕ+ → X → X) : Prop :=
  (∀ n, MeasureTheory.MeasurePreserving (T n) μ μ) ∧
    (∀ n, ∃ S : X → X, Measurable S ∧ Function.LeftInverse S (T n) ∧
      Function.RightInverse S (T n)) ∧
    T 1 = id ∧
    ∀ m n, T m ∘ T n = T (m * n)

theorem main :
    ∀ a b c : ℕ+, IsRadoTriple a b c →
      ∀ (X : Type*) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
        [MeasureTheory.IsProbabilityMeasure μ] (T : ℕ+ → X → X),
        IsMultiplicativeAction μ T →
        ∀ A : Set X, MeasurableSet A →
          (∃ k : ℕ+, Set.univ = ⋃ j ∈ Finset.Icc 1 k, T j ⁻¹' A) →
          ∃ x y z : ℕ+, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
            0 < μ (T x ⁻¹' A ∩ T y ⁻¹' A ∩ T z ⁻¹' A) ∧
            (a : ℕ) * (x : ℕ) ^ 2 + (b : ℕ) * (y : ℕ) ^ 2 = (c : ℕ) * (z : ℕ) ^ 2 := by
  sorry

end OMA.S_generalized_pythagorean_partition_regularity_conjecture
