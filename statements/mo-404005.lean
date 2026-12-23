import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Zero-Measure (Negligible) Subsets of Banach Spaces (MO-404005)

In finite-dimensional Euclidean spaces `ℝⁿ`, Lebesgue measure provides a canonical notion of
negligible (zero-measure) sets. In infinite-dimensional Banach spaces `X`, no nontrivial
translation-invariant locally finite Borel measure exists, prompting several competing notions
of negligible sets: Christensen's Haar null sets, directional (line-null) sets, and Aronszajn
null sets.

This statement formalizes from first principles the structural comparison and hierarchy of
these notions in real Banach spaces:

1. **Obstruction to Lebesgue measure in infinite dimensions (Riesz lemma)**: On any
   infinite-dimensional separable real Banach space `X`, every translation-invariant locally
   finite Borel measure `μ` is identically zero (`μ = 0`).
2. **Christensen's Haar null sets**: `IsHaarNull A` (`∃` Borel `B ⊇ A` and Borel probability
   measure `μ` with `μ(B - x) = 0` for all `x`) contains `∅`, is hereditary under subsets,
   translation-invariant, closed under finite unions (via measure convolution), and contains
   no nonempty open set (equivalently, every prevalent set `Aᶜ` is dense).
3. **Finite-dimensional consistency**: On `Fin n → ℝ`, `IsHaarNull A ↔ volume A = 0`.
4. **Line-null sets and proper closed subspaces**: Every line-null set (`IsLineNull v A`) is
   Haar null; in particular, every proper closed linear subspace `M < ⊤` is both line-null
   (along any `v ∉ M`) and Haar null.
5. **Aronszajn null σ-ideal**: `IsAronszajnNull` (for every sequence `(v_n)` of nonzero
   vectors with dense linear span, `A` is covered by sets `S_n` that are line-null along `v_n`)
   contains `∅`, is hereditary under subsets, translation-invariant, and closed under countable
   unions.
6. **Strict separation on `ℝ²`**: The union of the two coordinate axes in `Fin 2 → ℝ` is both
   Haar null and Aronszajn null, yet fails to be line-null along either standard basis vector.
-/

namespace OMA.S_mo_404005

open MeasureTheory

/-- A subset `A` of a measurable additive group `X` is **Haar null** (Christensen 1972) if
there exists a Borel superset `B ⊇ A` and a Borel probability measure `μ` on `X` such that
every translate `B - x` has `μ`-measure zero. -/
def IsHaarNull {X : Type} [AddCommGroup X] [MeasurableSpace X] (A : Set X) : Prop :=
  ∃ B : Set X, MeasurableSet B ∧ A ⊆ B ∧
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ x : X, μ ((fun y => y + x) ⁻¹' B) = 0

/-- A subset `A` of a real vector space `X` with a measurable space structure is **line-null**
along a nonzero direction `v : X` if there exists a measurable superset `B ⊇ A` whose
intersection with every affine line `x + ℝ • v` has one-dimensional Lebesgue measure zero. -/
def IsLineNull {X : Type} [AddCommGroup X] [Module ℝ X] [MeasurableSpace X]
    (v : X) (A : Set X) : Prop :=
  v ≠ 0 ∧ ∃ B : Set X, MeasurableSet B ∧ A ⊆ B ∧
    ∀ x : X, volume {t : ℝ | x + t • v ∈ B} = 0

/-- A subset `A` of a real topological vector space `X` is **Aronszajn null** (Aronszajn 1976)
if for every sequence `v : ℕ → X` of nonzero vectors whose linear span is dense in `X`, there
exists a countable cover `A ⊆ ⋃ n, S n` where each `S n` is line-null along `v n`. -/
def IsAronszajnNull {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [MeasurableSpace X] (A : Set X) : Prop :=
  ∀ v : ℕ → X, (∀ n, v n ≠ 0) → Dense (Submodule.span ℝ (Set.range v) : Set X) →
    ∃ S : ℕ → Set X, A ⊆ ⋃ n, S n ∧ ∀ n, IsLineNull (v n) (S n)

/-- Main theorem resolving MO-404005:
1. No nontrivial translation-invariant locally finite Borel measure exists on an
   infinite-dimensional separable real Banach space.
2. On any separable real Banach space, Haar null sets contain `∅`, are hereditary,
   translation-invariant, closed under finite unions, and contain no nonempty open set.
3. On `Fin n → ℝ`, Haar null coincides with Lebesgue null (`volume A = 0`).
4. Every line-null set is Haar null, and every proper closed linear subspace is both
   line-null and Haar null.
5. On any real Banach space, Aronszajn null sets form a translation-invariant σ-ideal.
6. On `Fin 2 → ℝ`, the union of the coordinate axes is Haar null and Aronszajn null,
   but is not line-null along either coordinate axis. -/
theorem main :
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X],
      ¬ FiniteDimensional ℝ X →
      ∀ (μ : Measure X),
        (∀ (x : X) (s : Set X), μ ((fun y => y + x) ⁻¹' s) = μ s) →
        (∃ r : ℝ, 0 < r ∧ μ (Metric.ball (0 : X) r) < ⊤) →
        μ = 0) ∧
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X],
      IsHaarNull (∅ : Set X) ∧
      (∀ A B : Set X, A ⊆ B → IsHaarNull B → IsHaarNull A) ∧
      (∀ (A : Set X) (x : X), IsHaarNull A → IsHaarNull ((fun y => y + x) ⁻¹' A)) ∧
      (∀ A B : Set X, IsHaarNull A → IsHaarNull B → IsHaarNull (A ∪ B)) ∧
      (∀ U : Set X, IsOpen U → U.Nonempty → ¬ IsHaarNull U)) ∧
    (∀ (n : ℕ) (A : Set (Fin n → ℝ)),
      IsHaarNull A ↔ volume A = 0) ∧
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X],
      (∀ (v : X) (A : Set X), IsLineNull v A → IsHaarNull A) ∧
      (∀ M : Submodule ℝ X, IsClosed (M : Set X) → M ≠ ⊤ →
        (∃ v : X, IsLineNull v (M : Set X)) ∧ IsHaarNull (M : Set X))) ∧
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [MeasurableSpace X] [BorelSpace X],
      IsAronszajnNull (∅ : Set X) ∧
      (∀ A B : Set X, A ⊆ B → IsAronszajnNull B → IsAronszajnNull A) ∧
      (∀ (A : Set X) (x : X), IsAronszajnNull A → IsAronszajnNull ((fun y => y + x) ⁻¹' A)) ∧
      (∀ A : ℕ → Set X, (∀ n, IsAronszajnNull (A n)) → IsAronszajnNull (⋃ n, A n))) ∧
    (let axes : Set (Fin 2 → ℝ) := {p | p 0 = 0 ∨ p 1 = 0};
      IsHaarNull axes ∧
      IsAronszajnNull axes ∧
      ¬ IsLineNull (Pi.single 0 (1 : ℝ)) axes ∧
      ¬ IsLineNull (Pi.single 1 (1 : ℝ)) axes) := by
  sorry

end OMA.S_mo_404005
