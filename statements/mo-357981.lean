import Mathlib

/-!
# Classification of Euclidean-invariant measures?

Source: https://mathoverflow.net/questions/357981
Credit: @pankajarm
What is stated: For every dimension `n : ℕ` and every Borel measure `μ` on `ℝ^n`
(`EuclideanSpace ℝ (Fin n)`) invariant under all Euclidean isometries, there exist a gauge
function `φ : ℝ≥0 → ℝ≥0∞` and an isometry-invariant collection `𝒞` of Borel subsets of `ℝ^n`
such that `μ A = hausdorffGauge φ 𝒞 A` for every Borel set `A`, where `hausdorffGauge φ 𝒞 A`
is the `(φ, 𝒞)`-Hausdorff measure `lim_{δ → 0+} inf { ∑ φ(diam C) | C ∈ s ⊆ 𝒞, diam C < δ, A ⊆ ⋃ s }`.
Reading choices: Question 2 asks whether every isometry-invariant Borel measure on `ℝ^n` is
given by the `(φ, 𝒞)`-Hausdorff measure for a suitable gauge function `φ : [0, ∞) → [0, ∞]`
and a suitable collection `𝒞 ⊆ Borel(ℝ^n)`. Following the prompt's remark about Hirst's
example, suitable is read as requiring every `C ∈ 𝒞` to be Borel measurable and `𝒞` to be
invariant under all Euclidean isometries (`EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)`).
Because `hausdorffApprox φ 𝒞 δ A` increases as `δ → 0+`, its limit as `δ → 0+` in `[0, ∞]` is
expressed as `⨆ (δ : ℝ) (_ : 0 < δ), hausdorffApprox φ 𝒞 δ A`. Covers are countable subsets
`s ⊆ 𝒞` with `Metric.ediam C < ENNReal.ofReal δ` (which enforces boundedness and `diam C < δ`).
Asks left out: The open-ended classification question (Question 1), regularity variants
(Question 3), and universal scaling laws (Question 4).
How it is settled: Proved (affirmative answer to Question 2). Let `a = μ {0}` (so `μ {x} = a`
for all `x` by translation invariance). If `a = ∞`, take `𝒞 = ∅`. If `0 < a < ∞`, take
`φ = const a` and `𝒞 = {{x}}`. If `a = 0` and `n ≥ 1`, take `φ(r) = r^(n+1)` and
`𝒞 = {C nonempty, bounded, Borel | μ C ≤ (diam C)^(n+1)}`; the lower bound follows from
countable subadditivity of `μ`, while the upper bound partitions bounded finite-measure sets
into `k^n` half-open cubes of diameter `r = √n · 2L / k`, splits each cube piece using the
intermediate value property for finite atomless Borel measures on `ℝ^n` (proved by induction
on `n`), adjoins two opposite cube corners to fix diameter `r`, and lets `k → ∞`.
-/

namespace OMA.S_mo_357981

open MeasureTheory
open scoped ENNReal NNReal

noncomputable def hausdorffApprox {n : ℕ} (φ : ℝ≥0 → ℝ≥0∞)
    (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n)))) (δ : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (s : Set (Set (EuclideanSpace ℝ (Fin n)))) (_ : s.Countable) (_ : s ⊆ 𝒞)
    (_ : ∀ C ∈ s, Metric.ediam C < ENNReal.ofReal δ) (_ : A ⊆ ⋃ C ∈ s, C),
    ∑' C : s, φ (Metric.ediam C.1).toNNReal

noncomputable def hausdorffGauge {n : ℕ} (φ : ℝ≥0 → ℝ≥0∞)
    (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n))))
    (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), hausdorffApprox φ 𝒞 δ A

theorem main :
    ∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))),
      (∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
        (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A → μ (Λ '' A) = μ A) →
      ∃ (φ : ℝ≥0 → ℝ≥0∞) (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n)))),
        (∀ C ∈ 𝒞, MeasurableSet C) ∧
        (∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
          (C : Set (EuclideanSpace ℝ (Fin n))), C ∈ 𝒞 → Λ '' C ∈ 𝒞) ∧
        ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
          μ A = hausdorffGauge φ 𝒞 A := by
  sorry

end OMA.S_mo_357981
