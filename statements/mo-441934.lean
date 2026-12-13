import Mathlib

/-!
# can we get a family of classifiers $\left\{f_n\right\}_{n \in N}$such that $\lim_{n->∞} (E_{(X_1, Y_1), ...,(X_n, Y_n) \sim \rho}[R(f_n)]-R(f_B))=0 $
Source: https://mathoverflow.net/questions/441934

QUESTION (in your own words): For a distribution `ρ` of pairs `(X, Y)` with `X ∈ ℝ^d` and
`Y ∈ {0,1,2}`, the risk of a classifier `f : ℝ^d → {0,1,2}` is `R(f) = P(f(X) ≠ Y)`, and
`f_B` is the Bayes classifier, the classifier of least risk. Is there a learning rule: a
sequence `f_n` where `f_n` is a classifier built only from training data
`(X_1,Y_1),…,(X_n,Y_n)` (and not from `ρ`), such that, for every `ρ`,
`E_{(X_i,Y_i) iid ∼ ρ}[R(f_n)] - R(f_B) → 0` as `n → ∞`?

ANSWER: Yes (universal consistency, in the spirit of Stone 1977). A histogram (partitioning)
rule works: fix a refining sequence of finite measurable partitions of `ℝ^d` that generates the
Borel σ-algebra; with `n` samples use the partition of index `k_n → ∞` (growing slowly, chosen
independently of `ρ`) and predict on each cell the label that occurs most often among the
training points in that cell.

HOW THE LEAN STATEMENT ENCODES IT:
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with its Borel σ-algebra; the labels `{0,1,2}` are `Fin 3`;
  `ρ` is an arbitrary probability measure on `ℝ^d × Fin 3`; `d` is arbitrary.
* `risk ρ f = ρ {(x, y) | f x ≠ y}` (as a real number) is `E_ρ[1_{f(X) ≠ Y}]`.
* `bayesRisk ρ` is the infimum of `risk ρ f` over all measurable classifiers `f`; this is
  exactly the risk `R(f_B)` of the Bayes classifier (which attains the infimum).
* A learning rule is `f : (n : ℕ) → (Fin n → ℝ^d × Fin 3) → ℝ^d → Fin 3`: `f n s` is the
  classifier built from the training sample `s = ((X_1,Y_1),…,(X_n,Y_n))`. It is fixed before
  `ρ` is chosen (the `∃ f` comes before `∀ ρ`), so it does not depend on `ρ`. We also ask that
  `(s, x) ↦ f n s x` is jointly measurable, so that the expectation is meaningful.
* The training sample is i.i.d. from `ρ`: its law is the product measure
  `Measure.pi (fun _ : Fin n => ρ)`, and the expected risk is the integral of
  `s ↦ risk ρ (f n s)` against it.
* The conclusion is `E[R(f_n)] - R(f_B) → 0` as `n → ∞`, for every `ρ`.

LITERATURE: this is the universal consistency of classification rules: Stone (1977) for
nearest-neighbour rules; Devroye, Györfi, Lugosi, "A Probabilistic Theory of Pattern
Recognition", Thm. 6.2 and Ch. 9 for partitioning rules. The MathOverflow page had no answer.
-/

namespace OMA.S_mo_441934

open MeasureTheory Filter Topology

/-- The risk `R(f) = P_{(X,Y) ∼ ρ}(f(X) ≠ Y)` of a classifier `f`. -/
noncomputable def risk {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d) × Fin 3))
    (f : EuclideanSpace ℝ (Fin d) → Fin 3) : ℝ :=
  (ρ {p | f p.1 ≠ p.2}).toReal

/-- The Bayes risk `R(f_B)`: the least risk of a measurable classifier. -/
noncomputable def bayesRisk {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d) × Fin 3)) : ℝ :=
  ⨅ f : {f : EuclideanSpace ℝ (Fin d) → Fin 3 // Measurable f}, risk ρ f.1

theorem main : ∀ d : ℕ,
    ∃ f : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d) × Fin 3) →
        EuclideanSpace ℝ (Fin d) → Fin 3,
      (∀ n, Measurable (Function.uncurry (f n))) ∧
      ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d) × Fin 3)) [IsProbabilityMeasure ρ],
        Tendsto (fun n => (∫ s, risk ρ (f n s) ∂(Measure.pi fun _ : Fin n => ρ)) - bayesRisk ρ)
          atTop (𝓝 0) := by
  sorry

end OMA.S_mo_441934
