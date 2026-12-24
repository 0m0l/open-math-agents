import Mathlib

/-!
# Is the uniform law on every convex body in dimension d completely mixable with d+1 or more copies?

Source: R. Wang, Current open questions in complete mixability, https://arxiv.org/abs/1411.6190
(Open Problem 5, §2.5)
Problem: https://lefttosolve.com/p/finance-convex-body-complete-mixability
Credit: @nlhoahiep

Question, as the source states it: "Prove or disprove: for every d≥2, every compact convex K⊂ℝ^d
with nonempty interior and every n≥d+1, the uniform law U(K) is n-completely mixable. U(K): uniform
probability measure on K (normalised Lebesgue measure). For n≥2, U(K) is n-completely mixable if
there are random vectors X₁,…,X_n on one probability space, each with law U(K), with X₁+⋯+X_n almost
surely constant."

Conventions:
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with its Lebesgue measure `volume`; `U(K)` is
  `(volume K)⁻¹ • volume.restrict K` (a probability measure, as `0 < volume K < ∞` for a convex
  body).
* Random vectors `X₁, …, X_n` on one probability space are the same as a joint law: a probability
  measure `μ` on `Fin n → ℝ^d` (take `Ω = Fin n → ℝ^d` and `X_i` the coordinates; conversely take
  the law of `(X₁, …, X_n)`). Each `X_i` has law `U(K)`: the image of `μ` under the `i`-th
  coordinate is `U(K)`. The sum is almost surely constant: `μ`-a.e. `∑ x_i = s` for one `s`.

`main` states the positive answer. A convex body and an `n ≥ d + 1` with no such coupling disprove
it.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory

/-- The uniform probability measure on `K`. -/
noncomputable def uniformOn {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume K)⁻¹ • volume.restrict K

/-- `K` is a convex body: compact, convex, with nonempty interior. -/
def IsConvexBody {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- `ν` is `n`-completely mixable: some coupling of `n` copies of `ν` has an a.s. constant sum. -/
def CompletelyMixable {d : ℕ} (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ μ : Measure (Fin n → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
    (∀ i, μ.map (fun x => x i) = ν) ∧
    ∃ s : EuclideanSpace ℝ (Fin d), ∀ᵐ x ∂μ, ∑ i, x i = s

/-- The uniform law on a convex body in `ℝ^d` is `n`-completely mixable for every `n ≥ d + 1`. -/
theorem main :
    ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ), 2 ≤ d → IsConvexBody K →
      d + 1 ≤ n → CompletelyMixable n (uniformOn K) := by
  sorry

end OMA.S_finance_convex_body_complete_mixability
