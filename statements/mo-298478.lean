import Mathlib

/-!
# The compact-subset Lipschitz extension property of C(K)
Source: https://mathoverflow.net/questions/298478

QUESTION: call a metric space X a c-Lipschitz comp-extensor if every Lipschitz self-map
f : A → A of a compact subset A ⊆ X extends to a self-map of X with Lipschitz constant at most
c · Lip(f). For a compact metrizable space K, is the real Banach space C(K) (supremum norm) a
1-Lipschitz comp-extensor (or at least a (1+ε)-Lipschitz comp-extensor)?

ANSWER: yes, with constant 1. For y ∈ C(K) and k ∈ K put
F(y)(k) = min_{a ∈ A} (f(a)(k) + L · ‖y - a‖) (a pointwise McShane extension). The minimum is
continuous in k because it minimizes a jointly continuous function over the compact set A, each
coordinate is L-Lipschitz in y, and F agrees with f on A. Constant 1 implies the weaker
constants in the parenthetical.

ENCODING: K is a compact metric space (a compact metrizable space with a chosen metric; the sup
metric on C(K, ℝ) does not depend on the choice). A is a compact set of C(K, ℝ) with the
inherited metric, f : A → A is the self-map with Lipschitz bound L, and the extension F agrees
with f on A under the inclusion A → C(K, ℝ). There is no answer on the page; a comment there
predicts a positive answer by a different route (injectivity for compact operators).
-/

namespace OMA.S_mo_298478

variable {K : Type*} [MetricSpace K] [CompactSpace K]

theorem main :
    ∀ (A : Set C(K, ℝ)) (f : A → A) (L : NNReal),
      IsCompact A → LipschitzWith L f →
      ∃ F : C(K, ℝ) → C(K, ℝ), LipschitzWith L F ∧
        ∀ a : A, F a = (f a : C(K, ℝ)) := by
  sorry

end OMA.S_mo_298478
