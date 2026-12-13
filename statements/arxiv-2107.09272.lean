import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.Lex

namespace OMA.S_arxiv_2107_09272

/-- Zhao, arXiv:2107.09272v2, Proposition 4.2. An effective action of a
countable left-ordered group on the real line has a basepoint whose orbit
recovers the given order. The maps act by increasing order isomorphisms. -/
theorem main : ∀ (G : Type*) [Group G] [LinearOrder G] [Countable G],
    (∀ g : G, StrictMono (fun h : G => g * h)) →
    ∃ (ρ : G → ℝ ≃o ℝ) (N : ℝ),
      Function.Injective ρ ∧ (∀ x, ρ 1 x = x) ∧
      (∀ g h x, ρ (g * h) x = ρ g (ρ h x)) ∧
      ∀ g h, ρ g N < ρ h N ↔ g < h := by
  sorry

end OMA.S_arxiv_2107_09272
