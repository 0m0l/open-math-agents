import Mathlib.Data.ENNReal.Inv

namespace OMA.S_arxiv_2605_05557

open scoped ENNReal

/-- The budget for a path is the supremum of the slice resources, and its
cost is swept area. Composition models concatenation. -/
structure PathSystem (X : Type*) where
  Path : X → X → Type*
  budget : {x y : X} → Path x y → ℝ≥0∞
  area : {x y : X} → Path x y → ℝ≥0∞
  concat : {x y z : X} → Path x y → Path y z → Path x z
  concat_budget : ∀ {x y z : X} (p : Path x y) (q : Path y z),
    budget (concat p q) = max (budget p) (budget q)
  concat_area : ∀ {x y z : X} (p : Path x y) (q : Path y z),
    area (concat p q) = area p + area q

noncomputable def sweptDistance {X : Type*} (S : PathSystem X) (a : ℝ≥0∞)
    (x y : X) : ℝ≥0∞ :=
  ⨅ p : {p : S.Path x y // S.budget p ≤ a}, S.area p.1

/-- Ozawa, Proposition 11.1. Whole-path simulations transport the filtered
swept-area cost in both directions, with endpoint connector costs in the
reverse direction. -/
theorem main : ∀ {X Y : Type*} (S : PathSystem X) (T : PathSystem Y)
    (F : X → Y) (forward : ∀ {x y : X}, S.Path x y → T.Path (F x) (F y))
    (ε η scale : ℝ≥0∞) (scale_pos : scale ≠ 0) (scale_finite : scale ≠ ∞)
    (forwardBudget : ∀ {x y : X} (p : S.Path x y),
      T.budget (forward p) ≤ S.budget p + ε)
    (forwardArea : ∀ {x y : X} (p : S.Path x y),
      T.area (forward p) ≤ scale * S.area p + η)
    (a : ℝ≥0∞) (x y : X),
    (sweptDistance T (a + ε) (F x) (F y) ≤ scale * sweptDistance S a x y + η) ∧
    ∀ (G : Y → X) (backward : ∀ {x y : Y}, T.Path x y → S.Path (G x) (G y))
      (η' scale' : ℝ≥0∞) (scale'_pos : scale' ≠ 0) (scale'_finite : scale' ≠ ∞)
      (backwardBudget : ∀ {x y : Y} (p : T.Path x y),
        S.budget (backward p) ≤ T.budget p + ε)
      (backwardArea : ∀ {x y : Y} (p : T.Path x y),
        S.area (backward p) ≤ scale' * T.area p + η')
      (resource : X → ℝ≥0∞) (ax : resource x ≤ a) (ay : resource y ≤ a)
      (κx κy : ℝ≥0∞) (px : S.Path x (G (F x))) (py : S.Path (G (F y)) y)
      (bx : S.budget px ≤ resource x + 2 * ε) (by' : S.budget py ≤ resource y + 2 * ε)
      (cx : S.area px ≤ κx) (cy : S.area py ≤ κy),
      sweptDistance S (a + 2 * ε) x y ≤
        scale' * sweptDistance T (a + ε) (F x) (F y) + η' + κx + κy := by
  sorry

end OMA.S_arxiv_2605_05557
