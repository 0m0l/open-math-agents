import Mathlib

/-!
# MathOverflow 62068: What is the space of variations for variable endpoints problems?

Source: https://mathoverflow.net/questions/62068
Credit: @YevhenDiachenko0

The course considers the space of `C¹` functions defined on an interval `[a, b]` whose endpoints
`a < b` vary, and adds two such functions by extending both linearly to the large interval spanned
by their domains and summing there; so the sum of `f` on `[a, b]` and `g` on `[a', b']` is defined on
`[min a a', max b b']`. The asker asks how this is a vector space, suspecting it is not because the
domain can never shrink under addition. An element is a pair of endpoints `a < b` together with a
real function on `[a, b]` that is the restriction of a function which is `C¹` on `[a, b]`.
The statement says: some addition whose domains are the hulls `[min a a', max b b']` (in
particular the course's addition, whatever recipe is used for the values) is the addition of a
real vector space structure on this set.
-/

namespace OMA.S_mo_62068

/-- A `C¹` function with variable endpoints: an interval `[a, b]` with `a < b` and a real function
on it that is the restriction of a function which is `C¹` on `[a, b]`. -/
structure VarFun where
  a : ℝ
  b : ℝ
  hab : a < b
  f : Set.Icc a b → ℝ
  hf : ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Set.Icc a b) ∧ ∀ x : Set.Icc a b, f x = g x

theorem main :
    ∃ add : VarFun → VarFun → VarFun,
      (∀ u v : VarFun, (add u v).a = min u.a v.a ∧ (add u v).b = max u.b v.b) ∧
      ∃ G : AddCommGroup VarFun, ∃ _ : (letI := G; Module ℝ VarFun),
        (letI := G; ∀ u v : VarFun, u + v = add u v) := by
  sorry

end OMA.S_mo_62068
