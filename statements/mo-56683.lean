import Mathlib

/-! # When is taking an average (mean) an algebraic operation in the sense of monads?
https://mathoverflow.net/questions/56683

Weights add in a commutative monoid; their numerical sizes in the weighted-mean formula add in ℝ. Intermediate averages are taken only at nonzero numerical total weight.
-/
namespace OMA.S_mo_56683

noncomputable def mean (xs : List ℝ) : ℝ := xs.sum / xs.length

noncomputable def avg {A : Type*} [AddCommMonoid A] (s : A →+ ℝ) (xs : List (A × ℝ)) : A × ℝ :=
  let w := (xs.map Prod.fst).sum
  (w, (xs.map (fun p => s p.1 * p.2)).sum / s w)

theorem main : (∃ xss : List (List ℝ), xss ≠ [] ∧ (∀ xs ∈ xss, xs ≠ []) ∧ mean (xss.map mean) ≠ mean xss.flatten) ∧
  ∀ (A : Type*) [AddCommMonoid A] (s : A →+ ℝ),
    (∀ p : A × ℝ, s p.1 ≠ 0 → avg s [p] = p) ∧
    ∀ xss : List (List (A × ℝ)), (∀ xs ∈ xss, s (xs.map Prod.fst).sum ≠ 0) →
      avg s (xss.map (avg s)) = avg s xss.flatten := by sorry

end OMA.S_mo_56683
