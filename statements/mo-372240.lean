import Mathlib

/-!
# Periodic iterates of inverse trigonometric composites

Source: https://mathoverflow.net/questions/372240
Credit: @markbentzjr

The question considers functions built as finite compositions of trigonometric and inverse
trigonometric functions. Writing `f^[n]` for the `n`-fold iterate, it calls such a function
periodic when `f^[k+1](x) = f^[1](x)`, and asks in particular whether examples exist whose
period is greater than `2`.

The proposition below is the positive form of that explicit yes/no subquestion: some finite
composition of the standard trigonometric and inverse trigonometric functions has least
period strictly greater than `2` on a nondegenerate interval of real numbers.

## Conventions

* The primitive functions are the six direct trigonometric functions and the six corresponding
  inverse functions. Multiplication, addition, constants, and arbitrary algebraic operations
  are not part of the composition language.
* The functions are partial. Tangent and secant are undefined at zeros of cosine, cotangent
  and cosecant at zeros of sine, `arcsin` and `arccos` outside `[-1,1]`, and `arcsec` and
  `arccsc` outside `(-∞,-1] ∪ [1,∞)`.
* `arccot` uses the continuous branch with values in `(0,π)`:
  `arctan x⁻¹` for positive `x`, `arctan x⁻¹ + π` for negative `x`, and `π/2` at `0`.
* The equation for period `k` is required only when every relevant iterate is defined. The
  implementation strengthens this by requiring a common value as an actual `some y`, so both
  sides are defined throughout the entire natural domain of the composite.
* “Least period” is the least positive natural number `k` for which `f^[k+1] = f^[1]`
  throughout that natural domain. The source reserves period `0` informally for trivial
  identity-like examples and discards them; positivity is the consistent reading of its
  definition.
* To exclude examples whose domain is only a finite or otherwise degenerate set, the
  existential statement requires the natural domain to contain a nondegenerate closed
  interval.
-/

namespace OMA.S_mo_372240

/-- Finite composition expressions in the trigonometric and inverse-trigonometric language. -/
inductive TrigExpression : Type where
  | sine : TrigExpression
  | cosine : TrigExpression
  | tangent : TrigExpression
  | cotangent : TrigExpression
  | secant : TrigExpression
  | cosecant : TrigExpression
  | arcsine : TrigExpression
  | arccosine : TrigExpression
  | arctangent : TrigExpression
  | arccotangent : TrigExpression
  | arcsecant : TrigExpression
  | arccosecant : TrigExpression
  | comp : TrigExpression → TrigExpression → TrigExpression

/-- The principal `(0,π)` branch of inverse cotangent. -/
noncomputable def arccot (x : ℝ) : ℝ :=
  if x < 0 then Real.arctan (x⁻¹) + Real.pi
  else if x = 0 then Real.pi / 2
  else Real.arctan (x⁻¹)

/-- Partial evaluation of a trigonometric composition expression. The constructor
`comp f g` represents `f ∘ g`. -/
noncomputable def eval : TrigExpression → ℝ → Option ℝ
  | TrigExpression.sine, x => some (Real.sin x)
  | TrigExpression.cosine, x => some (Real.cos x)
  | TrigExpression.tangent, x =>
      if Real.cos x = 0 then none else some (Real.tan x)
  | TrigExpression.cotangent, x =>
      if Real.sin x = 0 then none else some (Real.cot x)
  | TrigExpression.secant, x =>
      if Real.cos x = 0 then none else some ((Real.cos x)⁻¹)
  | TrigExpression.cosecant, x =>
      if Real.sin x = 0 then none else some ((Real.sin x)⁻¹)
  | TrigExpression.arcsine, x =>
      if -1 ≤ x ∧ x ≤ 1 then some (Real.arcsin x) else none
  | TrigExpression.arccosine, x =>
      if -1 ≤ x ∧ x ≤ 1 then some (Real.arccos x) else none
  | TrigExpression.arctangent, x => some (Real.arctan x)
  | TrigExpression.arccotangent, x => some (arccot x)
  | TrigExpression.arcsecant, x =>
      if x ≤ -1 ∨ 1 ≤ x then some (Real.arccos (x⁻¹)) else none
  | TrigExpression.arccosecant, x =>
      if x ≤ -1 ∨ 1 ≤ x then some (Real.arcsin (x⁻¹)) else none
  | TrigExpression.comp f g, x => (eval g x).bind (eval f)

/-- The `n`-fold partial iterate of an expression, with iteration `0` equal to the identity. -/
noncomputable def evalIterate (e : TrigExpression) : ℕ → ℝ → Option ℝ
  | 0, x => some x
  | n + 1, x => (evalIterate e n x).bind (eval e)

/-- The natural domain of a partially evaluated composite. -/
noncomputable def naturalDomain (e : TrigExpression) : Set ℝ :=
  {x | ∃ y : ℝ, eval e x = some y}

/-- The defining period equation `f^[k+1](x) = f^[1](x)`, with both iterates defined. -/
def IteratesAgree (e : TrigExpression) (k : ℕ) (x : ℝ) : Prop :=
  ∃ y : ℝ, evalIterate e (k + 1) x = some y ∧ evalIterate e 1 x = some y

/-- `k` is a period of `e` throughout the set `s`. -/
def IsPeriodOn (e : TrigExpression) (k : ℕ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, IteratesAgree e k x

/-- `k` is the least positive period of `e` throughout `s`, in the question's indexing
convention. -/
def HasLeastPeriodOn (e : TrigExpression) (k : ℕ) (s : Set ℝ) : Prop :=
  0 < k ∧ IsPeriodOn e k s ∧ ∀ l : ℕ, 0 < l → IsPeriodOn e l s → k ≤ l

/-- Positive form of the period question: a trigonometric composition has least positive
period greater than two throughout its natural domain, which is required to contain a
nondegenerate closed interval. -/
def ExistsCompositeWithPeriodGreaterThanTwo : Prop :=
  ∃ (e : TrigExpression) (a b : ℝ) (k : ℕ),
    a < b ∧ Set.Icc a b ⊆ naturalDomain e ∧ 2 < k ∧
      HasLeastPeriodOn e k (naturalDomain e)

/-- Main formal statement of the question. -/
theorem main : ExistsCompositeWithPeriodGreaterThanTwo := by
  sorry

end OMA.S_mo_372240

