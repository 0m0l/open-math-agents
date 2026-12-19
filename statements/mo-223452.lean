import Mathlib

/-!
# Richardson-type reduction: sine expressions encode Diophantine sets
Source: https://mathoverflow.net/questions/223452
The asker wants to know how to prove that once `sin` is allowed, deciding whether an expression
vanishes is undecidable, via the zeros `sin (π k) = 0` of the integers (Matiyasevich / Hilbert's tenth).
Here `Expr ι` is the syntax of real expressions built from variables, integer constants, `π`,
`+`, `×`, `sin` and `|·|` (the class of Richardson's theorem).  The claim: every Diophantine set
`S ⊆ ℕ^α` (Mathlib's `Dioph`) is the set of parameters `v` for which a single fixed expression
`E(v, x)` has a real zero `x`.  Combined with the Matiyasevich-Robinson-Davis-Putnam theorem
(every recursively enumerable set is Diophantine), this gives the undecidability of
`∃ x, E(x) = 0` for this class.  The reduction is the `sin (π k) = 0` trick the asker alludes to.
-/

namespace OMA.S_mo_223452

/-- Syntax of real expressions in variables of type `ι`. -/
inductive Expr (ι : Type) : Type
  | var : ι → Expr ι
  | int : ℤ → Expr ι
  | pi : Expr ι
  | add : Expr ι → Expr ι → Expr ι
  | mul : Expr ι → Expr ι → Expr ι
  | sin : Expr ι → Expr ι
  | abs : Expr ι → Expr ι

/-- Evaluation of an expression at a real assignment of the variables. -/
noncomputable def Expr.eval {ι : Type} (w : ι → ℝ) : Expr ι → ℝ
  | .var i => w i
  | .int n => (n : ℝ)
  | .pi => Real.pi
  | .add a b => a.eval w + b.eval w
  | .mul a b => a.eval w * b.eval w
  | .sin a => Real.sin (a.eval w)
  | .abs a => |a.eval w|

theorem main : ∀ (α : Type) (S : Set (α → ℕ)), Dioph S →
    ∃ (β : Type) (E : Expr (α ⊕ β)), ∀ v : α → ℕ,
      v ∈ S ↔ ∃ x : β → ℝ, E.eval (Sum.elim (fun a => (v a : ℝ)) x) = 0 := by
  sorry

end OMA.S_mo_223452
