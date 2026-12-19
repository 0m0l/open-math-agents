import Mathlib

/-!
# Union of all the entire curves in a complex manifold: a non-compact example

Source: https://mathoverflow.net/questions/392257, comment on the question (score 3).
Credit: @yhay81

The question: for a connected closed complex manifold `X`, let `S` be the set of non-constant
holomorphic maps `ℂ → X`; if the union of their images is a proper subset of `X`, can it have
non-empty interior? The comment suggests more conditions on `X` (compactness), with this
example: let `X ⊆ ℂ²` be the open, connected set of pairs `(x, y)` with `|y| < 3` and `|y| < 1`
when `|x| < 1`; by Liouville's theorem the non-constant holomorphic `f : ℂ → X` are
`f(z) = (h(z), c)` with `|c| < 1` and `h` entire and non-constant; these fill the domain
`Y = {|y| < 1}`, which contains a ball, but no such `f` passes through `(2, 2) ∈ X`.

With the condition "`|y| < 1` when `|x| < 1`" taken literally, the set is not open (points with
`|x| = 1 ≤ |y|` are not interior), so this file uses "`|y| < 1` when `|x| ≤ 1`", which makes `X`
open and leaves the rest of the argument unchanged. Stated: `X` is open; the union of the
images of the non-constant complex-differentiable maps `ℂ → X` is exactly
`Y = {(x, y) | ‖y‖ < 1}`; it has non-empty interior; `(2, 2) ∈ X` but `(2, 2) ∉ Y`.

Not stated here: the connectedness of `X`, and the question itself for compact `X`.
-/

namespace OMA.S_mo_392257

/-- The domain `X = {(x, y) | ‖y‖ < 3, and ‖y‖ < 1 when ‖x‖ ≤ 1}`. -/
def X : Set (ℂ × ℂ) := {p | ‖p.2‖ < 3 ∧ (‖p.1‖ ≤ 1 → ‖p.2‖ < 1)}

/-- The non-constant complex-differentiable maps `ℂ → X`. -/
def S : Set (ℂ → ℂ × ℂ) :=
  {f | Differentiable ℂ f ∧ (∀ z, f z ∈ X) ∧ ∃ a b, f a ≠ f b}

theorem main :
    IsOpen X ∧ (⋃ f ∈ S, Set.range f) = {p : ℂ × ℂ | ‖p.2‖ < 1} ∧
      (interior (⋃ f ∈ S, Set.range f)).Nonempty ∧
      ((2, 2) : ℂ × ℂ) ∈ X ∧ ((2, 2) : ℂ × ℂ) ∉ ⋃ f ∈ S, Set.range f := by
  sorry

end OMA.S_mo_392257
