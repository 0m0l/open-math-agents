import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
Source: https://mathoverflow.net/questions/457140
Credit: @Kay0k1

An explicit family of leaves beyond entire graphs. We use the submersion
description: a connected full fibre of a holomorphic function with no
critical points is a leaf of its level foliation. Noncriticality is expressed
by a nonzero complex partial derivative. For any entire P with countably
many zeros, x + P(x)^2 y has no critical points anywhere, and for every
c outside the zero set the whole fibre is the path connected holomorphic
graph (c-x)/P(x)^2 over the complement of those zeros. In particular the
construction allows any finite puncture set by taking a product of linear
factors. This gives sufficient examples, not an exhaustive classification.
-/

namespace OMA.S_mo_457140

noncomputable def level (P : ℂ → ℂ) (z : ℂ × ℂ) := z.1 + P z.1 ^ 2 * z.2

theorem main :
    ∀ P : ℂ → ℂ, Differentiable ℂ P → {x | P x = 0}.Countable →
    Differentiable ℂ (level P) ∧
    (∀ x y : ℂ, deriv (fun t => level P (t,y)) x ≠ 0 ∨
      deriv (fun t => level P (x,t)) y ≠ 0) ∧
    ∀ c : ℂ, P c ≠ 0 →
      DifferentiableOn ℂ (fun x => (c-x) / P x ^ 2) {x | P x ≠ 0} ∧
      {z | level P z = c} = (fun x => (x, (c-x) / P x ^ 2)) '' {x | P x ≠ 0} ∧
      IsPathConnected {z | level P z = c} := by
  sorry

end OMA.S_mo_457140
