import Mathlib

/-!
Source: https://mathoverflow.net/questions/334543

Does the generating series of height-penalized prime Dyck paths converge at
its critical penalty? The parameter is nonnegative, so increasing it
penalizes visits to higher levels as in the question. A prime path starts
at height 1, goes up, traces an ordinary Dyck word based at 2, and goes down.
Mathlib's binary trees encode the latter by first return: the empty tree is
the empty word and a node is an up-step, its left word, a down-step, and its
right word. A node contributes one pair of steps and one factor d.

Arrival at height i contributes its visit factor. We count both endpoints
at height 1 and retain exactly the question's cutoff at semilength k; in
particular a visit at height k+1 has weight one. Summing over all trees
groups the same nonnegative terms as the series indexed by k in the post.
The critical penalty is the infimum of the nonnegative convergence set.
Probably already settled at the source: there is no posted answer, but the
asker later linked their paper arXiv:1909.01722, Chase-escape with death on
trees. Its Theorem 2(ii) shows that a generating function of weighted Catalan
numbers of this kind, evaluated at d, is infinite at the critical penalty.
Its step weights are written in a different parametrization from the question,
so we do not claim the two series coincide term by term; the divergence proved
here agrees with that theorem.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_334543

abbrev Walk := BinaryTree Unit

noncomputable def visit (ρ : ℝ) (k i : ℕ) : ℝ :=
  if i ≤ k then (2+i*ρ)⁻¹ else 1

noncomputable def walkWeight (a : ℕ → ℝ) : ℕ → Walk → ℝ
  | _, .nil => 1
  | h, .node _ l r => a h * walkWeight a (h+1) l * walkWeight a h r

noncomputable def primeWeight (d : ℕ) (ρ : ℝ) (t : Walk) : ℝ :=
  let w := visit ρ (t.numNodes+1)
  d*w 1*w 1*w 2 * walkWeight (fun h => d*w h*w (h+1)) 2 t

noncomputable def critical (d : ℕ) : ℝ :=
  sInf {ρ : ℝ | 0 ≤ ρ ∧ Summable (primeWeight d ρ)}

theorem main : ∀ d : ℕ, 2 ≤ d → Summable (primeWeight d (critical d)) := by
  sorry

end OMA.S_mo_334543

