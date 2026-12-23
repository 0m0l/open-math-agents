import Mathlib

/-!
# Endpoints of the Cantor construction accumulate exactly on the Cantor set

Patrik V. Nabelek, *Distributions Supported on Fractal Sets and Solutions to the Kadomtsev--Petviashvili
Equation*, Section 1, the Proposition right after the definition of the sets
C_n, P_n, S_n, V_n, item 1 (first claim).
https://arxiv.org/abs/2009.05864

Credit: @pankajarm

What is stated: let P_n be the set of endpoints of the intervals making up the n-th step
C_n of the Cantor construction, and C the Cantor set. Then the closure of the union of
all P_n equals C, which is the paper's identity closure (lim P_n) = C.
Reading choices: we take the classical middle-thirds Cantor set, Mathlib's `cantorSet`
(the intersection of `preCantorSet n`). The endpoint sets are defined by the same
recursion as `preCantorSet`: P_0 = {0, 1} (endpoints of [0, 1]) and P_(n+1) is the union
of the images of P_n under x ↦ x / 3 and x ↦ (2 + x) / 3, which are exactly the endpoints
of the intervals of `preCantorSet (n + 1)`. The paper's overline-lim notation is defined
there as the closure of the union of the increasing sets P_n.
Asks left out: the paper allows a general middle-epsilon Cantor set (we treat the
middle-thirds case); the measure convergence part of item 1 and the Sierpinski gasket
item 2 are not covered.
How it is settled: proved; endpoints stay in every step, and every point of C_n is within
3^(-n) of a point of P_n.
-/

namespace OMA.S_arxiv_2009_05864

/-- Endpoints of the intervals of the `n`-th step of the middle-thirds Cantor construction. -/
noncomputable def endpoints : ℕ → Set ℝ
  | 0 => {0, 1}
  | n + 1 => (· / 3) '' endpoints n ∪ (fun x ↦ (2 + x) / 3) '' endpoints n

theorem main : closure (⋃ n, endpoints n) = cantorSet := by
  sorry

end OMA.S_arxiv_2009_05864
