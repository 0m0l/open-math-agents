import Mathlib

/-!
# Image of Takahashi's superpotential on the positive real torus

Michel van Garrel, Helge Ruddat and Bernd Siebert, *Intrinsic enumerative mirror symmetry:
Takahashi's log mirror symmetry for (P^2, E) revisited*, Lemma Lem: Lefschetz-thimbles for W
(section Period integrals in the intrinsic mirror family), with the direct computation
in its proof.
https://arxiv.org/abs/2505.22380

Credit: @pankajarm

On the dense torus of the mirror X_t, with coordinates x, y, the superpotential is
W = t (x + y + 1/(x y)). The lemma states W(X_t^>) = [3t, oo) with the fibre over 3t a
single point; the proof reduces this to the positive real torus x, y > 0 by direct
computation, the unique positive real critical point being x = y = 1 with critical value 3t.
We state exactly that computation: for every t > 0, the image of the positive quadrant
under W is the closed ray [3t, oo), and W(x, y) = 3t with x, y > 0 holds only at x = y = 1.
Asks left out: the topological claim that the other fibres are circles, and the boundary
points of X_t^> outside the torus.
-/

namespace OMA.S_arxiv_2505_22380

theorem main : ∀ t : ℝ, 0 < t →
    ((fun p : ℝ × ℝ => t * (p.1 + p.2 + 1 / (p.1 * p.2))) '' {p | 0 < p.1 ∧ 0 < p.2} =
      Set.Ici (3 * t)) ∧
    (∀ x y : ℝ, 0 < x → 0 < y → t * (x + y + 1 / (x * y)) = 3 * t → x = 1 ∧ y = 1) := by
  sorry

end OMA.S_arxiv_2505_22380
