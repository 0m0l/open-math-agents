import Mathlib

/-!
# A K3 cover over a del Pezzo surface: classes of square 4

Source: https://mathoverflow.net/questions/425858, comments on the question.
Credit: @yhay81

`S` is the K3 double cover of the blow-up `V` of `ℙ²` in two points, branched along a smooth
curve in `|-2K_V|`, with Picard rank `3`; the question asks whether `S` embeds in `ℙ³`, i.e.
whether it carries a very ample class of square `4`. In the basis `h, e₁, e₂` (pullbacks of the
line class and the two exceptional curves) the class `v = z h - x e₁ - y e₂` has square
`2(z² - x² - y²)` (a comment writes the form as `2(x² - y² - z²)` after a change of basis), so
the classes of square `4` are the integer solutions of `z² - x² - y² = 2`. Two comments make
precise arithmetic claims about them:

* the asker: there are many, probably infinitely many, classes of square `4`
  (e.g. `210h - 183e₁ - 103e₂`);
* the score-4 comment: a class meeting the three `(-2)`-curves `e₁`, `e₂`, `h - e₁ - e₂`
  positively has `x > 0`, `y > 0`, `z > x + y`, and no such class has square `4` (so `S` has no
  embedding as a quartic in `ℙ³`; the asker agreed).

Stated here: (a) the set of integer solutions `(x, y, z)` of `z² - x² - y² = 2` is infinite;
(b) there is no solution with `0 < x`, `0 < y`, `x + y < z`.

Not stated here: the geometry (the K3 surface, its Picard lattice, Saint-Donat's criterion,
very ampleness and embeddings), and the question on the unboundedness of `C · L`.
-/

namespace OMA.S_mo_425858

theorem main :
    {v : ℤ × ℤ × ℤ | v.2.2 ^ 2 - v.1 ^ 2 - v.2.1 ^ 2 = 2}.Infinite ∧
      ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ x + y < z ∧ z ^ 2 - x ^ 2 - y ^ 2 = 2 := by
  sorry

end OMA.S_mo_425858
