import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Small normalized variation of mean curvature in every genus
Source: https://mathoverflow.net/questions/182884

Take S to be the class of smooth connected closed embedded strictly
mean-convex surfaces in Euclidean three-space. The numerical data are
the genus, min H, max H and max |∇H|. Use the same convention for H
throughout. The assumptions below specify the geometric inputs.

* Start with a round sphere and a thin ring torus (major radius
  greater than twice the minor radius). Use mean-convex connected
  sum, joining disjoint copies by a sufficiently thin tube. See
  Buzano–Haslhofer–Hershkovits, The moduli space of two-convex embedded
  tori, Theorem 2.11, https://arxiv.org/abs/1703.01758. In dimension two
  two-convexity is positive mean curvature. On the boundary this removes
  two disks and inserts an annulus, adding genera.
* On scaling the embedding by R the first fundamental form scales by R²,
  the second by R, hence H by 1/R. The inverse metric in the squared
  norm of dH supplies an additional 1/R². These pointwise laws carry
  over to extrema by compactness.

We construct witnesses in every genus with both bounds simultaneously,
for arbitrarily small positive thresholds. Thus there is no further
restriction on the topological type of a closed embedded surface.
There is no scale normalization such as prescribed area in the question.
-/

namespace OMA.S_mo_182884

theorem main : ∀ {S : Type} (genus : S → ℕ) (lo hi grad : S → ℝ)
    (sphere torus : S) (join : S → S → S) (dilate : ℝ → S → S),
    genus sphere = 0 → genus torus = 1 →
    (∀ x y, genus (join x y) = genus x + genus y) →
    (∀ x, 0 < lo x) →
    (∀ R > 0, ∀ x, genus (dilate R x) = genus x ∧
      lo (dilate R x) = lo x / R ∧ hi (dilate R x) = hi x / R ∧
      grad (dilate R x) = grad x / R ^ 2) →
    ∀ g : ℕ, ∀ ε > (0 : ℝ), ∃ y, genus y = g ∧ 0 < lo y ∧
      hi y < ε ∧ grad y / lo y < ε := by
  sorry

end OMA.S_mo_182884
