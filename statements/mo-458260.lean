import Mathlib

/-!
# How a circle $S^1$ acts on the Cayley plane $OP^2$ with exactly three fixed points?

Source: https://mathoverflow.net/questions/458260 (hao dong, 12 November 2023)
Credit: @sobrien032

Question: But how the circle acts on $OP^2$ with exactly $3$ fixed points?

`main` asserts the existence of a smooth circle action with exactly three common fixed points, with an explicit action supplied by the proof.

Conventions:
* `Circle` is Mathlib's multiplicative unit circle in the complex numbers.
* `Octonion` uses the real Cayley–Dickson double of Mathlib's real quaternions. For
  pairs `(a, b)` and `(c, d)` the product is
  `(a*c - (star d)*b, d*a + b*(star c))` and conjugation is `(star a, -b)`.
* The Cayley plane is the standard embedded model of trace-one Hermitian
  idempotents in three-by-three real octonionic matrices. The matrix square
  uses a sum of pairwise products, which needs no associative matrix algebra.
  The ambient matrix space has the entrywise real vector space topology.
* Joint smoothness is expressed by ambient `ContDiffOn ℝ ∞` on the product of
  the unit circle and this embedded Cayley plane. The witness is a joint map
  agreeing with the action everywhere on that product.
* A point counts exactly when every circle element fixes it. The extended
  cardinality `Set.encard` distinguishes three points from an infinite set.
  The request is for a construction of one action. The discussion of the
  complex and quaternionic projective planes is background.
-/

namespace OMA.S_mo_458260

open scoped ContDiff Quaternion Matrix.Norms.Elementwise

abbrev Octonion := ℍ[ℝ] × ℍ[ℝ]

noncomputable def octMul (x y : Octonion) : Octonion :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

noncomputable def octStar (x : Octonion) : Octonion :=
  (star x.1, -x.2)

noncomputable def octReal (r : ℝ) : Octonion :=
  ((r : ℍ[ℝ]), 0)

abbrev Ambient := Matrix (Fin 3) (Fin 3) Octonion

noncomputable def cayleyPlane : Set Ambient :=
  {X | (∀ i, X i i = octReal (X i i).1.re) ∧
    (∀ i j, X j i = octStar (X i j)) ∧
    (∑ i, (X i i).1.re) = 1 ∧
    ∀ i j, (∑ k, octMul (X i k) (X k j)) = X i j}

abbrev CayleyPlane := ↥cayleyPlane

theorem main : ∃ A : MulAction Circle CayleyPlane,
    (∃ F : ℂ × Ambient → Ambient,
      ContDiffOn ℝ ∞ F ((Metric.sphere (0 : ℂ) 1) ×ˢ cayleyPlane) ∧
        ∀ (z : Circle) (x : CayleyPlane), F (z, x) = (A.smul z x : Ambient)) ∧
    Set.encard {x : CayleyPlane | ∀ z : Circle, A.smul z x = x} = 3 := by
  sorry

end OMA.S_mo_458260
