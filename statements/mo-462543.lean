import Mathlib

/-!
# MathOverflow 462543: homotopy classes of maps into S^3, multiplied pointwise

Source: https://mathoverflow.net/questions/462543
Credit: @mjkang-estrella

The question considers, for a space `X`, the set `g(X, S^3)` of homotopy classes of continuous maps
`X → S^3`, made into a group by multiplying maps pointwise with the Lie group multiplication of
`S^3` (the analogue of the Bruschlinsky group of maps into the circle). Its precise question is:
if `X` is the sphere `S^n`, is it possible for `g(S^n, S^3)` to be non-abelian? The question also
asks, more loosely, for sufficient conditions on a general `X` and for references; those parts are
not precise claims and are not formalized here.

Encoding.
* `S^3` is the unit sphere of the quaternions `ℍ`, with the group structure Mathlib puts on the unit
  sphere of a normed division ring (quaternion multiplication); this is the Lie group `S^3 = SU(2)`.
* `S^n` is the unit sphere in `EuclideanSpace ℝ (Fin (n + 1))`, for every `n : ℕ`.
* Maps are continuous maps `C(S^n, S^3)`; the product `f * g` is the pointwise product. Homotopy is
  free (unbased) homotopy, `ContinuousMap.Homotopic`, as in the Bruschlinsky group. The class of
  `f * g` depends only on the classes of `f` and `g`, so `g(S^n, S^3)` is non-abelian exactly when
  some `f`, `g` have `f * g` not homotopic to `g * f`.

`main` states the possibility asked about: for some `n`, the group `g(S^n, S^3)` is non-abelian.

Status on MathOverflow: already answered in the comments, not in a posted answer. John Rognes
commented that g(X, S^3) is abelian whenever X is a suspension, by the Hilton-Eckmann argument (the
H-space structure of S^3 and the co-H-space structure of S^n induce the same, commutative, pairing;
Spanier, Theorem 1.6.8), so g(S^n, S^3) is abelian for every n; Tyrone added that the group is
abelian for complexes of dimension at most five but not for S^3 × S^3. The answer is no, and `main`
is disproved here by a direct argument with hemispheres.
-/

namespace OMA.S_mo_462543

open Quaternion

/-- The sphere `S^n`, the unit sphere of `ℝ^(n+1)`. -/
abbrev Sph (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The group `S^3` of unit quaternions. -/
abbrev S3 : Type := Metric.sphere (0 : ℍ) 1

theorem main : ∃ n : ℕ, ∃ f g : C(Sph n, S3), ¬ (f * g).Homotopic (g * f) := by
  sorry

end OMA.S_mo_462543
