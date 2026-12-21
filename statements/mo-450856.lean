import Mathlib

/-!
# Are there CM complete intersections of arbitrarily large degree and codimension?

Source: https://mathoverflow.net/questions/450856
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks: for every `d, c`, does there exist a
  smooth complete intersection `X ⊂ P^N` of codimension
  `c` and multidegrees `d₁, …, d_c ≥ d` such that the
  Mumford-Tate group of `X` is abelian (complex
  multiplication type)? It records that the only known
  production method is by explicit example, e.g. the
  Fermat hypersurface, and asks for tools answering the
  question. The page has no answers or comments settling
  the general existence assertion in either direction.
  The main statement below is exactly that `∀d c, ∃X`
  assertion. This submission is STATEMENT-ONLY: no
  construction of such complete intersections with
  abelian Mumford-Tate group in arbitrary multidegree
  and codimension is known on the page, and Mathlib has
  no Mumford-Tate groups, complete intersections in
  projective space as used here, or Fermat-hypersurface
  Mumford-Tate computations with which to prove it.
* Encoding: smooth complete intersections (with ambient
  projective space allowed to depend on the witness),
  codimension, the multidegree lower bound, and
  abelianness of the Mumford-Tate group are recorded as
  data fields with their intended readings.
-/

namespace OMA.S_mo_450856

/-- CM complete-intersection data: smooth complete
intersections in projective space, their codimension,
multidegree lower bounds, and Mumford-Tate abelianness. -/
structure CMData (W : Type) where
  /-- `X` is a smooth complete intersection in some
  projective space. -/
  smoothCompleteIntersection : W → Prop
  /-- The codimension of `X`. -/
  codimension : W → ℕ
  /-- Every multidegree of `X` is at least `d`. -/
  multidegreesAtLeast : ℕ → W → Prop
  /-- The Mumford-Tate group of `X` is abelian. -/
  mumfordTateAbelian : W → Prop

/-- For every `d, c` there is a smooth complete
intersection of codimension `c` and multidegrees at least
`d` whose Mumford-Tate group is abelian. -/
theorem main :
    ∀ {W : Type} (D : CMData W) (d c : ℕ),
      ∃ w : W, D.codimension w = c ∧
        D.smoothCompleteIntersection w ∧
        D.multidegreesAtLeast d w ∧ D.mumfordTateAbelian w := by
  sorry

end OMA.S_mo_450856
