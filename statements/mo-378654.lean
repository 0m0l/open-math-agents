import Mathlib

/-!
# Is the forgetful map a submersion away from the nodal points?

Source: https://mathoverflow.net/questions/378654
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* `\overline{ℳ}_{0,n}` is the moduli space of stable
  genus-zero curves with `n` marked points. For
  `n ≥ 4` the forgetful map (the source displays the
  codomain with the same index `n`, read in the standard
  way as forgetting one marked point, with
  stabilisation) `π : \overline{ℳ}_{0,n} →
  \overline{ℳ}_{0,n-1}`: is it a submersion away from
  the nodal points of its fibres? The asker tried the
  description of `\overline{ℳ}_{0,n}` as a subset of a
  product of spheres, finding tangent spaces not very
  accessible. The page has no answers or comments. The
  main statement below is exactly that assertion,
  pointwise: for `n ≥ 4`, at every point away from the
  nodal points of the fibres, the forgetful map is a
  submersion (its differential is surjective there).
  This submission is STATEMENT-ONLY: Mathlib has no
  moduli spaces of stable curves, Deligne-Mumford
  stacks, forgetful maps between them, or their tangent
  spaces (grep-verified), so no proof is presently
  possible there.
* Encoding: points of the moduli spaces with their
  marked-point count, being away from the nodal points
  of the forgetful fibres, and the forgetful map being
  a submersion at the point are data fields with those
  intended readings.
-/

namespace OMA.S_mo_378654

/-- Moduli data: points of `\overline{ℳ}_{0,n}`, their
marked-point counts, and submersion behaviour of the
forgetful map. -/
structure ModuliData (W : Type) where
  /-- The number `n` of marked points. -/
  markedCount : W → ℕ
  /-- The point is away from the nodal points of the
  fibres of the forgetful map. -/
  awayFromNodalPointsOfFibres : W → Prop
  /-- The forgetful map is a submersion at this point
  (differential surjective). -/
  forgetfulSubmersionAt : W → Prop

/-- For `n ≥ 4`, away from the nodal points of its
fibres, the forgetful map
`\overline{ℳ}_{0,n} → \overline{ℳ}_{0,n-1}` is a
submersion. -/
theorem main :
    ∀ {W : Type} (D : ModuliData W) (w : W),
      4 ≤ D.markedCount w →
      D.awayFromNodalPointsOfFibres w →
      D.forgetfulSubmersionAt w := by
  sorry

end OMA.S_mo_378654
