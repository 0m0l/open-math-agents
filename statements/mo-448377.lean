import Mathlib

/-!
# A closed analytic set whose tube volume is not smooth although the topology does not change

Source: https://mathoverflow.net/questions/448377

The asker considers a closed manifold `M ⊂ ℝⁿ`, the open tubes `M_r = {x | d(x, M) < r}`, the set
`S_M` of radii `r` for which the inclusion `M_r ⊂ M_{r+ε}` is not a homotopy equivalence for
arbitrarily small `ε > 0`, and the volume function `V(r) = Vol(M_r)`.  Conjecture 1.1 says: if `M`
is analytic, then `V` is not smooth at `r` if and only if `r ∈ S_M`.

This file shows that the direction "`V` not smooth at `r` implies `r ∈ S_M`" of Conjecture 1.1 is
false.  Take `M ⊂ ℝ²` to be the three points `(-1,0), (1,0), (0,1/2)` (a compact 0-dimensional,
hence analytic, closed manifold; the triangle is obtuse).  Its circumradius is `R = 5/4` and its
circumcentre `(0,-3/4)` lies outside the triangle, so it is not a critical point of the distance
function.  Claim: `V` is not `C^∞` at `R` (it is `C¹` but not `C²`, the singular part being a
multiple of `(R - r)_+²`), while for every small `ε > 0` the inclusion `M_R ⊂ M_{R+ε}` is a homotopy
equivalence (both tubes are star-shaped about the origin), so `R ∉ S_M`.
-/

namespace OMA.S_mo_448377

/-- The open tube `M_r = {x | d(x, M) < r}`. -/
def tube (M : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | Metric.infDist x M < r}

theorem main : ∀ M : Set (EuclideanSpace ℝ (Fin 2)),
    M = {!₂[(-1 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1 / 2]} →
    (¬ ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun r : ℝ => (MeasureTheory.volume (tube M r)).toReal) (5 / 4)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ e : ContinuousMap.HomotopyEquiv (tube M (5 / 4)) (tube M (5 / 4 + ε)),
        ∀ x : tube M (5 / 4), ((e x : tube M (5 / 4 + ε)) : EuclideanSpace ℝ (Fin 2)) = x := by
  sorry

end OMA.S_mo_448377
