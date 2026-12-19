import Mathlib

/-!
# An open subset which cannot be a deformation retract of a subdivided subcomplex

Source: https://mathoverflow.net/questions/227779
Credit: @kent234535

The geometric realization of a single 1-simplex is the closed unit interval.
In any subdivision its simplices are closed subintervals, with vertices
represented by degenerate intervals. There are finitely many simplices by
local finiteness on the compact original simplex. The cells of a subcomplex
are a subfamily of these simplices. The theorem allows every subfamily,
including all those satisfying the face-closure condition. It rules out even
a continuous retraction, which would be the final map of a deformation
retraction.
-/

namespace OMA.S_mo_227779

open Set

def realization (cells : Finset (ℝ × ℝ)) : Set ℝ :=
  ⋃ p ∈ (cells : Set (ℝ × ℝ)), Icc p.1 p.2

theorem main :
    ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ U ⊆ Icc (0 : ℝ) 1 ∧
      ∀ (subdivision subcomplex : Finset (ℝ × ℝ)),
        realization subdivision = Icc 0 1 → subcomplex ⊆ subdivision →
        ¬ ∃ r : realization subcomplex → ℝ,
          Continuous r ∧ range r ⊆ U ∧
            U ⊆ realization subcomplex ∧
            ∀ (x : realization subcomplex), (x : ℝ) ∈ U → r x = x := by
  sorry

end OMA.S_mo_227779
