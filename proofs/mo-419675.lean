import OMAStatements.S_mo_419675

/-!
# An edge-colour winding forces a fully coloured vertex
Credit: @Oceanswave

At a vertex missing colour k, give the two remaining colours k+1 and k+2
heights 0 and 1. Each signed increment at that vertex is a height difference.
Summing along the rotation therefore gives zero. Reversing the darts
identifies this sum with the sum of all face windings.
-/

open OMA.S_mo_419675

private def height (k b : Fin 3) : ℤ := if b = k+1 then 0 else 1

private theorem increment_as_difference : ∀ k a b : Fin 3, a ≠ k → b ≠ k →
    inc a b = height k b - height k a := by decide

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  classical
  intro D V F _ _ _ flip rot vertex face c outer _ _ vertex_rot _ color_flip boundary interior
  by_contra noVertex
  push Not at noVertex
  choose missing avoids using noVertex
  have avoid (d : D) : c d ≠ missing (vertex d) := avoids (vertex d) d rfl
  let H := fun d : D => height (missing (vertex d)) (c d)
  have turn (d : D) : inc (c d) (c (rot d)) = H (rot d) - H d := by
    dsimp [H]
    rw [vertex_rot]
    apply increment_as_difference _ _ _ (avoid d)
    simpa only [vertex_rot] using avoid (rot d)
  let w := fun d : D => inc (c d) (c (rot (flip d)))
  have total : ∑ d, w d = 0 := by
    calc
      _ = ∑ d, (H (rot (flip d)) - H (flip d)) := by
        apply Finset.sum_congr rfl
        intro d _
        simpa only [w,color_flip] using turn (flip d)
      _ = ∑ d, (H (rot d) - H d) := Equiv.sum_comp flip (fun d => H (rot d) - H d)
      _ = 0 := by rw [Finset.sum_sub_distrib, Equiv.sum_comp rot H, sub_self]
  let wind := fun f : F => ∑ d, if face d = f then w d else 0
  have face_sum : ∑ f, wind f = ∑ d, w d := by
    dsimp only [wind]
    rw [Finset.sum_comm]
    simp
  apply boundary
  change wind outer = 0
  calc
    _ = ∑ f, wind f := by
      symm
      exact Finset.sum_eq_single outer (fun f _ hf => interior f hf)
        (fun h => (h (Finset.mem_univ _)).elim)
    _ = _ := face_sum.trans total
