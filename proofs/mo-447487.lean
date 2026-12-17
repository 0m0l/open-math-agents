import OMAStatements.S_mo_447487
import Mathlib

/-!
Evaluate the adjacency equation at a vertex maximizing the absolute coordinate and bound the neighbor sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_447487.main := by
  intro V _ _ G _ d hd
  constructor
  · funext v
    exact G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) hd
  intro μ x hx he
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|)
    ⟨v, Finset.mem_univ _⟩
  have hp : 0 < |x i| := (abs_pos.mpr hv).trans_le (hi v (Finset.mem_univ _))
  have e := congrFun he i
  rw [G.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at e
  apply le_of_mul_le_mul_right _ hp
  calc
    |μ| * |x i| = |∑ j ∈ G.neighborFinset i, x j| := by rw [e, abs_mul]
    _ ≤ ∑ j ∈ G.neighborFinset i, |x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ G.neighborFinset i, |x i| := Finset.sum_le_sum fun j _ => hi j (Finset.mem_univ _)
    _ = d * |x i| := by simp [hd i]
