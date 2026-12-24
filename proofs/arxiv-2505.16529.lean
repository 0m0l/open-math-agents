import OMAStatements.S_arxiv_2505_16529
import Mathlib

open OMA.S_arxiv_2505_16529

def SS : Finset Mat :=
  {!![1,0;0,1], !![2,0;0,2], !![4,0;0,4], !![3,0;0,3],
   !![0,1;2,0], !![0,2;4,0], !![0,4;3,0], !![0,3;1,0],
   !![4,0;0,1], !![3,0;0,2], !![1,0;0,4], !![2,0;0,3],
   !![0,1;3,0], !![0,2;1,0], !![0,4;2,0], !![0,3;4,0]}

set_option maxHeartbeats 4000000 in
section
set_option maxRecDepth 100000 in
section
theorem SS_mul : ∀ x ∈ SS, ∀ y ∈ SS, x * y ∈ SS := by
  decide

theorem SS_words : ∀ x ∈ SS, ∃ i ∈ Finset.range 8, ∃ j ∈ Finset.range 2, a ^ i * b ^ j = x := by
  decide

theorem SS_count : 4 * (SS.filter (fun m => Matrix.trace m = 0)).card = 3 * SS.card := by
  decide

theorem SS_one : (1 : Mat) ∈ SS := by
  decide

theorem SS_ab : a ∈ SS ∧ b ∈ SS := by
  decide


end
end

theorem G_eq : (G : Set Mat) = ↑SS := by
  apply Set.Subset.antisymm
  · let T : Submonoid Mat :=
      { carrier := ↑SS
        mul_mem' := fun hx hy => SS_mul _ hx _ hy
        one_mem' := SS_one }
    have h : G ≤ T := by
      unfold G
      rw [Submonoid.closure_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact SS_ab.1
      · exact SS_ab.2
    exact h
  · intro x hx
    obtain ⟨i, -, j, -, rfl⟩ := SS_words x hx
    exact G.mul_mem (G.pow_mem (Submonoid.subset_closure (by simp)) i)
      (G.pow_mem (Submonoid.subset_closure (by simp)) j)

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_16529.main := by
  rw [G_eq]
  have e : {m ∈ (↑SS : Set Mat) | Matrix.trace m = 0}
      = ↑(SS.filter (fun m => Matrix.trace m = 0)) := by
    ext m
    simp
  rw [e, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact SS_count
