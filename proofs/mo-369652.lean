import OMAStatements.S_mo_369652

namespace OMA.S_mo_369652

private theorem mem_neighbors (u v : ℤ × ℤ) : v ∈ neighbors u ↔ tilingGraph.Adj u v := by
  change v ∈ neighbors u ↔
    (v.2 = u.2 ∧ (v.1 = u.1 + 1 ∨ v.1 = u.1 - 1)) ∨ upwardEdge u v ∨ upwardEdge v u
  rcases u with ⟨i, j⟩
  rcases v with ⟨a, b⟩
  by_cases parity : j % 2 = 1 <;>
    simp only [neighbors, upwardEdge, parity, if_true, if_false, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, true_and, false_and, or_false] <;>
    constructor <;> intro h <;> omega

private theorem edist_two_iff (u v : ℤ × ℤ) :
    tilingGraph.edist u v = 2 ↔
      v ∈ (neighbors u).biUnion neighbors ∧ v ∉ insert u (neighbors u) := by
  simp only [SimpleGraph.edist_eq_two_iff, Set.nonempty_def, SimpleGraph.mem_commonNeighbors,
    Finset.mem_biUnion, Finset.mem_insert, mem_neighbors]
  constructor
  · rintro ⟨hne, hnot, w, huw, hvw⟩
    exact ⟨⟨w, huw, hvw.symm⟩, fun h => h.elim (Ne.symm hne) hnot⟩
  · rintro ⟨⟨w, huw, hwv⟩, hout⟩
    exact ⟨fun h => hout (Or.inl h.symm), fun h => hout (Or.inr h),
      w, huw, hwv.symm⟩

private theorem origin_count : (secondShell (0, 0)).card = 10 := by
  have h : secondShell (0, 0) =
      (neighbors (0, 0)).biUnion neighbors \ insert (0, 0) (neighbors (0, 0)) := by
    ext v
    rw [secondShell, Finset.mem_filter, edist_two_iff, Finset.mem_sdiff, and_self_left]
  rw [h]
  decide

end OMA.S_mo_369652

open OMA.S_mo_369652 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369652.main) := by
  intro claim
  have h := claim (0, 0)
  rw [origin_count] at h
  exact (by decide : (10 : ℤ) ≠ proposedDistanceTwo 5 1 faceSizes) (by simpa using h)
