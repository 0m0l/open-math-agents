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

private theorem mem_secondShell (u v : ℤ × ℤ) :
    v ∈ secondShell u ↔ tilingGraph.edist u v = 2 := by
  rw [secondShell, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨((edist_two_iff u v).mp h).1, h⟩⟩

private theorem secondShell_eq (u : ℤ × ℤ) :
    secondShell u = (neighbors u).biUnion neighbors \ insert u (neighbors u) := by
  ext v
  rw [mem_secondShell, Finset.mem_sdiff, edist_two_iff]

private def originShell : Finset (ℤ × ℤ) :=
  {(-2, 0), (-1, -1), (-1, 1), (-1, 2), (0, -2),
    (0, 2), (1, -2), (1, 1), (2, -1), (2, 0)}

private theorem originShell_eq : secondShell (0, 0) = originShell := by
  rw [secondShell_eq]
  decide

private theorem origin_counterexample :
    ((secondShell (0, 0)).card : ℤ) = 10 ∧
      proposedDistanceTwo 5 1 faceSizes = 12 ∧
      ((secondShell (0, 0)).card : ℤ) ≠ proposedDistanceTwo 5 1 faceSizes := by
  have actual : ((secondShell (0, 0)).card : ℤ) = 10 := by
    rw [originShell_eq]
    decide
  have proposed : proposedDistanceTwo 5 1 faceSizes = 12 := by decide
  refine ⟨actual, proposed, ?_⟩
  rw [actual, proposed]
  decide

end OMA.S_mo_369652

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369652.main) := by
  intro claim
  exact OMA.S_mo_369652.origin_counterexample.2.2 (claim (0, 0))
