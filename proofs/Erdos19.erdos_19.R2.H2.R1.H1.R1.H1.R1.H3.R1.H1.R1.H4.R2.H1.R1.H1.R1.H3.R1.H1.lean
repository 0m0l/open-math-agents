import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1

/-!
The first interval in the split by @wqty123 (PR #284148) is empty.
PR #284056 proposes a finer partition of this interval. The lower bound
below applies to the whole interval and uses only the size of the support
and the number of blocks after one erasure.
-/

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H1
  intro key q M V D
  refine ⟨∅, by simp, by simp, ?_⟩
  rintro G hV hD ⟨x, hx, _, _, hu⟩
  have hmem : x ∈ G := hx.1
  have hsize : x.card ≤ 5 := (hV.1 x hmem).2
  have hcount : 5 ≤ (G.erase x).card := by
    rw [Finset.card_erase_of_mem hmem]
    exact Nat.sub_le_sub_right hD.1 1
  have hunion : x ∪ (G.erase x).biUnion id = G.biUnion id := by
    simpa only [Finset.biUnion_insert, id_eq] using
      congrArg (fun S : Finset (Finset (Fin 13)) => S.biUnion id) (Finset.insert_erase hmem)
  have hcover := Finset.card_union_le x ((G.erase x).biUnion id)
  rw [hunion, hD.2.2] at hcover
  have hsupport : 7 ≤ ((G.erase x).biUnion id).card := by omega
  have hbase : 117 ≤ ((G.erase x).biUnion id).card * 16 + (G.erase x).card := by omega
  have hlower : 2096013172967365812399 ≤ key (G.erase x) := by
    calc
      _ ≤ 117 * 2 ^ 64 := by decide
      _ ≤ (((G.erase x).biUnion id).card * 16 + (G.erase x).card) * 2 ^ 64 :=
        Nat.mul_le_mul_right _ hbase
      _ ≤ key (G.erase x) := Nat.le_add_right _ _
  exact ((not_le_of_gt hu) hlower).elim
