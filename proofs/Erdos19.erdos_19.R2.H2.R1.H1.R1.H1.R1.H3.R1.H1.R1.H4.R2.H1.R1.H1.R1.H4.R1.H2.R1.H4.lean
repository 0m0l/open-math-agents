import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1

/-!
# The last subinterval between ten and eleven remaining support points

Proof by @sturdy4days of the step introduced by @wqty123 in PR #284153.
This covers all subintervals proposed in PR #318714. Deletion leaves five
to ten members. A support of at most ten gives a prefix at most 170 and a
support of at least eleven gives a prefix at least 181.
-/

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1.H4
  intro key q M V D
  refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
  rintro G _ hD ⟨x, hx, -, hlo, hhi⟩
  have hc := Finset.card_erase_of_mem (show x ∈ G from hx.1)
  have hmin : 6 ≤ G.card := hD.1
  have hmax : G.card ≤ 11 := hD.2.1
  let coarse := ((G.erase x).biUnion id).card * 16 + (G.erase x).card
  have hlow : coarse * 2 ^ 64 ≤ key (G.erase x) := Nat.le_add_right _ _
  have hupp : key (G.erase x) < (coarse + 1) * 2 ^ 64 := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 2 ^ 64)) _
  have hgap : coarse ≤ 170 ∨ 181 ≤ coarse := by
    dsimp only [coarse]
    omega
  exfalso
  omega
