import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H1_R1

/-!
# The boundary interval with eleven members and nine remaining points

Proof by @sturdy4days for Erdős Problem 19. The finite case and its interval
are from @wqty123's reduction in PR #284151.

The interval forces ten members after deletion, supported on nine points.
The budget of 23 forces all eleven original members to be triples. The
deleted triple therefore lost its three points and met no other member.
It maximized the number of intersections among triples, so all eleven
triples would have been mutually disjoint on only twelve points.
-/

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H1_R1.H2
  intro key q M V D
  refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
  rintro G hV hD ⟨x, hx, -, hlo, hhi⟩
  have hc := Finset.card_erase_of_mem (show x ∈ G from hx.1)
  have hmin : 6 ≤ G.card := hD.1
  have hmax : G.card ≤ 11 := hD.2.1
  let coarse := ((G.erase x).biUnion id).card * 16 + (G.erase x).card
  have hlow : coarse * 2 ^ 64 ≤ key (G.erase x) := Nat.le_add_right _ _
  have hupp : key (G.erase x) < (coarse + 1) * 2 ^ 64 := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 2 ^ 64)) _
  have h11 : G.card = 11 := by
    dsimp only [coarse] at hlow hupp
    omega
  have h9 : ((G.erase x).biUnion id).card = 9 := by
    dsimp only [coarse] at hlow hupp
    omega
  have h12 : (G.biUnion id).card = 12 := hD.2.2
  have htrip : ∀ a ∈ G, a.card = 3 := by
    intro a ha
    have ha3 : 3 ≤ a.card := (hV.1 a ha).1
    by_contra hne
    have ha4 : 4 ≤ a.card := by omega
    have hcost : 5 ≤ a.card.choose 2 - 1 :=
      Nat.sub_le_sub_right (Nat.choose_le_choose 2 ha4) 1
    have hrest : 20 ≤ ∑ b ∈ G.erase a, (b.card.choose 2 - 1) := by
      calc
        20 = ∑ _b ∈ G.erase a, 2 := by simp [Finset.card_erase_of_mem ha, h11]
        _ ≤ _ := Finset.sum_le_sum fun b hb => Nat.sub_le_sub_right
          (Nat.choose_le_choose 2 (hV.1 b (Finset.mem_of_mem_erase hb)).1) 1
    have hbudget : (∑ b ∈ G, (b.card.choose 2 - 1)) ≤ 23 := hV.2.2
    rw [← Finset.add_sum_erase _ _ ha] at hbudget
    omega
  have hx3 := htrip x hx.1
  have hsub : G.biUnion id ⊆ (G.erase x).biUnion id ∪ x := by
    intro v hv
    obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv
    apply Finset.mem_union.mpr
    by_cases h : a = x
    · subst a
      exact Or.inr hva
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨h, ha⟩, hva⟩)
  have hdis : Disjoint ((G.erase x).biUnion id) x := by
    apply Finset.disjoint_iff_inter_eq_empty.mpr
    apply Finset.card_eq_zero.mp
    have hu := Finset.card_le_card hsub
    have hi := Finset.card_union_add_card_inter ((G.erase x).biUnion id) x
    omega
  have hzero : q G x = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha, hne, v, hv⟩ := Finset.mem_filter.mp ha
    obtain ⟨hva, hvx⟩ := Finset.mem_inter.mp hv
    exact Finset.disjoint_left.mp hdis
      (Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨hne, ha⟩, hva⟩) hvx
  have hpair : (G : Set (Finset (Fin 13))).PairwiseDisjoint id := by
    intro a ha b hb hab
    show Disjoint a b
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    have ht : q G a ≤ q G x := hx.2.2 a ha ((htrip a ha).trans hx3.symm)
    have hp : 0 < q G a := Finset.card_pos.mpr
      ⟨b, Finset.mem_filter.mpr ⟨hb, Ne.symm hab, v, Finset.mem_inter.mpr ⟨hvb, hva⟩⟩⟩
    exact (not_lt_of_ge (ht.trans hzero.le)) hp
  have hall : (G.biUnion id).card = 33 := by
    rw [Finset.card_biUnion hpair]
    calc
      _ = ∑ _a ∈ G, 3 := Finset.sum_congr rfl fun a ha => htrip a ha
      _ = 33 := by simp [h11]
  exfalso
  omega
