import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1

/-!
# No maximal triple can leave ten support points in this interval

Proof by @sturdy4days of the step in @wqty123's PR #284153. This covers
the finer split in PR #318708. We use the incidence count
E19H1Analytic.deg_eq_sum_vdeg_sub_one from @wqty123's PR #254230.

The interval and budget force eleven triples on twelve points. The chosen
triple meets all its neighbors through just one point, limiting it to at
most four neighbors. By maximality the total of the intersection counts is
at most 44. Counting the same intersections at the thirteen possible points
shows there are at least 54.
-/

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1.H3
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
  have h10 : ((G.erase x).biUnion id).card = 10 := by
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
  let U := (G.erase x).biUnion id
  have hone : (U ∩ x).card = 1 := by
    have hu : G.biUnion id = U ∪ x := by
      apply Finset.Subset.antisymm hsub
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_of_mem_erase ha, hva⟩
      · exact Finset.mem_biUnion.mpr ⟨x, hx.1, hv⟩
    rw [hu] at h12
    have hi := Finset.card_union_add_card_inter U x
    change U.card = 10 at h10
    omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hone
  let N := G.filter fun a => a ≠ x ∧ (a ∩ x).Nonempty
  have hN (a) (ha : a ∈ N) : a ∈ G.erase x ∧ p ∈ a := by
    obtain ⟨hag, hne, v, hv⟩ := Finset.mem_filter.mp ha
    have hax := Finset.mem_erase.mpr ⟨hne, hag⟩
    obtain ⟨hva, hvx⟩ := Finset.mem_inter.mp hv
    have hv' : v ∈ U ∩ x := Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨a, hax, hva⟩, hvx⟩
    rw [hp, Finset.mem_singleton] at hv'
    exact ⟨hax, hv' ▸ hva⟩
  have hpair : (N : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.erase p) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    obtain ⟨hne, hva⟩ := Finset.mem_erase.mp hva
    have hsub' : ({v, p} : Finset (Fin 13)) ⊆ a ∩ b := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_inter.mpr ⟨hva, Finset.mem_of_mem_erase hvb⟩
      · rw [Finset.mem_singleton] at hw
        subst w
        exact Finset.mem_inter.mpr ⟨(hN a ha).2, (hN b hb).2⟩
    have hle := (Finset.card_le_card hsub').trans
      (hV.2.1 a (Finset.mem_of_mem_erase (hN a ha).1) b
        (Finset.mem_of_mem_erase (hN b hb).1) hab)
    simp [hne] at hle
  have hqx : q G x ≤ 4 := by
    change N.card ≤ 4
    have hsub' : N.biUnion (fun a => a.erase p) ⊆ U.erase p := by
      intro v hv
      obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hne, hva⟩ := Finset.mem_erase.mp hva
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_biUnion.mpr ⟨a, (hN a ha).1, hva⟩⟩
    have hpU : p ∈ U := Finset.mem_inter.mp
      (by rw [hp]; exact Finset.mem_singleton_self p : p ∈ U ∩ x) |>.1
    have hsize : (N.biUnion (fun a => a.erase p)).card = N.card * 2 := by
      rw [Finset.card_biUnion hpair]
      calc
        _ = ∑ _a ∈ N, 2 := Finset.sum_congr rfl fun a ha => by
          rw [Finset.card_erase_of_mem (hN a ha).2, htrip a (Finset.mem_of_mem_erase (hN a ha).1)]
        _ = _ := by simp
    have hle := Finset.card_le_card hsub'
    rw [hsize, Finset.card_erase_of_mem hpU] at hle
    change U.card = 10 at h10
    omega
  let d (v : Fin 13) := (G.filter (fun a => v ∈ a)).card
  have hsum (f : Fin 13 → ℕ) :
      (∑ a ∈ G, ∑ v ∈ a, f v) = ∑ v, d v * f v := by
    calc
      _ = ∑ a ∈ G, ∑ v : Fin 13, if v ∈ a then f v else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter]
        simp
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter]
        simp [d]
  have hdeg : ∑ v, d v = 33 := by
    have h := hsum (fun _ => 1)
    simp only [mul_one, Finset.sum_const, smul_eq_mul] at h
    rw [← h]
    calc
      _ = ∑ _a ∈ G, 3 := Finset.sum_congr rfl fun a ha => by simp [htrip a ha]
      _ = _ := by simp [h11]
  have hub : (∑ v, d v * (d v - 1)) ≤ 44 := by
    rw [← hsum (fun v => d v - 1)]
    calc
      _ ≤ ∑ _a ∈ G, 4 := by
        refine Finset.sum_le_sum fun a ha => ?_
        have heq : ((G.erase a).filter (fun b => (a ∩ b).Nonempty)).card = q G a := by
          change _ = (G.filter (fun b => b ≠ a ∧ (b ∩ a).Nonempty)).card
          congr 1
          ext b
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.inter_comm a b]
          exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩
        exact (E19H1Analytic.deg_eq_sum_vdeg_sub_one G hV.2.1 ha).symm.le.trans
          (heq.le.trans ((hx.2.2 a ha ((htrip a ha).trans hx3.symm)).trans hqx))
      _ = 44 := by simp [h11]
  have hnum (t : ℕ) (ht : t ≤ 11) : 4 * t ≤ t * (t - 1) + 6 := by
    interval_cases t <;> decide
  have hlow' : (∑ v, 4 * d v) ≤ ∑ v, (d v * (d v - 1) + 6) :=
    Finset.sum_le_sum fun v _ => hnum (d v) ((Finset.card_filter_le _ _).trans hmax)
  rw [← Finset.mul_sum, hdeg, Finset.sum_add_distrib] at hlow'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlow'
  exfalso
  omega
