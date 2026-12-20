import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1

/-! The four-cycle-free Erdős 128 leaf. -/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

private lemma has_large_edge {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnot4 : ¬ G.Colorable 4) :
    ∃ u v, G.Adj u v ∧ 8 ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
  classical
  let k := 4
  let P : ℕ → Prop := fun r => ∃ S : Finset V, #S = r ∧ ¬ (G.induce (S : Set V)).Colorable k
  have hexP : ∃ r, P r := by
    refine ⟨Fintype.card V, Finset.univ, Finset.card_univ, fun h => hnot4 ?_⟩
    obtain ⟨c⟩ := h
    refine ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩) ?_⟩
    intro u v huv; exact c.valid (show (G.induce ((Finset.univ : Finset V) : Set V)).Adj _ _ from huv)
  let r := Nat.find hexP
  obtain ⟨S, hScard, hSnot⟩ := Nat.find_spec hexP
  have hdeg_ge : ∀ v ∈ S, k ≤ #(S.filter (G.Adj v)) := by
    intro v hv
    by_contra hlt; push Not at hlt
    let S' : Finset V := S.erase v
    have hS'_lt : #S' < r := by
      change #S' < Nat.find hexP
      rw [← hScard]
      exact Finset.card_erase_lt_of_mem hv
    have hS'_col : (G.induce (S' : Set V)).Colorable k := by
      by_contra hnot'
      exact Nat.find_min hexP hS'_lt ⟨S', rfl, hnot'⟩
    obtain ⟨c'⟩ := hS'_col
    let Nv : Finset V := S.filter (G.Adj v)
    let used : Finset (Fin k) :=
      Nv.attach.image (fun (x : {x // x ∈ Nv}) =>
        have hxS : x.1 ∈ S := (Finset.mem_filter.mp x.2).1
        have hxv : x.1 ≠ v := (G.ne_of_adj (Finset.mem_filter.mp x.2).2).symm
        c' ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hxS⟩)⟩)
    have hused_lt : #used < k := by
      calc #used ≤ #Nv.attach := Finset.card_image_le
        _ = #Nv := Finset.card_attach
        _ < k := hlt
    have hfree_ne : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : used ⊆ Finset.univ := Finset.subset_univ _
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨col_v, hcol_v⟩ := hfree_ne
    have hcol_v_not : col_v ∉ used := (Finset.mem_sdiff.mp hcol_v).2
    apply hSnot
    refine ⟨SimpleGraph.Coloring.mk
      (fun u => if h : u.1 = v then col_v else c' ⟨u.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h, Finset.mem_coe.mp u.2⟩)⟩) ?_⟩
    intro a b hab
    by_cases ha : a.1 = v
    · have hb : b.1 ≠ v := by
        intro hb
        have hab' : G.Adj a.1 b.1 := hab
        rw [ha, hb] at hab'
        exact G.loopless.irrefl v hab'
      simp only [ha, hb, ↓reduceDIte]
      intro heq
      apply hcol_v_not
      rw [heq]
      refine Finset.mem_image.mpr ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp b.2, by rwa [← ha]⟩⟩,
        Finset.mem_attach _ _, rfl⟩
    · by_cases hb : b.1 = v
      · simp only [ha, hb, ↓reduceDIte]
        intro heq
        apply hcol_v_not
        rw [← heq]
        refine Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp a.2, (show G.Adj a.1 v by rwa [← hb]).symm⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      · simp only [ha, hb, ↓reduceDIte]
        exact c'.valid (show (G.induce (S' : Set V)).Adj _ _ from hab)

  have hSne : S.Nonempty := by
    by_contra! he
    apply hSnot
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    intro u
    have hbad (x : V) (hx : x ∈ S) : False := by simp [he] at hx
    exact (hbad u.1 (Finset.mem_coe.mp u.2)).elim
  obtain ⟨u, hu⟩ := hSne
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < #(S.filter (G.Adj u)) by
    have := hdeg_ge u hu
    omega)
  obtain ⟨hvS, huv⟩ := Finset.mem_filter.mp hv
  have hdeg (x : V) (hx : x ∈ S) : 4 ≤ (G.neighborSet x).ncard := by
    rw [ncard_neighborSet_eq_card_filter]
    exact (hdeg_ge x hx).trans
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S)))
  exact ⟨u, v, huv, by have := hdeg u hu; have := hdeg v hvS; omega⟩

private lemma independent_step {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hTF : G.CliqueFree 3) {k r : ℕ}
    (prev : ∀ B : Finset V, r ≤ #B →
      ∃ T ⊆ B, #T = k ∧ G.IsIndepSet (T : Set V)) :
    ∀ B : Finset V, r + k + 1 ≤ #B →
      ∃ T ⊆ B, #T = k + 1 ∧ G.IsIndepSet (T : Set V) := by
  intro B hB
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < #B by omega)
  let D := B.filter (G.Adj v)
  by_cases hD : k + 1 ≤ #D
  · obtain ⟨T, hTD, hT⟩ := Finset.exists_subset_card_eq hD
    refine ⟨T, hTD.trans (Finset.filter_subset _ _), hT, ?_⟩
    intro a ha b hb _
    exact not_adj_of_cliqueFree_three hTF
      (Finset.mem_filter.mp (hTD ha)).2.symm (Finset.mem_filter.mp (hTD hb)).2
  · let B' := (B \ D).erase v
    have hsub : D ⊆ B := Finset.filter_subset _ _
    have hv' : v ∈ B \ D := Finset.mem_sdiff.mpr ⟨hv, by simp [D]⟩
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    have hc' : #B' = #(B \ D) - 1 := Finset.card_erase_of_mem hv'
    obtain ⟨T, hTB, hT, hTi⟩ := prev B' (by omega)
    have hmem (x : V) (hx : x ∈ T) : x ≠ v ∧ x ∈ B ∧ ¬ G.Adj v x := by
      obtain ⟨hxv, hxB'⟩ := Finset.mem_erase.mp (hTB hx)
      obtain ⟨hxB, hxD⟩ := Finset.mem_sdiff.mp hxB'
      exact ⟨hxv, hxB, fun hvx => hxD (Finset.mem_filter.mpr ⟨hxB, hvx⟩)⟩
    refine ⟨insert v T, ?_, Finset.card_insert_of_notMem (fun hvT => (hmem v hvT).1 rfl) ▸ ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact (hmem x hx).2.1
    · omega
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with hav | haT
      · rcases Finset.mem_insert.mp hb with hbv | hbT
        · exact (hab (hav.trans hbv.symm)).elim
        · rw [hav]
          exact (hmem b hbT).2.2
      · rcases Finset.mem_insert.mp hb with hbv | hbT
        · rw [hbv]
          exact fun h => (hmem a haT).2.2 h.symm
        · exact hTi haT hbT hab

private lemma small_arithmetic (n e s : ℕ) (hn : 16 ≤ n) (hn' : n ≤ 27)
    (hs : 8 ≤ s) (hs' : 2 * s ≤ n) (he : 934 * n ^ 2 < 10000 * e)
    (hes : 4 * e ≤ n * s)
    (hi : 2 * n * (n - (s - 2)) ^ 2 < 25 * (n - 2 * (s - 2)) * e) :
    17 ≤ n ∧ n ≤ 20 ∧ s = 8 := by
  have hs13 : s ≤ 13 := by omega
  interval_cases n <;> interval_cases s <;> norm_num at * <;> omega

private lemma independent_union_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A T : Finset V)
    (hAT : Disjoint A T) (hA : G.IsIndepSet (A : Set V))
    (hT : G.IsIndepSet (T : Set V))
    (hcross : ∀ t ∈ T, #(A.filter (G.Adj t)) ≤ 2) :
    (G.induce ((A ∪ T : Finset V) : Set V)).edgeSet.ncard ≤ 2 * #T := by
  have hsum (B C : Finset V) :
      (∑ b ∈ B, #(C.filter (G.Adj b))) =
      ∑ b ∈ B, ∑ c ∈ C, if G.Adj b c then 1 else 0 := by
    simp only [Finset.card_filter]
  have hzero (B : Finset V) (hB : G.IsIndepSet (B : Set V)) :
      (∑ b ∈ B, ∑ c ∈ B, if G.Adj b c then (1 : ℕ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
    exact if_neg (fun h => hB hb hc h.ne h)
  have hswap : (∑ a ∈ A, ∑ t ∈ T, if G.Adj a t then (1 : ℕ) else 0) =
      ∑ t ∈ T, ∑ a ∈ A, if G.Adj t a then 1 else 0 := by
    rw [Finset.sum_comm]
    simp only [G.adj_comm]
  have he := two_mul_induce_edgeSet_ncard G (A ∪ T)
  change 2 * (G.induce ((A ∪ T : Finset V) : Set V)).edgeSet.ncard =
    ∑ b ∈ A ∪ T, #( (A ∪ T).filter (G.Adj b)) at he
  rw [hsum, Finset.sum_union hAT] at he
  simp_rw [Finset.sum_union hAT, Finset.sum_add_distrib] at he
  rw [hzero A hA, hzero T hT, hswap, zero_add, add_zero, ← hsum] at he
  have hle : (∑ t ∈ T, #(A.filter (G.Adj t))) ≤ 2 * #T := by
    calc
      _ ≤ ∑ _t ∈ T, (2 : ℕ) := Finset.sum_le_sum hcross
      _ = _ := by simp [Nat.mul_comm]
  omega

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1.H1 := by
  classical
  intro V _ G n N d e E R hTF hn hnot4 hed _ _ _ hI _ _ _ _ _ _ _ _ hAdj hcut _ hex _ hn' hC4
  obtain ⟨x, y, hxy, h8⟩ := has_large_edge G hnot4
  obtain ⟨u, v, huv, _, _, hes, hmax, _⟩ := hex
  let U₁ := (Finset.univ : Finset V).filter (G.Adj u)
  let U₂ := (Finset.univ : Finset V).filter (G.Adj v)
  let U := U₁ ∪ U₂
  let A := (U.erase u).erase v
  let B := (Finset.univ : Finset V) \ U
  let s := d u + d v
  have h₁ (z : V) : z ∈ U₁ ↔ G.Adj u z := by simp [U₁]
  have h₂ (z : V) : z ∈ U₂ ↔ G.Adj v z := by simp [U₂]
  have hdisj : Disjoint U₁ U₂ := by
    refine Finset.disjoint_left.mpr fun z hzu hzv => ?_
    exact not_adj_of_cliqueFree_three hTF huv ((h₂ z).mp hzv) ((h₁ z).mp hzu)
  have hU : #U = s := by
    rw [Finset.card_union_of_disjoint hdisj, ← ncard_neighborSet_eq_card_filter,
      ← ncard_neighborSet_eq_card_filter]
  have huU : u ∈ U := Finset.mem_union_right _ ((h₂ u).mpr huv.symm)
  have hvU : v ∈ U := Finset.mem_union_left _ ((h₁ v).mpr huv)
  have hvU' : v ∈ U.erase u := Finset.mem_erase.mpr ⟨huv.ne.symm, hvU⟩
  have hAcard : #A = s - 2 := by
    dsimp [A]
    rw [Finset.card_erase_of_mem hvU', Finset.card_erase_of_mem huU, hU]
    omega
  have hBcard : #B + s = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    simpa only [hU, Finset.card_univ] using h
  have hAmem (z : V) (hz : z ∈ A) :
      z ≠ v ∧ z ≠ u ∧ (G.Adj u z ∨ G.Adj v z) := by
    simpa [A, U, h₁, h₂, and_assoc] using hz
  have hAi : G.IsIndepSet (A : Set V) := by
    intro a ha b hb _
    obtain ⟨hav, hau, hua | hva⟩ := hAmem a ha
    obtain ⟨hbv, hbu, hub | hvb⟩ := hAmem b hb
    · exact not_adj_of_cliqueFree_three hTF hua.symm hub
    · exact fun hab => hC4 ⟨u, a, b, v, hbu.symm, hav, hua, hab, hvb.symm, huv.symm⟩
    · obtain ⟨hbv, hbu, hub | hvb⟩ := hAmem b hb
      · exact fun hab => hC4 ⟨v, a, b, u, hbv.symm, hau, hva, hab, hub.symm, huv⟩
      · exact not_adj_of_cliqueFree_three hTF hva.symm hvb
  have hi := (hI (A : Set V) hAi).2
  rw [Set.ncard_coe_finset, hAcard] at hi
  obtain ⟨hn17, hn20, hs⟩ :=
    small_arithmetic n e s hn hn' (h8.trans (hmax x y hxy)) (hAdj u v huv) hed hes hi
  have h0 (C : Finset V) (_ : 0 ≤ #C) :
      ∃ T ⊆ C, #T = 0 ∧ G.IsIndepSet (T : Set V) :=
    ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  have hOne := independent_step hTF h0
  have hTwo := independent_step hTF hOne
  have hThree := independent_step hTF hTwo
  have hFour := independent_step hTF hThree
  let k := (n + 1) / 2 - 6
  have hk : k = 3 ∨ k = 4 := by omega
  obtain ⟨T, hTB, hTk, hTi⟩ : ∃ T ⊆ B, #T = k ∧ G.IsIndepSet (T : Set V) := by
    rcases hk with h | h <;> rw [h]
    · exact hThree B (by norm_num; omega)
    · exact hFour B (by norm_num; omega)
  have hAT : Disjoint A T := by
    refine Finset.disjoint_left.mpr fun z hz hzt => ?_
    have hzU : z ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    exact (Finset.mem_sdiff.mp (hTB hzt)).2 hzU
  have hcross (t : V) (ht : t ∈ T) : #(A.filter (G.Adj t)) ≤ 2 := by
    have htu : t ≠ u := fun h => (Finset.mem_sdiff.mp (hTB ht)).2 (h ▸ huU)
    have htv : t ≠ v := fun h => (Finset.mem_sdiff.mp (hTB ht)).2 (h ▸ hvU)
    have hone (w : V) (htw : t ≠ w) (C : Finset V) (hC : ∀ z ∈ C, G.Adj w z) :
        #(C.filter (G.Adj t)) ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨haC, hta⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbC, htb⟩ := Finset.mem_filter.mp hb
      by_contra hab
      exact hC4 ⟨t, a, w, b, htw, hab, hta, (hC a haC).symm, hC b hbC, htb.symm⟩
    have hsub : A.filter (G.Adj t) ⊆ U₁.filter (G.Adj t) ∪ U₂.filter (G.Adj t) := by
      intro z hz
      obtain ⟨hzA, htz⟩ := Finset.mem_filter.mp hz
      rcases (hAmem z hzA).2.2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(h₁ z).mpr h, htz⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(h₂ z).mpr h, htz⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hu := hone u htu U₁ (fun z hz => (h₁ z).mp hz)
    have hv := hone v htv U₂ (fun z hz => (h₂ z).mp hz)
    omega
  have hE := independent_union_edges G A T hAT hAi hTi hcross
  have hsize : ((A ∪ T : Finset V) : Set V).ncard = (n + 1) / 2 := by
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hAT, hAcard, hTk, hs]
    omega
  have hbad := hcut ((A ∪ T : Finset V) : Set V) (by rw [hsize]; omega)
  rw [hsize] at hbad
  change 2 * ((n + 1) / 2) ^ 2 < 25 * (G.induce ((A ∪ T : Finset V) : Set V)).edgeSet.ncard at hbad
  change #T = (n + 1) / 2 - 6 at hTk
  exfalso
  interval_cases n <;> norm_num at * <;> omega
