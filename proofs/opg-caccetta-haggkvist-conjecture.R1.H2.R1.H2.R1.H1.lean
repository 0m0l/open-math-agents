import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1

-- Uses the merged chordless-region and closed-walk lemmas from
-- reductions/opg-caccetta-haggkvist-conjecture.R1.H2.R1.lean and
-- reductions/opg-caccetta-haggkvist-conjecture.R1.lean. Apache-2.0.
open Finset OMA.S_opg_caccetta_haggkvist_conjecture

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ G _ r hr hn hl hd _ _ hfree _ _
  subst r
  exfalso
  let N (v : V) := univ.filter (G.Adj v)
  let I (v : V) := univ.filter (fun y => G.Adj y v)
  have noTwo {x y : V} (a : G.Adj x y) (b : G.Adj y x) : False := by
    let f (i : ℕ) := if i = 1 then y else x
    apply hfree
    obtain ⟨k, h, c⟩ := OMA.R_opg_caccetta_haggkvist_conjecture_R1.cycle_of_closed_walk
      G hl 2 f (by decide) (by simp [f]) (by intro i hi; interval_cases i <;> simp_all [f])
    exact ⟨k, by omega, c⟩
  have noThree {x y z : V} (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj z x) : False := by
    let f (i : ℕ) := if i = 1 then y else if i = 2 then z else x
    apply hfree
    exact OMA.R_opg_caccetta_haggkvist_conjecture_R1.cycle_of_closed_walk
      G hl 3 f (by decide) (by simp [f]) (by intro i hi; interval_cases i <;> simp_all [f])
  let E (v : V) := (insert v (I v ∪ N v))ᶜ
  have ncard (v : V) : (N v).card = 4 := hd v
  have partition (v : V) : (E v).card + (I v).card + 5 = Fintype.card V := by
    have dis : Disjoint (I v) (N v) := disjoint_left.mpr fun x hx hy =>
      noTwo (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hv : v ∉ I v ∪ N v := by simp [I, N, hl]
    have h := card_add_card_compl (insert v (I v ∪ N v))
    rw [card_insert_of_notMem hv, card_union_of_disjoint dis, ncard] at h
    dsimp [E]
    omega
  have cover (v b : V) (hb : b ∈ N v) : N b ⊆ (N v).filter (G.Adj b) ∪ E v := by
    intro y hy
    have hvb := (mem_filter.mp hb).2
    have hby := (mem_filter.mp hy).2
    by_cases h : y ∈ N v
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hby⟩)
    · apply mem_union_right _
      have hyne : y ≠ v := fun e => noTwo hvb (e ▸ hby)
      have hyi : y ∉ I v := fun m => noThree hvb hby (mem_filter.mp m).2
      simp [E, hyne, hyi, h]
  have structureAt (v : V) (hi : 4 ≤ (I v).card) :
      (E v).card = 3 ∧ ∀ b ∈ N v, ((N v).filter (G.Adj b)).card ≤ 1 ∧ E v ⊆ N b := by
    have p := partition v
    have ec : (E v).card < 4 := by omega
    have nb : (N v).Nonempty := card_pos.mp (by rw [ncard]; decide)
    obtain ⟨C,hC,long,thin⟩ := OMA.CHChord.chordless_region G hl (N v) (E v) nb
      (fun b hb y e => by
        have h := cover v b hb (mem_filter.mpr ⟨mem_univ _,e⟩)
        exact (mem_union.mp h).imp (fun m => (mem_filter.mp m).1) id)
      4 ec (fun x => (hd x).ge) 3 hfree
    have eqC : C = N v := eq_of_subset_of_card_le hC (by rw [ncard]; omega)
    subst C
    have bound (b : V) (hb : b ∈ N v) := (card_le_card (cover v b hb)).trans (card_union_le _ _)
    obtain ⟨b,hb⟩ := nb
    have sumBound := bound b hb
    rw [ncard] at sumBound
    have ec' : (E v).card = 3 := by have := thin b hb; omega
    refine ⟨ec', fun a ha => ⟨thin a ha, ?_⟩⟩
    have equal : N a = (N v).filter (G.Adj a) ∪ E v :=
      eq_of_subset_of_card_le (cover v a ha) (by
        have := card_union_le ((N v).filter (G.Adj a)) (E v)
        have := thin a ha
        rw [ncard]
        omega)
    rw [equal]
    exact subset_union_right
  have upper (v : V) : (I v).card ≤ 4 := by
    by_contra! bad
    have := (structureAt v (by omega)).1
    have := partition v
    omega
  have equalIn (v : V) : (I v).card = 4 := by
    have sumEq : (∑ x : V, (I x).card) = ∑ _x : V, 4 := by
      calc
        _ = ∑ x : V, outdegree G x := (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj).symm
        _ = _ := by simp_rw [hd]
    by_contra bad
    exact (ne_of_lt (sum_lt_sum (fun x _ => upper x) ⟨v, mem_univ _, by have := upper v; omega⟩)) sumEq
  let v : V := Classical.choice inferInstance
  obtain ⟨b,hb⟩ : (N v).Nonempty := card_pos.mp (by rw [ncard]; decide)
  have s := structureAt v (equalIn v).ge
  have hc := (card_le_card (cover v b hb)).trans (card_union_le _ _)
  rw [ncard] at hc
  obtain ⟨c,hm⟩ : ((N v).filter (G.Adj b)).Nonempty := card_pos.mp (by have := s.1; omega)
  obtain ⟨hcv,hbc⟩ := mem_filter.mp hm
  have hcb : c ∈ N b := mem_filter.mpr ⟨mem_univ _,hbc⟩
  have sub : E v ⊆ (N b).filter (G.Adj c) := fun x hx =>
    mem_filter.mpr ⟨(s.2 b hb).2 hx, (mem_filter.mp ((s.2 c hcv).2 hx)).2⟩
  have := card_le_card sub
  have := ((structureAt b (equalIn b).ge).2 c hcb).1
  have := s.1
  omega
