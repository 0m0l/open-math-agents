import OMAReductions.R_opg_jorgensens_conjecture_R1

/-!
Proof of `opg-jorgensens-conjecture.R1.H1`:
every 6-connected graph on 8 vertices has complement of maximum degree at most 1,
so its vertices partition into 4 pairs covering all non-edges; contracting two cross-edges
between pairs produces a `K_6` minor.
-/

open OMA.S_opg_jorgensens_conjecture OMA.R_opg_jorgensens_conjecture_R1 SimpleGraph

private lemma exists_pairing_covering_nonedges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hmax1 : ∀ u v w : V, v ≠ u → w ≠ u → ¬ G.Adj u v → ¬ G.Adj u w → v = w) :
    ∀ (k : ℕ) (S : Finset V), S.card = 2 * k →
      ∃ f : Fin k → V × V,
        (∀ i, (f i).1 ∈ S ∧ (f i).2 ∈ S ∧ (f i).1 ≠ (f i).2) ∧
        (∀ i j, i ≠ j →
          (f i).1 ≠ (f j).1 ∧ (f i).1 ≠ (f j).2 ∧ (f i).2 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2) ∧
        (∀ i j, i ≠ j →
          G.Adj (f i).1 (f j).1 ∧ G.Adj (f i).1 (f j).2 ∧
          G.Adj (f i).2 (f j).1 ∧ G.Adj (f i).2 (f j).2) := by
  intro k
  induction k with
  | zero =>
    intro S _
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro S hS
    have hex_pair : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
        (∀ w ∈ S, w ≠ u → w ≠ v → G.Adj u w ∧ G.Adj v w) := by
      by_cases hne : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v
      · obtain ⟨u, hu, v, hv, huv, hna⟩ := hne
        refine ⟨u, hu, v, hv, huv, fun w _ hwu hwv => ⟨?_, ?_⟩⟩
        · by_contra hnuw
          exact hwv (hmax1 u w v hwu huv.symm hnuw hna)
        · by_contra hnvw
          exact hwu (hmax1 v w u hwv huv hnvw (fun h => hna h.symm))
      · push Not at hne
        have hpos : 0 < S.card := by omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        have hpos' : 0 < (S.erase u).card := by
          rw [Finset.card_erase_of_mem hu]; omega
        obtain ⟨v, hv'⟩ := Finset.card_pos.mp hpos'
        obtain ⟨hvu, hv⟩ := Finset.mem_erase.mp hv'
        refine ⟨u, hu, v, hv, hvu.symm, fun w hw hwu hwv =>
          ⟨hne u hu w hw hwu.symm, hne v hv w hw hwv.symm⟩⟩
    obtain ⟨u, hu, v, hv, huv, hadj_rest⟩ := hex_pair
    let S' : Finset V := (S.erase u).erase v
    have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have hS' : S'.card = 2 * k := by
      rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem hu, hS]
      omega
    obtain ⟨f', hf'mem, hf'disj, hf'adj⟩ := ih S' hS'
    let f : Fin (k + 1) → V × V := Fin.cases (u, v) f'
    have hmem_S' : ∀ x ∈ S', x ∈ S ∧ x ≠ u ∧ x ≠ v := by
      intro x hx
      obtain ⟨hxv, hxu_mem⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxu, hxS⟩ := Finset.mem_erase.mp hxu_mem
      exact ⟨hxS, hxu, hxv⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨hu, hv, huv⟩
      · intro j
        obtain ⟨h1, h2, h3⟩ := hf'mem j
        exact ⟨(hmem_S' _ h1).1, (hmem_S' _ h2).1, h3⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases (fun h => (h rfl).elim) ?_ j
        intro j' _
        obtain ⟨h1, h2, _⟩ := hf'mem j'
        obtain ⟨_, h1u, h1v⟩ := hmem_S' _ h1
        obtain ⟨_, h2u, h2v⟩ := hmem_S' _ h2
        exact ⟨h1u.symm, h2u.symm, h1v.symm, h2v.symm⟩
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro _
          obtain ⟨h1, h2, _⟩ := hf'mem i'
          obtain ⟨_, h1u, h1v⟩ := hmem_S' _ h1
          obtain ⟨_, h2u, h2v⟩ := hmem_S' _ h2
          exact ⟨h1u, h1v, h2u, h2v⟩
        · intro j' hij'
          exact hf'disj i' j' (fun h => hij' (congrArg Fin.succ h))
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases (fun h => (h rfl).elim) ?_ j
        intro j' _
        obtain ⟨h1, h2, _⟩ := hf'mem j'
        obtain ⟨h1S, h1u, h1v⟩ := hmem_S' _ h1
        obtain ⟨h2S, h2u, h2v⟩ := hmem_S' _ h2
        exact ⟨(hadj_rest _ h1S h1u h1v).1, (hadj_rest _ h2S h2u h2v).1,
          (hadj_rest _ h1S h1u h1v).2, (hadj_rest _ h2S h2u h2v).2⟩
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro _
          obtain ⟨h1, h2, _⟩ := hf'mem i'
          obtain ⟨h1S, h1u, h1v⟩ := hmem_S' _ h1
          obtain ⟨h2S, h2u, h2v⟩ := hmem_S' _ h2
          exact ⟨(hadj_rest _ h1S h1u h1v).1.symm, (hadj_rest _ h1S h1u h1v).2.symm,
            (hadj_rest _ h2S h2u h2v).1.symm, (hadj_rest _ h2S h2u h2v).2.symm⟩
        · intro j' hij'
          exact hf'adj i' j' (fun h => hij' (congrArg Fin.succ h))

private lemma connected_pair {V : Type*} (G : SimpleGraph V) {x y : V} (hadj : G.Adj x y) :
    (G.induce ({x, y} : Set V)).Connected := by
  refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨x, Set.mem_insert x _⟩⟩ }
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Reachable.refl _
  · exact Adj.reachable hadj
  · exact Adj.reachable hadj.symm
  · exact Reachable.refl _

private lemma connected_singleton {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected := by
  refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨x, Set.mem_singleton x⟩⟩ }
  have hab : a = b := (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  subst hab
  exact Reachable.refl _

theorem OMA.solution : OMA.R_opg_jorgensens_conjecture_R1.H1 := by
  classical
  intro V _ G hcard h6 hnoK6
  exfalso
  apply hnoK6
  have hmax1 : ∀ u v w : V, v ≠ u → w ≠ u → ¬ G.Adj u v → ¬ G.Adj u w → v = w := by
    intro u v w hvu hwu hnuv hnuw
    by_contra hvw
    have hdeg : 6 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact isKConnected_le_degree G h6 u
    have hsub : G.neighborFinset u ⊆ ((Finset.univ.erase u).erase v).erase w := by
      intro x hx
      have hxu : G.Adj u x := (G.mem_neighborFinset u x).mp hx
      refine Finset.mem_erase.mpr ⟨fun h => hnuw (h ▸ hxu),
        Finset.mem_erase.mpr ⟨fun h => hnuv (h ▸ hxu),
          Finset.mem_erase.mpr ⟨(G.ne_of_adj hxu).symm, Finset.mem_univ x⟩⟩⟩
    have hv_in : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
    have hw_in : w ∈ (Finset.univ.erase u).erase v :=
      Finset.mem_erase.mpr ⟨Ne.symm hvw, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hw_in, Finset.card_erase_of_mem hv_in,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard] at hle
    omega
  obtain ⟨f, hfmem, hfdisj, hfadj⟩ :=
    exists_pairing_covering_nonedges G hmax1 4 Finset.univ (by rw [Finset.card_univ, hcard])
  let a1 := (f 0).1; let a2 := (f 0).2
  let b1 := (f 1).1; let b2 := (f 1).2
  let c1 := (f 2).1; let c2 := (f 2).2
  let d1 := (f 3).1; let d2 := (f 3).2
  let B : Fin 6 → Set V := fun i =>
    match i with
    | 0 => {a1, b1}
    | 1 => {c1, d1}
    | 2 => {a2}
    | 3 => {b2}
    | 4 => {c2}
    | 5 => {d2}
  have h01 := hfadj 0 1 (by decide)
  have h02 := hfadj 0 2 (by decide)
  have h03 := hfadj 0 3 (by decide)
  have h12 := hfadj 1 2 (by decide)
  have h13 := hfadj 1 3 (by decide)
  have h23 := hfadj 2 3 (by decide)
  have d01 := hfdisj 0 1 (by decide)
  have d02 := hfdisj 0 2 (by decide)
  have d03 := hfdisj 0 3 (by decide)
  have d12 := hfdisj 1 2 (by decide)
  have d13 := hfdisj 1 3 (by decide)
  have d23 := hfdisj 2 3 (by decide)
  have m0 := (hfmem 0).2.2
  have m1 := (hfmem 1).2.2
  have m2 := (hfmem 2).2.2
  have m3 := (hfmem 3).2.2
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨a1, Set.mem_insert _ _⟩
    · exact ⟨c1, Set.mem_insert _ _⟩
    · exact ⟨a2, Set.mem_singleton _⟩
    · exact ⟨b2, Set.mem_singleton _⟩
    · exact ⟨c2, Set.mem_singleton _⟩
    · exact ⟨d2, Set.mem_singleton _⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl
      all_goals (first | (rcases hy with hy | hy) | skip)
      all_goals
        first | exact m0 hy | exact m0 hy.symm | exact m1 hy | exact m1 hy.symm
              | exact m2 hy | exact m2 hy.symm | exact m3 hy | exact m3 hy.symm
              | exact d01.1 hy | exact d01.1 hy.symm | exact d01.2.1 hy | exact d01.2.1 hy.symm
              | exact d01.2.2.1 hy | exact d01.2.2.1 hy.symm | exact d01.2.2.2 hy | exact d01.2.2.2 hy.symm
              | exact d02.1 hy | exact d02.1 hy.symm | exact d02.2.1 hy | exact d02.2.1 hy.symm
              | exact d02.2.2.1 hy | exact d02.2.2.1 hy.symm | exact d02.2.2.2 hy | exact d02.2.2.2 hy.symm
              | exact d03.1 hy | exact d03.1 hy.symm | exact d03.2.1 hy | exact d03.2.1 hy.symm
              | exact d03.2.2.1 hy | exact d03.2.2.1 hy.symm | exact d03.2.2.2 hy | exact d03.2.2.2 hy.symm
              | exact d12.1 hy | exact d12.1 hy.symm | exact d12.2.1 hy | exact d12.2.1 hy.symm
              | exact d12.2.2.1 hy | exact d12.2.2.1 hy.symm | exact d12.2.2.2 hy | exact d12.2.2.2 hy.symm
              | exact d13.1 hy | exact d13.1 hy.symm | exact d13.2.1 hy | exact d13.2.1 hy.symm
              | exact d13.2.2.1 hy | exact d13.2.2.1 hy.symm | exact d13.2.2.2 hy | exact d13.2.2.2 hy.symm
              | exact d23.1 hy | exact d23.1 hy.symm | exact d23.2.1 hy | exact d23.2.1 hy.symm
              | exact d23.2.2.1 hy | exact d23.2.2.1 hy.symm | exact d23.2.2.2 hy | exact d23.2.2.2 hy.symm
  · intro i
    fin_cases i
    · exact connected_pair G h01.1
    · exact connected_pair G h23.1
    · exact connected_singleton G a2
    · exact connected_singleton G b2
    · exact connected_singleton G c2
    · exact connected_singleton G d2
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · exact ⟨a1, Set.mem_insert _ _, c1, Set.mem_insert _ _, h02.1⟩
    · exact ⟨b1, Or.inr rfl, a2, rfl, h01.2.2.1.symm⟩
    · exact ⟨a1, Set.mem_insert _ _, b2, rfl, h01.2.1⟩
    · exact ⟨a1, Set.mem_insert _ _, c2, rfl, h02.2.1⟩
    · exact ⟨a1, Set.mem_insert _ _, d2, rfl, h03.2.1⟩
    · exact ⟨c1, Set.mem_insert _ _, a1, Set.mem_insert _ _, h02.1.symm⟩
    · exact ⟨c1, Set.mem_insert _ _, a2, rfl, h02.2.2.1.symm⟩
    · exact ⟨c1, Set.mem_insert _ _, b2, rfl, h12.2.2.1.symm⟩
    · exact ⟨d1, Or.inr rfl, c2, rfl, h23.2.2.1.symm⟩
    · exact ⟨c1, Set.mem_insert _ _, d2, rfl, h23.2.1⟩
    · exact ⟨a2, rfl, b1, Or.inr rfl, h01.2.2.1⟩
    · exact ⟨a2, rfl, c1, Set.mem_insert _ _, h02.2.2.1⟩
    · exact ⟨a2, rfl, b2, rfl, h01.2.2.2⟩
    · exact ⟨a2, rfl, c2, rfl, h02.2.2.2⟩
    · exact ⟨a2, rfl, d2, rfl, h03.2.2.2⟩
    · exact ⟨b2, rfl, a1, Set.mem_insert _ _, h01.2.1.symm⟩
    · exact ⟨b2, rfl, c1, Set.mem_insert _ _, h12.2.2.1⟩
    · exact ⟨b2, rfl, a2, rfl, h01.2.2.2.symm⟩
    · exact ⟨b2, rfl, c2, rfl, h12.2.2.2⟩
    · exact ⟨b2, rfl, d2, rfl, h13.2.2.2⟩
    · exact ⟨c2, rfl, a1, Set.mem_insert _ _, h02.2.1.symm⟩
    · exact ⟨c2, rfl, d1, Or.inr rfl, h23.2.2.1⟩
    · exact ⟨c2, rfl, a2, rfl, h02.2.2.2.symm⟩
    · exact ⟨c2, rfl, b2, rfl, h12.2.2.2.symm⟩
    · exact ⟨c2, rfl, d2, rfl, h23.2.2.2⟩
    · exact ⟨d2, rfl, a1, Set.mem_insert _ _, h03.2.1.symm⟩
    · exact ⟨d2, rfl, c1, Set.mem_insert _ _, h23.2.1.symm⟩
    · exact ⟨d2, rfl, a2, rfl, h03.2.2.2.symm⟩
    · exact ⟨d2, rfl, b2, rfl, h13.2.2.2.symm⟩
    · exact ⟨d2, rfl, c2, rfl, h23.2.2.2.symm⟩
