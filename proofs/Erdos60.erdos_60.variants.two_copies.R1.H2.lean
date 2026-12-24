import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1

/-! Closing a three-edge path gives a four-cycle copy. The neighbors other
than the two endpoints recover the internal vertices from the copy. -/
open SimpleGraph Finset

private lemma copyAdj {n : ℕ} {G : SimpleGraph (Fin n)} (c : Copy (cycleGraph 4) G)
    {i : Fin 4} {w : Fin n} :
    c.toSubgraph.Adj (c i) w ↔ ∃ j, (cycleGraph 4).Adj i j ∧ c j = w := by
  simp [Copy.toSubgraph, Subgraph.map_adj, Relation.Map]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    have e := c.injective ha
    exact ⟨b, e ▸ hab, hb⟩
  · rintro ⟨j, hj, hj'⟩
    exact ⟨i, j, hj, rfl, hj'⟩

private lemma recoverNeighbor {n : ℕ} {G : SimpleGraph (Fin n)} (c : Copy (cycleGraph 4) G)
    {i j k : Fin 4} {w : Fin n}
    (neighbors : ∀ a, (cycleGraph 4).Adj i a → a = j ∨ a = k)
    (adj : c.toSubgraph.Adj (c i) w) (other : w ≠ c k) : c j = w := by
  obtain ⟨a, ha, eq⟩ := (copyAdj c).mp adj
  rcases neighbors a ha with rfl | rfl
  · exact eq
  · exact (other eq.symm).elim

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R1.H2 := by
  intro n F G _ hFG u v hnot huv
  classical
  let path (p : Fin n × Fin n) := F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v
  let copy (p : Fin n × Fin n) (hp : path p) : Copy (cycleGraph 4) G := by
    have ha := hp.1
    have hb := hp.2.1
    have hc := hp.2.2
    let f : Fin 4 → Fin n := ![u, p.1, p.2, v]
    refine ⟨⟨f, ?_⟩, ?_⟩
    · intro i j hij
      have a := hFG ha
      have b := hFG hb
      have c := hFG hc
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [f, a, b, c, huv, a.symm, b.symm, c.symm, huv.symm]
    · have h1 := ha.ne
      have h2 : u ≠ p.2 := fun e => hnot (by simpa [← e] using hc)
      have h3 := huv.ne
      have h4 := hb.ne
      have h5 : p.1 ≠ v := fun e => hnot (by simpa [e] using ha)
      have h6 := hc.ne
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp [f] at eq ⊢ <;> simp_all
  let image (p : Fin n × Fin n) : G.Subgraph :=
    if hp : path p then (copy p hp).toSubgraph else ⊥
  unfold copyCount
  apply card_le_card_of_injOn image
  · intro p hp
    have h : path p := (mem_filter.mp hp).2
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, image, dif_pos h]
    exact ⟨Copy.isoToSubgraph _⟩
  · intro p hp q hq same
    have hp' : path p := (mem_filter.mp (mem_coe.mp hp)).2
    have hq' : path q := (mem_filter.mp (mem_coe.mp hq)).2
    simp only [image, dif_pos hp', dif_pos hq'] at same
    have left : (copy p hp').toSubgraph.Adj u p.1 :=
      (copyAdj (copy p hp') (i := 0)).mpr ⟨1, by decide, rfl⟩
    have right : (copy p hp').toSubgraph.Adj v p.2 :=
      (copyAdj (copy p hp') (i := 3)).mpr ⟨2, by decide, rfl⟩
    rw [same] at left right
    apply Prod.ext <;> symm
    · exact recoverNeighbor (copy q hq') (i := 0) (j := 1) (k := 3) (by decide) left
        (fun e => by
          change p.1 = v at e
          exact hnot (by simpa [e] using hp'.1))
    · exact recoverNeighbor (copy q hq') (i := 3) (j := 2) (k := 0) (by decide) right
        (fun e => by
          change p.2 = u at e
          exact hnot (by simpa [e] using hp'.2.2))
