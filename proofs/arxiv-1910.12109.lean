import OMAStatements.S_arxiv_1910_12109

open OMA.S_arxiv_1910_12109 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_12109.main := by
  intro V G hd hc f z5
  classical
  let z0 (v : V) : Finset (Fin 4) := Finset.univ.filter (fun i => ¬ G.Adj v (f i))
  have z2 (v : V) (hv : ∃ i : Fin 4, G.Adj v (f i)) : (z0 v).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro i j hi hj
    by_contra hij
    obtain ⟨k, hk⟩ := hv
    exact hc v (f k) (f i) (f j) (fun h => hij (f.injective h)) hk
      (by simpa [z0] using hi) (by simpa [z0] using hj)
      (z5 k i) (z5 k j) (z5 i j)
  have z6 (u v : V) (z7 : G.Adj u v)
      (hu : ∃ i : Fin 4, G.Adj u (f i)) (hv : ∃ i : Fin 4, G.Adj v (f i)) : False := by
    let z3 : Finset (Fin 4) := Finset.univ \ (z0 u ∪ z0 v)
    have z10 := Finset.card_union_le (z0 u) (z0 v)
    have z9 : z3.card = 4 - (z0 u ∪ z0 v).card := by
      change (Finset.univ \ (z0 u ∪ z0 v)).card = _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp
    have z8 : 1 < z3.card := by
      have z11 := z2 u hu
      have z12 := z2 v hv
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp z8
    have z1 {k : Fin 4} (hk : k ∈ z3) : G.Adj u (f k) ∧ G.Adj v (f k) := by
      simpa [z3, z0] using hk
    exact hd u v (f i) (f j) (fun h => hij (f.injective h)) z7
      (z1 hi).1 (z1 hj).1 (z1 hi).2 (z1 hj).2 (z5 i j)
  have z4 (u v : V) (z7 : G.Adj u v)
      (hu : ¬ ∃ i : Fin 4, G.Adj u (f i)) (hv : ¬ ∃ i : Fin 4, G.Adj v (f i)) : False := by
    exact hc u v (f 0) (f 1) (fun h => (by decide : (0 : Fin 4) ≠ 1) (f.injective h)) z7
      (fun h => hu ⟨0, h⟩) (fun h => hu ⟨1, h⟩)
      (fun h => hv ⟨0, h⟩) (fun h => hv ⟨1, h⟩) (z5 0 1)
  refine ⟨(fun v => if ∃ i : Fin 4, G.Adj v (f i) then (1 : Fin 2) else 0), fun {u v} z7 => ?_⟩
  by_cases hu : ∃ i : Fin 4, G.Adj u (f i) <;> by_cases hv : ∃ i : Fin 4, G.Adj v (f i)
  · exact (z6 u v z7 hu hv).elim
  · simp [hu, hv]
  · simp [hu, hv]
  · exact (z4 u v z7 hu hv).elim
