import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1

open SimpleGraph Erdos567
open scoped Classical

private lemma card_ordered_edges_eq_ncard {n : ℕ} (H : SimpleGraph (Fin n)) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card =
      H.edgeSet.ncard := by
  classical
  let E_ord : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  have hbij : E_ord.card = H.edgeFinset.card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [SimpleGraph.mem_edgeFinset]
      exact (Finset.mem_filter.mp hp).2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · omega
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hne : u ≠ v := huv.ne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, huv⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, huv.symm⟩, Sym2.eq_swap⟩
  rw [hbij, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_ii_R1.H1 := by
  rintro ⟨C₀, hC₀, hram⟩
  refine ⟨(C₀ : ℝ), by exact_mod_cast (show 0 < C₀ by omega), ?_⟩
  intro n H inst hdeg
  have hnoiso : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w := by
    intro v
    have hpos : 0 < (H.neighborFinset v).card := hdeg v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (SimpleGraph.mem_neighborFinset H v w).mp hw⟩
  clear hdeg inst
  let m : ℕ := (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
  have hm_eq : m = H.edgeSet.ncard := card_ordered_edges_eq_ncard H
  have hle_nat : graphRamsey K33 H ≤ C₀ * m := by
    apply Nat.sInf_le
    intro C
    have hramC := hram n H hnoiso
    rcases hramC C with ⟨a, b, ha, hb, hdisj, hadj⟩ | ⟨g, hg, hnot⟩
    · left
      refine ⟨⟨⟨Sum.elim a b, ?_⟩, ?_⟩⟩
      · intro x y hxy
        rcases x with i | i <;> rcases y with j | j
        · simp [K33, completeBipartiteGraph] at hxy
        · exact hadj i j
        · exact (hadj j i).symm
        · simp [K33, completeBipartiteGraph] at hxy
      · intro x y hxy
        rcases x with i | i <;> rcases y with j | j
        · exact congrArg Sum.inl (ha hxy)
        · exact (hdisj i j hxy).elim
        · exact (hdisj j i hxy.symm).elim
        · exact congrArg Sum.inr (hb hxy)
    · right
      refine ⟨⟨⟨g, ?_⟩, hg⟩⟩
      intro u v huv
      exact ⟨fun h => huv.ne (hg h), hnot u v huv⟩
  rw [hm_eq] at hle_nat
  exact_mod_cast hle_nat
