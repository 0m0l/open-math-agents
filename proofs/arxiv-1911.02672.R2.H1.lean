import OMAReductions.R_arxiv_1911_02672_R2

open OMA.S_arxiv_1911_02672

-- Step arxiv-1911.02672.R2.H1: hypothesis H1 of reduction arxiv-1911.02672.R2
-- Credit: @bigfish170
-- Greedy list-coloring architecture: @mrcoven94 and @minimumnz (desk notes)
-- H1 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]     (L : V → Finset ℕ),     Fintype.card V ≤ 3 →     (∀ v, 1 ≤ G.degree v) →     (∀ v, ⌈(((G.degree v + 1 + localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card) →     ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

theorem OMA.solution : OMA.R_arxiv_1911_02672_R2.H1 := by
  classical
  intro V _ G _ L hV hpos hL
  have hdeg_le2 : ∀ v, G.degree v ≤ 2 := by
    intro v
    have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hV)
  have hω2 : ∀ v, 2 ≤ localOmega G v := by
    intro v
    have hposdeg : 0 < (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact hpos v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hposdeg
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hbdd : BddAbove {n | ∃ s : Finset V, v ∈ s ∧ G.IsClique (s : Set V) ∧ s.card = n} := by
      refine ⟨Fintype.card V, ?_⟩
      rintro n ⟨s, _, _, rfl⟩
      exact Finset.card_le_univ s
    unfold localOmega
    refine le_csSup hbdd ?_
    refine ⟨{v, w}, by simp, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hxy rfl).elim
    · simp [hadj.ne]
  have hcard_ge : ∀ v, G.degree v + 1 ≤ (L v).card := by
    intro v
    have hlt_div : (G.degree v : ℚ) <
        (((G.degree v + 1 + localOmega G v : ℕ) : ℚ) / 2) := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
      have h : 2 * G.degree v < G.degree v + 1 + localOmega G v := by
        have := hdeg_le2 v
        have := hω2 v
        omega
      rw [mul_comm (G.degree v : ℚ) 2]
      exact_mod_cast h
    have hleceil : G.degree v + 1 ≤
        ⌈(((G.degree v + 1 + localOmega G v : ℕ) : ℚ) / 2)⌉₊ := by
      rw [Nat.add_one_le_ceil_iff]
      exact hlt_div
    exact hleceil.trans (hL v)
  have color : ∀ s : Finset V, ∃ c : V → ℕ,
      (∀ v ∈ s, c v ∈ L v) ∧
      (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨fun _ => 0, ?_, ?_⟩
        · intro v hv
          simp at hv
        · intro u hu
          simp at hu
    | @insert a s ha ih =>
        rcases ih with ⟨c, hc_mem, hc_adj⟩
        let forbidden : Finset ℕ := ((G.neighborFinset a) ∩ s).image c
        have hforb_card : forbidden.card ≤ G.degree a := by
          calc
            forbidden.card ≤ ((G.neighborFinset a) ∩ s).card := Finset.card_image_le
            _ ≤ (G.neighborFinset a).card := Finset.card_le_card Finset.inter_subset_left
            _ = G.degree a := G.card_neighborFinset_eq_degree a
        have hlt : forbidden.card < (L a).card := by
          have := hcard_ge a
          omega
        obtain ⟨col, hcol_mem, hcol_notMem⟩ :=
          Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨Function.update c a col, ?_, ?_⟩
        · intro u hu
          rw [Finset.mem_insert] at hu
          rcases hu with rfl | hu
          · simpa using hcol_mem
          · have hua : u ≠ a := by
              intro h
              exact ha (h ▸ hu)
            rw [Function.update_of_ne hua col c]
            exact hc_mem u hu
        · intro u hu v hv hadj
          rw [Finset.mem_insert] at hu hv
          rcases hu with hu | hu
          · subst u
            rcases hv with hv | hv
            · subst v
              exact (hadj.ne rfl).elim
            · have hva : v ≠ a := hadj.ne.symm
              have hv_forb : v ∈ (G.neighborFinset a) ∩ s :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a v).mpr hadj, hv⟩
              have hne : col ≠ c v := by
                intro h
                apply hcol_notMem
                exact Finset.mem_image.mpr ⟨v, hv_forb, h.symm⟩
              rw [Function.update_self, Function.update_of_ne hva col c]
              exact hne
          · rcases hv with hv | hv
            · subst v
              have hua : u ≠ a := hadj.ne
              have hu_forb : u ∈ (G.neighborFinset a) ∩ s :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a u).mpr hadj.symm, hu⟩
              have hne : c u ≠ col := by
                intro h
                apply hcol_notMem
                exact Finset.mem_image.mpr ⟨u, hu_forb, h⟩
              rw [Function.update_of_ne hua col c, Function.update_self]
              exact hne
            · have hua : u ≠ a := by
                intro h
                exact ha (h ▸ hu)
              have hva : v ≠ a := by
                intro h
                exact ha (h ▸ hv)
              rw [Function.update_of_ne hua col c, Function.update_of_ne hva col c]
              exact hc_adj u hu v hv hadj
  obtain ⟨c, hc_mem, hc_adj⟩ := color Finset.univ
  refine ⟨c, ?_, ?_⟩
  · intro v
    exact hc_mem v (Finset.mem_univ v)
  · intro u v hadj
    exact hc_adj u (Finset.mem_univ u) v (Finset.mem_univ v) hadj