import OMAReductions.R_arxiv_1911_02672_R2

-- Step arxiv-1911.02672.R2.H1: hypothesis H1 of reduction arxiv-1911.02672.R2
-- Credit: @JosephCarmichael
-- Thanks to @mrcoven94 (note #2503406) and @minimumnz (note #2503450).

open OMA.S_arxiv_1911_02672

private lemma localOmega_ge_two_of_degree_pos {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (hdeg : 1 ≤ G.degree v) :
    2 ≤ localOmega G v := by
  classical
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
  have hne : v ≠ w := G.ne_of_adj hvw
  have hbdd : BddAbove {n | ∃ s : Finset V, v ∈ s ∧ G.IsClique (s : Set V) ∧ s.card = n} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨s, _, _, rfl⟩
    exact Finset.card_le_univ s
  unfold localOmega
  refine le_csSup hbdd ⟨{v, w}, by simp, ?_, Finset.card_pair hne⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact hvw
  · exact hvw.symm
  · exact (hxy rfl).elim

private lemma degree_le_two_of_card_le_three {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 3) (v : V) :
    G.degree v ≤ 2 := by
  classical
  have hnotmem : v ∉ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  have hsub : insert v (G.neighborFinset v) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_univ] at hle
  omega

private lemma list_colorable_of_degree_lt {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : V → Finset ℕ) (hL : ∀ v, G.degree v < (L v).card) :
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  suffices h : ∀ S : Finset V, ∃ c : V → ℕ, (∀ v ∈ S, c v ∈ L v) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v by
    obtain ⟨c, hcL, hcAdj⟩ := h Finset.univ
    exact ⟨c, fun v => hcL v (Finset.mem_univ v),
      fun u v hadj => hcAdj u (Finset.mem_univ u) v (Finset.mem_univ v) hadj⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c, hcL, hcAdj⟩ := ih
    have hlt : ((G.neighborFinset a).image c).card < (L a).card :=
      Finset.card_image_le.trans_lt (by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hL a)
    obtain ⟨col, hcolL, hcolFresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have havoid : ∀ w, G.Adj a w → col ≠ c w := by
      intro w haw heq
      exact hcolFresh (Finset.mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset G a w).mpr haw, heq.symm⟩)
    refine ⟨Function.update c a col, ?_, ?_⟩
    · intro v hv
      by_cases hva : v = a
      · subst hva
        simpa using hcolL
      · rw [Function.update_of_ne hva]
        exact hcL v ((Finset.mem_insert.mp hv).resolve_left hva)
    · intro u hu v hv hadj
      by_cases hua : u = a
      · subst hua
        have hva : v ≠ u := (G.ne_of_adj hadj).symm
        rw [Function.update_self, Function.update_of_ne hva]
        exact havoid v hadj
      · by_cases hva : v = a
        · subst hva
          rw [Function.update_of_ne hua, Function.update_self]
          exact (havoid u hadj.symm).symm
        · rw [Function.update_of_ne hua, Function.update_of_ne hva]
          exact hcAdj u ((Finset.mem_insert.mp hu).resolve_left hua)
            v ((Finset.mem_insert.mp hv).resolve_left hva) hadj

theorem OMA.solution : OMA.R_arxiv_1911_02672_R2.H1 := by
  intro V _ G _ L hcard hdeg hlist
  refine list_colorable_of_degree_lt G L fun v => ?_
  have hom : 2 ≤ localOmega G v := localOmega_ge_two_of_degree_pos G v (hdeg v)
  have hd2 : G.degree v ≤ 2 := degree_le_two_of_card_le_three G hcard v
  have hceil : G.degree v + 1 ≤ ⌈(((G.degree v + 1 + localOmega G v : ℕ) : ℚ) / 2)⌉₊ := by
    by_contra hlt
    have hle : ⌈(((G.degree v + 1 + localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ G.degree v := by omega
    have hq : (((G.degree v + 1 + localOmega G v : ℕ) : ℚ) / 2) ≤ (G.degree v : ℚ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have hnat : G.degree v + 1 + localOmega G v ≤ 2 * G.degree v := by
      have : ((G.degree v + 1 + localOmega G v : ℕ) : ℚ) ≤ ((2 * G.degree v : ℕ) : ℚ) := by
        push_cast at hq ⊢
        linarith
      exact_mod_cast this
    omega
  exact Nat.lt_of_succ_le (hceil.trans (hlist v))
