import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @sovrana

/-!
# Alon-Tarsi snark core with a heavy edge: the bound `4/3 |E| + 2`

Let `pq` be a heavy edge of a cubic graph and `S`, `T` the two even sets of `heavy_edge`, which
cover every edge except `pq` (and miss `pq`, since the graph has no 4-flow). Let `J` be a 2-factor
through `pq`. The three even sets `(S ∆ T) ∆ J`, `S ∆ J` and `T ∆ J` cover every edge: each edge
other than `pq` lies in two of them if it is outside `J` and in one if it is in `J`, and `pq` lies
in all three. Their total size is `2 |E| - |J| + 2 = 4/3 |E| + 2`, so Veblen's theorem gives a cycle
cover of that length, at most `7/5 |E|` as soon as `|E| ≥ 30`.
What is left:
* `H1`: bridgeless cubic graphs with fewer than `30` edges (at most `18` vertices) and no 4-flow;
* `H2`: every edge of a bridgeless cubic graph lies in a 2-factor (Schonberger 1934, Plesnik 1972:
  a bridgeless cubic graph minus one edge has a perfect matching, by Tutte's theorem).
-/

open Finset SimpleGraph

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-- Symmetric difference of two even edge sets is even. -/
lemma even_sd {V : Type} [Fintype V] [DecidableEq V] (X Y : Finset (Sym2 V))
    (hX : ∀ v, Even (X.filter (v ∈ ·)).card) (hY : ∀ v, Even (Y.filter (v ∈ ·)).card) :
    ∀ v, Even (((X \ Y) ∪ (Y \ X)).filter (v ∈ ·)).card := by
  intro v
  have a1 : (X.filter (v ∈ ·)).card = ((X \ Y).filter (v ∈ ·)).card + ((X ∩ Y).filter (v ∈ ·)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
    · rw [Finset.disjoint_left]; intro e h1 h2
      simp only [mem_filter, mem_sdiff, mem_inter] at h1 h2; tauto
  have a2 : (Y.filter (v ∈ ·)).card = ((Y \ X).filter (v ∈ ·)).card + ((X ∩ Y).filter (v ∈ ·)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
    · rw [Finset.disjoint_left]; intro e h1 h2
      simp only [mem_filter, mem_sdiff, mem_inter] at h1 h2; tauto
  have a3 : (((X \ Y) ∪ (Y \ X)).filter (v ∈ ·)).card =
      ((X \ Y).filter (v ∈ ·)).card + ((Y \ X).filter (v ∈ ·)).card := by
    rw [filter_union, card_union_of_disjoint]
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [mem_filter, mem_sdiff] at h1 h2; tauto
  obtain ⟨a, ha⟩ := hX v
  obtain ⟨b, hb⟩ := hY v
  exact ⟨a + b - ((X ∩ Y).filter (v ∈ ·)).card, by omega⟩

lemma sd_sub {V : Type} [DecidableEq V] {E X Y : Finset (Sym2 V)} (hX : X ⊆ E) (hY : Y ⊆ E) :
    (X \ Y) ∪ (Y \ X) ⊆ E := by
  intro e he
  rcases mem_union.mp he with h | h
  · exact hX (mem_sdiff.mp h).1
  · exact hY (mem_sdiff.mp h).1

/-- Card of a subset of `E` as a sum of indicators over `E`. -/
lemma card_eq_sum_ind {V : Type} [DecidableEq V] {E X : Finset (Sym2 V)} (hX : X ⊆ E) :
    #X = ∑ f ∈ E, (if f ∈ X then 1 else 0) := by
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext f; simp only [mem_filter]
  exact ⟨fun h => ⟨hX h, h⟩, fun h => h.2⟩

/-- Bridgeless cubic graphs with fewer than 30 edges and no 4-flow. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∀ v, G.degree v = 3) → #G.edgeFinset < 30 →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- Every edge of a bridgeless cubic graph lies in a 2-factor. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∀ v, G.degree v = 3) → ∀ p q : V, G.Adj p q →
      ∃ J : Finset (Sym2 V), J ⊆ G.edgeFinset ∧ s(p, q) ∈ J ∧ ∀ v, (J.filter (v ∈ ·)).card = 2

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 V _ _ G _ hb hodd hsub h2e htwo hnear h4 hshort hx
  obtain ⟨hc, p, q, M, hpq, hnc, hM, hdj, hcol, hav, hcov⟩ := hx
  by_cases hsmall : #G.edgeFinset < 30
  · exact h1 V G hb hc hsmall htwo
  obtain ⟨S, T, hS, hT, hSe, hTe, hST⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1.heavy_edge
      G hc p q hpq hnc M hM hdj hcol hav hcov
  set e := s(p, q) with he_def
  have heE : e ∈ G.edgeFinset := mem_edgeFinset.mpr hpq
  have hin : e ∉ S ∪ T := by
    intro hin
    refine htwo ⟨S, T, hS, hT, ?_, hSe, hTe⟩
    apply Subset.antisymm (union_subset hS hT)
    intro f hf
    by_contra hn
    exact hn ((hST f hf hn) ▸ hin)
  obtain ⟨J, hJ, heJ, hJ2⟩ := h2 V G hb hc p q hpq
  have heJ' : e ∈ J := heJ
  have hJe : ∀ v, Even (J.filter (v ∈ ·)).card := fun v => by rw [hJ2 v]; decide
  set D := (S \ T) ∪ (T \ S) with hD
  have hDs : D ⊆ G.edgeFinset := sd_sub hS hT
  have hDe := even_sd S T hSe hTe
  set X1 := (D \ J) ∪ (J \ D) with hX1
  set X2 := (S \ J) ∪ (J \ S) with hX2
  set X3 := (T \ J) ∪ (J \ T) with hX3
  have h1s : X1 ⊆ G.edgeFinset := sd_sub hDs hJ
  have h2s : X2 ⊆ G.edgeFinset := sd_sub hS hJ
  have h3s : X3 ⊆ G.edgeFinset := sd_sub hT hJ
  obtain ⟨C1, c1, l1⟩ := OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1.even_set_cover
    G X1 h1s (even_sd D J hDe hJe)
  obtain ⟨C2, c2, l2⟩ := OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1.even_set_cover
    G X2 h2s (even_sd S J hSe hJe)
  obtain ⟨C3, c3, l3⟩ := OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1.even_set_cover
    G X3 h3s (even_sd T J hTe hJe)
  -- pointwise count: edges other than `e` lie in `S ∪ T`
  have hcovST : ∀ f ∈ G.edgeFinset, f ≠ e → f ∈ S ∨ f ∈ T := by
    intro f hf hfe
    by_contra hn
    push_neg at hn
    exact hfe (hST f hf (by simp only [mem_union]; tauto))
  have heS : e ∉ S := fun h => hin (mem_union_left _ h)
  have heT : e ∉ T := fun h => hin (mem_union_right _ h)
  have hpt : ∀ f ∈ G.edgeFinset,
      (if f ∈ X1 then 1 else 0) + (if f ∈ X2 then 1 else 0) + (if f ∈ X3 then 1 else 0) +
        (if f ∈ J then 1 else 0) = 2 + (if f = e then 2 else 0) := by
    intro f hf
    by_cases hfe : f = e
    · subst hfe
      simp only [hX1, hX2, hX3, hD, mem_union, mem_sdiff, heS, heT, heJ']
      simp
    · have hor := hcovST f hf hfe
      simp only [hX1, hX2, hX3, hD, mem_union, mem_sdiff, hfe, if_false]
      by_cases a : f ∈ S <;> by_cases b : f ∈ T <;> by_cases c : f ∈ J <;> simp [a, b, c] at hor ⊢
  have hsum : #X1 + #X2 + #X3 + #J = 2 * #G.edgeFinset + 2 := by
    rw [card_eq_sum_ind h1s, card_eq_sum_ind h2s, card_eq_sum_ind h3s, card_eq_sum_ind hJ,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_congr rfl hpt, sum_add_distrib]
    simp only [sum_const, smul_eq_mul, sum_ite_eq' G.edgeFinset e, heE, if_true]
    ring
  -- handshake: `#J = |V|` and `2 |E| = 3 |V|`
  have hJV : 2 * #J = 2 * Fintype.card V := by
    rw [← OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1.sum_filter_mem G J hJ]
    simp [hJ2, mul_comm]
  have hEV : 2 * #G.edgeFinset = 3 * Fintype.card V := by
    rw [← OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1.sum_filter_mem G
      G.edgeFinset (Subset.refl _)]
    have : ∀ v, (G.edgeFinset.filter (v ∈ ·)).card = 3 := by
      intro v; rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree, hc v]
    simp [this, mul_comm]
  refine ⟨C1 + C2 + C3, ?_, ?_⟩
  · intro f hf
    have key : f ∈ X1 ∨ f ∈ X2 ∨ f ∈ X3 := by
      have := hpt f hf
      by_contra hn
      push_neg at hn
      simp only [hn.1, hn.2.1, hn.2.2, if_false] at this
      split_ifs at this <;> omega
    rcases key with k | k | k
    · obtain ⟨c, hc', hce⟩ := c1 f k
      exact ⟨c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hc'))), hce⟩
    · obtain ⟨c, hc', hce⟩ := c2 f k
      exact ⟨c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hc'))), hce⟩
    · obtain ⟨c, hc', hce⟩ := c3 f k
      exact ⟨c, Multiset.mem_add.mpr (Or.inr hc'), hce⟩
  · rw [Arxiv.«2607.06396».totalLength_le_seven_fifths_iff, Arxiv.«2607.06396».totalLength_add,
      Arxiv.«2607.06396».totalLength_add]
    omega

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1
