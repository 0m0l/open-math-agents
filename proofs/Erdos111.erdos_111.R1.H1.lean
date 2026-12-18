import OMAReductions.R_Erdos111_erdos_111_R1

open Filter Cardinal SimpleGraph Erdos111
open scoped Classical

private lemma card_ordered_le_two_mul_ncard_diff {V : Type} (G : SimpleGraph V)
    (S : Finset V) (H : SimpleGraph (S : Set V))
    (f : V → Bool) (hcol : ∀ u v : (S : Set V), H.Adj u v → f u.val ≠ f v.val) :
    ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2 ∧ f p.1 = f p.2)).card ≤
      2 * ((G.induce (S : Set V)).edgeSet \ H.edgeSet).ncard := by
  let P : Finset (V × V) := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2 ∧ f p.1 = f p.2)
  let D : Finset (Sym2 (S : Set V)) :=
    (G.induce (S : Set V)).edgeFinset \ H.edgeFinset
  have hD_eq : D.card = ((G.induce (S : Set V)).edgeSet \ H.edgeSet).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [D, SimpleGraph.mem_edgeFinset]
  rw [← hD_eq]
  -- Map each (u, v) ∈ P to s(⟨u, hu⟩, ⟨v, hv⟩) ∈ D; each fiber has size ≤ 2
  let T := (S : Set V)
  let P_sub : Finset (↥T × ↥T) :=
    Finset.univ.filter (fun p => G.Adj p.1.val p.2.val ∧ f p.1.val = f p.2.val)
  have hP_card : P.card = P_sub.card := by
    refine Finset.card_bij (fun p hp => (⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
        ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩)) ?_ ?_ ?_
    · intro p hp
      have hm := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩
    · intro p₁ _ p₂ _ heq
      have h1 := congrArg (fun x : ↥T × ↥T => x.1.val) heq
      have h2 := congrArg (fun x : ↥T × ↥T => x.2.val) heq
      exact Prod.ext h1 h2
    · intro q hq
      have hm := Finset.mem_filter.mp hq
      refine ⟨(q.1.val, q.2.val), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨q.1.property, q.2.property⟩, hm.2⟩, rfl⟩
  rw [hP_card]
  have hmaps : ∀ q ∈ P_sub, (s(q.1, q.2) : Sym2 ↥T) ∈ D := by
    intro q hq
    have hm := (Finset.mem_filter.mp hq).2
    refine Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hm.1, ?_⟩
    rw [SimpleGraph.mem_edgeFinset]
    intro hadj
    exact hcol q.1 q.2 hadj hm.2
  have hfiber : ∀ e ∈ D, (P_sub.filter (fun q => (s(q.1, q.2) : Sym2 ↥T) = e)).card ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      have hsub : P_sub.filter (fun q => (s(q.1, q.2) : Sym2 ↥T) = s(a, b)) ⊆ ({(a, b), (b, a)} : Finset (↥T × ↥T)) := by
        intro q hq
        rcases q with ⟨u, v⟩
        have heq := (Finset.mem_filter.mp hq).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  calc P_sub.card
      = ∑ e ∈ D, (P_sub.filter (fun q => (s(q.1, q.2) : Sym2 ↥T) = e)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun q : ↥T × ↥T => (s(q.1, q.2) : Sym2 ↥T)) hmaps]
    _ ≤ ∑ _e ∈ D, 2 := Finset.sum_le_sum hfiber
    _ = 2 * D.card := by simp [mul_comm]

private lemma bipartiteDistance_le_sq {V : Type} (G : SimpleGraph V) (T : Set V) {n : ℕ}
    (hn : 1 ≤ n) (hT : T.ncard = n) : bipartiteDistance (G.induce T) ≤ n * n := by
  have hfin : T.Finite := Set.finite_of_ncard_pos (by omega)
  letI : Fintype T := hfin.fintype
  have hcardT : Fintype.card T = n := by
    rw [Set.ncard_eq_toFinset_card T hfin] at hT
    simpa [Set.toFinset_card] using hT
  have hbot : (⊥ : SimpleGraph T) ≤ G.induce T := bot_le
  have hbip : (⊥ : SimpleGraph T).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (fun h => h.elim)⟩
  have hle : bipartiteDistance (G.induce T) ≤ ((G.induce T).edgeSet \ (⊥ : SimpleGraph T).edgeSet).ncard :=
    Nat.sInf_le ⟨⊥, hbot, hbip, rfl⟩
  have hdiff : ((G.induce T).edgeSet \ (⊥ : SimpleGraph T).edgeSet).ncard ≤
      (G.induce T).edgeSet.ncard := Set.ncard_le_ncard Set.diff_subset
  have hedges : (G.induce T).edgeSet.ncard ≤ n * n := by
    have h1 : (G.induce T).edgeSet.ncard = (G.induce T).edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [h1]
    have h2 : 2 * (G.induce T).edgeFinset.card = ∑ v : T, (G.induce T).degree v :=
      (G.induce T).sum_degrees_eq_twice_card_edges.symm
    have h3 : ∑ v : T, (G.induce T).degree v ≤ ∑ _v : T, Fintype.card T := by
      apply Finset.sum_le_sum
      intro v _
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_univ _
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardT] at h3
    omega
  omega

theorem OMA.solution : OMA.R_Erdos111_erdos_111_R1.H1 := by
  intro h2 V G hchi
  rw [Filter.tendsto_atTop_atTop]
  intro M
  let C : ℕ := Nat.ceil (max M 0)
  obtain ⟨N, hN⟩ := h2 V G hchi C
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨S, hScard, hSmono⟩ := hN n hnN
  -- 1. C * n ≤ bipartiteDistance (G.induce S)
  have hbd_ge : C * n ≤ bipartiteDistance (G.induce (S : Set V)) := by
    have hne : {k : ℕ | ∃ H : SimpleGraph (S : Set V), H ≤ G.induce (S : Set V) ∧ H.IsBipartite ∧
        Set.ncard ((G.induce (S : Set V)).edgeSet \ H.edgeSet) = k}.Nonempty := by
      refine ⟨_, ⊥, bot_le, ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (fun h => h.elim)⟩, rfl⟩
    apply le_csInf hne
    rintro k ⟨H, _, ⟨c⟩, rfl⟩
    let f : V → Bool := fun v => if h : v ∈ S then (c ⟨v, h⟩).val == 0 else false
    have hcol : ∀ u v : (S : Set V), H.Adj u v → f u.val ≠ f v.val := by
      intro u v hadj
      have hne_c : c u ≠ c v := c.valid hadj
      dsimp [f]
      rw [if_pos (Finset.mem_coe.mp u.property), if_pos (Finset.mem_coe.mp v.property)]
      have hu2 : (c u).val < 2 := (c u).isLt
      have hv2 : (c v).val < 2 := (c v).isLt
      have hval_ne : (c u).val ≠ (c v).val := fun h => hne_c (Fin.ext h)
      intro heq
      have h01 : ((c u).val = 0 ∧ (c v).val = 1) ∨ ((c u).val = 1 ∧ (c v).val = 0) := by omega
      rcases h01 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> simp [h1, h2'] at heq
    have h1 := hSmono f
    have h2' := card_ordered_le_two_mul_ncard_diff G S H f hcol
    have h3 : 2 * (C * n) < 2 * ((G.induce (S : Set V)).edgeSet \ H.edgeSet).ncard := by linarith
    omega
  -- 2. bipartiteDistance (G.induce S) ≤ hG G n
  have hbd_le : bipartiteDistance (G.induce (S : Set V)) ≤ hG G n := by
    apply le_csSup
    · refine ⟨n * n, ?_⟩
      rintro k ⟨T, hT, rfl⟩
      exact bipartiteDistance_le_sq G T hn1 hT
    · exact ⟨(S : Set V), by rw [Set.ncard_coe_finset, hScard], rfl⟩
  have hCn_le : C * n ≤ hG G n := le_trans hbd_ge hbd_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hMC : M ≤ (C : ℝ) := le_trans (le_max_left M 0) (Nat.le_ceil _)
  have hCn_real : (C : ℝ) * (n : ℝ) ≤ (hG G n : ℝ) := by exact_mod_cast hCn_le
  have hdiv : (C : ℝ) ≤ (hG G n : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hCn_real
  linarith
