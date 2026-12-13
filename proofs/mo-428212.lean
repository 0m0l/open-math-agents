import OMAStatements.S_mo_428212
import Mathlib.Combinatorics.SimpleGraph.Hall

-- Credit: @deetilya

open SimpleGraph

private theorem perfectMatchingOfRegular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (hb : G.Colorable 2) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨p, q, hpq⟩ := IsBipartite.exists_isBipartiteWith hb
  apply exists_isPerfectMatching_of_forall_ncard_le hpq
  intro S
  let T : Set V := ⋃ v ∈ S, G.neighborSet v
  change S.ncard ≤ T.ncard
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  apply Nat.le_of_mul_le_mul_right _ hd
  apply Finset.card_mul_le_card_mul G.Adj
  · intro v hv
    rw [← hreg.degree_eq v, ← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro w hw
    have hadj := (G.mem_neighborFinset v w).mp hw
    exact (Finset.mem_bipartiteAbove G.Adj).mpr
      ⟨Set.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨v, Set.mem_toFinset.mp hv, hadj⟩), hadj⟩
  · intro w _
    rw [← hreg.degree_eq w, ← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro v hv
    exact (G.mem_neighborFinset w v).mpr ((Finset.mem_bipartiteBelow G.Adj).mp hv).2.symm

private theorem partitionOfRegular {V : Type} [Fintype V] [DecidableEq V]
    (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) (hb : G.Colorable 2) :
    ∃ M : Fin d → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v := by
  classical
  induction d generalizing G with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    intro u v huv
    have h := huv.degree_pos_left
    rw [hreg.degree_eq u] at h
    exact (Nat.not_lt_zero _ h).elim
  | succ d ih =>
    obtain ⟨M, hM⟩ := perfectMatchingOfRegular G hreg (Nat.succ_pos d) hb
    let H := G \ M.spanningCoe
    let : DecidableRel M.spanningCoe.Adj := Classical.decRel _
    let : DecidableRel H.Adj := Classical.decRel _
    have hHG : H ≤ G := sdiff_le
    have hH : H.IsRegularOfDegree d := by
      intro v
      have hdeg : M.spanningCoe.degree v = 1 :=
        degree_eq_one_iff_existsUnique_adj.mpr (Subgraph.isPerfectMatching_iff.mp hM v)
      have hsub : M.spanningCoe.neighborFinset v ⊆ G.neighborFinset v := by
        intro w hw
        exact (G.mem_neighborFinset v w).mpr
          (M.spanningCoe_le ((M.spanningCoe.mem_neighborFinset v w).mp hw))
      rw [← H.card_neighborFinset_eq_degree]
      change ((G \ M.spanningCoe).neighborFinset v).card = d
      rw [neighborFinset_sdiff, Finset.card_sdiff_of_subset hsub,
        card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hreg.degree_eq, hdeg]
      exact Nat.succ_sub_one d
    obtain ⟨N, hN, hcover⟩ := ih H hH (Colorable.mono_left hHG hb)
    let lift (i : Fin d) : G.Subgraph :=
      G.toSubgraph (N i).spanningCoe ((N i).spanningCoe_le.trans hHG)
    have hlift (i : Fin d) (u v : V) : (lift i).Adj u v ↔ (N i).Adj u v := Iff.rfl
    refine ⟨Fin.cases M lift, ?_, ?_⟩
    · intro i
      refine Fin.cases hM (fun j => ?_) i
      exact (Subgraph.IsPerfectMatching.toSubgraph_iff _).mpr (hN j)
    · intro u v huv
      by_cases hm : M.Adj u v
      · refine ⟨0, hm, ?_⟩
        intro i hi
        refine Fin.cases (fun _ => rfl) (fun j hj => ?_) i hi
        exact False.elim (((sdiff_adj G M.spanningCoe u v).mp
          ((N j).adj_sub ((hlift j u v).mp hj))).2 hm)
      · have huvH : H.Adj u v := (sdiff_adj G M.spanningCoe u v).mpr ⟨huv, hm⟩
        obtain ⟨j, hj, hjUnique⟩ := hcover u v huvH
        refine ⟨j.succ, (hlift j u v).mpr hj, ?_⟩
        intro i hi
        refine Fin.cases (fun h => (hm h).elim) (fun l hl => ?_) i hi
        exact congrArg Fin.succ (hjUnique l ((hlift l u v).mp hl))

theorem OMA.solution : type_of% @OMA.S_mo_428212.main := by
  classical
  intro V _ _ G _ hb
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, partitionOfRegular d G hd hb⟩
  · rintro ⟨k, M, hM, hcover⟩
    refine ⟨k, fun v => ?_⟩
    choose other hother hunique using
      (fun i : Fin k => Subgraph.isPerfectMatching_iff.mp (hM i) v)
    let f (i : Fin k) : G.neighborSet v := ⟨other i, (M i).adj_sub (hother i)⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have heq : other i = other j := congrArg Subtype.val hij
      obtain ⟨l, _, hl⟩ := hcover v (other i) ((M i).adj_sub (hother i))
      exact (hl i (hother i)).trans (hl j (heq.symm ▸ hother j)).symm
    have hsurj : Function.Surjective f := by
      intro w
      obtain ⟨i, hi, _⟩ := hcover v w.val w.property
      exact ⟨i, Subtype.ext (hunique i w.val hi).symm⟩
    rw [← G.card_neighborSet_eq_degree]
    simpa using (Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
