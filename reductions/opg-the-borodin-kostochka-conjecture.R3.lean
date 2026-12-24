import OMAStatements.S_opg_the_borodin_kostochka_conjecture
import Mathlib

/-!
# Borodin-Kostochka from the Kostochka-Yancey bound for `k = 5`

Source: Hongyang Wang, arXiv:2612.33470.

* `H1` is Theorem 6 of Kostochka and Yancey (A Brooks-type result for sparse critical graphs,
  Combinatorica 38 (2018)) for `k = 5`, `y_5 = 4`: a finite `5`-critical graph that is not
  `5`-Ore has `8 |E| ≥ 18 |V| - 4`. The class of `5`-Ore graphs is the least class that has every
  copy of `K_5` and is closed under Ore compositions.
* `H2` is the new part of the paper: a minimum counterexample with maximum degree at most `9` and
  no `K_9` gives a `5`-critical graph that is not `5`-Ore and has `8 |E| < 18 |V| - 4`.
* The proof below reduces the conjecture for every `Δ ≥ 9` to the case `Δ ≤ 9`, `ω ≤ 8`
  (section 2.1 of the paper). It finds an independent set that meets every `q`-clique, with
  clusters of overlapping cliques and a counting proof of the independent transversal.
-/

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3

/-- Kostochka-Yancey, Theorem 6 for `k = 5`. -/
def H1 : Prop :=
  ∀ (U : Type) [Fintype U] (J : SimpleGraph U),
    ¬ J.Colorable 4 → (∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) →
    ¬ (∀ P : (W : Type) → SimpleGraph W → Prop,
      (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) →
      (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
        (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
        P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
        (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) →
        (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') →
        (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
          B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) → P W K) →
      P U J) →
    18 * Fintype.card U ≤ 8 * J.edgeSet.ncard + 4

/-- A minimum counterexample for `Δ = 9` gives a sparse `5`-critical graph that is not `5`-Ore. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 9) → G.CliqueFree 9 → ¬ G.Colorable 8 →
    (∀ (W : Type) [Fintype W] (K : SimpleGraph W), Fintype.card W < Fintype.card V →
      (∀ v, (K.neighborSet v).ncard ≤ 9) → K.CliqueFree 9 → K.Colorable 8) →
    ∃ (U : Type) (_ : Fintype U) (J : SimpleGraph U),
      ¬ J.Colorable 4 ∧ (∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) ∧
      ¬ (∀ P : (W : Type) → SimpleGraph W → Prop,
      (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) →
      (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
        (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
        P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
        (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) →
        (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') →
        (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
          B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) → P W K) →
      P U J) ∧
      8 * J.edgeSet.ncard + 4 < 18 * Fintype.card U

open Finset

/-- Adding one more clique to a cluster of pairwise overlapping `q`-cliques. -/
private lemma cluster_step {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) (hq : 8 ≤ q) (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ q + 1)
    (hcl : ∀ s : Finset V, G.IsClique s → s.card ≤ q)
    (U S Q Q0 : Finset V) (hSU : S ⊆ U) (hSadj : ∀ s ∈ S, ∀ u ∈ U, s ≠ u → G.Adj s u)
    (hUcard : U.card ≤ q + 2) (hsum : 2 * q ≤ U.card + S.card)
    (hQ : G.IsClique Q) (hQc : Q.card = q) (hQ0 : G.IsClique Q0) (hQ0c : Q0.card = q)
    (hQ0U : Q0 ⊆ U) (hSQ0 : S ⊆ Q0) (hmeet : (Q ∩ Q0).Nonempty) :
    (U ∪ Q).card ≤ q + 2 ∧ 2 * q ≤ (U ∪ Q).card + (S ∩ Q).card := by
  have hnb : ∀ (v : V) (T : Finset V), (∀ u ∈ T, v ≠ u → G.Adj v u) → T.card ≤ q + 2 := by
    intro v T hT
    have h1 : T.erase v ⊆ univ.filter (G.Adj v) := by
      intro u hu
      rw [mem_erase] at hu
      exact mem_filter.mpr ⟨mem_univ _, hT u hu.2 (Ne.symm hu.1)⟩
    have h2 := card_le_card h1
    have h3 := hdeg v
    have h4 : T.card - 1 ≤ (T.erase v).card := pred_card_le_card_erase
    omega
  obtain ⟨v, hv⟩ := hmeet
  rw [mem_inter] at hv
  have h1 : (Q ∪ Q0).card ≤ q + 2 := by
    refine hnb v _ ?_
    intro u hu hne
    rcases mem_union.mp hu with h | h
    · exact hQ hv.1 h hne
    · exact hQ0 hv.2 h hne
  have h2 := card_union_add_card_inter Q Q0
  have h3 : (S ∩ Q).card + (Q0 \ Q).card ≥ S.card := by
    have : S ⊆ (S ∩ Q) ∪ (Q0 \ Q) := by
      intro x hx
      by_cases hxQ : x ∈ Q
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxQ⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hSQ0 hx, hxQ⟩)
    exact le_trans (card_le_card this) (card_union_le _ _)
  have h4 : (Q0 \ Q).card + (Q0 ∩ Q).card = Q0.card := card_sdiff_add_card_inter Q0 Q
  have h5 : (Q0 ∩ Q).card = (Q ∩ Q0).card := by rw [inter_comm]
  have hpos : 0 < (S ∩ Q).card := by omega
  obtain ⟨s, hs⟩ := card_pos.mp hpos
  rw [mem_inter] at hs
  refine ⟨hnb s _ ?_, ?_⟩
  · intro u hu hne
    rcases mem_union.mp hu with h | h
    · exact hSadj s hs.1 u h hne
    · exact hQ hs.2 h hne
  · have hcl' : ((S \ Q) ∪ (Q ∩ U)).card ≤ q := by
      apply hcl
      intro a ha b hb hab
      simp only [coe_union, coe_sdiff, coe_inter, Set.mem_union, Set.mem_sdiff, mem_coe,
        Set.mem_inter_iff] at ha hb
      rcases ha with ha | ha
      · rcases hb with hb | hb
        · exact hSadj a ha.1 b (hSU hb.1) hab
        · exact hSadj a ha.1 b hb.2 hab
      · rcases hb with hb | hb
        · exact (hSadj b hb.1 a ha.2 (Ne.symm hab)).symm
        · exact hQ ha.1 hb.1 hab
    have hd : Disjoint (S \ Q) (Q ∩ U) := by
      rw [disjoint_left]
      intro x hx hx'
      exact (mem_sdiff.mp hx).2 (mem_inter.mp hx').1
    rw [card_union_of_disjoint hd] at hcl'
    have e1 : (S \ Q).card + (S ∩ Q).card = S.card := card_sdiff_add_card_inter S Q
    have e2 := card_union_add_card_inter U Q
    have e3 : (U ∩ Q).card = (Q ∩ U).card := by rw [inter_comm]
    omega

/-- The cluster of a `q`-clique `R`: a family `F` of `q`-cliques closed under intersection. -/
private lemma cluster {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) (hq : 8 ≤ q) (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ q + 1)
    (hcl : ∀ s : Finset V, G.IsClique s → s.card ≤ q)
    (R : Finset V) (hR : G.IsClique R) (hRc : R.card = q) :
    ∃ F : Finset (Finset V), R ∈ F ∧ (∀ Q ∈ F, G.IsClique Q ∧ Q.card = q) ∧
      (F.biUnion id).card ≤ q + 2 ∧
      2 * q ≤ (F.biUnion id).card + ((F.biUnion id).filter fun v => ∀ Q ∈ F, v ∈ Q).card ∧
      ∀ Q : Finset V, G.IsClique Q → Q.card = q → (∃ Q' ∈ F, (Q ∩ Q').Nonempty) → Q ∈ F := by
  classical
  let P : Finset (Finset (Finset V)) := univ.filter fun F =>
    R ∈ F ∧ (∀ Q ∈ F, G.IsClique Q ∧ Q.card = q) ∧ (F.biUnion id).card ≤ q + 2 ∧
      2 * q ≤ (F.biUnion id).card + ((F.biUnion id).filter fun v => ∀ Q ∈ F, v ∈ Q).card
  have hbase : ({R} : Finset (Finset V)) ∈ P := by
    simp only [P, mem_filter, mem_univ, true_and, mem_singleton, singleton_biUnion, id,
      forall_eq, filter_true_of_mem (fun x hx => hx)]
    refine ⟨⟨hR, hRc⟩, by omega, by omega⟩
  obtain ⟨F, -, hF⟩ := P.exists_le_maximal hbase
  have hFP := hF.prop
  simp only [P, mem_filter, mem_univ, true_and] at hFP
  obtain ⟨h1, h2, h3, h4⟩ := hFP
  refine ⟨F, h1, h2, h3, h4, ?_⟩
  intro Q hQ hQc ⟨Q', hQ', hm⟩
  by_contra hQF
  have hstep := cluster_step G q hq hdeg hcl (F.biUnion id)
    ((F.biUnion id).filter fun v => ∀ Q ∈ F, v ∈ Q) Q Q' (filter_subset _ _)
    (by
      intro s hs u hu hne
      rw [mem_filter] at hs
      rw [mem_biUnion] at hu
      obtain ⟨T, hT, huT⟩ := hu
      exact (h2 T hT).1 (hs.2 T hT) huT hne)
    h3 h4 hQ hQc (h2 Q' hQ').1 (h2 Q' hQ').2 (subset_biUnion_of_mem id hQ')
    (by
      intro s hs
      exact (mem_filter.mp hs).2 Q' hQ') hm
  have hins : insert Q F ∈ P := by
    simp only [P, mem_filter, mem_univ, true_and]
    refine ⟨mem_insert_of_mem h1, ?_, ?_, ?_⟩
    · intro T hT
      rcases mem_insert.mp hT with rfl | hT
      · exact ⟨hQ, hQc⟩
      · exact h2 T hT
    · rw [biUnion_insert, union_comm]
      exact hstep.1
    · rw [biUnion_insert, union_comm]
      refine le_trans hstep.2 (Nat.add_le_add_left (card_le_card ?_) _)
      intro s hs
      rw [mem_inter, mem_filter] at hs
      rw [mem_filter]
      refine ⟨mem_union_right _ hs.2, ?_⟩
      intro T hT
      rcases mem_insert.mp hT with rfl | hT
      · exact hs.2
      · exact hs.1.2 T hT
  have := hF.le_of_ge hins (subset_insert Q F)
  exact hQF (this (mem_insert_self Q F))

/-- An independent transversal by counting: every step multiplies the number of choices by `4`. -/
private lemma transversal {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ι → V) (S : ι → Finset V) (m : ι → ℕ)
    (hm : ∀ i, ∀ v ∈ S i, ∑ j ∈ univ.erase i, ((S j).filter (G.Adj v)).card ≤ m i)
    (hS : ∀ i, 16 + (S i).card * m i ≤ 4 * (S i).card) :
    ∃ f : ι → V, (∀ i, f i ∈ S i) ∧ ∀ i j, i ≠ j → ¬ G.Adj (f i) (f j) := by
  classical
  let T : Finset ι → Finset (ι → V) := fun J =>
    (Fintype.piFinset fun i => if i ∈ J then S i else {d i}).filter
      fun f => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ G.Adj (f i) (f j)
  have memT : ∀ J f, f ∈ T J ↔ (∀ i, (i ∈ J → f i ∈ S i) ∧ (i ∉ J → f i = d i)) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ G.Adj (f i) (f j) := by
    intro J f
    simp only [T, mem_filter, Fintype.mem_piFinset]
    refine and_congr_left fun _ => forall_congr' fun i => ?_
    by_cases hi : i ∈ J <;> simp [hi]
  have key : ∀ n : ℕ, ∀ J : Finset ι, J.card = n → ∀ i ∈ J, 4 * (T (J.erase i)).card ≤ (T J).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro J hJ i hi
      set K := J.erase i with hK
      have hiK : i ∉ K := notMem_erase i J
      have hKcard : K.card < n := by rw [← hJ]; exact card_erase_lt_of_mem hi
      -- the good and the bad pairs
      let A : Finset (V × (ι → V)) := S i ×ˢ T K
      let good := A.filter fun p => ∀ j ∈ K, ¬ G.Adj p.1 (p.2 j)
      let bad := A.filter fun p => ¬ ∀ j ∈ K, ¬ G.Adj p.1 (p.2 j)
      have hsplit : good.card + bad.card = (S i).card * (T K).card := by
        rw [← card_product]
        exact card_filter_add_card_filter_not _
      have hgood : good.card ≤ (T J).card := by
        refine card_le_card_of_injOn (fun p => Function.update p.2 i p.1) ?_ ?_
        · intro p hp
          simp only [good, A, coe_filter, mem_product, Set.mem_ofPred_eq] at hp
          obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
          rw [memT] at hp2
          change Function.update p.2 i p.1 ∈ T J
          rw [memT]
          refine ⟨fun k => ?_, ?_⟩
          · by_cases hk : k = i
            · subst hk
              simp [hi, hp1]
            · rw [Function.update_of_ne hk]
              have := hp2.1 k
              rw [hK, mem_erase] at this
              simpa [hk] using this
          · intro a ha b hb hab
            by_cases hai : a = i
            · subst hai
              have hbK : b ∈ K := mem_erase.mpr ⟨Ne.symm hab, hb⟩
              rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]
              exact hp3 b hbK
            · have haK : a ∈ K := mem_erase.mpr ⟨hai, ha⟩
              by_cases hbi : b = i
              · subst hbi
                rw [Function.update_self, Function.update_of_ne hab]
                exact fun h => hp3 a haK h.symm
              · rw [Function.update_of_ne hai, Function.update_of_ne hbi]
                exact hp2.2 a haK b (mem_erase.mpr ⟨hbi, hb⟩) hab
        · intro p hp p' hp' h
          simp only [good, A, coe_filter, mem_product, Set.mem_ofPred_eq] at hp hp'
          have e1 : p.1 = p'.1 := by
            have := congrFun h i
            simpa using this
          have e2 : p.2 = p'.2 := by
            funext k
            by_cases hk : k = i
            · subst hk
              have a1 := (((memT _ _).mp hp.1.2).1 k).2 hiK
              have a2 := (((memT _ _).mp hp'.1.2).1 k).2 hiK
              rw [a1, a2]
            · have := congrFun h k
              simpa [Function.update_of_ne hk] using this
          exact Prod.ext e1 e2
      have hbad : 4 * bad.card ≤ (S i).card * (m i * (T K).card) := by
        have hsub : bad ⊆ (S i).biUnion fun v => K.biUnion fun j =>
            ((S j).filter (G.Adj v)).biUnion fun w =>
              ((T K).filter fun f => f j = w).image fun f => (v, f) := by
          intro p hp
          simp only [bad, A, mem_filter, mem_product, not_forall, not_not] at hp
          obtain ⟨⟨hp1, hp2⟩, j, hj, hadj⟩ := hp
          simp only [mem_biUnion, mem_filter, mem_image]
          exact ⟨p.1, hp1, j, hj, p.2 j, ⟨(((memT _ _).mp hp2).1 j).1 hj, hadj⟩, p.2,
            ⟨hp2, rfl⟩, rfl⟩
        have hfib : ∀ j ∈ K, ∀ w, 4 * ((T K).filter fun f => f j = w).card ≤ (T K).card := by
          intro j hj w
          refine le_trans (Nat.mul_le_mul_left 4 ?_) (ih K.card hKcard K rfl j hj)
          refine card_le_card_of_injOn (fun f => Function.update f j (d j)) ?_ ?_
          · intro f hf
            simp only [coe_filter, Set.mem_ofPred_eq] at hf
            have hf1 := (memT _ _).mp hf.1
            change Function.update f j (d j) ∈ T (K.erase j)
            rw [memT]
            refine ⟨fun k => ?_, ?_⟩
            · by_cases hk : k = j
              · subst hk
                simp
              · rw [Function.update_of_ne hk]
                have := hf1.1 k
                simpa [mem_erase, hk] using this
            · intro a ha b hb hab
              rw [mem_erase] at ha hb
              rw [Function.update_of_ne ha.1, Function.update_of_ne hb.1]
              exact hf1.2 a ha.2 b hb.2 hab
          · intro f hf f' hf' h
            simp only [coe_filter, Set.mem_ofPred_eq] at hf hf'
            funext k
            by_cases hk : k = j
            · subst hk
              rw [hf.2, hf'.2]
            · have := congrFun h k
              simpa [Function.update_of_ne hk] using this
        have h1 : ∀ v ∈ S i, 4 * (K.biUnion fun j => ((S j).filter (G.Adj v)).biUnion fun w =>
              ((T K).filter fun f => f j = w).image fun f => (v, f)).card ≤ m i * (T K).card := by
          intro v hv
          calc 4 * (K.biUnion fun j => ((S j).filter (G.Adj v)).biUnion fun w =>
                ((T K).filter fun f => f j = w).image fun f => (v, f)).card
              ≤ 4 * ∑ j ∈ K, ∑ w ∈ (S j).filter (G.Adj v),
                  ((T K).filter fun f => f j = w).card := by
                refine Nat.mul_le_mul_left 4 (le_trans card_biUnion_le (sum_le_sum fun j _ => ?_))
                refine le_trans card_biUnion_le (sum_le_sum fun w _ => card_image_le)
            _ = ∑ j ∈ K, ∑ w ∈ (S j).filter (G.Adj v),
                  4 * ((T K).filter fun f => f j = w).card := by
                rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; rw [mul_sum]
            _ ≤ ∑ j ∈ K, ∑ w ∈ (S j).filter (G.Adj v), (T K).card :=
                sum_le_sum fun j hj => sum_le_sum fun w _ => hfib j hj w
            _ = (∑ j ∈ K, ((S j).filter (G.Adj v)).card) * (T K).card := by
                rw [sum_mul]; refine sum_congr rfl fun j _ => ?_; rw [sum_const, smul_eq_mul]
            _ ≤ m i * (T K).card := by
                refine Nat.mul_le_mul_right _ (le_trans ?_ (hm i v hv))
                refine sum_le_sum_of_subset ?_
                intro j hj
                exact mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ _⟩
        calc 4 * bad.card ≤ 4 * ∑ v ∈ S i, (K.biUnion fun j => ((S j).filter (G.Adj v)).biUnion
                fun w => ((T K).filter fun f => f j = w).image fun f => (v, f)).card :=
              Nat.mul_le_mul_left 4 (le_trans (card_le_card hsub) card_biUnion_le)
          _ ≤ ∑ v ∈ S i, m i * (T K).card := by
              rw [mul_sum]; exact sum_le_sum h1
          _ = (S i).card * (m i * (T K).card) := by rw [sum_const, smul_eq_mul]
      have hfin := Nat.mul_le_mul_right (T K).card (hS i)
      nlinarith [hfin, hbad, hgood, hsplit]
  have hpos : ∀ J : Finset ι, 0 < (T J).card := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      refine card_pos.mpr ⟨d, ?_⟩
      rw [memT]
      simp
    | @insert a s ha ih =>
      have := key _ (insert a s) rfl a (mem_insert_self a s)
      rw [erase_insert ha] at this
      omega
  obtain ⟨f, hf⟩ := card_pos.mp (hpos univ)
  rw [memT] at hf
  exact ⟨f, fun i => (hf.1 i).1 (mem_univ i), fun i j hij => hf.2 i (mem_univ i) j (mem_univ j) hij⟩

set_option maxHeartbeats 1000000 in
/-- If `Δ ≤ q + 1`, `ω ≤ q` and `q ≥ 8`, some independent set meets every `q`-clique. -/
private lemma hitting {V : Type} [Fintype V] (G : SimpleGraph V)
    (q : ℕ) (hq : 8 ≤ q) (hdeg : ∀ v, (G.neighborSet v).ncard ≤ q + 1) (hcl : G.CliqueFree (q + 1)) :
    ∃ M : Set V, (∀ a ∈ M, ∀ b ∈ M, ¬ G.Adj a b) ∧ (∀ v ∉ M, ∃ u ∈ M, G.Adj v u) ∧
      ∀ Q : Finset V, G.IsClique Q → Q.card = q → ∃ v ∈ Q, v ∈ M := by
  classical
  have hdeg' : ∀ v, (univ.filter (G.Adj v)).card ≤ q + 1 := by
    intro v
    have := hdeg v
    rwa [Set.ncard_eq_toFinset_card', show (G.neighborSet v).toFinset = univ.filter (G.Adj v) by
      ext x; simp] at this
  have hcl' : ∀ s : Finset V, G.IsClique s → s.card ≤ q := by
    intro s hs
    by_contra h
    push Not at h
    obtain ⟨t, hts, htc⟩ := exists_subset_card_eq h
    exact hcl t ⟨hs.subset (by exact_mod_cast hts), htc⟩
  choose! F hF using fun (R : Finset V) (hR : G.IsClique R ∧ R.card = q) =>
    cluster G q hq hdeg' hcl' R hR.1 hR.2
  -- a maximal family of pairwise disjoint `q`-cliques
  let packs : Finset (Finset (Finset V)) := univ.filter fun 𝓡 =>
    (∀ R ∈ 𝓡, G.IsClique R ∧ R.card = q) ∧ ∀ R ∈ 𝓡, ∀ R' ∈ 𝓡, R ≠ R' → Disjoint R R'
  have h0 : (∅ : Finset (Finset V)) ∈ packs := by simp [packs]
  obtain ⟨𝓡, -, h𝓡⟩ := packs.exists_le_maximal h0
  have h𝓡P := h𝓡.prop
  simp only [packs, mem_filter, mem_univ, true_and] at h𝓡P
  obtain ⟨hR1, hR2⟩ := h𝓡P
  let U : Finset V → Finset V := fun R => (F R).biUnion id
  let S : Finset V → Finset V := fun R => (U R).filter fun v => ∀ Q ∈ F R, v ∈ Q
  have hSpos : ∀ R ∈ 𝓡, 6 ≤ (S R).card := by
    intro R hR
    obtain ⟨a, b, c, e, f⟩ := hF R (hR1 R hR)
    change 2 * q ≤ (U R).card + (S R).card at e
    change (U R).card ≤ q + 2 at c
    omega
  have hUdisj : ∀ R ∈ 𝓡, ∀ R' ∈ 𝓡, R ≠ R' → Disjoint (U R) (U R') := by
    intro R hR R' hR' hne
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨Q, hQ, hvQ⟩ := mem_biUnion.mp hv
    obtain ⟨Q', hQ', hvQ'⟩ := mem_biUnion.mp hv'
    obtain ⟨a, b, c, e, f⟩ := hF R (hR1 R hR)
    obtain ⟨a', b', c', e', f'⟩ := hF R' (hR1 R' hR')
    have h1 : Q' ∈ F R := f Q' (b' Q' hQ').1 (b' Q' hQ').2 ⟨Q, hQ, v, mem_inter.mpr ⟨hvQ', hvQ⟩⟩
    obtain ⟨s, hs⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (hSpos R' hR'))
    rw [mem_filter] at hs
    have h2 : R' ∈ F R := f R' (b' R' a').1 (b' R' a').2
      ⟨Q', h1, s, mem_inter.mpr ⟨hs.2 R' a', hs.2 Q' hQ'⟩⟩
    obtain ⟨t, ht⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (hSpos R hR))
    rw [mem_filter] at ht
    exact (disjoint_left.mp (hR2 R hR R' hR' hne)) (ht.2 R a) (ht.2 R' h2)
  -- the transversal
  have hmax : ∀ Q : Finset V, G.IsClique Q → Q.card = q → ∃ R ∈ 𝓡, Q ∈ F R := by
    intro Q hQ hQc
    by_cases h : ∃ R ∈ 𝓡, (Q ∩ R).Nonempty
    · obtain ⟨R, hR, hQR⟩ := h
      obtain ⟨a, b, c, e, f⟩ := hF R (hR1 R hR)
      exact ⟨R, hR, f Q hQ hQc ⟨R, a, hQR⟩⟩
    · push Not at h
      have hins : insert Q 𝓡 ∈ packs := by
        simp only [packs, mem_filter, mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro R hR
          rcases mem_insert.mp hR with rfl | hR
          · exact ⟨hQ, hQc⟩
          · exact hR1 R hR
        · intro R hR R' hR' hne
          rcases mem_insert.mp hR with h1 | h1
          · rcases mem_insert.mp hR' with h2 | h2
            · exact absurd (h1.trans h2.symm) hne
            · rw [h1]; exact disjoint_iff_inter_eq_empty.mpr (h R' h2)
          · rcases mem_insert.mp hR' with h2 | h2
            · rw [h2]; exact (disjoint_iff_inter_eq_empty.mpr (h R h1)).symm
            · exact hR2 R h1 R' h2 hne
      have h1 := h𝓡.le_of_ge hins (subset_insert Q 𝓡) (mem_insert_self Q 𝓡)
      obtain ⟨a, b, c, e, f⟩ := hF Q (hR1 Q h1)
      exact ⟨Q, h1, a⟩
  have htr : ∃ f : {R // R ∈ 𝓡} → V, (∀ i, f i ∈ S i.1) ∧ ∀ i j, i ≠ j → ¬ G.Adj (f i) (f j) := by
    rcases isEmpty_or_nonempty {R // R ∈ 𝓡} with hemp | ⟨⟨R0⟩⟩
    · exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
    obtain ⟨v0, -⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (hSpos R0.1 R0.2))
    refine transversal (ι := {R // R ∈ 𝓡}) G (fun _ => v0) (fun R => S R.1)
      (fun R => q + 2 - (U R.1).card) ?_ ?_
    · intro R v hv
      have hvU : ∀ u ∈ U R.1, v ≠ u → G.Adj v u := by
        intro u hu hne
        obtain ⟨Q, hQ, huQ⟩ := mem_biUnion.mp hu
        obtain ⟨a, b, c, e, f⟩ := hF R.1 (hR1 R.1 R.2)
        exact (b Q hQ).1 ((mem_filter.mp hv).2 Q hQ) huQ hne
      have h1 : ∑ j ∈ univ.erase R, ((S j.1).filter (G.Adj v)).card
          = ((univ.erase R).biUnion fun j => (S j.1).filter (G.Adj v)).card := by
        rw [card_biUnion]
        intro i _ j _ hij
        have := hUdisj i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))
        exact disjoint_of_subset_left ((filter_subset _ _).trans (filter_subset _ _))
          (disjoint_of_subset_right ((filter_subset _ _).trans (filter_subset _ _)) this)
      change _ ≤ q + 2 - (U R.1).card
      rw [h1]
      have h2 : Disjoint ((univ.erase R).biUnion fun j => (S j.1).filter (G.Adj v))
          ((U R.1).erase v) := by
        rw [disjoint_left]
        intro x hx hx'
        obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
        have hne := (mem_erase.mp hj).1
        have hx2 : x ∈ U j.1 := (mem_filter.mp (mem_filter.mp hxj).1).1
        exact (disjoint_left.mp (hUdisj j.1 j.2 R.1 R.2 (fun h => hne (Subtype.ext h)))) hx2
          (mem_of_mem_erase hx')
      have h3 : ((univ.erase R).biUnion fun j => (S j.1).filter (G.Adj v)) ∪ ((U R.1).erase v)
          ⊆ univ.filter (G.Adj v) := by
        intro x hx
        rcases mem_union.mp hx with h | h
        · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp h
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxj).2⟩
        · rw [mem_erase] at h
          exact mem_filter.mpr ⟨mem_univ _, hvU x h.2 (Ne.symm h.1)⟩
      have h4 := card_le_card h3
      rw [card_union_of_disjoint h2] at h4
      have h5 := hdeg' v
      have h6 : (U R.1).card - 1 ≤ ((U R.1).erase v).card := pred_card_le_card_erase
      omega
    · intro R
      obtain ⟨a, b, c, e, f⟩ := hF R.1 (hR1 R.1 R.2)
      change 2 * q ≤ (U R.1).card + (S R.1).card at e
      change (U R.1).card ≤ q + 2 at c
      have hU : q ≤ (U R.1).card := by
        rw [← (hR1 R.1 R.2).2]
        exact card_le_card (subset_biUnion_of_mem id a)
      change 16 + (S R.1).card * (q + 2 - (U R.1).card) ≤ 4 * (S R.1).card
      have hcases : (U R.1).card = q ∨ (U R.1).card = q + 1 ∨ (U R.1).card = q + 2 := by omega
      rcases hcases with h | h | h
      · rw [h, show q + 2 - q = 2 by omega]; omega
      · rw [h, show q + 2 - (q + 1) = 1 by omega]; omega
      · rw [h, show q + 2 - (q + 2) = 0 by omega]; omega
  obtain ⟨f, hf1, hf2⟩ := htr
  -- extend the transversal to a maximal independent set
  let indep : Finset (Finset V) := univ.filter fun M => ∀ a ∈ M, ∀ b ∈ M, ¬ G.Adj a b
  have hI0 : univ.image f ∈ indep := by
    simp only [indep, mem_filter, mem_univ, true_and, mem_image, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro i j
    by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _
    · exact hf2 i j hij
  obtain ⟨M, hM0, hM⟩ := indep.exists_le_maximal hI0
  have hMP := hM.prop
  simp only [indep, mem_filter, mem_univ, true_and] at hMP
  refine ⟨↑M, fun a ha b hb => hMP a ha b hb, ?_, ?_⟩
  · intro v hv
    by_contra h
    push Not at h
    have hins : insert v M ∈ indep := by
      simp only [indep, mem_filter, mem_univ, true_and]
      intro a ha b hb
      rcases mem_insert.mp ha with h1 | h1
      · rcases mem_insert.mp hb with h2 | h2
        · rw [h1, h2]; exact G.loopless.irrefl _
        · rw [h1]; exact h b (mem_coe.mpr h2)
      · rcases mem_insert.mp hb with h2 | h2
        · rw [h2]; exact fun h' => h a (mem_coe.mpr h1) h'.symm
        · exact hMP a h1 b h2
    exact hv (mem_coe.mpr (hM.le_of_ge hins (subset_insert v M) (mem_insert_self v M)))
  · intro Q hQ hQc
    obtain ⟨R, hR, hQR⟩ := hmax Q hQ hQc
    refine ⟨f ⟨R, hR⟩, (mem_filter.mp (hf1 ⟨R, hR⟩)).2 Q hQR, ?_⟩
    exact mem_coe.mpr (hM0 (mem_image_of_mem f (mem_univ _)))

/-- Reduction of `Δ ≤ k, ω < k → χ < k` from `k = q + 1 ≥ 9` to `k = 9`. -/
private lemma reduce_to_nine
    (base : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ v, (G.neighborSet v).ncard ≤ 9) → G.CliqueFree 9 → G.Colorable 8) :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ v, (G.neighborSet v).ncard ≤ n + 9) → G.CliqueFree (n + 9) → G.Colorable (n + 8) := by
  intro n
  induction n with
  | zero =>
    intro V _ G h1 h2
    simpa using base V G (by simpa using h1) (by simpa using h2)
  | succ n ih =>
    intro V _ G h1 h2
    classical
    obtain ⟨M, hM1, hM2, hM3⟩ := hitting G (n + 9) (by omega)
      (fun v => by have := h1 v; omega) (by simpa [add_right_comm] using h2)
    let W : Set V := Mᶜ
    have hcol : (G.induce W).Colorable (n + 8) := by
      refine ih W (G.induce W) ?_ ?_
      · intro v
        obtain ⟨u, hu, huv⟩ := hM2 v.1 v.2
        have h3 : Subtype.val '' ((G.induce W).neighborSet v) ⊆ G.neighborSet v.1 \ {u} := by
          rintro x ⟨y, hy, rfl⟩
          refine ⟨hy, ?_⟩
          rintro (h : y.1 = u)
          exact y.2 (h ▸ hu)
        have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
        rw [Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_sdiff_singleton_of_mem (show u ∈ G.neighborSet v.1 from huv)] at h4
        have := h1 v.1
        omega
      · intro s hs
        have hc := hs.map (f := Function.Embedding.subtype _)
        have hc' : G.IsNClique (n + 9) (s.map (Function.Embedding.subtype _)) :=
          hc.mono (by
            intro a b hab
            rw [SimpleGraph.map_adj] at hab
            obtain ⟨x, y, hxy, rfl, rfl⟩ := hab
            exact hxy)
        obtain ⟨v, hv, hvM⟩ := hM3 _ hc'.1 hc'.2
        rw [mem_map] at hv
        obtain ⟨w, -, rfl⟩ := hv
        exact w.2 hvM
    obtain ⟨c⟩ := hcol
    refine ⟨SimpleGraph.Coloring.mk (fun v => if h : v ∈ M then (Fin.last (n + 8))
      else (c ⟨v, h⟩).castSucc) ?_⟩
    intro a b hab
    by_cases ha : a ∈ M
    · by_cases hb : b ∈ M
      · exact absurd hab (hM1 a ha b hb)
      · simp only [ha, hb, dite_true, dite_false]
        exact (Fin.castSucc_lt_last _).ne'
    · by_cases hb : b ∈ M
      · simp only [ha, hb, dite_true, dite_false]
        exact (Fin.castSucc_lt_last _).ne
      · simp only [ha, hb, dite_false]
        intro h
        exact c.valid (show (G.induce W).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) (Fin.castSucc_injective _ h)

/-- The case `Δ ≤ 9`, `ω ≤ 8`, by strong induction on the number of vertices. -/
private lemma base_case (h1 : H1) (h2 : H2) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 9) → G.CliqueFree 9 → G.Colorable 8 := by
  have key : ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      (∀ v, (G.neighborSet v).ncard ≤ 9) → G.CliqueFree 9 → G.Colorable 8 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V _ G hn hd hc
      by_contra hcol
      obtain ⟨U, _, J, a, b, c, d⟩ := h2 V G hd hc hcol
        (fun W _ K hW hd' hc' => ih (Fintype.card W) (hn ▸ hW) W K rfl hd' hc')
      exact absurd (h1 U J a b c) (not_le.mpr d)
  intro V _ G
  exact key _ V G rfl

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_borodin_kostochka_conjecture.main := by
  intro h1 h2 V _ G _ hΔ
  obtain ⟨n, hn⟩ : ∃ n, max (G.maxDegree - 1) G.cliqueNum = n + 8 :=
    ⟨max (G.maxDegree - 1) G.cliqueNum - 8, by have := le_max_left (G.maxDegree - 1) G.cliqueNum; omega⟩
  have hcol : G.Colorable (n + 8) := by
    refine reduce_to_nine (base_case h1 h2) n V G ?_ ?_
    · intro v
      have e : (G.neighborSet v).ncard = G.degree v := by
        rw [Set.ncard_eq_toFinset_card', SimpleGraph.degree, SimpleGraph.neighborFinset]
      have := G.degree_le_maxDegree v
      have := le_max_left (G.maxDegree - 1) G.cliqueNum
      omega
    · intro s hs
      have := hs.isClique.card_le_cliqueNum
      have := hs.card_eq
      have := le_max_right (G.maxDegree - 1) G.cliqueNum
      omega
  rw [hn]
  exact hcol.chromaticNumber_le

end OMA.R_opg_the_borodin_kostochka_conjecture_R3
