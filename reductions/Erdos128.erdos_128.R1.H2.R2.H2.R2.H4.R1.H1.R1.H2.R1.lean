import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H2_R1

section Helpers

private def crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  simp only [crossEdges, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_union_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A₁ A₂ B : Finset V) (hd : Disjoint A₁ A₂) :
    crossEdges G (A₁ ∪ A₂) B = crossEdges G A₁ B + crossEdges G A₂ B := by
  simp only [crossEdges, Finset.sum_union hd]

private lemma crossEdges_union_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B₁ B₂ : Finset V) (hd : Disjoint B₁ B₂) :
    crossEdges G A (B₁ ∪ B₂) = crossEdges G A B₁ + crossEdges G A B₂ := by
  rw [crossEdges_comm, crossEdges_union_left G B₁ B₂ A hd, crossEdges_comm, crossEdges_comm G B₂ A]

private lemma crossEdges_eq_sum_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = ∑ b ∈ B, (A.filter (fun a => G.Adj a b)).card := by
  rw [crossEdges_comm]; dsimp only [crossEdges]
  refine Finset.sum_congr rfl fun b _ => congrArg Finset.card (Finset.filter_congr fun a _ => G.adj_comm b a)

private lemma crossEdges_indep_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hI : G.IsIndepSet ((A ∪ B : Finset V) : Set V)) : crossEdges G A B = 0 := by
  dsimp only [crossEdges]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hadj
  exact hI (by simp [ha]) (by simp [hb]) (G.ne_of_adj hadj) hadj

private lemma two_mul_induce_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = crossEdges G S S := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  dsimp only [crossEdges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1; ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩; exact ⟨v, hv, hadj, rfl⟩

private lemma induce_union_indep_right_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S U : Finset V) (hdisj : Disjoint S U) (hU : G.IsIndepSet (U : Set V)) :
    (G.induce ((S ∪ U : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard + crossEdges G S U := by
  have h1 := two_mul_induce_edgeSet_ncard G (S ∪ U)
  have h2 := two_mul_induce_edgeSet_ncard G S
  have hU0 : crossEdges G U U = 0 := crossEdges_indep_eq_zero G U U (by simpa using hU)
  rw [crossEdges_union_left G S U (S ∪ U) hdisj, crossEdges_union_right G S S U hdisj,
    crossEdges_union_right G U S U hdisj, hU0, crossEdges_comm G U S] at h1
  omega

private lemma induce_union_indep_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard = crossEdges G A B := by
  rw [induce_union_indep_right_edge_ncard G A B hdisj hB]
  have hA0 : crossEdges G A A = 0 := crossEdges_indep_eq_zero G A A (by simpa using hA)
  have h2 := two_mul_induce_edgeSet_ncard G A
  omega

private lemma card_powersetCard_filter_mem {V : Type*} [DecidableEq V]
    (T : Finset V) (k : ℕ) (t : V) (ht : t ∈ T) :
    #T * #((T.powersetCard k).filter (fun U => t ∈ U)) = k * (#T).choose k := by
  cases k with
  | zero =>
    have hempty : (T.powersetCard 0).filter (fun U => t ∈ U) = ∅ := by
      ext U; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.notMem_empty, iff_false, not_and]
      intro ⟨_, h0⟩ hmem; subst h0; exact Finset.notMem_empty t hmem
    rw [hempty]; simp
  | succ k' =>
    have hcard : #((T.powersetCard (k' + 1)).filter (fun U => t ∈ U)) = (#T - 1).choose k' := by
      have hbij : #((T.powersetCard (k' + 1)).filter (fun U => t ∈ U)) =
          #((T.erase t).powersetCard k') := by
        refine Finset.card_bij (fun U _ => U.erase t) ?_ ?_ ?_
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
          exact ⟨Finset.erase_subset_erase t hU.1.1, by rw [Finset.card_erase_of_mem hU.2, hU.1.2]; omega⟩
        · intro U₁ hU₁ U₂ hU₂ heq
          simp only [Finset.mem_filter] at hU₁ hU₂
          rw [← Finset.insert_erase hU₁.2, ← Finset.insert_erase hU₂.2, heq]
        · intro W hW
          simp only [Finset.mem_powersetCard] at hW
          have hnt : t ∉ W := fun h => (Finset.notMem_erase t T) (hW.1 h)
          refine ⟨insert t W, ?_, Finset.erase_insert hnt⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.insert_subset ht (hW.1.trans (Finset.erase_subset t T)),
            by rw [Finset.card_insert_of_notMem hnt, hW.2]⟩, Finset.mem_insert_self t W⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem ht]
    rw [hcard]
    have hTpos : 1 ≤ #T := Finset.card_pos.mpr ⟨t, ht⟩
    have hrec := Nat.add_one_mul_choose_eq (#T - 1) k'
    have hsub : #T - 1 + 1 = #T := by omega
    rw [hsub] at hrec
    linarith

/-- Average over the subsets of the final independent class, with an integer edge floor. -/
private lemma integer_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ)
    (hH : ∀ U : Set V, Fintype.card V ≤ 2 * U.ncard + 1 →
      b ≤ (G.induce U).edgeSet.ncard)
    (S T : Finset V) (hdisj : Disjoint S T) (hTind : G.IsIndepSet (T : Set V))
    (hS : #S ≤ Fintype.card V / 2) (hST : Fintype.card V / 2 ≤ #S + #T) :
    b * #T ≤ (G.induce (S : Set V)).edgeSet.ncard * #T +
      (Fintype.card V / 2 - #S) * crossEdges G S T := by
  by_cases hT0 : #T = 0
  · simp [hT0]
  · set k := Fintype.card V / 2 - #S
    have hk_le : k ≤ #T := by omega
    have hch_pos : 0 < (#T).choose k := Nat.choose_pos hk_le
    have hU_bound : ∀ U ∈ T.powersetCard k,
        b ≤ (G.induce (S : Set V)).edgeSet.ncard + crossEdges G S U := by
      intro U hU
      simp only [Finset.mem_powersetCard] at hU
      have hSU_disj : Disjoint S U := Disjoint.mono_right hU.1 hdisj
      have hU_ind : G.IsIndepSet (U : Set V) := fun x hx y hy hne hxy =>
        hTind (hU.1 hx) (hU.1 hy) hne hxy
      have hcard_SU : ((S ∪ U : Finset V) : Set V).ncard = Fintype.card V / 2 := by
        rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hSU_disj, hU.2]; omega
      have hhalf : 2 * ((S ∪ U : Finset V) : Set V).ncard + 1 ≥ Fintype.card V := by
        rw [hcard_SU]; omega
      have hgt := hH ((S ∪ U : Finset V) : Set V) hhalf
      rw [induce_union_indep_right_edge_ncard G S U hSU_disj hU_ind] at hgt
      omega
    have hsum_le : (#T).choose k * b ≤
        ((#T).choose k * (G.induce (S : Set V)).edgeSet.ncard +
              ∑ U ∈ T.powersetCard k, crossEdges G S U) := by
      have h1 := Finset.sum_le_sum hU_bound
      simp only [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib] at h1
      exact h1
    have hdouble : #T * ∑ U ∈ T.powersetCard k, crossEdges G S U =
        k * (#T).choose k * crossEdges G S T := by
      have hswap : ∑ U ∈ T.powersetCard k, crossEdges G S U =
          ∑ t ∈ T, (S.filter (fun s => G.Adj s t)).card * #((T.powersetCard k).filter (fun U => t ∈ U)) := by
        simp_rw [crossEdges_eq_sum_right]
        have hstep : ∑ U ∈ T.powersetCard k, ∑ t ∈ U, (S.filter (fun s => G.Adj s t)).card =
            ∑ U ∈ T.powersetCard k, ∑ t ∈ T, if t ∈ U then (S.filter (fun s => G.Adj s t)).card else 0 := by
          refine Finset.sum_congr rfl fun U hU => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hU).1]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hswap, Finset.mul_sum]
      have hterm : ∀ t ∈ T,
          #T * ((S.filter (fun s => G.Adj s t)).card * #((T.powersetCard k).filter (fun U => t ∈ U))) =
          k * (#T).choose k * (S.filter (fun s => G.Adj s t)).card := by
        intro t ht
        have hc := card_powersetCard_filter_mem T k t ht
        calc #T * ((S.filter (fun s => G.Adj s t)).card * #((T.powersetCard k).filter (fun U => t ∈ U)))
            = (S.filter (fun s => G.Adj s t)).card * (#T * #((T.powersetCard k).filter (fun U => t ∈ U))) := by ring
          _ = (S.filter (fun s => G.Adj s t)).card * (k * (#T).choose k) := by rw [hc]
          _ = k * (#T).choose k * (S.filter (fun s => G.Adj s t)).card := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← crossEdges_eq_sum_right]
    have hmulT : #T * ((#T).choose k * b) ≤
        (#T * ((#T).choose k * (G.induce (S : Set V)).edgeSet.ncard) +
              #T * ∑ U ∈ T.powersetCard k, crossEdges G S U) := by
      have := Nat.mul_le_mul_left (#T) hsum_le
      linarith
    rw [hdouble] at hmulT
    have hnat : #T * b ≤
        (#T * (G.induce (S : Set V)).edgeSet.ncard + k * crossEdges G S T) := by
      have hfac : (#T).choose k * (#T * b) ≤
          (#T).choose k * ((#T * (G.induce (S : Set V)).edgeSet.ncard + k * crossEdges G S T)) := by
        linarith
      exact Nat.le_of_mul_le_mul_left hfac hch_pos
    simpa only [mul_comm b, mul_comm (#T) ((G.induce (S : Set V)).edgeSet.ncard)] using hnat

private lemma color_class_edge_total {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin k)) :
    (∑ i : Fin k, ∑ j : Fin k,
      (∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
        #(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)))) =
      2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard]
  have hpart : ∀ (f : V → ℕ), ∑ u : V, f u =
      ∑ i : Fin k, ∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i), f u := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => c u) (t := (Finset.univ : Finset (Fin k)))
      (fun _ _ => Finset.mem_univ _)]
  symm; rw [hpart]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [ncard_neighborSet_eq_card_filter, Finset.card_filter, hpart]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.card_filter]


private def colorClass {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 4)) (i : Fin 4) : Finset V :=
  Finset.univ.filter (fun v => c v = i)

private def colorSize {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 4)) (i : Fin 4) : ℕ :=
  #(colorClass c i)

private lemma colorClass_disjoint {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 4)) {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (colorClass c i) (colorClass c j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

private lemma colorClass_indep {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 4)) (i : Fin 4) :
    G.IsIndepSet (colorClass c i : Set V) := by
  intro u hu v hv _ hadj
  exact c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)

/-- Cut inequalities using one or two full color classes and part of one more. -/
private def ColorCuts (n : ℕ) (a : Fin 4 → ℕ) (E : Fin 4 → Fin 4 → ℕ) : Prop :=
  (∀ i j, i ≠ j → a i ≤ n / 2 → n / 2 ≤ a i + a j →
    (n ^ 2 / 50 + 1) * a j ≤ (n / 2 - a i) * E i j) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    a i + a j ≤ n / 2 → n / 2 ≤ a i + a j + a k →
    (n ^ 2 / 50 + 1) * a k ≤
      E i j * a k + (n / 2 - (a i + a j)) * (E i k + E j k))

private lemma colorCuts_of_no_sparse_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 4))
    (hH : ∀ U : Set V, Fintype.card V ≤ 2 * U.ncard + 1 →
      Fintype.card V ^ 2 / 50 + 1 ≤ (G.induce U).edgeSet.ncard) :
    ColorCuts (Fintype.card V) (colorSize c)
      (fun i j => crossEdges G (colorClass c i) (colorClass c j)) := by
  constructor
  · intro i j hij hi hij_cover
    have hcut := integer_cut G _ hH (colorClass c i) (colorClass c j)
      (colorClass_disjoint c hij) (colorClass_indep c j) hi hij_cover
    have hzero := crossEdges_indep_eq_zero G (colorClass c i) (colorClass c i)
      (by simpa using colorClass_indep c i)
    rw [← two_mul_induce_edgeSet_ncard G (colorClass c i)] at hzero
    have hn : (G.induce (colorClass c i : Set V)).edgeSet.ncard = 0 := by omega
    simpa only [colorSize, hn, zero_mul, zero_add] using hcut
  · intro i j k hij hik hjk hij_small hijk_cover
    let A := colorClass c i
    let B := colorClass c j
    let C := colorClass c k
    have hd := colorClass_disjoint c hij
    have hdc : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr
      ⟨colorClass_disjoint c hik, colorClass_disjoint c hjk⟩
    have hc : #(A ∪ B) = colorSize c i + colorSize c j :=
      card_union_of_disjoint hd
    have hcut := integer_cut G _ hH (A ∪ B) C hdc (colorClass_indep c k)
      (by rw [hc]; exact hij_small) (by rw [hc]; exact hijk_cover)
    rw [hc, induce_union_indep_edge_ncard G A B hd (colorClass_indep c i)
      (colorClass_indep c j), crossEdges_union_left G A B C hd] at hcut
    exact hcut

private lemma sorted_coloring {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : G.Colorable 4) :
    ∃ c : G.Coloring (Fin 4), Monotone (colorSize c) := by
  obtain ⟨c₀⟩ := h
  let perm := Tuple.sort (colorSize c₀)
  let c : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (fun v => perm.symm (c₀ v))
    (fun huv hEq => c₀.valid huv (perm.symm.injective hEq))
  have hcard (i : Fin 4) : colorSize c i = colorSize c₀ (perm i) := by
    unfold colorSize
    congr 1
    ext v
    simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
    change perm.symm (c₀ v) = i ↔ c₀ v = perm i
    exact Equiv.symm_apply_eq perm
  refine ⟨c, fun i j hij => ?_⟩
  rw [hcard, hcard]
  exact Tuple.monotone_sort (colorSize c₀) hij

private lemma colorSize_sum {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 4)) :
    ∑ i, colorSize c i = Fintype.card V := by
  have h (f : V → ℕ) : ∑ v : V, f v = ∑ i : Fin 4, ∑ v ∈ colorClass c i, f v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => c v)
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _)] <;> rfl
  simpa [colorSize] using (h (fun _ => 1)).symm

private lemma crossEdges_sum_color {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 4)) (i : Fin 4) :
    ∑ j, crossEdges G (colorClass c i) (colorClass c j) =
      ∑ v ∈ colorClass c i, (G.neighborSet v).ncard := by
  unfold crossEdges
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [ncard_neighborSet_eq_card_filter]
  let f := fun u : V => if G.Adj v u then (1 : ℕ) else 0
  have h := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin 4)))
    (g := fun u => c u) (fun _ _ => Finset.mem_univ _) f
  simpa only [f, colorClass, Finset.card_filter] using h

private lemma colorEdgeData {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 4)) (D : ℕ)
    (hD : ∀ v, (G.neighborSet v).ncard ≤ D) :
    let a := colorSize c
    let E := fun i j => crossEdges G (colorClass c i) (colorClass c j)
    (∀ i j, E i j = E j i) ∧
    (∀ i, E i i = 0) ∧
    (∑ i, ∑ j, E i j) = 2 * G.edgeSet.ncard ∧
    ∀ i, (∑ j, E i j) ≤ D * a i := by
  intro a E
  refine ⟨fun i j => crossEdges_comm G _ _, fun i => ?_, ?_, fun i => ?_⟩
  · exact crossEdges_indep_eq_zero G _ _ (by simpa using colorClass_indep c i)
  · exact color_class_edge_total G c
  · rw [show (∑ j, E i j) = ∑ v ∈ colorClass c i, (G.neighborSet v).ncard
      from crossEdges_sum_color G c i]
    calc
      _ ≤ ∑ _v ∈ colorClass c i, D := Finset.sum_le_sum fun v _ => hD v
      _ = D * a i := by simp [a, colorSize, nsmul_eq_mul, mul_comm]

/- The degree sum and the density interval leave four orders below 21.
   For each order, enumerate the sorted class sizes and use the relevant cut bounds. -/
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem class_sizes_13 :
    ∀ x0 x1 x2 x3 : Fin 5, x0.val ≤ x1.val → x1.val ≤ x2.val → x2.val ≤ x3.val →
    x0.val + x1.val + x2.val + x3.val = 13 →
      (x0.val = 1 ∧ x1.val = 4 ∧ x2.val = 4 ∧ x3.val = 4) ∨
      (x0.val = 2 ∧ x1.val = 3 ∧ x2.val = 4 ∧ x3.val = 4) ∨
      (x0.val = 3 ∧ x1.val = 3 ∧ x2.val = 3 ∧ x3.val = 4) := by decide +kernel

set_option maxHeartbeats 750000 in
private lemma no_coloring_13 (a : Fin 4 → ℕ) (E : Fin 4 → Fin 4 → ℕ)
    (hmono : Monotone a) (hsum : ∑ i, a i = 13) (ha : a 3 ≤ 4)
    (he : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = 19)
    (hsym : ∀ i j, E i j = E j i) (hdiag : ∀ i, E i i = 0)
    (hdegree : ∀ i, (∑ j, E i j) ≤ 3 * a i)
    (hcuts : ColorCuts 13 a E) : False := by
  have ha01 := hmono (show (0 : Fin 4) ≤ 1 by decide)
  have ha12 := hmono (show (1 : Fin 4) ≤ 2 by decide)
  have ha23 := hmono (show (2 : Fin 4) ≤ 3 by decide)
  simp only [Fin.sum_univ_four] at hsum
  obtain ⟨hpair, htriple⟩ := hcuts
  have hcases := class_sizes_13
    ⟨a 0, by omega⟩ ⟨a 1, by omega⟩ ⟨a 2, by omega⟩ ⟨a 3, by omega⟩
    ha01 ha12 ha23 hsum
  simp only at hcases
  rcases hcases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · have hd1 := hdegree 1
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 1 0, h1] at hd1
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    omega
  · have hd0 := hdegree 0
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, h0] at hd0
    have hc02 := hpair 0 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc02
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    omega
  · have hd0 := hdegree 0
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, h0] at hd0
    have hc01 := hpair 0 1 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc01
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    omega

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem class_sizes_16 :
    ∀ x0 x1 x2 x3 : Fin 6, x0.val ≤ x1.val → x1.val ≤ x2.val → x2.val ≤ x3.val →
    x0.val + x1.val + x2.val + x3.val = 16 →
      (x0.val = 1 ∧ x1.val = 5 ∧ x2.val = 5 ∧ x3.val = 5) ∨
      (x0.val = 2 ∧ x1.val = 4 ∧ x2.val = 5 ∧ x3.val = 5) ∨
      (x0.val = 3 ∧ x1.val = 3 ∧ x2.val = 5 ∧ x3.val = 5) ∨
      (x0.val = 3 ∧ x1.val = 4 ∧ x2.val = 4 ∧ x3.val = 5) ∨
      (x0.val = 4 ∧ x1.val = 4 ∧ x2.val = 4 ∧ x3.val = 4) := by decide +kernel

set_option maxHeartbeats 750000 in
private lemma no_coloring_16 (a : Fin 4 → ℕ) (E : Fin 4 → Fin 4 → ℕ)
    (hmono : Monotone a) (hsum : ∑ i, a i = 16) (ha : a 3 ≤ 5)
    (he : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = 29)
    (hsym : ∀ i j, E i j = E j i) (hdiag : ∀ i, E i i = 0)
    (hdegree : ∀ i, (∑ j, E i j) ≤ 4 * a i)
    (hcuts : ColorCuts 16 a E) : False := by
  have ha01 := hmono (show (0 : Fin 4) ≤ 1 by decide)
  have ha12 := hmono (show (1 : Fin 4) ≤ 2 by decide)
  have ha23 := hmono (show (2 : Fin 4) ≤ 3 by decide)
  simp only [Fin.sum_univ_four] at hsum
  obtain ⟨hpair, htriple⟩ := hcuts
  have hcases := class_sizes_16
    ⟨a 0, by omega⟩ ⟨a 1, by omega⟩ ⟨a 2, by omega⟩ ⟨a 3, by omega⟩
    ha01 ha12 ha23 hsum
  simp only at hcases
  rcases hcases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    omega
  · have hd1 := hdegree 1
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 1 0, h1] at hd1
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    have hc012 := htriple 0 1 2 (by decide) (by decide) (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc012
    omega
  · have hd2 := hdegree 2
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 2 0, hsym 2 1, h2] at hd2
    have hc02 := hpair 0 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc02
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    omega
  · have hd3 := hdegree 3
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 3 0, hsym 3 1, hsym 3 2, h3] at hd3
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    omega
  · have hd0 := hdegree 0
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, h0] at hd0
    have hc01 := hpair 0 1 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc01
    have hc02 := hpair 0 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc02
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    omega

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem class_sizes_17 :
    ∀ x0 x1 x2 x3 : Fin 7, x0.val ≤ x1.val → x1.val ≤ x2.val → x2.val ≤ x3.val →
    x0.val + x1.val + x2.val + x3.val = 17 →
      (x0.val = 0 ∧ x1.val = 5 ∧ x2.val = 6 ∧ x3.val = 6) ∨
      (x0.val = 1 ∧ x1.val = 4 ∧ x2.val = 6 ∧ x3.val = 6) ∨
      (x0.val = 1 ∧ x1.val = 5 ∧ x2.val = 5 ∧ x3.val = 6) ∨
      (x0.val = 2 ∧ x1.val = 3 ∧ x2.val = 6 ∧ x3.val = 6) ∨
      (x0.val = 2 ∧ x1.val = 4 ∧ x2.val = 5 ∧ x3.val = 6) ∨
      (x0.val = 2 ∧ x1.val = 5 ∧ x2.val = 5 ∧ x3.val = 5) ∨
      (x0.val = 3 ∧ x1.val = 3 ∧ x2.val = 5 ∧ x3.val = 6) ∨
      (x0.val = 3 ∧ x1.val = 4 ∧ x2.val = 4 ∧ x3.val = 6) ∨
      (x0.val = 3 ∧ x1.val = 4 ∧ x2.val = 5 ∧ x3.val = 5) ∨
      (x0.val = 4 ∧ x1.val = 4 ∧ x2.val = 4 ∧ x3.val = 5) := by decide +kernel

set_option maxHeartbeats 750000 in
private lemma no_coloring_17 (a : Fin 4 → ℕ) (E : Fin 4 → Fin 4 → ℕ)
    (hmono : Monotone a) (hsum : ∑ i, a i = 17) (ha : a 3 ≤ 6)
    (he : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = 33)
    (hsym : ∀ i j, E i j = E j i) (hdiag : ∀ i, E i i = 0)
    (hdegree : ∀ i, (∑ j, E i j) ≤ 4 * a i)
    (hcuts : ColorCuts 17 a E) : False := by
  have ha01 := hmono (show (0 : Fin 4) ≤ 1 by decide)
  have ha12 := hmono (show (1 : Fin 4) ≤ 2 by decide)
  have ha23 := hmono (show (2 : Fin 4) ≤ 3 by decide)
  simp only [Fin.sum_univ_four] at hsum
  obtain ⟨hpair, htriple⟩ := hcuts
  have hcases := class_sizes_17
    ⟨a 0, by omega⟩ ⟨a 1, by omega⟩ ⟨a 2, by omega⟩ ⟨a 3, by omega⟩
    ha01 ha12 ha23 hsum
  simp only at hcases
  rcases hcases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · have hd0 := hdegree 0
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, h0] at hd0
    have hd1 := hdegree 1
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 1 0, h1] at hd1
    have hd2 := hdegree 2
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 2 0, hsym 2 1, h2] at hd2
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    omega
  · have hd1 := hdegree 1
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 1 0, h1] at hd1
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    omega
  · have hd1 := hdegree 1
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 1 0, h1] at hd1
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    omega
  · have hd0 := hdegree 0
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, h0] at hd0
    have hc02 := hpair 0 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc02
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    omega
  · have hd1 := hdegree 1
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 1 0, h1] at hd1
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    omega
  · have hd1 := hdegree 1
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 1 0, h1] at hd1
    have hd2 := hdegree 2
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 2 0, hsym 2 1, h2] at hd2
    have hd3 := hdegree 3
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 3 0, hsym 3 1, hsym 3 2, h3] at hd3
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    omega
  · have hd0 := hdegree 0
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, h0] at hd0
    have hc02 := hpair 0 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc02
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    omega
  · have hd3 := hdegree 3
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 3 0, hsym 3 1, hsym 3 2, h3] at hd3
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    omega
  · have hd0 := hdegree 0
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, h0] at hd0
    have hd2 := hdegree 2
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 2 0, hsym 2 1, h2] at hd2
    have hd3 := hdegree 3
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 3 0, hsym 3 1, hsym 3 2, h3] at hd3
    have hc02 := hpair 0 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc02
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    omega
  · have hd0 := hdegree 0
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, h0] at hd0
    have hc01 := hpair 0 1 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc01
    have hc02 := hpair 0 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc02
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    omega

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem class_sizes_20 :
    ∀ x0 x1 x2 x3 : Fin 8, x0.val ≤ x1.val → x1.val ≤ x2.val → x2.val ≤ x3.val →
    x0.val + x1.val + x2.val + x3.val = 20 →
      (x0.val = 0 ∧ x1.val = 6 ∧ x2.val = 7 ∧ x3.val = 7) ∨
      (x0.val = 1 ∧ x1.val = 5 ∧ x2.val = 7 ∧ x3.val = 7) ∨
      (x0.val = 1 ∧ x1.val = 6 ∧ x2.val = 6 ∧ x3.val = 7) ∨
      (x0.val = 2 ∧ x1.val = 4 ∧ x2.val = 7 ∧ x3.val = 7) ∨
      (x0.val = 2 ∧ x1.val = 5 ∧ x2.val = 6 ∧ x3.val = 7) ∨
      (x0.val = 2 ∧ x1.val = 6 ∧ x2.val = 6 ∧ x3.val = 6) ∨
      (x0.val = 3 ∧ x1.val = 3 ∧ x2.val = 7 ∧ x3.val = 7) ∨
      (x0.val = 3 ∧ x1.val = 4 ∧ x2.val = 6 ∧ x3.val = 7) ∨
      (x0.val = 3 ∧ x1.val = 5 ∧ x2.val = 5 ∧ x3.val = 7) ∨
      (x0.val = 3 ∧ x1.val = 5 ∧ x2.val = 6 ∧ x3.val = 6) ∨
      (x0.val = 4 ∧ x1.val = 4 ∧ x2.val = 5 ∧ x3.val = 7) ∨
      (x0.val = 4 ∧ x1.val = 4 ∧ x2.val = 6 ∧ x3.val = 6) ∨
      (x0.val = 4 ∧ x1.val = 5 ∧ x2.val = 5 ∧ x3.val = 6) ∨
      (x0.val = 5 ∧ x1.val = 5 ∧ x2.val = 5 ∧ x3.val = 5) := by decide +kernel

set_option maxHeartbeats 750000 in
private lemma no_coloring_20 (a : Fin 4 → ℕ) (E : Fin 4 → Fin 4 → ℕ)
    (hmono : Monotone a) (hsum : ∑ i, a i = 20) (ha : a 3 ≤ 7)
    (he : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = 45)
    (hsym : ∀ i j, E i j = E j i) (hdiag : ∀ i, E i i = 0)
    (hdegree : ∀ i, (∑ j, E i j) ≤ 5 * a i)
    (hcuts : ColorCuts 20 a E) : False := by
  have ha01 := hmono (show (0 : Fin 4) ≤ 1 by decide)
  have ha12 := hmono (show (1 : Fin 4) ≤ 2 by decide)
  have ha23 := hmono (show (2 : Fin 4) ≤ 3 by decide)
  simp only [Fin.sum_univ_four] at hsum
  obtain ⟨hpair, htriple⟩ := hcuts
  have hcases := class_sizes_20
    ⟨a 0, by omega⟩ ⟨a 1, by omega⟩ ⟨a 2, by omega⟩ ⟨a 3, by omega⟩
    ha01 ha12 ha23 hsum
  simp only at hcases
  rcases hcases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · have hd1 := hdegree 1
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 1 0, h1] at hd1
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    omega
  · have hd1 := hdegree 1
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 1 0, h1] at hd1
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    omega
  · have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    omega
  · have hd1 := hdegree 1
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 1 0, h1] at hd1
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    omega
  · have hd1 := hdegree 1
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 1 0, h1] at hd1
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc31 := hpair 3 1 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3, hsym 3 1] at hc31
    omega
  · have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    have hc012 := htriple 0 1 2 (by decide) (by decide) (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc012
    omega
  · have hd0 := hdegree 0
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, h0] at hd0
    have hc02 := hpair 0 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc02
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    omega
  · have hd3 := hdegree 3
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 3 0, hsym 3 1, hsym 3 2, h3] at hd3
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    omega
  · have hd3 := hdegree 3
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 3 0, hsym 3 1, hsym 3 2, h3] at hd3
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    have hc31 := hpair 3 1 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3, hsym 3 1] at hc31
    omega
  · have hd1 := hdegree 1
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 1 0, h1] at hd1
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    have hc012 := htriple 0 1 2 (by decide) (by decide) (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc012
    omega
  · have hd3 := hdegree 3
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 3 0, hsym 3 1, hsym 3 2, h3] at hd3
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    have hc30 := hpair 3 0 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3, hsym 3 0] at hc30
    omega
  · have hd2 := hdegree 2
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 2 0, hsym 2 1, h2] at hd2
    have hc02 := hpair 0 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc02
    have hc12 := hpair 1 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc12
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    omega
  · have hd3 := hdegree 3
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, hsym 3 0, hsym 3 1, hsym 3 2, h3] at hd3
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    have hc13 := hpair 1 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc13
    have hc23 := hpair 2 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc23
    omega
  · have hd0 := hdegree 0
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero, h0] at hd0
    have hc01 := hpair 0 1 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc01
    have hc02 := hpair 0 2 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc02
    have hc03 := hpair 0 3 (by decide)
      (by simp only [h0, h1, h2, h3] <;> decide) (by simp only [h0, h1, h2, h3] <;> decide)
    norm_num [h0, h1, h2, h3] at hc03
    omega

private lemma possible_small_order (n e : ℕ)
    (h12 : 12 ≤ n) (h21 : n < 21)
    (hlo : n ^ 2 < 9 * e) (hhi : 10000 * e < 1145 * n ^ 2)
    (hds : 2 * e ≤ n * ((257 * n - 1) / 1000)) :
    n = 13 ∨ n = 16 ∨ n = 17 ∨ n = 20 := by
  interval_cases n <;> norm_num at * <;> omega

private lemma small_order_has_sparse_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h12 : 12 ≤ Fintype.card V) (h21 : Fintype.card V < 21)
    (h4 : G.Colorable 4)
    (he_lo : Fintype.card V ^ 2 < 9 * G.edgeSet.ncard)
    (he_hi : 10000 * G.edgeSet.ncard < 1145 * Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 356 * Fintype.card V)
    (hΔ : ∀ v, 1000 * (G.neighborSet v).ncard < 257 * Fintype.card V) :
    ∃ U : Set V, Fintype.card V ≤ 2 * U.ncard + 1 ∧
      50 * (G.induce U).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_contra hno
  have hhalf (U : Set V) (hU : Fintype.card V ≤ 2 * U.ncard + 1) :
      Fintype.card V ^ 2 / 50 + 1 ≤ (G.induce U).edgeSet.ncard := by
    have hgt : Fintype.card V ^ 2 < 50 * (G.induce U).edgeSet.ncard :=
      Nat.lt_of_not_ge (fun h => hno ⟨U, hU, h⟩)
    omega
  obtain ⟨c, hmono⟩ := sorted_coloring G h4
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  set a := colorSize c
  set E := fun i j => crossEdges G (colorClass c i) (colorClass c j)
  let D := (257 * n - 1) / 1000
  have hD (v : V) : (G.neighborSet v).ncard ≤ D := by
    have hv := hΔ v
    change 1000 * (G.neighborSet v).ncard < 257 * n at hv
    dsimp [D]
    omega
  have hsumDeg : 2 * e ≤ n * D := by
    rw [two_mul_edgeSet_ncard G]
    calc
      _ ≤ ∑ _v : V, D := Finset.sum_le_sum fun v _ => hD v
      _ = n * D := by simp [n, nsmul_eq_mul]
  obtain ⟨hsym, hdiag, htot, hdegree⟩ := colorEdgeData G c D hD
  change ∀ i j, E i j = E j i at hsym
  change ∀ i, E i i = 0 at hdiag
  change (∑ i, ∑ j, E i j) = 2 * e at htot
  change ∀ i, (∑ j, E i j) ≤ D * a i at hdegree
  simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero,
    hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2] at htot
  have htot' : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = e := by omega
  have hsum : ∑ i, a i = n := colorSize_sum c
  have ha : 1000 * a 3 < 356 * n := by
    simpa only [a, colorSize, Set.ncard_coe_finset] using
      hα (colorClass c 3 : Set V) (colorClass_indep c 3)
  have hcuts : ColorCuts n a E := colorCuts_of_no_sparse_half G c hhalf
  change 12 ≤ n at h12
  change n < 21 at h21
  change n ^ 2 < 9 * e at he_lo
  change 10000 * e < 1145 * n ^ 2 at he_hi
  have hsmall := possible_small_order n e h12 h21 he_lo he_hi hsumDeg
  rcases hsmall with h13 | h16 | h17 | h20
  · have he : e = 19 := by norm_num [h13] at he_lo he_hi; omega
    have hd : D = 3 := by change (257 * n - 1) / 1000 = 3; rw [h13]
    exact no_coloring_13 a E hmono (hsum.trans h13) (by rw [h13] at ha; omega)
      (htot'.trans he) hsym hdiag (by simpa only [hd] using hdegree)
      (by simpa only [h13] using hcuts)
  · have he : e = 29 := by norm_num [h16] at he_lo he_hi; omega
    have hd : D = 4 := by change (257 * n - 1) / 1000 = 4; rw [h16]
    exact no_coloring_16 a E hmono (hsum.trans h16) (by rw [h16] at ha; omega)
      (htot'.trans he) hsym hdiag (by simpa only [hd] using hdegree)
      (by simpa only [h16] using hcuts)
  · have he : e = 33 := by norm_num [h17] at he_lo he_hi; omega
    have hd : D = 4 := by change (257 * n - 1) / 1000 = 4; rw [h17]
    exact no_coloring_17 a E hmono (hsum.trans h17) (by rw [h17] at ha; omega)
      (htot'.trans he) hsym hdiag (by simpa only [hd] using hdegree)
      (by simpa only [h17] using hcuts)
  · have he : e = 45 := by norm_num [h20] at he_lo he_hi; omega
    have hd : D = 5 := by change (257 * n - 1) / 1000 = 5; rw [h20]
    exact no_coloring_20 a E hmono (hsum.trans h20) (by rw [h20] at ha; omega)
      (htot'.trans he) hsym hdiag (by simpa only [hd] using hdegree)
      (by simpa only [h20] using hcuts)

end Helpers

/-- The structural bounds inherited from the parent, with an actual four-cycle. -/
private def GraphBounds {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let d := fun v : V => (G.neighborSet v).ncard
  G.CliqueFree 3 ∧ 21 ≤ n ∧ ¬ G.Colorable 3 ∧
  n ^ 2 < 9 * e ∧ 10000 * e < 1145 * n ^ 2 ∧
  2 * (∑ v, d v ^ 2) ≤ n * e ∧
  11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e ∧
  (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 356 * n) ∧
  (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) ∧
  (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) ∧
  (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
    2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n) ∧
  10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 ∧
  3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) ∧
  (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
    (n - 1 - d v) * (n - 2 * d v)) ∧
  (∀ v : V, 1000 * d v < 257 * n) ∧ (∃ v : V, 4 * d v < n) ∧
  (∀ x y : V, G.Adj x y → 2 * (d x + d y) ≤ n) ∧
  (∃ u v : V, let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
    G.Adj u v ∧ d u ≤ d v ∧ 33 * n < 200 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
    (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
    1000 * (G.induce R).edgeSet.ncard < 43 * n ^ 2) ∧
  (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)

/-- Each pair among the three largest classes reaches half the graph. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 4)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d : V → ℕ := fun v => (G.neighborSet v).ncard
    let C : Fin 4 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
    let a : Fin 4 → ℕ := fun i => #(C i)
    let E : Fin 4 → Fin 4 → ℕ := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
    G.CliqueFree 3 → 21 ≤ n → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e → 10000 * e < 1145 * n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 356 * n) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 1000 * d v < 257 * n) → (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v : V, G.Adj u v ∧ d u ≤ d v ∧ 33 * n < 200 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    Monotone a → n ≤ 2 * (a 1 + a 2) →
    (∀ i j, i ≠ j → a i ≤ n / 2 → n / 2 ≤ a i + a j → (n ^ 2 / 50 + 1) * a j ≤ (n / 2 - a i) * E i j) →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → a i + a j ≤ n / 2 → n / 2 ≤ a i + a j + a k →
      (n ^ 2 / 50 + 1) * a k ≤ E i j * a k + (n / 2 - (a i + a j)) * (E i k + E j k)) →
    ∃ U : Set V, n ≤ 2 * U.ncard + 1 ∧ 50 * (G.induce U).edgeSet.ncard ≤ n ^ 2

/-- The largest class reaches half the graph with any other class. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 4)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d : V → ℕ := fun v => (G.neighborSet v).ncard
    let C : Fin 4 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
    let a : Fin 4 → ℕ := fun i => #(C i)
    let E : Fin 4 → Fin 4 → ℕ := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
    G.CliqueFree 3 → 21 ≤ n → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e → 10000 * e < 1145 * n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 356 * n) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 1000 * d v < 257 * n) → (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v : V, G.Adj u v ∧ d u ≤ d v ∧ 33 * n < 200 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    Monotone a → n < 2 * (a 0 + a 3) →
    (∀ i j, i ≠ j → a i ≤ n / 2 → n / 2 ≤ a i + a j → (n ^ 2 / 50 + 1) * a j ≤ (n / 2 - a i) * E i j) →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → a i + a j ≤ n / 2 → n / 2 ≤ a i + a j + a k →
      (n ^ 2 / 50 + 1) * a k ≤ E i j * a k + (n / 2 - (a i + a j)) * (E i k + E j k)) →
    ∃ U : Set V, n ≤ 2 * U.ncard + 1 ∧ 50 * (G.induce U).edgeSet.ncard ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1.H2 := by
  intro hH1 hH2 V _ G n e d hTF h12 hnot3 h4 he_lo he_hi h2D hmom hα hC5 hB hB3
    hquad hcub hVNa hΔ hδ hB1 hM hC4
  classical
  by_cases hsmall : Fintype.card V < 21
  · exact small_order_has_sparse_half G h12 hsmall h4 he_lo he_hi hα hΔ
  have h21 : 21 ≤ Fintype.card V := Nat.le_of_not_gt hsmall
  by_contra hno
  have hhalf (U : Set V) (hU : Fintype.card V ≤ 2 * U.ncard + 1) :
      Fintype.card V ^ 2 / 50 + 1 ≤ (G.induce U).edgeSet.ncard := by
    have hgt : Fintype.card V ^ 2 < 50 * (G.induce U).edgeSet.ncard :=
      Nat.lt_of_not_ge (fun h => hno ⟨U, hU, h⟩)
    omega
  obtain ⟨c, hmono⟩ := sorted_coloring G h4
  have cuts := colorCuts_of_no_sparse_half G c hhalf
  by_cases hsize : Fintype.card V ≤ 2 * (colorSize c 1 + colorSize c 2)
  · exact hno (hH1 V G c hTF h21 hnot3 he_lo he_hi h2D hmom hα hB hB3 hquad hcub hΔ hδ hB1 hM (hC4 h21) hmono hsize cuts.1 cuts.2)
  · have hsum := colorSize_sum c
    simp only [Fin.sum_univ_four] at hsum
    have h03 : Fintype.card V < 2 * (colorSize c 0 + colorSize c 3) := by omega
    exact hno (hH2 V G c hTF h21 hnot3 he_lo he_hi h2D hmom hα hB hB3 hquad hcub hΔ hδ hB1 hM (hC4 h21) hmono h03 cuts.1 cuts.2)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H2_R1
