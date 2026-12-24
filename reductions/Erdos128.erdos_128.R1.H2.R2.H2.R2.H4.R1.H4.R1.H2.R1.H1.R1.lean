import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1

/-!
Discharge orders below 36 by integer averaging on pairs of color classes.
For the remaining orders, sort the color classes and split on whether the
vertices outside the two maximum-edge neighborhoods induce a bipartite graph.
The integer cut bound applies to any extension by an independent set.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let R := Set.univ \ (N u ∪ N v)
    let a := fun i => (c.colorClass i).ncard
    G.CliqueFree 3 → 36 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (∀ i, n < 4*a i) → a 0 ≤ a 1 → a 1 ≤ a 2 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    125*(d u+d v) < 89*n → 250*E R < 11*n^2 →
    n^2*d v < 25*E (N u ∪ N v)*(n-2*d u) →
    n^2*d u < 25*E (N u ∪ N v)*(n-2*d v) →
    (G.induce R).Colorable 2 →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (∃ x y z t, x ≠ z ∧ y ≠ t ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
    (∀ S T : Set V, Disjoint S T → G.IsIndepSet T → S.ncard ≤ n/2 →
      n/2 ≤ S.ncard+T.ncard →
      (n^2/50+1)*T.ncard ≤ T.ncard*E S+(n/2-S.ncard)*(E (S ∪ T)-E S)) →
    False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let R := Set.univ \ (N u ∪ N v)
    let a := fun i => (c.colorClass i).ncard
    G.CliqueFree 3 → 36 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (∀ i, n < 4*a i) → a 0 ≤ a 1 → a 1 ≤ a 2 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    125*(d u+d v) < 89*n → 250*E R < 11*n^2 →
    n^2*d v < 25*E (N u ∪ N v)*(n-2*d u) →
    n^2*d u < 25*E (N u ∪ N v)*(n-2*d v) →
    ¬ (G.induce R).Colorable 2 →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (∃ x y z t, x ≠ z ∧ y ≠ t ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
    (∀ S T : Set V, Disjoint S T → G.IsIndepSet T → S.ncard ≤ n/2 →
      n/2 ≤ S.ncard+T.ncard →
      (n^2/50+1)*T.ncard ≤ T.ncard*E S+(n/2-S.ncard)*(E (S ∪ T)-E S)) →
    False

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
        Finset.sum_add_distrib] at h1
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


private abbrev classFinset {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) (i : Fin 3) : Finset V :=
  Finset.univ.filter (fun v => c v = i)

private abbrev colorSize {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) (i : Fin 3) : ℕ :=
  #(classFinset c i)

private lemma colorClass_disjoint {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (classFinset c i) (classFinset c j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

private lemma colorClass_indep {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) (i : Fin 3) :
    G.IsIndepSet (classFinset c i : Set V) := by
  intro u hu v hv _ hadj
  exact c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)

private lemma sorted_coloring {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : G.Colorable 3) :
    ∃ c : G.Coloring (Fin 3), Monotone (colorSize c) := by
  obtain ⟨c₀⟩ := h
  let perm := Tuple.sort (colorSize c₀)
  let c : G.Coloring (Fin 3) := SimpleGraph.Coloring.mk (fun v => perm.symm (c₀ v))
    (fun huv hEq => c₀.valid huv (perm.symm.injective hEq))
  have hcard (i : Fin 3) : colorSize c i = colorSize c₀ (perm i) := by
    unfold colorSize
    congr 1
    ext v
    simp only [classFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    change perm.symm (c₀ v) = i ↔ c₀ v = perm i
    exact Equiv.symm_apply_eq perm
  refine ⟨c, fun i j hij => ?_⟩
  rw [hcard, hcard]
  exact Tuple.monotone_sort (colorSize c₀) hij

private lemma colorSize_sum {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) :
    ∑ i, colorSize c i = Fintype.card V := by
  have h (f : V → ℕ) : ∑ v : V, f v = ∑ i : Fin 3, ∑ v ∈ classFinset c i, f v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => c v)
      (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _)]
  simpa [colorSize] using (h (fun _ => 1)).symm

/-- Isolate the integer lower bound on the number of edges between two classes. -/
private lemma cutLower (n i j x : ℕ)
    (h : (n ^ 2 / 50 + 1) * j ≤ (n / 2 - i) * x) :
    ((n ^ 2 / 50 + 1) * j + (n / 2 - i) - 1) / (n / 2 - i) ≤ x := by
  by_cases hz : n / 2 - i = 0
  · simp [hz]
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hz)).2
    rw [Nat.succ_mul x (n / 2 - i), Nat.mul_comm x (n / 2 - i)]
    omega

/- Check the sorted class sizes below order 36. The third size is fixed by the first two. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma smallCertificate (n : ℕ) (hn : 12 ≤ n) (hn' : n < 36) :
    ∀ a b : Fin 14,
      let i := a.val
      let j := b.val
      let k := n - i - j
      let lo := fun q p => ((n ^ 2 / 50 + 1) * p + (n / 2 - q) - 1) / (n / 2 - q)
      i ≤ j → j ≤ k → n < 4 * i → 8 * k < 3 * n →
      lo j i + lo k i + lo k j ≤ n ^ 2 / 8 →
      (n = 12 ∨ n = 24) ∧ 3 * i = n ∧ 3 * j = n ∧ 3 * k = n ∧
      lo j i = n ^ 2 / 24 ∧ lo k i = n ^ 2 / 24 ∧ lo k j = n ^ 2 / 24 := by
  interval_cases n <;> decide +kernel

private lemma color_total {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 3)) :
    crossEdges G (classFinset c 0) (classFinset c 1) +
    crossEdges G (classFinset c 0) (classFinset c 2) +
    crossEdges G (classFinset c 1) (classFinset c 2) = G.edgeSet.ncard := by
  have h := color_class_edge_total G c
  change (∑ i : Fin 3, ∑ j : Fin 3, crossEdges G (classFinset c i) (classFinset c j)) =
    2 * G.edgeSet.ncard at h
  have hzero (i : Fin 3) : crossEdges G (classFinset c i) (classFinset c i) = 0 :=
    crossEdges_indep_eq_zero G _ _ (by simpa using colorClass_indep c i)
  simp only [Fin.sum_univ_three, hzero, zero_add, add_zero] at h
  rw [crossEdges_comm G (classFinset c 1) (classFinset c 0),
    crossEdges_comm G (classFinset c 2) (classFinset c 0),
    crossEdges_comm G (classFinset c 2) (classFinset c 1)] at h
  omega

/-- Keep the union of full partition cells and average over extensions in an independent set. -/
private lemma partition_cut {V : Type} [Fintype V] (G : SimpleGraph V)
    (hhalf : ∀ U : Set V, Fintype.card V ≤ 2 * U.ncard + 1 →
      Fintype.card V ^ 2 / 50 + 1 ≤ (G.induce U).edgeSet.ncard)
    (S T : Set V) (hdis : Disjoint S T) (hT : G.IsIndepSet T)
    (hS : S.ncard ≤ Fintype.card V / 2)
    (hST : Fintype.card V / 2 ≤ S.ncard + T.ncard) :
    (Fintype.card V ^ 2 / 50 + 1) * T.ncard ≤
      T.ncard * (G.induce S).edgeSet.ncard + (Fintype.card V / 2 - S.ncard) *
        ((G.induce (S ∪ T)).edgeSet.ncard - (G.induce S).edgeSet.ncard) := by
  classical
  let A := S.toFinset
  let B := T.toFinset
  have hA : (A : Set V) = S := Set.coe_toFinset S
  have hB : (B : Set V) = T := Set.coe_toFinset T
  have hd : Disjoint A B := by
    rw [← Finset.disjoint_coe, hA, hB]
    exact hdis
  have hind : G.IsIndepSet (B : Set V) := by rwa [hB]
  have h1 : S.ncard = A.card := by rw [← Set.ncard_coe_finset, hA]
  have h2 : T.ncard = B.card := by rw [← Set.ncard_coe_finset, hB]
  rw [h1] at hS
  rw [h1, h2] at hST ⊢
  rw [← hA, ← hB, ← Finset.coe_union,
    induce_union_indep_right_edge_ncard G A B hd hind, Nat.add_sub_cancel_left]
  simpa only [mul_comm B.card] using integer_cut G _ hhalf A B hd hind hS hST

private lemma smallPair {V : Type*} [DecidableEq V] (A : Finset V) (w : V → ℕ)
    (hA : #A = 4) (hsum : ∑ x ∈ A, w x = 6) :
    ∃ U ⊆ A, #U = 2 ∧ ∑ x ∈ U, w x ≤ 2 := by
  by_contra! hno
  have hlow : ∃ x ∈ A, w x ≤ 1 := by
    by_contra! h
    have hbound := Finset.sum_le_sum (s := A) (f := fun _ => 2)
      (g := w) (fun x hx => show 2 ≤ w x from h x hx)
    simp [hA, hsum] at hbound
  obtain ⟨x, hx, hwx⟩ := hlow
  have hcard : #(A.erase x) = 3 := by rw [Finset.card_erase_of_mem hx, hA]
  have hsum' := Finset.sum_erase_add A w hx
  rw [hsum] at hsum'
  have hbound := Finset.sum_le_sum (s := A.erase x) (f := fun _ => 3 - w x)
    (g := w) (fun y hy => ?_)
  · simp only [Finset.sum_const, hcard, smul_eq_mul] at hbound
    omega
  · obtain ⟨hyx, hyA⟩ := Finset.mem_erase.mp hy
    have hpair := hno {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hyA)) (by simp [Ne.symm hyx])
    rw [Finset.sum_insert (by simpa using Ne.symm hyx), Finset.sum_singleton] at hpair
    omega

private lemma constantCrossDegrees {V : Type*} [DecidableEq V]
    (A : Finset V) (w : V → ℕ) (hA : #A = 8) (hsum : ∑ x ∈ A, w x = 24)
    (hfour : ∀ U ⊆ A, #U = 4 → 12 ≤ ∑ x ∈ U, w x) :
    ∀ x ∈ A, w x = 3 := by
  have hexact (U : Finset V) (hU : U ⊆ A) (hcard : #U = 4) :
      ∑ x ∈ U, w x = 12 := by
    have hrest : #(A \ U) = 4 := by rw [Finset.card_sdiff_of_subset hU, hA, hcard]
    have h := hfour (A \ U) Finset.sdiff_subset hrest
    have h' := hfour U hU hcard
    have he := Finset.sum_sdiff (f := w) hU
    omega
  have heq (x y : V) (hx : x ∈ A) (hy : y ∈ A) : w x = w y := by
    by_cases hxy : x = y
    · rw [hxy]
    have hy' : y ∈ A.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
    have hrest : #((A.erase x).erase y) = 6 := by
      rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hA]
    obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq
      (s := (A.erase x).erase y) (n := 3) (by rw [hrest]; decide)
    have hxU : x ∉ U := fun hm => (Finset.mem_erase.mp (Finset.mem_erase.mp (hU hm)).2).1 rfl
    have hyU : y ∉ U := fun hm => (Finset.mem_erase.mp (hU hm)).1 rfl
    have hUA : U ⊆ A := hU.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hX := hexact (insert x U) (Finset.insert_subset hx hUA)
      (by rw [Finset.card_insert_of_notMem hxU, hcard])
    have hY := hexact (insert y U) (Finset.insert_subset hy hUA)
      (by rw [Finset.card_insert_of_notMem hyU, hcard])
    rw [Finset.sum_insert hxU] at hX
    rw [Finset.sum_insert hyU] at hY
    omega
  intro x hx
  have h := Finset.sum_congr (f := w) (g := fun _ => w x) rfl (fun y hy => heq y x hy hx)
  simp only [hsum, Finset.sum_const, hA, smul_eq_mul] at h
  omega

private lemma regularCut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hA : #A = 8) (hind : G.IsIndepSet (A : Set V))
    (hTF : G.CliqueFree 3) (hdeg : ∀ v ∈ A, #(Finset.univ.filter (G.Adj v)) = 6)
    (hcross : ∀ v ∉ A, #(A.filter (G.Adj v)) = 3) :
    ∃ S : Finset V, #S = 12 ∧ (G.induce (S : Set V)).edgeSet.ncard ≤ 11 := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < #A by omega)
  let B := Finset.univ.filter (G.Adj x)
  have hB : #B = 6 := hdeg x hx
  have hdis : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun z hzA hzB => ?_
    have hxz := (Finset.mem_filter.mp hzB).2
    exact hind hx hzA (G.ne_of_adj hxz) hxz
  have hBind : G.IsIndepSet (B : Set V) := by
    intro u hu v hv _ huv
    exact not_adj_of_cliqueFree_three hTF ((Finset.mem_filter.mp hu).2) huv
      ((Finset.mem_filter.mp hv).2)
  have htotal : crossEdges G A B = 18 := by
    rw [crossEdges_comm]
    change (∑ v ∈ B, #(A.filter (G.Adj v))) = 18
    rw [Finset.sum_congr rfl (g := fun _ => 3) (fun v hv =>
      hcross v (fun hvA => Finset.disjoint_left.mp hdis hvA hv))]
    simp [hB]
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < #B by omega)
  have hzA : z ∉ A := fun h => Finset.disjoint_left.mp hdis h hz
  have hmore : #((A.filter (G.Adj z)).erase x) = 2 := by
    rw [Finset.card_erase_of_mem, hcross z hzA]
    exact Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hz).2.symm⟩
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < #((A.filter (G.Adj z)).erase x) by omega)
  obtain ⟨hyx, hy'⟩ := Finset.mem_erase.mp hy
  obtain ⟨hyA, hzy⟩ := Finset.mem_filter.mp hy'
  let R := (A.erase x).erase y
  have hyA' : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hyx, hyA⟩
  have hR : #R = 6 := by rw [Finset.card_erase_of_mem hyA', Finset.card_erase_of_mem hx, hA]
  have hRA : R ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hRB : Disjoint R B := Disjoint.mono_left hRA hdis
  have hsumX := Finset.sum_erase_add A (fun v => #(B.filter (G.Adj v))) hx
  have hsumY := Finset.sum_erase_add (A.erase x) (fun v => #(B.filter (G.Adj v))) hyA'
  have hdx : B.filter (G.Adj x) = B := Finset.filter_eq_self.mpr
    (fun v hv => (Finset.mem_filter.mp hv).2)
  have hdy : 0 < #(B.filter (G.Adj y)) := Finset.card_pos.mpr
    ⟨z, Finset.mem_filter.mpr ⟨hz, hzy.symm⟩⟩
  rw [hdx, hB] at hsumX
  change _ + 6 = crossEdges G A B at hsumX
  change crossEdges G R B + _ = _ at hsumY
  refine ⟨R ∪ B, by rw [Finset.card_union_of_disjoint hRB, hR, hB], ?_⟩
  rw [induce_union_indep_edge_ncard G R B hRB (fun _ hu _ hv hne hadj => hind (hRA hu) (hRA hv) hne hadj) hBind]
  dsimp only [crossEdges] at htotal hsumX hsumY ⊢
  omega

private lemma tight_small {V : Type} [Fintype V] (G : SimpleGraph V)
    (c : G.Coloring (Fin 3)) :
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let C := c.colorClass
    G.CliqueFree 3 → (n = 12 ∨ n = 24) → 8 * e = n ^ 2 →
    (∀ i, 3 * (C i).ncard = n) →
    (∀ i j, i ≠ j → 3 * E (C i ∪ C j) = e) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2 := by
  intro n e E C hTF hn he hSize hEdges
  classical
  let A (i : Fin 3) : Finset V := Finset.univ.filter fun v => c v = i
  have hA (i : Fin 3) : (A i : Set V) = C i := by
    ext v
    simp [A, C, SimpleGraph.Coloring.colorClass]
  have hmem (v : V) (i : Fin 3) : v ∈ A i ↔ c v = i := by simp [A]
  have hAi (i : Fin 3) : G.IsIndepSet (A i : Set V) := by
    intro u hu v hv _ huv
    exact c.valid huv ((hmem u i).mp hu |>.trans ((hmem v i).mp hv).symm)
  have hdis (i j : Fin 3) (hij : i ≠ j) : Disjoint (A i) (A j) := by
    refine Finset.disjoint_left.mpr fun v hvi hvj => ?_
    exact hij (((hmem v i).mp hvi).symm.trans ((hmem v j).mp hvj))
  have hAsize (i : Fin 3) : 3 * #(A i) = n := by
    simpa only [← hA i, Set.ncard_coe_finset] using hSize i
  have hAsum (i j : Fin 3) (hij : i ≠ j) :
      3 * (∑ v ∈ A j, #((A i).filter (G.Adj v))) = e := by
    have h := hEdges j i hij.symm
    dsimp only [E] at h
    rw [← hA j, ← hA i, ← Finset.coe_union,
      induce_union_indep_edge_ncard G (A j) (A i) (hdis j i hij.symm) (hAi j) (hAi i)] at h
    exact h
  have hcut (i j : Fin 3) (hij : i ≠ j) (U : Finset V) (hU : U ⊆ A j) :
      let S := U ∪ A i
      S.card = #U + #(A i) ∧ E (S : Set V) = ∑ v ∈ U, #((A i).filter (G.Adj v)) := by
    have hd : Disjoint U (A i) := Disjoint.mono_left hU (hdis j i hij.symm)
    exact ⟨Finset.card_union_of_disjoint hd,
      induce_union_indep_edge_ncard G U (A i) hd (fun _ hu _ hv hne hadj => hAi j (hU hu) (hU hv) hne hadj) (hAi i)⟩
  rcases hn with hn | hn
  · have he12 : e = 18 := by rw [hn] at he; norm_num at he; omega
    have hsize (i : Fin 3) : #(A i) = 4 := by have := hAsize i; omega
    have hsum := hAsum 0 1 (by decide)
    obtain ⟨U, hU, hcard, hbound⟩ := smallPair (A 1) (fun v => #((A 0).filter (G.Adj v)))
      (hsize 1) (by omega)
    obtain ⟨hs, hsE⟩ := hcut 0 1 (by decide) U hU
    refine ⟨(↑(U ∪ A 0) : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hs, hcard, hsize, hn]
      decide
    · rw [hsE, hn]
      norm_num
      omega
  · by_contra hno
    have he24 : e = 72 := by rw [hn] at he; norm_num at he; omega
    have hsize (i : Fin 3) : #(A i) = 8 := by have := hAsize i; omega
    have hreg (i j : Fin 3) (hij : i ≠ j) (v : V) (hv : v ∈ A j) :
        #((A i).filter (G.Adj v)) = 3 := by
      have hsum := hAsum i j hij
      refine constantCrossDegrees (A j) (fun v => #((A i).filter (G.Adj v)))
        (hsize j) (by omega) ?_ v hv
      intro U hU hcard
      obtain ⟨hs, hsE⟩ := hcut i j hij U hU
      by_contra! hlt
      apply hno
      refine ⟨(↑(U ∪ A i) : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hs, hsize, hcard, hn]
        decide
      · rw [hsE, hn]
        norm_num
        omega
    have hdeg0 (v : V) (hv : v ∈ A 0) : #(Finset.univ.filter (G.Adj v)) = 6 := by
      let B (i : Fin 3) := (A i).filter (G.Adj v)
      have hB : Finset.univ.filter (G.Adj v) = B 1 ∪ B 2 := by
        ext z
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hmem]
        constructor
        · intro hvz
          have hz : c z ≠ 0 := fun h => c.valid hvz (((hmem v 0).mp hv).trans h.symm)
          have hz12 : c z = 1 ∨ c z = 2 := by omega
          rcases hz12 with h | h
          · exact Or.inl ⟨h, hvz⟩
          · exact Or.inr ⟨h, hvz⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      have hBd : Disjoint (B 1) (B 2) :=
        (hdis 1 2 (by decide)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [hB, Finset.card_union_of_disjoint hBd]
      change #((A 1).filter (G.Adj v)) + #((A 2).filter (G.Adj v)) = 6
      rw [hreg 1 0 (by decide) v hv, hreg 2 0 (by decide) v hv]
    have hcross (v : V) (hv : v ∉ A 0) : #((A 0).filter (G.Adj v)) = 3 :=
      hreg 0 (c v) (fun h => hv ((hmem v 0).mpr h.symm)) v ((hmem v (c v)).mpr rfl)
    obtain ⟨S, hS, hE⟩ := regularCut G (A 0) (hsize 0) (hAi 0) hTF hdeg0 hcross
    apply hno
    refine ⟨(S : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hS, hn]
      decide
    · change 50 * (G.induce (S : Set V)).edgeSet.ncard ≤ n ^ 2
      rw [hn]
      norm_num
      omega

private lemma small_order {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hn : 12 ≤ Fintype.card V) (hn' : Fintype.card V < 36) (hc : G.Colorable 3)
    (he : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (hα : ∀ S : Set V, G.IsIndepSet S → 8 * S.ncard < 3 * Fintype.card V)
    (hhalf : ∀ U : Set V, Fintype.card V ≤ 2 * U.ncard + 1 →
      Fintype.card V ^ 2 / 50 + 1 ≤ (G.induce U).edgeSet.ncard) :
    ∃ U : Set V, Fintype.card V ≤ 2 * U.ncard + 1 ∧
      50 * (G.induce U).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨c, hmono⟩ := sorted_coloring G hc
  let n := Fintype.card V
  let a := colorSize c
  let C := classFinset c
  let X := fun i j => crossEdges G (C i) (C j)
  let lo := fun q p => ((n ^ 2 / 50 + 1) * p + (n / 2 - q) - 1) / (n / 2 - q)
  have hsum : a 0 + a 1 + a 2 = n := by
    simpa [a, n, Fin.sum_univ_three] using colorSize_sum c
  have hlarge (i : Fin 3) : 8 * a i < 3 * n := by
    have hh := hα (C i : Set V) (colorClass_indep c i)
    simpa [Set.ncard_coe_finset] using hh
  have h01 : a 0 ≤ a 1 := hmono (by decide : (0 : Fin 3) ≤ 1)
  have h12 : a 1 ≤ a 2 := hmono (by decide : (1 : Fin 3) ≤ 2)
  have h0 := hlarge 0
  have h1 := hlarge 1
  have h2 := hlarge 2
  have ha0 : n < 4 * a 0 := by omega
  have ha1 : n < 4 * a 1 := by omega
  have ha2 : n < 4 * a 2 := by omega
  have hcuts (i j : Fin 3) (hij : i ≠ j) :
      lo (a i) (a j) ≤ X i j := by
    have hi := hlarge i
    have hj := hlarge j
    have hai : n < 4 * a i := by fin_cases i <;> assumption
    have haj : n < 4 * a j := by fin_cases j <;> assumption
    have hh := integer_cut G _ hhalf (C i) (C j) (colorClass_disjoint c hij)
      (colorClass_indep c j) (show a i ≤ n / 2 by omega)
      (show n / 2 ≤ a i + a j by omega)
    have hz := crossEdges_indep_eq_zero G (C i) (C i)
      (by simpa [C] using colorClass_indep c i)
    rw [← two_mul_induce_edgeSet_ncard] at hz
    have hzero : (G.induce (C i : Set V)).edgeSet.ncard = 0 := by omega
    rw [hzero, zero_mul, zero_add] at hh
    exact cutLower n (a i) (a j) (X i j) hh
  have hsym (i j : Fin 3) : X i j = X j i := crossEdges_comm G _ _
  have l01 := hcuts 1 0 (by decide)
  have l02 := hcuts 2 0 (by decide)
  have l12 := hcuts 2 1 (by decide)
  rw [hsym 1 0] at l01
  rw [hsym 2 0] at l02
  rw [hsym 2 1] at l12
  have htot : X 0 1 + X 0 2 + X 1 2 = G.edgeSet.ncard := color_total G c
  have he' : G.edgeSet.ncard ≤ n ^ 2 / 8 := by change 8 * G.edgeSet.ncard ≤ n ^ 2 at he; omega
  have hlos : lo (a 1) (a 0) + lo (a 2) (a 0) + lo (a 2) (a 1) ≤ n ^ 2 / 8 := by omega
  change n < 36 at hn'
  have hlast : n - a 0 - a 1 = a 2 := by omega
  have hcert := smallCertificate n hn hn' ⟨a 0, by omega⟩ ⟨a 1, by omega⟩
  dsimp only at hcert
  simp only [hlast] at hcert
  obtain ⟨hs, hb0, hb1, hb2, hl01, hl02, hl12⟩ := hcert h01 h12 ha0 h2 hlos
  have hnrel : 3 * (n ^ 2 / 24) = n ^ 2 / 8 ∧ 8 * (n ^ 2 / 8) = n ^ 2 := by
    rcases hs with h | h <;> norm_num [h]
  change lo (a 1) (a 0) = n ^ 2 / 24 at hl01
  change lo (a 2) (a 0) = n ^ 2 / 24 at hl02
  change lo (a 2) (a 1) = n ^ 2 / 24 at hl12
  rw [hl01] at l01
  rw [hl02] at l02
  rw [hl12] at l12
  have hE01 : X 0 1 = n ^ 2 / 24 := by omega
  have hE02 : X 0 2 = n ^ 2 / 24 := by omega
  have hE12 : X 1 2 = n ^ 2 / 24 := by omega
  have hCe : ∀ i j, i ≠ j → 3 * X i j = G.edgeSet.ncard := by
    have h0' := hsym 1 0
    have h1' := hsym 2 0
    have h2' := hsym 2 1
    intro i j hij
    have hc01 : 3 * X 0 1 = G.edgeSet.ncard := by omega
    have hc02 : 3 * X 0 2 = G.edgeSet.ncard := by omega
    have hc12 : 3 * X 1 2 = G.edgeSet.ncard := by omega
    have hc10 : 3 * X 1 0 = G.edgeSet.ncard := by omega
    have hc20 : 3 * X 2 0 = G.edgeSet.ncard := by omega
    have hc21 : 3 * X 2 1 = G.edgeSet.ncard := by omega
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption
  have hC (i : Fin 3) : (C i : Set V) = c.colorClass i := by ext x; simp [C, classFinset, SimpleGraph.Coloring.colorClass]
  have heq : 8 * G.edgeSet.ncard = n ^ 2 := by omega
  refine tight_small G c hTF hs heq ?_ ?_
  · intro i
    rw [← hC, Set.ncard_coe_finset]
    change 3 * a i = n
    fin_cases i <;> assumption
  · intro i j hij
    dsimp only
    rw [← hC, ← hC, ← Finset.coe_union,
      induce_union_indep_edge_ncard G (C i) (C j) (colorClass_disjoint c hij)
        (colorClass_indep c i) (colorClass_indep c j)]
    exact hCe i j hij

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1.H1 := by
  classical
  intro h1 h2 V _ G
  dsimp only
  intro hTF hn _hLo he hm hα hdensity hcolor hC5 hpair hquad hcub hcomp _hmin hcap hmax hlight htri hC4
  by_contra! hno
  let n := Fintype.card V
  have hhalf (S : Set V) (hS : n ≤ 2 * S.ncard + 1) :
      n ^ 2 / 50 + 1 ≤ (G.induce S).edgeSet.ncard := by
    have h : n ^ 2 < 50 * (G.induce S).edgeSet.ncard := hno S hS
    omega
  obtain ⟨c₀, _⟩ := hcolor
  by_cases hn36 : n < 36
  · obtain ⟨S, hS, hE⟩ := small_order G hTF hn hn36 ⟨c₀⟩ he hα hhalf
    exact (Nat.not_lt_of_ge hE) (hno S hS)
  obtain ⟨c, hsort⟩ := sorted_coloring G ⟨c₀⟩
  have haEq (i : Fin 3) : (c.colorClass i).ncard = colorSize c i := by
    have h : c.colorClass i = (classFinset c i : Set V) := by
      ext x
      simp [SimpleGraph.Coloring.colorClass, classFinset]
    rw [h, Set.ncard_coe_finset]
  have hsum : (c.colorClass 0).ncard + (c.colorClass 1).ncard + (c.colorClass 2).ncard = n := by
    simpa only [haEq, Fin.sum_univ_three] using colorSize_sum c
  have hlarge (i : Fin 3) : 8 * (c.colorClass i).ncard < 3 * n :=
    hα _ (c.isIndepSet_colorClass i)
  have ha (i : Fin 3) : n < 4 * (c.colorClass i).ncard := by
    have h0 := hlarge 0
    have h1 := hlarge 1
    have h2 := hlarge 2
    have ha0 : n < 4 * (c.colorClass 0).ncard := by omega
    have ha1 : n < 4 * (c.colorClass 1).ncard := by omega
    have ha2 : n < 4 * (c.colorClass 2).ncard := by omega
    fin_cases i <;> assumption
  have h01 : (c.colorClass 0).ncard ≤ (c.colorClass 1).ncard := by
    simpa only [haEq] using hsort (by decide : (0 : Fin 3) ≤ 1)
  have h12 : (c.colorClass 1).ncard ≤ (c.colorClass 2).ncard := by
    simpa only [haEq] using hsort (by decide : (1 : Fin 3) ≤ 2)
  obtain ⟨u, v, huv, huvle, hheavy, hdu, hbest, hR, cut₁, cut₂⟩ := hmax
  have hn' : 36 ≤ n := by omega
  have hc4 := hC4 (by omega)
  have hhalf' (S : Set V) (hS : n ≤ 2 * S.ncard + 1) :
      n ^ 2 / 50 < (G.induce S).edgeSet.ncard := hhalf S hS
  by_cases hr : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Colorable 2
  · exact h1 V G c u v hTF hn' hdensity he hm hα ha h01 h12 hC5 hpair hquad hcub hcomp
      huv huvle hheavy hdu hbest (hcap u v huv) hR cut₁ cut₂ hr hlight htri hc4 hhalf'
      (partition_cut G hhalf)
  · exact h2 V G c u v hTF hn' hdensity he hm hα ha h01 h12 hC5 hpair hquad hcub hcomp
      huv huvle hheavy hdu hbest (hcap u v huv) hR cut₁ cut₂ hr hlight htri hc4 hhalf'
      (partition_cut G hhalf)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1
