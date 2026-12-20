import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1

/-!
# Color-class cuts for the three-colorable core

An integer averaging bound on color classes rules out all orders below 36
except 12 and 24. For larger orders use cuts defined by the classes and the
two neighborhoods at the maximum-degree-sum edge.
-/

open scoped BigOperators
open Finset
open scoped Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1

/-- The two exceptional small orders, with all three color cuts tight. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V)
    G.CliqueFree 3 → (n = 12 ∨ n = 24) → 8 * e = n ^ 2 →
    (∀ i, 3 * (C i).ncard = n) →
    (∀ i j, i ≠ j → 3 * E (C i ∪ C j) = e) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∀ v, 10 * d v < 3 * n) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- The partition cut bounds when the remainder is bipartite. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    G.CliqueFree 3 → 36 ≤ n →
    (∀ i, n < 4 * ({v | c v = i} : Set V).ncard) →
    3 * n ^ 2 < 25 * e →
    8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * S.ncard ∧ n ^ 2 < 50 * E S) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 10 * d v < 3 * n) →
    (∃ v, 4 * d v ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v, let R := Set.univ \ (N u ∪ N v)
      let p := fun x => (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
      G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
      d u + d v + R.ncard = n ∧ n ≤ 2 * R.ncard ∧ n ^ 2 < 50 * E R ∧
      25 * R.ncard < 13 * n ∧ 200 * E R < 9 * n ^ 2 ∧ 2 * n ^ 2 < 125 * E (N u ∪ N v) ∧
      (G.induce R).Colorable 2 ∧
      ∀ I : Set (Fin 3 × Fin 3), let S := {x | p x ∈ I}
        ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
        S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
        (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- The partition cut bounds when the remainder is not bipartite. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    G.CliqueFree 3 → 36 ≤ n →
    (∀ i, n < 4 * ({v | c v = i} : Set V).ncard) →
    3 * n ^ 2 < 25 * e →
    8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * S.ncard ∧ n ^ 2 < 50 * E S) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 10 * d v < 3 * n) →
    (∃ v, 4 * d v ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v, let R := Set.univ \ (N u ∪ N v)
      let p := fun x => (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
      G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
      d u + d v + R.ncard = n ∧ n ≤ 2 * R.ncard ∧ n ^ 2 < 50 * E R ∧
      25 * R.ncard < 13 * n ∧ 200 * E R < 9 * n ^ 2 ∧ 2 * n ^ 2 < 125 * E (N u ∪ N v) ∧
      ¬ (G.induce R).Colorable 2 ∧
      ∀ I : Set (Fin 3 × Fin 3), let S := {x | p x ∈ I}
        ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
        S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
        (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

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


private abbrev colorClass {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) (i : Fin 3) : Finset V :=
  Finset.univ.filter (fun v => c v = i)

private abbrev colorSize {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) (i : Fin 3) : ℕ :=
  #(colorClass c i)

private lemma colorClass_disjoint {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (colorClass c i) (colorClass c j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

private lemma colorClass_indep {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) (i : Fin 3) :
    G.IsIndepSet (colorClass c i : Set V) := by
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
    simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
    change perm.symm (c₀ v) = i ↔ c₀ v = perm i
    exact Equiv.symm_apply_eq perm
  refine ⟨c, fun i j hij => ?_⟩
  rw [hcard, hcard]
  exact Tuple.monotone_sort (colorSize c₀) hij

private lemma colorSize_sum {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) :
    ∑ i, colorSize c i = Fintype.card V := by
  have h (f : V → ℕ) : ∑ v : V, f v = ∑ i : Fin 3, ∑ v ∈ colorClass c i, f v := by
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
    crossEdges G (colorClass c 0) (colorClass c 1) +
    crossEdges G (colorClass c 0) (colorClass c 2) +
    crossEdges G (colorClass c 1) (colorClass c 2) = G.edgeSet.ncard := by
  have h := color_class_edge_total G c
  change (∑ i : Fin 3, ∑ j : Fin 3, crossEdges G (colorClass c i) (colorClass c j)) =
    2 * G.edgeSet.ncard at h
  have hzero (i : Fin 3) : crossEdges G (colorClass c i) (colorClass c i) = 0 :=
    crossEdges_indep_eq_zero G _ _ (by simpa using colorClass_indep c i)
  simp only [Fin.sum_univ_three, hzero, zero_add, add_zero] at h
  rw [crossEdges_comm G (colorClass c 1) (colorClass c 0),
    crossEdges_comm G (colorClass c 2) (colorClass c 0),
    crossEdges_comm G (colorClass c 2) (colorClass c 1)] at h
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

private lemma small_order {V : Type} [Fintype V] (G : SimpleGraph V)
    (hsmall : H1) (hTF : G.CliqueFree 3)
    (hn : 12 ≤ Fintype.card V) (hn' : Fintype.card V < 36) (hc : G.Colorable 3)
    (he : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (hα : ∀ S : Set V, G.IsIndepSet S → 8 * S.ncard < 3 * Fintype.card V)
    (hpair : ∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V)
    (hdeg : ∀ v, 10 * (G.neighborSet v).ncard < 3 * Fintype.card V)
    (hhalf : ∀ U : Set V, Fintype.card V ≤ 2 * U.ncard + 1 →
      Fintype.card V ^ 2 / 50 + 1 ≤ (G.induce U).edgeSet.ncard) :
    ∃ U : Set V, Fintype.card V ≤ 2 * U.ncard + 1 ∧
      50 * (G.induce U).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨c, hmono⟩ := sorted_coloring G hc
  let n := Fintype.card V
  let a := colorSize c
  let C := colorClass c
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
  have hC (i : Fin 3) : (C i : Set V) = {x | c x = i} := by ext x; simp [C, colorClass]
  have heq : 8 * G.edgeSet.ncard = n ^ 2 := by omega
  refine hsmall V G c hTF hs heq ?_ ?_ hpair hdeg
  · intro i
    dsimp only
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

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1.H1 := by
  intro hsmall hbip hnon V _ G n e N d E hTF hn hc hlo hhi hD hmom hα hC5
    hpair htriple hquad hcub hcomp hdeg hmin hsum hedge hC4
  classical
  by_contra hno
  have hhalf (U : Set V) (hU : n ≤ 2 * U.ncard + 1) :
      n ^ 2 / 50 + 1 ≤ E U := by
    have hh : n ^ 2 < 50 * E U := Nat.lt_of_not_ge (fun h => hno ⟨U, hU, h⟩)
    omega
  obtain ⟨c, hc⟩ := hc
  by_cases hn' : n < 36
  · exact hno (small_order G hsmall hTF hn hn' ⟨c⟩ hhi hα hpair hdeg hhalf)
  have hn36 : 36 ≤ n := by omega
  obtain ⟨u, v, huv, hd, hdu, h4e, hmax, hcard, hRhalf, hRlo, hRsize, hRhi, hUV⟩ := hedge
  let R := Set.univ \ (N u ∪ N v)
  by_cases hB : (G.induce R).Colorable 2
  · exact hno (hbip V G c hTF hn36 hc hlo hhi hD hmom hα hC5 hpair htriple hquad hcub
      hcomp hdeg hmin hsum
      ⟨u, v, huv, hd, hdu, h4e, hmax, hcard, hRhalf, hRlo, hRsize, hRhi, hUV, hB,
        fun _ T hdis hT hS hST => partition_cut G hhalf _ T hdis hT hS hST⟩
      (hC4 (by omega)))
  · exact hno (hnon V G c hTF hn36 hc hlo hhi hD hmom hα hC5 hpair htriple hquad hcub
      hcomp hdeg hmin hsum
      ⟨u, v, huv, hd, hdu, h4e, hmax, hcard, hRhalf, hRlo, hRsize, hRhi, hUV, hB,
        fun _ T hdis hT hS hST => partition_cut G hhalf _ T hdis hT hS hST⟩
      (hC4 (by omega)))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1
