import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 23 ≤ n → 100000 * e < 11335 * n ^ 2 →
    (∃ (col : G.Coloring (Fin 4)) (u : V),
      let f (k : Fin 4) := ({w : V | col w = k} : Set V).ncard
      let d (w : V) := (G.neighborSet w).ncard
      let g (k : Fin 4) := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
      col u = 0 ∧
      (∀ w : V, G.Adj u w → 10000 * (d u + d w) ≤ 5068 * n) ∧
      78 * n ≤ 1000 * f 3 ∧ 1000 * f 3 ≤ 186 * n ∧
      (∀ k : Fin 4, k ≠ 3 → 252 * n ≤ 1000 * f k ∧ 1000 * f k ≤ 313 * n ∧
        911 * n ≤ 1000 * (3 * f k + f 3) ∧ 1000 * (3 * f k + f 3) ≤ 1067 * n) ∧
      218 * n ≤ 1000 * d u ∧ 1000 * d u ≤ 285 * n ∧
      (g 2 ≤ g 1) ∧
      100000 * (e + (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard) + 20000 * n * d u < 21618 * n ^ 2 ∧
      (let N : ℤ := n
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := g k
       (0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3))) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2


def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 23 ≤ n → 100000 * e < 11335 * n ^ 2 →
    (∃ (col : G.Coloring (Fin 4)) (u : V),
      let f (k : Fin 4) := ({w : V | col w = k} : Set V).ncard
      let d (w : V) := (G.neighborSet w).ncard
      let g (k : Fin 4) := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
      col u = 0 ∧
      (∀ w : V, G.Adj u w → 10000 * (d u + d w) ≤ 5068 * n) ∧
      78 * n ≤ 1000 * f 3 ∧ 1000 * f 3 ≤ 186 * n ∧
      (∀ k : Fin 4, k ≠ 3 → 252 * n ≤ 1000 * f k ∧ 1000 * f k ≤ 313 * n ∧
        911 * n ≤ 1000 * (3 * f k + f 3) ∧ 1000 * (3 * f k + f 3) ≤ 1067 * n) ∧
      218 * n ≤ 1000 * d u ∧ 1000 * d u ≤ 285 * n ∧
      (g 2 ≤ g 1) ∧
      100000 * (e + (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard) + 20000 * n * d u < 21618 * n ^ 2 ∧
      (let N : ℤ := n
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := g k
       (0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3))) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2


namespace Helpers

/- ## Section 1: Graph edge counting and cleared-denominator fractional sparse-half cut -/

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

private lemma crossEdges_empty_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : crossEdges G ∅ B = 0 := by
  simp [crossEdges]

private lemma crossEdges_empty_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : crossEdges G A ∅ = 0 := by
  simp [crossEdges]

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

private lemma four_color_edge_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : G.Coloring (Fin 4)) :
    let Cf : Fin 4 → Finset V := fun k => Finset.univ.filter (fun w => col w = k)
    G.edgeSet.ncard =
      crossEdges G (Cf 0) (Cf 1) + crossEdges G (Cf 0) (Cf 2) + crossEdges G (Cf 0) (Cf 3) +
      crossEdges G (Cf 1) (Cf 2) + crossEdges G (Cf 1) (Cf 3) + crossEdges G (Cf 2) (Cf 3) := by
  intro Cf
  have hind : ∀ i : Fin 4, G.IsIndepSet (Cf i : Set V) := fun i x hx y hy _ hxy => by
    simp only [Cf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact col.valid hxy (hx.trans hy.symm)
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (Cf i) (Cf j) := fun i j hij => by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Cf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hij (h1.symm.trans h2)
  have huniv : ((Cf 0 ∪ Cf 1 ∪ Cf 2 ∪ Cf 3 : Finset V) : Set V) = Set.univ := by
    ext w; simp only [Cf, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    generalize h : col w = k; fin_cases k <;> simp [h]
  have heq_univ : G.edgeSet.ncard = (G.induce ((Cf 0 ∪ Cf 1 ∪ Cf 2 ∪ Cf 3 : Finset V) : Set V)).edgeSet.ncard := by
    rw [huniv]
    symm
    refine Set.ncard_congr (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he; rcases e with ⟨⟨x, _⟩, ⟨y, _⟩⟩; exact he
    · intro e₁ e₂ _ _ h
      rcases e₁ with ⟨⟨x₁, _⟩, ⟨y₁, _⟩⟩; rcases e₂ with ⟨⟨x₂, _⟩, ⟨y₂, _⟩⟩
      simp only [Sym2.map_pair_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · intro e he; rcases e with ⟨x, y⟩
      exact ⟨s(⟨x, trivial⟩, ⟨y, trivial⟩), he, rfl⟩
  rw [heq_univ]
  rw [induce_union_indep_right_edge_ncard G (Cf 0 ∪ Cf 1 ∪ Cf 2) (Cf 3)
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj 0 3 (by decide), hdisj 1 3 (by decide)⟩, hdisj 2 3 (by decide)⟩)
    (hind 3)]
  rw [induce_union_indep_right_edge_ncard G (Cf 0 ∪ Cf 1) (Cf 2)
    (Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩)
    (hind 2)]
  rw [induce_union_indep_edge_ncard G (Cf 0) (Cf 1) (hdisj 0 1 (by decide)) (hind 0) (hind 1)]
  rw [crossEdges_union_left G (Cf 0 ∪ Cf 1) (Cf 2) (Cf 3)
    (Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩)]
  rw [crossEdges_union_left G (Cf 0) (Cf 1) (Cf 3) (hdisj 0 1 (by decide))]
  rw [crossEdges_union_left G (Cf 0) (Cf 1) (Cf 2) (hdisj 0 1 (by decide))]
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

private lemma fractional_sparse_half_cleared {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (S T : Finset V) (hdisj : Disjoint S T) (hTind : G.IsIndepSet (T : Set V))
    (hS : 2 * #S ≤ Fintype.card V) (hST : Fintype.card V ≤ 2 * (#S + #T)) :
    let n : ℚ := Fintype.card V
    let wS : ℚ := (#S : ℚ) / n
    let wT : ℚ := (#T : ℚ) / n
    50 * (wT * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
          (1 / 2 - wS) * ((crossEdges G S T : ℚ) / n ^ 2)) ≥ wT := by
  intro n wS wT
  have hn_q : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  by_cases hT0 : #T = 0
  · have hwT : wT = 0 := by dsimp [wT]; rw [hT0]; simp
    have h12S : 0 ≤ 1 / 2 - wS := by
      dsimp [wS]; rw [sub_nonneg, div_le_iff₀ hn_q]
      have : (2 * #S : ℚ) ≤ n := by dsimp only [n]; exact_mod_cast hS
      linarith
    rw [hwT]; simp only [zero_mul, zero_div, zero_add]
    positivity
  · have hTpos : 0 < #T := Nat.pos_of_ne_zero hT0
    set k : ℕ := Fintype.card V / 2 - #S
    have hk_le : k ≤ #T := by omega
    have hch_pos : 0 < (#T).choose k := Nat.choose_pos hk_le
    have hU_bound : ∀ U ∈ T.powersetCard k,
        Fintype.card V ^ 2 ≤ 50 * ((G.induce (S : Set V)).edgeSet.ncard + crossEdges G S U) := by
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
    have hsum_le : (#T).choose k * Fintype.card V ^ 2 ≤
        50 * ((#T).choose k * (G.induce (S : Set V)).edgeSet.ncard +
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
    have hmulT : #T * ((#T).choose k * Fintype.card V ^ 2) ≤
        50 * (#T * ((#T).choose k * (G.induce (S : Set V)).edgeSet.ncard) +
              #T * ∑ U ∈ T.powersetCard k, crossEdges G S U) := by
      have := Nat.mul_le_mul_left (#T) hsum_le
      linarith
    rw [hdouble] at hmulT
    have hnat : #T * Fintype.card V ^ 2 ≤
        50 * (#T * (G.induce (S : Set V)).edgeSet.ncard + k * crossEdges G S T) := by
      have hfac : (#T).choose k * (#T * Fintype.card V ^ 2) ≤
          (#T).choose k * (50 * (#T * (G.induce (S : Set V)).edgeSet.ncard + k * crossEdges G S T)) := by
        linarith
      exact Nat.le_of_mul_le_mul_left hfac hch_pos
    have hq : (#T : ℚ) * n ^ 2 ≤
        50 * ((#T : ℚ) * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) +
              (k : ℚ) * (crossEdges G S T : ℚ)) := by
      dsimp only [n]; exact_mod_cast hnat
    have hk_le_q : (k : ℚ) ≤ n / 2 - (#S : ℚ) := by
      have : 2 * (k + #S) ≤ Fintype.card V := by omega
      have : (2 * (k + #S) : ℚ) ≤ n := by dsimp only [n]; exact_mod_cast this
      linarith
    have hcr_nn : (0 : ℚ) ≤ (crossEdges G S T : ℚ) := by positivity
    have hq2 : (#T : ℚ) * n ^ 2 ≤
        50 * ((#T : ℚ) * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) +
              (n / 2 - (#S : ℚ)) * (crossEdges G S T : ℚ)) := by
      nlinarith only [hq, hk_le_q, hcr_nn]
    have hn3 : (0 : ℚ) < n ^ 3 := by positivity
    have hdiv := div_le_div_of_nonneg_right hq2 hn3.le
    have hL : (#T : ℚ) * n ^ 2 / n ^ 3 = wT := by dsimp [wT]; field_simp [hn_q.ne']
    have hR : 50 * ((#T : ℚ) * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) +
              (n / 2 - (#S : ℚ)) * (crossEdges G S T : ℚ)) / n ^ 3 =
              50 * (wT * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
              (1 / 2 - wS) * ((crossEdges G S T : ℚ) / n ^ 2)) := by
      dsimp [wT, wS]; field_simp [hn_q.ne']; try ring
    linarith


/- ## Section 2: Tightened 4-coloring bounds from `f4_V_exact < 11335/100000` -/

private lemma col_pair_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (col : G.Coloring (Fin 4))
    {i j : Fin 4} (hij : i ≠ j)
    (hSi : 2 * #(Finset.univ.filter (fun w => col w = i)) < Fintype.card V)
    (hSij : Fintype.card V ≤ 2 * (#(Finset.univ.filter (fun w => col w = i)) + #(Finset.univ.filter (fun w => col w = j)))) :
    let n : ℚ := Fintype.card V
    let Cf := fun k : Fin 4 => Finset.univ.filter (fun w => col w = k)
    let a := fun k : Fin 4 => (#(Cf k) : ℚ) / n
    (1 / 2 - a i) * ((crossEdges G (Cf i) (Cf j) : ℚ) / n ^ 2) ≥ a j / 50 := by
  intro n Cf a
  have hdisj : Disjoint (Cf i) (Cf j) := by
    rw [Finset.disjoint_left]; intro w hwi hwj
    simp only [Cf, Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
    exact hij (hwi.symm.trans hwj)
  have hTind : G.IsIndepSet (Cf j : Set V) := fun x hx y hy _ hxy => by
    simp only [Cf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact col.valid hxy (hx.trans hy.symm)
  have hSind : G.IsIndepSet (Cf i : Set V) := fun x hx y hy _ hxy => by
    simp only [Cf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact col.valid hxy (hx.trans hy.symm)
  have h0 : (G.induce (Cf i : Set V)).edgeSet.ncard = 0 := by
    have hA0 : crossEdges G (Cf i) (Cf i) = 0 := crossEdges_indep_eq_zero G (Cf i) (Cf i) (by simpa using hSind)
    have h2 := two_mul_induce_edgeSet_ncard G (Cf i)
    omega
  have hcut := fractional_sparse_half_cleared G hn hH (Cf i) (Cf j) hdisj hTind
    (by dsimp only [Cf]; omega) (by dsimp only [Cf]; omega)
  dsimp only [a, n] at hcut ⊢
  rw [h0] at hcut
  simp only [Nat.cast_zero, zero_div, mul_zero, zero_add] at hcut
  linarith

private lemma col_triple_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (col : G.Coloring (Fin 4))
    {i j t : Fin 4} (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (hSij : 2 * (#(Finset.univ.filter (fun w => col w = i)) + #(Finset.univ.filter (fun w => col w = j))) ≤ Fintype.card V)
    (hSijt : Fintype.card V ≤ 2 * (#(Finset.univ.filter (fun w => col w = i)) + #(Finset.univ.filter (fun w => col w = j)) + #(Finset.univ.filter (fun w => col w = t)))) :
    let n : ℚ := Fintype.card V
    let Cf := fun k : Fin 4 => Finset.univ.filter (fun w => col w = k)
    let a := fun k : Fin 4 => (#(Cf k) : ℚ) / n
    a t * ((crossEdges G (Cf i) (Cf j) : ℚ) / n ^ 2) +
    (1 / 2 - (a i + a j)) * (((crossEdges G (Cf i) (Cf t) : ℚ) + (crossEdges G (Cf j) (Cf t) : ℚ)) / n ^ 2) ≥
      a t / 50 := by
  intro n Cf a
  have hdisj : ∀ p q : Fin 4, p ≠ q → Disjoint (Cf p) (Cf q) := fun p q hpq => by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Cf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hpq (h1.symm.trans h2)
  have hind : ∀ p : Fin 4, G.IsIndepSet (Cf p : Set V) := fun p x hx y hy _ hxy => by
    simp only [Cf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact col.valid hxy (hx.trans hy.symm)
  have hdisj_S_T : Disjoint (Cf i ∪ Cf j) (Cf t) :=
    Finset.disjoint_union_left.mpr ⟨hdisj i t hit, hdisj j t hjt⟩
  have hcard_S : #(Cf i ∪ Cf j) = #(Cf i) + #(Cf j) := Finset.card_union_of_disjoint (hdisj i j hij)
  have heS : (G.induce ((Cf i ∪ Cf j : Finset V) : Set V)).edgeSet.ncard = crossEdges G (Cf i) (Cf j) :=
    induce_union_indep_edge_ncard G (Cf i) (Cf j) (hdisj i j hij) (hind i) (hind j)
  have hcr : crossEdges G (Cf i ∪ Cf j) (Cf t) = crossEdges G (Cf i) (Cf t) + crossEdges G (Cf j) (Cf t) :=
    crossEdges_union_left G (Cf i) (Cf j) (Cf t) (hdisj i j hij)
  have hcut := fractional_sparse_half_cleared G hn hH (Cf i ∪ Cf j) (Cf t) hdisj_S_T (hind t)
    (by rw [hcard_S]; dsimp only [Cf]; omega) (by rw [hcard_S]; dsimp only [Cf]; omega)
  rw [hcard_S, heS, hcr] at hcut
  dsimp only [a, n] at hcut ⊢
  have hsum_q : ((#(Cf i) + #(Cf j) : ℕ) : ℚ) / (Fintype.card V : ℚ) =
      (#(Cf i) : ℚ) / (Fintype.card V : ℚ) + (#(Cf j) : ℚ) / (Fintype.card V : ℚ) := by push_cast; ring
  have hcr_q : ((crossEdges G (Cf i) (Cf t) + crossEdges G (Cf j) (Cf t) : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2 =
      ((crossEdges G (Cf i) (Cf t) : ℚ) + (crossEdges G (Cf j) (Cf t) : ℚ)) / (Fintype.card V : ℚ) ^ 2 := by
    push_cast; rfl
  rw [hsum_q, hcr_q] at hcut
  linarith

set_option maxHeartbeats 1600000 in
private lemma derive_f4_D_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (he11335 : 100000 * G.edgeSet.ncard < 11335 * Fintype.card V ^ 2)
    (col : G.Coloring (Fin 4))
    (hC32 : #(Finset.univ.filter (fun w => col w = 3)) ≤ #(Finset.univ.filter (fun w => col w = 2)))
    (hC21 : #(Finset.univ.filter (fun w => col w = 2)) ≤ #(Finset.univ.filter (fun w => col w = 1)))
    (hC10 : #(Finset.univ.filter (fun w => col w = 1)) ≤ #(Finset.univ.filter (fun w => col w = 0)))
    (h12 : Fintype.card V < 2 * (#(Finset.univ.filter (fun w => col w = 1)) + #(Finset.univ.filter (fun w => col w = 2))))
    (hC3_lo : 78 * Fintype.card V < 1000 * #(Finset.univ.filter (fun w => col w = 3)))
    (hC3_hi : 1000 * #(Finset.univ.filter (fun w => col w = 3)) < 186 * Fintype.card V)
    (hC0_hi : 100 * #(Finset.univ.filter (fun w => col w = 0)) < 34 * Fintype.card V) :
    let n : ℚ := Fintype.card V
    let c := fun k : Fin 4 => (#(Finset.univ.filter (fun w => col w = k)) : ℚ) / n
    400 * (2 * (1 - c 3) * (1 / 2 - c 0) * (1 / 2 - c 1) +
      (c 0 + c 1) * c 1 * (1 / 2 - c 1) + (c 0 + c 2) * c 2 * (1 / 2 - c 1) +
      (c 1 + c 2) * c 2 * (1 / 2 - c 0)) -
      2267 * (1 - 2 * c 3) * (1 / 2 - c 0) * (1 / 2 - c 1) < 0 := by
  intro n c
  let Cf : Fin 4 → Finset V := fun k => Finset.univ.filter (fun w => col w = k)
  let Eij : Fin 4 → Fin 4 → ℚ := fun i j => (crossEdges G (Cf i) (Cf j) : ℚ) / n ^ 2
  have hn_q : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have hn2_q : (0 : ℚ) < n ^ 2 := by positivity
  have hsum_nat : #(Cf 0) + #(Cf 1) + #(Cf 2) + #(Cf 3) = Fintype.card V := by
    have hpart : (Finset.univ : Finset (Fin 4)).biUnion Cf = Finset.univ := by ext w; simp [Cf]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) Cf := fun i _ j _ hij => by
      rw [Function.onFun, Finset.disjoint_left]; intro w h1 h2
      simp only [Cf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hij (h1.symm.trans h2)
    have hc := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 4))) (t := Cf) (fun i hi j hj hij => hdisj hi hj hij)
    rw [hpart, Finset.card_univ, Fin.sum_univ_four] at hc; linarith
  have hsum_nat' : #(Finset.univ.filter (fun w => col w = 0)) + #(Finset.univ.filter (fun w => col w = 1)) +
      #(Finset.univ.filter (fun w => col w = 2)) + #(Finset.univ.filter (fun w => col w = 3)) = Fintype.card V := hsum_nat
  have hsum : c 0 + c 1 + c 2 + c 3 = 1 := by
    dsimp [c]; field_simp [hn_q.ne']
    have : (#(Cf 0) : ℚ) + (#(Cf 1) : ℚ) + (#(Cf 2) : ℚ) + (#(Cf 3) : ℚ) = n := by dsimp only [n]; exact_mod_cast hsum_nat
    linarith
  have he_sum : (G.edgeSet.ncard : ℚ) / n ^ 2 =
      Eij 0 1 + Eij 0 2 + Eij 0 3 + Eij 1 2 + Eij 1 3 + Eij 2 3 := by
    have hnat := four_color_edge_partition G col
    dsimp [Eij]; rw [hnat]; push_cast; ring
  have hp01 := col_pair_cut G hn hH col (by decide : (0 : Fin 4) ≠ 1) (by omega) (by omega)
  have hp02 := col_pair_cut G hn hH col (by decide : (0 : Fin 4) ≠ 2) (by omega) (by omega)
  have hp12 := col_pair_cut G hn hH col (by decide : (1 : Fin 4) ≠ 2) (by omega) (by omega)
  have ht03_1 := col_triple_cut G hn hH col (by decide : (0 : Fin 4) ≠ 3) (by decide : (0 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 1) (by omega) (by omega)
  have ht03_2 := col_triple_cut G hn hH col (by decide : (0 : Fin 4) ≠ 3) (by decide : (0 : Fin 4) ≠ 2) (by decide : (3 : Fin 4) ≠ 2) (by omega) (by omega)
  have ht13_2 := col_triple_cut G hn hH col (by decide : (1 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 2) (by decide : (3 : Fin 4) ≠ 2) (by omega) (by omega)
  have ht13_0 := col_triple_cut G hn hH col (by decide : (1 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0) (by omega) (by omega)
  have ht23_0 := col_triple_cut G hn hH col (by decide : (2 : Fin 4) ≠ 3) (by decide : (2 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0) (by omega) (by omega)
  have ht23_1 := col_triple_cut G hn hH col (by decide : (2 : Fin 4) ≠ 3) (by decide : (2 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 1) (by omega) (by omega)
  have hsym01 : crossEdges G (Cf 1) (Cf 0) = crossEdges G (Cf 0) (Cf 1) := crossEdges_comm G _ _
  have hsym02 : crossEdges G (Cf 2) (Cf 0) = crossEdges G (Cf 0) (Cf 2) := crossEdges_comm G _ _
  have hsym12 : crossEdges G (Cf 2) (Cf 1) = crossEdges G (Cf 1) (Cf 2) := crossEdges_comm G _ _
  have hsym03 : crossEdges G (Cf 3) (Cf 0) = crossEdges G (Cf 0) (Cf 3) := crossEdges_comm G _ _
  have hsym13 : crossEdges G (Cf 3) (Cf 1) = crossEdges G (Cf 1) (Cf 3) := crossEdges_comm G _ _
  have hsym23 : crossEdges G (Cf 3) (Cf 2) = crossEdges G (Cf 2) (Cf 3) := crossEdges_comm G _ _
  dsimp only [Cf] at hsym01 hsym02 hsym12 hsym03 hsym13 hsym23
  dsimp only [Cf, Eij] at hp01 hp02 hp12 ht03_1 ht03_2 ht13_2 ht13_0 ht23_0 ht23_1 he_sum ⊢
  rw [hsym01, hsym03] at ht13_0
  rw [hsym02, hsym03] at ht23_0
  rw [hsym12, hsym13] at ht23_1
  rw [hsym13] at ht03_1
  rw [hsym23] at ht03_2
  rw [hsym23] at ht13_2
  have hc0_half : 0 < 1 / 2 - c 0 := by
    dsimp [c]; rw [sub_pos, div_lt_iff₀ hn_q]
    have : (100 * #(Cf 0) : ℚ) < 34 * n := by dsimp only [Cf, n]; exact_mod_cast hC0_hi
    linarith only [this]
  have hc1_half : 0 < 1 / 2 - c 1 := by
    have : c 1 ≤ c 0 := by dsimp [c]; exact div_le_div_of_nonneg_right (by exact_mod_cast hC10) hn_q.le
    linarith only [hc0_half, this]
  have hc0_nn : 0 ≤ c 0 := div_nonneg (Nat.cast_nonneg _) hn_q.le
  have hc1_nn : 0 ≤ c 1 := div_nonneg (Nat.cast_nonneg _) hn_q.le
  have hc2_nn : 0 ≤ c 2 := div_nonneg (Nat.cast_nonneg _) hn_q.le
  have h12c3_pos : 0 < 1 - 2 * c 3 := by
    dsimp [c]; have : (1000 * #(Cf 3) : ℚ) < 186 * n := by dsimp only [Cf, n]; exact_mod_cast hC3_hi
    rw [sub_pos, mul_div_assoc', div_lt_iff₀ hn_q]; linarith only [this]
  have he_lt : (G.edgeSet.ncard : ℚ) / n ^ 2 < 11335 / 100000 := by
    rw [div_lt_iff₀ hn2_q]
    have : (100000 * G.edgeSet.ncard : ℚ) < 11335 * n ^ 2 := by dsimp only [n]; exact_mod_cast he11335
    linarith only [this]
  have hp01' : (c 0 + c 1) * (1 / 2 - c 1) * ((1 / 2 - c 0) * Eij 0 1) ≥ (c 0 + c 1) * (1 / 2 - c 1) * (c 1 / 50) :=
    mul_le_mul_of_nonneg_left hp01 (mul_nonneg (add_nonneg hc0_nn hc1_nn) hc1_half.le)
  have hp02' : (c 0 + c 2) * (1 / 2 - c 1) * ((1 / 2 - c 0) * Eij 0 2) ≥ (c 0 + c 2) * (1 / 2 - c 1) * (c 2 / 50) :=
    mul_le_mul_of_nonneg_left hp02 (mul_nonneg (add_nonneg hc0_nn hc2_nn) hc1_half.le)
  have hp12' : (c 1 + c 2) * (1 / 2 - c 0) * ((1 / 2 - c 1) * Eij 1 2) ≥ (c 1 + c 2) * (1 / 2 - c 0) * (c 2 / 50) :=
    mul_le_mul_of_nonneg_left hp12 (mul_nonneg (add_nonneg hc1_nn hc2_nn) hc0_half.le)
  have htri_sum :
      (1 - 2 * c 3) * (Eij 0 3 + Eij 1 3 + Eij 2 3) +
      (1 - 2 * c 3 - (c 0 + c 1)) * Eij 0 1 +
      (1 - 2 * c 3 - (c 0 + c 2)) * Eij 0 2 +
      (1 - 2 * c 3 - (c 1 + c 2)) * Eij 1 2 ≥ 2 * (1 - c 3) / 50 := by
    have hadd : (c 1 * Eij 0 3 + (1 / 2 - (c 0 + c 3)) * (Eij 0 1 + Eij 1 3)) +
                (c 2 * Eij 0 3 + (1 / 2 - (c 0 + c 3)) * (Eij 0 2 + Eij 2 3)) +
                (c 2 * Eij 1 3 + (1 / 2 - (c 1 + c 3)) * (Eij 1 2 + Eij 2 3)) +
                (c 0 * Eij 1 3 + (1 / 2 - (c 1 + c 3)) * (Eij 0 1 + Eij 0 3)) +
                (c 0 * Eij 2 3 + (1 / 2 - (c 2 + c 3)) * (Eij 0 2 + Eij 0 3)) +
                (c 1 * Eij 2 3 + (1 / 2 - (c 2 + c 3)) * (Eij 1 2 + Eij 1 3)) ≥
                c 1 / 50 + c 2 / 50 + c 2 / 50 + c 0 / 50 + c 0 / 50 + c 1 / 50 := by
      have hdiv : ∀ a b : ℚ, (a + b) / n ^ 2 = a / n ^ 2 + b / n ^ 2 := fun a b => add_div a b _
      rw [hdiv] at ht03_1 ht03_2 ht13_2 ht13_0 ht23_0 ht23_1
      dsimp only [Eij]
      linarith only [ht03_1, ht03_2, ht13_2, ht13_0, ht23_0, ht23_1]
    have hL : (1 - 2 * c 3) * (Eij 0 3 + Eij 1 3 + Eij 2 3) +
        (1 - 2 * c 3 - (c 0 + c 1)) * Eij 0 1 +
        (1 - 2 * c 3 - (c 0 + c 2)) * Eij 0 2 +
        (1 - 2 * c 3 - (c 1 + c 2)) * Eij 1 2 =
        (c 1 * Eij 0 3 + (1 / 2 - (c 0 + c 3)) * (Eij 0 1 + Eij 1 3)) +
        (c 2 * Eij 0 3 + (1 / 2 - (c 0 + c 3)) * (Eij 0 2 + Eij 2 3)) +
        (c 2 * Eij 1 3 + (1 / 2 - (c 1 + c 3)) * (Eij 1 2 + Eij 2 3)) +
        (c 0 * Eij 1 3 + (1 / 2 - (c 1 + c 3)) * (Eij 0 1 + Eij 0 3)) +
        (c 0 * Eij 2 3 + (1 / 2 - (c 2 + c 3)) * (Eij 0 2 + Eij 0 3)) +
        (c 1 * Eij 2 3 + (1 / 2 - (c 2 + c 3)) * (Eij 1 2 + Eij 1 3)) := by ring
    have hR : c 1 / 50 + c 2 / 50 + c 2 / 50 + c 0 / 50 + c 0 / 50 + c 1 / 50 = 2 * (1 - c 3) / 50 := by
      linarith only [hsum]
    linarith only [hadd, hL, hR]
  have htri' : (1 / 2 - c 0) * (1 / 2 - c 1) * ((1 - 2 * c 3) * (Eij 0 3 + Eij 1 3 + Eij 2 3) +
      (1 - 2 * c 3 - (c 0 + c 1)) * Eij 0 1 +
      (1 - 2 * c 3 - (c 0 + c 2)) * Eij 0 2 +
      (1 - 2 * c 3 - (c 1 + c 2)) * Eij 1 2) ≥
      (1 / 2 - c 0) * (1 / 2 - c 1) * (2 * (1 - c 3) / 50) :=
    mul_le_mul_of_nonneg_left htri_sum (mul_nonneg hc0_half.le hc1_half.le)
  have hcomb : (1 - 2 * c 3) * (1 / 2 - c 0) * (1 / 2 - c 1) * ((G.edgeSet.ncard : ℚ) / n ^ 2) ≥
      (2 * (1 - c 3) * (1 / 2 - c 0) * (1 / 2 - c 1) +
       (c 0 + c 1) * c 1 * (1 / 2 - c 1) +
       (c 0 + c 2) * c 2 * (1 / 2 - c 1) +
       (c 1 + c 2) * c 2 * (1 / 2 - c 0)) / 50 := by
    rw [he_sum]
    have hring : (1 - 2 * c 3) * (1 / 2 - c 0) * (1 / 2 - c 1) *
        (Eij 0 1 + Eij 0 2 + Eij 0 3 + Eij 1 2 + Eij 1 3 + Eij 2 3) =
        (1 / 2 - c 0) * (1 / 2 - c 1) * ((1 - 2 * c 3) * (Eij 0 3 + Eij 1 3 + Eij 2 3) +
          (1 - 2 * c 3 - (c 0 + c 1)) * Eij 0 1 +
          (1 - 2 * c 3 - (c 0 + c 2)) * Eij 0 2 +
          (1 - 2 * c 3 - (c 1 + c 2)) * Eij 1 2) +
        (c 0 + c 1) * (1 / 2 - c 1) * ((1 / 2 - c 0) * Eij 0 1) +
        (c 0 + c 2) * (1 / 2 - c 1) * ((1 / 2 - c 0) * Eij 0 2) +
        (c 1 + c 2) * (1 / 2 - c 0) * ((1 / 2 - c 1) * Eij 1 2) := by ring
    linarith only [hring, hp01', hp02', hp12', htri']
  have hupper : (1 - 2 * c 3) * (1 / 2 - c 0) * (1 / 2 - c 1) * ((G.edgeSet.ncard : ℚ) / n ^ 2) <
      (1 - 2 * c 3) * (1 / 2 - c 0) * (1 / 2 - c 1) * (11335 / 100000) :=
    mul_lt_mul_of_pos_left he_lt (mul_pos (mul_pos h12c3_pos hc0_half) hc1_half)
  linarith only [hcomb, hupper]

set_option maxHeartbeats 1600000 in
private lemma tighten_color_classes_v2 {c0 c1 c2 c3 : ℚ}
    (hc32 : c3 ≤ c2) (hc21 : c2 ≤ c1) (hc10 : c1 ≤ c0)
    (hsum : c0 + c1 + c2 + c3 = 1)
    (hc3_lo : (78 : ℚ) / 1000 < c3) (hc3_hi : c3 < 186 / 1000)
    (hc2_lo : (23 : ℚ) / 100 < c2) (hc0_hi : c0 < 34 / 100)
    (hD : 400 * (2 * (1 - c3) * (1 / 2 - c0) * (1 / 2 - c1) +
      (c0 + c1) * c1 * (1 / 2 - c1) + (c0 + c2) * c2 * (1 / 2 - c1) +
      (c1 + c2) * c2 * (1 / 2 - c0)) -
      2267 * (1 - 2 * c3) * (1 / 2 - c0) * (1 / 2 - c1) < 0) :
    c0 < 313 / 1000 ∧ (252 : ℚ) / 1000 < c2 ∧
    3 * c0 + c3 < 1067 / 1000 ∧ (911 : ℚ) / 1000 < 3 * c2 + c3 := by
  have hc3_eq : c3 = 1 - c0 - c1 - c2 := by linarith
  have h01 : 0 ≤ c0 - c1 := by linarith
  have h12 : 0 ≤ c1 - c2 := by linarith
  have h3lo : 0 ≤ c3 - 78 / 1000 := by linarith
  have h3hi : 0 ≤ 186 / 1000 - c3 := by linarith
  have h2lo : 0 ≤ c2 - 23 / 100 := by linarith
  have h0hi : 0 ≤ 34 / 100 - c0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hle; push Not at hle
    have hx : 0 ≤ c0 - 313 / 1000 := by linarith
    have hid : 400 * (2 * (1 - c3) * (1 / 2 - c0) * (1 / 2 - c1) +
        (c0 + c1) * c1 * (1 / 2 - c1) + (c0 + c2) * c2 * (1 / 2 - c1) +
        (c1 + c2) * c2 * (1 / 2 - c0)) -
        2267 * (1 - 2 * c3) * (1 / 2 - c0) * (1 / 2 - c1) =
        (22115983/1000000000 : ℚ) + (43414190146361782217/2062807010586630000 : ℚ) * ((c0 - c1) * (c1 - c2)) + (8726102220282792047/343801168431105000 : ℚ) * ((c0 - c1) * (c0 - 313/1000)) + (4150513487975269/8929900478730 : ℚ) * ((c0 - c1) * (c1 - c2) * (c2 - 23/100)) + (89681416466643497/125018606702220 : ℚ) * ((c1 - c2) * (c3 - 78/1000) * (c3 - 78/1000)) + (1487704746689400369/229200778954070 : ℚ) * ((c1 - c2) * (186/1000 - c3) * (c0 - 313/1000)) + (51594500862376433/458401557908140 : ℚ) * ((c1 - c2) * (c2 - 23/100) * (c2 - 23/100)) + (813875028093806717/229200778954070 : ℚ) * ((c1 - c2) * (c2 - 23/100) * (34/100 - c0)) + (388648862258204055457/24753684127039560 : ℚ) * ((c3 - 78/1000) * (c2 - 23/100) * (c0 - 313/1000)) + (206867/5929 : ℚ) * ((186/1000 - c3) * (186/1000 - c3) * (186/1000 - c3)) + (154452861295996850317/24753684127039560 : ℚ) * ((186/1000 - c3) * (c2 - 23/100) * (c0 - 313/1000)) + (132399972067372845043/2062807010586630000 : ℚ) * (((-2)*(c0 - 313/1000) + (-1)*(c2 - 289/1000))^2) + (28455970729693891849/412561402117326000 : ℚ) * (((-1)*(c0 - 313/1000) + (-1)*(c1 - 289/1000) + (-1)*(c2 - 289/1000))^2) + (268808889845017745/137520467372442 : ℚ) * ((c0 - c1) * ((-1)*(c0 - 313/1000) + (1)*(c2 - 289/1000))^2) + (1584559313540598127/1375204673724420 : ℚ) * ((c3 - 78/1000) * ((-1)*(c0 - 313/1000) + (1)*(c1 - 289/1000))^2) + (546648610401228053/687602336862210 : ℚ) * ((c2 - 23/100) * ((-1)*(c0 - 313/1000) + (-1)*(c1 - 289/1000) + (-1)*(c2 - 289/1000))^2) + (2113074818689436237/343801168431105 : ℚ) * ((34/100 - c0) * ((-2)*(c0 - 313/1000) + (-1)*(c1 - 289/1000))^2) + (9860521391115419587/1375204673724420 : ℚ) * ((34/100 - c0) * ((-1)*(c0 - 313/1000) + (1)*(c1 - 289/1000))^2) + (112781271219382643/16371484211005 : ℚ) * ((c0 - 313/1000) * ((-2)*(c0 - 313/1000) + (-1)*(c2 - 289/1000))^2) + (165132139735946441/49114452633015 : ℚ) * ((c0 - 313/1000) * ((-1)*(c0 - 313/1000) + (1)*(c2 - 289/1000))^2) := by
      rw [hc3_eq]; ring
    have hpos : 0 < (22115983/1000000000 : ℚ) + (43414190146361782217/2062807010586630000 : ℚ) * ((c0 - c1) * (c1 - c2)) + (8726102220282792047/343801168431105000 : ℚ) * ((c0 - c1) * (c0 - 313/1000)) + (4150513487975269/8929900478730 : ℚ) * ((c0 - c1) * (c1 - c2) * (c2 - 23/100)) + (89681416466643497/125018606702220 : ℚ) * ((c1 - c2) * (c3 - 78/1000) * (c3 - 78/1000)) + (1487704746689400369/229200778954070 : ℚ) * ((c1 - c2) * (186/1000 - c3) * (c0 - 313/1000)) + (51594500862376433/458401557908140 : ℚ) * ((c1 - c2) * (c2 - 23/100) * (c2 - 23/100)) + (813875028093806717/229200778954070 : ℚ) * ((c1 - c2) * (c2 - 23/100) * (34/100 - c0)) + (388648862258204055457/24753684127039560 : ℚ) * ((c3 - 78/1000) * (c2 - 23/100) * (c0 - 313/1000)) + (206867/5929 : ℚ) * ((186/1000 - c3) * (186/1000 - c3) * (186/1000 - c3)) + (154452861295996850317/24753684127039560 : ℚ) * ((186/1000 - c3) * (c2 - 23/100) * (c0 - 313/1000)) + (132399972067372845043/2062807010586630000 : ℚ) * (((-2)*(c0 - 313/1000) + (-1)*(c2 - 289/1000))^2) + (28455970729693891849/412561402117326000 : ℚ) * (((-1)*(c0 - 313/1000) + (-1)*(c1 - 289/1000) + (-1)*(c2 - 289/1000))^2) + (268808889845017745/137520467372442 : ℚ) * ((c0 - c1) * ((-1)*(c0 - 313/1000) + (1)*(c2 - 289/1000))^2) + (1584559313540598127/1375204673724420 : ℚ) * ((c3 - 78/1000) * ((-1)*(c0 - 313/1000) + (1)*(c1 - 289/1000))^2) + (546648610401228053/687602336862210 : ℚ) * ((c2 - 23/100) * ((-1)*(c0 - 313/1000) + (-1)*(c1 - 289/1000) + (-1)*(c2 - 289/1000))^2) + (2113074818689436237/343801168431105 : ℚ) * ((34/100 - c0) * ((-2)*(c0 - 313/1000) + (-1)*(c1 - 289/1000))^2) + (9860521391115419587/1375204673724420 : ℚ) * ((34/100 - c0) * ((-1)*(c0 - 313/1000) + (1)*(c1 - 289/1000))^2) + (112781271219382643/16371484211005 : ℚ) * ((c0 - 313/1000) * ((-2)*(c0 - 313/1000) + (-1)*(c2 - 289/1000))^2) + (165132139735946441/49114452633015 : ℚ) * ((c0 - 313/1000) * ((-1)*(c0 - 313/1000) + (1)*(c2 - 289/1000))^2) := by positivity
    linarith
  · by_contra hle; push Not at hle
    have hx : 0 ≤ 252 / 1000 - c2 := by linarith
    have hid : 400 * (2 * (1 - c3) * (1 / 2 - c0) * (1 / 2 - c1) +
        (c0 + c1) * c1 * (1 / 2 - c1) + (c0 + c2) * c2 * (1 / 2 - c1) +
        (c1 + c2) * c2 * (1 / 2 - c0)) -
        2267 * (1 - 2 * c3) * (1 / 2 - c0) * (1 / 2 - c1) =
        (1047233/62500000 : ℚ) + (338388127/211250000 : ℚ) * ((c0 - c1)) + (11881001983/1267500000 : ℚ) * ((252/1000 - c2)) + (263970839/1267500 : ℚ) * ((c0 - c1) * (c1 - c2)) + (60712399/2535000 : ℚ) * ((c2 - 23/100) * (252/1000 - c2)) + (79555353/211250 : ℚ) * ((34/100 - c0) * (252/1000 - c2)) + (23178/169 : ℚ) * ((186/1000 - c3) * (186/1000 - c3) * (186/1000 - c3)) + (1264467571/12675000 : ℚ) * (((-2)*(c0 - 294/1000) + (1)*(c1 - 294/1000))^2) + (182038183/3168750 : ℚ) * (((-1)*(c0 - 294/1000) + (-2)*(c1 - 294/1000))^2) + (124945853/845000 : ℚ) * (((-1)*(c0 - 294/1000) + (-1)*(c1 - 294/1000) + (-1)*(c2 - 252/1000))^2) + (404648/2535 : ℚ) * ((c0 - c1) * ((-1)*(c0 - 294/1000) + (1)*(c1 - 294/1000) + (-1)*(c2 - 252/1000))^2) + (373258/2535 : ℚ) * ((c0 - c1) * ((-1)*(c1 - 294/1000) + (1)*(c2 - 252/1000))^2) + (290692/2535 : ℚ) * ((c1 - c2) * ((-1)*(c0 - 294/1000) + (2)*(c1 - 294/1000))^2) + (1575598/7605 : ℚ) * ((c3 - 78/1000) * ((-2)*(c0 - 294/1000) + (-1)*(c2 - 252/1000))^2) + (24493307/50700 : ℚ) * ((c3 - 78/1000) * ((-1)*(c0 - 294/1000) + (-2)*(c1 - 294/1000))^2) + (398846/7605 : ℚ) * ((c3 - 78/1000) * ((-1)*(c0 - 294/1000) + (1)*(c2 - 252/1000))^2) + (9039716/38025 : ℚ) * ((186/1000 - c3) * ((-2)*(c0 - 294/1000) + (1)*(c1 - 294/1000))^2) + (1529689/6084 : ℚ) * ((186/1000 - c3) * ((-1)*(c0 - 294/1000) + (2)*(c1 - 294/1000))^2) + (310478/2535 : ℚ) * ((c2 - 23/100) * ((-1)*(c1 - 294/1000) + (1)*(c2 - 252/1000))^2) + (113956/845 : ℚ) * ((34/100 - c0) * ((-1)*(c0 - 294/1000) + (1)*(c1 - 294/1000) + (1)*(c2 - 252/1000))^2) := by
      rw [hc3_eq]; ring
    have hpos : 0 < (1047233/62500000 : ℚ) + (338388127/211250000 : ℚ) * ((c0 - c1)) + (11881001983/1267500000 : ℚ) * ((252/1000 - c2)) + (263970839/1267500 : ℚ) * ((c0 - c1) * (c1 - c2)) + (60712399/2535000 : ℚ) * ((c2 - 23/100) * (252/1000 - c2)) + (79555353/211250 : ℚ) * ((34/100 - c0) * (252/1000 - c2)) + (23178/169 : ℚ) * ((186/1000 - c3) * (186/1000 - c3) * (186/1000 - c3)) + (1264467571/12675000 : ℚ) * (((-2)*(c0 - 294/1000) + (1)*(c1 - 294/1000))^2) + (182038183/3168750 : ℚ) * (((-1)*(c0 - 294/1000) + (-2)*(c1 - 294/1000))^2) + (124945853/845000 : ℚ) * (((-1)*(c0 - 294/1000) + (-1)*(c1 - 294/1000) + (-1)*(c2 - 252/1000))^2) + (404648/2535 : ℚ) * ((c0 - c1) * ((-1)*(c0 - 294/1000) + (1)*(c1 - 294/1000) + (-1)*(c2 - 252/1000))^2) + (373258/2535 : ℚ) * ((c0 - c1) * ((-1)*(c1 - 294/1000) + (1)*(c2 - 252/1000))^2) + (290692/2535 : ℚ) * ((c1 - c2) * ((-1)*(c0 - 294/1000) + (2)*(c1 - 294/1000))^2) + (1575598/7605 : ℚ) * ((c3 - 78/1000) * ((-2)*(c0 - 294/1000) + (-1)*(c2 - 252/1000))^2) + (24493307/50700 : ℚ) * ((c3 - 78/1000) * ((-1)*(c0 - 294/1000) + (-2)*(c1 - 294/1000))^2) + (398846/7605 : ℚ) * ((c3 - 78/1000) * ((-1)*(c0 - 294/1000) + (1)*(c2 - 252/1000))^2) + (9039716/38025 : ℚ) * ((186/1000 - c3) * ((-2)*(c0 - 294/1000) + (1)*(c1 - 294/1000))^2) + (1529689/6084 : ℚ) * ((186/1000 - c3) * ((-1)*(c0 - 294/1000) + (2)*(c1 - 294/1000))^2) + (310478/2535 : ℚ) * ((c2 - 23/100) * ((-1)*(c1 - 294/1000) + (1)*(c2 - 252/1000))^2) + (113956/845 : ℚ) * ((34/100 - c0) * ((-1)*(c0 - 294/1000) + (1)*(c1 - 294/1000) + (1)*(c2 - 252/1000))^2) := by positivity
    linarith
  · by_contra hle; push Not at hle
    have hx : 0 ≤ 3 * c0 + c3 - 1067 / 1000 := by linarith
    have hid : 400 * (2 * (1 - c3) * (1 / 2 - c0) * (1 / 2 - c1) +
        (c0 + c1) * c1 * (1 / 2 - c1) + (c0 + c2) * c2 * (1 / 2 - c1) +
        (c1 + c2) * c2 * (1 / 2 - c0)) -
        2267 * (1 - 2 * c3) * (1 / 2 - c0) * (1 / 2 - c1) =
        (482242446222143643/23782781711125000000 : ℚ) + (8847433655416456/71348345133375 : ℚ) * ((c3 - 78/1000) * (3*c0 + c3 - 1067/1000)) + (4205271811274038/71348345133375 : ℚ) * ((c2 - 23/100) * (3*c0 + c3 - 1067/1000)) + (4918142694616817/23782781711125 : ℚ) * ((34/100 - c0) * (3*c0 + c3 - 1067/1000)) + (474208542827642/570786761067 : ℚ) * ((c0 - c1) * (c1 - c2) * (3*c0 + c3 - 1067/1000)) + (440712846705956/190262253689 : ℚ) * ((c1 - c2) * (c2 - 23/100) * (c2 - 23/100)) + (20531281412306/570786761067 : ℚ) * ((c3 - 78/1000) * (c2 - 23/100) * (3*c0 + c3 - 1067/1000)) + (680174819495260/570786761067 : ℚ) * ((c2 - 23/100) * (3*c0 + c3 - 1067/1000) * (3*c0 + c3 - 1067/1000)) + (122442894498148/570786761067 : ℚ) * ((3*c0 + c3 - 1067/1000) * (3*c0 + c3 - 1067/1000) * (3*c0 + c3 - 1067/1000)) + (5944965458267759/47565563422250 : ℚ) * (((-2)*(c0 - 307/1000) + (-1)*(c1 - 274/1000))^2) + (3684492385845017/28539338053350 : ℚ) * (((-2)*(c0 - 307/1000) + (-1)*(c2 - 274/1000))^2) + (1390905974264133/95131126844500 : ℚ) * (((-2)*(c0 - 307/1000))^2) + (3116046901225627/142696690266750 : ℚ) * (((-1)*(c0 - 307/1000) + (-1)*(c1 - 274/1000) + (-1)*(c2 - 274/1000))^2) + (38392241207012/190262253689 : ℚ) * ((c1 - c2) * ((-1)*(c0 - 307/1000) + (1)*(c1 - 274/1000))^2) + (664204893219805/1522098029512 : ℚ) * ((c3 - 78/1000) * ((-2)*(c0 - 307/1000))^2) + (79169479716499/380524507378 : ℚ) * ((c3 - 78/1000) * ((-1)*(c0 - 307/1000) + (-2)*(c1 - 274/1000))^2) + (88939650374402/570786761067 : ℚ) * ((c3 - 78/1000) * ((-2)*(c1 - 274/1000) + (-1)*(c2 - 274/1000))^2) + (135518403419272/570786761067 : ℚ) * ((186/1000 - c3) * ((-1)*(c0 - 307/1000) + (1)*(c1 - 274/1000))^2) + (45440062106881/380524507378 : ℚ) * ((c2 - 23/100) * ((-1)*(c0 - 307/1000) + (-1)*(c1 - 274/1000) + (1)*(c2 - 274/1000))^2) + (509769927281687/380524507378 : ℚ) * ((c2 - 23/100) * ((-1)*(c0 - 307/1000) + (1)*(c1 - 274/1000) + (-1)*(c2 - 274/1000))^2) := by
      rw [hc3_eq]; ring
    have hpos : 0 < (482242446222143643/23782781711125000000 : ℚ) + (8847433655416456/71348345133375 : ℚ) * ((c3 - 78/1000) * (3*c0 + c3 - 1067/1000)) + (4205271811274038/71348345133375 : ℚ) * ((c2 - 23/100) * (3*c0 + c3 - 1067/1000)) + (4918142694616817/23782781711125 : ℚ) * ((34/100 - c0) * (3*c0 + c3 - 1067/1000)) + (474208542827642/570786761067 : ℚ) * ((c0 - c1) * (c1 - c2) * (3*c0 + c3 - 1067/1000)) + (440712846705956/190262253689 : ℚ) * ((c1 - c2) * (c2 - 23/100) * (c2 - 23/100)) + (20531281412306/570786761067 : ℚ) * ((c3 - 78/1000) * (c2 - 23/100) * (3*c0 + c3 - 1067/1000)) + (680174819495260/570786761067 : ℚ) * ((c2 - 23/100) * (3*c0 + c3 - 1067/1000) * (3*c0 + c3 - 1067/1000)) + (122442894498148/570786761067 : ℚ) * ((3*c0 + c3 - 1067/1000) * (3*c0 + c3 - 1067/1000) * (3*c0 + c3 - 1067/1000)) + (5944965458267759/47565563422250 : ℚ) * (((-2)*(c0 - 307/1000) + (-1)*(c1 - 274/1000))^2) + (3684492385845017/28539338053350 : ℚ) * (((-2)*(c0 - 307/1000) + (-1)*(c2 - 274/1000))^2) + (1390905974264133/95131126844500 : ℚ) * (((-2)*(c0 - 307/1000))^2) + (3116046901225627/142696690266750 : ℚ) * (((-1)*(c0 - 307/1000) + (-1)*(c1 - 274/1000) + (-1)*(c2 - 274/1000))^2) + (38392241207012/190262253689 : ℚ) * ((c1 - c2) * ((-1)*(c0 - 307/1000) + (1)*(c1 - 274/1000))^2) + (664204893219805/1522098029512 : ℚ) * ((c3 - 78/1000) * ((-2)*(c0 - 307/1000))^2) + (79169479716499/380524507378 : ℚ) * ((c3 - 78/1000) * ((-1)*(c0 - 307/1000) + (-2)*(c1 - 274/1000))^2) + (88939650374402/570786761067 : ℚ) * ((c3 - 78/1000) * ((-2)*(c1 - 274/1000) + (-1)*(c2 - 274/1000))^2) + (135518403419272/570786761067 : ℚ) * ((186/1000 - c3) * ((-1)*(c0 - 307/1000) + (1)*(c1 - 274/1000))^2) + (45440062106881/380524507378 : ℚ) * ((c2 - 23/100) * ((-1)*(c0 - 307/1000) + (-1)*(c1 - 274/1000) + (1)*(c2 - 274/1000))^2) + (509769927281687/380524507378 : ℚ) * ((c2 - 23/100) * ((-1)*(c0 - 307/1000) + (1)*(c1 - 274/1000) + (-1)*(c2 - 274/1000))^2) := by positivity
    linarith
  · by_contra hle; push Not at hle
    have hx : 0 ≤ 911 / 1000 - (3 * c2 + c3) := by linarith
    have hid : 400 * (2 * (1 - c3) * (1 / 2 - c0) * (1 / 2 - c1) +
        (c0 + c1) * c1 * (1 / 2 - c1) + (c0 + c2) * c2 * (1 / 2 - c1) +
        (c1 + c2) * c2 * (1 / 2 - c0)) -
        2267 * (1 - 2 * c3) * (1 / 2 - c0) * (1 / 2 - c1) =
        (3193328631131/323586000000000 : ℚ) + (1872697901827/161793000000 : ℚ) * ((c0 - c1)) + (189573459449/161793000000 : ℚ) * ((911/1000 - (3*c2 + c3))) + (599277311/161793000 : ℚ) * ((c0 - c1) * (c1 - c2)) + (2722709111/161793000 : ℚ) * ((c0 - c1) * (911/1000 - (3*c2 + c3))) + (4134754517/26965500 : ℚ) * ((186/1000 - c3) * (911/1000 - (3*c2 + c3))) + (3273711851/323586000 : ℚ) * ((911/1000 - (3*c2 + c3)) * (911/1000 - (3*c2 + c3))) + (38287008/17977 : ℚ) * ((186/1000 - c3) * (c2 - 23/100) * (911/1000 - (3*c2 + c3))) + (28546910/17977 : ℚ) * ((c2 - 23/100) * (c2 - 23/100) * (911/1000 - (3*c2 + c3))) + (37240538/808965 : ℚ) * (((-1)*(c0 - 299/1000) + (-1)*(c1 - 299/1000) + (-1)*(c2 - 255/1000))^2) + (3884520209/64717200 : ℚ) * (((-1)*(c0 - 299/1000) + (-2)*(c2 - 255/1000))^2) + (4433199773/64717200 : ℚ) * (((-1)*(c1 - 299/1000) + (-2)*(c2 - 255/1000))^2) + (40950045/17977 : ℚ) * ((c0 - c1) * ((-1)*(c0 - 299/1000) + (-1)*(c2 - 255/1000))^2) + (9100010/17977 : ℚ) * ((c1 - c2) * ((-2)*(c0 - 299/1000) + (1)*(c1 - 299/1000))^2) + (59706913/71908 : ℚ) * ((c3 - 78/1000) * ((-2)*(c0 - 299/1000) + (-1)*(c2 - 255/1000))^2) + (23131927/71908 : ℚ) * ((c3 - 78/1000) * ((-2)*(c1 - 299/1000) + (-1)*(c2 - 255/1000))^2) + (30904614/17977 : ℚ) * ((c2 - 23/100) * ((-1)*(c0 - 299/1000) + (-2)*(c2 - 255/1000))^2) + (36497490/17977 : ℚ) * ((c2 - 23/100) * ((-1)*(c0 - 299/1000) + (1)*(c1 - 299/1000) + (1)*(c2 - 255/1000))^2) + (3971917/17977 : ℚ) * ((911/1000 - (3*c2 + c3)) * ((-2)*(c0 - 299/1000) + (1)*(c1 - 299/1000))^2) + (2869200/17977 : ℚ) * ((911/1000 - (3*c2 + c3)) * ((-1)*(c0 - 299/1000) + (1)*(c1 - 299/1000) + (-1)*(c2 - 255/1000))^2) := by
      rw [hc3_eq]; ring
    have hpos : 0 < (3193328631131/323586000000000 : ℚ) + (1872697901827/161793000000 : ℚ) * ((c0 - c1)) + (189573459449/161793000000 : ℚ) * ((911/1000 - (3*c2 + c3))) + (599277311/161793000 : ℚ) * ((c0 - c1) * (c1 - c2)) + (2722709111/161793000 : ℚ) * ((c0 - c1) * (911/1000 - (3*c2 + c3))) + (4134754517/26965500 : ℚ) * ((186/1000 - c3) * (911/1000 - (3*c2 + c3))) + (3273711851/323586000 : ℚ) * ((911/1000 - (3*c2 + c3)) * (911/1000 - (3*c2 + c3))) + (38287008/17977 : ℚ) * ((186/1000 - c3) * (c2 - 23/100) * (911/1000 - (3*c2 + c3))) + (28546910/17977 : ℚ) * ((c2 - 23/100) * (c2 - 23/100) * (911/1000 - (3*c2 + c3))) + (37240538/808965 : ℚ) * (((-1)*(c0 - 299/1000) + (-1)*(c1 - 299/1000) + (-1)*(c2 - 255/1000))^2) + (3884520209/64717200 : ℚ) * (((-1)*(c0 - 299/1000) + (-2)*(c2 - 255/1000))^2) + (4433199773/64717200 : ℚ) * (((-1)*(c1 - 299/1000) + (-2)*(c2 - 255/1000))^2) + (40950045/17977 : ℚ) * ((c0 - c1) * ((-1)*(c0 - 299/1000) + (-1)*(c2 - 255/1000))^2) + (9100010/17977 : ℚ) * ((c1 - c2) * ((-2)*(c0 - 299/1000) + (1)*(c1 - 299/1000))^2) + (59706913/71908 : ℚ) * ((c3 - 78/1000) * ((-2)*(c0 - 299/1000) + (-1)*(c2 - 255/1000))^2) + (23131927/71908 : ℚ) * ((c3 - 78/1000) * ((-2)*(c1 - 299/1000) + (-1)*(c2 - 255/1000))^2) + (30904614/17977 : ℚ) * ((c2 - 23/100) * ((-1)*(c0 - 299/1000) + (-2)*(c2 - 255/1000))^2) + (36497490/17977 : ℚ) * ((c2 - 23/100) * ((-1)*(c0 - 299/1000) + (1)*(c1 - 299/1000) + (1)*(c2 - 255/1000))^2) + (3971917/17977 : ℚ) * ((911/1000 - (3*c2 + c3)) * ((-2)*(c0 - 299/1000) + (1)*(c1 - 299/1000))^2) + (2869200/17977 : ℚ) * ((911/1000 - (3*c2 + c3)) * ((-1)*(c0 - 299/1000) + (1)*(c1 - 299/1000) + (-1)*(c2 - 255/1000))^2) := by positivity
    linarith


private lemma perm_big_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring (Fin 4)) (u : V) (hu3 : col u ≠ 3)
    (hC3_lo : 78 * Fintype.card V ≤ 1000 * ({w : V | col w = 3} : Set V).ncard)
    (hC3_hi : 1000 * ({w : V | col w = 3} : Set V).ncard ≤ 186 * Fintype.card V)
    (hCbig : ∀ k : Fin 4, k ≠ 3 →
      252 * Fintype.card V ≤ 1000 * ({w : V | col w = k} : Set V).ncard ∧
      1000 * ({w : V | col w = k} : Set V).ncard ≤ 313 * Fintype.card V ∧
      911 * Fintype.card V ≤ 1000 * (3 * ({w : V | col w = k} : Set V).ncard + ({w : V | col w = 3} : Set V).ncard) ∧
      1000 * (3 * ({w : V | col w = k} : Set V).ncard + ({w : V | col w = 3} : Set V).ncard) ≤ 1067 * Fintype.card V) :
    ∃ col' : G.Coloring (Fin 4),
      col' u = 0 ∧
      78 * Fintype.card V ≤ 1000 * ({w : V | col' w = 3} : Set V).ncard ∧
      1000 * ({w : V | col' w = 3} : Set V).ncard ≤ 186 * Fintype.card V ∧
      (∀ k : Fin 4, k ≠ 3 →
        252 * Fintype.card V ≤ 1000 * ({w : V | col' w = k} : Set V).ncard ∧
        1000 * ({w : V | col' w = k} : Set V).ncard ≤ 313 * Fintype.card V ∧
        911 * Fintype.card V ≤ 1000 * (3 * ({w : V | col' w = k} : Set V).ncard + ({w : V | col' w = 3} : Set V).ncard) ∧
        1000 * (3 * ({w : V | col' w = k} : Set V).ncard + ({w : V | col' w = 3} : Set V).ncard) ≤ 1067 * Fintype.card V) ∧
      ({w : V | col' w = 2 ∧ G.Adj u w} : Set V).ncard ≤ ({w : V | col' w = 1 ∧ G.Adj u w} : Set V).ncard := by
  have hex_perm : ∃ σ : Equiv.Perm (Fin 4), σ (col u) = 0 ∧ σ 3 = 3 ∧
      ({w : V | σ (col w) = 2 ∧ G.Adj u w} : Set V).ncard ≤ ({w : V | σ (col w) = 1 ∧ G.Adj u w} : Set V).ncard := by
    let p0 : Equiv.Perm (Fin 4) := Equiv.swap (col u) 0
    have hp0_u : p0 (col u) = 0 := Equiv.swap_apply_left _ _
    have hp0_3 : p0 3 = 3 := Equiv.swap_apply_of_ne_of_ne hu3.symm (by decide)
    by_cases hle : ({w : V | p0 (col w) = 2 ∧ G.Adj u w} : Set V).ncard ≤ ({w : V | p0 (col w) = 1 ∧ G.Adj u w} : Set V).ncard
    · exact ⟨p0, hp0_u, hp0_3, hle⟩
    · let p1 : Equiv.Perm (Fin 4) := p0.trans (Equiv.swap 1 2)
      refine ⟨p1, ?_, ?_, ?_⟩
      · dsimp [p1]; rw [hp0_u]; decide
      · dsimp [p1]; rw [hp0_3]; decide
      · have h1 : ({w : V | p1 (col w) = 1 ∧ G.Adj u w} : Set V) = {w : V | p0 (col w) = 2 ∧ G.Adj u w} := by
          ext w; simp only [p1, Equiv.trans_apply, Set.mem_setOf_eq]
          constructor <;> rintro ⟨h, ha⟩ <;> refine ⟨?_, ha⟩
          · exact (Equiv.swap 1 2).injective (by rw [h]; decide)
          · rw [h]; decide
        have h2 : ({w : V | p1 (col w) = 2 ∧ G.Adj u w} : Set V) = {w : V | p0 (col w) = 1 ∧ G.Adj u w} := by
          ext w; simp only [p1, Equiv.trans_apply, Set.mem_setOf_eq]
          constructor <;> rintro ⟨h, ha⟩ <;> refine ⟨?_, ha⟩
          · exact (Equiv.swap 1 2).injective (by rw [h]; decide)
          · rw [h]; decide
        rw [h1, h2]; omega
  obtain ⟨σ, hσu, hσ3, hσsym⟩ := hex_perm
  let col' : G.Coloring (Fin 4) :=
    SimpleGraph.Coloring.mk (fun w => σ (col w)) (fun hxy h => col.valid hxy (σ.injective h))
  have hCs_eq : ∀ k : Fin 4, ({w : V | col' w = k} : Set V) = {w : V | col w = σ.symm k} := by
    intro k; ext w; change σ (col w) = k ↔ col w = σ.symm k; exact Equiv.apply_eq_iff_eq_symm_apply σ
  have hσ3_symm : σ.symm 3 = 3 := (Equiv.symm_apply_eq σ).mpr hσ3.symm
  refine ⟨col', hσu, ?_, ?_, ?_, hσsym⟩
  · rw [hCs_eq 3, hσ3_symm]; exact hC3_lo
  · rw [hCs_eq 3, hσ3_symm]; exact hC3_hi
  · intro k hk
    rw [hCs_eq k, hCs_eq 3, hσ3_symm]
    exact hCbig (σ.symm k) (fun h => hk (by simpa [hσ3] using congrArg σ h))

private lemma perm_small_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring (Fin 4)) (u : V) (hu3 : col u = 3)
    (hC3_lo : 78 * Fintype.card V ≤ 1000 * ({w : V | col w = 3} : Set V).ncard)
    (hC3_hi : 1000 * ({w : V | col w = 3} : Set V).ncard ≤ 186 * Fintype.card V)
    (hCbig : ∀ k : Fin 4, k ≠ 3 →
      252 * Fintype.card V ≤ 1000 * ({w : V | col w = k} : Set V).ncard ∧
      1000 * ({w : V | col w = k} : Set V).ncard ≤ 313 * Fintype.card V ∧
      911 * Fintype.card V ≤ 1000 * (3 * ({w : V | col w = k} : Set V).ncard + ({w : V | col w = 3} : Set V).ncard) ∧
      1000 * (3 * ({w : V | col w = k} : Set V).ncard + ({w : V | col w = 3} : Set V).ncard) ≤ 1067 * Fintype.card V) :
    ∃ col' : G.Coloring (Fin 4),
      col' u = 3 ∧
      78 * Fintype.card V ≤ 1000 * ({w : V | col' w = 3} : Set V).ncard ∧
      1000 * ({w : V | col' w = 3} : Set V).ncard ≤ 186 * Fintype.card V ∧
      (∀ k : Fin 4, k ≠ 3 →
        252 * Fintype.card V ≤ 1000 * ({w : V | col' w = k} : Set V).ncard ∧
        1000 * ({w : V | col' w = k} : Set V).ncard ≤ 313 * Fintype.card V ∧
        911 * Fintype.card V ≤ 1000 * (3 * ({w : V | col' w = k} : Set V).ncard + ({w : V | col' w = 3} : Set V).ncard) ∧
        1000 * (3 * ({w : V | col' w = k} : Set V).ncard + ({w : V | col' w = 3} : Set V).ncard) ≤ 1067 * Fintype.card V) ∧
      ({w : V | col' w = 1 ∧ G.Adj u w} : Set V).ncard ≤ ({w : V | col' w = 0 ∧ G.Adj u w} : Set V).ncard ∧
      ({w : V | col' w = 2 ∧ G.Adj u w} : Set V).ncard ≤ ({w : V | col' w = 1 ∧ G.Adj u w} : Set V).ncard := by
  let s : Fin 4 → ℕ := fun k => ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
  have hex_perm : ∃ σ : Equiv.Perm (Fin 4), σ 3 = 3 ∧ s (σ.symm 1) ≤ s (σ.symm 0) ∧ s (σ.symm 2) ≤ s (σ.symm 1) := by
    by_cases h01 : s 1 ≤ s 0
    · by_cases h12 : s 2 ≤ s 1
      · exact ⟨1, rfl, h01, h12⟩
      · by_cases h02 : s 2 ≤ s 0
        · refine ⟨Equiv.swap 1 2, by decide, ?_, ?_⟩
          · rw [show (Equiv.swap (1 : Fin 4) 2).symm 1 = 2 by decide, show (Equiv.swap (1 : Fin 4) 2).symm 0 = 0 by decide]; exact h02
          · rw [show (Equiv.swap (1 : Fin 4) 2).symm 2 = 1 by decide, show (Equiv.swap (1 : Fin 4) 2).symm 1 = 2 by decide]; omega
        · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), by decide, ?_, ?_⟩
          · rw [show ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 2)).symm 1 = 0 by decide,
                show ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 2)).symm 0 = 2 by decide]; omega
          · rw [show ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 2)).symm 2 = 1 by decide,
                show ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 2)).symm 1 = 0 by decide]; exact h01
    · by_cases h02 : s 2 ≤ s 0
      · refine ⟨Equiv.swap 0 1, by decide, ?_, ?_⟩
        · rw [show (Equiv.swap (0 : Fin 4) 1).symm 1 = 0 by decide, show (Equiv.swap (0 : Fin 4) 1).symm 0 = 1 by decide]; omega
        · rw [show (Equiv.swap (0 : Fin 4) 1).symm 2 = 2 by decide, show (Equiv.swap (0 : Fin 4) 1).symm 1 = 0 by decide]; exact h02
      · by_cases h12 : s 2 ≤ s 1
        · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), by decide, ?_, ?_⟩
          · rw [show ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 0 1)).symm 1 = 2 by decide,
                show ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 0 1)).symm 0 = 1 by decide]; exact h12
          · rw [show ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 0 1)).symm 2 = 0 by decide,
                show ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 0 1)).symm 1 = 2 by decide]; omega
        · refine ⟨Equiv.swap 0 2, by decide, ?_, ?_⟩
          · rw [show (Equiv.swap (0 : Fin 4) 2).symm 1 = 1 by decide, show (Equiv.swap (0 : Fin 4) 2).symm 0 = 2 by decide]; omega
          · rw [show (Equiv.swap (0 : Fin 4) 2).symm 2 = 0 by decide, show (Equiv.swap (0 : Fin 4) 2).symm 1 = 1 by decide]; omega
  obtain ⟨σ, hσ3, hσ10', hσ21'⟩ := hex_perm
  let col' : G.Coloring (Fin 4) :=
    SimpleGraph.Coloring.mk (fun w => σ (col w)) (fun hxy h => col.valid hxy (σ.injective h))
  have hCs_eq : ∀ k : Fin 4, ({w : V | col' w = k} : Set V) = {w : V | col w = σ.symm k} := by
    intro k; ext w; change σ (col w) = k ↔ col w = σ.symm k; exact Equiv.apply_eq_iff_eq_symm_apply σ
  have hfilt : ∀ k : Fin 4, ({w : V | col' w = k ∧ G.Adj u w} : Set V).ncard = s (σ.symm k) := by
    intro k; dsimp [s]; congr 1; ext w; change (σ (col w) = k ∧ G.Adj u w) ↔ (col w = σ.symm k ∧ G.Adj u w)
    rw [Equiv.apply_eq_iff_eq_symm_apply]
  have hσ3_symm : σ.symm 3 = 3 := (Equiv.symm_apply_eq σ).mpr hσ3.symm
  refine ⟨col', by change σ (col u) = 3; rw [hu3, hσ3], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCs_eq 3, hσ3_symm]; exact hC3_lo
  · rw [hCs_eq 3, hσ3_symm]; exact hC3_hi
  · intro k hk
    rw [hCs_eq k, hCs_eq 3, hσ3_symm]
    exact hCbig (σ.symm k) (fun h => hk (by simpa [hσ3] using congrArg σ h))
  · rw [hfilt 1, hfilt 0]; exact hσ10'
  · rw [hfilt 2, hfilt 1]; exact hσ21'

end Helpers

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H1_R1.H1 := by
  intro hH1 hH2 V _ G n₀ e₀ hTF hn23 _hnot3 _he11196 he11335 _hα7 _hB _hB3 hex
  classical
  by_contra hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'; by_contra hle; push Not at hle; exact hno ⟨V', hV', hle⟩
  have hn_pos : 0 < Fintype.card V := by omega
  have hn_q : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hn_pos
  have hn2_q : (0 : ℚ) < (Fintype.card V : ℚ) ^ 2 := by positivity
  obtain ⟨col, u, v, _huv, hu3, hv3, hmax, hcov, hab5068, hamb2, hcomboA,
    hC32, hC21, hC10, h12, hC3_lo, hC3_hi, hCbig, _heR17, _heR22, _hRbip⟩ := hex
  let Cf : Fin 4 → Finset V := fun k => Finset.univ.filter (fun w => col w = k)
  have hCs_eq : ∀ k : Fin 4, ({w : V | col w = k} : Set V).ncard = #(Cf k) := by
    intro k; have heq : ({w : V | col w = k} : Set V) = (Cf k : Set V) := by ext w; simp [Cf]
    rw [heq, Set.ncard_coe_finset]
  have hC32' : #(Cf 3) ≤ #(Cf 2) := by rw [← hCs_eq 3, ← hCs_eq 2]; exact hC32
  have hC21' : #(Cf 2) ≤ #(Cf 1) := by rw [← hCs_eq 2, ← hCs_eq 1]; exact hC21
  have hC10' : #(Cf 1) ≤ #(Cf 0) := by rw [← hCs_eq 1, ← hCs_eq 0]; exact hC10
  have h12' : Fintype.card V < 2 * (#(Cf 1) + #(Cf 2)) := by rw [← hCs_eq 1, ← hCs_eq 2]; exact h12
  have hC3_lo' : 78 * Fintype.card V < 1000 * #(Cf 3) := by rw [← hCs_eq 3]; exact hC3_lo
  have hC3_hi' : 1000 * #(Cf 3) < 186 * Fintype.card V := by rw [← hCs_eq 3]; exact hC3_hi
  have hC0_hi' : 100 * #(Cf 0) < 34 * Fintype.card V := by rw [← hCs_eq 0]; exact (hCbig 0 (by decide)).2
  have hC2_lo' : 23 * Fintype.card V < 100 * #(Cf 2) := by rw [← hCs_eq 2]; exact (hCbig 2 (by decide)).1
  have hD := Helpers.derive_f4_D_neg G hn_pos hH he11335 col hC32' hC21' hC10' h12' hC3_lo' hC3_hi' hC0_hi'
  let c : Fin 4 → ℚ := fun k => (#(Cf k) : ℚ) / (Fintype.card V : ℚ)
  have hsum_nat : #(Cf 0) + #(Cf 1) + #(Cf 2) + #(Cf 3) = Fintype.card V := by
    have hpart : (Finset.univ : Finset (Fin 4)).biUnion Cf = Finset.univ := by ext w; simp [Cf]
    have hc := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 4))) (t := Cf)
      (fun i _ j _ hij => by rw [Function.onFun, Finset.disjoint_left]; intro w h1 h2; simp [Cf] at h1 h2; exact hij (h1.symm.trans h2))
    rw [hpart, Finset.card_univ, Fin.sum_univ_four] at hc; linarith only [hc]
  have hc_sum : c 0 + c 1 + c 2 + c 3 = 1 := by
    dsimp [c]; field_simp [hn_q.ne']
    have : (#(Cf 0) : ℚ) + #(Cf 1) + #(Cf 2) + #(Cf 3) = (Fintype.card V : ℚ) := by exact_mod_cast hsum_nat
    linarith only [this]
  have hc32_q : c 3 ≤ c 2 := div_le_div_of_nonneg_right (by exact_mod_cast hC32') hn_q.le
  have hc21_q : c 2 ≤ c 1 := div_le_div_of_nonneg_right (by exact_mod_cast hC21') hn_q.le
  have hc10_q : c 1 ≤ c 0 := div_le_div_of_nonneg_right (by exact_mod_cast hC10') hn_q.le
  have hc3_lo_q : (78 : ℚ) / 1000 < c 3 := by
    dsimp [c]; rw [div_lt_div_iff₀ (by norm_num) hn_q]
    have : (78 * Fintype.card V : ℚ) < 1000 * #(Cf 3) := by exact_mod_cast hC3_lo'
    linarith only [this]
  have hc3_hi_q : c 3 < 186 / 1000 := by
    dsimp [c]; rw [div_lt_div_iff₀ hn_q (by norm_num)]
    have : (1000 * #(Cf 3) : ℚ) < 186 * Fintype.card V := by exact_mod_cast hC3_hi'
    linarith only [this]
  have hc2_lo_q : (23 : ℚ) / 100 < c 2 := by
    dsimp [c]; rw [div_lt_div_iff₀ (by norm_num) hn_q]
    have : (23 * Fintype.card V : ℚ) < 100 * #(Cf 2) := by exact_mod_cast hC2_lo'
    linarith only [this]
  have hc0_hi_q : c 0 < 34 / 100 := by
    dsimp [c]; rw [div_lt_div_iff₀ hn_q (by norm_num)]
    have : (100 * #(Cf 0) : ℚ) < 34 * Fintype.card V := by exact_mod_cast hC0_hi'
    linarith only [this]
  have htight := Helpers.tighten_color_classes_v2 hc32_q hc21_q hc10_q hc_sum hc3_lo_q hc3_hi_q hc2_lo_q hc0_hi_q hD
  have hCbig_nat : ∀ k : Fin 4, k ≠ 3 →
      252 * Fintype.card V ≤ 1000 * ({w : V | col w = k} : Set V).ncard ∧
      1000 * ({w : V | col w = k} : Set V).ncard ≤ 313 * Fintype.card V ∧
      911 * Fintype.card V ≤ 1000 * (3 * ({w : V | col w = k} : Set V).ncard + ({w : V | col w = 3} : Set V).ncard) ∧
      1000 * (3 * ({w : V | col w = k} : Set V).ncard + ({w : V | col w = 3} : Set V).ncard) ≤ 1067 * Fintype.card V := by
    intro k hk
    have hq0 : (252 : ℚ) / 1000 ≤ c 0 ∧ c 0 ≤ 313 / 1000 ∧ (911 : ℚ) / 1000 ≤ 3 * c 0 + c 3 ∧ 3 * c 0 + c 3 ≤ 1067 / 1000 :=
      ⟨by linarith only [hc21_q, hc10_q, htight.2.1], htight.1.le, by linarith only [hc21_q, hc10_q, htight.2.2.2], htight.2.2.1.le⟩
    have hq1 : (252 : ℚ) / 1000 ≤ c 1 ∧ c 1 ≤ 313 / 1000 ∧ (911 : ℚ) / 1000 ≤ 3 * c 1 + c 3 ∧ 3 * c 1 + c 3 ≤ 1067 / 1000 :=
      ⟨by linarith only [hc21_q, htight.2.1], by linarith only [hc10_q, htight.1], by linarith only [hc21_q, htight.2.2.2], by linarith only [hc10_q, htight.2.2.1]⟩
    have hq2 : (252 : ℚ) / 1000 ≤ c 2 ∧ c 2 ≤ 313 / 1000 ∧ (911 : ℚ) / 1000 ≤ 3 * c 2 + c 3 ∧ 3 * c 2 + c 3 ≤ 1067 / 1000 :=
      ⟨htight.2.1.le, by linarith only [hc21_q, hc10_q, htight.1], htight.2.2.2.le, by linarith only [hc21_q, hc10_q, htight.2.2.1]⟩
    have hq4 : (252 : ℚ) / 1000 ≤ c k ∧ c k ≤ 313 / 1000 ∧ (911 : ℚ) / 1000 ≤ 3 * c k + c 3 ∧ 3 * c k + c 3 ≤ 1067 / 1000 := by
      fin_cases k
      · exact hq0
      · exact hq1
      · exact hq2
      · exact absurd rfl hk
    rw [hCs_eq k, hCs_eq 3]
    dsimp [c] at hq4
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hq4.1; rw [div_le_div_iff₀ (by norm_num) hn_q] at h1
      exact_mod_cast (show ((252 * Fintype.card V : ℕ) : ℚ) ≤ ((1000 * #(Cf k) : ℕ) : ℚ) by push_cast; linarith only [h1])
    · have h1 := hq4.2.1; rw [div_le_div_iff₀ hn_q (by norm_num)] at h1
      exact_mod_cast (show ((1000 * #(Cf k) : ℕ) : ℚ) ≤ ((313 * Fintype.card V : ℕ) : ℚ) by push_cast; linarith only [h1])
    · have h1 := mul_le_mul_of_nonneg_right hq4.2.2.1 hn_q.le
      field_simp [hn_q.ne'] at h1
      exact_mod_cast (show ((911 * Fintype.card V : ℕ) : ℚ) ≤ ((1000 * (3 * #(Cf k) + #(Cf 3)) : ℕ) : ℚ) by push_cast; linarith only [h1])
    · have h1 := mul_le_mul_of_nonneg_right hq4.2.2.2 hn_q.le
      field_simp [hn_q.ne'] at h1
      exact_mod_cast (show ((1000 * (3 * #(Cf k) + #(Cf 3)) : ℕ) : ℚ) ≤ ((1067 * Fintype.card V : ℕ) : ℚ) by push_cast; linarith only [h1])
  let qa : ℚ := ((G.neighborSet u).ncard : ℚ) / (Fintype.card V : ℚ)
  let qb : ℚ := ((G.neighborSet v).ncard : ℚ) / (Fintype.card V : ℚ)
  have hab_lo : (1 : ℚ) / 2 < qa + qb := by
    dsimp [qa, qb]; rw [← add_div, div_lt_div_iff₀ (by norm_num) hn_q]
    have : (Fintype.card V : ℚ) < 2 * (((G.neighborSet u).ncard : ℚ) + ((G.neighborSet v).ncard : ℚ)) := by exact_mod_cast hcov
    linarith only [this]
  have hab_hi : qa + qb < 5068 / 10000 := by
    dsimp [qa, qb]; rw [← add_div, div_lt_div_iff₀ hn_q (by norm_num)]
    have : (10000 : ℚ) * (((G.neighborSet u).ncard : ℚ) + ((G.neighborSet v).ncard : ℚ)) < 5068 * (Fintype.card V : ℚ) := by exact_mod_cast hab5068
    linarith only [this]
  have hamb_sq : (qa - qb) ^ 2 < (625 / 10000 : ℚ) ^ 2 := by
    have hq : 10000 * ((((G.neighborSet u).ncard : ℚ) - ((G.neighborSet v).ncard : ℚ)) ^ 2) < 39 * (Fintype.card V : ℚ) ^ 2 := by
      exact_mod_cast hamb2
    have h1 : (qa - qb) ^ 2 < 39 / 10000 := by
      dsimp [qa, qb]; rw [← sub_div, div_pow, div_lt_div_iff₀ hn2_q (by norm_num)]; linarith only [hq]
    linarith only [h1, show (39 : ℚ) / 10000 < (625 / 10000 : ℚ) ^ 2 by norm_num]
  have hamb_lo : -(625 / 10000 : ℚ) < qa - qb := by nlinarith only [hamb_sq]
  have hamb_hi : qa - qb < 625 / 10000 := by nlinarith only [hamb_sq]
  have ha_lo : 218 * Fintype.card V ≤ 1000 * (G.neighborSet u).ncard := by
    have h1 : (218 : ℚ) / 1000 ≤ qa := by linarith only [hab_lo, hamb_lo]
    dsimp [qa] at h1; rw [div_le_div_iff₀ (by norm_num) hn_q] at h1
    exact_mod_cast (show ((218 * Fintype.card V : ℕ) : ℚ) ≤ ((1000 * (G.neighborSet u).ncard : ℕ) : ℚ) by push_cast; linarith only [h1])
  have ha_hi : 1000 * (G.neighborSet u).ncard ≤ 285 * Fintype.card V := by
    have h1 : qa ≤ 285 / 1000 := by linarith only [hab_hi, hamb_hi]
    dsimp [qa] at h1; rw [div_le_div_iff₀ hn_q (by norm_num)] at h1
    exact_mod_cast (show ((1000 * (G.neighborSet u).ncard : ℕ) : ℚ) ≤ ((285 * Fintype.card V : ℕ) : ℚ) by push_cast; linarith only [h1])
  have hb_lo : 218 * Fintype.card V ≤ 1000 * (G.neighborSet v).ncard := by
    have h1 : (218 : ℚ) / 1000 ≤ qb := by linarith only [hab_lo, hamb_hi]
    dsimp [qb] at h1; rw [div_le_div_iff₀ (by norm_num) hn_q] at h1
    exact_mod_cast (show ((218 * Fintype.card V : ℕ) : ℚ) ≤ ((1000 * (G.neighborSet v).ncard : ℕ) : ℚ) by push_cast; linarith only [h1])
  have hb_hi : 1000 * (G.neighborSet v).ncard ≤ 285 * Fintype.card V := by
    have h1 : qb ≤ 285 / 1000 := by linarith only [hab_hi, hamb_lo]
    dsimp [qb] at h1; rw [div_le_div_iff₀ hn_q (by norm_num)] at h1
    exact_mod_cast (show ((1000 * (G.neighborSet v).ncard : ℕ) : ℚ) ≤ ((285 * Fintype.card V : ℕ) : ℚ) by push_cast; linarith only [h1])
  have hbw_u : ∀ w : V, G.Adj u w → 10000 * ((G.neighborSet u).ncard + (G.neighborSet w).ncard) ≤ 5068 * Fintype.card V :=
    fun w hw => by have := hmax u w hw; omega
  have hbw_v : ∀ w : V, G.Adj v w → 10000 * ((G.neighborSet v).ncard + (G.neighborSet w).ncard) ≤ 5068 * Fintype.card V :=
    fun w hw => by have := hmax v w hw; omega

  have hC3_lo_nat : 78 * Fintype.card V ≤ 1000 * ({w : V | col w = 3} : Set V).ncard := hC3_lo.le
  have hC3_hi_nat : 1000 * ({w : V | col w = 3} : Set V).ncard ≤ 186 * Fintype.card V := hC3_hi.le
  -- Either u or v violates 21618/100000 since 2 * 21618 = 43236 > 43235!
  have hdisj_uv :
      100000 * (G.edgeSet.ncard + (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard) + 20000 * Fintype.card V * (G.neighborSet u).ncard < 21618 * Fintype.card V ^ 2 ∨
      100000 * (G.edgeSet.ncard + (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard) + 20000 * Fintype.card V * (G.neighborSet v).ncard < 21618 * Fintype.card V ^ 2 := by
    by_contra hboth; push Not at hboth
    have hn2_pos : 0 < Fintype.card V ^ 2 := by positivity
    have hmul_add : 20000 * Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) =
        20000 * Fintype.card V * (G.neighborSet u).ncard + 20000 * Fintype.card V * (G.neighborSet v).ncard := by ring
    dsimp only [n₀, e₀] at hcomboA
    linarith only [hboth.1, hboth.2, hcomboA, hn2_pos, hmul_add]
  have hsolve : ∀ (x : V), col x ≠ 3 →
      (∀ w : V, G.Adj x w → 10000 * ((G.neighborSet x).ncard + (G.neighborSet w).ncard) ≤ 5068 * Fintype.card V) →
      218 * Fintype.card V ≤ 1000 * (G.neighborSet x).ncard →
      1000 * (G.neighborSet x).ncard ≤ 285 * Fintype.card V →
      100000 * (G.edgeSet.ncard + (G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard) + 20000 * Fintype.card V * (G.neighborSet x).ncard < 21618 * Fintype.card V ^ 2 →
      False := by
    intro x hx3 hbx hx_lo hx_hi hx_obj
    obtain ⟨col', hx0, h3l, h3h, hCb, hsym⟩ := Helpers.perm_big_vertex G col x hx3 hC3_lo_nat hC3_hi_nat hCbig_nat
    let N : ℤ := Fintype.card V
    let c (k : Fin 4) : ℤ := ({w : V | col' w = k ∧ ¬ G.Adj x w} : Set V).ncard
    let a (k : Fin 4) : ℤ := ({w : V | col' w = k ∧ G.Adj x w} : Set V).ncard
    by_cases hhp : 0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3
    · exact hno (hH1 V G hTF hn23 he11335 ⟨col', x, hx0, hbx, h3l, h3h, hCb, hx_lo, hx_hi, hsym, hx_obj, hhp⟩)
    · have hhpN : 0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 := by omega
      exact hno (hH2 V G hTF hn23 he11335 ⟨col', x, hx0, hbx, h3l, h3h, hCb, hx_lo, hx_hi, hsym, hx_obj, hhpN⟩)
  rcases hdisj_uv with hu_lt | hv_lt
  · exact hsolve u hu3 hbw_u ha_lo ha_hi hu_lt
  · exact hsolve v hv3 hbw_v hb_lo hb_hi hv_lt

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1
