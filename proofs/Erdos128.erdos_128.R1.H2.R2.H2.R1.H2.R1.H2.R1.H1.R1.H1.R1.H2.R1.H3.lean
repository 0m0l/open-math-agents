import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H1_R1_H2_R1_H3_Proof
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

/- ## Section 3: Exact Integer Degree-2 Putinar-SOS PreCut Leaf Verifier -/

private structure V7 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  deriving DecidableEq

private def zeroV7 : V7 := ⟨0, 0, 0, 0, 0, 0, 0⟩
private def addV7 (a b : V7) : V7 := ⟨a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3, a.c4+b.c4, a.c5+b.c5, a.c6+b.c6⟩
private def negV7 (a : V7) : V7 := ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6⟩
private def scaleV7 (c : ℤ) (a : V7) : V7 := ⟨c*a.c0, c*a.c1, c*a.c2, c*a.c3, c*a.c4, c*a.c5, c*a.c6⟩
private def x7ToV7 (a0 a1 a2 a3 a4 a5 a6 const : ℤ) : V7 :=
  ⟨const + a6, a0 - a6, a1 - a6, a2 - a6, a3 - a6, a4 - a6, a5 - a6⟩

private def evalLin (v : V7) (z0 z1 z2 z3 z4 z5 : ℚ) : ℚ :=
  (v.c0 : ℚ) + (v.c1 : ℚ) * z0 + (v.c2 : ℚ) * z1 + (v.c3 : ℚ) * z2 +
    (v.c4 : ℚ) * z3 + (v.c5 : ℚ) * z4 + (v.c6 : ℚ) * z5

private lemma evalLin_zero (z0 z1 z2 z3 z4 z5 : ℚ) : evalLin zeroV7 z0 z1 z2 z3 z4 z5 = 0 := by
  simp [evalLin, zeroV7]
private lemma evalLin_add (a b : V7) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalLin (addV7 a b) z0 z1 z2 z3 z4 z5 = evalLin a z0 z1 z2 z3 z4 z5 + evalLin b z0 z1 z2 z3 z4 z5 := by
  simp [evalLin, addV7]; push_cast; ring
private lemma evalLin_neg (a : V7) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalLin (negV7 a) z0 z1 z2 z3 z4 z5 = -evalLin a z0 z1 z2 z3 z4 z5 := by
  simp [evalLin, negV7]; push_cast; ring
private lemma evalLin_scale (c : ℤ) (a : V7) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalLin (scaleV7 c a) z0 z1 z2 z3 z4 z5 = (c : ℚ) * evalLin a z0 z1 z2 z3 z4 z5 := by
  simp [evalLin, scaleV7]; push_cast; ring
private lemma evalLin_x7ToV7 (a0 a1 a2 a3 a4 a5 a6 const : ℤ) (z0 z1 z2 z3 z4 z5 z6 : ℚ)
    (hsum : z0 + z1 + z2 + z3 + z4 + z5 + z6 = 1) :
    evalLin (x7ToV7 a0 a1 a2 a3 a4 a5 a6 const) z0 z1 z2 z3 z4 z5 =
      (const : ℚ) + (a0 : ℚ)*z0 + (a1 : ℚ)*z1 + (a2 : ℚ)*z2 + (a3 : ℚ)*z3 +
        (a4 : ℚ)*z4 + (a5 : ℚ)*z5 + (a6 : ℚ)*z6 := by
  have hz6 : z6 = 1 - z0 - z1 - z2 - z3 - z4 - z5 := by linarith only [hsum]
  rw [hz6]; simp [evalLin, x7ToV7]; push_cast; ring

private structure V28 where
  q0 : ℤ
  q1 : ℤ
  q2 : ℤ
  q3 : ℤ
  q4 : ℤ
  q5 : ℤ
  q6 : ℤ
  q7 : ℤ
  q8 : ℤ
  q9 : ℤ
  q10 : ℤ
  q11 : ℤ
  q12 : ℤ
  q13 : ℤ
  q14 : ℤ
  q15 : ℤ
  q16 : ℤ
  q17 : ℤ
  q18 : ℤ
  q19 : ℤ
  q20 : ℤ
  q21 : ℤ
  q22 : ℤ
  q23 : ℤ
  q24 : ℤ
  q25 : ℤ
  q26 : ℤ
  q27 : ℤ
  deriving DecidableEq

private def zeroV28 : V28 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def constV28 (k : ℤ) : V28 := ⟨k, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def addV28 (a b : V28) : V28 := ⟨a.q0 + b.q0, a.q1 + b.q1, a.q2 + b.q2, a.q3 + b.q3, a.q4 + b.q4, a.q5 + b.q5, a.q6 + b.q6, a.q7 + b.q7, a.q8 + b.q8, a.q9 + b.q9, a.q10 + b.q10, a.q11 + b.q11, a.q12 + b.q12, a.q13 + b.q13, a.q14 + b.q14, a.q15 + b.q15, a.q16 + b.q16, a.q17 + b.q17, a.q18 + b.q18, a.q19 + b.q19, a.q20 + b.q20, a.q21 + b.q21, a.q22 + b.q22, a.q23 + b.q23, a.q24 + b.q24, a.q25 + b.q25, a.q26 + b.q26, a.q27 + b.q27⟩
private def subV28 (a b : V28) : V28 := ⟨a.q0 - b.q0, a.q1 - b.q1, a.q2 - b.q2, a.q3 - b.q3, a.q4 - b.q4, a.q5 - b.q5, a.q6 - b.q6, a.q7 - b.q7, a.q8 - b.q8, a.q9 - b.q9, a.q10 - b.q10, a.q11 - b.q11, a.q12 - b.q12, a.q13 - b.q13, a.q14 - b.q14, a.q15 - b.q15, a.q16 - b.q16, a.q17 - b.q17, a.q18 - b.q18, a.q19 - b.q19, a.q20 - b.q20, a.q21 - b.q21, a.q22 - b.q22, a.q23 - b.q23, a.q24 - b.q24, a.q25 - b.q25, a.q26 - b.q26, a.q27 - b.q27⟩
private def scaleV28 (c : ℤ) (a : V28) : V28 := ⟨c * a.q0, c * a.q1, c * a.q2, c * a.q3, c * a.q4, c * a.q5, c * a.q6, c * a.q7, c * a.q8, c * a.q9, c * a.q10, c * a.q11, c * a.q12, c * a.q13, c * a.q14, c * a.q15, c * a.q16, c * a.q17, c * a.q18, c * a.q19, c * a.q20, c * a.q21, c * a.q22, c * a.q23, c * a.q24, c * a.q25, c * a.q26, c * a.q27⟩
private def prodV7 (a b : V7) : V28 := ⟨a.c0 * b.c0, a.c0 * b.c1 + b.c0 * a.c1, a.c0 * b.c2 + b.c0 * a.c2, a.c0 * b.c3 + b.c0 * a.c3, a.c0 * b.c4 + b.c0 * a.c4, a.c0 * b.c5 + b.c0 * a.c5, a.c0 * b.c6 + b.c0 * a.c6, a.c1 * b.c1, a.c1 * b.c2 + a.c2 * b.c1, a.c1 * b.c3 + a.c3 * b.c1, a.c1 * b.c4 + a.c4 * b.c1, a.c1 * b.c5 + a.c5 * b.c1, a.c1 * b.c6 + a.c6 * b.c1, a.c2 * b.c2, a.c2 * b.c3 + a.c3 * b.c2, a.c2 * b.c4 + a.c4 * b.c2, a.c2 * b.c5 + a.c5 * b.c2, a.c2 * b.c6 + a.c6 * b.c2, a.c3 * b.c3, a.c3 * b.c4 + a.c4 * b.c3, a.c3 * b.c5 + a.c5 * b.c3, a.c3 * b.c6 + a.c6 * b.c3, a.c4 * b.c4, a.c4 * b.c5 + a.c5 * b.c4, a.c4 * b.c6 + a.c6 * b.c4, a.c5 * b.c5, a.c5 * b.c6 + a.c6 * b.c5, a.c6 * b.c6⟩

private def evalPoly2 (p : V28) (z0 z1 z2 z3 z4 z5 : ℚ) : ℚ :=
  (p.q0 : ℚ) + (p.q1 : ℚ) * z0 + (p.q2 : ℚ) * z1 + (p.q3 : ℚ) * z2 + (p.q4 : ℚ) * z3 + (p.q5 : ℚ) * z4 + (p.q6 : ℚ) * z5 + (p.q7 : ℚ) * z0 * z0 + (p.q8 : ℚ) * z0 * z1 + (p.q9 : ℚ) * z0 * z2 + (p.q10 : ℚ) * z0 * z3 + (p.q11 : ℚ) * z0 * z4 + (p.q12 : ℚ) * z0 * z5 + (p.q13 : ℚ) * z1 * z1 + (p.q14 : ℚ) * z1 * z2 + (p.q15 : ℚ) * z1 * z3 + (p.q16 : ℚ) * z1 * z4 + (p.q17 : ℚ) * z1 * z5 + (p.q18 : ℚ) * z2 * z2 + (p.q19 : ℚ) * z2 * z3 + (p.q20 : ℚ) * z2 * z4 + (p.q21 : ℚ) * z2 * z5 + (p.q22 : ℚ) * z3 * z3 + (p.q23 : ℚ) * z3 * z4 + (p.q24 : ℚ) * z3 * z5 + (p.q25 : ℚ) * z4 * z4 + (p.q26 : ℚ) * z4 * z5 + (p.q27 : ℚ) * z5 * z5

private lemma evalPoly2_zero (z0 z1 z2 z3 z4 z5 : ℚ) : evalPoly2 zeroV28 z0 z1 z2 z3 z4 z5 = 0 := by
  simp [evalPoly2, zeroV28]
private lemma evalPoly2_const (k : ℤ) (z0 z1 z2 z3 z4 z5 : ℚ) : evalPoly2 (constV28 k) z0 z1 z2 z3 z4 z5 = (k : ℚ) := by
  simp [evalPoly2, constV28]
private lemma evalPoly2_add (a b : V28) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (addV28 a b) z0 z1 z2 z3 z4 z5 = evalPoly2 a z0 z1 z2 z3 z4 z5 + evalPoly2 b z0 z1 z2 z3 z4 z5 := by
  simp [evalPoly2, addV28]; push_cast; ring
private lemma evalPoly2_sub (a b : V28) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (subV28 a b) z0 z1 z2 z3 z4 z5 = evalPoly2 a z0 z1 z2 z3 z4 z5 - evalPoly2 b z0 z1 z2 z3 z4 z5 := by
  simp [evalPoly2, subV28]; push_cast; ring
private lemma evalPoly2_scale (c : ℤ) (a : V28) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (scaleV28 c a) z0 z1 z2 z3 z4 z5 = (c : ℚ) * evalPoly2 a z0 z1 z2 z3 z4 z5 := by
  simp [evalPoly2, scaleV28]; push_cast; ring
private lemma evalPoly2_prod (a b : V7) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (prodV7 a b) z0 z1 z2 z3 z4 z5 = evalLin a z0 z1 z2 z3 z4 z5 * evalLin b z0 z1 z2 z3 z4 z5 := by
  simp [evalPoly2, evalLin, prodV7]; push_cast; ring

private def bit1000 (m i : Nat) : ℤ := if (m >>> i) &&& 1 == 1 then 1000 else 0
private def bitOn (m i : Nat) : Bool := (m >>> i) &&& 1 == 1
private def vec1000T (Tm : Nat) : V7 :=
  x7ToV7 (bit1000 Tm 0) (bit1000 Tm 1) (bit1000 Tm 2) (bit1000 Tm 3) (bit1000 Tm 4) (bit1000 Tm 5) (bit1000 Tm 6) 0
private def vec500m1000S (Sm : Nat) : V7 :=
  x7ToV7 (-bit1000 Sm 0) (-bit1000 Sm 1) (-bit1000 Sm 2) (-bit1000 Sm 3) (-bit1000 Sm 4) (-bit1000 Sm 5) (-bit1000 Sm 6) 500
private def vec1000STm500 (Sm Tm : Nat) : V7 :=
  x7ToV7 (bit1000 Sm 0 + bit1000 Tm 0) (bit1000 Sm 1 + bit1000 Tm 1) (bit1000 Sm 2 + bit1000 Tm 2)
    (bit1000 Sm 3 + bit1000 Tm 3) (bit1000 Sm 4 + bit1000 Tm 4) (bit1000 Sm 5 + bit1000 Tm 5)
    (bit1000 Sm 6 + bit1000 Tm 6) (-500)
private def vec1000A : V7 := x7ToV7 0 0 0 0 1000 1000 1000 0
private def vec1000A4 : V7 := x7ToV7 0 0 0 0 1000 0 0 0
private def vec1000A5 : V7 := x7ToV7 0 0 0 0 0 1000 0 0
private def vec1000A6 : V7 := x7ToV7 0 0 0 0 0 0 1000 0
private def vec5068m10000A : V7 := x7ToV7 0 0 0 0 (-10000) (-10000) (-10000) 5068
private def edgesOf (isSmall : Bool) : List (Nat × Nat × ℤ) :=
  if isSmall then [(0, 1, 2), (0, 2, 2), (0, 3, 2), (0, 5, 1), (0, 6, 1), (1, 2, 2), (1, 3, 2), (1, 4, 1), (1, 6, 1), (2, 3, 2), (2, 4, 1), (2, 5, 1), (3, 4, 1), (3, 5, 1), (3, 6, 1)] else [(0, 1, 2), (0, 2, 2), (0, 3, 2), (0, 4, 1), (0, 5, 1), (0, 6, 1), (1, 2, 2), (1, 3, 2), (1, 5, 1), (1, 6, 1), (2, 3, 2), (2, 4, 1), (2, 6, 1), (3, 4, 1), (3, 5, 1)]
private def isIndepMask (isSmall : Bool) (Tm : Nat) : Bool :=
  (if isSmall then [1, 2, 4, 8, 16, 32, 64, 17, 34, 68, 112] else [1, 2, 4, 8, 16, 32, 64, 18, 36, 72, 112]).contains Tm
private def ceV7 (Sm Tm i j : Nat) : V7 :=
  if bitOn Sm i && bitOn Sm j then vec1000T Tm
  else if (bitOn Sm i && bitOn Tm j) || (bitOn Sm j && bitOn Tm i) then vec500m1000S Sm
  else zeroV7

private structure CutCert where
  Sm : Nat
  Tm : Nat
  dS : Nat
  fS : List (Nat × Nat)
  dST : Nat
  fST : List (Nat × Nat)
  alpha : List (Nat × Nat)

private def isSimplexNN (p : V28) : Bool :=
  (0 ≤ p.q0) &&
  (0 ≤ 2 * p.q0 + p.q1) && (0 ≤ 2 * p.q0 + p.q2) && (0 ≤ 2 * p.q0 + p.q3) &&
  (0 ≤ 2 * p.q0 + p.q4) && (0 ≤ 2 * p.q0 + p.q5) && (0 ≤ 2 * p.q0 + p.q6) &&
  (0 ≤ p.q0 + p.q1 + p.q7) && (0 ≤ p.q0 + p.q2 + p.q13) && (0 ≤ p.q0 + p.q3 + p.q18) &&
  (0 ≤ p.q0 + p.q4 + p.q22) && (0 ≤ p.q0 + p.q5 + p.q25) && (0 ≤ p.q0 + p.q6 + p.q27) &&
  (0 ≤ 2 * p.q0 + p.q1 + p.q2 + p.q8) && (0 ≤ 2 * p.q0 + p.q1 + p.q3 + p.q9) &&
  (0 ≤ 2 * p.q0 + p.q1 + p.q4 + p.q10) && (0 ≤ 2 * p.q0 + p.q1 + p.q5 + p.q11) &&
  (0 ≤ 2 * p.q0 + p.q1 + p.q6 + p.q12) && (0 ≤ 2 * p.q0 + p.q2 + p.q3 + p.q14) &&
  (0 ≤ 2 * p.q0 + p.q2 + p.q4 + p.q15) && (0 ≤ 2 * p.q0 + p.q2 + p.q5 + p.q16) &&
  (0 ≤ 2 * p.q0 + p.q2 + p.q6 + p.q17) && (0 ≤ 2 * p.q0 + p.q3 + p.q4 + p.q19) &&
  (0 ≤ 2 * p.q0 + p.q3 + p.q5 + p.q20) && (0 ≤ 2 * p.q0 + p.q3 + p.q6 + p.q21) &&
  (0 ≤ 2 * p.q0 + p.q4 + p.q5 + p.q23) && (0 ≤ 2 * p.q0 + p.q4 + p.q6 + p.q24) &&
  (0 ≤ 2 * p.q0 + p.q5 + p.q6 + p.q26)

private lemma evalPoly2_of_isSimplexNN (p : V28) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hchk : isSimplexNN p = true) :
    0 ≤ evalPoly2 p z0 z1 z2 z3 z4 z5 := by
  set z6 : ℚ := 1 - z0 - z1 - z2 - z3 - z4 - z5
  have hdecomp : evalPoly2 p z0 z1 z2 z3 z4 z5 =
      ((p.q0 : ℤ) : ℚ) * (z6 * z6) +
      ((2 * p.q0 + p.q1 : ℤ) : ℚ) * (z0 * z6) + ((2 * p.q0 + p.q2 : ℤ) : ℚ) * (z1 * z6) +
      ((2 * p.q0 + p.q3 : ℤ) : ℚ) * (z2 * z6) + ((2 * p.q0 + p.q4 : ℤ) : ℚ) * (z3 * z6) +
      ((2 * p.q0 + p.q5 : ℤ) : ℚ) * (z4 * z6) + ((2 * p.q0 + p.q6 : ℤ) : ℚ) * (z5 * z6) +
      ((p.q0 + p.q1 + p.q7 : ℤ) : ℚ) * (z0 * z0) + ((p.q0 + p.q2 + p.q13 : ℤ) : ℚ) * (z1 * z1) +
      ((p.q0 + p.q3 + p.q18 : ℤ) : ℚ) * (z2 * z2) + ((p.q0 + p.q4 + p.q22 : ℤ) : ℚ) * (z3 * z3) +
      ((p.q0 + p.q5 + p.q25 : ℤ) : ℚ) * (z4 * z4) + ((p.q0 + p.q6 + p.q27 : ℤ) : ℚ) * (z5 * z5) +
      ((2 * p.q0 + p.q1 + p.q2 + p.q8 : ℤ) : ℚ) * (z0 * z1) +
      ((2 * p.q0 + p.q1 + p.q3 + p.q9 : ℤ) : ℚ) * (z0 * z2) +
      ((2 * p.q0 + p.q1 + p.q4 + p.q10 : ℤ) : ℚ) * (z0 * z3) +
      ((2 * p.q0 + p.q1 + p.q5 + p.q11 : ℤ) : ℚ) * (z0 * z4) +
      ((2 * p.q0 + p.q1 + p.q6 + p.q12 : ℤ) : ℚ) * (z0 * z5) +
      ((2 * p.q0 + p.q2 + p.q3 + p.q14 : ℤ) : ℚ) * (z1 * z2) +
      ((2 * p.q0 + p.q2 + p.q4 + p.q15 : ℤ) : ℚ) * (z1 * z3) +
      ((2 * p.q0 + p.q2 + p.q5 + p.q16 : ℤ) : ℚ) * (z1 * z4) +
      ((2 * p.q0 + p.q2 + p.q6 + p.q17 : ℤ) : ℚ) * (z1 * z5) +
      ((2 * p.q0 + p.q3 + p.q4 + p.q19 : ℤ) : ℚ) * (z2 * z3) +
      ((2 * p.q0 + p.q3 + p.q5 + p.q20 : ℤ) : ℚ) * (z2 * z4) +
      ((2 * p.q0 + p.q3 + p.q6 + p.q21 : ℤ) : ℚ) * (z2 * z5) +
      ((2 * p.q0 + p.q4 + p.q5 + p.q23 : ℤ) : ℚ) * (z3 * z4) +
      ((2 * p.q0 + p.q4 + p.q6 + p.q24 : ℤ) : ℚ) * (z3 * z5) +
      ((2 * p.q0 + p.q5 + p.q6 + p.q26 : ℤ) : ℚ) * (z4 * z5) := by
    simp only [evalPoly2, z6]; push_cast; ring
  rw [hdecomp]
  simp only [isSimplexNN, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩
  have ht : ∀ {k : ℤ} {a b : ℚ}, 0 ≤ k → 0 ≤ a → 0 ≤ b → 0 ≤ (k : ℚ) * (a * b) :=
    fun hk ha hb => mul_nonneg ((by exact_mod_cast hk)) (mul_nonneg ha hb)
  have s0 : (0 : ℚ) ≤ _ := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (ht h0 hz6 hz6) (ht h1 hz0 hz6)) (ht h2 hz1 hz6)) (ht h3 hz2 hz6)) (ht h4 hz3 hz6)) (ht h5 hz4 hz6)) (ht h6 hz5 hz6)
  have s1 : (0 : ℚ) ≤ _ := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    s0 (ht h7 hz0 hz0)) (ht h8 hz1 hz1)) (ht h9 hz2 hz2)) (ht h10 hz3 hz3)) (ht h11 hz4 hz4)) (ht h12 hz5 hz5)
  have s2 : (0 : ℚ) ≤ _ := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    s1 (ht h13 hz0 hz1)) (ht h14 hz0 hz2)) (ht h15 hz0 hz3)) (ht h16 hz0 hz4)) (ht h17 hz0 hz5)) (ht h18 hz1 hz2)
  have s3 : (0 : ℚ) ≤ _ := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    s2 (ht h19 hz1 hz3)) (ht h20 hz1 hz4)) (ht h21 hz1 hz5)) (ht h22 hz2 hz3)) (ht h23 hz2 hz4)) (ht h24 hz2 hz5)
  exact add_nonneg (add_nonneg (add_nonneg s3 (ht h25 hz3 hz4)) (ht h26 hz3 hz5)) (ht h27 hz4 hz5)

private def sumLin (G : List V7) (coeffs : List (Nat × Nat)) : V7 :=
  coeffs.foldl (fun acc kc => addV7 acc (scaleV7 (kc.2 : ℤ) (G.getD kc.1 zeroV7))) zeroV7
private def sumHandelman (G : List V7) (hs : List (Nat × Nat × Nat)) : V28 :=
  hs.foldl (fun acc ijc => addV28 acc (scaleV28 (ijc.2.2 : ℤ) (prodV7 (G.getD ijc.1 zeroV7) (G.getD ijc.2.1 zeroV7)))) zeroV28
private def sumSquares (qs : List (V7 × Nat)) : V28 :=
  qs.foldl (fun acc lc => addV28 acc (scaleV28 (lc.2 : ℤ) (prodV7 lc.1 lc.1))) zeroV28
private def sumNN (G : List V7) (hs : List (Nat × Nat × Nat)) (qs : List (V7 × Nat)) : V28 :=
  addV28 (sumHandelman G hs) (sumSquares qs)

private structure PreCut where
  Sm : Nat
  Tm : Nat
  uvT : V28
  uvS : V28

private def precompCuts (G : List V7) (cuts : List CutCert) : List PreCut :=
  cuts.map fun c =>
    let u := sumLin G c.alpha
    ⟨c.Sm, c.Tm, prodV7 u (vec1000T c.Tm), prodV7 u (vec500m1000S c.Sm)⟩

private def sumPreObj (pcs : List PreCut) : V28 :=
  pcs.foldl (fun acc pc => addV28 acc pc.uvT) zeroV28

private def sumPreEdge (pcs : List PreCut) (i j : Nat) : V28 :=
  pcs.foldl (fun acc pc =>
    if bitOn pc.Sm i && bitOn pc.Sm j then addV28 acc pc.uvT
    else if (bitOn pc.Sm i && bitOn pc.Tm j) || (bitOn pc.Sm j && bitOn pc.Tm i) then addV28 acc pc.uvS
    else acc) zeroV28

private def checkCutValid (isSmall : Bool) (G : List V7) (c : CutCert) : Bool :=
  (c.Sm &&& c.Tm == 0) && isIndepMask isSmall c.Tm && (0 < c.dS) && (0 < c.dST) &&
  (sumLin G c.fS == scaleV7 (c.dS : ℤ) (vec500m1000S c.Sm)) &&
  (sumLin G c.fST == scaleV7 (c.dST : ℤ) (vec1000STm500 c.Sm c.Tm))

private def checkEdgeCerts (G : List V7) (M_alpha : Nat) (betaPoly : V28) (mu4 mu5 mu6 : Nat) (pcs : List PreCut) :
    List (Nat × Nat × ℤ) → List (List (Nat × Nat × Nat) × List (V7 × Nat)) → Bool
  | [], [] => true
  | (i, j, we) :: es, (h_e, sq_e) :: cs =>
    let mu_e : Nat := (if i == 4 || j == 4 then mu4 else 0) +
                      (if i == 5 || j == 5 then mu5 else 0) +
                      (if i == 6 || j == 6 then mu6 else 0)
    let rhs_e := addV28 (constV28 ((we * (M_alpha : ℤ) + (mu_e : ℤ)) * 1000000)) betaPoly
    isSimplexNN (subV28 (subV28 rhs_e (sumPreEdge pcs i j)) (sumNN G h_e sq_e)) &&
    checkEdgeCerts G M_alpha betaPoly mu4 mu5 mu6 pcs es cs
  | _, _ => false

private def unpackV7 (x : Nat) : V7 :=
  let c0 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c1 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c2 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c3 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c4 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c5 : ℤ := (x % 2048 : Nat) - 1024; let x := x / 2048
  let c6 : ℤ := (x % 2048 : Nat) - 1024
  ⟨c0, c1, c2, c3, c4, c5, c6⟩

private def takeN : Nat → List Nat → List Nat × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let (a, r) := takeN n xs; (x :: a, r)
  | _ + 1, [] => ([], [])
private def decKV : Nat → List Nat → List (Nat × Nat) × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let (a, r) := decKV n xs; ((x % 64, x / 64) :: a, r)
  | _ + 1, [] => ([], [])
private def decH : Nat → List Nat → List (Nat × Nat × Nat) × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let (a, r) := decH n xs; (((x / 64) % 64, x % 64, x / 4096) :: a, r)
  | _ + 1, [] => ([], [])
private def decSq (sqTbl : List V7) : Nat → List Nat → List (V7 × Nat) × List Nat
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let (a, r) := decSq sqTbl n xs; ((sqTbl.getD (x % 64) zeroV7, x / 64) :: a, r)
  | _ + 1, [] => ([], [])
private def decFStbl : Nat → List Nat → List (Nat × Nat × List (Nat × Nat)) × List Nat
  | 0, xs => ([], xs)
  | n + 1, h :: len :: xs =>
    let (kv, r1) := decKV len xs
    let (rest, r2) := decFStbl n r1
    ((h % 128, h / 128, kv) :: rest, r2)
  | _ + 1, _ => ([], [])
private def decCuts (fSTbl : List (Nat × Nat × List (Nat × Nat))) : Nat → List Nat → List CutCert × List Nat
  | 0, xs => ([], xs)
  | n + 1, hdr :: lenFST :: xs =>
    let fid := hdr % 64
    let Tm := (hdr / 64) % 128
    let dST := hdr / 8192
    let (fST, r1) := decKV lenFST xs
    match r1 with
    | lenAl :: r2 =>
      let (al, r3) := decKV lenAl r2
      let (rest, r4) := decCuts fSTbl n r3
      let (Sm, dS, fS) := fSTbl.getD fid (0, 0, [])
      (⟨Sm, Tm, dS, fS, dST, fST, al⟩ :: rest, r4)
    | [] => ([], [])
  | _ + 1, _ => ([], [])
private def decEdges (sqTbl : List V7) : Nat → List Nat → List (List (Nat × Nat × Nat) × List (V7 × Nat)) × List Nat
  | 0, xs => ([], xs)
  | n + 1, lh :: xs =>
    let (he, r1) := decH lh xs
    match r1 with
    | lq :: r2 =>
      let (sqe, r3) := decSq sqTbl lq r2
      let (rest, r4) := decEdges sqTbl n r3
      ((he, sqe) :: rest, r4)
    | [] => ([], [])
  | _ + 1, _ => ([], [])

private def checkLeafCore (isSmall : Bool) (targetNum : ℤ) (G : List V7)
    (M_alpha : Nat) (beta_h : List (Nat × Nat × Nat)) (beta_sq : List (V7 × Nat))
    (mu4 mu5 mu6 : Nat) (cuts : List CutCert)
    (obj_h : List (Nat × Nat × Nat)) (obj_sq : List (V7 × Nat))
    (edge_certs : List (List (Nat × Nat × Nat) × List (V7 × Nat))) : Bool :=
  let pcs := precompCuts G cuts
  let betaPoly := sumNN G beta_h beta_sq
  let objLHS := addV28 (scaleV28 2000 (sumPreObj pcs))
                       (scaleV28 (20000 * (M_alpha : ℤ)) (prodV7 (G.getD 0 zeroV7) vec1000A))
  let objRHS := addV28 (constV28 (targetNum * 1000000 * (M_alpha : ℤ)))
               (addV28 (scaleV28 11335 betaPoly)
               (addV28 (scaleV28 (10000 * (mu4 : ℤ)) (prodV7 vec1000A4 vec5068m10000A))
               (addV28 (scaleV28 (10000 * (mu5 : ℤ)) (prodV7 vec1000A5 vec5068m10000A))
                       (scaleV28 (10000 * (mu6 : ℤ)) (prodV7 vec1000A6 vec5068m10000A)))))
  (0 < M_alpha) && cuts.all (checkCutValid isSmall G) &&
  isSimplexNN (subV28 (subV28 objLHS objRHS) (sumNN G obj_h obj_sq)) &&
  checkEdgeCerts G M_alpha betaPoly mu4 mu5 mu6 pcs (edgesOf isSmall) edge_certs

private def checkLeafNats (isSmall : Bool) (targetNum : ℤ) (G : List V7) (xs : List Nat) : Bool :=
  match xs with
  | M_alpha :: mu4 :: mu5 :: mu6 :: nSq :: r0 =>
    let (sqRaw, r1) := takeN nSq r0
    let sqTbl := sqRaw.map unpackV7
    match r1 with
    | nFS :: r2 =>
      let (fSTbl, r3) := decFStbl nFS r2
      match r3 with
      | nBH :: r4 =>
        let (beta_h, r5) := decH nBH r4
        match r5 with
        | nBS :: r6 =>
          let (beta_sq, r7) := decSq sqTbl nBS r6
          match r7 with
          | nCuts :: r8 =>
            let (cuts, r9) := decCuts fSTbl nCuts r8
            match r9 with
            | nOH :: r10 =>
              let (obj_h, r11) := decH nOH r10
              match r11 with
              | nOS :: r12 =>
                let (obj_sq, r13) := decSq sqTbl nOS r12
                let (edge_certs, _) := decEdges sqTbl 15 r13
                checkLeafCore isSmall targetNum G M_alpha beta_h beta_sq mu4 mu5 mu6 cuts obj_h obj_sq edge_certs
              | _ => false
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

-- Soundness helpers

private lemma evalLin_getD_nonneg (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (k : Nat) :
    0 ≤ evalLin (G.getD k zeroV7) z0 z1 z2 z3 z4 z5 := by
  by_cases hk : k < G.length
  · rw [List.getD_eq_getElem _ _ hk]; exact hG _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; simp [evalLin_zero]

private lemma evalLin_foldl_sumLin (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (coeffs : List (Nat × Nat)) (acc : V7)
    (hacc : 0 ≤ evalLin acc z0 z1 z2 z3 z4 z5) :
    0 ≤ evalLin (coeffs.foldl (fun a kc => addV7 a (scaleV7 (kc.2 : ℤ) (G.getD kc.1 zeroV7))) acc) z0 z1 z2 z3 z4 z5 := by
  induction coeffs generalizing acc with
  | nil => exact hacc
  | cons kc rest ih =>
    apply ih; rw [evalLin_add, evalLin_scale]
    have h1 := evalLin_getD_nonneg G z0 z1 z2 z3 z4 z5 hG kc.1
    have h2 : (0 : ℚ) ≤ ((kc.2 : ℤ) : ℚ) := by positivity
    exact add_nonneg hacc (mul_nonneg h2 h1)

private lemma evalLin_sumLin_nonneg (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (coeffs : List (Nat × Nat)) :
    0 ≤ evalLin (sumLin G coeffs) z0 z1 z2 z3 z4 z5 :=
  evalLin_foldl_sumLin G z0 z1 z2 z3 z4 z5 hG coeffs zeroV7 (by rw [evalLin_zero])

private lemma evalPoly2_foldl_sumHandelman (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (hs : List (Nat × Nat × Nat)) (acc : V28)
    (hacc : 0 ≤ evalPoly2 acc z0 z1 z2 z3 z4 z5) :
    0 ≤ evalPoly2 (hs.foldl (fun a ijc => addV28 a (scaleV28 (ijc.2.2 : ℤ) (prodV7 (G.getD ijc.1 zeroV7) (G.getD ijc.2.1 zeroV7)))) acc) z0 z1 z2 z3 z4 z5 := by
  induction hs generalizing acc with
  | nil => exact hacc
  | cons ijc rest ih =>
    apply ih; rw [evalPoly2_add, evalPoly2_scale, evalPoly2_prod]
    have h1 := evalLin_getD_nonneg G z0 z1 z2 z3 z4 z5 hG ijc.1
    have h2 := evalLin_getD_nonneg G z0 z1 z2 z3 z4 z5 hG ijc.2.1
    have h3 : (0 : ℚ) ≤ ((ijc.2.2 : ℤ) : ℚ) := by positivity
    exact add_nonneg hacc (mul_nonneg h3 (mul_nonneg h1 h2))

private lemma evalPoly2_sumHandelman_nonneg (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (hs : List (Nat × Nat × Nat)) :
    0 ≤ evalPoly2 (sumHandelman G hs) z0 z1 z2 z3 z4 z5 :=
  evalPoly2_foldl_sumHandelman G z0 z1 z2 z3 z4 z5 hG hs zeroV28 (by rw [evalPoly2_zero])

private lemma evalPoly2_foldl_sumSquares (z0 z1 z2 z3 z4 z5 : ℚ) (qs : List (V7 × Nat)) (acc : V28)
    (hacc : 0 ≤ evalPoly2 acc z0 z1 z2 z3 z4 z5) :
    0 ≤ evalPoly2 (qs.foldl (fun a lc => addV28 a (scaleV28 (lc.2 : ℤ) (prodV7 lc.1 lc.1))) acc) z0 z1 z2 z3 z4 z5 := by
  induction qs generalizing acc with
  | nil => exact hacc
  | cons lc rest ih =>
    apply ih; rw [evalPoly2_add, evalPoly2_scale, evalPoly2_prod]
    have h1 : (0 : ℚ) ≤ evalLin lc.1 z0 z1 z2 z3 z4 z5 * evalLin lc.1 z0 z1 z2 z3 z4 z5 := mul_self_nonneg _
    have h2 : (0 : ℚ) ≤ ((lc.2 : ℤ) : ℚ) := by positivity
    exact add_nonneg hacc (mul_nonneg h2 h1)

private lemma evalPoly2_sumSquares_nonneg (z0 z1 z2 z3 z4 z5 : ℚ) (qs : List (V7 × Nat)) :
    0 ≤ evalPoly2 (sumSquares qs) z0 z1 z2 z3 z4 z5 :=
  evalPoly2_foldl_sumSquares z0 z1 z2 z3 z4 z5 qs zeroV28 (by rw [evalPoly2_zero])

private lemma evalPoly2_sumNN_nonneg (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) (hs : List (Nat × Nat × Nat)) (qs : List (V7 × Nat)) :
    0 ≤ evalPoly2 (sumNN G hs qs) z0 z1 z2 z3 z4 z5 := by
  dsimp [sumNN]; rw [evalPoly2_add]
  exact add_nonneg (evalPoly2_sumHandelman_nonneg G z0 z1 z2 z3 z4 z5 hG hs) (evalPoly2_sumSquares_nonneg z0 z1 z2 z3 z4 z5 qs)

private lemma evalPoly2_sumPreObj_foldl (G : List V7) (cuts : List CutCert) (z0 z1 z2 z3 z4 z5 : ℚ) (acc : V28) :
    evalPoly2 ((precompCuts G cuts).foldl (fun a pc => addV28 a pc.uvT) acc) z0 z1 z2 z3 z4 z5 =
      evalPoly2 acc z0 z1 z2 z3 z4 z5 +
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (vec1000T c.Tm) z0 z1 z2 z3 z4 z5)).sum := by
  induction cuts generalizing acc with
  | nil => simp [precompCuts]
  | cons c rest ih =>
    simp only [precompCuts, List.map_cons, List.foldl_cons, List.sum_cons] at ih ⊢
    rw [ih, evalPoly2_add, evalPoly2_prod]; ring

private lemma evalPoly2_sumPreObj (G : List V7) (cuts : List CutCert) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (sumPreObj (precompCuts G cuts)) z0 z1 z2 z3 z4 z5 =
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (vec1000T c.Tm) z0 z1 z2 z3 z4 z5)).sum := by
  dsimp [sumPreObj]; rw [evalPoly2_sumPreObj_foldl, evalPoly2_zero, zero_add]

private lemma evalPoly2_sumPreEdge_foldl (G : List V7) (cuts : List CutCert) (i j : Nat) (z0 z1 z2 z3 z4 z5 : ℚ) (acc : V28) :
    evalPoly2 ((precompCuts G cuts).foldl (fun a pc =>
        if bitOn pc.Sm i && bitOn pc.Sm j then addV28 a pc.uvT
        else if (bitOn pc.Sm i && bitOn pc.Tm j) || (bitOn pc.Sm j && bitOn pc.Tm i) then addV28 a pc.uvS
        else a) acc) z0 z1 z2 z3 z4 z5 =
      evalPoly2 acc z0 z1 z2 z3 z4 z5 +
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (ceV7 c.Sm c.Tm i j) z0 z1 z2 z3 z4 z5)).sum := by
  induction cuts generalizing acc with
  | nil => simp [precompCuts]
  | cons c rest ih =>
    simp only [precompCuts, List.map_cons, List.foldl_cons, List.sum_cons] at ih ⊢
    rw [ih]; dsimp [ceV7]
    split_ifs
    · rw [evalPoly2_add, evalPoly2_prod]; ring
    · rw [evalPoly2_add, evalPoly2_prod]; ring
    · rw [evalLin_zero]; ring

private lemma evalPoly2_sumPreEdge (G : List V7) (cuts : List CutCert) (i j : Nat) (z0 z1 z2 z3 z4 z5 : ℚ) :
    evalPoly2 (sumPreEdge (precompCuts G cuts) i j) z0 z1 z2 z3 z4 z5 =
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (ceV7 c.Sm c.Tm i j) z0 z1 z2 z3 z4 z5)).sum := by
  dsimp [sumPreEdge]; rw [evalPoly2_sumPreEdge_foldl, evalPoly2_zero, zero_add]

private lemma sum_map_swap {α β : Type*} (l1 : List α) (l2 : List β) (f : α → β → ℚ) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum =
    (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]; clear ih
    induction l2 with
    | nil => simp
    | cons b bs ih2 => simp only [List.map_cons, List.sum_cons]; linarith

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℚ) (f : α → ℚ) :
    c * (l.map f).sum = (l.map (fun a => c * f a)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma list_sum_map_mul_right {α : Type*} (l : List α) (f : α → ℚ) (c : ℚ) :
    (l.map f).sum * c = (l.map (fun a => f a * c)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

private lemma checkEdgeCerts_sound (G : List V7) (M_alpha : Nat) (betaPoly : V28) (mu4 mu5 mu6 : Nat)
    (cuts : List CutCert) (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (es : List (Nat × Nat × ℤ)) (cs : List (List (Nat × Nat × Nat) × List (V7 × Nat)))
    (hchk : checkEdgeCerts G M_alpha betaPoly mu4 mu5 mu6 (precompCuts G cuts) es cs = true) :
    (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
      (es.map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)).sum ≤
    (1000000 : ℚ) * (M_alpha : ℚ) * (es.map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
    evalPoly2 betaPoly z0 z1 z2 z3 z4 z5 * (es.map (fun e => Efn e.1 e.2.1)).sum +
    (1000000 : ℚ) * (mu4 : ℚ) * (es.map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum +
    (1000000 : ℚ) * (mu5 : ℚ) * (es.map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum +
    (1000000 : ℚ) * (mu6 : ℚ) * (es.map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum := by
  have hswap : (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
      (es.map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)).sum =
      (es.map (fun e =>
        (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5)).sum *
          Efn e.1 e.2.1)).sum := by
    have h1 : ∀ c ∈ cuts, evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
        (es.map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum =
        (es.map (fun e => (evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5) * Efn e.1 e.2.1)).sum := by
      intro c _; rw [list_sum_map_mul_left]; refine congrArg List.sum (List.map_congr_left fun e _ => (mul_assoc _ _ _).symm)
    rw [List.map_congr_left h1, sum_map_swap]
    exact congrArg List.sum (List.map_congr_left fun e _ => (list_sum_map_mul_right cuts _ _).symm)
  rw [hswap]; clear hswap
  induction es generalizing cs with
  | nil => cases cs <;> simp [checkEdgeCerts] at hchk ⊢
  | cons e rest ih =>
    cases cs with
    | nil => simp [checkEdgeCerts] at hchk
    | cons ec restc =>
      rcases e with ⟨i, j, we⟩; rcases ec with ⟨h_e, sq_e⟩
      simp only [checkEdgeCerts, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hsimp, hrest⟩
      have hih := ih restc hrest
      have hHnn := evalPoly2_sumNN_nonneg G z0 z1 z2 z3 z4 z5 hG h_e sq_e
      have hRnn := evalPoly2_of_isSimplexNN _ z0 z1 z2 z3 z4 z5 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hsimp
      rw [evalPoly2_sub, evalPoly2_sub, evalPoly2_add, evalPoly2_const, evalPoly2_sumPreEdge] at hRnn
      have hmu_ite : ∀ (b : Bool) (m : Nat), ((if b then m else 0 : Nat) : ℚ) * Efn i j =
          (m : ℚ) * (if b then Efn i j else 0) := by intro b m; cases b <;> simp
      have hbound : (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
          evalLin (ceV7 c.Sm c.Tm i j) z0 z1 z2 z3 z4 z5)).sum ≤
          (we : ℚ) * 1000000 * (M_alpha : ℚ) + evalPoly2 betaPoly z0 z1 z2 z3 z4 z5 +
          1000000 * ((if i == 4 || j == 4 then mu4 else 0 : Nat) : ℚ) +
          1000000 * ((if i == 5 || j == 5 then mu5 else 0 : Nat) : ℚ) +
          1000000 * ((if i == 6 || j == 6 then mu6 else 0 : Nat) : ℚ) := by
        push_cast at hRnn ⊢; linarith only [hRnn, hHnn]
      have hmul := mul_le_mul_of_nonneg_right hbound (hE_nn i j)
      simp only [List.map_cons, List.sum_cons]
      have h4 := hmu_ite (i == 4 || j == 4) mu4
      have h5 := hmu_ite (i == 5 || j == 5) mu5
      have h6 := hmu_ite (i == 6 || j == 6) mu6
      linarith only [hih, hmul, h4, h5, h6]

private lemma checkLeafCore_sound (isSmall : Bool) (targetNum : ℤ)
    (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf isSmall).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000)
    (heA4 : ((edgesOf isSmall).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA5 : ((edgesOf isSmall).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA6 : ((edgesOf isSmall).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask isSmall Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
      0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
      evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * ((edgesOf isSmall).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)
    (G : List V7) (hG0 : G.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (M_alpha : Nat) (beta_h : List (Nat × Nat × Nat)) (beta_sq : List (V7 × Nat))
    (mu4 mu5 mu6 : Nat) (cuts : List CutCert)
    (obj_h : List (Nat × Nat × Nat)) (obj_sq : List (V7 × Nat))
    (edge_certs : List (List (Nat × Nat × Nat) × List (V7 × Nat)))
    (hchk : checkLeafCore isSmall targetNum G M_alpha beta_h beta_sq mu4 mu5 mu6 cuts obj_h obj_sq edge_certs = true) :
    (targetNum : ℚ) / 100000 ≤
      ((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  simp only [checkLeafCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hMpos, hcuts⟩, hobj⟩, hedges⟩
  have hM_q : (0 : ℚ) < (M_alpha : ℚ) := by exact_mod_cast hMpos
  have hsum_cuts :
      (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (vec1000T c.Tm) z0 z1 z2 z3 z4 z5)).sum ≤
      50 * (cuts.map (fun c => evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
        ((edgesOf isSmall).map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)).sum := by
    have hpoint : ∀ c ∈ cuts,
        evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 * evalLin (vec1000T c.Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * (evalLin (sumLin G c.alpha) z0 z1 z2 z3 z4 z5 *
          ((edgesOf isSmall).map (fun e => evalLin (ceV7 c.Sm c.Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum) := by
      intro c hc
      have hcv := hcuts c hc
      simp only [checkCutValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcv
      rcases hcv with ⟨⟨⟨⟨⟨hdisj_m, hind_m⟩, hdS⟩, hdST⟩, hfS⟩, hfST⟩
      have hSnn : 0 ≤ evalLin (vec500m1000S c.Sm) z0 z1 z2 z3 z4 z5 := by
        have h1 := evalLin_sumLin_nonneg G z0 z1 z2 z3 z4 z5 hG c.fS
        rw [hfS, evalLin_scale] at h1
        exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hdS)
      have hSTnn : 0 ≤ evalLin (vec1000STm500 c.Sm c.Tm) z0 z1 z2 z3 z4 z5 := by
        have h1 := evalLin_sumLin_nonneg G z0 z1 z2 z3 z4 z5 hG c.fST
        rw [hfST, evalLin_scale] at h1
        exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hdST)
      have hcs := hcut_sound c.Sm c.Tm (by simp [hdisj_m]) hind_m hSnn hSTnn
      have hu := evalLin_sumLin_nonneg G z0 z1 z2 z3 z4 z5 hG c.alpha
      have hm := mul_le_mul_of_nonneg_left hcs hu
      linarith only [hm]
    clear hcuts hobj hedges
    induction cuts with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hpoint c (List.mem_cons_self ..)
      have h2 := ih (fun c' hc' => hpoint c' (List.mem_cons_of_mem _ hc'))
      linarith only [h1, h2]
  let betaPoly := sumNN G beta_h beta_sq
  have hedge_b := checkEdgeCerts_sound G M_alpha betaPoly mu4 mu5 mu6 cuts z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hG hE_nn (edgesOf isSmall) edge_certs hedges
  have hbeta_nn : 0 ≤ evalPoly2 betaPoly z0 z1 z2 z3 z4 z5 := evalPoly2_sumNN_nonneg G z0 z1 z2 z3 z4 z5 hG beta_h beta_sq
  have hmu4_nn : (0 : ℚ) ≤ (mu4 : ℚ) := by positivity
  have hmu5_nn : (0 : ℚ) ≤ (mu5 : ℚ) := by positivity
  have hmu6_nn : (0 : ℚ) ≤ (mu6 : ℚ) := by positivity
  have hb_eV := mul_le_mul_of_nonneg_left heV_hi (by positivity : (0 : ℚ) ≤ 100000 * evalPoly2 betaPoly z0 z1 z2 z3 z4 z5)
  have hb_A4 := mul_le_mul_of_nonneg_left heA4 (by positivity : (0 : ℚ) ≤ 100000 * 1000000 * (mu4 : ℚ))
  have hb_A5 := mul_le_mul_of_nonneg_left heA5 (by positivity : (0 : ℚ) ≤ 100000 * 1000000 * (mu5 : ℚ))
  have hb_A6 := mul_le_mul_of_nonneg_left heA6 (by positivity : (0 : ℚ) ≤ 100000 * 1000000 * (mu6 : ℚ))
  have hHobj := evalPoly2_sumNN_nonneg G z0 z1 z2 z3 z4 z5 hG obj_h obj_sq
  have hRobj := evalPoly2_of_isSimplexNN _ z0 z1 z2 z3 z4 z5 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hobj
  rw [evalPoly2_sub, evalPoly2_sub, evalPoly2_add, evalPoly2_add, evalPoly2_add,
    evalPoly2_add, evalPoly2_add, evalPoly2_scale, evalPoly2_scale, evalPoly2_scale,
    evalPoly2_scale, evalPoly2_scale, evalPoly2_scale, evalPoly2_const,
    evalPoly2_sumPreObj, evalPoly2_prod, evalPoly2_prod,
    evalPoly2_prod, evalPoly2_prod, hG0] at hRobj
  have hG0_ev : evalLin ⟨1000, 0, 0, 0, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 = 1000 := by simp [evalLin]
  rw [hG0_ev] at hRobj
  push_cast at hRobj
  have hcomb : (targetNum : ℚ) * 1000000 * (M_alpha : ℚ) ≤
      100000 * 1000000 * (M_alpha : ℚ) *
        (((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
         (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000)) := by
    linarith only [hsum_cuts, hedge_b, hb_eV, hb_A4, hb_A5, hb_A6, hHobj, hRobj]
  have hscale_pos : (0 : ℚ) < 100000 * 1000000 * (M_alpha : ℚ) := by positivity
  have hfin := div_le_div_of_nonneg_right hcomb hscale_pos.le
  have hL : (targetNum : ℚ) * 1000000 * (M_alpha : ℚ) / (100000 * 1000000 * (M_alpha : ℚ)) =
      (targetNum : ℚ) / 100000 := by field_simp [hM_q.ne']
  have hR : 100000 * 1000000 * (M_alpha : ℚ) *
        (((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
         (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000)) /
        (100000 * 1000000 * (M_alpha : ℚ)) =
        ((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
        (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by field_simp [hM_q.ne']
  linarith only [hfin, hL, hR]

private lemma checkLeafNats_sound (isSmall : Bool) (targetNum : ℤ)
    (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf isSmall).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000)
    (heA4 : ((edgesOf isSmall).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA5 : ((edgesOf isSmall).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA6 : ((edgesOf isSmall).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask isSmall Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
      0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
      evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * ((edgesOf isSmall).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)
    (G : List V7) (hG0 : G.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (xs : List Nat) (hchk : checkLeafNats isSmall targetNum G xs = true) :
    (targetNum : ℚ) / 100000 ≤
      ((edgesOf isSmall).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  unfold checkLeafNats at hchk
  rcases xs with _ | ⟨M_alpha, _ | ⟨mu4, _ | ⟨mu5, _ | ⟨mu6, _ | ⟨nSq, r0⟩⟩⟩⟩⟩
  · simp at hchk
  · simp at hchk
  · simp at hchk
  · simp at hchk
  · simp at hchk
  · dsimp only at hchk
    rcases h1 : (takeN nSq r0).2 with _ | ⟨nFS, r2⟩
    · rw [h1] at hchk; simp at hchk
    · rw [h1] at hchk; dsimp only at hchk
      rcases h2 : (decFStbl nFS r2).2 with _ | ⟨nBH, r4⟩
      · rw [h2] at hchk; simp at hchk
      · rw [h2] at hchk; dsimp only at hchk
        rcases h3 : (decH nBH r4).2 with _ | ⟨nBS, r6⟩
        · rw [h3] at hchk; simp at hchk
        · rw [h3] at hchk; dsimp only at hchk
          rcases h4 : (decSq ((takeN nSq r0).1.map unpackV7) nBS r6).2 with _ | ⟨nCuts, r8⟩
          · rw [h4] at hchk; simp at hchk
          · rw [h4] at hchk; dsimp only at hchk
            rcases h5 : (decCuts (decFStbl nFS r2).1 nCuts r8).2 with _ | ⟨nOH, r10⟩
            · rw [h5] at hchk; simp at hchk
            · rw [h5] at hchk; dsimp only at hchk
              rcases h6 : (decH nOH r10).2 with _ | ⟨nOS, r12⟩
              · rw [h6] at hchk; simp at hchk
              · rw [h6] at hchk; dsimp only at hchk
                exact checkLeafCore_sound isSmall targetNum z0 z1 z2 z3 z4 z5 Efn
                  hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound
                  G hG0 hG M_alpha _ _ mu4 mu5 mu6 _ _ _ _ hchk

private lemma split_step (hp : V7) (G : List V7) (z0 z1 z2 z3 z4 z5 : ℚ)
    (hG0 : G.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩)
    (hG : ∀ g ∈ G, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) {P : Prop}
    (hpos : 0 ≤ evalLin hp z0 z1 z2 z3 z4 z5 →
            (G ++ [hp]).getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ →
            (∀ g ∈ G ++ [hp], 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) → P)
    (hneg : 0 ≤ evalLin (negV7 hp) z0 z1 z2 z3 z4 z5 →
            (G ++ [negV7 hp]).getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ →
            (∀ g ∈ G ++ [negV7 hp], 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) → P) : P := by
  rcases le_total 0 (evalLin hp z0 z1 z2 z3 z4 z5) with hp_nn | hn_le
  · refine hpos hp_nn ?_ ?_
    · cases G with | nil => simp [zeroV7] at hG0 | cons g gs => simpa using hG0
    · intro g hg; simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl; exact hG g hg; exact hp_nn
  · have hneg_nn : 0 ≤ evalLin (negV7 hp) z0 z1 z2 z3 z4 z5 := by rw [evalLin_neg]; linarith only [hn_le]
    refine hneg hneg_nn ?_ ?_
    · cases G with | nil => simp [zeroV7] at hG0 | cons g gs => simpa using hG0
    · intro g hg; simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl; exact hG g hg; exact hneg_nn

/- ## Section 4: 7-Cell Bridge and `seven_cell_contradiction` -/

private def baseFacets : List V7 :=
  [⟨1000, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1000, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1000, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1000, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1000, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1000, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1000⟩, ⟨1000, -1000, -1000, -1000, -1000, -1000, -1000⟩, ⟨922, -1000, -1000, -1000, 0, -1000, -1000⟩, ⟨-814, 1000, 1000, 1000, 0, 1000, 1000⟩, ⟨-252, 1000, 0, 0, 0, 0, 0⟩, ⟨313, -1000, 0, 0, 0, 0, 0⟩, ⟨89, 2000, -1000, -1000, 0, -1000, -1000⟩, ⟨67, -2000, 1000, 1000, 0, 1000, 1000⟩, ⟨-252, 0, 1000, 0, 0, 1000, 0⟩, ⟨313, 0, -1000, 0, 0, -1000, 0⟩, ⟨89, -1000, 2000, -1000, 0, 2000, -1000⟩, ⟨67, 1000, -2000, 1000, 0, -2000, 1000⟩, ⟨-252, 0, 0, 1000, 0, 0, 1000⟩, ⟨313, 0, 0, -1000, 0, 0, -1000⟩, ⟨89, -1000, -1000, 2000, 0, -1000, 2000⟩, ⟨67, 1000, 1000, -2000, 0, 1000, -2000⟩, ⟨782, -1000, -1000, -1000, -1000, 0, 0⟩, ⟨-715, 1000, 1000, 1000, 1000, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1000, -1000⟩]

private def initFacets : List V7 :=
  baseFacets ++ [⟨-500, 1000, 1000, 0, 1000, 0, 0⟩]

private lemma induce_biUnion_indep_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin 7 → Finset V)
    (hdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j))
    (hind : ∀ i : Fin 7, G.IsIndepSet (P i : Set V))
    (Sm : Nat) :
    let S : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Sm i.val then P i else ∅)
    (G.induce (S : Set V)).edgeSet.ncard =
      ∑ i : Fin 7, ∑ j : Fin 7,
        if i.val < j.val ∧ bitOn Sm i.val = true ∧ bitOn Sm j.val = true then crossEdges G (P i) (P j) else 0 := by
  intro S
  -- Prove by induction on prefix k ≤ 7 of Fin 7!
  let cell : ℕ → Finset V := fun i => if h : i < 7 then (if bitOn Sm i then P ⟨i, h⟩ else ∅) else ∅
  have hcell_ind : ∀ i, G.IsIndepSet (cell i : Set V) := by
    intro i; dsimp [cell]
    split_ifs with h1 h2
    · exact hind ⟨i, h1⟩
    · intro x hx; simp at hx
    · intro x hx; simp at hx
  have hcell_disj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j) := by
    intro i j hij; dsimp [cell]
    split_ifs with h1 h2 h3 h4
    · exact hdisj ⟨i, h1⟩ ⟨j, h3⟩ (fun h => hij (congrArg Fin.val h))
    all_goals simp
  have hpref : ∀ k ≤ 7,
      (G.induce (((Finset.range k).biUnion cell : Finset V) : Set V)).edgeSet.ncard =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        if i < j then crossEdges G (cell i) (cell j) else 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.biUnion_empty, Finset.coe_empty, Finset.sum_empty]
      rw [Set.ncard_eq_zero]; ext e; simp only [Set.mem_empty_iff_false, iff_false]; intro he
      rcases e with ⟨⟨x, hx⟩, _⟩; simp at hx
    | succ k ih =>
      have ih' := ih (by omega)
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
      have hd : Disjoint ((Finset.range k).biUnion cell) (cell k) := by
        rw [Finset.disjoint_biUnion_left]; intro i hi
        exact hcell_disj i k (by simp only [Finset.mem_range] at hi; omega)
      rw [induce_union_indep_right_edge_ncard G _ _ hd (hcell_ind k), ih']
      have hcr : crossEdges G ((Finset.range k).biUnion cell) (cell k) =
          ∑ i ∈ Finset.range k, crossEdges G (cell i) (cell k) := by
        have hcr_m : ∀ m, (∀ i < m, Disjoint (cell i) (cell k)) →
            crossEdges G ((Finset.range m).biUnion cell) (cell k) =
            ∑ i ∈ Finset.range m, crossEdges G (cell i) (cell k) := by
          intro m; induction m with
          | zero => intro _; simp [crossEdges_empty_left]
          | succ m ihm =>
            intro hdm
            rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
            have hd' : Disjoint (cell m) ((Finset.range m).biUnion cell) := by
              rw [Finset.disjoint_biUnion_right]; intro i hi
              exact hcell_disj m i (by simp only [Finset.mem_range] at hi; omega)
            rw [crossEdges_union_left G _ _ _ hd', ihm (fun i hi => hdm i (by omega))]
        exact hcr_m k (fun i hi => hcell_disj i k (by omega))
      rw [hcr]
      rw [Finset.sum_insert Finset.notMem_range_self]
      have h0 : ∑ j ∈ insert k (Finset.range k), (if k < j then crossEdges G (cell k) (cell j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_insert, Finset.mem_range] at hj
        split_ifs with hlt <;> omega
      rw [h0, zero_add]
      have hstep : ∑ i ∈ Finset.range k, ∑ j ∈ insert k (Finset.range k),
          (if i < j then crossEdges G (cell i) (cell j) else 0) =
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if i < j then crossEdges G (cell i) (cell j) else 0) +
          ∑ i ∈ Finset.range k, crossEdges G (cell i) (cell k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_insert Finset.notMem_range_self]
        simp only [Finset.mem_range] at hi
        rw [if_pos hi, add_comm]
      linarith
  have hS_eq : S = (Finset.range 7).biUnion cell := by
    ext w; simp only [S, cell, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i.val, i.isLt, by simpa [i.isLt] using hi⟩
    · rintro ⟨i, hi, hw⟩; exact ⟨⟨i, hi⟩, by simpa [hi] using hw⟩
  rw [hS_eq, hpref 7 (le_refl 7)]
  have hL : ∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7, (if i < j then crossEdges G (cell i) (cell j) else 0) =
      ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ bitOn Sm i.val = true ∧ bitOn Sm j.val = true then crossEdges G (P i) (P j) else 0 := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [dif_pos hi, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [dif_pos hj]
    dsimp [cell]
    rw [dif_pos hi, dif_pos hj]
    by_cases h1 : i < j <;> by_cases h2 : bitOn Sm i = true <;> by_cases h3 : bitOn Sm j = true <;>
      simp [h1, h2, h3, crossEdges_empty_left, crossEdges_empty_right]
  exact hL

private lemma crossEdges_biUnion_disj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Fin 7 → Finset V)
    (hdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j))
    (Sm Tm : Nat) (hST_disj : (Sm &&& Tm == 0) = true) :
    let S : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Sm i.val then P i else ∅)
    let T : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Tm i.val then P i else ∅)
    crossEdges G S T =
      ∑ i : Fin 7, ∑ j : Fin 7,
        if i.val < j.val ∧ ((bitOn Sm i.val = true ∧ bitOn Tm j.val = true) ∨ (bitOn Sm j.val = true ∧ bitOn Tm i.val = true))
        then crossEdges G (P i) (P j) else 0 := by
  intro S T
  have hbit_disj : ∀ i : Fin 7, ¬ (bitOn Sm i.val = true ∧ bitOn Tm i.val = true) := by
    intro i ⟨h1, h2⟩
    simp only [beq_iff_eq] at hST_disj
    simp only [bitOn, beq_iff_eq] at h1 h2
    have h0 : ((Sm &&& Tm) >>> i.val) &&& 1 = 0 := by rw [hST_disj]; simp
    have hland : ((Sm &&& Tm) >>> i.val) &&& 1 = ((Sm >>> i.val) &&& 1) &&& ((Tm >>> i.val) &&& 1) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_shiftRight]
      cases Sm.testBit (i.val + k) <;> cases Tm.testBit (i.val + k) <;> cases (1 : Nat).testBit k <;> rfl
    rw [hland, h1, h2] at h0; exact absurd h0 (by decide)
  have hsum_biU_l : ∀ (s : Finset (Fin 7)) (f : Fin 7 → Finset V) (B : Finset V),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) →
      crossEdges G (s.biUnion f) B = ∑ i ∈ s, crossEdges G (f i) B := by
    intro s f B hd
    induction s using Finset.induction_on with
    | empty => simp [crossEdges_empty_left]
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hda : Disjoint (f a) (s.biUnion f) := by
        rw [Finset.disjoint_biUnion_right]; intro j hj
        exact hd a (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
      rw [crossEdges_union_left G _ _ _ hda, ih (fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]
  have hsum_biU_r : ∀ (A : Finset V) (s : Finset (Fin 7)) (f : Fin 7 → Finset V),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) →
      crossEdges G A (s.biUnion f) = ∑ i ∈ s, crossEdges G A (f i) := by
    intro A s f hd
    rw [crossEdges_comm, hsum_biU_l s f A hd]
    exact Finset.sum_congr rfl fun i _ => crossEdges_comm G _ _
  have hd_S : ∀ i ∈ (Finset.univ : Finset (Fin 7)), ∀ j ∈ (Finset.univ : Finset (Fin 7)), i ≠ j →
      Disjoint (if bitOn Sm i.val then P i else ∅) (if bitOn Sm j.val then P j else ∅) := by
    intro i _ j _ hij; split_ifs <;> simp [hdisj i j hij]
  have hd_T : ∀ i ∈ (Finset.univ : Finset (Fin 7)), ∀ j ∈ (Finset.univ : Finset (Fin 7)), i ≠ j →
      Disjoint (if bitOn Tm i.val then P i else ∅) (if bitOn Tm j.val then P j else ∅) := by
    intro i _ j _ hij; split_ifs <;> simp [hdisj i j hij]
  have hexp : crossEdges G S T = ∑ i : Fin 7, ∑ j : Fin 7,
      if bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0 := by
    dsimp [S, T]
    rw [hsum_biU_l _ _ _ hd_S]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum_biU_r _ _ _ hd_T]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : bitOn Sm i.val = true <;> by_cases h2 : bitOn Tm j.val = true <;>
      simp [h1, h2, crossEdges_empty_left, crossEdges_empty_right]
  rw [hexp]
  -- Split (i, j) into i < j and j < i (i = j impossible by hbit_disj), swap (i, j) in j < i using crossEdges_comm!
  have hsplit : ∑ i : Fin 7, ∑ j : Fin 7, (if bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0) =
      (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0) +
      (∑ i : Fin 7, ∑ j : Fin 7, if j.val < i.val ∧ bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · by_cases h : bitOn Sm i.val = true ∧ bitOn Tm j.val = true <;> simp [hlt, h, Nat.not_lt_of_gt hlt]
    · have hij : i = j := Fin.ext heq
      subst hij
      have hno := hbit_disj i
      simp [hno]
    · by_cases h : bitOn Sm i.val = true ∧ bitOn Tm j.val = true <;> simp [hgt, h, Nat.not_lt_of_gt hgt]
  rw [hsplit, Finset.sum_comm (f := fun i j : Fin 7 => if j.val < i.val ∧ bitOn Sm i.val = true ∧ bitOn Tm j.val = true then crossEdges G (P i) (P j) else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.val < j.val
  · by_cases h1 : bitOn Sm i.val = true ∧ bitOn Tm j.val = true <;>
    by_cases h2 : bitOn Sm j.val = true ∧ bitOn Tm i.val = true
    · exact absurd ⟨h1.1, h2.2⟩ (hbit_disj i)
    · simp [hlt, h1, h2]
    · simp [hlt, h1, h2, crossEdges_comm G (P j) (P i)]
    · simp [hlt, h1, h2]
  · simp [hlt]



private lemma evalLin_div_nonneg_iff (v : V7) {N : ℕ} (hN : 0 < N) (a0 a1 a2 a3 a4 a5 : ℕ) :
    0 ≤ evalLin v ((a0 : ℚ) / N) ((a1 : ℚ) / N) ((a2 : ℚ) / N) ((a3 : ℚ) / N) ((a4 : ℚ) / N) ((a5 : ℚ) / N) ↔
    (0 : ℤ) ≤ v.c0 * (N : ℤ) + v.c1 * (a0 : ℤ) + v.c2 * (a1 : ℤ) + v.c3 * (a2 : ℤ) +
      v.c4 * (a3 : ℤ) + v.c5 * (a4 : ℤ) + v.c6 * (a5 : ℤ) := by
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hmul : evalLin v ((a0 : ℚ) / N) ((a1 : ℚ) / N) ((a2 : ℚ) / N) ((a3 : ℚ) / N) ((a4 : ℚ) / N) ((a5 : ℚ) / N) * (N : ℚ) =
      ((v.c0 * (N : ℤ) + v.c1 * (a0 : ℤ) + v.c2 * (a1 : ℤ) + v.c3 * (a2 : ℤ) +
        v.c4 * (a3 : ℤ) + v.c5 * (a4 : ℤ) + v.c6 * (a5 : ℤ) : ℤ) : ℚ) := by
    dsimp only [evalLin]; field_simp [hNq.ne']; push_cast; ring
  constructor
  · intro h; have h1 := mul_nonneg h hNq.le; rw [hmul] at h1; exact_mod_cast h1
  · intro h
    have h1 : (0 : ℚ) ≤ evalLin v ((a0 : ℚ) / N) ((a1 : ℚ) / N) ((a2 : ℚ) / N) ((a3 : ℚ) / N) ((a4 : ℚ) / N) ((a5 : ℚ) / N) * (N : ℚ) := by
      rw [hmul]; exact_mod_cast h
    exact nonneg_of_mul_nonneg_left h1 hNq

private lemma sum_fin7_lt (g : Nat → Nat → ℚ) :
    (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then g i.val j.val else 0) =
    g 0 1 + g 0 2 + g 0 3 + g 0 4 + g 0 5 + g 0 6 +
    g 1 2 + g 1 3 + g 1 4 + g 1 5 + g 1 6 +
    g 2 3 + g 2 4 + g 2 5 + g 2 6 +
    g 3 4 + g 3 5 + g 3 6 +
    g 4 5 + g 4 6 + g 5 6 := by
  have hrow : ∀ k : Nat, (∑ j : Fin 7, if k < j.val then g k j.val else 0) =
      (if k < 0 then g k 0 else 0) + (if k < 1 then g k 1 else 0) + (if k < 2 then g k 2 else 0) +
      (if k < 3 then g k 3 else 0) + (if k < 4 then g k 4 else 0) + (if k < 5 then g k 5 else 0) +
      (if k < 6 then g k 6 else 0) := fun k => by rw [Fin.sum_univ_seven]; rfl
  rw [Fin.sum_univ_seven]
  change (∑ j : Fin 7, if 0 < j.val then g 0 j.val else 0) +
         (∑ j : Fin 7, if 1 < j.val then g 1 j.val else 0) +
         (∑ j : Fin 7, if 2 < j.val then g 2 j.val else 0) +
         (∑ j : Fin 7, if 3 < j.val then g 3 j.val else 0) +
         (∑ j : Fin 7, if 4 < j.val then g 4 j.val else 0) +
         (∑ j : Fin 7, if 5 < j.val then g 5 j.val else 0) +
         (∑ j : Fin 7, if 6 < j.val then g 6 j.val else 0) = _
  rw [hrow 0, hrow 1, hrow 2, hrow 3, hrow 4, hrow 5, hrow 6]
  norm_num; abel

private lemma sum_fin7_eq_edgesOf (Efn f : Nat → Nat → ℚ)
    (hz0 : Efn 1 4 = 0) (hz1 : Efn 2 5 = 0)
    (hz2 : Efn 3 6 = 0)
    (hz3 : Efn 4 5 = 0) (hz4 : Efn 4 6 = 0) (hz5 : Efn 5 6 = 0) :
    (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then f i.val j.val * Efn i.val j.val else 0) =
    ((edgesOf false).map (fun e => f e.1 e.2.1 * Efn e.1 e.2.1)).sum := by
  rw [sum_fin7_lt (fun i j => f i j * Efn i j)]
  simp only [edgesOf, Bool.false_eq_true, ↓reduceIte,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    hz0, hz1, hz2, hz3, hz4, hz5, mul_zero, zero_add, add_zero]
  abel

private lemma baseFacets_nonneg (z0 z1 z2 z3 z4 z5 z6 : ℚ)
    (hz_sum : z0 + z1 + z2 + z3 + z4 + z5 + z6 = 1)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5) (hz6 : 0 ≤ z6)
    (hC3_lo : (78 : ℚ) / 1000 ≤ z3 + z6)
    (hC3_hi : z3 + z6 ≤ 186 / 1000)
    (h0 : (252 : ℚ) / 1000 ≤ z0 ∧ z0 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z0) + (z3 + z6) ∧
      3 * (z0) + (z3 + z6) ≤ 1067 / 1000)
    (h1 : (252 : ℚ) / 1000 ≤ z1 + z4 ∧ z1 + z4 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z1 + z4) + (z3 + z6) ∧
      3 * (z1 + z4) + (z3 + z6) ≤ 1067 / 1000)
    (h2 : (252 : ℚ) / 1000 ≤ z2 + z5 ∧ z2 + z5 ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * (z2 + z5) + (z3 + z6) ∧
      3 * (z2 + z5) + (z3 + z6) ≤ 1067 / 1000)
    (ha_lo : (218 : ℚ) / 1000 ≤ z4 + z5 + z6) (ha_hi : z4 + z5 + z6 ≤ 285 / 1000)
    (hsym : z5 ≤ z4) :
    ∀ g ∈ baseFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5 := by
  rcases h0 with ⟨h0a, h0b, h0c, h0d⟩
  rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
  rcases h2 with ⟨h2a, h2b, h2c, h2d⟩
  intro g hg
  simp only [baseFacets, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [evalLin]; norm_num
  · simp only [evalLin]; norm_num; linarith only [hz0]
  · simp only [evalLin]; norm_num; linarith only [hz1]
  · simp only [evalLin]; norm_num; linarith only [hz2]
  · simp only [evalLin]; norm_num; linarith only [hz3]
  · simp only [evalLin]; norm_num; linarith only [hz4]
  · simp only [evalLin]; norm_num; linarith only [hz5]
  · simp only [evalLin]; norm_num; linarith only [hz6, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [hC3_lo, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [hC3_hi, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h0a, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h0b, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h0c, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h0d, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h1a, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h1b, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h1c, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h1d, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h2a, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h2b, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h2c, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [h2d, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [ha_lo, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [ha_hi, hz_sum]
  · simp only [evalLin]; norm_num; linarith only [hsym]
  

private lemma aq_div_lhs (x n : ℚ) (hn : n ≠ 0) :
    (10000 : ℚ) * x / (10000 * n ^ 2) = x / n ^ 2 := by field_simp [hn]

private lemma aq_div_eq (a b n : ℚ) (hn : n ≠ 0) :
    a * (5068 * n - 10000 * b) / (10000 * n ^ 2) = (a / n) * (5068 / 10000 - b / n) := by
  field_simp [hn]

private lemma obj_lt_of_scaled (e1 e2 a n t : ℚ) (hn : 0 < n)
    (h : 100000 * (e1 + e2) + 20000 * n * a < t * n ^ 2) :
    (e1 + e2) / n ^ 2 + (1 / 5) * (a / n) < t / 100000 := by
  have hdiv := div_lt_div_of_pos_right h (show (0 : ℚ) < 100000 * n ^ 2 by positivity)
  have h1 : (100000 * (e1 + e2) + 20000 * n * a) / (100000 * n ^ 2) = (e1 + e2) / n ^ 2 + (1 / 5) * (a / n) := by
    field_simp [hn.ne']; ring
  have h2 : t * n ^ 2 / (100000 * n ^ 2) = t / 100000 := by field_simp [hn.ne']
  linarith only [hdiv, h1, h2]

set_option maxHeartbeats 800000 in
private lemma seven_cell_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (he11335 : 100000 * G.edgeSet.ncard < 11335 * Fintype.card V ^ 2)
    (col : G.Coloring (Fin 4)) (u : V) (hu_col : col u = 0)
    (hb_le : ∀ w : V, G.Adj u w → 10000 * ((G.neighborSet u).ncard + (G.neighborSet w).ncard) ≤ 5068 * Fintype.card V)
    (hC3_lo : 78 * Fintype.card V ≤ 1000 * ({w : V | col w = 3} : Set V).ncard)
    (hC3_hi : 1000 * ({w : V | col w = 3} : Set V).ncard ≤ 186 * Fintype.card V)
    (hCbig : ∀ k : Fin 4, k ≠ 3 →
      252 * Fintype.card V ≤ 1000 * ({w : V | col w = k} : Set V).ncard ∧
      1000 * ({w : V | col w = k} : Set V).ncard ≤ 313 * Fintype.card V ∧
      911 * Fintype.card V ≤ 1000 * (3 * ({w : V | col w = k} : Set V).ncard + ({w : V | col w = 3} : Set V).ncard) ∧
      1000 * (3 * ({w : V | col w = k} : Set V).ncard + ({w : V | col w = 3} : Set V).ncard) ≤ 1067 * Fintype.card V)
    (ha_lo : 218 * Fintype.card V ≤ 1000 * (G.neighborSet u).ncard)
    (ha_hi : 1000 * (G.neighborSet u).ncard ≤ 285 * Fintype.card V)
    (hsym : ({w : V | col w = 2 ∧ G.Adj u w} : Set V).ncard ≤ ({w : V | col w = 1 ∧ G.Adj u w} : Set V).ncard)
    (hobj_lt : 100000 * (G.edgeSet.ncard + (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard) + 20000 * Fintype.card V * (G.neighborSet u).ncard < 21618 * Fintype.card V ^ 2)
    (hIncl : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       (0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3))
    (hExcl_int : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       ¬ (0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 2))
    (hCert : ∀ (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ),
      0 ≤ z0 → 0 ≤ z1 → 0 ≤ z2 → 0 ≤ z3 → 0 ≤ z4 → 0 ≤ z5 → 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5 →
      (∀ i j, 0 ≤ Efn i j) →
      ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000 →
      ((edgesOf false).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      ((edgesOf false).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      ((edgesOf false).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
        (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000) →
      (∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask false Tm = true →
        0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
        0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
        evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
          50 * ((edgesOf false).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum) →
      (∀ g ∈ initFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5) →
      ¬ (0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩ z0 z1 z2 z3 z4 z5) →
      (21618 : ℚ) / 100000 ≤
        ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
        (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000)) :
    False := by
  let n : ℚ := Fintype.card V
  have hn_q : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have hn2_q : (0 : ℚ) < n ^ 2 := by positivity
  let Cf : Fin 4 → Finset V := fun k => Finset.univ.filter (fun w => col w = k)
  let Af : Finset V := Finset.univ.filter (fun w => G.Adj u w)
  have hAf_ind : G.IsIndepSet (Af : Set V) := by
    intro x hx y hy hne hxy
    simp only [Af, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hcl : G.IsNClique 3 ({u, x, y} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hx
        · exact hy
        · exact hx.symm
        · exact absurd rfl hab
        · exact hxy
        · exact hy.symm
        · exact hxy.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne]
        · simp [G.ne_of_adj hx, G.ne_of_adj hy]
    exact hTF _ hcl
  have hCf_ind : ∀ k : Fin 4, G.IsIndepSet (Cf k : Set V) := fun k x hx y hy _ hxy => by
    simp only [Cf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact col.valid hxy (hx.trans hy.symm)
  have hAf_ncard : (G.neighborSet u).ncard = #Af := by
    have heq : G.neighborSet u = (Af : Set V) := by ext w; simp [Af, SimpleGraph.mem_neighborSet]
    rw [heq, Set.ncard_coe_finset]
  have hCs_eq : ∀ k : Fin 4, ({w : V | col w = k} : Set V).ncard = #(Cf k) := by
    intro k; have heq : ({w : V | col w = k} : Set V) = (Cf k : Set V) := by ext w; simp [Cf]
    rw [heq, Set.ncard_coe_finset]
  let cellCol : Fin 7 → Fin 4 := fun i =>
    match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 2 | _ => 3
  let P : Fin 7 → Finset V := fun i =>
    if i.val < 4 then Cf (cellCol i) \ Af else Cf (cellCol i) ∩ Af
  have hP_sub_Cf : ∀ i : Fin 7, P i ⊆ Cf (cellCol i) := by
    intro i; dsimp [P]; split_ifs
    · exact Finset.sdiff_subset
    · exact Finset.inter_subset_left
  have hP_sub_Af : ∀ i : Fin 7, 4 ≤ i.val → P i ⊆ Af := by
    intro i hi; dsimp [P]; rw [if_neg (by omega)]; exact Finset.inter_subset_right
  have hP_ind : ∀ i : Fin 7, G.IsIndepSet (P i : Set V) := fun i x hx y hy hne hxy =>
    hCf_ind (cellCol i) (hP_sub_Cf i hx) (hP_sub_Cf i hy) hne hxy
  have hP_disj : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro w hwi hwj
    dsimp only [P] at hwi hwj
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · simp only [if_pos hi, if_pos hj, Finset.mem_sdiff, Cf, Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
      have hcc : cellCol i = cellCol j := hwi.1.symm.trans hwj.1
      exact hij (by revert hcc hi hj; fin_cases i <;> fin_cases j <;> decide)
    · simp only [if_pos hi, if_neg hj, Finset.mem_sdiff, Finset.mem_inter] at hwi hwj
      exact hwi.2 hwj.2
    · simp only [if_neg hi, if_pos hj, Finset.mem_sdiff, Finset.mem_inter] at hwi hwj
      exact hwj.2 hwi.2
    · simp only [if_neg hi, if_neg hj, Finset.mem_inter, Cf, Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
      have hcc : cellCol i = cellCol j := hwi.1.symm.trans hwj.1
      exact hij (by revert hcc hi hj; fin_cases i <;> fin_cases j <;> decide)
  have hAf_no_colu : ∀ w ∈ Af, col w ≠ 0 := by
    intro w hw hcw
    simp only [Af, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact col.valid hw (hu_col.trans hcw.symm)
  have hP_part : (Finset.univ : Finset (Fin 7)).biUnion P = Finset.univ := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hw : G.Adj u w
    · have hne := hAf_no_colu w (by simp [Af, hw])
      generalize hc : col w = k; fin_cases k
      · exact absurd hc hne
      · exact ⟨4, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨5, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨6, by simp [P, cellCol, Cf, Af, hc, hw]⟩
    · generalize hc : col w = k; fin_cases k
      · exact ⟨0, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨1, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨2, by simp [P, cellCol, Cf, Af, hc, hw]⟩
      · exact ⟨3, by simp [P, cellCol, Cf, Af, hc, hw]⟩
  let z : Fin 7 → ℚ := fun i => (#(P i) : ℚ) / n
  have hz_nn : ∀ i : Fin 7, 0 ≤ z i := fun i => by dsimp [z]; positivity
  have hz_sum : z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 = 1 := by
    have hcard : ∑ i : Fin 7, #(P i) = Fintype.card V := by
      have hc := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 7))) (t := P)
        (fun i _ j _ hij => hP_disj i j hij)
      rw [hP_part, Finset.card_univ] at hc; linarith only [hc]
    have hsum7 : ∑ i : Fin 7, #(P i) = #(P 0) + #(P 1) + #(P 2) + #(P 3) + #(P 4) + #(P 5) + #(P 6) := by
      simp [Fin.sum_univ_succ]; ring
    dsimp [z]; field_simp [hn_q.ne']
    have : (#(P 0) : ℚ) + #(P 1) + #(P 2) + #(P 3) + #(P 4) + #(P 5) + #(P 6) = n := by
      dsimp only [n]; exact_mod_cast (hsum7.symm.trans hcard)
    linarith only [this]
  have hCf_split : ∀ k : Fin 4, #(Cf k) = #(Cf k \ Af) + #(Cf k ∩ Af) := fun k => by rw [Finset.card_sdiff_add_card_inter]
  have hAf_split : #Af = #(P 4) + #(P 5) + #(P 6) := by
    have hU : Af = P 4 ∪ P 5 ∪ P 6 := by
      ext w; simp only [Finset.mem_union]
      constructor
      · intro hw; have hne := hAf_no_colu w hw
        generalize hc : col w = k; fin_cases k
        · exact absurd hc hne
        · exact Or.inl (Or.inl (by simp [P, cellCol, Cf, Af, hc, hw]))
        · exact Or.inl (Or.inr (by simp [P, cellCol, Cf, Af, hc, hw]))
        · exact Or.inr (by simp [P, cellCol, Cf, Af, hc, hw])
      · rintro ((hw | hw) | hw)
        · exact hP_sub_Af 4 (by decide) hw
        · exact hP_sub_Af 5 (by decide) hw
        · exact hP_sub_Af 6 (by decide) hw
    rw [hU, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hP_disj 4 6 (by decide), hP_disj 5 6 (by decide)⟩),
      Finset.card_union_of_disjoint (hP_disj 4 5 (by decide))]
  have ha_eq : ((G.neighborSet u).ncard : ℚ) / n = z 4 + z 5 + z 6 := by
    rw [hAf_ncard, hAf_split]; dsimp [z]; push_cast; ring
  have hcolu_empty : #(Cf 0 ∩ Af) = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw; simp only [Cf, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hAf_no_colu w hw.2 hw.1
  -- Cell ncard equalities connecting c0..c5 in hIncl/hExcl_int to P 0..P 5!
  have hP0_nc : ({w : V | col w = 0 ∧ ¬ G.Adj u w} : Set V).ncard = #(P 0) := by
    have heq : ({w : V | col w = 0 ∧ ¬ G.Adj u w} : Set V) = (P 0 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP1_nc : ({w : V | col w = 1 ∧ ¬ G.Adj u w} : Set V).ncard = #(P 1) := by
    have heq : ({w : V | col w = 1 ∧ ¬ G.Adj u w} : Set V) = (P 1 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP2_nc : ({w : V | col w = 2 ∧ ¬ G.Adj u w} : Set V).ncard = #(P 2) := by
    have heq : ({w : V | col w = 2 ∧ ¬ G.Adj u w} : Set V) = (P 2 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP3_nc : ({w : V | col w = 3 ∧ ¬ G.Adj u w} : Set V).ncard = #(P 3) := by
    have heq : ({w : V | col w = 3 ∧ ¬ G.Adj u w} : Set V) = (P 3 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP4_nc : ({w : V | col w = 1 ∧ G.Adj u w} : Set V).ncard = #(P 4) := by
    have heq : ({w : V | col w = 1 ∧ G.Adj u w} : Set V) = (P 4 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hP5_nc : ({w : V | col w = 2 ∧ G.Adj u w} : Set V).ncard = #(P 5) := by
    have heq : ({w : V | col w = 2 ∧ G.Adj u w} : Set V) = (P 5 : Set V) := by ext w; simp [P, cellCol, Cf, Af]
    rw [heq, Set.ncard_coe_finset]
  have hhp_iff : ∀ (v : V7), 0 ≤ evalLin v (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ↔
      (0 : ℤ) ≤ v.c0 * (Fintype.card V : ℤ) + v.c1 * (#(P 0) : ℤ) + v.c2 * (#(P 1) : ℤ) +
        v.c3 * (#(P 2) : ℤ) + v.c4 * (#(P 3) : ℤ) + v.c5 * (#(P 4) : ℤ) + v.c6 * (#(P 5) : ℤ) :=
    fun v => evalLin_div_nonneg_iff v hn #(P 0) #(P 1) #(P 2) #(P 3) #(P 4) #(P 5)
  -- Forbidden pairs
  have hforb : ∀ i j : Fin 7, (cellCol i = cellCol j ∨ (4 ≤ i.val ∧ 4 ≤ j.val)) → crossEdges G (P i) (P j) = 0 := by
    intro i j h; rcases h with hcol | ⟨hi, hj⟩
    · apply crossEdges_indep_eq_zero; intro x hx y hy hne hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
      have hx' : x ∈ (Cf (cellCol i) : Set V) := by rcases hx with hx | hx; exact hP_sub_Cf i hx; rw [hcol]; exact hP_sub_Cf j hx
      have hy' : y ∈ (Cf (cellCol i) : Set V) := by rcases hy with hy | hy; exact hP_sub_Cf i hy; rw [hcol]; exact hP_sub_Cf j hy
      exact hCf_ind (cellCol i) hx' hy' hne hxy
    · apply crossEdges_indep_eq_zero; intro x hx y hy hne hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
      have hx' : x ∈ (Af : Set V) := by rcases hx with hx | hx; exact hP_sub_Af i hi hx; exact hP_sub_Af j hj hx
      have hy' : y ∈ (Af : Set V) := by rcases hy with hy | hy; exact hP_sub_Af i hi hy; exact hP_sub_Af j hj hy
      exact hAf_ind hx' hy' hne hxy
  let Efn : Nat → Nat → ℚ := fun i j =>
    if h : i < 7 ∧ j < 7 then (crossEdges G (P ⟨i, h.1⟩) (P ⟨j, h.2⟩) : ℚ) / n ^ 2 else 0
  have hEfn_fin : ∀ i j : Fin 7, Efn i.val j.val = (crossEdges G (P i) (P j) : ℚ) / n ^ 2 :=
    fun i j => dif_pos ⟨i.isLt, j.isLt⟩
  have hE_nn : ∀ i j, 0 ≤ Efn i j := fun i j => by dsimp [Efn]; split_ifs <;> positivity
  have hsum_all_eq_edges : ∀ (f : Nat → Nat → ℚ),
      (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then f i.val j.val * Efn i.val j.val else 0) =
      ((edgesOf false).map (fun e => f e.1 e.2.1 * Efn e.1 e.2.1)).sum := by
    intro f
    have hzero : ∀ i j : Fin 7, i.val < j.val → (cellCol i = cellCol j ∨ (4 ≤ i.val ∧ 4 ≤ j.val)) → Efn i.val j.val = 0 := by
      intro i j _ h; rw [hEfn_fin, hforb i j h]; simp
    exact sum_fin7_eq_edgesOf Efn f
      (hzero 1 4 (by decide) (Or.inl rfl))
      (hzero 2 5 (by decide) (Or.inl rfl))
      (hzero 3 6 (by decide) (Or.inl rfl))
      (hzero 4 5 (by decide) (Or.inr ⟨by decide, by decide⟩))
      (hzero 4 6 (by decide) (Or.inr ⟨by decide, by decide⟩))
      (hzero 5 6 (by decide) (Or.inr ⟨by decide, by decide⟩))
  -- Convert nat color/degree bounds to ℚ for baseFacets!
  have hC3_lo_q : (78 : ℚ) / 1000 ≤ (#(Cf 3) : ℚ) / n := by
    rw [hCs_eq 3] at hC3_lo; rw [div_le_div_iff₀ (by norm_num) hn_q]
    have : (78 : ℚ) * n ≤ 1000 * (#(Cf 3) : ℚ) := by dsimp only [n]; exact_mod_cast hC3_lo
    linarith only [this]
  have hC3_hi_q : (#(Cf 3) : ℚ) / n ≤ 186 / 1000 := by
    rw [hCs_eq 3] at hC3_hi; rw [div_le_div_iff₀ hn_q (by norm_num)]
    have : 1000 * (#(Cf 3) : ℚ) ≤ (186 : ℚ) * n := by dsimp only [n]; exact_mod_cast hC3_hi
    linarith only [this]
  have hCbig_q : ∀ k : Fin 4, k ≠ 3 →
      (252 : ℚ) / 1000 ≤ (#(Cf k) : ℚ) / n ∧ (#(Cf k) : ℚ) / n ≤ 313 / 1000 ∧
      (911 : ℚ) / 1000 ≤ 3 * ((#(Cf k) : ℚ) / n) + (#(Cf 3) : ℚ) / n ∧
      3 * ((#(Cf k) : ℚ) / n) + (#(Cf 3) : ℚ) / n ≤ 1067 / 1000 := by
    intro k hk; have h := hCbig k hk; rw [hCs_eq k, hCs_eq 3] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by norm_num) hn_q]
      have : (252 : ℚ) * n ≤ 1000 * (#(Cf k) : ℚ) := by dsimp only [n]; exact_mod_cast h.1
      linarith only [this]
    · rw [div_le_div_iff₀ hn_q (by norm_num)]
      have : 1000 * (#(Cf k) : ℚ) ≤ (313 : ℚ) * n := by dsimp only [n]; exact_mod_cast h.2.1
      linarith only [this]
    · have h1 : (911 : ℚ) * n ≤ 1000 * (3 * (#(Cf k) : ℚ) + (#(Cf 3) : ℚ)) := by dsimp only [n]; exact_mod_cast h.2.2.1
      have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℚ) ≤ 1000 * n by positivity)
      field_simp [hn_q.ne'] at h2 ⊢; linarith only [h2]
    · have h1 : 1000 * (3 * (#(Cf k) : ℚ) + (#(Cf 3) : ℚ)) ≤ (1067 : ℚ) * n := by dsimp only [n]; exact_mod_cast h.2.2.2
      have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℚ) ≤ 1000 * n by positivity)
      field_simp [hn_q.ne'] at h2 ⊢; linarith only [h2]
  have ha_lo_q : (218 : ℚ) / 1000 ≤ ((G.neighborSet u).ncard : ℚ) / n := by
    rw [div_le_div_iff₀ (by norm_num) hn_q]
    have : (218 : ℚ) * n ≤ 1000 * ((G.neighborSet u).ncard : ℚ) := by dsimp only [n]; exact_mod_cast ha_lo
    linarith only [this]
  have ha_hi_q : ((G.neighborSet u).ncard : ℚ) / n ≤ 285 / 1000 := by
    rw [div_le_div_iff₀ hn_q (by norm_num)]
    have : 1000 * ((G.neighborSet u).ncard : ℚ) ≤ (285 : ℚ) * n := by dsimp only [n]; exact_mod_cast ha_hi
    linarith only [this]
  have hBase_nn : ∀ g ∈ baseFacets, 0 ≤ evalLin g (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
    have h0 := hCbig_q 0 (by decide); have h1 := hCbig_q 1 (by decide); have h2 := hCbig_q 2 (by decide)
    have hc0 : (#(Cf 0) : ℚ) / n = z 0 := by
      have h := hCf_split 0; rw [hcolu_empty] at h
      have hp : #(Cf 0) = #(P 0) := by dsimp [P, cellCol]; omega
      dsimp [z]; rw [hp]
    have hc1 : (#(Cf 1) : ℚ) / n = z 1 + z 4 := by have h := hCf_split 1; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hc2 : (#(Cf 2) : ℚ) / n = z 2 + z 5 := by have h := hCf_split 2; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hc3 : (#(Cf 3) : ℚ) / n = z 3 + z 6 := by have h := hCf_split 3; dsimp [z, P, cellCol]; rw [h]; push_cast; ring
    have hsym_q : z 5 ≤ z 4 := by dsimp [z]; refine div_le_div_of_nonneg_right ?_ hn_q.le; rw [← hP4_nc, ← hP5_nc]; exact_mod_cast hsym
    rw [hc0, hc3] at h0; rw [hc1, hc3] at h1; rw [hc2, hc3] at h2; rw [hc3] at hC3_lo_q hC3_hi_q
    rw [ha_eq] at ha_lo_q ha_hi_q
    exact baseFacets_nonneg (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) hz_sum
      (hz_nn 0) (hz_nn 1) (hz_nn 2) (hz_nn 3) (hz_nn 4) (hz_nn 5) (hz_nn 6)
      hC3_lo_q hC3_hi_q h0 h1 h2 ha_lo_q ha_hi_q hsym_q
  have hInit_nn : ∀ g ∈ initFacets, 0 ≤ evalLin g (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
    dsimp only at hIncl
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hIncl
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · subst hg; rw [hhp_iff]; dsimp only; linarith only [hIncl]
  have hExcl_z : ¬ (0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, 0, 0, 0⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) := by
    dsimp only at hExcl_int
    simp only [hP0_nc, hP1_nc, hP2_nc, hP3_nc, hP4_nc, hP5_nc] at hExcl_int
    intro h; apply hExcl_int
    rcases h with ⟨h0, h1, h2, h3⟩
    rw [hhp_iff] at h0; dsimp only at h0
    rw [hhp_iff] at h1; dsimp only at h1
    rw [hhp_iff] at h2; dsimp only at h2
    rw [hhp_iff] at h3; dsimp only at h3
    refine ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩
  -- hcut_sound, heV_hi, heA4/5/6 (reused identically!)
  have hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask false Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) →
      0 ≤ evalLin (vec1000STm500 Sm Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) →
      evalLin (vec1000T Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) ≤
        50 * ((edgesOf false).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * Efn e.1 e.2.1)).sum := by
    intro Sm Tm hST_disj hTm_ind hS_nn hST_nn
    let S : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Sm i.val then P i else ∅)
    let T : Finset V := Finset.univ.biUnion (fun i : Fin 7 => if bitOn Tm i.val then P i else ∅)
    have hbit_disj : ∀ i : Fin 7, ¬ (bitOn Sm i.val = true ∧ bitOn Tm i.val = true) := by
      intro i ⟨h1, h2⟩; simp only [beq_iff_eq] at hST_disj; simp only [bitOn, beq_iff_eq] at h1 h2
      have h0 : ((Sm &&& Tm) >>> i.val) &&& 1 = 0 := by rw [hST_disj]; simp
      have hland : ((Sm &&& Tm) >>> i.val) &&& 1 = ((Sm >>> i.val) &&& 1) &&& ((Tm >>> i.val) &&& 1) := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and, Nat.testBit_shiftRight]
        cases Sm.testBit (i.val + k) <;> cases Tm.testBit (i.val + k) <;> cases (1 : Nat).testBit k <;> rfl
      rw [hland, h1, h2] at h0; exact absurd h0 (by decide)
    have hdisj_ST : Disjoint S T := by
      rw [Finset.disjoint_left]; intro w hwS hwT
      simp only [S, T, Finset.mem_biUnion, Finset.mem_univ, true_and] at hwS hwT
      rcases hwS with ⟨i, hi⟩; rcases hwT with ⟨j, hj⟩
      by_cases hbi : bitOn Sm i.val = true
      · by_cases hbj : bitOn Tm j.val = true
        · rw [if_pos hbi] at hi; rw [if_pos hbj] at hj
          by_cases hij : i = j
          · subst hij; exact hbit_disj i ⟨hbi, hbj⟩
          · exact Finset.disjoint_left.mp (hP_disj i j hij) hi hj
        · rw [if_neg hbj] at hj; exact Finset.notMem_empty w hj
      · rw [if_neg hbi] at hi; exact Finset.notMem_empty w hi
    have hcard_mask : ∀ M : Nat,
        (#(Finset.univ.biUnion (fun i : Fin 7 => if bitOn M i.val then P i else ∅)) : ℚ) / n =
        (if bitOn M 0 then z 0 else 0) + (if bitOn M 1 then z 1 else 0) + (if bitOn M 2 then z 2 else 0) +
        (if bitOn M 3 then z 3 else 0) + (if bitOn M 4 then z 4 else 0) + (if bitOn M 5 then z 5 else 0) +
        (if bitOn M 6 then z 6 else 0) := by
      intro M
      have hc := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 7)))
        (t := fun i : Fin 7 => if bitOn M i.val then P i else ∅)
        (fun i _ j _ hij => by change Disjoint (if bitOn M i.val then P i else ∅) (if bitOn M j.val then P j else ∅); split_ifs <;> simp [hP_disj i j hij])
      rw [hc]; simp only [Fin.sum_univ_seven, Fin.val_zero, Fin.val_one, Fin.val_two]; dsimp [z]
      have hite : ∀ (b : Bool) (i : Fin 7), ((#(if b then P i else ∅) : ℕ) : ℚ) / n = if b then (#(P i) : ℚ) / n else 0 := by
        intro b i; cases b <;> simp
      simp only [Nat.cast_add, add_div, hite]
    have hT_ev : evalLin (vec1000T Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) = 1000 * ((#T : ℚ) / n) := by
      dsimp [vec1000T, T]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum, hcard_mask Tm]
      have hb : ∀ (k : Nat) (v : ℚ), (bit1000 Tm k : ℚ) * v = 1000 * (if bitOn Tm k then v else 0) := by
        intro k v; dsimp only [bit1000, bitOn]; by_cases h : ((Tm >>> k) &&& 1 == 1) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring
      simp only [hb]; ring
    have hS_ev : evalLin (vec500m1000S Sm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) = 1000 * (1 / 2 - (#S : ℚ) / n) := by
      dsimp [vec500m1000S, S]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum, hcard_mask Sm]
      have hb : ∀ (k : Nat) (v : ℚ), ((-bit1000 Sm k : ℤ) : ℚ) * v = -1000 * (if bitOn Sm k then v else 0) := by
        intro k v; dsimp only [bit1000, bitOn]; by_cases h : ((Sm >>> k) &&& 1 == 1) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring
      simp only [hb]; ring
    have hST_ev : evalLin (vec1000STm500 Sm Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) =
        1000 * ((#S : ℚ) / n + (#T : ℚ) / n - 1 / 2) := by
      dsimp [vec1000STm500, S, T]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum, hcard_mask Sm, hcard_mask Tm]
      have hb : ∀ (k : Nat) (v : ℚ), ((bit1000 Sm k + bit1000 Tm k : ℤ) : ℚ) * v =
          1000 * (if bitOn Sm k then v else 0) + 1000 * (if bitOn Tm k then v else 0) := by
        intro k v; dsimp only [bit1000, bitOn]
        by_cases h1 : ((Sm >>> k) &&& 1 == 1) = true <;> by_cases h2 : ((Tm >>> k) &&& 1 == 1) = true <;>
          simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring
      simp only [hb]; ring
    have hS_nat : 2 * #S ≤ Fintype.card V := by
      rw [hS_ev] at hS_nn; have h1 : (#S : ℚ) / n ≤ 1 / 2 := by linarith only [hS_nn]
      rw [div_le_iff₀ hn_q] at h1
      exact_mod_cast (show ((2 * #S : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) by push_cast; linarith only [h1])
    have hST_nat : Fintype.card V ≤ 2 * (#S + #T) := by
      rw [hST_ev] at hST_nn; have h1 : 1 / 2 ≤ (#S : ℚ) / n + (#T : ℚ) / n := by linarith only [hST_nn]
      have h2 := mul_le_mul_of_nonneg_right h1 hn_q.le; field_simp [hn_q.ne'] at h2
      exact_mod_cast (show (Fintype.card V : ℚ) ≤ ((2 * (#S + #T) : ℕ) : ℚ) by push_cast; linarith only [h2])
    have hT_ind : G.IsIndepSet (T : Set V) := by
      have hsub_ind : ∀ (I : Set V), G.IsIndepSet I → (∀ i : Fin 7, bitOn Tm i.val = true → (P i : Set V) ⊆ I) → G.IsIndepSet (T : Set V) := by
        intro I hI hsub x hx y hy hne hxy
        simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx hy
        rcases hx with ⟨i, hi⟩; rcases hy with ⟨j, hj⟩
        by_cases hbi : bitOn Tm i.val = true
        · rw [if_pos hbi] at hi
          by_cases hbj : bitOn Tm j.val = true
          · rw [if_pos hbj] at hj; exact hI (hsub i hbi hi) (hsub j hbj hj) hne hxy
          · rw [if_neg hbj] at hj; exact absurd hj (Finset.notMem_empty y)
        · rw [if_neg hbi] at hi; exact absurd hi (Finset.notMem_empty x)
      simp only [isIndepMask, Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hTm_ind
      rcases hTm_ind with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsub_ind _ (hCf_ind 0) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 3) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 3) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 1) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 2) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ (hCf_ind 3) (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Cf _))
      · exact hsub_ind _ hAf_ind (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact Finset.coe_subset.mpr (hP_sub_Af _ (by decide)))
    have hcut := fractional_sparse_half_cleared G hn hH S T hdisj_ST hT_ind hS_nat hST_nat
    have heS : ((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2 =
        ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ bitOn Sm i.val = true ∧ bitOn Sm j.val = true then Efn i.val j.val else 0 := by
      rw [induce_biUnion_indep_edges G P hP_disj hP_ind Sm]
      simp only [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [hEfn_fin]
      · simp
    have hcrST : (crossEdges G S T : ℚ) / n ^ 2 =
        ∑ i : Fin 7, ∑ j : Fin 7,
          if i.val < j.val ∧ ((bitOn Sm i.val = true ∧ bitOn Tm j.val = true) ∨ (bitOn Sm j.val = true ∧ bitOn Tm i.val = true))
          then Efn i.val j.val else 0 := by
      rw [crossEdges_biUnion_disj G P hP_disj Sm Tm hST_disj]
      simp only [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [hEfn_fin]
      · simp
    have hRHS_eq : ((edgesOf false).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * Efn e.1 e.2.1)).sum =
        evalLin (vec1000T Tm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
        evalLin (vec500m1000S Sm) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) * ((crossEdges G S T : ℚ) / n ^ 2) := by
      rw [← hsum_all_eq_edges (fun i j => evalLin (ceV7 Sm Tm i j) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)),
        heS, hcrST, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i.val < j.val
      · by_cases hSS : bitOn Sm i.val = true ∧ bitOn Sm j.val = true
        · have hnotST : ¬ ((bitOn Sm i.val = true ∧ bitOn Tm j.val = true) ∨ (bitOn Sm j.val = true ∧ bitOn Tm i.val = true)) := by
            rintro (⟨_, h⟩ | ⟨_, h⟩); exact hbit_disj j ⟨hSS.2, h⟩; exact hbit_disj i ⟨hSS.1, h⟩
          have hce : ceV7 Sm Tm i.val j.val = vec1000T Tm := by dsimp [ceV7]; simp [hSS.1, hSS.2]
          rw [hce, if_pos hlt, if_pos ⟨hlt, hSS⟩, if_neg (fun h => hnotST h.2)]; ring
        · by_cases hST : (bitOn Sm i.val = true ∧ bitOn Tm j.val = true) ∨ (bitOn Sm j.val = true ∧ bitOn Tm i.val = true)
          · have h1 : (bitOn Sm i.val && bitOn Sm j.val) = false := by
              rw [Bool.eq_false_iff]; intro h; apply hSS; simpa [Bool.and_eq_true] using h
            have h2 : ((bitOn Sm i.val && bitOn Tm j.val) || (bitOn Sm j.val && bitOn Tm i.val)) = true := by rcases hST with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
            have hce : ceV7 Sm Tm i.val j.val = vec500m1000S Sm := by
              dsimp [ceV7]; rw [if_neg (by rw [h1]; decide), if_pos h2]
            rw [hce, if_pos hlt, if_neg (fun h => hSS h.2), if_pos ⟨hlt, hST⟩]; ring
          · have h1 : (bitOn Sm i.val && bitOn Sm j.val) = false := by
              rw [Bool.eq_false_iff]; intro h; apply hSS; simpa [Bool.and_eq_true] using h
            have h2 : ((bitOn Sm i.val && bitOn Tm j.val) || (bitOn Sm j.val && bitOn Tm i.val)) = false := by
              rw [Bool.eq_false_iff]; intro h; apply hST; simpa [Bool.or_eq_true, Bool.and_eq_true] using h
            have hce : ceV7 Sm Tm i.val j.val = zeroV7 := by
              dsimp [ceV7]; rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide)]
            rw [hce, if_pos hlt, if_neg (fun h => hSS h.2), if_neg (fun h => hST h.2), evalLin_zero]; ring
      · simp [hlt]
    dsimp only at hcut
    rw [hRHS_eq, hT_ev, hS_ev]
    have hLHS : 50 * (1000 * ((#T : ℚ) / n) * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
        1000 * (1 / 2 - (#S : ℚ) / n) * ((crossEdges G S T : ℚ) / n ^ 2)) =
        1000 * (50 * (((#T : ℚ) / n) * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) / n ^ 2) +
          (1 / 2 - (#S : ℚ) / n) * ((crossEdges G S T : ℚ) / n ^ 2))) := by ring
    rw [hLHS]; linarith only [hcut]
  have heV : (G.edgeSet.ncard : ℚ) / n ^ 2 = ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then Efn i.val j.val else 0 := by
    have h127 : Finset.univ.biUnion (fun i : Fin 7 => if bitOn 127 i.val then P i else ∅) = Finset.univ := by
      have : ∀ i : Fin 7, bitOn 127 i.val = true := fun i => by fin_cases i <;> decide
      simp only [this, ↓reduceIte]; exact hP_part
    have heq_univ : G.edgeSet.ncard = (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard := by
      rw [Finset.coe_univ]; symm
      refine Set.ncard_congr (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
      · intro e he; rcases e with ⟨⟨x, _⟩, ⟨y, _⟩⟩; exact he
      · intro e₁ e₂ _ _ h
        rcases e₁ with ⟨⟨x₁, _⟩, ⟨y₁, _⟩⟩; rcases e₂ with ⟨⟨x₂, _⟩, ⟨y₂, _⟩⟩
        simp only [Sym2.map_pair_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · intro e he; rcases e with ⟨x, y⟩; exact ⟨s(⟨x, trivial⟩, ⟨y, trivial⟩), he, rfl⟩
    rw [heq_univ, ← h127, induce_biUnion_indep_edges G P hP_disj hP_ind 127]
    simp only [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi : bitOn 127 i.val = true := by fin_cases i <;> decide
    have hj : bitOn 127 j.val = true := by fin_cases j <;> decide
    by_cases hlt : i.val < j.val
    · simp [hlt, hi, hj, Efn, i.isLt, j.isLt]
    · simp [hlt]
  have heV_hi : ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000 := by
    have h1 : ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum = (G.edgeSet.ncard : ℚ) / n ^ 2 := by
      rw [heV]; have h2 := hsum_all_eq_edges (fun _ _ => (1 : ℚ)); simp only [one_mul] at h2; exact h2.symm
    rw [h1, div_le_iff₀ hn2_q]
    have : (100000 * G.edgeSet.ncard : ℚ) < 11335 * n ^ 2 := by dsimp only [n]; exact_mod_cast he11335
    linarith only [this]
  have heAq_bound : ∀ q : Fin 7, 4 ≤ q.val →
      ((edgesOf false).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum ≤
      z q * (5068 / 10000 - (z 4 + z 5 + z 6)) := by
    intro q hq4
    have hsum_q : ((edgesOf false).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum =
        (crossEdges G (P q) Finset.univ : ℚ) / n ^ 2 := by
      have h1 := hsum_all_eq_edges (fun i j => if i == q.val || j == q.val then (1 : ℚ) else 0)
      have h1' : ((edgesOf false).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum =
          ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ (i.val = q.val ∨ j.val = q.val) then Efn i.val j.val else 0 := by
        have hmap : ((edgesOf false).map (fun e => (if e.1 == q.val || e.2.1 == q.val then (1 : ℚ) else 0) * Efn e.1 e.2.1)).sum =
            ((edgesOf false).map (fun e => if e.1 == q.val || e.2.1 == q.val then Efn e.1 e.2.1 else 0)).sum := by
          congr 1; apply List.map_congr_left; intro e _; split_ifs <;> ring
        rw [← hmap, ← h1]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : i.val < j.val <;> by_cases hq : i.val = q.val ∨ j.val = q.val
        · have hb : (i.val == q.val || j.val == q.val) = true := by
            rcases hq with h | h <;> simp [h]
          simp only [hlt, hq, hb, and_self, ↓reduceIte, one_mul]
        · have hb : (i.val == q.val || j.val == q.val) = false := by
            rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h; exact hq h
          simp only [hlt, hq, hb, Bool.false_eq_true, and_false, ↓reduceIte, zero_mul]
        · simp only [hlt, false_and, ↓reduceIte]
        · simp only [hlt, false_and, ↓reduceIte]
      rw [h1']
      have hcr_all : crossEdges G (P q) Finset.univ = ∑ i : Fin 7, crossEdges G (P i) (P q) := by
        rw [← hP_part]
        have hsum_biU_r : ∀ (s : Finset (Fin 7)), crossEdges G (P q) (s.biUnion P) = ∑ i ∈ s, crossEdges G (P i) (P q) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [crossEdges_empty_right]
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hda : Disjoint (P a) (s.biUnion P) := by
              rw [Finset.disjoint_biUnion_right]; intro j hj; exact hP_disj a j (fun h => ha (h ▸ hj))
            rw [crossEdges_union_right G _ _ _ hda, crossEdges_comm G (P q) (P a), ih]
        exact hsum_biU_r Finset.univ
      rw [hcr_all, Nat.cast_sum, Finset.sum_div]
      have hzero_ge4 : ∀ i : Fin 7, 4 ≤ i.val → crossEdges G (P i) (P q) = 0 := fun i hi => hforb i q (Or.inr ⟨hi, hq4⟩)
      have hE_eq : ∀ i : Fin 7, (crossEdges G (P i) (P q) : ℚ) / n ^ 2 = if i.val < q.val then Efn i.val q.val else 0 := by
        intro i; by_cases hlt : i.val < q.val
        · rw [if_pos hlt, hEfn_fin]
        · rw [if_neg hlt, hzero_ge4 i (by omega)]; simp
      simp_rw [hE_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hzero_r : ∀ j : Fin 7, i.val = q.val → i.val < j.val → Efn i.val j.val = 0 := by
        intro j hi hlt; rw [hEfn_fin, hforb i j (Or.inr ⟨by omega, by omega⟩)]; simp
      have hinner : (∑ j : Fin 7, if i.val < j.val ∧ (i.val = q.val ∨ j.val = q.val) then Efn i.val j.val else 0) =
          (∑ j : Fin 7, if j = q then (if i.val < q.val then Efn i.val q.val else 0) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjq : j = q
        · subst hjq; by_cases hlt : i.val < j.val <;> simp [hlt]
        · have hjne : j.val ≠ q.val := fun h => hjq (Fin.ext h)
          by_cases hlt : i.val < j.val
          · by_cases hiq : i.val = q.val
            · rw [if_pos ⟨hlt, Or.inl hiq⟩, if_neg hjq, hzero_r j hiq hlt]
            · simp [hlt, hiq, hjne, hjq]
          · simp [hlt, hjq]
      rw [hinner, Finset.sum_ite_eq', if_pos (Finset.mem_univ q)]
    rw [hsum_q]
    have hcr_le : (10000 : ℚ) * (crossEdges G (P q) Finset.univ : ℚ) ≤ (#(P q) : ℚ) * (5068 * n - 10000 * (#Af : ℚ)) := by
      have hnat : 10000 * crossEdges G (P q) Finset.univ ≤ #(P q) * (5068 * Fintype.card V - 10000 * #Af) := by
        rw [crossEdges_comm, crossEdges_eq_sum_right]
        have hterm : ∀ w ∈ P q, 10000 * (Finset.univ.filter (fun a => G.Adj a w)).card ≤ 5068 * Fintype.card V - 10000 * #Af := by
          intro w hw
          have hwA : G.Adj u w := by
            have := hP_sub_Af q hq4 hw; simp only [Af, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
          have hdeg : (Finset.univ.filter (fun a => G.Adj a w)).card = (G.neighborSet w).ncard := by
            have heq : G.neighborSet w = ((Finset.univ.filter (fun a => G.Adj a w) : Finset V) : Set V) := by
              ext a; simp [SimpleGraph.mem_neighborSet, G.adj_comm]
            rw [heq, Set.ncard_coe_finset]
          have hb := hb_le w hwA; rw [hAf_ncard] at hb; rw [hdeg]; omega
        have hsum_le := Finset.sum_le_sum hterm
        simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum_le; exact hsum_le
      have hge : 10000 * #Af ≤ 5068 * Fintype.card V := by
        rw [← hAf_ncard]; omega
      have hq' : (10000 : ℚ) * (crossEdges G (P q) Finset.univ : ℚ) ≤ (#(P q) : ℚ) * ((5068 * Fintype.card V - 10000 * #Af : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub hge] at hq'; push_cast at hq'; exact hq'
    have hdiv := div_le_div_of_nonneg_right hcr_le (show (0 : ℚ) ≤ 10000 * n ^ 2 by positivity)
    have hAf_q : (#Af : ℚ) / n = z 4 + z 5 + z 6 := by rw [← hAf_ncard]; exact ha_eq
    have hL : (10000 : ℚ) * (crossEdges G (P q) Finset.univ : ℚ) / (10000 * n ^ 2) = (crossEdges G (P q) Finset.univ : ℚ) / n ^ 2 :=
      aq_div_lhs (crossEdges G (P q) Finset.univ : ℚ) n hn_q.ne'
    have hR : (#(P q) : ℚ) * (5068 * n - 10000 * (#Af : ℚ)) / (10000 * n ^ 2) = z q * (5068 / 10000 - (z 4 + z 5 + z 6)) := by
      rw [← hAf_q]; exact aq_div_eq (#(P q) : ℚ) (#Af : ℚ) n hn_q.ne'
    linarith only [hdiv, hL, hR]
  have hba_ev : evalLin vec5068m10000A (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 10000 = 5068 / 10000 - (z 4 + z 5 + z 6) := by
    dsimp [vec5068m10000A]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have hA4_ev : evalLin vec1000A4 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 1000 = z 4 := by
    dsimp [vec1000A4]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have hA5_ev : evalLin vec1000A5 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 1000 = z 5 := by
    dsimp [vec1000A5]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have hA6_ev : evalLin vec1000A6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 1000 = z 6 := by
    dsimp [vec1000A6]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have hmain := hCert (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) Efn
    (hz_nn 0) (hz_nn 1) (hz_nn 2) (hz_nn 3) (hz_nn 4) (hz_nn 5) (by linarith only [hz_sum, hz_nn 6])
    hE_nn heV_hi
    (by rw [hA4_ev, hba_ev]; exact heAq_bound 4 (by decide))
    (by rw [hA5_ev, hba_ev]; exact heAq_bound 5 (by decide))
    (by rw [hA6_ev, hba_ev]; exact heAq_bound 6 (by decide))
    hcut_sound hInit_nn hExcl_z
  have hA_ev : evalLin vec1000A (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) / 1000 = ((G.neighborSet u).ncard : ℚ) / n := by
    rw [ha_eq]; dsimp [vec1000A]; rw [evalLin_x7ToV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz_sum]; ring
  have heVA : ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ) / n ^ 2 =
      ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ i.val < 4 ∧ j.val < 4 then Efn i.val j.val else 0 := by
    have h15 : ((Finset.univ.biUnion (fun i : Fin 7 => if bitOn 15 i.val then P i else ∅) : Finset V) : Set V) =
        Set.univ \ G.neighborSet u := by
      ext w; simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_diff, SimpleGraph.mem_neighborSet]
      constructor
      · rintro ⟨i, hi⟩; fin_cases i <;> simp [bitOn, P, Af] at hi <;> exact ⟨Set.mem_univ w, hi.2⟩
      · intro hw; generalize hc : col w = k; fin_cases k
        · exact ⟨0, by simp [bitOn, P, cellCol, Cf, Af, hc, hw]⟩
        · exact ⟨1, by simp [bitOn, P, cellCol, Cf, Af, hc, hw]⟩
        · exact ⟨2, by simp [bitOn, P, cellCol, Cf, Af, hc, hw]⟩
        · exact ⟨3, by simp [bitOn, P, cellCol, Cf, Af, hc, hw]⟩
    rw [← h15, induce_biUnion_indep_edges G P hP_disj hP_ind 15]
    simp only [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hbi : bitOn 15 i.val = decide (i.val < 4) := by fin_cases i <;> decide
    have hbj : bitOn 15 j.val = decide (j.val < 4) := by fin_cases j <;> decide
    by_cases hlt : i.val < j.val <;> by_cases hi4 : i.val < 4 <;> by_cases hj4 : j.val < 4
    · simp [hlt, hi4, hj4, hbi, hbj, Efn, i.isLt, j.isLt]
    all_goals simp [hlt, hi4, hj4, hbi, hbj]
  have hobj_edges : ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum =
      ((G.edgeSet.ncard : ℚ) + ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)) / n ^ 2 := by
    rw [add_div, heV, heVA]
    have hcomb : (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then Efn i.val j.val else 0) +
        (∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val ∧ i.val < 4 ∧ j.val < 4 then Efn i.val j.val else 0) =
        ∑ i : Fin 7, ∑ j : Fin 7, if i.val < j.val then (if i.val < 4 ∧ j.val < 4 then (2 : ℚ) else 1) * Efn i.val j.val else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i.val < j.val <;> by_cases h4 : i.val < 4 ∧ j.val < 4 <;> simp [hlt, h4] <;> ring
    rw [hcomb, hsum_all_eq_edges (fun i j => if i < 4 ∧ j < 4 then (2 : ℚ) else 1)]
    simp [edgesOf]
  rw [hA_ev, hobj_edges] at hmain
  have hlt_q : ((G.edgeSet.ncard : ℚ) + ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)) / n ^ 2 +
      (1 / 5) * (((G.neighborSet u).ncard : ℚ) / n) < (21618 : ℚ) / 100000 := by
    have hq : (100000 : ℚ) * ((G.edgeSet.ncard : ℚ) + ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)) +
        20000 * n * ((G.neighborSet u).ncard : ℚ) < (21618 : ℚ) * n ^ 2 := by dsimp only [n]; exact_mod_cast hobj_lt
    exact obj_lt_of_scaled (G.edgeSet.ncard : ℚ) ((G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard : ℚ)
      ((G.neighborSet u).ncard : ℚ) n (21618 : ℚ) hn_q hq
  linarith only [hmain, hlt_q]

/- ## Section 5: Per-Leaf Exact Kernel Certificates (18 leaves) and Proof of `OMA.solution` -/

private def G_0 : List V7 := initFacets
private def G_1 : List V7 := G_0 ++ [⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_2 : List V7 := G_0 ++ [negV7 ⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_3 : List V7 := G_2 ++ [⟨500, -1000, -1000, 0, 0, 0, 0⟩]
private def G_4 : List V7 := G_2 ++ [negV7 ⟨500, -1000, -1000, 0, 0, 0, 0⟩]
private def G_5 : List V7 := G_3 ++ [⟨-500, 0, 1000, 1000, 0, 0, 0⟩]
private def G_6 : List V7 := G_3 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 0⟩]
private def G_7 : List V7 := G_6 ++ [⟨500, 0, -1000, -1000, -1000, 0, -1000⟩]
private def G_9 : List V7 := G_7 ++ [⟨500, 0, -1000, -1000, -1000, -1000, 0⟩]
private def G_10 : List V7 := G_7 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, -1000, 0⟩]
private def G_11 : List V7 := G_10 ++ [⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_12 : List V7 := G_10 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_13 : List V7 := G_12 ++ [⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_14 : List V7 := G_12 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_15 : List V7 := G_14 ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩]
private def G_16 : List V7 := G_14 ++ [negV7 ⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩]
private def G_17 : List V7 := G_16 ++ [⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_18 : List V7 := G_16 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_19 : List V7 := G_18 ++ [⟨-500, 1000, 0, 0, 1000, 0, 1000⟩]
private def G_20 : List V7 := G_18 ++ [negV7 ⟨-500, 1000, 0, 0, 1000, 0, 1000⟩]
private def G_21 : List V7 := G_20 ++ [⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_22 : List V7 := G_20 ++ [negV7 ⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_89 : List V7 := G_4 ++ [⟨-500, 0, 1000, 1000, 0, 0, 0⟩]
private def G_90 : List V7 := G_4 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 0⟩]
private def G_91 : List V7 := G_90 ++ [⟨500, 0, -1000, -1000, -1000, 0, -1000⟩]
private def G_92 : List V7 := G_90 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, -1000⟩]
private def G_93 : List V7 := G_92 ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩]
private def G_94 : List V7 := G_92 ++ [negV7 ⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩]
private def G_95 : List V7 := G_94 ++ [⟨-500, 0, 1000, 1000, 0, 1000, 0⟩]
private def G_96 : List V7 := G_94 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 1000, 0⟩]
private def G_97 : List V7 := G_95 ++ [⟨-500, 1000, 0, 0, 1000, 1000, 0⟩]
private def G_98 : List V7 := G_95 ++ [negV7 ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩]
private def G_99 : List V7 := G_98 ++ [⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_100 : List V7 := G_98 ++ [negV7 ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_101 : List V7 := G_100 ++ [⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_102 : List V7 := G_100 ++ [negV7 ⟨-500, 1000, 0, 1000, 0, 0, 0⟩]

private def L_0 : List Nat := [1000000,1000000,974853,0,9,149417783655044268612633,1771759332631582217358,17053134451084676398399,1771770150164752184350,50716435802335892127133,74561248066444107932823,61273127636225214244226,1771779555908094792962,2067062158602702568714,14,128001,2,11968,64011,128018,2,11968,64015,51236,6,3648,25611,12812,12824,12825,12826,384073,3,3904,128009,64013,768108,6,10688,256009,64012,192024,192025,192026,384090,3,3904,128009,64017,384044,6,31296,64012,64017,192023,192024,384026,384009,6,31296,64017,64020,192023,192024,384026,32026,5,2368,16017,16023,16024,32026,128033,6,5696,64011,64015,64023,64024,64026,384076,5,10688,192004,256009,64012,192026,133,2,68,90,141,1,90,256096,5,33856,64004,64009,64023,64024,19,10176040977,1631264792,4154097690,14490534153,33231950097,25802608920,22112522522,112968268,24652833361,46916788826,13372920466,3219231505,7402992408,29414170,11461719121,21842551896,46484771930,6345602584,22381455002,3,92559104,67767425,73829250,28,49153152,6,10688,256009,64012,192024,192025,192026,3,282997976,260817049,283926298,24578304,3,3904,128009,64017,7,58127744,65635273,648048913,1377945938,90667415,1629972441,1543740634,49152065,6,10688,256009,64012,192024,192025,192026,7,461424256,481186820,684185673,71910221,166747096,59091609,311823706,24578305,3,3904,128009,64013,7,461940416,721949252,793347785,56088525,248322136,357873433,787659162,24576066,3,3904,128009,64017,6,113004736,331939268,63738569,16043404,835573201,534432088,24577154,3,3904,128009,64013,2,212283730,240995928,3277955,6,3648,25611,12812,12824,12825,12826,2,258506372,170493338,8193156,2,11968,64011,2,113483268,3390295,8194309,2,11968,64011,7,45102144,9186948,23597452,583483343,233164049,23654425,552846170,3276869,6,3648,25611,12812,12824,12825,12826,7,97663232,191711364,230229001,26979341,983330895,105780696,229579738,8192068,2,11968,64015,7,138477504,254035460,1781764495,6538708,307074007,424987032,68710746,8194307,2,11968,64015,7,135408000,53539908,11645708,1666599887,103403089,429381655,362688792,24576070,4,3904,192004,128009,64017,7,90672000,278779332,32079113,70980749,47618705,47012249,436038106,24578311,4,3904,192004,128009,64017,7,43293760,567951172,120215433,45638733,3922257,129262873,763052506,24578312,4,3904,192004,128009,64013,7,83297664,416721355,104775692,131808599,233864408,107255257,255966490,49152072,7,10688,384004,256009,64012,192024,192025,192026,7,111046016,103285380,18541769,76269645,217283096,187597977,263489626,8192261,6,5696,64011,64015,64023,64024,64026,7,52432256,33725572,30626249,93130445,313822680,307831129,24411610,24576265,3,3904,128009,64017,6,27300612,107959435,1561678415,20818260,1141400664,16881178,8193162,6,5696,64011,64015,64023,64024,64026,1,11576090,8192259,5,5696,128015,64023,64024,64026,3,101507076,173322136,167521434,12289163,6,22592,64009,32017,96023,96024,96026,2,36635282,94237658,621580,6,1088,4804,1609,3217,4824,4826,2,13414596,118470089,1638540,2,2752,12823,2,32928708,2610322,2457739,6,3008,6409,12817,38423,19224,38426,2,68958168,67385242,8196108,5,5696,128015,64023,64024,64026,2,278064472,21103833,167947,6,64,1295,1297,2583,2584,3866,2,599382159,69597137,9357,1,90,4,151187593,4700426,44396049,1214808,8192132,5,5696,64011,64015,64023,64026,2,10541208,220262746,9,16350289944,158057538384152,782611558097178,273389017252440,213799401689690,157285609690202,185444279977496,918298439480858,753274837382810,0,8,12835094808,11311157848,8245174874,459138136,28027106394,1377412568,2156328410,10226628121,6,46387907,15666880,87021316,220239749,59204038,875861058,10,9571734104,7060742746,40868033368,9619067738,588088601,30370883032,29932008984,102013564441,119002580506,39977789018,6,68693248,539352708,145653319,1480302213,44795014,430794178,13,5005295889,14327214360,25598144794,603533972,4259943192,553440026,100999959503,14631101527,22651712600,1500054617,49051006042,14579819992,2449171930,4,454630660,359932999,71286470,457940226,10,8724504,121552922,15871004952,3405230362,10852020824,55685978,26645242970,459138328,11604039193,879584794,6,46387907,15666880,87021316,220239749,59204038,875861058,13,3086037018,7711199505,21840920858,40992297688,34405360472,882463578,62578025434,3030488154,14194828760,26105570778,39884535320,105017513497,125597300250,4,751542724,314524039,946056773,1395061378,14,15803617306,17516863761,29405679896,12355698970,12297658968,9014530650,148271960,6303318874,11852047448,34132763738,9095877785,410260761,2688677336,7291610649,6,3035272,18310851,298756804,230407111,55634693,1281707330,13,155672,305999898,10064535832,1433174616,5636895576,757965658,9860035546,12855419994,224879896,3736857,5648799192,5561558490,26270045721,5,41299264,88369735,588465989,61669062,842315650,13,2100760593,90107928,18936844561,16997736728,1227985178,25969762897,3197395538,4168868440,11027042968,600134417,3206292561,14149854296,28755506266,5,12816840,105067712,55098564,53898886,612686658,10,6643720465,16543093016,9339007258,8466588248,1425785690,20083549274,5525005592,24193656345,586405402,5346490010,6,16174787,58008384,471478789,3749121,28179078,922467842,12,4785721617,12189720856,6532223578,2439144216,49979327448,3040007256,12697863258,238765337,422552858,12200797656,4653250010,10147530264,4,85762624,5532740,144461639,77701894,13,4374778124,22862864666,1487843986,1739686680,50813023183,5438325722,5714981975,10889491544,44177835098,6007420376,6335444505,5089461786,3276613210,4,408533956,336942151,68324166,789146434,10,1150074906,8829059352,1615131418,7519826776,9807160282,9062397018,3736857,31918843417,13428250,6810461786,5,41299264,88369735,588465989,61669062,842315650,12,13594607642,374558988,13467885841,22822838552,8513138970,3493540698,7409759320,28170572890,2856797465,2279912920,798586330,10745353753,6,21344192,162891908,259427719,146342789,16300550,1324844290,15,2100760593,502542362,18936844561,16997736728,2476888346,25969762897,3197395538,8294306392,1871479386,600134417,3900560152,4643250970,3206292561,13924975704,24112256090,5,12816840,105067712,55098564,53898886,612686658,16,4045455369,427085834,1314603025,2379853848,32453517583,15103652122,7174824521,17994052184,3174380241,4951135000,783668057,39940420698,9115538712,4385461530,6539519513,17449944602,7,43132611,36263744,256937092,70030087,13897217,8016326,1331987586]
private theorem ok_0 : checkLeafNats false 21618 G_1 L_0 = true := by decide +kernel
private def L_1 : List Nat := [1000000,0,29242,0,4,1839943012021509112897,1789571977271595134042,104778388639078993157132,30401121098560895034481,15,128001,5,11968,64006,64019,64027,64028,128018,2,11968,64015,128036,2,11968,64019,128073,6,2112,32006,32009,32014,32027,32028,384108,3,3904,128009,64021,384090,3,3904,128009,64017,15362,4,1856,2569,2572,7707,128004,3,11968,64006,64019,192012,6,15936,96006,32012,32021,96022,96028,768010,7,77632,128009,64012,128017,384022,192024,192028,64009,3,6976,32022,32028,192044,5,15936,32012,32021,96022,96028,2930,7,73,2250,145,216,1433,2459,1244,2938,6,73,2250,145,216,1051,1244,131,1,91,24,1566134272,5094461450,2878394380,2780573717,499683350,269484056,4233285660,16558289286,28666384787,37884989846,19269792345,19479798363,11099038478,702567185,2089026332,7556453461,10436666454,2723976403,4649981269,3359606104,3594007897,41425241496,31715177881,16796665436,3,8155904,638017,202302786,27,24578304,3,3904,128009,64017,3,346979846,204478422,617146652,24576065,3,3904,128009,64021,7,224185152,519875270,1487052558,2075826707,66963221,18401494,552174236,8194305,6,2112,32006,32009,32014,32027,32028,6,82973120,353816966,9908105,30843153,273199768,516506844,24576066,3,3904,128009,64017,6,222419136,2062919375,38910163,57328088,381193945,74515995,8193154,6,2112,32006,32009,32014,32027,32028,7,166053824,254149830,321781641,159400593,21890901,15942230,407004888,8193155,2,11968,64019,6,563864271,667944019,957681046,903663513,549045339,475689436,8193156,5,11968,64006,64019,64027,64028,2,19536465,175904982,8194309,5,11968,64006,64019,64027,64028,3,56256457,216598363,95823260,8192069,2,11968,64019,7,208305088,109238353,262466261,32475864,35494873,516434779,520021468,8192068,2,11968,64015,7,269318976,98859590,366133071,1048903635,97961625,116572379,73385052,8194307,2,11968,64015,7,117155392,189277254,524401039,1060718803,264939161,367884955,745185500,8454,1,92,5,25928384,181899785,105146193,137805653,394620252,8327,1,92,7,201473792,176519622,132193617,232016216,92321561,417241307,456935836,12289160,7,2112,32009,32014,32024,96025,128027,64028,7,115553408,49221318,112168017,272232403,92179352,527434521,172580059,8265,1,89,7,148723712,295888646,121475406,441569875,519358489,101638747,225990236,8330,1,89,7,19371072,223495374,55102035,1058753814,1074691737,543566939,393273628,8331,4,70,89,91,92,7,1747008,47210502,77187087,100523411,47256086,60295003,95254364,10505,4,70,89,91,92,1,38052764,180490,7,73,2250,145,216,1433,2459,1244,1,206832476,180296,7,73,2250,145,216,1433,2459,1244,7,25429824,204212366,458512465,299809880,47649433,838756955,17334684,180480,6,73,2250,145,216,1051,1244,3,496690698,462290129,861817755,180295,6,73,2250,145,216,1051,1244,6,116322560,648063686,1182467086,888443859,164920213,1111107100,4096268,3,6976,32022,32028,4,9885514,26892049,10199254,75248860,12288076,6,15936,96006,32012,32021,96022,96028,7,72033472,786757254,46389644,881122323,26319704,2745305,234462492,8192269,5,11968,64006,64019,64027,64028,1,33182742,985358,5,1856,7686,2569,2572,7708,6,443179782,90056202,143880657,11765398,159771033,294387868,983310,4,1856,2569,2572,7708,6,137808524,15103381,233631766,288534488,499351259,304713372,10,673192284188,35850891190678,944272818774,298379041575516,34400091022428,440638346122646,82030442718617,648157740909980,157028566140636,112827178825500,0,9,3265909334,39797092956,14989710102,24105812892,28208731222,1608140117,9014887772,24731055512,13562365468,3,639915331,13500736,1388594306,8,17791443529,32773243798,23243494742,36329608540,34756060566,67709842841,382289436,15993259804,3,221480259,408881792,47762305,13,65965244828,6112064073,5412807254,29487587932,4531098265,69006348955,20519510806,7792833627,9821099100,4233405782,34505045404,51884045852,96419657435,3,489109635,1080931201,15128258,19,8068603926,1072349212,15608557974,3943842204,31197299273,16443511387,29102879381,57493131929,69122204315,14879757078,42006619036,684234069,10143221078,15244973404,17850410392,35323856281,19818116636,42363995740,14951036635,3,400114240,33835649,1239210306,17,11715567638,19501650326,27101606473,10618421834,1159357009,980472411,107440321179,30781707356,56946631900,24503756118,6596060568,34208302489,30136890779,23000610332,28530431580,77313820379,34506483420,2,283059648,224579778,14,11837648918,14043804054,110146761116,9537159772,116744846,45625098907,34549912534,1026757723,2062611548,50846069974,36968912281,16921642395,69184484892,39784572635,2,583756035,1143355329,7,20479230358,13051564636,8987222806,1395213084,1004901785,10156705499,16974178076,3,78061187,174929793,84143874,25,12047290378,2372259857,329326614,17268322331,13579370524,6536274321,31678382665,7985287771,14803624540,36795941523,2499363480,8456487702,57160717206,3878745169,45853955158,6362674264,5084148827,27136357468,6213571931,5865911644,23556146584,14265042459,16615134748,22181709403,26717173532,1,42468289,17,995098652,10489229718,10465931673,271131036,9935622729,3400811082,6501298779,1912083082,5601149585,7157728214,1066996828,58546034073,33885037979,10429531675,23359223385,43432040028,3677144860,2,3310723,60878144,15,29322871196,858526299,30576353884,15316062875,6031397654,28937655254,863007835,1275487324,25147069654,1365464409,34380793241,41883551131,7658509852,3962291931,22332401372,3,389607299,503292417,30967810,22,24253837334,15588347929,10936684572,31872770441,28127740298,86469849494,73468539292,1799889482,28252078681,9803137678,26332996245,21441418006,16376828697,96062694300,4234773590,66599613532,33311008092,61828003224,40018740633,3603330585,50788513308,5978760793,2,625724163,64074177,13,7660802454,20813156764,5385617993,7598150235,4132676245,15860492,4612883222,3560665884,3481597014,9242342748,2300360086,3671283419,16919422748,2,174039937,78034818,14,1019940886,43473846684,752865865,28033385430,2439099478,3932259419,16854758492,2046293340,13118129560,34036065689,19475203483,23088170524,4065777244,4659926747,4,302906819,880512,730279745,7624002,14,5854323094,15638077852,7896924745,1309241941,32798155356,7518933651,37467546265,10622304923,159499025,18981888790,2583282774,3589907548,1399063960,5512005211,3,231602179,480119681,46075266,18,2394960284,15844803145,5205570139,6156690012,8457405075,856355477,20015239835,463069964,10651518038,813880411,17361867868,7191061852,14444447128,33395754393,23088215451,18435663452,13471205083,23896975068,3,60890563,572474817,47697602]
private theorem ok_1 : checkLeafNats false 21618 G_5 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,166338,1115291,0,0,19,128001,2,11968,64011,128018,4,11968,64011,64026,64030,128036,5,11968,64011,64024,64025,64030,768108,6,10688,256009,64016,192024,192025,192030,128090,5,2112,32009,32018,32026,32030,384073,3,3904,128009,64013,768006,7,10688,256009,64016,192024,576025,768027,576030,384044,6,31296,64013,64016,192023,192024,384030,32009,5,2368,16013,16023,16024,32030,15372,4,1856,2569,2576,7710,128082,7,2112,32009,32018,64025,32026,64027,32030,128033,5,5696,128011,64023,64024,64030,131,1,91,174,2,88,94,768014,7,10688,256009,64016,192024,192025,384027,576030,384065,5,3904,128009,64013,192025,192027,166,4,88,89,91,94,242,1,90,244,1,89,28,977899520,29926178825,17057992720,39022866456,948129817,25489199131,28562047006,47894426187,30935061069,431440473,44192920158,68544525006,143972618971,57531781966,42297140056,45440955225,14234227547,79171769182,1892267024,11648820247,31858603032,5639595034,117029508568,30051870232,140775429662,118748014174,15273727707,4168525534,0,37,49153152,6,10688,256009,64016,192024,192025,192030,6,93270029,1947115598,518589584,4182221143,3575863576,4868282078,8194304,5,2112,32009,32018,32026,32030,7,419249344,3548747017,1345704334,3863266840,3701484249,3028979547,2676206558,49152065,6,10688,256009,64016,192024,192025,192030,1,2336921502,24578305,3,3904,128009,64013,6,902711689,1827487821,414639570,1239941591,121069912,1788890078,24577154,3,3904,128009,64013,6,1250166859,1291563853,1274637847,821260184,542137691,2196671326,8193155,2,11968,64011,7,150902656,388598091,841654413,308848208,309385623,991560344,1156591966,8194308,2,11968,64011,7,109534016,260255435,339240845,451907856,738132377,2060542747,728112030,8192068,5,11968,64011,64024,64025,64030,3,794972440,73667033,262443550,8192067,4,11968,64011,64026,64030,3,60708505,426810203,952652766,8194309,4,11968,64011,64026,64030,4,15035152,468135831,79909977,1278928222,2457670,6,3008,6409,12813,38423,19224,38430,1,1164112862,2055174,5,2368,16013,16023,16024,32030,6,763457483,301877456,471577687,1841530904,692181849,885652574,8192071,7,2112,32009,32018,64025,32026,64027,32030,2,840953298,4092379,8328,1,89,7,159295616,1590452425,1191220944,2068831826,1631482649,2046836635,1686508126,8192260,5,5696,128011,64023,64024,64030,4,151311497,193861453,447794962,140534238,8192133,6,5696,128011,64023,64024,64025,128030,6,58875787,625957133,1193724823,268451800,451331035,1065481694,8265,1,90,1,14156248,8456,1,90,6,157747278,178535696,2107570391,2527925208,1216021017,2898092510,24576074,6,31296,64013,64016,192023,192024,384030,4,533856841,423043661,570446350,22312215,8192267,5,2112,32009,32018,32026,32030,6,2503598091,6872784,1243115671,788870936,563498713,2982221662,8716,1,89,4,2149297997,4958451351,2359928795,3841217694,2048077,3,4032,16018,16025,6,1126968715,1540645399,2504115608,2159811161,1124780187,2720893022,1638478,2,2752,12823,1,617146456,8199182,2,11968,64011,5,507943049,229676823,442696857,357245466,1036421662,24577037,5,3904,128009,64013,192025,192027,4,753651661,350258510,731337232,1154224155,9231,2,88,94,7,645041152,1577286089,3020349837,1624660560,4452816151,4958149976,7436648094,24577040,3,3904,128009,64013,7,596100096,5659572171,431650829,269598231,1638574681,2860888218,6324926046,2457868,6,3008,6409,12813,38423,19224,38430,3,2027437259,829228439,884509019,990220,4,1856,2569,2576,7710,4,226745938,3180439,225050522,808126619,49153036,6,10688,256009,64016,192024,192025,192030,7,581099008,5349821067,1370157453,7420344345,3104533466,2051811483,3535975262,9219,1,91,7,244830464,3465674891,332038800,1363857874,1289447831,768508697,2382881374,49159176,7,10688,256009,64016,192024,576025,768027,576030,5,843247947,1378414231,3430895832,1931747545,3043345886,8194312,7,2112,32009,32018,64025,32026,64027,32030,7,1188673353,1138010765,554955536,290589906,705102297,3213370203,1238533278,49153160,7,10688,256009,64016,192024,576025,384027,192030,1,963957464,9221,4,88,89,91,94,7,105123904,6346801355,2066237970,1309276439,2066191641,3178907163,3351440990,2048273,5,2368,16013,16023,16024,32030,7,91190080,311893257,69826071,2673368216,1549410841,175511130,2830528926,2048082,4,4032,16018,16024,16030,4,190389065,567033998,1132757016,9453150,3,42457278448798,1185814953854494,1390921684633502,0,9,35622265417,165268263512,184190886494,10011022168,109488636766,52147463320,134710162903,252611896798,50737997336,0,11,7606104649,83683258968,18325369688,28009747294,36818248856,68428625054,3209471447,68126062040,65568081374,27253691928,5110638302,0,20,70202827337,108317921880,86788035161,158888538,120188883547,32124224094,21917070167,96034538328,108827112286,48126768024,157014135966,83408291287,92666582553,106683401755,16721102425,68953654875,104238073438,34871056030,15594776283,79076615902,0,16,26312450078,8187261513,7998480983,49088373336,137961026142,58485527373,159179551576,228314485598,173161845655,2971087888,103457334302,28878374040,30630946263,204391626264,228716619294,57839523417,0,15,59574981193,121162482264,37887095386,50450551390,7454987085,15998542679,2716910424,35410068318,2328757143,63311058392,3809941016,11460126297,83974448734,1896867547,19993822942,0,8,133562843981,205535097687,97126163288,337449202526,102197908952,5222692315,102494782942,6602827288,0,15,70551532105,6663184984,41688179422,2764702541,45934179150,38741173080,35453604702,13346817047,18962908312,26427000280,30051870232,30959478363,41867564638,46398158558,6773016478,0,20,19252658206,37694321225,150913368666,256617149144,11747046221,15033787216,250535416663,70410060632,230628246366,84121949083,22191547415,137353860249,200631661726,253405685207,455962097112,535357662686,72773482008,193546032667,419498391070,159246972830,0,13,89112916553,890012248,50534589261,47090733911,80683651928,86872060766,58396546520,22266496475,31676937752,26327098971,92361774686,26821605022,83945158366,0,16,4089676375,38418670285,299621806808,8442262352,19729728344,25381524313,14365700958,63145853851,33266050072,97271723038,34349561303,189592421848,31676937752,29839910430,153532937886,75221993182,0,20,58069701193,75624165975,48600674904,53765816921,40076374618,89603904094,96023552855,9495954266,59344118622,114792661915,5181465753,43429008542,59864790487,71448221144,185955821022,394622488,9178076697,79108646426,47322465822,49533765339,0,12,52082741848,84073828953,139696300638,16527143757,74478281624,107589268951,234996131288,339062941150,103610209816,254422079006,31961015902,210541291422,0,15,14166954569,3092931408,157843542872,77961192281,4196184926,17489220494,153925575575,53022954520,106507392030,172859643351,216810005976,316953183710,103610209816,204274939422,91200141214,0,18,11605901342,84719735369,149887320664,20205339225,463862842075,24985813854,5992187032,30747026903,134261949915,177357518361,138409960986,297777219099,49770620505,214487197275,23357662874,205982471838,45269456603,311953712862,0,27,14982164489,476983309,119971856,20115542039,10651627544,5203992602,25513828382,72470680142,51135148626,66665874010,17205781083,39283446477,16110818125,640189264,89383965527,44715336537,179067368286,62362137625,18548798490,74385155099,5992187032,22462014942,20767082009,106130589275,113784739422,156064544475,25856075486,0]
private theorem ok_2 : checkLeafNats false 21618 G_9 L_2 = true := by decide +kernel
private def L_3 : List Nat := [1000000,0,560589,0,4,149363074413067814810679,149362501469842304226418,76860193345936436544874,93372049789553561836979,18,384001,3,32704,64008,64013,384018,3,32704,64008,64017,768036,5,68288,128008,64016,192025,192029,768108,5,10688,256009,64016,192025,192029,384090,3,3904,128009,64017,384073,3,3904,128009,64013,134,4,70,89,91,93,153609,5,9152,25609,12813,38422,38431,1920033,7,83264,320008,64016,192027,192029,576030,384031,131,1,91,174,1,93,142,2,70,93,193,2,70,94,166,3,89,91,93,242,1,90,244,1,89,210,2,70,90,15440,4,1856,2569,2580,7705,23,1165062158,2944421917,151408671,9243640206,1601073744,1903161942,27555148377,13496115805,5484245599,9593951054,16481612630,10452521817,3080655761,4565877654,14957667231,14258975837,31825364381,2939893215,49922844253,1194825375,7131289437,17406838623,9263761311,1,49912512,41,49153152,5,10688,256009,64016,192025,192029,7,43662272,773125318,420462089,22197777,1312433881,92926749,567736351,24578304,3,3904,128009,64017,7,320661760,81540617,38693456,59304278,1171531801,582065883,708862621,49152065,5,10688,256009,64016,192025,192029,5,208692358,329266633,23276494,707566873,636342685,24578305,3,3904,128009,64013,6,250472262,97505417,48733777,253216274,108962265,585919135,24576066,3,3904,128009,64017,5,438735113,371356561,22597975,310114201,602718941,24577154,3,3904,128009,64013,2,482589005,101887135,24577155,3,32704,64008,64013,6,237470664,595203659,31662285,785041,129683998,56705119,24578308,3,32704,64008,64013,7,81638784,200946953,33063309,95726800,3192342,1237699993,491897819,49152068,5,68288,128008,64016,192025,192029,2,1449805,236202642,24576067,3,32704,64008,64017,5,209720264,395593871,119546774,112918233,62103967,24578309,3,32704,64008,64017,7,40542976,71259720,189297869,68109396,421025238,1441554841,364417755,19660870,7,22208,102409,12817,76823,38425,38429,76831,3,230149007,355486489,6076125,9837574,5,9152,25609,12813,38422,38431,5,144402571,423554134,671247001,357441245,377043167,8327,1,89,7,107516928,492842758,124820744,67146445,292043604,842958937,141908831,122880260,7,83264,320008,64016,192027,192029,576030,384031,6,206559243,69949327,10998804,132517462,222081819,210283039,98304133,7,35392,256008,64017,384022,960025,192029,384031,7,191293581,68362577,126700884,22736918,214457883,314343837,146717855,8455,1,90,7,103457728,434212233,122820561,53920406,905939097,488133851,359262045,14745861,6,9536,51208,12817,76826,38429,38431,4,302630281,10577357,354031963,571320989,24576264,3,3904,128009,64017,3,231658130,73425373,132810079,8713,1,89,3,690791122,198972950,200353375,983114,4,1856,2569,2580,7705,6,299068358,1794313,8346577,698648601,302458843,268874205,24583179,3,32704,64008,64013,5,284513289,187245837,145440018,751516061,62167518,9226,2,70,94,6,205346953,150927633,293247063,1055376537,671237533,42157535,9228,1,93,4,486623366,779372041,81394961,288668889,24577037,3,3904,128009,64013,7,187293824,1815004619,409705421,779848017,265897366,1175105753,132719323,19661065,7,22208,102409,12817,76823,38425,38429,76831,6,544997519,6159767,420975385,259786779,371494109,307420191,1973257,7,1856,23046,2569,2576,7705,15389,7711,1,45152415,49153033,5,10688,256009,64016,192025,192029,7,401596992,700289288,411205965,164768852,181500825,33478366,188452639,9219,1,91,5,405876168,368982733,431011281,945936537,19301914,10503,2,70,90,5,114131462,238897550,145928982,132369113,175077087,3556487,7,10694,11401,8208,31001,10714,17115,13917,2,118684825,989678301,9221,3,89,91,93,7,37409280,97765768,736667787,11381200,471300822,928170585,446445919,9830670,5,9152,25609,12813,38422,38431,1,539470237,98308617,7,35392,256008,64017,384022,960025,192029,384031,2,560006863,316114907,9830543,5,9152,25609,12813,38422,38431,5,135548553,600948558,204102615,119502297,81361631,9227,1,94,7,34616192,12390153,244420813,91319569,124430043,442004893,142725342,1843472,6,1088,1609,3213,9629,4830,9631,6,451264774,57686985,125733261,69862164,662887001,172264415,24576131,7,2496,96006,96008,32013,32020,96025,96031,3,7761216,183255517,190137759,24580106,7,2496,96006,96008,32013,32020,96025,96031,7,148092224,370034569,129647505,1298597145,627157787,31369437,13337439,9832720,5,9152,25609,12813,38422,38431,3,930257,27501522,33759380,8273,1,93,6,102808009,33750417,8603991,472372761,741013085,459457695,0,0,6,12929057353,49833394777,40543838813,28634371545,1233634905,4550825951,0,8,11235836639,7660889119,2547573841,3795301465,1081910365,6933755295,57599956441,37677549149,2,23228801,328371138,18,55708963229,11912839753,2228765261,5049573966,18207413134,16595149785,1180890193,23771415645,752120927,974517405,2349212957,456504727,15390234079,9582593627,6453167839,2559051613,25668405087,10247366623,0,8,5703352733,6632923741,7203672991,465609821,7497721311,27541042781,4006032991,2442823517,1,85261952,18,32458236489,6006538841,34737005149,8167490143,3304600413,20260160415,3525944401,1317856406,952321302,5683512605,11127252374,4439754205,15287416409,15767787101,9801782879,13568984799,14064465759,970233759,1,23602626,10,367321673,18009363421,2438460497,1779610713,17141360029,6245135833,3665294941,3385943647,18267154269,2626136031,2,28805955,88971265,12,5583622557,26475672137,42208449117,36910588889,768971807,21046563933,13407057369,1938724441,78504638045,3749762655,34837469021,10606720991,2,138092099,8343232,15,2055659913,9303642697,15341699673,8580260573,20115825375,50902979549,68371543193,11101005085,7106680281,22424749658,59206567517,12084352606,12735592159,18499557215,2168629215,1,386757698,16,21672915529,17134662222,17894253151,10203140941,60399489949,1164305311,330736721,6600066137,14730896477,9244628118,3888428447,15494624861,2529314461,6793647837,11139327837,17627006943,1,47445249,13,6263550557,17038570207,4271498062,6718624861,55699301529,22941172893,9288000918,3441489367,21224891869,18039084637,9311368927,29350647647,6567397343,2,57734785,111886978,12,4500177309,27372221001,24039686745,1738371677,8670061407,1459663773,356668497,19232454105,13069882969,11965650525,11688986335,10780235615,3,160666243,19625857,197957186,9,13680943689,37633643101,14073279327,7781118877,6682899929,5049312857,98460837469,53950392157,4112422879,2,140898945,21786818,9,19225170505,32491483741,10846696285,1224316061,15746823581,2162656671,2777462361,1046206047,982173533,2,169094211,70405568,15,48230167055,11142922783,21137744607,21244576605,15866254287,8716305494,1451308439,31582422429,19576382879,12887995993,137520322141,42679330399,10192783067,27639404253,31904106207,2,485670083,78758272,25,10348126217,4484050957,1781260306,1151938587,14929440797,2290946591,26662515277,12528607826,2077901399,29462590045,11215360606,407008080,10424664921,26610594653,11564311390,6599844756,16482690077,4904547423,12411245846,17741874777,17963398751,1273566878,33242031835,33633060575,2049267615,2,81170755,334964098]
private theorem ok_3 : checkLeafNats false 21618 G_11 L_3 = true := by decide +kernel
private def L_4 : List Nat := [1000000,0,594261,0,5,1815445724410088725555,69462799659034250868008,149379263181454819540044,149373644641276952829047,149375656695801867838486,20,384001,3,32704,64008,64013,384018,3,32704,64008,64017,768036,5,68288,128008,64016,192025,192029,768108,5,10688,256009,64016,192025,192029,384090,3,3904,128009,64017,384073,3,3904,128009,64013,1536006,7,35392,256008,64017,384022,192025,192029,384031,30764,6,1856,2569,2576,7705,15389,7712,19209,5,1088,1609,3213,4829,4832,128033,5,2496,32008,32029,64030,32032,131,1,91,174,1,93,142,3,93,95,96,64065,4,2368,16013,16023,16031,166,3,89,91,93,42994,7,264,4561,20695,7835,8605,5086,4319,244,1,89,768082,5,31296,64017,64020,192023,192031,15440,4,1856,2569,2580,7705,384017,6,2496,96008,32013,32020,96025,96032,22,2432995357,50270800,2140844630,2264429145,4604731997,81284235982,7906009942,4550587225,46892598169,17659810720,19774149650,2161615895,12137067549,1761326112,8737805718,3710928287,28887766621,3757463136,18764830557,2382575455,16343373664,132933600,1,71252672,44,49153152,5,10688,256009,64016,192025,192029,5,75224649,199215249,1328942105,280808477,1145099168,24578304,3,3904,128009,64017,7,54248008,2221908624,2295810897,441750425,406706141,140921566,204245087,49152065,5,10688,256009,64016,192025,192029,5,323545865,7513297,464987289,139419485,59021919,24578305,3,3904,128009,64013,3,75688657,281839575,170795936,24576066,3,3904,128009,64017,6,212306313,248265361,266688471,254135577,444241501,102797151,24577154,3,3904,128009,64013,2,423405325,74543392,24577155,3,32704,64008,64013,4,754799115,273435607,441878425,387539867,24578308,3,32704,64008,64013,7,83027776,26627528,150449168,133831444,826322073,152672031,65432608,49152068,5,68288,128008,64016,192025,192029,6,65970248,127433871,133318487,10562713,126839133,10116064,24576067,3,32704,64008,64017,5,278815816,277421647,154601113,136201245,10112223,24578309,3,32704,64008,64017,6,36946112,421519944,7207828,48585243,187863838,215425119,4096070,5,3904,16009,32023,16029,16032,3,134040136,214691535,277065817,1235974,5,1088,1609,3213,4829,4832,5,206691019,7140054,507873497,737887133,321356768,49152071,5,31296,64017,64020,192023,192031,4,239005266,128850647,53948637,33475040,8328,1,89,7,153961472,49525385,47111629,55530836,29129558,726865753,205637023,8192260,5,2496,32008,32029,64030,32032,6,283915787,61815117,38413332,8658518,377336219,12159327,8192133,5,2496,32008,64025,32029,32032,5,709877067,204095119,309909652,71427543,302144992,2744584,7,264,4561,20695,7835,8605,5086,4319,7,199951049,818979920,850674257,385050137,174567453,105202398,102948831,12288261,7,4544,56008,32017,48023,72029,48030,24032,5,32742481,9005780,14320475,97565853,52074975,24576265,3,3904,128009,64017,2,205581853,182984288,8714,1,89,4,633460169,4920913,110323474,120822807,983115,4,1856,2569,2580,7705,6,203328776,108328527,363078742,375967257,101058717,153694879,1638476,2,2752,12823,5,17136073,4302417,193588503,15901277,126221151,24583180,3,32704,64008,64013,6,142819977,372727949,53591758,483025181,47865502,111626079,4097035,4,2368,16013,16023,16031,6,77672905,87500942,780904471,144515481,441679005,331153888,9229,1,93,6,802787401,327208590,119321751,621488089,167569181,112907424,24577038,3,3904,128009,64013,7,217745856,447333128,995216013,619720465,816869017,92360863,190258400,4096266,5,3904,16009,32023,16029,16032,4,156558408,185499407,134572375,36505821,49153034,5,10688,256009,64016,192025,192029,7,469083520,693406216,447163021,2899729,123789526,90383771,76317151,9219,1,91,6,33861312,321911112,236394829,260203857,556707545,62977440,49154312,5,31296,64017,64020,192023,192031,4,433939150,424475478,440190489,141687008,32769160,6,21824,64016,128023,64025,64029,128031,2,213387097,767690205,9221,3,89,91,93,7,6110976,655616136,136166989,142079888,401773085,324177631,730281184,1229071,5,1088,1609,3213,4829,4832,2,192576797,17317664,8196618,5,2496,32008,64025,32029,32032,2,332405835,883427087,1228944,5,1088,1609,3213,4829,4832,5,187071305,191973069,279966350,44658647,584612832,9228,1,94,7,1600064,5976840,28587275,112260689,34574358,268583517,4461408,49154314,5,64192,320009,64017,192025,192032,1,82889248,8465,3,93,94,96,6,200776969,10456846,61652176,56693718,398780633,396795360,8274,1,93,5,210504905,237526030,261709273,510094173,126285472,12307,1,93,3,335607305,1136260761,1009133981,24576131,6,2496,96008,32013,32020,96025,96032,3,227936285,46234910,113465823,24580107,6,2496,96008,32013,32020,96025,96032,7,156570752,366312585,164448209,439731415,751297817,535324893,407840800,1231121,5,1088,1609,3213,4829,4832,1,119397727,4,2674596631133,635909973085,228374681437,11192512718688,0,9,8740454985,22891860569,26907157085,4374619289,23218021533,40088606169,38770226653,5300275037,27761768288,2,126263105,120408768,15,7893115465,1591099985,791114335,15332340448,3459306577,6534423639,510858329,8838952029,1455907935,13962503639,19127518681,10918974941,2990220767,4079626077,14205888352,2,93980865,105852224,10,9065243165,25659376201,10385633870,7906268121,763728928,3028874321,12070671453,27575481949,48083646304,8151025696,2,55366977,152338690,4,8753477081,31621252701,4303681375,173565920,2,32079680,93105154,10,22700044873,9539912281,297038688,721191889,10285929504,4158641233,5698905565,3210311519,10916222816,4708997088,2,116264769,110025410,11,7236514336,17618805472,1561416793,1277301853,6352430233,24572290521,2335421917,53831943773,42618681181,2392319840,3154237472,2,168970945,172116352,9,1084731997,34123633376,554353696,39257527769,23046727133,45652387421,21023876957,31159719775,668153824,2,757474049,71524352,16,1037128265,1783792209,5075706455,36935000665,15471571551,16031150813,913404752,1354060816,70402118809,25956173085,7820240343,31193757145,60789380701,25691326173,24350119648,15041689439,2,940185985,14494464,12,8181895769,15951377248,3463578653,3906536537,273753183,36426307033,16879011293,16629913177,48232891997,25641035613,21102327647,296212512,2,552722113,58226179,13,3926778573,10560807648,2410820429,4883936080,29661590365,417412249,31909049501,9288754457,9317524951,13775812061,3756500829,20505843552,8280102944,2,98775361,89430272,12,8487842333,6937006624,17691763273,29928850009,11017466589,942109783,1719108701,1937769885,5352199769,23688144605,16198661856,33543067487,2,715349953,59941572,9,1058153033,20332368477,417108813,1200173920,528958937,27618207321,122706323037,84528281437,20588255071,2,216765377,96029440,10,7749562953,21132673885,15645328270,11585860559,5780227104,154629277,5388813725,10593375705,18128348768,14405703519,2,399308865,98297472,15,17813074447,64907473437,37116088864,21859607247,791098065,15264453335,41475257056,988648285,19941872591,576583257,49231205981,22037849696,51288074079,23261845344,14578186208,2,816872321,64038976,23,5935620105,4580421645,8401309725,11123282445,21868393033,9494336080,6424400478,9838224205,8353317713,358134813,13233955922,4035396702,2443523167,9191892119,8306169117,1592518045,12542174623,83338847,46122645213,13981697887,1648199582,2240874400,6537111520,1,393053057]
private theorem ok_4 : checkLeafNats false 21618 G_13 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,187752,133182,314762,4,120297307399425945828425,123171216450335932415028,8325178961990819310607,125238584852398717477968,20,128001,2,11968,64011,128018,2,11968,64015,128036,4,11968,64011,64025,64029,128108,5,2112,32009,32014,32025,32029,384090,3,3904,128009,64017,384073,3,3904,128009,64013,128006,4,11968,64015,64029,64033,128044,6,2112,64007,32009,32014,32025,32029,384009,4,3904,192007,128009,64013,153612,7,5696,153607,102409,12817,38425,38429,76833,128033,4,5696,128011,64023,64029,256003,7,5696,192011,64015,64020,128023,256029,128033,174,1,93,384014,6,3904,192007,128009,64017,192029,192033,128038,6,5696,64011,64015,64023,128029,64033,51314,7,1856,12811,12815,12820,51223,51229,25633,244,1,89,15440,4,1856,2569,2580,7705,197,1,97,133,2,71,97,19,1223737377,15926821319,5126091209,20646683085,8202469857,17686688465,29751231197,29705220833,5308031833,3550417761,1293906849,27578180559,9089090519,2057995229,13246342231,21599491543,26893301217,35062429277,19668903521,2,19780672,25424385,43,8193152,5,2112,32009,32014,32025,32029,5,1565720455,873068361,1031831321,766756701,375506209,24578304,3,3904,128009,64017,5,28360064,3039252363,1144461713,269530135,1877967709,8192065,5,2112,32009,32014,32025,32029,6,802429511,925781129,615033806,483025492,130465495,488348313,24578305,3,3904,128009,64013,7,162816960,1681673675,209002253,36708881,1500669015,550660637,155672865,24576066,3,3904,128009,64017,4,137191113,91762961,318460439,375315933,8193155,2,11968,64011,5,650387143,227133967,116860825,277407325,287518241,8194308,2,11968,64011,7,117887680,340078473,201756109,246385873,81568919,377136601,145564769,8192068,4,11968,64011,64025,64029,5,446592839,76647371,867993687,428383453,439974753,8192067,2,11968,64015,7,60028288,1198361099,837341071,37347988,1843412823,287881885,353765345,8194309,2,11968,64015,7,62562880,1389550023,1553306510,450797073,459879828,230090135,749576345,8192070,4,1856,64007,64009,64023,2,253870685,17793953,24583174,4,3904,192007,128009,64013,2,191986375,29157533,24576071,6,31296,64017,64020,192023,192029,192033,4,583256587,31489879,1230822109,352276385,8328,1,89,7,87645760,85522825,217994193,535426263,211807001,477931357,669889953,8192260,4,5696,128011,64023,64029,7,75839168,329912647,1162001547,295759633,432959769,1458234205,628148833,8325,2,71,89,5,251191047,420321355,91232269,137510228,685652445,3276873,7,1856,12811,12815,12820,51223,51229,25633,2,16516317,274733729,3277064,7,1856,12811,12815,12820,51223,51229,25633,7,45129536,1602088843,679334097,1051870167,308025241,637736477,1087315425,8192261,5,5696,64011,64015,64023,64029,4,297122123,349006479,106314900,873624477,24576266,3,3904,128009,64017,2,724621897,1744047385,8715,1,89,5,383092487,474067727,227307993,74745949,475001313,983116,4,1856,2569,2580,7705,3,265163911,149912146,129197213,1638477,2,2752,12823,7,77041472,247747401,218336077,168730004,1262808343,1079040093,613208993,8199181,2,11968,64011,5,1587718983,37615177,15621849,201233693,496872353,24577036,6,31296,64013,64020,192023,192029,192033,4,241659849,71893265,357184530,386047649,24577038,3,3904,128009,64013,4,1135695751,672664983,1150636381,939103393,8192267,4,1856,64007,64009,64023,4,836548043,865118351,602415575,8868893,8193035,5,2112,32009,32014,32025,32029,7,259737152,769236491,827163663,76130132,1061036119,509995933,325142753,16385027,7,5696,192011,64015,64020,128023,256029,128033,4,8969671,132696729,127285917,496575521,24578312,6,31296,64017,64020,192023,192029,192033,6,780061703,167817293,128935054,524995031,1528932957,1104704033,8193029,6,5696,64011,64015,64023,128029,64033,3,194894471,370263945,362442766,24576271,4,3904,192007,128009,64013,6,138072135,534652937,133030222,71045209,208733661,566273633,12811,2,71,89,4,373612815,428472215,267669597,284865825,24576144,4,3904,192007,128009,64013,5,110349831,341422985,232141901,596317070,385561505,4916237,7,2496,38411,12813,12820,76823,76829,38433,5,158193095,22898765,356404887,125335325,104346529,8273,1,93,4,22846281,448372697,390637213,298982433,12289170,6,22592,96007,64009,32013,96023,96029,2,411879453,288132833,8196627,5,5696,64011,64015,64023,64029,3,1141622855,515779479,911887901,3277331,7,1856,12811,12815,12820,51223,51229,25633,4,187521355,206078543,1862374295,1269142433,8192530,5,5696,64011,64015,64023,64029,1,370809821,24577042,5,31296,64013,64020,192023,384029,1,463695179,8192147,4,1856,64007,64009,64023,7,68862400,1371050631,804179214,2817787218,871788057,1710031389,858116385,24578067,3,3904,128009,64017,6,173508224,54291917,543643919,1053996631,1516877785,562706017,4,200947977392605,11311091049949,141380553418333,161496616699741,0,9,36964102729,29822902871,22917087837,20309746529,8957338525,518976417,48350414297,103614940641,37706860125,2,180620290,17269952,8,46732669533,11685610209,46396629857,16125740125,44895622429,65240893277,157608523617,8323885153,2,261560002,32379584,7,623469409,12208661463,318387169,1370182941,5414929697,62537323991,37387519581,2,135837442,186192192,8,10594468317,17415242209,2126304353,42568173017,20650300897,47869412957,27642787677,7364491105,0,9,773186135,65588793949,36826378849,648368993,82681332641,29308245079,14046999645,34102548061,61795317601,2,111173122,198230784,19,5302480925,7635918881,10187551188,44420964823,13592592861,80958112459,193632060111,132439741143,154815828705,10205057885,32376869839,39659303892,176655414231,152992023517,43447747681,41248097751,10448012769,30107797089,6356911969,0,18,5201805321,50366136786,140888392151,47563026913,18536546889,31606551117,41610207828,65846510167,53144257117,27594957661,34187518817,42197328801,23325377625,11365274909,6677374241,103040951777,18850526809,21029054045,1,199238466,13,1756135457,9381728727,9338380897,24351323041,16643585113,9023607901,11871950301,16538052065,6017431129,58665981537,17089541981,65663567713,6026197089,2,94739906,20329411,14,2465784393,42131874397,25887425121,1142014817,14900482977,24763278423,18298848349,20689896733,10499543,46717167065,141413066205,44975867361,39066371933,55554803553,1,294661762,16,142133543371,58941936079,2460897748,33594790359,23783977437,13732340193,4765180619,60198978255,12224398039,39876465377,1233331021,79151154135,3382441053,11921659165,13727815261,15791929185,1,149792450,18,614429,122262925775,46287352276,56957878743,140932833757,29811315169,7650935641,90759009231,115281925079,74182587357,151387812833,4809352279,1276179553,2373891361,29793261149,4612806493,8195577697,23039010913,2,165133312,57679809,10,59070050763,36072313437,37913437021,26319291233,5738521761,7387432221,9899775265,41876628957,21634852321,1703458913,2,113553474,28907200,21,15364677661,827240481,60747547083,35304706511,25002230225,65560891863,26294276577,5420999265,86315512523,204576973519,98649739991,15093924701,57013338977,101580436439,6133699863,16506955037,23613629729,21472802269,2445637213,70669411937,5605730401,1,185023618,12,90959135179,574288340,7946523229,48258339553,14145172313,2153726877,3527631823,38690604001,6360524381,12144510561,29324568417,21407361121,1,5720514,15,60762894795,117454225871,109605990871,40206590433,2522849865,31216317017,41503257181,4741088097,18374042593,4275369049,3312920025,8148964829,40607262177,23864448605,50839553633,1,87730307]
private theorem ok_5 : checkLeafNats false 21618 G_15 L_5 = true := by decide +kernel
private def L_6 : List Nat := [1000000,0,678943,0,7,149376704855709168925754,149377755089124184298635,89112777131664997401849,75728351576103410206046,149373929285294792399912,69803376084082854446479,1815012815243634744374,17,384001,3,32704,64008,64013,384018,3,32704,64008,64017,768036,5,68288,128008,64016,192025,192029,768108,5,10688,256009,64016,192032,192034,384090,3,3904,128009,64017,384073,3,3904,128009,64013,768006,6,20416,64008,64017,384022,192025,192032,30764,5,1856,2569,2576,7709,7714,192009,6,8384,16009,48013,16020,48029,48034,30732,6,1856,15366,2569,2576,7709,7714,19203,6,2312,7499,717,3220,4829,4832,174,1,93,142,2,70,93,128038,4,2496,32008,32029,32032,76914,6,1216,6408,12820,38423,19229,19232,244,1,89,15440,4,1856,2569,2580,7705,20,1581649949,4035301897,432972305,12586717785,21370290786,1264693969,3143209817,3824354146,8621233111,24178861021,3765359709,3189175449,14520415392,5031724445,21325010393,4764009952,37276603997,5116192605,440821600,726583330,3,137866816,4476929,13832450,39,49153152,5,10688,256009,64016,192032,192034,7,7766336,787540745,182867089,256979030,1148396121,62229536,965836898,24578304,3,3904,128009,64017,7,348678144,102018313,149972305,238548567,293734429,653584608,656500130,49152065,5,10688,256009,64016,192032,192034,6,55861830,613983625,18927310,571421721,243863965,311150114,24578305,3,3904,128009,64013,7,235132875,465266445,157877777,95319956,88931607,505957401,150991778,24576066,3,3904,128009,64017,6,63352521,356414225,77384919,328450649,336003488,186351394,24577154,3,3904,128009,64013,3,354315533,430404631,284392994,24577155,3,32704,64008,64013,4,752194315,533838223,334358423,64574048,24578308,3,32704,64008,64013,7,119511680,163134735,41475473,156778710,777531673,454619424,94834274,49152068,5,68288,128008,64016,192025,192029,5,118067083,78742669,148426647,23981725,89482146,24576067,3,32704,64008,64017,6,183169672,394497163,382156751,199006230,317895897,30280032,24578309,3,32704,64008,64017,7,122310848,345683275,208378895,108492374,735145241,411858461,122543138,6144070,7,4608,24009,8013,8020,48023,24029,24034,4,5005832,285583823,67521561,37217378,12295174,6,8384,16009,48013,16020,48029,48034,6,43460486,583630,2788054,156324825,147789472,310305314,49152071,6,36416,64009,64017,128020,192025,192032,1,5692194,8328,1,89,7,63396608,503039624,146127181,268189396,317444630,714274201,314081632,24576260,5,10688,128008,128013,192023,192029,5,784970955,18391245,146138516,94956630,256847778,8192133,4,2496,32008,32025,32034,4,165814729,343251346,178579741,53754914,4915273,6,1216,6408,12820,38423,19229,19232,2,7934041,30325664,4915464,6,1216,6408,12820,38423,19229,19232,7,100825152,349967689,56676881,157871191,580703321,289555101,24059106,6144261,5,3392,32008,16020,48023,48029,2,110513167,305351264,8714,1,89,3,27834519,265076381,120074082,983115,4,1856,2569,2580,7705,6,45532747,76884813,24587220,364658262,488476057,404529058,1638476,2,2752,12823,4,86830225,109345687,73620953,468089888,24583180,3,32704,64008,64013,6,201153993,271030221,377168014,85590934,507597917,268903330,12289035,6,8384,16009,48013,16020,48025,48032,7,566617225,350469387,316826001,59739604,627376727,371092953,772020000,24577037,3,3904,128009,64013,7,187052608,1024341131,834807631,5869972,725880342,94890909,218836194,6144266,7,4608,24009,8013,8020,48023,24029,24034,4,129448200,623254987,356482127,11102882,49153034,5,10688,256009,64016,192032,192034,7,347708288,1346318216,198306701,288674900,604496727,44713501,259560992,1229827,6,2312,7499,717,3220,4829,4832,4,249271816,200939727,345036633,160158368,49154312,6,36416,64009,64017,128020,192025,192032,7,27182400,162236875,102656653,53634254,396930006,46237789,62002978,1967240,5,1856,2569,2576,7705,7712,1,404394397,8193029,4,2496,32008,32029,32032,7,25721152,1382313163,187625615,266137367,177403481,36892896,243449250,12288270,6,8384,16009,48013,16020,48029,48034,1,10951438,8196618,4,2496,32008,32025,32034,2,436795540,30777622,12288143,6,8384,16009,48013,16020,48029,48034,3,592481225,357908878,14433047,492556,6,64,648,2573,3863,1949,1952,2,85421652,27381474,8272,1,93,3,94621129,181288398,271883741,1228931,6,2312,7499,717,3220,4825,4834,3,1413582859,295883863,450315933,1232907,6,2312,7499,717,3220,4825,4834,7,130871040,583496523,14680269,387992401,420899735,207250333,475438688,0,0,6,3450991586,1351427165,2513003805,32029468121,17943660000,16163460578,4,259425219,135732292,462923138,320960453,8,8861835863,8001979362,297669725,19255772633,5663233501,21870700000,23748568928,3382401058,3,108875587,164253638,731063490,12,18850239197,19616912098,1245360973,6993957730,40073180125,4151616797,2122360098,5949552029,4507039202,14332163936,6657689632,7792613538,3,140888835,153375494,283258821,9,3494457757,23634088544,3013444768,130872733,35223397849,20770399714,19471427165,1228199778,9663477794,2,183353606,236505154,16,32930406999,13818274507,6501909469,2212033617,6096852050,10819290205,3781862498,10815915161,28248528032,4213249302,16231130589,13157725666,1667991133,40990332768,6766339938,6767790114,4,126751939,172246790,91622786,223964869,10,26360758685,80172909282,24753738722,1107039328,1857008921,7230223833,22557984226,17624053597,32533616480,25912981346,4,223564419,175642054,69848450,74713733,14,15883780509,6789001762,1637618253,1534542418,35568898786,3151107033,6478476258,11746571357,7139485090,1390470624,33292752477,28066568032,10043692898,10258479138,2,583512643,84459910,14,750146121,4564968017,3234210386,12963926615,34839781986,12070027997,10957902690,5073007712,25147937954,15565903261,9933022690,35292374621,15847118688,30978324322,3,290438275,154788998,256681794,15,2893459485,2438496802,138117719,26462585565,8729711569,26826163165,2259788770,6235853917,9489179744,16901989789,9757238752,53548414557,22494070368,37469161312,5069367330,2,510921283,78465924,14,1447354961,1139536471,11625423453,15956161227,5331891042,3655361423,26561082521,3744511136,11856209058,2123535650,25795044825,1097106914,58304796253,299903138,3,266793539,160041094,51032450,12,24711119389,4071576153,7558009442,54265922269,1845723983,5477442525,1528825108,18589517213,19662055005,1890055776,35467675234,26378352674,4,648765059,57761156,249194946,18894405,9,6944637341,6764757597,16101319394,1272439629,3323466845,3463935581,3280156256,37941712738,10079316000,4,77418051,101303430,19247556,110269890,12,1485713821,13862760994,3807031904,55425848029,7606764514,813565213,21275678169,1868469728,41856747101,35578439266,12162557794,8569915426,3,521418563,71158404,102718533,13,55016383005,7804600866,41325064925,8200401634,7370970068,8444290018,9825612886,21848134816,7521609122,16568767959,21708449373,5628229472,8831514658,3,375556163,16053254,415570757,24,6940229641,908406797,2323968016,1116684311,10205130781,1157398562,20982968864,8468070987,19328365134,17612616279,709149389,42325983965,2249597780,4764414816,22316000148,1640735769,11505673300,3379094816,6603617696,2674070999,5163693538,11169957469,22542755426,21305403426,3,287634627,48534145,156048002]
private theorem ok_6 : checkLeafNats false 21618 G_17 L_6 = true := by decide +kernel
private def L_7 : List Nat := [100000,0,30358,1668,0,20,128001,2,11968,64011,1024018,7,85824,384007,64020,128023,192033,128034,320035,768036,6,58304,256007,64016,320025,192029,128034,768108,5,10688,256009,64016,192025,192029,768090,5,10688,256009,64020,192033,192035,384073,3,3904,128009,64013,144006,7,10752,48007,8013,8016,48029,24034,72035,768044,6,10688,384007,256009,64016,192025,192029,384009,4,3904,192007,128009,64013,384012,5,10688,384007,256009,64016,192035,131,2,71,98,174,1,93,384014,6,3904,192007,128009,64013,192029,192035,166,4,71,89,93,98,242,3,89,97,98,244,1,89,15440,4,1856,2569,2580,7705,19265,5,1088,1609,3213,4825,4834,15428,4,1856,2569,2576,7715,768026,6,10688,384007,256009,64020,192033,192035,19,3455193545,1450349015,2851742169,769221089,2195788361,2189746777,639406685,1919111779,1813820249,441758745,491295777,726058269,4545512919,3344446947,6074865245,2298758755,2481440609,621406050,976242787,0,42,49153152,5,10688,256009,64016,192025,192029,6,6949376,109099911,66653961,2297933,28402196,93081753,49154304,5,10688,256009,64020,192033,192035,7,30373888,19793867,116299545,47114525,95381665,17447138,38419171,49152065,5,10688,256009,64016,192025,192029,5,33343305,4696983,31119513,10195485,2197921,24578305,3,3904,128009,64013,6,1891328,25904777,52999182,25795028,59884761,23755938,49152066,5,10688,256009,64020,192033,192035,3,37266441,1004193,30560867,24577154,3,3904,128009,64013,2,16326921,24688974,8193155,2,11968,64011,7,224512,105877319,30061133,15717136,25327769,55862306,43566371,8194308,2,11968,64011,7,5234304,48986633,25672592,26727828,5923863,69132057,29441633,49152068,6,58304,256007,64016,320025,192029,128034,5,28019719,9139543,8212893,13280545,26144995,65536067,7,85824,384007,64020,128023,192033,128034,320035,4,32938375,31031639,5874525,5634273,65538309,7,85824,384007,64020,128023,192033,128034,320035,7,2237120,99268935,14196297,86343949,16719120,80267165,115297763,24576070,5,3904,128009,64013,192025,192033,4,28893703,55387337,8683417,24644899,24583174,4,3904,192007,128009,64013,1,34006307,7372871,7,8768,6409,6420,19223,19233,19234,38435,4,773385,800665,3774049,31928547,8328,1,89,7,10969344,91292167,27122960,46804121,47668573,36963170,140796707,6144260,7,448,48007,16011,16016,32023,16033,32034,6,9750983,116024971,28316823,9146393,67594589,78698275,8325,2,71,89,6,7005696,64144583,59697485,91810967,44156577,13195170,8265,3,89,97,98,3,13557149,9788193,1111075,8456,3,89,97,98,6,20407360,33682635,2206352,123770201,35318429,20840738,8453,4,71,89,97,98,6,1569161,111354002,69885783,103135837,29336225,22676259,8714,1,89,5,16102279,28430731,32117207,116066205,143632099,983115,4,1856,2569,2580,7705,7,726080,111735111,59787595,18352208,3714393,19825757,50424611,1638476,2,2752,12823,6,38517961,67410263,19905305,2968221,19442529,12920291,8199180,2,11968,64011,5,683083,34909517,9693972,70550557,1960035,1229835,5,1088,1609,3213,4825,4834,7,1376832,43660041,62074898,49285079,37313117,32335137,75591715,24577037,3,3904,128009,64013,4,74922375,236890059,123362071,27282339,24576266,5,3904,128009,64013,192025,192033,7,5766016,68380167,47905867,42817497,39009885,17642850,29281827,49153034,5,10688,256009,64016,192025,192029,7,16041408,65390411,28833945,13896925,25451297,16701794,10711395,9219,2,71,98,5,19848457,5538903,45649689,10437149,62474209,7375112,7,8768,6409,6420,19223,19233,19234,38435,5,16828935,14678221,8124174,1934352,7276259,1967240,6,1856,2569,2576,15385,7709,7714,2,40869981,10452899,9221,4,71,89,93,98,5,51183623,37490953,6369805,15456142,35142307,24576270,4,3904,192007,128009,64013,2,62311495,24766045,12810,2,71,89,5,40050119,126338187,92861911,5549273,4470749,24576143,4,3904,192007,128009,64013,5,80541127,49983561,14431309,70717981,30619747,6145036,6,448,16011,16016,32023,16033,32034,5,60067015,93739019,7383440,68520217,45645021,8272,1,93,5,19718793,16920462,48909785,57517213,77155,8465,1,97,5,90600395,51601303,15097177,57698205,66238371,8274,1,97,5,16742151,21421911,9602521,9894365,2887843,1229959,5,1088,1609,3213,4825,4834,5,67849419,2277716,63617239,45000861,21637539,6144275,6,448,16011,16016,32023,16033,32034,3,91093067,37443937,47711459,24578314,5,10688,192007,256009,64020,192025,2,12614173,7289761,4,7067822543331,11834353472989,2084320233309,10902901254371,0,12,722919907,783430217,2713506393,504279645,6026523363,5253268951,2775856605,1997055577,572511837,2079069795,610396001,3635181411,0,10,68907869,728012061,7815538135,9730987485,3420468707,4237580125,3445131107,1623058529,2168854627,1271474403,0,11,780853849,1932894819,542896855,1626456925,472171677,679875875,1488164311,5391926883,4084127587,475342945,1350596707,0,7,1266545117,410346339,188364067,957334999,2948019805,1520666461,732510307,0,12,2669990473,3285607001,3721491037,5913633377,3566096995,65766685,729879843,2746381789,792892897,1953224545,2112460643,568072291,0,16,583798819,2005885399,4813648349,897069537,3957056217,3430269661,261813079,90313571,2609161123,1964819485,15762465,669160729,399226461,1132238435,1022928738,2551150691,0,18,5771755977,1200234957,8471765454,1708814819,3394646601,3562025549,1124688462,13404484189,1004917347,663028579,67863449,263263261,1651512355,2498585885,203216343,7332185949,2415003491,2280233059,0,17,2263233097,6985396829,1182356065,2828149347,333444119,1410487331,19137821,3677771225,4447512029,106923609,2526176861,3101066851,4740961,635484002,1276495715,45209763,3980925155,0,15,2268561889,4245779017,4383740505,9044177501,154305571,1291814051,2477524253,4900214231,4457129443,8125847133,7963416413,647829345,2219063138,267733089,2787829859,0,20,946122781,412688419,9200906699,364241360,385983054,1115857497,3996566109,3690705763,1409451033,186266657,1726653725,856577315,1741272535,1948214745,364037597,1789511257,3393054305,1628853859,1265358689,593872995,0,16,16134210019,3900908121,29196006091,30510125783,24027562717,115143517,1822970909,3828495395,5021275607,7690237405,4921890275,248231521,3846600291,4625069921,2084091746,11857385635,0,9,133526109,1635361379,124773219,4713874589,61089059,2533971427,9228162909,8226908003,456960227,0,12,243843529,957100493,491131344,2013778403,5174395481,2700751563,2662990679,1479586659,647337245,1710859865,2046830435,2077018211,0,13,5945467339,1317179993,13326000843,12415374039,10207199965,5882540771,2134160855,3959285213,828540505,2196375133,205080163,239724643,2086484195,0,18,1490624983,4238103005,1255846371,2181493321,10300138073,5425525345,6438814411,11239977687,4102292317,1167344483,1671472157,3582150109,1533265497,934590049,2927937379,964139105,864753763,784001187,0]
private theorem ok_7 : checkLeafNats false 21618 G_19 L_7 = true := by decide +kernel
private def L_8 : List Nat := [1000000,16054,113622,87046,6,32557746273955521698968,27503062589644338152565,1795979762101291412600,103390686313681443454035,1795905400043054109820,123016869084361814553685,20,128001,2,11968,64011,128018,2,11968,64015,128036,4,11968,64011,64025,64029,128108,5,2112,32009,32014,32025,32029,384090,3,3904,128009,64017,384073,3,3904,128009,64013,19206,7,1088,1609,3217,4825,9629,4834,9636,128044,7,2112,32009,32014,32025,32029,64033,64036,768009,6,10688,256009,64020,192033,192035,384036,153612,7,5696,102409,12817,38425,38429,76833,153636,256003,5,3904,128011,64015,64029,64034,174,1,93,384014,5,3904,128009,64017,192029,192036,256038,6,3904,128011,64015,128025,192029,64034,256114,5,7488,64015,128023,64029,64034,15440,4,1856,2569,2580,7705,19282,5,1088,1609,3217,4825,4834,244,1,89,133,1,100,112106,7,4928,32009,32023,48029,16033,40034,8035,22,7147954205,898727972,52901409367,23708176989,36852941412,22195114713,6472192868,18507981785,6494581730,1968985169,4782584925,1845933156,33332418009,17009792477,278607330,20895581789,5960373858,27212424804,3281631073,927909986,8687933540,1871522084,2,201473920,18296705,46,8193152,5,2112,32009,32014,32025,32029,6,1553845129,1438163929,289636317,1096417889,16664739,1009426532,24578304,3,3904,128009,64017,7,151300800,223349327,348957009,50017497,716969629,14225058,494498916,8192065,5,2112,32009,32014,32025,32029,6,457916169,98905617,244861401,40723037,365642145,687284964,24578305,3,3904,128009,64013,6,365187787,466603599,221716,274886167,269399009,939633700,24576066,3,3904,128009,64017,5,249105041,702594834,1768989975,1228374365,39246882,24577154,3,3904,128009,64013,3,634729225,134633165,553409763,8193155,2,11968,64011,6,258978767,49231447,268379801,149141597,399018913,378974692,8194308,2,11968,64011,6,80775296,944556814,344637649,23782242,341792483,86215780,8192068,4,11968,64011,64025,64029,4,329059481,403900829,55339810,321011556,8192067,2,11968,64015,7,19986560,527091663,996407767,869410525,325704354,378666275,1086462116,8194309,2,11968,64015,7,172076480,309138894,214274897,38940564,191064407,208622307,860319204,49152070,6,10688,256009,64020,384025,192033,192035,4,68215389,162211233,121331171,40929252,49159174,6,10688,256009,64020,192033,192035,384036,3,60074141,80017633,184784612,1228871,5,1088,1609,3217,4825,4834,6,55118027,43917199,83339924,92398359,185596381,98391458,8328,1,89,7,1096368078,206606609,157139540,927309593,1210005089,755274210,729442020,8192260,4,5696,128011,64023,64029,7,30452736,305564747,625010895,544537433,560684637,204157794,435306340,8325,3,89,97,100,2,56085465,182772253,16384073,5,7488,64015,128023,64029,64034,1,2081693,16384264,5,7488,64015,128023,64029,64034,7,49452160,592224335,93477268,238002329,349700770,332404515,191738980,8192261,5,5696,64011,64015,64023,64029,3,535488279,603731549,54458786,8714,1,89,4,230325455,12673175,391195929,230300514,983115,4,1856,2569,2580,7705,4,190682255,79754705,285636637,610628132,1638476,2,2752,12823,7,116766720,148655181,45876878,57213329,282103511,214808601,29431394,8199180,2,11968,64011,2,6183641,139333988,1229835,5,1088,1609,3213,4825,4834,5,238178953,158930073,140893533,15728929,92157091,24577037,3,3904,128009,64013,7,161273984,645877711,545645911,210610777,119234333,136914594,346559844,49152266,6,10688,256009,64020,384025,192033,192035,6,259398667,923938383,618088151,87329437,91280994,643144932,8193034,5,2112,32009,32014,32025,32029,7,202015104,1650318027,508825871,788200281,266277469,504138209,347505058,16385027,5,3904,128011,64015,64029,64034,7,7817600,654213643,172071695,35108820,27946711,402876825,64594914,1231112,5,1088,1609,3217,4825,4834,6,244570569,555387545,559816605,10248289,95507683,424894692,4097160,5,4032,16014,32025,16029,16034,1,261518685,16385029,6,3904,128011,64015,128025,192029,64034,5,85106121,43031191,169697881,122066209,56994467,49152270,6,10688,256009,64020,192033,192035,384036,5,27786321,7157271,408617049,314975453,20660578,12810,3,89,97,100,3,439840911,85821597,86462626,9228,3,89,98,99,6,2923721,39413453,221954062,195449175,344376669,32874979,8271,1,93,3,40831497,182455129,381453789,8464,1,99,3,384298057,247908963,340737188,49152145,6,10688,256009,64020,192033,192035,384036,3,92954009,2873955,188649764,6145170,7,10944,32009,8014,32023,24029,8034,16035,2,192610647,541126756,990226,4,1856,2569,2580,7709,2,303537111,602896925,7169042,7,4928,32009,32023,48029,16033,40034,8035,2,209877389,125130702,16384530,5,7488,64015,128023,64029,64034,5,29207309,770487703,586994013,247980770,212121380,49152146,6,10688,256009,64020,384025,192033,192035,5,293808206,237011289,123200226,402944227,190930404,8196626,5,5696,64011,64015,64023,64029,4,886030487,112776601,257468701,912147428,9235,1,100,1,221521815,24578066,3,3904,128009,64017,7,268325248,586785931,21755215,1044474585,515354781,141196577,30497698,3,17624164222557,51865513404253,87993466677092,0,11,16072876617,18555105879,13150884441,56078082653,3142914973,30646260708,51118786009,45587772893,10355025497,44620125789,31958296413,2,139486530,32274624,2,5740537437,31330527524,2,121789698,111339009,11,516301385,15828554703,11452535773,2996020311,4009915481,48932292057,38838818397,12095399777,35646986340,6106314980,45614397732,3,12173571,148932864,20805505,6,182358617,8032776797,44124288473,35028313565,34777970269,38730430301,1,2117890,12,10743923273,39697224279,22547984985,54766989917,5534356317,2375767121,12737938519,16324432989,38721320420,29178451549,5125867361,43964000548,2,227961536,202237377,15,8608711375,13095670493,66336211684,14863631311,34191176663,40183030749,1446941665,16385885156,11151418660,21041812964,2564593250,15195117405,289208161,51827488612,4627523748,1,183406912,13,95081033,32550347485,21801563095,64541357017,59223708637,41720206809,36199028196,34681173597,34159441508,12260988765,9658660706,41260980068,1495341348,3,59865092,14779648,2489409,12,4575384137,2696815697,6561297497,16481596509,14253974681,36306367961,23409866205,18144798306,656242529,743552866,13845854052,22244620580,1,86401,11,158216791,13916918735,41265136605,30758155351,1717302365,55144588761,51424331236,38635144797,1043195490,11607181154,21523036452,2,69690432,170461953,17,1338749538,4881699556,1334412125,5630489444,4721746845,7086949282,36732376015,2324096087,10384635033,15309919389,9381012962,5414917725,5988583010,1511241569,718464866,891816098,7274887460,1,67603650,16,9592214105,84763343,14426804957,29791900388,9770107737,25902941135,40697586653,64890643428,23764964439,1083864162,57992414681,71845307997,1705719394,32204031841,16673806178,9674737764,2,111032322,363771328,6,3522216521,16894497367,34547754468,3371476834,23183689572,15367026980,2,164418176,133930113,15,5690933277,5265785433,54503043812,6423491421,56845603791,16460366820,10565387351,157873303,742876445,13086450980,9798571489,13820593636,18641155937,9152472932,22820997220,2,101859650,259892032,11,38691417,28475912932,5678965593,55846482895,31431107556,1907352669,7276508445,15457158621,6866605922,2603141220,2839529764,2,91492996,83404544,16,26919359049,21730832983,32336646745,39846933085,16318514077,2810549337,10696762465,4803900580,1005577501,24735081945,13266474461,23197504996,9728058969,6171625057,6484154210,2244990820,2,4641733,207996097]
private theorem ok_8 : checkLeafNats false 21618 G_21 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,0,17612,0,10,103394325222747005299768,56501669301661685460037,59251840260975643325899,39346436320160203169035,64931693927541192444969,64955129628627524717599,149382221660136254796828,91617987810170068743256,1801777547612253000732,79738644916389285583926,20,384001,3,32704,64008,64013,384018,3,32704,64008,64017,768036,5,68288,128008,64016,192025,192029,768108,5,10688,256009,64016,192025,192029,384090,3,3904,128009,64017,384073,3,3904,128009,64013,768006,7,20416,64008,64017,384022,384025,192029,192034,768044,6,10688,384007,256009,64016,192025,192029,137,2,70,99,768012,7,10688,384006,384007,256009,64016,192025,192029,960003,7,704,224008,64020,96022,96029,288034,96035,174,1,93,142,2,70,93,128038,5,2496,32008,32025,64029,32034,768114,6,19264,64008,64017,384023,192029,192034,19282,5,1088,1609,3217,4825,4834,244,1,89,64004,3,6976,32022,32025,250,1,100,198,4,70,89,93,98,21,782032921,2936348701,11734458777,21491691933,2937586126,14699725282,317096471,3226247716,15574696537,4919743069,5486899940,1732617175,4291703897,7669609565,5705713111,6668146146,5743474265,35290564189,8768423523,11886770013,28195870563,2,43964928,156091777,42,49153152,5,10688,256009,64016,192025,192029,6,35095174,972291527,1170887753,6532433,1385622425,220013149,24578304,3,3904,128009,64017,7,133155200,193805320,189176145,522563865,535301917,98716962,191885347,49152065,5,10688,256009,64016,192025,192029,6,72646086,310836871,434331401,28249681,620411865,504532829,24578305,3,3904,128009,64013,6,386328967,167025485,316508690,39955540,27608151,605907993,24576066,3,3904,128009,64017,5,91587727,266458961,402598041,368152349,104440418,24577154,3,3904,128009,64013,3,233249997,266128803,115842020,24577155,3,32704,64008,64013,5,89280455,115509960,150865423,268622743,47802201,24578308,3,32704,64008,64013,5,194204934,197133895,4089613,46966996,70279446,49152068,5,68288,128008,64016,192025,192029,4,83825990,10364118,333013977,78858781,24576067,3,32704,64008,64017,6,76933191,463063176,86913611,49174614,168223961,358920733,24578309,3,32704,64008,64017,7,146333184,255673544,47403981,53462416,263596185,28042146,16546851,24576070,5,3904,128009,64017,192025,192035,4,26825927,6110161,116876441,33717028,15366,2,70,99,3,448730631,307022,130655385,1228871,5,1088,1609,3217,4825,4834,5,210036491,129917199,72581268,68257814,80664738,8328,1,89,7,554224902,330312456,540413392,433202257,137921172,703969687,218208738,36864260,6,14272,160008,32016,96023,96034,192035,7,99124678,394805256,884484240,714807121,85093399,13158873,206653154,8325,2,71,89,6,119689095,168841289,127894297,554781725,26141027,33020964,49152073,6,19264,64008,64017,384023,192029,192034,3,62312655,93759191,14227737,49152264,6,19264,64008,64017,384023,192029,192034,7,395981512,104079309,182734224,322898385,32033686,174578530,139784355,4096261,3,2496,32008,32036,4,126308367,57174685,133772834,8584036,8714,1,89,6,31345414,65485259,554882575,60290710,243406681,204863586,983115,4,1856,2569,2580,7705,4,74781190,72725895,232877465,232525469,1638476,2,2752,12823,7,62275136,53726982,226130440,131755277,134448593,104029846,154433123,24583180,3,32704,64008,64013,6,505136526,18313360,277634774,709267225,154382749,150552482,1229835,5,1088,1609,3213,4825,4834,6,108225159,239890249,277855641,134750877,5596771,337362660,24577037,3,3904,128009,64013,7,110920704,116680902,198784845,1004009423,235934544,75864345,39742882,24576266,5,3904,128009,64017,192025,192035,6,189610056,730338251,783922255,78367447,240851545,18265570,49153034,5,10688,256009,64016,192025,192029,7,250381824,442414728,89561677,230700948,36118681,92670946,326994403,61441027,7,704,224008,64020,96022,96029,288034,96035,6,4181760,184005574,490669896,146941709,10008080,338445015,1231112,5,1088,1609,3217,4825,4834,7,125488070,13002953,733951310,101459089,390030617,239434909,22686818,1967240,6,1856,2569,2576,15385,7709,7714,3,165102553,448120925,73204452,8193029,5,2496,32008,32025,64029,32034,6,2402118,575083335,301994697,111198926,476533657,74334429,8462,2,70,99,2,187763417,193624029,12810,2,71,89,1,87579106,7373836,6,1216,6408,12816,38423,38434,19235,6,3063616,129307079,6516177,134940377,125514909,44276963,8463,1,99,3,41942151,184167049,156502094,8336,2,70,99,3,55493709,169775758,48961571,8448,1,100,7,112642694,978646352,878919505,579209689,479310173,11914978,352072868,8273,1,100,5,408875337,482061401,86761693,5644451,117068452,24576274,3,32704,64008,64013,4,178502534,18999561,80176785,33135837,4096082,3,6976,32022,32025,2,1145425,11927076,9235,1,99,4,30876423,51419598,58855385,87440861,0,0,8,5545419236,59063013977,7966671773,36749002329,87794980445,14930482786,12318197348,15717201757,2,19708673,364859202,5,5983810649,107979876,15498163805,30579451492,19068995876,4,100357059,262644417,168603138,119212996,8,2774233565,1428812377,35989684957,32924398557,2303972441,2511238621,8559265369,38691599965,5,7873605,110747907,206167489,212980034,180442820,7,959373725,11281551965,21247600217,62982817373,13373793892,26253055837,5677062436,1,7986563,11,18293903837,4064580066,50982085209,7263880029,2253907025,10097296541,2922312989,23250982489,61108799069,3640710756,9748404067,4,14333638,193741123,151031233,219098562,11,20656902685,835129934,5583077977,3141460692,14421275357,4604973988,15388922831,42922054621,591869533,4708030052,16831977314,4,3848135,13737480,182831875,170355010,12,2910097821,12831273380,5151003218,3061899875,34263907,40412771289,13498156125,1444525476,32705611353,17467623005,7677454173,6840661858,4,58794054,17370568,18292673,148542852,15,4615238102,14448841181,2986017309,3963896420,41462457309,1448043601,13886366809,3248456804,4518188509,31427434073,2613831261,26631972450,16385844836,1436280669,1053366564,0,18,427094423,294347161,3153191325,479957476,5075685977,13946229476,16884081615,1060877277,15801910242,351675428,268514391,13971035225,18863244381,25324557913,12617279069,9849038434,6672877405,615933794,3,73341193,3009671,27328833,10,2292302242,25259147741,6984090084,143217485,13225583588,8498918493,8451531929,28616098,6864860770,7023527780,4,5324551,2988616,211767617,5167684,13,8807412119,926527965,6627443170,11265786397,45489185369,55483167453,6821639119,13149590493,7357490653,34460137049,41712334429,7660680802,40696354404,4,97277767,444725955,1835201,392906178,3,25433809497,15490467417,10295576157,3,330808195,262421953,17840898,13,521216407,5699826084,18010079709,4149977570,1026429412,8316322333,20951269977,24811705181,2751026141,14171923933,4258186851,20859229796,7889323876,5,19715015,333750723,292353601,274948802,122792068,11,12130750941,6145446370,4888568335,43294851805,21375615951,40705967069,5593056409,14057895325,34793166429,2306848354,17845110372,3,8841864,22153987,293851074,17,177103268,4217082324,249614819,2718728676,19709358665,808366673,8273941081,1152103005,14797312612,11172070115,2419745763,28341331101,21942077017,35641460324,4435371869,14964348771,3848148836,1,45741124]
private theorem ok_9 : checkLeafNats false 21618 G_22 L_9 = true := by decide +kernel
private def L_44 : List Nat := [1000000,0,128062,0,2,56874395397222423006239,20956386443593930013790,13,64001,4,6976,32004,32022,32028,128018,2,11968,64015,128036,2,11968,64019,32073,3,64,16014,16018,384108,3,3904,128009,64021,384090,3,3904,128009,64017,64009,3,6976,32022,32028,384002,6,41664,64004,64006,64017,64022,128024,64012,3,6976,32022,32027,128004,3,11968,64006,64019,768010,7,77632,128009,64012,128017,384022,192024,192028,192044,5,15936,32012,32021,96022,96028,128034,3,11968,64015,64024,23,3359674390,4213620760,13809598491,5591523606,14194843928,17889337627,12614086940,38131773848,74440241563,4033430101,17774355030,35491656339,4026299148,2243355413,28551123864,8758133848,15641924700,3884205398,16867779928,35810747740,21708363292,10605799068,27141592860,1,45201344,27,24577152,3,3904,128009,64021,5,221145865,386019158,1042533656,749516891,665160988,24578304,3,3904,128009,64017,4,251117513,128191818,13098769,81885788,24576065,3,3904,128009,64021,7,88641216,647581252,1739362374,140563151,2352900499,392823062,986041372,2050305,3,64,16014,16018,7,226555392,29188038,376360271,373306515,285457301,57885334,85643291,24576066,3,3904,128009,64017,7,215977472,497480900,642181391,216883729,61299866,99869787,314187356,2049154,3,64,16014,16018,5,582063433,952443982,108067285,12746712,303994844,8193155,2,11968,64019,6,796561796,235118863,657554899,947990934,44452568,556840284,4097156,4,6976,32004,32022,32028,4,9357956,190071305,147835606,92920924,4098309,4,6976,32004,32022,32028,3,115584214,190681819,198694236,8192069,2,11968,64019,6,226767168,177700750,170062675,115417877,5221464,173225116,8192068,2,11968,64015,7,188718784,127726340,58557318,55405900,2038417,891240915,409597404,8194307,2,11968,64015,7,76667392,254608454,74358028,231802127,802540883,57095638,589116636,10502,2,70,90,2,404170262,380749724,8263,1,91,4,38007049,661029962,100027163,153491996,8320,1,91,7,233815040,45482500,136799046,166964881,315845976,21760922,46903004,8454,1,90,7,101155200,1025321092,293932550,385054479,104169107,223973078,265643928,8264,1,90,7,44631104,106001604,210239953,879850898,448361621,107026776,495540444,8326,2,68,91,4,386631108,402269270,467845851,20999772,8455,1,92,7,56297984,102508740,122700,245086799,41141266,94042456,763176028,8329,1,92,6,143552704,139329348,47158028,21864654,142935314,107943320,8458,2,68,92,2,148401174,45558363,10503,2,70,92,1,164263881,10506,3,68,70,92,2,153569750,118968476,8322,2,70,92,6,13454528,4022476,88934353,128192978,217757654,139933976,8331,3,68,70,92,4,588055172,61443279,228222486,332653083,8460,2,70,92,1,92561052,4097161,5,64,16014,16018,16024,16028,3,158874441,98416662,202841436,9,22448620584982,138089409126678,249167536001628,81572626457814,21092240414038,1658774549852,200543830959510,466507745154460,129475661895452,0,13,26613764380,5106008470,14117364297,16833413723,7050855510,12916192348,36075263192,1362523478,525329752,7879837082,41789818395,33500116699,11778320092,2,125102657,671077312,14,15184535818,9159008536,33983025558,6574481993,4475294300,15515845398,3953181777,11365909596,11248743640,25214145878,25964156310,261481880,41392592284,30554277404,2,551345345,20950592,15,25308066072,40225837339,31323238812,6854075158,3600565148,14252106712,1308771419,33498719387,37897401500,31832397014,17696281816,10691167640,27547305499,97723344412,20229433052,1,1015807745,14,6724886806,42567438620,5843603862,5977403804,20174598729,9220108891,34684658652,5238654038,30568522968,2439058776,19957138843,40622618139,27783128795,31708165852,1,672638336,20,4352974870,16563237142,15592010008,55869747484,5391315337,13041627548,4033987145,9363006043,13103141531,6931555100,3611845713,1203172438,743490651,11023098972,19533276502,4423877976,93795734,15598151066,5979694619,39559071260,1,550717953,18,31373263114,23278280984,8840474908,79699136924,9442480726,25680962139,1093944081,10798744342,22536988,6884885404,15717348312,19185947864,2449089878,9550972312,6769939866,11688535579,85618812444,11644225180,1,1004516353,10,4367241482,2135363862,25276696,10129670550,2341761814,220406556,25881158556,5583037656,3329963416,18097121052,1,261995329,23,4128014351,490520593,5034057746,6176882712,7228809244,8138502417,10413965589,16175923482,13435928969,2821001810,19581051483,7346311951,2501972755,12466266902,87933720,925713180,21084263322,2261365841,16269051288,3182147096,8118646299,27004458524,12468364956,2,227891009,31438976,18,5972590620,11597582601,912142616,4734968201,6926488137,6538302030,20064358998,451888209,2297959510,959952214,1308976472,2291582300,7676196246,1844123032,1280398875,9627866652,3785066203,1206519580,1,8171840,18,384278550,31408435466,24306741528,6019477788,32128319900,5045727817,623788630,10947461723,628876049,8539550486,19653403548,13055354072,890922326,13210707352,6176028058,7560099355,39433348636,23264536220,2,416792577,79347712,17,81297056010,34626912536,44794917462,7767097947,9361547931,3964240652,33440637718,3792257820,1408803921,2509161563,4587447388,16947840342,2816726360,37703665052,14089082395,50561029660,49415833308,1,465055681,14,19659497738,5799526678,8886554904,18375754012,7516885398,1989608009,3323863830,10706756758,31123338396,9798063512,1956439579,23549212188,3232433820,81192732,1,230907777,16,2656301078,11761008906,18811699480,37135294748,1640186641,4323771158,3257361368,7679185884,2118390865,2167149660,8381912280,8070915480,6170064282,9893430684,5672506907,35673216540,1,526299585,17,31408435466,24306741528,6019477788,32128319900,5045727817,623788630,10947461723,628876049,19653403548,8539550806,13055354072,9430476118,13210707352,6176028058,7560099355,39433348636,23264536220,2,416792577,79347712,23,1028296713,2311282705,898129941,2192281624,4668920081,16228192530,46432407832,2598510875,35369607452,1804554641,26618483090,17223074200,4168745560,9879569178,3019174684,908743761,1932784728,5762462869,14113248598,8442807640,41851172250,45367707164,25344509596,2,449381057,45523328]
private theorem ok_44 : checkLeafNats false 21618 G_89 L_44 = true := by decide +kernel
private def L_45 : List Nat := [1000000,0,461876,0,4,96440461517541558533342,1778545269389491520593,149398257762719025163292,149395086489254749697087,20,384001,3,32704,64008,64013,384018,3,32704,64008,64017,768036,6,68288,192004,128008,64016,192027,192029,384073,3,3904,128009,64013,768108,6,10688,192004,256009,64016,192027,192029,384090,3,3904,128009,64017,1946,5,128,328,660,987,989,384033,5,10688,128008,128013,192023,192029,384002,6,41664,64004,64006,64017,64022,128024,76809,6,4544,12808,25613,12820,38427,38429,64012,3,6976,32022,32027,134,3,68,70,93,384106,4,3904,128009,64017,192024,768100,6,10688,576004,256009,64016,192027,192029,174,1,93,142,2,70,93,25680,3,2752,12806,12823,192017,5,2496,96008,32013,32020,96027,384065,4,3904,192004,128009,64013,166,2,68,93,24,2511093774,6076743702,6972576013,22845583643,47900746118,8602784136,34815099277,11638014353,45897228699,86686704029,5557711369,14318387792,12997268052,24007905879,3280368462,16764846934,11501573012,2714432539,13355378072,28663510426,12234122781,5917103835,17283585757,5224564573,1,58974208,37,49153152,6,10688,192004,256009,64016,192027,192029,5,421524555,514727309,137189524,273301974,351605723,24578304,3,3904,128009,64017,7,142312832,2240446278,659923592,172310672,3981844,1706830106,493415323,49152065,6,10688,192004,256009,64016,192027,192029,6,527092484,327428489,226799569,8560794,169943899,903614045,24578305,3,3904,128009,64013,7,76111232,317561544,1207192717,229744593,414312406,221072728,1559609883,24576066,3,3904,128009,64017,4,95231570,76356250,323933723,628544477,24577154,3,3904,128009,64013,1,332320411,49153155,6,68288,192004,128008,64016,192027,192029,3,111322699,117473492,169231645,24577156,3,32704,64008,64013,7,293262920,324040269,618815375,284567504,40068311,140541912,194846235,24578309,3,32704,64008,64013,7,97250048,393028742,361175048,151362640,117344474,762258779,336176861,49152069,6,68288,192004,128008,64016,192027,192029,2,17878353,35125396,24576068,3,32704,64008,64017,6,47392192,165649412,230226511,102799376,320408662,232984347,24578307,3,32704,64008,64017,6,5774214,109468808,208275979,165462676,158397078,32968024,49152070,6,10688,576004,256009,64016,192027,192029,1,75173597,24576261,5,10688,128008,128013,192023,192029,7,6158208,645266372,339766150,4543625,313709453,547074770,677930845,24576263,3,3904,128009,64017,4,209480461,93098070,129945243,470980509,8264,1,91,6,332770628,56631046,56674569,945263438,550862491,94428189,12288132,5,2496,96008,32013,32020,96027,5,104810635,17398479,163234644,264081499,29497309,8320,1,91,7,1462437444,519042118,1147883536,1923600913,419545368,1105294683,552099293,8457,1,90,7,136779968,969663622,293084104,234130576,31552468,288139482,395368093,8266,1,90,3,239815049,211201370,90397659,8329,2,68,91,7,1196418310,202647432,1127451152,814868881,592194970,140050267,321278173,24576075,6,31296,64013,64020,192023,192027,192029,5,327355396,131485649,100522458,407955099,189232413,4922379,6,4544,12808,25613,12820,38427,38429,7,560455240,111924685,376302288,419880020,147928855,460072667,428451933,15369,3,68,70,93,7,607334468,176628742,153050504,89491087,340178646,256569755,282408349,6144259,5,3392,32008,16020,48023,48029,3,127692754,74654683,54079069,12288268,5,2496,96008,32013,32020,96027,1,140059035,122957,5,128,328,660,987,989,3,117931986,73158231,88463773,1638478,3,2752,12806,12823,4,563061764,270618440,160983247,195948829,1638479,2,2752,12823,2,3243145,58464029,24583183,3,32704,64008,64013,4,552527812,94482182,446964169,124403150,8272,1,93,6,261136774,303913096,356004240,212264790,348241243,98158237,12292110,5,2496,96008,32013,32020,96027,6,599992836,48895112,493357007,84848854,488819931,594090589,24577038,4,3904,192004,128009,64013,2,336821147,70869533,12305,1,93,6,1310645700,282509641,501583505,396350424,909384475,419335261,15360,2,70,93,4,287708941,658757970,636361051,564617629,9234,1,93,6,1120181702,68649224,552328785,194368791,765334040,541793434,24577043,3,3904,128009,64013,7,200900928,378890438,299732232,491481357,301304529,69571096,853584605,4,87008335651419,111948513088925,316324789393117,89069499852637,0,8,16072638747,914477467,21405995869,18833888541,25831786013,36682954459,30417053405,8777328477,1,120345089,11,21262672285,5485826651,9750299485,294970449,2213131354,4332557403,18099012763,26802529565,3847079578,32763954843,23326439133,2,252765696,126543873,18,29528785627,3551916882,8950010717,40845431698,28715287515,1348527122,1490781211,9788757144,38625645725,4695782874,15007323611,7054276061,11118933528,10524186,13576599069,6358824602,1522267867,44429907677,1,85560705,11,25967862043,1095639453,7066391378,22987129755,75045827485,126149199003,4970837268,20232283421,16899831451,11839887067,542680925,2,54406976,46922945,14,10193289490,12589171090,5064741275,25871241810,13739434586,43620422237,16814314317,8601338711,32226800477,67798455195,1864582226,17712338011,51458344091,20872561949,2,21209792,107233537,12,3584856349,15116501533,13950276187,39026815693,10974778189,15044350813,10447229981,13797762130,103501849755,38119773723,776980123,1053828827,2,135226432,10776897,12,11110363421,19410317725,47269081691,595395165,9887175501,19004830555,4132836433,5724267613,8140387478,13293307037,18556761499,1111312093,2,170626880,21044289,18,19038232858,7731282328,17885905307,13959832082,45666046554,44217569883,24964178772,10227692381,60433990610,1680917592,7310230619,11799078038,8986965275,31669077277,5027775901,37758432797,5065287387,31432550109,1,250029505,19,16801177874,40656920978,827195805,31700181594,20229153371,18403742301,928318157,24247653076,34118423373,57730106203,18987832157,241230875,763294749,16842478674,550974742,24718284061,55731651995,6819272093,34869028571,1,97356161,14,12010770715,1787130141,6309413275,5692658205,20569920203,7374455501,19577635540,1267762011,12761551709,2029474843,10188600598,8524506525,4200044059,18114205405,2,128949056,205605249,15,60882973,1190453659,20223832663,1202860635,15480582749,7927223121,8727917396,36968629085,22304941010,29121266781,34163745943,10983904539,15899043357,23263217371,7589271261,2,49867776,1669058,12,7722029458,11035165083,12638278226,35523666765,35335770971,18879714141,16862532507,2366727250,8829453467,15130289437,7377135258,12031284957,2,50328896,18557249,9,8382062866,3550609821,12911059668,35902661341,8429986653,7668913304,10851222813,6847841693,14530070043,2,204477120,5904961,12,161714449,13049717330,15978898011,32148325202,10879513693,15349580955,1715561885,1741010391,24698263003,4216358429,2685343386,2867615387,2,74361280,69534403,25,14321291273,3739205645,2222338068,2411917336,538574875,3600166941,14996930827,216445210,16438165896,25316680084,13679735192,4366803479,165471057,7964123988,25420743512,23091106705,15238386710,31844295707,8070243416,93607429275,11478111508,33857619229,5660284375,16219235869,18605295325,1,192976448]
private theorem ok_45 : checkLeafNats false 21618 G_91 L_45 = true := by decide +kernel
private def L_46 : List Nat := [1000000,0,0,0,2,29307757164165561834695,56326988492232121678904,18,384001,3,32704,64008,64013,384018,3,32704,64008,64017,1152036,7,104512,448008,64017,192022,384024,576027,192030,512073,7,10176,64013,256018,64022,128024,192027,64030,896108,7,37824,64017,128018,192022,384024,576027,192030,896090,7,15808,192017,384018,128022,256024,384027,128030,76826,7,1984,25607,12817,25618,12822,12824,25627,768033,6,10688,192007,128008,128013,192023,192024,144002,6,19712,8008,32017,24022,48024,24030,76809,7,1984,25607,12813,25618,12822,12824,25627,64012,3,6976,32022,32027,48006,7,1408,16008,16017,24022,24024,24027,24030,230465,7,15936,12813,38418,12820,38423,38424,76830,128044,5,6976,32007,32022,32024,64027,384028,7,15936,192007,32017,32020,96022,288027,96030,192017,5,2496,96008,32013,32020,96027,133,2,71,94,197,1,94,27,9155006464,14082154513,4765843474,4834623510,16481558552,10869813275,15304843294,37655032338,23383962136,22287438363,53162210011,4337738582,28735181656,31837451102,13577692114,12591588433,6114382934,34421970008,56773534811,45426840670,27284170142,38477632984,44971709915,2096403992,15641347614,57460934366,9022240670,1,40987584,41,57345152,7,37824,64017,128018,192022,384024,576027,192030,5,383482701,124595154,559241814,753498203,754265118,57346304,7,15808,192017,384018,128022,256024,384027,128030,6,508123200,2471656968,1596988433,2085096790,1208771416,2299603358,57344065,7,37824,64017,128018,192022,384024,576027,192030,6,1019188224,147698641,1903212050,388295126,1251380952,682718558,32770305,7,10176,64013,256018,64022,128024,192027,64030,6,401987648,1371425864,1676597517,304158742,2098778008,1669899102,57344066,7,15808,192017,384018,128022,256024,384027,128030,3,1364917329,2317619928,4023967771,32769154,7,10176,64013,256018,64022,128024,192027,64030,2,644779218,1815980571,73729155,7,104512,448008,64017,192022,384024,576027,192030,3,122980886,317108056,248365918,24577156,3,32704,64008,64013,6,1211174279,1602689611,1244000086,1613147736,419239899,270278686,24578309,3,32704,64008,64013,7,223551296,1569058824,2256319441,863727382,703760408,1948521051,758711070,73728069,7,104512,448008,64017,192022,384024,576027,192030,4,541970966,478368408,831823771,997643166,24576068,3,32704,64008,64017,5,1240745032,3437564367,1055844504,1676784411,1175197086,24578307,3,32704,64008,64017,7,634281536,915851272,1082063633,430716246,1583016856,1766583131,488421726,14747910,7,15936,12813,38418,12820,38423,38424,76830,3,1708223442,583769558,475306971,49152261,6,10688,192007,128008,128013,192023,192024,7,259693760,239998727,1273465933,687323158,2054267352,2917465179,392059614,57344263,7,15808,192017,384018,128022,256024,384027,128030,2,399164696,890794715,8264,1,91,6,138585160,149844497,312340054,1251473112,2634179355,853774942,12288132,5,2496,96008,32013,32020,96027,6,39209472,658981960,177116945,1721479511,61581400,1315837086,8320,1,91,7,127777344,630908039,1194591311,772587665,181017748,49922967,1018236888,737545,6,64,648,2577,3863,3864,1950,7,52127424,491481415,640893969,1418963218,313200726,1603016024,928677339,737354,6,64,648,2577,3863,3864,1950,1,389353755,73728137,7,25664,320008,128017,192023,192024,576027,384030,7,137886144,156244680,271074129,488622550,1388697688,1435349787,810931294,32768075,6,34368,64007,128020,64023,192024,384027,2,121735707,324399774,4922379,7,1984,25607,12813,25618,12822,12824,25627,7,72216576,1326604040,435329489,359319572,411274647,799666392,1628479835,4096131,3,2496,32008,32027,6,182036104,1477774283,689078863,729313496,709121691,637284958,49152259,6,10688,192007,128008,128017,192023,192024,1,64569814,8193164,5,6976,32007,32022,32024,64027,1,162145371,6144141,7,448,16008,8013,16020,24023,24027,24030,7,160229248,1102048785,46980948,107411030,1393475224,1585351195,364698846,14746762,7,1856,12808,25613,12820,76823,76824,38430,3,46973832,616885336,299589150,14745862,7,1856,12808,25613,12820,76823,76824,38430,5,2952233864,3897000463,909935128,1603867291,2628272158,14745742,7,1856,12808,25613,12820,76823,76824,38430,3,487954840,626614299,519252126,57344143,7,37824,64017,128018,192022,384024,576027,192030,4,97738454,1442197272,1699161499,472302430,57344271,7,15808,192017,384018,128022,704024,384027,128030,2,734747480,800497499,2049168,4,4032,16018,16024,16027,1,685144731,32768144,6,34368,64007,128020,64023,192024,384027,4,76796999,1942631819,255541528,658213150,32768145,6,34368,320007,128020,64023,192024,384027,2,196167702,393637400,12295184,7,15424,16007,32017,64018,80022,80024,64027,3,229292434,343027094,387463899,49156624,6,10688,192007,128008,128017,192023,192024,2,691635158,7929118,737808,6,64,648,2577,3863,3864,1950,7,316396288,1054569479,1850443153,458602834,58403735,1251053144,599838171,49152529,6,10688,192007,128008,128017,192023,192024,1,524634198,4916241,7,1984,25607,12817,25618,12822,51224,25627,2,331243672,451818011,4917265,7,1984,25607,12817,25618,12822,12824,25627,2,200653462,1600895835,7,680254370473368,1065861639308699,531906824001048,2201820053509659,427556696110622,1669687376205531,858827699177182,0,7,26013135835,18417845534,35237918168,69855692251,46150313496,61188990494,88380524254,1,238097537,9,10920657622,57007158104,81320158046,3404002584,105734391067,18419160478,19638957595,51696535070,69987641054,2,603812480,307387009,13,83671507678,37932876630,33905333083,26665939806,52805571537,64646816728,58633024603,23224353947,9802397078,30040253848,48948499867,3358512542,3928626910,2,317764736,105086977,9,2380775960,39294353947,82357277787,7995868443,5343991192,20162946462,3297748510,50538206,2218694558,0,15,9073095126,46868566488,57322910552,41581757275,36506063710,54484100049,30738621720,79810684187,65437504798,5538194838,59123893659,71586784670,9063941659,102568805918,91529524958,2,445164608,756605377,15,23078904286,81106133711,13484483281,2871272273,12935676758,43567575896,39644087131,53343982430,70419682454,2212685080,34511410462,19230229910,41186362776,13333792158,21282473502,1,512731265,17,1636438040,34905063899,38722384408,74811040598,87960666968,6248354654,79717475288,11931202651,14376170646,95554409755,40063415582,123271624086,4044871064,108442129819,26034447838,4052539102,29401724830,2,383229184,608975105,14,47446319560,41695015390,13733659163,41255227934,314606287,94774637270,12879172566,64357102680,61724505179,65481598232,43288659227,60213810648,19343635931,44919481880,1,714199041,15,37195268566,4012340056,33985135451,63609103451,223309980824,125865350299,279726191774,44742325654,47137265048,171168675230,23679227416,21918791195,92514924062,149196490462,28332681118,1,344676929,18,522973208,100447404555,55417082392,100001964751,4601140054,21389267806,68580176984,47684781147,73695716502,36845954203,53389997214,38421521688,5987611934,66953602454,61851944344,45724235163,72343119262,11818771992,0,13,4365910040,101841453592,298165498582,168465478366,33600914267,87404409822,105434264664,7755212056,15058900251,253424162203,1583085022,18646541854,76170549150,2,872687680,163489281,17,10231001115,48019206680,4365177547,29621605086,15282910038,97110291407,154086491102,35470009432,155087221851,62531540123,13418108184,7717451158,78800651736,72937457115,49098155550,15388755678,115327879070,2,470178240,84189057,17,11098124754,7245828632,64459608785,2777432923,35947955286,49548624984,38181368926,41194484886,143576818846,17170056472,24457266459,26893276566,7237604760,72721331614,94386955806,8148764382,61460395934,0,20,17119064088,27133440027,33728274966,13529809435,5734458065,143129928406,23523672926,172324217814,70120047704,112083367003,36226495646,97357632792,13281207579,11173279131,48684623262,68670162456,53443810843,14457603614,47419975390,4271237022,1,713169345,23,10093457430,14714085400,11939127323,11587166238,241335431631,70052671953,75429069334,5021106897,47820100438,21842297688,28483687259,130168923224,84318282846,11898094747,85374780574,47531263262,14197822870,33039455640,157365216667,92544038302,12707034648,36117091870,41808414430,1,360011201]
private theorem ok_46 : checkLeafNats false 21618 G_93 L_46 = true := by decide +kernel
private def L_47 : List Nat := [1000000,0,0,0,0,18,384001,3,32704,64008,64013,384018,3,32704,64008,64017,128036,6,11968,64008,32022,64027,32031,32032,384073,7,10944,64013,64020,96022,192027,96031,96032,384090,7,10944,64017,64020,96022,192027,96031,96032,128108,5,6976,32022,64027,32031,32032,576002,6,81728,32008,64020,96022,96030,192032,256009,5,9664,64013,64022,64027,64030,64012,3,6976,32022,32027,384006,6,14144,128008,64020,192022,192027,192032,384010,7,37568,64017,192022,64027,64030,128031,64032,128044,6,6976,64007,32022,64027,32031,32032,384026,6,15936,32017,32020,96022,96027,96030,192017,5,2496,96008,32013,32020,96027,76865,6,4544,12808,25613,12820,38427,38432,192116,6,2496,96008,32013,32020,192027,96032,96004,7,11712,48008,16013,16020,48022,96027,48032,252,1,91,27,6195359744,12493123592,17449484301,30672072726,36677160987,11699712031,8547852756,3239498262,33427931675,59358642719,32556069408,40289731405,13812220753,47373288278,68367950683,20690735966,67301266272,2427909201,18743419998,22123897952,11242517782,28246041883,4177167766,15771784926,40907396832,13616601055,47318288352,0,33,8193152,5,6976,32022,64027,32031,32032,7,106935424,2044241928,1578411277,1757938710,6102890267,1061624031,1719913376,24578304,7,10944,64017,64020,96022,192027,96031,96032,6,774976064,789910919,113165009,690038870,1975056987,386304928,8192065,5,6976,32022,64027,32031,32032,6,525423424,62611143,817075853,456679185,1399070998,1541573727,24578305,7,10944,64013,64020,96022,192027,96031,96032,6,164705792,1151281543,2392124493,782512854,499644063,1520881248,24576066,7,10944,64017,64020,96022,192027,96031,96032,2,89134486,803239259,24577154,7,10944,64013,64020,96022,192027,96031,96032,3,36547463,527549640,829188822,8193155,6,11968,64008,32022,64027,32031,32032,5,6334842123,1541907030,3184466011,229889311,1519528544,24578308,3,32704,64008,64013,7,358235712,1468997959,750447112,533723725,560812116,79651414,2059938971,8192068,6,11968,64008,32022,64027,32031,32032,5,204210955,698839254,540175515,1034396575,311386912,24576069,3,32704,64008,64017,2,421820299,147319062,24578307,3,32704,64008,64017,7,268206912,284464007,284464013,1478567126,757054875,1121068831,149362656,8262,1,91,5,1524139143,2233599835,230162398,110468383,554397728,12288133,5,2496,96008,32013,32020,96027,7,185000384,489666695,2118668232,202995537,522785494,2106765275,1533441824,8320,1,91,6,156805120,911518728,370868045,1056789780,495671190,2218672672,12288263,7,2496,96008,32017,32020,96027,96031,96032,7,102160640,3379837896,266371213,832926481,978438742,2418138459,1808607840,12288072,7,2496,96008,32017,32020,96027,96031,96032,3,23233814,81777627,333347936,12288135,6,2496,96008,32013,32020,192027,96032,6,669875853,74203540,1709451990,1757584859,2069820831,583251936,24576073,5,32704,64008,64017,192027,192031,3,40856022,118557659,469485664,16391177,5,9664,64013,64022,64027,64030,7,47785664,1303876683,367635021,294040596,238090774,706284379,263428384,4096131,3,2496,32008,32027,5,3327230479,618307926,2169193691,119176159,1589676576,24576259,7,10688,192008,64017,64027,64030,128031,64032,6,286523392,1249165192,516159949,744750609,568274838,2093003547,616714,6,2312,7499,717,3220,9627,4832,3,11483862,286477275,663747168,614539,6,2312,7499,717,3220,9627,4832,5,164069056,1161829896,1169860621,577062548,261918496,12288268,7,2496,96008,32013,32020,96027,96031,96032,5,1122094983,138196360,371859926,186006431,675191776,8192141,5,6976,32022,64027,32031,32032,5,118921736,977964694,1065206555,882940062,787441248,8462,1,94,4,9408,752969671,63923279,417294176,16384143,5,9664,64013,64022,64027,64030,3,450502856,2998427979,321061403,9360,1,95,5,773860555,119291284,1495796251,1044089311,674714400,8449,1,95,6,20102720,1529608776,1014100689,440809430,4659520027,488994334,9225,1,95,7,107818432,566316360,1908371021,97675217,1084026198,1852901595,814055392,24576145,3,32704,64008,64013,6,577515079,884955464,1651750038,1690854939,1994910303,1135108256,24576079,7,37568,64017,192022,64027,64030,128031,64032,1,423257184,24576076,5,32704,64008,64013,192027,192032,7,1114723656,1067387339,212118029,1080689748,708724822,2452484955,1553683296,12,159226785814,36623725572955,73678483600224,20571280950560,234168022107542,1281078317417883,620985663710623,684427708704160,983009210832603,1539345382340319,1261055955617504,399668270368800,0,10,70954295835,4895400800,14586893403,8961819936,11426387350,7894590878,33143268768,45907637979,11647186911,71100635104,0,16,61521947,91722859040,14151414614,98072810335,5865067360,34394203232,18941408534,21962769691,7919850783,24111715734,57858053535,60619605726,23902951135,58827663072,47438358430,143356516320,0,14,10335211547,52064748054,118441603611,167716365279,14121423958,54451725403,22866523232,1721009440,95013438878,73948452574,72892983199,16911628192,137416931295,67894695904,0,9,47971230560,45912695899,1727591702,35170989462,20004812190,43438011807,40599476127,24009746336,5466126303,0,16,6643957782,17070371286,45919302166,3929514523,94884250143,144585567,28106842976,92831171550,19824268374,35704243291,13175190942,59554232030,9641772768,30968956831,53156849568,16414361568,0,16,8070381595,70505013782,35777610267,121775239711,10988425950,9215382239,7713669974,49640563547,24296047712,9543120283,21283161502,82228184798,46578407328,75446519775,66947041248,2383956000,0,14,20813046304,7542555488,12475257942,44273087579,47472186464,8642381078,12818240918,63160034715,48541075163,24260060894,23703496415,14159288222,75290646432,42400147423,0,16,18540847624,118031155739,116186194464,233104544459,76159087456,11885266006,6661137503,5351232795,60542846239,84974503328,57156622046,95837333215,51560519392,58101688224,29688391647,158009882592,0,19,41776066587,278016852703,85974328150,2572022619,139752944479,57219728475,47017051232,10814727455,2516735264,48546788758,61810505115,120368801183,42807604640,3522975451,265653941983,31976064736,74377971614,17432356768,253965678560,0,22,9045475350,5561245727,7906455584,36102214088,119081107915,4377280992,29505532438,77185155803,3204338398,123985371990,170784420703,62355473248,24646919254,32387544159,74280563995,21696861472,14144533910,29103416734,47097566,17514842015,46520002464,11826501664,0,17,2628284447,2611904544,10760614344,51400987168,81739293526,6118212443,46137733983,17524446048,12193142038,24403436827,18895852831,12963419424,5944313238,31465674143,7145932511,43315128287,16117790752,0,12,10703257627,6836903968,14752510687,42741298011,89164530527,41118557275,35416847456,33672729878,6122521887,4295997150,71303194528,23079520288,0,16,181014020559,96544838102,41493393886,46764823062,42047177246,27107414559,1538552667,8863978335,199680619483,31210832992,32238409115,54975010208,23208171230,2555963295,57402820512,2370934752,0,19,4034314262,17247129627,17847259168,75551142347,36102214152,158906028555,75544228374,194959381019,177055970016,5926511451,106483020763,37674091487,14009906144,12041217110,15953548383,33413989782,3725600158,32962418592,8283076576,0,18,9742532630,33711145423,36102214110,19196289504,93160071702,91915575839,17689137871,31357653846,7923610459,175961183,19001779478,24403436827,20604454175,26173883680,22062101910,6953993630,2685659039,49601329120,0]
private theorem ok_47 : checkLeafNats false 21618 G_97 L_47 = true := by decide +kernel
private def L_48 : List Nat := [1000000,0,0,0,0,17,128001,2,11968,64011,128018,2,11968,64015,128036,2,11968,64019,256073,6,6976,32022,64029,96031,32032,64033,192090,6,4032,32020,32023,32027,32030,64033,256108,5,11968,64019,64027,64031,64033,64033,3,2496,32008,32031,64002,3,6976,32022,32026,128009,4,6976,32022,32031,32032,64012,3,6976,32022,32027,64006,3,2496,32008,32033,204810,7,20032,12820,38422,12824,64030,12831,51233,128044,5,6976,32007,32022,32024,64027,256026,5,11968,64015,64030,64032,64033,256065,5,11968,64011,64024,128029,64033,244,2,68,91,64004,4,6976,32004,32022,32027,28,157466624,1226903572,3922804758,9095008283,9502736413,1903730719,33787936,21368520987,13605286422,6040777246,9345135135,477475361,6941717213,4626395871,6428115928,5141545946,4800709844,45610984664,3881809182,10422338849,5702239643,5892892065,1480222170,4099540509,28024010273,5361370782,5541439390,4500420513,0,32,16385152,5,11968,64019,64027,64031,64033,7,6098880,1982847827,10692826,96944795,675810845,40098783,214769377,12290304,6,4032,32020,32023,32027,32030,64033,7,244518592,754940811,863486036,640068952,2128485659,89823200,31098145,16384065,5,11968,64019,64027,64031,64033,7,169759936,304926164,51504794,385956251,139038110,591582559,399207841,16386305,6,6976,32022,64029,96031,32032,64033,6,18768192,886193291,203371476,501586456,827393437,467207071,12288066,6,4032,32020,32023,32027,32030,64033,5,524714436,913298696,631354895,451373275,626340001,16385154,6,6976,32022,64029,96031,32032,64033,3,317044299,620430299,363380445,8193155,2,11968,64019,5,1675063243,294499795,266728923,83596445,218845345,8194308,2,11968,64011,4,911448847,416095702,8441560,22365726,8192068,2,11968,64019,7,35689216,1104709651,48481300,712686877,600657247,651663328,750843105,8192069,2,11968,64015,4,150491478,476365144,33878875,26045665,8194307,2,11968,64015,3,98653336,575405403,241534369,4096260,3,2496,32008,32031,4,233763343,240952595,1007344151,47029912,12288262,6,4032,32020,32023,32027,32030,64033,1,490628065,8263,1,91,6,255095695,178123475,61342936,541178907,112308254,334301537,8192133,4,2496,32008,32029,32032,7,16659904,1304951044,388662407,387757195,297226708,367052182,523552032,8320,1,91,7,189139840,97799059,1564116,363456410,237946587,97650462,93171617,8456,1,90,7,147720448,558031695,1381018387,568474330,193189915,128118366,265452513,8265,1,90,3,194622744,89401243,111282529,8328,2,68,91,7,70998464,432820740,5749332,66228694,80554591,100305248,6590177,122880074,7,153408,128020,320023,704027,320030,384031,64033,4,157854468,204468119,216841245,16501409,8199178,4,6976,32022,32031,32032,6,37294848,68012628,212577750,22182552,270299483,65551261,8192259,4,2496,32008,32026,32030,7,22320320,1711120143,2123374355,919735766,1895241437,1066024032,1459206177,10507,1,93,1,124733469,8332,1,93,7,128822976,1411606607,557470483,348748506,747488091,407138141,544285409,8461,2,88,93,7,3358912,25942023,136831624,746768075,259869711,251067800,568036065,8462,1,94,5,1140406415,402594835,405476247,848070680,169476891,8192143,4,6976,32022,32031,32032,1,68875935,9360,1,95,5,687886411,470158939,368238301,676340831,640571745,8449,1,95,7,48491840,915215239,595609224,259629003,625130003,563738144,1004690465,9226,1,95,4,1723275471,985249107,1084502,992106392,13107279,7,20032,12820,38422,12824,64030,12831,51233,2,54706584,737565531,6144077,6,4416,48019,16023,16024,32029,32033,7,17223168,213612424,79409940,389314070,235450584,368163485,4791456,6,807160792347,95502810887579,251304510703323,7696402384607,190777749100257,3974960867361,0,9,9256187096,14107849947,17042359702,4877612507,5026539032,9807423003,20389709345,21808244443,3897833441,0,15,126400558031,76969559000,99767100379,54023918561,6848382168,3892598166,14227502561,3750024728,5212612123,40043959963,922273441,16877135582,34038224863,10133096417,18117355617,0,18,826384417,12271292691,17174840280,37383832542,136949613535,36920722401,15597585619,48501859547,24918439137,2017662427,34899854879,1544713760,5422229025,9585301153,1090426590,16460822240,9402677151,86449575903,0,12,9144325083,5286909151,8221758747,19560760731,4634531231,8332903960,42651940379,17128801825,2343540385,14474229472,1163462625,2688915553,0,18,1028083739,6184124703,4936094241,85674288079,71568896987,92016341983,7707812833,97530987743,9409242395,498877729,1660290454,33558537695,12197840353,27996210720,10443634398,28938020576,9992111841,5869303777,0,17,19121582619,10920411867,16255730646,14566089694,75549348831,36105987041,5371360481,21229684123,6677792280,22131996187,176604702,2707269151,17886410273,1660290974,14581299103,49859934175,790374433,0,16,105066881759,7693460769,46949987734,63796819352,60304479643,18990593505,35584353816,76975457819,45271832286,64370763487,36341245665,10093885281,28873996255,29884397536,84143638497,31378135137,0,20,11650646744,10601300943,37172327391,30969857235,12086691041,4080153883,89520055711,20089738711,40811501021,18370922008,31544374811,41971643935,15670175265,51775436449,5765826270,132179257055,59963762401,8154081183,13744125921,20680931425,0,15,169097790175,33476130017,13006144795,58019972502,39012234648,72942466529,48792225304,76636427803,24385185310,113346545375,37774862048,30101911265,338229153,79987615713,34649364577,0,20,57602036694,16413406175,33938469857,15565743320,6517368091,15280084376,357397918,13486249375,26833790488,53759714843,41440855585,2333259419,7579195041,31633618651,3639031517,57255962337,1302894494,32966060000,66679863265,22773213281,0,17,31408873751,37779988760,74156851736,14905086497,4844934355,28305126615,319677659,65960994207,4756850135,54224729627,46983968285,79705687585,5186631329,18400261851,18633836385,131847952351,22227654624,0,10,53537669857,6930277336,102974202843,9503507739,13974738209,38634075547,15911773720,33453458971,172595233,23369050209,0,18,28251075096,16362267352,52320690911,85854470881,82648323030,28747506648,37200590043,13152765153,1962276123,24290186647,42385974680,15798085025,34310112795,20262606491,70585309151,8098023392,67126196193,20985161825,0,22,11518681115,316772385,56972235467,16371065555,5138961121,55286338518,10704258008,15225676767,29912499411,30853510427,1743209761,13162624408,1660290462,32277149087,9574393307,1308509720,23646451227,5021259294,25183266337,3436426975,5978294113,4511082593,0,21,399081499,8964849695,6089482273,37035455190,37684396763,40707900127,23790519510,44834739423,1008616673,9643234710,14535804315,4892182040,33905427995,12027876897,1117284001,39736420059,34170070879,24542996321,31721064416,15638767585,10295224353,0]
private theorem ok_48 : checkLeafNats false 21618 G_99 L_48 = true := by decide +kernel
private def L_49 : List Nat := [100000,0,0,0,6,1796229300159608869921,20735012589316952638556,18226253408732296477766,32024420033216694074448,20808793674797558688791,18152467610899820485697,17,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384090,3,3904,128009,64017,384108,3,3904,128009,64021,96002,5,10752,8017,8020,24024,24028,128009,4,6976,32022,32031,32032,134,1,92,384100,4,3904,192004,128009,64021,64010,3,6976,32022,32034,256044,5,9664,64021,64022,64032,64034,384026,6,15936,32012,32017,96022,96032,96034,244,2,68,91,384004,4,32704,192006,64008,64021,250,1,98,153650,6,4544,12808,12812,25617,38424,38433,22,481042459,211128351,1440350495,1569710498,701596246,726090331,691106402,1308975775,17015579,242467682,1252643871,187794466,219358299,597988511,340526488,620291485,547378651,480515554,96904731,522802720,935790300,869496866,2,10677120,4704705,37,24577152,3,3904,128009,64021,6,240457,58181966,3551382,67922456,32536475,14401311,24578304,3,3904,128009,64017,7,6993284,23463242,243764430,102659153,57117464,28411295,28150880,24576065,3,3904,128009,64021,7,44939910,13955981,110640532,117390933,41587995,8251229,24919393,24578305,3,3904,128009,64013,3,7838980,31189263,33624285,24576066,3,3904,128009,64017,7,22481156,44212230,50993800,25939151,51954203,6741789,5882721,24577154,3,3904,128009,64013,4,7042308,62944459,1060627,8347672,24577155,3,32704,64008,64021,6,26249476,12648646,11345551,21063894,26197403,1773021,24578308,3,32704,64008,64013,4,4257035,7649299,19633240,16471643,24576068,3,32704,64008,64021,7,17982020,7912268,9869134,10575444,5363927,31954392,23260064,24576069,3,32704,64008,64017,4,38735183,1332179,36800790,40399896,24578307,3,32704,64008,64017,6,29932356,1890374,3309327,10479702,79068763,26528924,49152260,5,32704,64008,64013,192024,192033,6,10548692,37436251,40950045,9498399,63700577,2229858,8262,1,91,5,35102788,13625353,35320778,2250968,17692059,8192133,4,2496,32008,32029,32032,6,25956292,25882063,6651283,46312215,10778587,25051553,8320,1,91,7,8462537,27218892,66350612,69893781,11689239,8954520,17588832,8455,2,68,98,7,8900480,44242886,32657032,14217740,17237141,3901206,3352352,8327,2,68,91,7,7974272,30609540,29248390,3069073,3668628,18049942,11975640,6553672,6,9152,12823,25627,12831,12832,25634,3,7616516,558025,4589275,8199176,4,6976,32022,32031,32032,6,41707780,91739465,23767882,378193,18595611,20132450,4096131,3,2496,32008,32027,3,7904024,21954463,475682,9830659,6,4544,12808,12812,25617,38424,38433,7,14293504,5863240,15141581,5383248,1276374,17509720,18026720,24576073,6,15936,32012,32017,96022,96032,96034,3,2126415,920929,1176930,10506,1,93,1,34159197,8331,1,93,7,4825860,94340934,28129164,44561938,24186583,72326936,34603489,8460,2,88,93,7,74165444,10610569,16929610,3486092,2545176,37663067,42640348,8192141,4,6976,32022,32031,32032,4,7778582,21707807,34761121,8651362,9358,1,95,3,13200265,46072974,16591005,8449,1,95,6,5274889,115178198,30321816,43536219,44253983,31815074,9224,1,95,6,49450308,11138888,6500431,7372955,13478429,46884769,4096077,3,6976,32022,32034,5,15378646,6608408,43995739,2887135,3275746,24576076,4,3904,192004,128009,64021,1,18055708,12808,1,97,7,2581120,19147206,9022093,12696276,62546076,31424800,40861153,8270,1,98,4,50093636,57607882,9657617,50468450,8448,1,98,5,18274052,30008328,9216783,33887315,193435,24576271,3,32704,64008,64013,2,43031945,53240342,24576079,4,32704,192006,64008,64021,2,21610262,18027483,24576272,3,3904,128009,64013,5,19051087,19734999,8356443,22448609,567266,0,0,7,3122639451,358397336,843552162,258274840,3461899803,3372709595,1243928284,2,8328898,16408576,9,1686573659,1032287330,340194722,1150416408,2337097243,455595740,2071262946,115189727,1721788578,2,1693825,476355,20,130142486,1249243416,1415762203,339403286,1031922200,2465223263,2263823064,1166804130,404862166,586118360,1251505371,551109922,1469539675,551417238,1089996189,1755719387,641713884,387946338,981731295,748435618,1,8727233,11,630899286,3030458971,1863897695,278930838,1327887771,314209695,320423448,2557179419,51754530,205059804,565815074,2,7592768,9001345,14,2308743771,133431906,627528662,1073509474,270107803,883553494,386741654,885216667,1601074715,2314585631,474982108,4482942690,2504853282,192473250,3,190850,2673600,4841409,13,353730840,837276179,1244304027,3168596943,235967446,509187283,1255343329,347637142,165615008,409892257,675419677,384448219,478148316,0,12,10739971478,3674355096,7518139803,4122670495,4183713185,4361557410,2960471579,994453023,1689741019,2059671260,2903615455,54175906,2,9669632,31206465,18,65679650,3512762971,726918043,279540834,822191256,532526242,1069495519,1308882210,251315547,1564214678,143320472,4655146395,5947413919,1940780450,406697499,2201146911,1956300508,437196897,1,27977731,13,1334116955,3377226335,4225917656,4674917090,3721929942,3925087638,1407755672,4361450907,856069537,2171684258,1510962715,2117342939,1787434722,2,160770,34894848,14,3627061851,776725087,477676130,2483913679,1240220627,340689942,1060336851,1534412184,2208081307,1766757791,1091425816,1025402396,1682740956,97826530,1,1200835,20,4053053720,2125230488,1207235163,117396507,442025048,1072313688,629474651,4987352470,293078427,8472003999,2123838881,7745803682,2464363992,538355227,2867619361,7102093020,1721944031,581756898,622729314,4450424994,1,45191875,11,690274584,96162902,298194011,76416155,467444952,4123084182,237421979,3077068194,1490871835,857745247,2998015967,2,718976,6694467,15,8204568,1355497762,2348913171,1579692635,2796159702,3136611032,1389720527,605918163,73716696,1428514003,1676219798,2453955995,2147202461,325633565,2014238428,0,21,337354774,318161481,330728027,3054944984,1034171163,88421206,41976664,669934616,1822811163,1841161494,1136297243,694240663,2612770200,262096289,553629211,34170399,2764248796,726968032,1069070303,1200310242,999409826,2,9509888,3346052,16,1942438178,538137112,1502974678,2357826264,450798363,2924651490,1150477528,1591170454,4718585243,1823659423,558032289,1183184411,1646311131,819406562,150357858,2834663391,2,10382848,3137413]
private theorem ok_49 : checkLeafNats false 21618 G_101 L_49 = true := by decide +kernel
private def L_50 : List Nat := [1000000,0,0,0,5,6125191704635469872257,38698176492440773411856,4206723883595417359463,15053413233328867058788,25097948667816633734235,16,640001,6,58304,64020,64024,64031,64033,192034,384018,4,27712,64017,64028,64033,1280036,6,110912,192012,320024,192027,128033,448034,768073,5,10688,256009,64020,192031,192034,384090,3,3904,128009,64017,64108,6,1024,16009,16024,24027,8028,8034,96002,5,10752,8017,8020,24024,24028,128009,4,6976,32022,32031,32032,134,1,92,18020,7,4489,8215,4504,794,2651,6364,7138,115210,6,9152,25609,12817,38422,19224,19230,512044,7,22208,64012,128022,192024,192027,128032,64034,1152026,7,35776,128009,64012,128017,192022,192030,192032,516,4,64,155,156,162,244,3,90,91,98,133,1,98,19,3922993745,17638998614,17786692187,30740533855,10154599384,4530865238,6143853974,4671268252,7191315874,3582395928,10336925211,14650873375,4289795617,5161551519,27182552796,9498560221,5820684000,2447509410,25390094306,1,84756288,39,4097152,6,1024,16009,16024,24027,8028,8034,4,530145688,513997979,379258975,727261474,24578304,3,3904,128009,64017,7,80411264,1032961225,136349132,6316628,180190232,917543391,40936096,4096065,6,1024,16009,16024,24027,8028,8034,7,1482837961,59683988,144957400,1375895964,780958,1373151585,314520290,49154305,5,10688,256009,64020,192031,192034,7,71014720,223963593,89794385,27939284,340952029,423170849,449837346,24576066,3,3904,128009,64017,6,17496204,1699036751,451521879,359237724,252404320,100056673,49153154,5,10688,256009,64020,192031,192034,1,87515416,81921155,6,110912,192012,320024,192027,128033,448034,2,40733720,24074594,40962308,6,58304,64020,64024,64031,64033,192034,1,69749076,81920068,6,110912,192012,320024,192027,128033,448034,7,45009664,356787593,30066708,523768152,154436637,268489440,516273506,24576069,4,27712,64017,64028,64033,5,412481295,42098641,790781590,404795352,215742683,24578307,4,27712,64017,64028,64033,5,852999434,179026124,111927761,126408474,1406343970,81920260,6,58304,64020,384024,64031,384033,192034,6,463653007,8619092,214271835,188449373,459844833,51038626,8262,1,91,6,97225,138666380,45824657,411553114,462587227,453261090,57344133,6,27712,64017,128029,128032,192033,192034,7,57963660,32578897,344618967,439089050,288657437,435115617,21604706,8320,1,91,7,857774793,461105868,99588308,412735640,137512669,566994849,525863266,8455,1,90,7,101145216,106925196,2498449,214712792,91110426,490823900,150822369,8327,3,90,91,98,7,50583552,225205964,160437521,922460822,471305304,798829085,44674785,49152072,7,49472,128009,192023,128027,128030,64031,64032,2,653116873,193218850,8199176,4,6976,32022,32031,32032,6,435568713,490146646,7128024,194003867,64086239,240239586,20480131,5,10304,64012,64027,96033,96034,2,323991899,402635935,49152259,6,17728,64012,128017,192024,64028,256033,7,118920640,213099785,111012116,6505814,172028056,145199133,402936673,73728073,7,35776,128009,64012,128017,192022,192030,192032,3,42694799,377230616,30494811,10506,1,93,5,248097047,28817563,71570525,47217377,362534626,8331,1,93,7,58901696,467593929,36327436,190345937,426469016,256343450,453773282,8460,2,88,93,7,642876810,115886028,170307480,71867546,394541532,407507997,438073186,9357,1,95,3,359647642,222377307,511690082,8449,1,95,7,60275593,33131025,764658262,771865368,576793055,112654560,252926178,9224,1,95,4,287959377,379703834,214624029,403564767,7372878,6,9152,25609,12817,38422,19224,19230,3,12237656,568039067,174605919,1146956,7,4489,8215,4504,794,2651,6364,7138,3,110385482,51226267,41998370,12808,1,97,7,301860172,638207834,103362780,246817373,37921823,685281504,238109793,49152143,7,49472,128009,192023,128027,128030,64031,64032,2,187948891,196892386,7379983,6,9152,25609,12817,38422,19224,19230,1,650201051,49156623,6,17728,64012,128017,192024,64028,256033,5,1332347919,212573015,887002008,75550113,1221713058,8719,1,90,6,1593280,367545484,501446040,210536218,618411547,258570402,24578063,3,3904,128009,64017,7,292569100,283381265,499365722,713650332,96980765,926335585,778224226,12303,1,94,1,77312609,24577039,4,3904,128009,64017,192024,1,192460632,10244,1,98,5,1758400,51623305,704240202,1157046038,189458584,1,40268610615003,0,6,4915856792,16159622680,27783702043,9372620322,38704207579,5131179743,0,7,11469681243,44845725211,19957102114,28466050779,18855642847,8124282594,30041536674,1,8859841,18,25812771423,38098600731,34402206680,1323811921,4432532895,1678099872,10385610145,22095070626,24999671256,11502999064,13448042010,54611207707,3460318939,71012042461,4457199329,33881011938,22892533727,70535837666,3,10352066,125509313,55595587,14,14565544534,31444087387,14712160863,13965784155,1688577307,5998749078,22822970779,1366398367,7136495010,10962327064,42990196251,10384377375,12048168930,8366373026,1,91710336,13,46596100699,9460143185,6459397526,1616094623,8476095905,29548234146,26967852571,94987807,10365310498,978609819,2262324955,18281699036,368932834,2,791939,68378816,15,2678596379,95682016207,4271461334,63863952344,86818599899,39954011106,7703549343,7912433056,11667436961,3872912856,12616627739,17846961697,9925629474,12674909851,36440069858,0,11,5972787803,2119533151,19916653974,15883847064,54379881883,35332068767,23421552159,76396938786,30894020319,15009765090,27168610271,2,422502785,177102980,16,1321567003,5659595857,30929515615,6658065814,52740621720,71060055451,15964841375,351061528,1147368987,22631663135,4298876450,16789083867,30482347999,3200919649,268875874,519870626,2,85035777,343340096,15,57886892639,10867471320,2709615899,34602960278,46416623000,85511194011,7266993567,24905921953,34794747298,16165967393,31554762459,7799293663,40039298786,5457532895,41707726818,3,65729346,139157889,35202052,17,3538948694,981713496,7022342747,8271483487,35996455576,10434581455,13346571355,2999612822,49409205656,55072171419,22436296095,11903837720,7518311963,590419490,27111106267,2562385628,8319199330,2,77664129,122358848,15,29912679007,19662078927,31298573272,5225219167,6183286043,50275620246,133659620767,18486064600,85207561754,4099221021,1609856546,28567693019,98292618972,81418368735,27702327263,2,115501057,531828352,15,18988311131,54854267487,5921203291,12899583126,18082661659,27779896726,15131624859,42670663071,30362383832,11791644187,4414834209,27055990306,12333123292,26206119903,4762642402,2,232202817,180084224,17,16757781087,129367135183,81381893080,157287379938,31644238939,33345991830,14344967446,2193446171,2840536470,53306676635,46346352031,82285614498,48858653,14162241057,40194803234,6025504475,90821240546,1,243062592,19,3430113307,2914304585,43172496342,1682936920,7622603867,2425345304,7788836248,6700733851,5739382174,40914195871,21527881121,2073605656,21465294364,19500254750,10492638754,15825745628,11359622881,49770575839,11887978658,1,71523969,20,3213304401,17922630235,16139039327,360645403,10419831768,6937175010,56278967455,28371154326,4786562456,22083773851,49938707871,46392165793,63859836322,17572959768,32380761627,22874945058,14966462171,21791856352,58512897762,41026688991,0]
private theorem ok_50 : checkLeafNats false 21618 G_102 L_50 = true := by decide +kernel
private def L_51 : List Nat := [1000000,0,0,0,7,71829816957532027518130,4207922050391555148979,66440716427246262523060,21556317922905272998991,11590222583640496293149,4650849758245695300727,1771755866435934002311,19,384001,3,32704,64008,64013,384018,3,32704,64008,64017,768036,6,68288,128008,64016,192024,192027,192031,384073,3,3904,128009,64013,768108,6,10688,256009,64016,192024,192027,192031,384090,3,3904,128009,64017,230433,7,3136,64008,38413,12816,38423,38424,38430,64002,3,6976,32022,32026,384009,4,3904,192007,128009,64013,64012,3,6976,32022,32027,69894,7,19401,7757,3920,11734,23256,11738,58207,115210,6,9152,25609,12817,38422,19224,19230,512044,7,22208,64016,128022,64024,192027,128030,64031,384026,6,15936,32017,32020,96022,96027,96030,145,2,71,93,59969,7,19977,13901,3920,18264,11738,18269,29983,150,1,95,166,2,88,95,4068,5,265,3214,272,2010,2015,25,2538131465,6507057168,6342008849,8095862808,10810757151,7585440222,455787017,6632890970,5337658189,8186676058,30977688479,3511477265,8966738970,21874701342,16286876759,9360036955,22389417054,3880359197,11330192670,19523138847,1307911578,9221531165,15411136030,3053033183,25576720287,3,7758912,14200641,229158146,43,49153152,6,10688,256009,64016,192024,192027,192031,7,8653760,57171280,496598802,371752404,2615418392,723740189,2746968287,24578304,3,3904,128009,64017,7,309641856,511576521,333452184,598663578,696506011,341046238,1151189535,49152065,6,10688,256009,64016,192024,192027,192031,7,26029248,1524287886,217729232,196039830,782116570,579136158,837513631,24578305,3,3904,128009,64013,4,1319871819,57739924,884611416,160349534,24576066,3,3904,128009,64017,2,333653777,390700184,24577154,3,3904,128009,64013,1,243371291,49153155,6,68288,128008,64016,192024,192027,192031,4,832590,81158038,31770456,648134751,24577156,3,32704,64008,64013,3,359929240,504538331,65402078,24578309,3,32704,64008,64013,7,149711808,40890759,1099376715,794899215,132316048,695769179,209078431,49152069,6,68288,128008,64016,192024,192027,192031,4,281050889,566645400,310356701,31151519,24576068,3,32704,64008,64017,3,6385622,317208536,366310303,24578307,3,32704,64008,64017,3,357067918,237341846,502338911,14745861,7,3136,64008,38413,12816,38423,38424,38430,4,1000834767,318158806,407687832,457684063,24576262,3,3904,128009,64017,1,52230614,8263,1,91,5,155216137,2343377,50989976,265780378,625034715,8324,2,71,93,7,1151378632,503398160,666867473,207022292,155170966,393783128,38704927,8320,1,91,7,526273417,1106927568,1109797713,86755287,260746712,925370651,453457311,8456,1,90,7,32742144,158605961,557345168,678120154,81702875,730673374,1595272415,8265,1,90,4,47934551,342690712,262167002,477860639,8328,4,88,91,93,95,7,18963208,845893776,701640465,451760598,97531928,317387354,309810847,24576074,6,22592,64009,32013,96023,96027,96030,2,73208470,283567519,4096131,3,2496,32008,32027,2,178520329,86737686,8192259,4,2496,32008,32026,32030,7,148493568,157506441,612079632,497911828,164576854,408109466,506618717,8267,4,88,91,93,95,2,160991320,11116507,10507,1,93,5,165432013,45942674,31476500,392686423,111678491,8332,1,93,7,278903305,267056976,818440594,570655770,164257053,5651422,501454623,9353,2,88,93,1,336784600,8461,2,88,93,7,42501515,294007373,188573584,29995862,259088027,17826205,130599071,49152142,6,10688,256009,64016,192024,192027,192031,5,581413645,648134418,349454102,970618331,426256478,8463,1,94,6,492566024,1173036815,23862551,1134117016,1128720475,1055215583,36864080,6,56128,224009,32016,96023,96024,96030,4,750335503,142583633,391738072,541666203,14750224,7,3136,64008,38413,12816,38423,38424,38430,6,567760519,268830792,31427734,491370584,940871643,328661151,8720,2,88,93,7,125782272,317489737,508063181,126834000,555267416,16684061,979983199,24578064,3,3904,128009,64013,7,308378112,350549255,220717577,240535248,37290267,103420254,47146335,12806,1,95,2,50915474,396270166,983121,4,1856,2569,2580,7707,4,208458514,216624470,23965915,38139614,12817,2,71,93,4,657443783,50899915,73012824,148938142,8721,1,93,7,576239113,557047501,379629264,278759185,635907418,108969053,480096031,24577041,3,3904,128009,64013,6,115916237,383108754,368241302,576400472,1145577307,162680990,9219,2,88,95,5,88385097,128244814,441250456,385182555,318433695,24576082,6,15936,32017,32020,96022,96027,96030,2,79946454,230000408,254029,5,265,3214,272,2010,2015,1,207630417,12814,2,88,95,4,129660041,221271702,173700184,810372891,3,53982551221656,84977376806424,262305429108251,0,9,731345432,30985396827,16179364760,14968464534,5888300440,12382274971,26993944091,17083578075,35564979935,0,10,2892440088,73623380571,27215020886,198497368,57723180187,5653362070,13249471960,52368180763,27041642015,105789421279,4,219362304,6480515,383812162,868270660,12,5216154200,21232837211,4307457112,7440323679,37110465686,57600443547,731997464,21595317654,3240449432,43281560987,11045549595,31772956379,4,33150720,35780995,35381122,253632004,11,14251111000,49441288795,10511909723,6457869718,9947633048,15467988383,32569271832,113222137371,34889553439,27899959005,140572767967,2,30985157,14562561,11,61169979995,18894353112,8787571544,2603176984,13310866523,772813983,7520839071,52934706715,23205529119,19316680347,88283662047,3,124921920,519964610,352698692,12,32459666011,4389057357,15542453080,17389589590,39044584603,4395677078,19964310936,2436380059,42763679,44539168283,32495548127,2509256671,2,134783680,282956036,10,6114783832,57623286363,12642153304,986436632,11445593247,1321964831,29011125654,21353276824,19092780443,7862158872,1,237758722,15,117769081435,14345818968,66447184731,5003883544,4529034395,6169064726,4888266015,304489886,3576571354,255509981,8852297183,65642702363,17903253149,1700243165,110241199839,5,129095046,3539200,37529733,295931394,1321406468,12,11984589272,38403261019,22693348184,11205497880,7784256603,34632008854,39070889115,21140702614,35202028952,18323563931,48153310747,10957518559,4,9485509,24491075,730216962,338507908,12,31463965272,64578003547,5423268694,17949680472,26574353563,3316544790,1678415128,18075665819,3716257182,14228207131,14970586653,14566467295,2,43914373,189907841,14,10656641560,74984751707,8486195806,7788331864,5515338590,3080406104,4440872027,59102327958,9341265051,15908939158,37125932440,26853856667,29711955487,7097509855,3,164807808,42695747,417441794,8,27204645720,1125651547,104106648731,3677685014,3480032536,4497089942,1685214744,8681842202,2,5780995,239215938,12,3458015766,52260495963,48727302870,41684992863,34075382742,15481553886,61979645083,17396679960,3735721367,17726768536,25059788187,3532264990,2,169685697,828424388,13,9077366808,13750665752,17112453718,11774284379,15875330904,84566799515,225404317,12918175135,4209141274,60431746587,6597817886,13327509213,68169357023,3,26033153,220769154,629026308,17,5180895817,25317220950,8746689112,28826649179,30809347094,2273322065,37556028502,13028107352,19532051602,41525998747,7237617046,23791121816,14948283806,64355489183,10964555291,22655825439,35845662431,4,235072,28298691,514139202,524465668]
private theorem ok_51 : checkLeafNats false 21618 G_96 L_51 = true := by decide +kernel

private lemma prove_subtree (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum ≤ (11335 : ℚ) / 100000)
    (heA4 : ((edgesOf false).map (fun e => if e.1 == 4 || e.2.1 == 4 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A4 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA5 : ((edgesOf false).map (fun e => if e.1 == 5 || e.2.1 == 5 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A5 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (heA6 : ((edgesOf false).map (fun e => if e.1 == 6 || e.2.1 == 6 then Efn e.1 e.2.1 else 0)).sum ≤
      (evalLin vec1000A6 z0 z1 z2 z3 z4 z5 / 1000) * (evalLin vec5068m10000A z0 z1 z2 z3 z4 z5 / 10000))
    (hcut_sound : ∀ Sm Tm : Nat, (Sm &&& Tm == 0) = true → isIndepMask false Tm = true →
      0 ≤ evalLin (vec500m1000S Sm) z0 z1 z2 z3 z4 z5 →
      0 ≤ evalLin (vec1000STm500 Sm Tm) z0 z1 z2 z3 z4 z5 →
      evalLin (vec1000T Tm) z0 z1 z2 z3 z4 z5 ≤
        50 * ((edgesOf false).map (fun e => evalLin (ceV7 Sm Tm e.1 e.2.1) z0 z1 z2 z3 z4 z5 * Efn e.1 e.2.1)).sum)
    (hG : ∀ g ∈ initFacets, 0 ≤ evalLin g z0 z1 z2 z3 z4 z5)
    (hExcl : ¬ (0 ≤ evalLin ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, -1000, -1000, 0, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨500, 0, -1000, -1000, 0, 0, 0⟩ z0 z1 z2 z3 z4 z5 ∧ 0 ≤ evalLin ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩ z0 z1 z2 z3 z4 z5)) :
    (21618 : ℚ) / 100000 ≤
      ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_0.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨500, -1000, 0, -1000, -1000, 0, 0⟩ G_0 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_1 hG0 hG L_0 ok_0)
    (fun he0 hG0 hG => split_step ⟨500, -1000, -1000, 0, 0, 0, 0⟩ G_2 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun he1 hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 0, 0⟩ G_3 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_5 hG0 hG L_1 ok_1)
        (fun he2 hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, -1000⟩ G_6 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, -1000, 0⟩ G_7 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_9 hG0 hG L_2 ok_2)
            (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩ G_10 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_11 hG0 hG L_3 ok_3)
              (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, 0⟩ G_12 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_13 hG0 hG L_4 ok_4)
                (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩ G_14 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_15 hG0 hG L_5 ok_5)
                  (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩ G_16 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_17 hG0 hG L_6 ok_6)
                    (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 0, 1000, 0, 1000⟩ G_18 z0 z1 z2 z3 z4 z5 hG0 hG
                      (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_19 hG0 hG L_7 ok_7)
                      (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, 0, 0, 0⟩ G_20 z0 z1 z2 z3 z4 z5 hG0 hG
                        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_21 hG0 hG L_8 ok_8)
                        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_22 hG0 hG L_9 ok_9))))))))
          (fun he3 hG0 hG => False.elim (hExcl ⟨he0, he1, he2, he3⟩))))
      (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 0, 0⟩ G_4 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_89 hG0 hG L_44 ok_44)
        (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, -1000⟩ G_90 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_91 hG0 hG L_45 ok_45)
          (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩ G_92 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_93 hG0 hG L_46 ok_46)
            (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 1000, 0⟩ G_94 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 0, 1000, 1000, 0⟩ G_95 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_97 hG0 hG L_47 ok_47)
                (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ G_98 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_99 hG0 hG L_48 ok_48)
                  (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 1000, 0, 0, 0⟩ G_100 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_101 hG0 hG L_49 ok_49)
                    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_102 hG0 hG L_50 ok_50))))
              (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_96 hG0 hG L_51 ok_51))))))

end Helpers
end Erdos128_H1_R1_H1_R1_H2_R1_H3_Proof

open Erdos128_H1_R1_H1_R1_H2_R1_H3_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro V _ G n₀ e₀ hTF hn23 he11335 hex
  classical
  by_contra hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'; by_contra hle; push Not at hle; exact hno ⟨V', hV', hle⟩
  have hn_pos : 0 < Fintype.card V := by omega
  dsimp only at hex
  obtain ⟨col, u, hu_col, hb_le, hC3_lo, hC3_hi, hCbig, ha_lo, ha_hi, hsym, hobj_lt, hExtra⟩ := hex
  exact Helpers.seven_cell_contradiction G hTF hn_pos hH he11335 col u hu_col hb_le
    hC3_lo hC3_hi hCbig ha_lo ha_hi hsym hobj_lt
    hExtra.1 hExtra.2
    Helpers.prove_subtree
