import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H1_R1_H2_R1_H2_Proof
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
  baseFacets ++ [⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨500, -1000, -1000, 0, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩, ⟨-500, 0, 1000, 1000, 0, 1000, 0⟩]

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
       (0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1))
    (hExcl_int : let N : ℤ := Fintype.card V
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
       True)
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
      True →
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
    rcases hIncl with ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hhp_iff]; dsimp only; linarith only [hi0]
      · rw [hhp_iff]; dsimp only; linarith only [hi1]
      · rw [hhp_iff]; dsimp only; linarith only [hi2]
      · rw [hhp_iff]; dsimp only; linarith only [hi3]
      · rw [hhp_iff]; dsimp only; linarith only [hi4]
      · rw [hhp_iff]; dsimp only; linarith only [hi5]
  have hExcl_z : True := by
    trivial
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (12 leaves) and Proof of `OMA.solution` -/

private def G_24 : List V7 := initFacets
private def G_67 : List V7 := G_24 ++ [⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_68 : List V7 := G_24 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_69 : List V7 := G_67 ++ [⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_70 : List V7 := G_67 ++ [negV7 ⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_71 : List V7 := G_69 ++ [⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_72 : List V7 := G_69 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_73 : List V7 := G_72 ++ [⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_74 : List V7 := G_72 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_75 : List V7 := G_74 ++ [⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_76 : List V7 := G_74 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_77 : List V7 := G_76 ++ [⟨-500, 1000, 1000, 0, 0, 0, 1000⟩]
private def G_78 : List V7 := G_76 ++ [negV7 ⟨-500, 1000, 1000, 0, 0, 0, 1000⟩]
private def G_79 : List V7 := G_78 ++ [⟨1195, -1000, 1000, -1000, -2000, -3000, -1000⟩]
private def G_80 : List V7 := G_78 ++ [negV7 ⟨1195, -1000, 1000, -1000, -2000, -3000, -1000⟩]
private def G_81 : List V7 := G_79 ++ [⟨1740, -2000, 0, 0, -4000, -4000, -3000⟩]
private def G_82 : List V7 := G_79 ++ [negV7 ⟨1740, -2000, 0, 0, -4000, -4000, -3000⟩]
private def G_83 : List V7 := G_70 ++ [⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_84 : List V7 := G_70 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_85 : List V7 := G_68 ++ [⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩]
private def G_86 : List V7 := G_68 ++ [negV7 ⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩]
private def G_87 : List V7 := G_86 ++ [⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_88 : List V7 := G_86 ++ [negV7 ⟨500, -1000, 0, -1000, 0, 0, 0⟩]

private def L_32 : List Nat := [1000000,0,0,0,0,19,768001,5,68288,128008,64016,192027,192033,384018,3,32704,64008,64017,384036,3,32704,64008,64021,768073,5,10688,256009,64016,192027,192033,384108,3,3904,128009,64021,384090,3,3904,128009,64017,134,3,89,91,95,128009,5,6976,32007,32022,32024,64033,64010,3,6976,32022,32032,512012,7,41664,64007,64021,64022,64025,192031,192033,64050,3,2496,32008,32032,64033,7,448,24007,8016,24023,8024,24027,8033,131,1,91,142,1,95,384100,5,3904,128009,64021,192025,192027,233,2,88,97,384026,4,3904,192007,128009,64017,242,3,89,91,96,768020,7,20416,192007,64008,64017,384022,576025,192033,21,7351476681,1363481051,17418994143,7821427296,5027885857,8396203030,2257658904,576726112,6427690200,6689744225,39309862297,35722679707,19698304415,13520025113,6801106459,6588626465,9320191585,12571309787,24423487200,12458170336,13718394849,0,42,24577152,3,3904,128009,64021,5,1138472659,532517909,375544735,925459872,1206687841,24576065,3,3904,128009,64021,7,218068167,173638288,222391057,635718230,1090225497,134430687,392163617,49154305,5,10688,256009,64016,192027,192033,4,258241688,262263001,180371035,1208949217,24576066,3,3904,128009,64017,7,98910407,95084936,965390096,1323515985,349786390,482538267,114767009,49153154,5,10688,256009,64016,192027,192033,7,1172474695,794920457,78472337,573748056,1392516889,1424298715,726269665,24577155,3,32704,64008,64021,7,362041224,20839504,37630419,69672725,640760406,264644441,423292443,49153156,5,68288,128008,64016,192027,192033,1,512557089,49154309,5,68288,128008,64016,192027,192033,1,129882011,24576069,3,32704,64008,64021,7,208184327,154945800,777172304,575363665,634598103,275508827,329433313,24576068,3,32704,64008,64017,7,98857024,630588296,93797200,66493845,289690199,202840344,277522529,24578307,3,32704,64008,64017,3,91791567,602073427,532344095,8199174,5,6976,32007,32022,32024,64033,7,65474368,190073095,188326920,13271248,85535062,58248920,49347227,8327,1,89,7,44938496,464222216,161554828,110150928,482789782,588150361,466830433,8264,1,89,1,340096608,24578311,5,3904,128009,64017,192025,192027,2,87008984,127954145,4096261,7,448,24007,8016,24023,8024,24027,8033,1,34776545,8323,2,71,89,2,220443680,408732833,8265,3,89,91,96,1,287600352,8455,3,89,91,96,7,617692872,466562384,263789649,588795929,669500635,654916255,308756833,4096259,3,2496,32008,32032,5,28868241,435077977,599714587,531739232,802264289,49152266,5,10688,256009,64016,192027,192033,4,67967497,101216401,45899161,246270363,24576267,3,3904,128009,64017,4,9918983,27444616,307602139,636118497,8716,1,89,7,530322376,730027088,504206033,175246423,280028891,76323808,884155297,1638477,2,2752,12823,4,366285769,77448657,245320025,153504411,49159181,5,68288,128008,64016,192027,192033,7,96281984,128037001,400035788,18795025,76566424,354777817,42291808,9229,4,88,89,91,97,6,335287112,22130768,266927638,193723416,64263963,160821409,10253,3,89,91,97,7,393254472,188796240,18615569,368679702,137434265,163476187,51155937,4096132,3,2496,32008,32033,4,87650647,87086744,645815387,189461409,8448,1,96,7,660114569,228428236,741108432,927192273,125322776,892156057,267308635,4096268,6,5184,8007,8021,8023,24032,24033,3,487703311,554688155,335319969,32775180,7,41664,64007,64021,64022,64025,192031,192033,3,295711951,310341083,221491425,24577036,3,3904,128009,64021,7,1695628,2064524175,2747967504,2099641937,113331096,153088473,121821857,12812,2,71,89,4,212674888,334363535,22283033,33377307,9220,1,91,5,21773328,80123475,46233750,158440665,561823195,9222,2,88,97,7,17644032,48726025,31666769,68369624,50668121,367909275,381369697,15367,3,89,91,95,6,98332751,104694870,529602265,91749147,134668895,103180193,24577159,5,3904,128009,64021,192025,192027,4,42374479,236798035,141175446,84556513,8193166,5,6976,32007,32022,32024,64033,4,63443091,35914773,41043999,82877600,9231,3,89,91,95,7,141905544,307841743,3416593,371001879,75829145,638414299,406310177,8464,4,88,89,91,97,2,15459163,17746145,8192273,5,6976,32007,32022,32024,64033,2,85954841,122530976,8338,2,88,97,4,3252947,31540511,235467488,113544737,4,95990732908065,1422736414305,309457420293857,375717750216801,0,9,1179361825,14413423579,7983740256,6168536545,11349693985,34071996123,7383262945,7240136736,24247457825,0,9,397734817,19724473440,7228753302,17847854616,2047465439,1589188576,24310753249,111675424,26411288609,0,18,2212429856,5384188448,26329387593,18017702488,24237851233,76778746523,3664749600,2043786321,15671567457,3666670944,5040616928,3733075480,26675541537,22646261337,15175333467,30168921696,42327565921,9436923871,0,15,13402620489,207344223,14952579681,1353315361,8695649621,5398177120,17338783073,13755925915,134133272,3546945056,7347472351,49079035872,5606156257,21546506272,22077130785,0,16,2444636705,22745539145,33752597472,522429536,10548909153,1428645080,6457193816,10922145174,283604449,14171133464,6996919839,26643957281,7842420321,13797918432,5460555743,16316778464,0,18,2282357208,16789586401,43919843848,31901946387,8476378145,48802485464,44810446043,78481368289,7230563734,20281734552,31905080736,8154060257,11905844760,20087539227,5122229793,79525762785,9152137183,2892904416,0,9,14741185121,5781345313,306943329,646227352,8387773857,1067402975,19765303009,5634988000,995813408,0,17,4301066825,1235534431,3359589409,11908752595,2749412568,852596053,2267239768,5594846561,37406950811,22812775840,6440863256,10597594713,1712645728,40730052320,7623477215,7418841057,40461371425,0,14,5122789857,783798857,19042386912,8186950689,18156340448,5035414872,15293441377,66901398,3076318624,8273421913,5889660635,15327311840,25482749921,15314200609,0,15,481685537,12816486867,26256052705,10208330259,23799337761,8244458464,305165408,571950177,7132542168,27271685339,17804154262,14936876641,20967057120,22715631329,12545386464,0,13,10752992033,2394244177,6572913755,458499296,16425424288,597014040,9201542745,6223943259,23748937435,3220346592,7079974879,28528179169,18321975329,0,12,305811489,1959571936,4997104673,1476240792,3917575584,4169582112,19442816545,25214228187,12052526816,555550687,20203079649,5618038816,0,18,1073369558,13874242017,15652397601,19555652385,12434338779,16650970080,29330912467,5966689496,14205515105,13495801238,8406943128,4535739803,1759741344,1205171736,21739808353,4611327712,32566519777,724477984,0,20,437862427,38044422683,3284099657,14549488224,887358235,4892820384,36358030287,15483990,17544438873,21933601883,8884593761,5277103643,20640470560,4587116121,3288573531,32659543775,8382769119,42605369312,42137737185,41063331873,0,20,1394978849,11135263305,2526450271,25947382368,18202088225,17793516495,12175070171,3151213664,255743073,21137769688,11410138520,12130977179,543884824,14262064729,18060429024,8506808033,10026706911,7908890592,18935318497,1755658273,0]
private theorem ok_32 : checkLeafNats false 21618 G_71 L_32 = true := by decide +kernel
private def L_33 : List Nat := [1000000,0,0,0,3,30870409620926246354051,97510656531133892707514,39070599849787803696194,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,134,3,93,95,97,384009,6,15936,32013,32020,96022,96030,96034,64010,3,6976,32022,32032,30732,6,1856,2569,2576,7709,15391,7714,64033,3,2496,32008,32030,131,1,91,142,1,95,896044,7,41664,64021,64022,192030,128031,64033,256034,233,1,94,768020,7,20416,64008,64017,384022,384025,192029,192034,166,1,97,242,3,89,91,96,25712,2,2752,12823,209,1,93,244,1,89,19,613195798,123626014,17041609430,12491346850,14417249247,3142177760,1998054486,13370057942,13563282654,196154722,5256263063,1947932057,348140961,4781606498,2455389920,2581165793,6154315746,4901242977,5742999650,1,58360192,50,24577152,3,3904,128009,64021,6,286622665,175116042,182348885,674232281,38209824,246459682,24578304,3,3904,128009,64017,5,267116561,111317465,511833691,479733661,462069023,24576065,3,3904,128009,64021,4,19729998,528470553,400575711,535094114,24578305,3,3904,128009,64013,5,315402187,504754127,112588379,783959709,296041566,24576066,3,3904,128009,64017,7,159537480,158581133,576416849,430177045,60775449,165415966,91805346,24577154,3,3904,128009,64013,3,432232669,459910686,116179170,24577155,3,32704,64008,64021,7,7709504,409923208,89889869,41946577,91433047,124190105,88842779,24577156,3,32704,64008,64013,5,373626955,20201804,224371543,85957403,146584989,24578309,3,32704,64008,64013,6,107202312,41512651,106250647,25427102,6270176,44285218,24576069,3,32704,64008,64021,7,189364424,416051277,456282192,575086097,301943065,30965531,132690144,24576068,3,32704,64008,64017,7,360827596,615603533,128994004,132540567,46507801,343570209,37418018,24578307,3,32704,64008,64017,6,286572047,182290835,170364566,320635865,5528415,135986786,98304070,7,93248,256009,64020,384023,192030,192032,384034,1,32274274,24583174,6,15936,32013,32020,96022,96030,96034,3,25838163,53409557,220671394,8327,1,89,7,120144200,353008460,530048976,529802132,260955481,271828383,203362593,8264,1,89,2,126182921,57004057,24578311,5,3904,128009,64017,192025,192027,1,85912217,4096261,3,2496,32008,32030,6,32301011,1314965,157242713,195800862,22655456,191916513,8192131,4,2496,32008,32025,32034,1,629760,8265,3,89,91,96,2,57500681,88274269,8455,3,89,91,96,7,811114509,703256145,763388373,37734489,259513439,114172385,57556450,4096259,3,2496,32008,32032,4,94762513,199010459,22286493,239299041,24576266,3,3904,128009,64017,5,726345931,2527312,135235603,8034710,199100315,8715,1,89,6,3440137,27074385,47398873,42490973,199512735,17357986,1638476,2,2752,12823,6,321698511,70664211,18982038,201586393,11999007,109717857,24583180,3,32704,64008,64013,7,274312905,575374476,366174800,297216596,393087197,17097887,293282337,9228,3,93,94,97,6,42762709,77127390,22743199,100136096,209136353,167937058,8333,1,93,4,81402321,32082397,33594912,260896738,10252,1,93,6,112813001,128848146,55080278,39286750,19692000,193119202,24576132,6,2496,96008,32013,32020,96029,96034,4,3877440,53703625,19102804,343108123,8448,1,96,7,648782089,1277475980,887558349,134823957,592430745,32891291,172800606,98304267,7,93248,256009,64020,384023,192030,192032,384034,4,9918600,395077579,641755023,71564066,24577035,3,3904,128009,64021,7,306979840,159731916,139205012,594458711,1677309595,397517085,791200226,8196619,4,2496,32008,32025,32034,3,761655499,764369359,468586333,9220,1,91,5,338145672,2503313,265270423,88496477,18383009,9222,1,94,6,259718345,247712013,151556754,119583254,93186014,24854818,15367,3,93,95,97,3,78846933,60831577,11626274,9230,3,93,95,97,6,37751176,28426063,79690134,30237145,58865757,82799202,8335,1,94,6,90389579,146621014,45303003,211356958,4965792,24822818,24577040,3,3904,128009,64013,7,154962048,481271375,37149077,695302361,1162139419,71413791,704282082,9219,1,97,6,34559881,103160529,416612502,58588382,174145505,91705314,8720,1,93,1,57488665,24576270,3,32704,64008,64017,5,88970249,4739917,106022158,163816534,68798302,24576273,6,15936,32013,32020,96022,96030,96034,3,82411353,220326111,115703010,24580624,6,2496,96008,32013,32020,96029,96034,5,171028751,156577363,93178335,82512225,218713186,8449,1,94,7,320061129,39279372,212731152,229362644,84407897,176147487,188399074,8274,1,95,3,160104329,167992846,14173654,15360,1,95,3,2475593,260198734,247863522,8723,1,97,1,159496610,24576148,6,15936,32013,32020,96022,96030,96034,3,115561481,149592733,378014690,0,0,8,9056445001,7480222297,5234349397,1345533282,8446047833,13970015840,9796974495,12542957474,2,168361664,255420033,7,15156929120,931959889,2308605021,7710831712,818665056,8697898848,6844848162,1,785746945,13,7737008713,13294195682,562257,515851605,6186304918,6426449314,1118090978,7313037152,3536824222,4192614367,2108065826,1753024610,4692732066,3,111512640,262443329,33486722,13,5923005001,879940181,16493761120,314016354,1836696226,771331423,3876218210,2120328793,6271542880,100779935,166721503,3912546274,12684126242,2,70945792,535958465,10,13107163744,1699492770,4836967505,3720914009,10198819936,1061631129,265606425,1382978969,130520672,1594234466,1,163053312,9,3597546078,1558610528,3368817629,19172275170,6772237721,6101906848,3099662176,3706529694,2743503010,2,235456128,423195585,5,6668981218,1208562777,11649279902,269875234,7760271458,2,452037825,299485890,12,11597271625,4136895071,11783012960,2418156437,669410385,2531206434,19286902174,12169414233,1059059552,11688916834,4972771234,1198237858,2,26937281,76194114,9,147444309,7795987033,13860438622,53196121,7353661022,3386816095,7361001374,3536928,950114338,2,74244096,380309249,12,2299744864,1566421664,356168405,31131316962,315974626,458634336,2065904854,7628592478,7093888406,16406275486,1982240800,4399519906,2,6873280,385196802,14,22316184137,2213622361,20069675983,1434580,2853123417,6037824866,16397973081,8937375326,13039056482,368920415,7168022369,3669358498,10217527330,2849314978,2,50013568,205605697,5,566850121,1764427168,11209438626,780003165,14285035422,2,214111552,113504321,14,412717641,4144656985,20274725599,926270237,4707984223,18545849295,21462340834,8128488798,5000586646,3793073569,6097745497,6498813538,2851383136,3521841314,1,469954176,14,10049135112,21216907791,19970118166,32342467279,11857404630,26486387663,11289228514,2288301341,6757209495,4578178459,214713758,4424574562,5420103648,19900930146,3,322025344,314374017,200861314,17,8260690466,2700079701,1674859102,5052252898,29738157007,3547247842,192533845,234276185,1217901918,22540658265,20264539744,19114018402,3515561824,17655408543,11270944672,4805007392,2915780770,1,131050368]
private theorem ok_33 : checkLeafNats false 21618 G_73 L_33 = true := by decide +kernel
private def L_34 : List Nat := [1000000,0,0,0,0,19,768001,5,68288,128008,64016,192034,192035,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384108,3,3904,128009,64021,384090,3,3904,128009,64017,768073,5,10688,256009,64016,192034,192035,96006,6,1664,8008,16012,48022,24025,24034,320044,7,11712,64021,32030,64031,32032,32033,96035,128009,4,6976,32022,32030,32035,30732,6,1856,2569,2576,7705,15391,7715,64050,3,2496,32008,32032,64033,3,2496,32008,32030,131,3,97,98,99,142,1,95,233,1,94,768020,6,20416,64008,64017,384022,576025,192035,166,1,97,1152114,7,19264,64008,64017,384023,192032,192033,192034,384052,6,2496,96008,32012,32021,96025,96035,21,12427883030,12065567327,14390116963,17138131854,3555099545,5348275107,10600854486,3368281056,22296536278,5939700958,3529282915,5039556000,5657335390,2430678623,5769270882,1210030047,11198085090,12423321571,280324131,14640879778,22428584099,0,45,24577152,3,3904,128009,64021,6,450531081,414539338,533287701,559994905,8557664,579629731,24578304,3,3904,128009,64017,3,287572305,647515234,400465763,24576065,3,3904,128009,64021,7,67630345,197816272,219961489,132747093,290995801,274585887,272476835,49154305,5,10688,256009,64016,192034,192035,5,358693647,12789841,471977753,440994786,735466275,24576066,3,3904,128009,64017,7,162454472,1031346128,1237989905,91671317,116092758,79652953,51217314,49153154,5,10688,256009,64016,192034,192035,7,46432016,27852881,562345497,757661598,176191647,259229666,700428067,49153155,5,68288,128008,64016,192034,192035,3,34374408,272787554,348559715,49154308,5,68288,128008,64016,192034,192035,1,78878115,24576068,3,32704,64008,64021,7,129108224,87545096,45368080,205658135,9082905,331359010,344933987,24576067,3,32704,64008,64017,7,125514440,707716240,747937169,172725209,185024094,325920290,368048291,24578309,3,32704,64008,64017,4,142101013,195439455,7919584,205182499,24576070,6,22592,64009,32021,96023,96032,96035,1,134924111,8199174,4,6976,32022,32030,32035,2,487914707,196719395,1228871,5,1088,1609,3217,4825,4834,1,165308179,8328,1,89,7,199897480,903831312,920133073,211098905,135929951,305962402,175875363,4096260,3,2496,32008,32030,4,37439189,93848222,31016799,26066080,24576133,6,2496,96008,32012,32021,96025,96035,7,77157824,545574920,29333136,84456277,68441822,48758239,264826786,73728073,7,19264,64008,64017,384023,192032,192033,192034,3,55373145,51651490,47976675,73728264,7,19264,64008,64017,384023,192032,192033,192034,7,24644873,55053516,816070992,839064721,273363094,113295649,89091106,4096261,3,2496,32008,32032,7,77396040,103160144,205276497,143720217,120694495,179751458,113161315,49152266,5,10688,256009,64016,192034,192035,2,126197024,80275682,24576267,3,3904,128009,64017,6,177774608,21529299,170567382,24973214,275985442,395383907,8716,1,89,5,86279496,118376655,85419350,592691161,47670178,1638477,2,2752,12823,7,1856521,164493264,295788433,178811733,57404759,98986841,145691938,49159181,5,68288,128008,64016,192034,192035,7,74407872,13708232,409864396,190602576,30103958,51507865,151619682,12289037,6,3392,32008,16016,48023,48030,48034,3,269159705,78797726,346570019,8327,3,89,98,99,3,108003599,67051360,50195619,10253,3,89,98,99,6,69724495,163478103,34642521,15359648,225817506,277918179,8192131,5,2496,32008,32025,32034,64035,1,146888467,8448,1,96,7,212141513,323044748,874121680,917827025,764125017,306824094,7336354,24576268,6,22592,64009,32021,96023,96032,96035,2,146157256,367050447,24577036,3,3904,128009,64021,7,1147990344,1469650192,1596614033,187706009,249117854,367185058,309514467,24580620,6,2496,96008,32012,32021,96025,96035,6,316291080,667738127,166446807,55529177,576757346,441331939,9219,3,97,98,99,7,51089024,534233672,271698895,637147225,376769438,316213218,197793059,9222,1,94,7,190662473,360149390,122632529,119120473,216364190,773524770,312021795,1229960,5,1088,1609,3221,4825,4834,1,30240927,6145038,6,1664,8008,16012,48022,24025,24034,3,265823001,129153503,151140131,8335,1,94,5,12593033,102729881,2503007,73236386,493542371,49153040,5,10688,256009,64016,192034,192035,7,191233408,1909533007,427827792,484756761,482653407,6027937,377575010,9221,1,97,7,688121160,79230160,40365457,272442454,107926302,163250338,39983011,24576270,3,32704,64008,64017,2,65926165,18460062,8192273,4,6976,32022,32030,32035,4,10452559,125849235,291805209,110559715,8196624,5,2496,32008,32025,32034,64035,3,31961932,256345615,194534995,8449,1,94,7,157742409,332467152,241639377,16302558,207418079,81266786,264441891,8722,1,98,4,88332759,180826969,696531746,602524131,2,18095424870563,161473428826339,0,12,16679682633,10683748960,24633525218,8197477347,1640760419,2309899614,19833468512,155625440,286619683,32586111138,45348571299,5766633699,0,10,4805644960,1381012561,648283225,10293535840,20002694752,12311623651,7980963872,2913347619,7062591650,10069059747,0,10,9549546082,136421987,8326636195,2555642969,19470919257,15925421664,5232133730,12839966307,14647138206,9235482591,0,10,14962012745,2887979616,1865672099,1956283993,7433877406,187266979,1861953503,4859533280,23057402018,32690571427,0,17,2356769361,10326331993,3126678112,1307747107,3524215889,3464778847,13961426016,10741191778,7310046307,1863566937,4812146272,15254595170,33140549219,1289209823,12719335395,3017852960,5902448739,0,18,2334618131,9963549219,287433311,8729146274,2377020367,14462645209,2816799779,11561157843,5788358048,21905360482,25646532195,11379083166,3098109919,5975357408,1384155107,6233495714,17348425891,8359999715,0,9,7794324067,4197418195,757561246,38991976355,3304925152,16819939299,6826829986,45793151139,3803777251,0,17,737849379,2184327715,6975459935,3665822499,14793204697,912815134,424064096,48712496339,5402174681,16182064482,9160512867,4815730083,1126565337,32409372249,15531173472,15515731555,5787830242,0,14,4592267849,5960790617,3565363806,1691505250,11914240611,6772446243,4624668067,12799784537,3417609826,5411936158,7799109600,9628153827,9262938274,24540731555,0,17,1980293727,11046646745,794190883,63614100691,9149633758,3196777824,16406709602,14857815395,5877839449,4399789666,1374595039,14062987232,26198738914,26006796259,1242781728,6851373155,2400618659,0,19,10462585379,2784600649,447267424,1042039394,25827357647,2568631257,169542691,26248594649,9977562585,16906192355,3610756704,3954579358,58607520,738224035,1383839714,494811168,7988906018,36339095714,30760376483,0,7,22061474377,10622731874,5057574814,25875576866,12908640291,14308927650,55668684963,0,16,5531628067,1147392607,1711125283,12713829327,7119930338,19316798681,37105767651,2510005589,11816232286,10831079001,11995977315,4029581215,369067999,3277113312,6922266659,1744226467,0,16,47493030408,14338195983,2386301539,542393123,17131107279,26043204578,3341038691,12854326483,3107951840,5333915040,2105636448,845162083,7794603999,597424096,34950625442,39730088099,0,17,5608116771,9322013278,10070495842,10830791459,2778215520,8514438355,5807416661,6631486819,17405523545,14124398176,5234329187,3077703582,10142136223,11572426719,4362713122,21097437346,26436118691,0]
private theorem ok_34 : checkLeafNats false 21618 G_75 L_34 = true := by decide +kernel
private def L_35 : List Nat := [100000,0,0,0,0,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,576108,7,11712,64021,160030,64031,32032,64035,128036,1408090,7,28224,64017,256018,128031,384032,128034,256036,128073,7,2368,12813,12818,38430,12831,12834,25636,1152006,6,35392,256008,64017,384022,384035,192036,448044,7,11712,160007,64021,96030,64031,32032,64036,2688009,7,63168,960007,320013,128020,768030,384031,384036,64010,3,6976,32022,32032,64050,3,2496,32008,32032,64033,3,2496,32008,32030,131,2,71,98,142,1,95,233,1,94,64020,3,2496,32008,32036,166,2,71,99,307314,7,6848,51208,12817,76823,76832,38434,38435,180,2,71,89,145,2,71,93,244,1,89,19,867885526,3416546,485671395,386507236,20317005,43139934,1137673184,902263778,296862943,281089251,82588948,271668510,582612375,42141086,528389536,355308964,235149154,791029668,671660324,0,48,36865152,7,11712,64021,160030,64031,32032,64035,128036,3,29471943,40520151,36428324,90114304,7,28224,64017,256018,128031,384032,128034,256036,6,34827343,32277085,34767136,18545506,5019363,37470884,36864065,7,11712,64021,160030,64031,32032,64035,128036,7,24152903,20831500,8707792,21117013,3702559,16506784,29288804,8194305,7,2368,12813,12818,38430,12831,12834,25636,5,18586439,39672139,99383389,29020190,34281568,90112066,7,28224,64017,256018,128031,384032,128034,256036,6,41892743,54181836,26806032,33344340,4724951,27896099,8193154,7,2368,12813,12818,38430,12831,12834,25636,6,13896711,2650260,11419037,37019870,1125216,14479524,24577155,3,32704,64008,64013,2,3263307,21673565,24578308,3,32704,64008,64013,4,15805255,26943115,8199830,3791518,24576068,3,32704,64008,64021,7,29175431,4385420,42786896,54785812,43588567,22540825,18711395,24576067,3,32704,64008,64017,7,69313096,10133133,30239760,25935188,3477463,32573792,14793955,24578309,3,32704,64008,64017,6,1992263,58554579,13610453,3474134,26084831,24512100,3276870,6,2752,12807,12823,12830,12832,12836,1,13220943,172039174,7,63168,960007,320013,128020,768030,384031,384036,4,18079879,6220702,13154272,15495332,81920071,7,78656,192017,128023,128029,192034,192035,128036,4,7994063,3312531,1757337,2593699,8328,1,89,7,8644928,50282056,12847372,13128532,18919318,21348770,24935332,8265,1,89,1,7620900,81922312,7,78656,192017,128023,128029,192034,192035,128036,3,13651861,3125919,14836580,4096260,3,2496,32008,32030,4,29645704,13971808,12448802,6686243,8325,2,71,89,6,33685512,8182419,11203287,4355678,14130144,3497955,19661064,7,6848,51208,12817,76823,76832,38434,38435,7,26970056,70319117,65390993,44703957,36753110,32401246,25901155,4096261,3,2496,32008,32032,7,76541960,8105679,16191313,12973972,3598550,20450018,18903076,8192266,7,2368,12813,12818,38430,12831,12834,25636,5,23682959,8932753,2063074,11578851,1692900,90112267,7,28224,64017,256018,128031,384032,128034,256036,4,5248711,115465099,71062223,37289430,8716,1,89,5,33179848,28236943,12808278,28085923,9308836,1638477,2,2752,12823,4,7444889,16907168,10766307,19354532,24583181,3,32704,64008,64013,7,88491852,55587728,34931476,22673367,25812190,28122722,29215332,12289037,6,3392,32008,16016,48023,48030,48034,7,30274695,12738252,1929748,4193621,12724830,594591,12850724,8327,1,93,6,15793927,312456,30162447,4153239,4544793,9790621,10253,1,93,6,14000647,5771668,13519382,17703838,3738336,1552420,8323,2,71,93,2,5137544,44669071,8448,1,96,7,15181888,24980876,35891221,21340637,81486304,40954210,71181028,3277068,6,2752,12807,12823,12830,12832,12836,3,1649096,52713099,82296271,36865036,7,11712,64021,160030,64031,32032,64035,128036,6,55994887,154365260,157157584,143714452,57627037,33468126,12812,2,71,89,4,33357515,27379279,32666141,10135266,9219,2,71,98,6,4147527,11155147,50299727,45535447,22156893,16869150,9222,1,94,5,12629138,689940,23200278,29363806,8660194,20481160,6,20032,32016,32023,32025,96035,32036,3,6705749,3236192,6583332,73729038,6,35392,256008,64017,384022,384035,192036,6,2118215,23360911,4462423,4618393,48797,11354660,8335,1,94,3,17558151,46589259,10232982,8193040,7,2368,12813,12818,38430,12831,12834,25636,7,89989640,11427408,84593044,84425941,20233757,9173663,4503524,9221,2,71,99,7,53259655,113808,12834453,23952605,578142,23064415,11405155,24576270,3,32704,64008,64017,6,8713165,1850644,14058198,54014046,14124706,26076196,172032273,7,63168,960007,320013,128020,768030,384031,384036,3,35897043,11254688,19658852,12816,2,71,93,2,6269383,36699795,8449,1,94,7,5063815,11361932,34642893,8978517,14235423,10429344,11813092,8722,1,98,2,19115609,1097821,36864147,7,11712,64021,160030,64031,32032,64035,128036,4,57103059,18298969,45021534,57668516,172032148,7,63168,960007,320013,128020,768030,384031,384036,4,10436371,21177689,36786782,28331556,0,0,10,1464296399,1163109587,439465301,975074656,374564441,1400784804,564672547,912144420,1774999780,1239091492,0,7,975180768,510904292,3133159456,1661990947,3674568740,580724963,454891812,0,17,1218671392,626746336,2507941075,35857828,773141977,213055065,154097501,183457630,1948030878,1568864164,162932703,1575585760,337618976,561084451,296945828,172091619,416500004,0,11,464856405,1041631134,221595556,31336415,2109757408,1608853476,253569056,1333221412,154462372,196303076,253085988,0,9,29631456,210838624,258020708,109737826,3329685536,2037147683,4262590500,594610404,1513924900,0,16,1884361163,563896797,1595224779,1359590109,1139848403,649565598,1095796132,172189533,1379379102,727992226,214140835,2211960740,195270623,2987702240,999716896,1813666084,0,13,284214048,629588830,1182626771,1597809625,83592416,329704740,1072510366,962094500,2907617182,1108477860,590669792,335779876,201124132,0,16,111743524,1888556000,444662814,4930176414,1330349476,1135572439,1682896473,601741149,4038113182,1795090340,324036640,1001199651,273205284,972310692,190015715,83048676,0,10,321692708,1600869790,677496224,1419056548,5906421662,3582687140,38696994,1519695907,338086115,153880868,0,15,10371550,570511844,746590933,425558884,653333792,595666212,1661097366,3101066654,964670880,1872803236,3068454814,254101407,3122063268,551200800,496408868,0,15,2390037455,830453207,265418201,112977762,580507550,3456362404,87771108,2102626336,589576227,3334031396,903805090,48072868,275052771,1391065316,3024537892,0,5,590161310,638834084,12990301,1510291358,135125220,0,16,1320333779,477295065,17756883,300442835,1056159008,234194270,2205181334,965019038,801441183,1368700830,2732615583,2035427236,1419073508,1424750624,2859612196,1587480868,0,13,324022792,1505235471,2350253007,1476428761,29770717,3838936275,619529636,165181017,1138415453,3053410,144897950,947537956,170670244,0,17,682283808,177296337,2994783200,137946193,1007965397,21046613,1056449942,173975129,1817949792,1815303780,90519389,847714206,1055274916,370468899,1932503076,635259108,919107876,0]
private theorem ok_35 : checkLeafNats false 21618 G_77 L_35 = true := by decide +kernel
private def L_36 : List Nat := [1000000,0,0,0,4,92724445419951511094400,57879577449103329518755,1834819530829510132841,49659526516832848985624,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,768006,6,20416,64008,64017,384022,192025,192035,1536044,6,55104,32016,224021,96030,384031,96038,1024009,5,35776,192013,64030,256031,64038,10240010,7,1058624,704020,1216030,4608031,1984032,1024036,128038,76812,7,3392,6409,6416,6425,6429,38431,6437,5760050,7,268992,576008,640012,448017,768023,1536036,192038,1152033,7,57792,115208,64013,102416,153623,307236,38438,1152003,6,14144,128008,64020,192022,192034,192036,142,1,95,233,1,94,3072026,6,113088,320017,128020,768031,192032,192038,230438,7,832,25608,25612,12821,38422,38435,38436,2048114,7,60736,192017,640023,128032,64034,320035,256036,25712,2,2752,12823,209,1,93,20,11628249567,673038819,10374754847,7794192928,1283146274,1604346404,4276446174,4466119648,7162860514,6223680484,2623849558,5299389668,5957207449,3316442525,8677778851,1891669990,183425190,3733732,457390310,2108602660,1,269296448,46,24577152,3,3904,128009,64021,5,498079177,1169089817,476077407,48694757,90701478,24578304,3,3904,128009,64017,3,539640786,256957917,150967008,24576065,3,3904,128009,64021,4,195006025,469199893,231119135,48568230,24578305,3,3904,128009,64013,6,140099016,298513999,64060249,915583837,70364260,41180902,24576066,3,3904,128009,64017,7,338400840,661802892,317203280,509899220,64697945,88179551,3572262,24577154,3,3904,128009,64013,6,44558409,281249870,155933401,471629981,419245662,29303590,24577155,3,32704,64008,64013,6,97875277,276756,440042269,35277854,84736996,14518566,24578308,3,32704,64008,64013,3,81465933,115269462,24731814,24576068,3,32704,64008,64021,7,88312072,155187405,812289044,624561621,419910105,141407588,32956773,24576067,3,32704,64008,64017,7,523562568,402744845,322610577,219635541,265123097,228729824,2375714,24578309,3,32704,64008,64017,6,64977040,339122003,35267925,462914646,575741017,30811045,24576070,7,19776,96009,8012,8021,96023,24032,24038,1,44410063,65543174,5,35776,192013,64030,256031,64038,3,147322133,194486303,36158502,1228871,5,1088,1609,3217,4825,4834,4,36908299,96165398,48625117,118900130,8328,1,89,7,231657544,393480140,534631056,635652884,37165785,118056799,216482019,8265,1,89,2,27754197,77801113,73728260,7,57792,115208,64013,102416,153623,307236,38438,6,39478864,315662489,88623261,90923358,101647331,178845476,540805,6,840,76,1231,2643,1433,741,7,7033472,380404616,8952145,14960020,102875222,56901732,3172197,131072074,7,60736,192017,640023,128032,64034,320035,256036,2,17005777,19928992,131072264,7,60736,192017,640023,128032,64034,320035,256036,7,177889480,517222156,434002768,478954132,248026710,194022563,45564517,368640261,7,268992,576008,640012,448017,768023,1536036,192038,7,66203336,258410252,161786445,239171988,278367263,64673954,221897572,24576267,3,3904,128009,64013,3,19882837,65959134,122171235,24576268,3,3904,128009,64017,5,31764939,221259343,575016598,290706653,281861540,8717,1,89,5,31730385,75151065,88669085,186990431,161886179,1638478,2,2752,12823,6,122322700,13679247,23522323,135042393,44426595,15552420,24583182,3,32704,64008,64013,7,132873481,714501836,457638672,261985044,287126749,159278560,202679074,98305038,7,36672,64013,160016,480023,96030,288034,192036,7,30532297,5581584,60658132,178478421,211140310,15396061,54394085,8327,1,93,5,251902735,46258399,87115424,153856420,35527782,10254,1,93,6,323808526,1168597,133014105,98176991,69552165,30196262,8448,1,96,7,694355593,1018305996,499595792,222957524,212120535,336105821,66800546,24576269,7,19776,96009,8012,8021,96023,24032,24038,5,368573256,494687439,88397462,253810781,38479650,24577037,3,3904,128009,64021,7,623032904,1704478608,1537197969,451669268,252238041,324382628,70541541,545293,6,840,76,1231,2643,1433,741,4,566733775,74778708,177538269,110956772,73729027,6,14144,128008,64020,192022,192034,192036,7,240674312,233812108,50566672,105423828,79212759,212298916,31637094,9222,1,94,3,448161821,347633054,15397922,49153039,6,20416,64008,64017,384022,192025,192035,2,129345686,74254877,98304272,7,36672,64013,160016,480023,96030,288034,192036,1,174527375,24577041,3,3904,128009,64013,7,560780296,959977868,873886861,373122321,380369942,92944036,27259877,14746629,7,832,25608,25612,12821,38422,38435,38436,6,83149064,331490827,403741075,27016662,9112676,645222,24576271,3,32704,64008,64017,4,133510537,117542350,37803157,7997414,65536274,5,35776,192013,64030,256031,64038,3,42849621,8766174,9593638,11981329,7,41800,8907,5012,18262,57565,7525,6118,5,68187916,29823509,46651225,204190751,29551846,8449,1,94,7,133649933,454927694,419571410,53183390,512397023,40558116,83495718,8275,1,95,2,23752990,13399462,14746132,7,832,25608,25612,12821,38422,38435,38436,1,7920038,12288143,7,1984,16008,16017,96022,112025,16029,16037,2,87476489,14609493,0,0,4,23372657241,566175061,6248445273,9428825696,4,78949057,15292032,353714050,665369987,6,1099350624,907019358,13076985440,1103021920,13793409056,82954662,3,521643776,286756738,124709635,14,20135719497,9545032286,210965269,6692308179,8431273183,9149187417,1216652646,1654261151,253199961,1192916576,109598558,879069088,12376954847,568649766,3,114763649,160540736,2739715,2,3621782089,202794982,4,23507905,173457088,276739714,102414723,16,4166402633,5103739481,4065342046,9605874272,9758888606,2130298009,4564882783,951051622,7977088409,1159189926,3772982878,2115671650,11735390048,3096950688,8812918816,178120934,2,146455937,328614274,14,3933692900,253322214,2295678175,13487559908,24360166,797283669,5162358169,7774635424,446772646,4112402014,429397604,25502525278,465135846,810826022,3,40542273,287944000,378158019,10,51364445,25282864089,5633704927,3257795558,16989553875,1347765471,5512394340,2763982438,3187197924,1085896678,2,780998336,120574979,8,1325621833,2796999249,15647244896,2854344102,12045751904,6589863839,763472166,161024422,3,203178689,83603712,67498498,11,9868698201,4738978397,9440973406,1673769638,10966856601,835978342,1607988569,10971248222,1198949983,1754429030,2026457062,2,13671745,652029312,16,7251915424,636904405,2199499872,16714134756,2046342493,770037092,431916390,6261872217,7050225248,13050439583,1765033956,3898955750,2311866400,1082607654,131344678,225716646,1,84149633,11,10177696345,16722915933,2829275744,383169634,15749789017,1991210342,61293988,6652757855,16582383456,3650017312,10295718,4,366973761,146729600,28728514,235928003,6,656011849,7099150941,847828575,3692898142,5297543008,934102950,3,196348673,374017664,91039682,12,23423976159,14869484441,2921665510,5524198630,2572248413,1080337830,5395715673,9457964895,21020366688,189216742,364787942,104941860,3,515394817,164167106,46270083,15,3877872143,2729730582,27965850319,13843903446,30459311076,2209121254,11630531795,11245679844,992089318,6296868253,13744018852,1988888548,1891104742,666368230,1545754918,4,175428225,245576960,124532802,136649667,16,11187884617,10333381278,1742599398,1742103893,6616921433,348202342,18538251865,2151712358,18341988192,2205894559,1565587360,2579220387,1453152230,9254561824,37492770,44157350,1,4120642]
private theorem ok_36 : checkLeafNats false 21618 G_81 L_36 = true := by decide +kernel
private def L_37 : List Nat := [1000000,0,0,0,5,95895448019968081314960,145508808749106255598748,59947270110665832946803,1782405793740346781176,56633161215700110468196,20,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,9984006,7,386624,1088008,1152012,128017,2688022,192037,768038,87084,7,1984,12807,12821,15390,20511,5152,5157,4992009,7,136896,192007,64013,256020,1536022,1536030,384037,896010,7,90304,64007,64020,128030,384031,192032,64036,3072050,7,126784,64008,384012,256017,384023,1152036,192037,3072033,7,146752,64008,128013,256016,384023,1152036,192037,2880003,7,46656,192008,64013,256020,384022,672036,96038,142,1,95,233,1,94,6528026,7,146112,960007,320017,512020,1536031,1536032,384037,2880038,7,21696,192008,416012,224021,384022,672036,96038,4608114,7,151488,128012,320017,1536023,576032,768036,192038,25712,2,2752,12823,209,1,93,20,144822751,2099306976,5034869718,2896159711,9427399648,1260139494,1223582820,1750717653,6099014879,1445078425,2802824608,9937503838,4804560734,3078834085,4702210020,3299985381,6610995236,4605376804,1204623654,308549990,2,93055040,4040705,45,24577152,3,3904,128009,64021,5,367757001,16478410,255488341,623917529,152239525,24578304,3,3904,128009,64017,5,178487185,102043602,131723092,235261853,29381157,24576065,3,3904,128009,64021,6,183672649,328021333,66529886,282580767,45424608,105577509,24578305,3,3904,128009,64013,5,15686664,227942233,263571485,257853028,111243109,24576066,3,3904,128009,64017,7,49519816,712011148,497319056,653467348,109473373,62307236,3218406,24577154,3,3904,128009,64013,5,13625687,734066397,560024606,64199456,101146469,24577155,3,32704,64008,64013,6,157710667,276436,405416605,101865182,90755428,26465125,24578308,3,32704,64008,64013,5,311849803,19842000,40423126,131548061,4581862,24576068,3,32704,64008,64021,7,66863496,396551052,524419280,577785556,238028567,108909796,55913381,24576067,3,32704,64008,64017,7,63349184,329610056,79605005,45182548,407310999,48698596,20553829,24578309,3,32704,64008,64017,5,326089683,12823957,538526230,381045977,31227173,319495174,7,136896,192007,64013,256020,1536022,1536030,384037,3,161486869,61747103,28245029,196608071,7,194496,192009,448017,64020,576023,192029,192038,7,70144264,43734732,17795341,23582032,205723094,74042852,6155366,8328,1,89,7,175019072,123264840,15028621,57468628,131899414,37778020,33209894,8265,1,89,4,31584073,10095445,17428249,22087014,196608260,7,146752,64008,128013,256016,384023,1152036,192037,4,253885657,79297438,162069732,8094950,540805,6,840,76,1231,2643,1433,741,6,266073864,24961739,84037651,23923990,18261861,15445606,294912264,7,151488,128012,320017,1536023,576032,768036,192038,7,116923520,104817864,86107468,85898004,205522143,56617956,34941222,196608261,7,126784,64008,384012,256017,384023,1152036,192037,7,71045120,207858568,28973772,87477396,64171869,195656036,24276710,24576266,3,3904,128009,64013,5,13783705,162189213,36992734,311653088,11112230,24576267,3,3904,128009,64017,4,35125261,254070230,186777508,25190182,8716,1,89,4,41752975,137996883,165990745,47922214,1638477,2,2752,12823,7,60069320,116630284,15512405,27423447,259570585,114498724,34226598,24583181,3,32704,64008,64013,7,54598144,1072778634,148599568,236416468,351539929,82213663,47096357,58983437,7,26304,89613,51216,307223,115230,153636,38438,6,343173319,103138453,10955350,47988830,33391775,139769828,8327,1,93,3,7456903,163024672,6302693,10253,1,93,7,2722496,38488073,31411605,263051742,21223455,135883296,15632549,8448,1,96,7,99911232,566779721,397673164,184257749,238319831,250981273,6282214,36864268,7,27328,80009,16021,96023,48030,144032,48037,5,377692360,634680335,304886173,30299812,3590886,24577036,3,3904,128009,64021,7,269494656,514423304,22340365,342086292,150411863,104363940,11647398,545292,6,840,76,1231,2643,1433,741,4,123427019,531039375,173506397,77937892,184321027,7,46656,192008,64013,256020,384022,672036,96038,6,157101127,200418828,176788623,31919251,102018143,215564260,9222,1,94,5,203487049,24730258,278889501,514133214,3794854,638977038,7,386624,1088008,1152012,128017,2688022,192037,768038,4,1974094,77769366,24571550,18266853,58982671,7,26304,89613,51216,307223,115230,153636,38438,3,88277327,44079204,7614886,24577040,3,3904,128009,64013,7,996725064,1022668044,541623821,227666452,554424278,81383973,62052390,184321029,7,21696,192008,416012,224021,384022,672036,96038,6,2999176,47569231,242452819,84921878,82449893,45855654,24576270,3,32704,64008,64017,3,113383502,57854046,7613733,319488273,7,136896,192007,64013,256020,1536022,1536030,384037,1,43857312,545296,6,840,2635,1231,84,1437,741,4,10042252,265521375,11082016,22372197,8449,1,94,7,342507913,222664333,190327378,214935510,38670814,193074399,40816485,3253255,7,6100,343,2845,9246,928,6308,5606,3,56719243,372083869,9328614,8274,1,95,1,1590665,184320531,7,21696,192008,416012,224021,384022,672036,96038,1,145813342,638976142,7,113472,1344008,640012,256017,384022,2880037,1536038,1,176403977,0,0,9,17825579609,9388115289,12020258400,25134694,263407456,2273363871,121710502,2077460518,784591206,3,201095618,402410049,128072067,5,6809822304,9988712032,11600451424,7180765216,204343653,3,727853952,99885380,339533315,5,1524884825,13710653017,8092141150,6575069086,397486117,4,120964546,74143296,20511428,239698883,6,4843799129,603641173,639542617,10663536480,440072165,376531302,4,352118912,11582980,141548289,60028291,15,4098024029,1161519712,39375461,7241917536,24363185312,7862855065,12071200350,10976376415,1955464805,1354176349,15817131870,8228976480,651773861,1661835296,171546662,3,145025540,172105025,111092035,15,2606638031,1564808150,298882015,1466963155,22458631382,10741958041,4538537376,151586278,3318158948,708253286,5059241821,3547379550,4702066660,876914982,17975654,4,318671744,6778500,126593,342654467,12,5684666828,15269573075,5595636181,291664477,7722877534,9192415,5234426981,1776944484,737940889,3220354974,920897446,9227696100,2,914066240,332163203,12,4103643729,6062047833,6589698656,1247388761,4610704480,8690132569,3179890272,1329993318,4382910303,2240440352,1122097189,131934630,1,154995331,11,12822016605,6509589086,846423385,3712943710,619275878,11387086686,712857502,3039541152,5661886374,647149606,34330981,2,467958080,303007489,16,973427301,173953887,622212005,4746224606,4295955552,3362936095,6774150500,655386006,10427688537,3318834782,5491754592,15976687519,2360354725,5486565348,1644554278,323062117,2,33563268,7712771,10,26518921817,10757452382,20231264,453735769,5136881060,6858663519,258504293,12942952287,15579223904,16803387424,4,401984066,121978304,81217281,470390595,2,7395361369,9276467038,3,171039360,170210116,385329857,15,14708326863,3650650596,6913704671,4827214799,4402791396,6042096851,958010725,1850725977,15153419870,370431589,18454067039,16166561632,17899223012,2775033829,335505766,3,392481154,43923329,307930755,7,26973082596,9398367443,1858499814,13959783844,502601760,1181387045,69335398,3,67605700,222834497,116156739,15,3946570329,3787784797,5000016478,10525323872,2213209429,56300901,10320377433,3458025054,259769957,22657050464,6041171872,2120787878,18348046368,1179551782,119204197,2,33204097,41415811]
private theorem ok_37 : checkLeafNats false 21618 G_82 L_37 = true := by decide +kernel
private def L_38 : List Nat := [1000000,0,0,0,7,1815835575002981047409,71947021244908635725051,23281865157559131088065,73742643694645280818604,85341643709411242329228,59881373439560217130051,63059221424664392942602,19,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,2304006,7,91584,192008,128012,128017,1152022,768025,192037,384044,4,3904,192007,128009,64021,384009,4,3904,192007,128009,64013,768050,6,31296,192007,64012,64017,192023,192036,768033,6,31296,192007,64013,64016,192023,192036,3072003,7,60736,448008,128013,256020,384022,384036,192037,142,1,95,384026,4,3904,192007,128009,64017,148,4,71,89,93,95,3072038,7,40768,448008,384012,256021,384022,384036,192037,233,1,94,4416114,7,177216,160012,352017,1632023,96032,480036,288037,768012,7,10688,384007,256009,64016,192025,192029,384031,21,818749477,4923761095,1128440268,7733326303,782242272,2918203877,1771061853,83198612,515748576,4318761701,618496804,2079232805,5621388239,10675487712,2987746585,2542359839,645911845,2005226981,5445748318,2521843748,619895077,1,3538304,46,24577152,3,3904,128009,64021,5,286052231,492999177,219792981,914243801,34224223,24578304,3,3904,128009,64017,2,75745745,487829213,24576065,3,3904,128009,64021,5,390548103,362446793,156537365,102266969,189853215,24578305,3,3904,128009,64013,3,341607623,302455193,648005789,24576066,3,3904,128009,64017,7,139918208,125090248,218517005,356747025,29595863,27095908,51223269,24577154,3,3904,128009,64013,5,201948679,257289865,39256014,211934749,511524958,24577155,3,32704,64008,64013,6,168914699,14843033,278522461,49411294,69637284,51790053,24578308,3,32704,64008,64013,5,2930447,198149270,1205529,23777567,65839845,24576068,3,32704,64008,64021,7,85155264,104644295,37774792,250283533,62431953,315143959,151174873,24576067,3,32704,64008,64017,7,57961408,195893191,274219912,217274893,24304977,443266905,257853664,24578309,3,32704,64008,64017,6,211107207,84290638,119870485,252173590,48783961,224663711,8192070,4,1856,64007,64009,64023,2,136794823,48076879,24583174,4,3904,192007,128009,64013,4,332706887,33700554,62405983,49532512,393287,6,448,521,1041,1049,1053,549,7,1738048,388694919,161385931,21167373,42180049,147374806,106745445,8328,1,89,7,327805128,634464908,670047248,722727508,157654486,334882845,132903589,395528,6,448,521,1041,1049,1053,549,4,19625289,79094421,126124121,99544479,49152260,6,31296,192007,64013,64016,192023,192036,7,41163392,97364808,35425869,78492368,81277081,4963999,19851301,8325,2,71,89,6,82648391,79858248,196529611,332097689,98334109,118898148,282624264,7,177216,160012,352017,1632023,96032,480036,288037,7,93934656,24285319,404410571,136039697,60560661,56479583,52060772,49152261,6,31296,192007,64012,64017,192023,192036,7,58675648,470720904,20758604,173751764,24877526,253050009,162065957,24576265,3,3904,128009,64013,2,65752217,146637920,24576266,3,3904,128009,64017,5,314388359,57205711,62029140,58850390,118221925,8715,1,89,6,67426250,26188940,135439249,448036185,134948895,151867493,1638476,2,2752,12823,7,41720896,6691912,126591564,8352016,24478230,300330845,36210661,24583180,3,32704,64008,64013,7,51222912,21509831,37931657,118010572,269194197,12195869,126621279,282625036,7,147264,544013,352016,1632023,96030,480036,288037,4,405078471,64134741,114427353,137209824,8327,1,93,5,77217927,40922257,51831897,272647453,424994336,10252,1,93,6,380109447,356602889,35288025,236070045,203964766,57733408,8448,1,96,7,79924032,614859017,487567116,300928981,512495133,273455712,4080485,8192267,4,1856,64007,64009,64023,6,449224648,530841871,26102934,158730009,165085405,28931301,24577035,3,3904,128009,64021,7,261004992,456859271,132760460,167803284,344068637,252061086,138203300,12811,2,71,89,4,218190215,142129679,419142877,26121444,196609027,7,60736,448008,128013,256020,384022,384036,192037,6,349493255,47193612,61408209,300881817,61781920,188376932,9222,1,94,4,252806473,127405389,303474205,141558942,29492360,6,34752,38409,25616,25621,153625,38437,1,12660231,282624269,7,147264,544013,352016,1632023,96030,480036,288037,2,359839119,23063845,8334,1,94,3,186802377,16289357,138200989,24577039,3,3904,128009,64013,7,108234816,935737416,297477325,275239569,408597593,342077727,18463717,196609029,7,40768,448008,384012,256021,384022,384036,192037,6,173246471,88438347,50530320,43839379,216385558,241715097,24576272,3,32704,64008,64017,1,251275465,24576273,4,3904,192007,128009,64013,3,64651724,54053407,47757792,12815,2,71,93,3,216469,150122393,59636575,8449,1,94,6,127069319,320084425,84141773,11232078,149300054,202397470,73729031,5,27456,64013,64020,192029,192037,3,196121931,225493085,8247076,282624082,7,177216,160012,352017,1632023,96032,480036,288037,4,28251023,106707353,70880672,14660453,196615186,7,60736,448008,128013,256020,384022,384036,192037,2,163503197,12450789,0,0,6,3568845401,1171366493,162501725,1454114149,7413327456,2833786720,4,325058241,240393344,76954178,323559747,5,6719763552,5825336921,37497730656,1869756448,2131007525,5,740388804,21517829,135670209,309657664,716843202,5,4574835293,246198878,15046678112,1517328222,5562902430,5,66291460,99202629,155523137,240223682,357834051,5,477394521,17273575008,949986917,819882016,1022191653,4,167373124,114103617,161792704,306310595,11,8296903136,10452427353,813310557,11271684702,18783913566,18691544671,8204654429,1032619870,17932945248,664962917,957687710,4,119949764,428495488,382747458,193419267,11,3387433416,4602773988,2027123173,3302556371,36316398297,18896999385,1666491365,5007340773,8475710873,1753900453,3737429918,3,222402116,67909061,22671169,12,3864453580,10891596249,5008404959,18032632414,5001445989,24859190233,5078799961,500917853,2954680229,2408634340,764811237,404486176,2,286817156,536521282,11,7358395481,808313952,14929278553,5048125021,3356096101,342472544,1855772517,4511131550,118986661,5526525984,324462629,3,72941638,160225281,176951744,11,5321769561,24358527581,13974880862,17734398927,252912593,6513898464,7084336729,1073841758,1789032037,2345887584,4878649381,2,28072068,246913154,17,1200816591,2746794455,403026393,2267840992,2597138917,4703564639,4085449685,16379347936,2617337056,3204076893,2721961316,602817893,17034495581,18630813535,7373621151,2216744933,3233691685,2,254018501,247612288,13,11798467023,1491513829,1986728521,17438753373,1449689696,1263149861,1191769189,2145420637,3801122400,11789272927,8480659296,9558652960,1881540645,5,143389124,173124421,266783617,119052096,404072515,1,1326564965,5,107582980,109223493,98092673,146358784,217107330,11,6495867336,10132591077,16242651861,760021797,10295100367,81167589,644605277,7866377822,13429102431,4527798112,7544674207,2,397373381,225670336,12,16362717647,10478027219,9225720292,3091796453,221598821,166131037,11322218078,4013790820,55096933,9530349407,294057829,1828923424,4,20056068,124274053,237680769,204790656,13,539038281,35049562713,9645789789,12875850334,1558700640,1780020320,8635778649,221492830,5275907680,4333582176,331081637,9171699744,2146592805,1,293292096]
private theorem ok_38 : checkLeafNats false 21618 G_80 L_38 = true := by decide +kernel
private def L_39 : List Nat := [1000000,0,0,0,0,19,192001,6,18496,32008,32024,32027,32032,64033,384018,3,32704,64008,64017,384036,3,32704,64008,64021,48073,6,1024,16009,8024,8027,8032,16033,384108,3,3904,128009,64021,384090,3,3904,128009,64017,134,3,90,95,96,384044,4,3904,192007,128009,64021,128009,5,6976,32007,32022,32024,64033,1920012,7,169152,192007,64012,256021,768031,192032,768033,178,2,71,90,64033,4,2496,32008,32024,32033,131,1,91,142,1,95,133,1,96,128120,4,1856,64007,64009,64023,1152020,7,68928,192007,256012,64017,192025,576032,384033,384026,4,3904,192007,128009,64017,233,2,88,97,21,2758856726,1053581782,6682010079,7785914913,4054147672,8731415318,9284670232,15775478735,6066795608,9186067667,6208034016,876844374,1644934497,3508528543,14637561249,17774241307,5830276639,17515963936,4429563615,16050992865,13938526176,0,47,24577152,3,3904,128009,64021,5,208664330,272099221,256877656,97271519,507907361,24578304,3,3904,128009,64017,4,107008266,101928780,269551697,335418456,24576065,3,3904,128009,64021,6,73135872,488788359,541037973,303006105,455557664,235512161,3074305,6,1024,16009,8024,8027,8032,16033,4,105786711,219680794,570699227,216487648,24576066,3,3904,128009,64017,7,103887232,291506887,568280785,42834071,807345880,634121755,1028435425,3073154,6,1024,16009,8024,8027,8032,16033,7,9213824,54491463,515889045,10248022,484655833,807590491,1079454305,24577155,3,32704,64008,64021,7,66388032,172800391,149770193,160662035,191722587,32723103,290454368,12289156,6,18496,32008,32024,32027,32032,64033,2,91687515,271802209,12290309,6,18496,32008,32024,32027,32032,64033,3,9862867,235328408,278781024,24576069,3,32704,64008,64021,7,100332992,669925896,44808273,93029783,221559321,85485210,118111905,24576068,3,32704,64008,64017,6,135166784,441504712,16047253,273285207,200724056,43170656,24578307,3,32704,64008,64017,3,127966471,359735771,193822625,8192070,4,1856,64007,64009,64023,5,324334984,92844375,151919832,35974875,469654304,8199174,5,6976,32007,32022,32024,64033,7,56965760,109826695,82513676,11649745,396014552,333884319,417006753,24576071,5,3904,128009,64017,192025,192027,1,76700760,8193159,5,1856,64009,64023,64027,64032,2,51189208,12639521,8328,1,89,6,96175488,69951559,107000712,243101009,256880597,316388576,4096261,4,2496,32008,32024,32033,2,61871832,560942241,8323,2,71,89,2,315955736,214803297,8265,1,90,4,93601105,52433304,13261851,73733025,8456,1,90,6,107405824,131271559,115269708,26205393,131316631,175503456,8451,2,71,90,3,14666439,75690248,7556111,3072266,6,1024,16009,8024,8027,8032,16033,7,126939328,108845639,162093009,165848917,93411295,61219488,650922849,24576267,3,3904,128009,64017,4,132522513,181411800,34380959,534706529,8716,1,89,7,124668992,21186760,178326677,296643736,378938714,28669536,785432033,1638477,2,2752,12823,4,663205577,42425753,230775130,35909088,12295181,6,18496,32008,32024,32027,32032,64033,7,64163136,131854343,168333068,17012497,53924119,373692441,142619169,9229,4,88,89,91,97,7,18256192,197385224,135333329,469959446,193817496,57548379,238694497,8327,3,89,91,97,3,26248391,2874184,391608719,10253,3,89,91,97,7,200181319,68069843,104326421,296954392,93488543,281017056,121786849,16385166,5,21952,64007,128009,64023,64024,4,113653589,214008600,344087904,46846689,4096132,3,2496,32008,32033,4,37515601,132975322,323339483,153630561,8192268,4,1856,64007,64009,64023,5,70216007,629149967,71684568,420761627,1226928289,12812,2,71,89,3,21284168,764887887,66453848,24577036,3,3904,128009,64021,7,286804480,195012999,44400780,607132113,170400663,368456472,338922913,8463,1,91,3,184222040,187547744,87585441,9220,1,91,3,91778185,118672601,152964064,12814,2,71,90,2,1288920083,104986976,8192142,4,1856,64007,64009,64023,6,25027335,24059208,146558611,298422872,35636896,653909665,8718,1,90,7,103199488,337814025,174807761,448935319,339832792,84675483,223901921,8449,2,88,97,6,275883017,42426261,304628056,306039001,121024608,45171361,9222,2,88,97,3,100256728,116363163,81760673,8336,2,88,97,5,236263569,267397912,422141979,311212447,992733217,15368,3,90,95,96,4,56219082,146519948,19896607,217498913,8465,4,88,89,91,97,4,1492103,132312008,130192083,50913761,9234,3,90,95,96,7,12512768,176474633,46864149,144910105,95678047,258856224,149679329,24578062,3,3904,128009,64017,5,294312512,465469255,428153685,216796442,760445921,9,64034832417,5166728992097,13534905849249,104089796621848,1067970631194,34879996986912,327917463893537,41912796604385,241524163237985,0,8,13086843489,6778283349,24980858200,25333306721,3659429345,3397051928,7312369184,554903073,0,5,8950485656,7904609361,12669121624,15087563873,21741786593,0,16,12137792073,37319295576,52591841889,77491442327,5279990552,9400878165,3355088216,13621196248,39889724897,5502490137,12500112922,27682072161,13454358170,5483124385,14001240031,1667639264,0,13,4393250849,18501251657,58442936970,8106738328,2720822232,133444689,18896278625,9693652179,1377264981,4824495457,1504814488,1606002209,9970739167,0,14,8594813528,18399109729,58349671050,10574152655,1299498065,12114613336,10952475745,6552757589,8069518689,2291643931,7159797279,4245132832,9970739167,5837793249,0,16,4844843479,874144225,28734706184,89888187347,29229151200,2139224,18545161313,501839064,4966405339,21397824737,2260153752,6725219867,25173780000,7995848417,14815582175,76248729633,0,6,20018455137,3274020248,15424493080,19796055585,239830751,26182473825,0,15,2087629385,31091425889,7388463769,5744231765,22941144408,5882996057,2925430112,16720196961,22970348961,32444429855,6982190624,8075765337,15940339679,10132436960,1982732320,0,9,6327628248,7669572065,9698129302,9540998680,3762918943,15522899488,22871988193,6508070944,16416413729,0,15,3106693144,5374447649,3034460616,2527732184,767549971,10778993441,24556975055,19190895704,10126619745,18408121568,18169746776,24234055199,21802551263,32965605345,3940186145,0,14,429252632,14293955032,15662191256,4859360337,7561778520,4975252833,22244590998,6483228120,7835702938,23515494107,3057030879,4023670497,7208286177,20778940449,0,7,7014045080,6742398488,7672583711,4781770273,14602385121,17542232033,27321378849,0,16,3641585697,27300635105,7234896399,2826748440,20246831891,10761175841,1432638415,3670103128,69211849944,141694293,38439032161,9848481174,26799367711,11972859871,6655506401,14502938657,0,20,3352584219,1206526424,12605571547,17371689545,5247394385,27331424856,9364869727,9252360984,4756378395,576701521,8791274584,11151438938,6605583451,24723399777,9176352219,25691473435,1177892511,11554518689,10054358753,15379298337,0,17,5458485281,8369701345,10692670047,1217749784,7673352992,15624610776,20938949600,3983471827,71997404376,139234424032,30038730081,44052133275,17303119392,6704994011,10104645599,9519867873,78571972641,0]
private theorem ok_39 : checkLeafNats false 21618 G_83 L_39 = true := by decide +kernel
private def L_40 : List Nat := [1000000,0,0,14817,11,30650309700649794311192,128800932165533108433964,3862322649797231270943,1782656810381795996767,40335507120145955866084,61467522196664971758966,149373106155722243867722,113494638177712985506843,1791832188148882093517,80370111016428577459422,35076987847363651943460,20,768001,5,68288,128008,64020,192030,192032,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384108,3,3904,128009,64021,384090,3,3904,128009,64017,768073,5,10688,256009,64020,192030,192032,134,3,90,95,96,384044,4,3904,192007,128009,64021,768009,6,10688,384007,256009,64020,192030,192032,32012,6,1024,16007,16009,8025,8031,8032,178,2,71,90,64033,3,2496,32008,32030,131,1,91,142,1,95,133,1,96,148,4,71,89,93,95,384026,4,3904,192007,128009,64017,233,1,94,166,1,97,242,1,90,20,3714589129,4299473354,3310318033,3747627486,7540314591,1471803873,1782862429,14839374479,2736513696,15066481630,2546496479,10265687009,613557329,863110228,3153458269,2187519072,16373871767,7970907543,8912242142,2106259360,3,21054208,312065,88916098,49,24577152,3,3904,128009,64021,3,108717461,46848729,417498142,24578304,3,3904,128009,64017,5,101500169,312260497,285327191,5483290,677398366,24576065,3,3904,128009,64021,6,1181118983,1102866889,234635861,1057139673,242776798,724364512,49154305,5,10688,256009,64020,192030,192032,6,702477191,364846153,104664727,253818969,736128477,152945374,24576066,3,3904,128009,64017,7,118957120,204406663,167468561,132808340,74191513,321375579,271815776,49153154,5,10688,256009,64020,192030,192032,4,9618649,253511773,7747934,90946464,49153155,5,68288,128008,64020,192030,192032,1,279857440,49154308,5,68288,128008,64020,192030,192032,4,73093511,152819081,34970015,59188704,24576068,3,32704,64008,64021,7,150000640,263713928,79281620,64347739,166338333,232325022,39218400,24576067,3,32704,64008,64017,7,123155648,41211271,742080527,18172241,92323669,156749783,454329886,24578309,3,32704,64008,64017,6,89589383,33746697,117854346,121422549,45692441,207930848,8192070,4,1856,64007,64009,64023,1,172083335,49159174,6,10688,384007,256009,64020,192030,192032,1,215157063,8263,3,90,93,95,7,7451648,10729353,244260626,143050070,103483739,53259038,401515616,24577159,5,3904,128009,64021,192027,192029,5,32249039,11216283,12399709,157029918,1423328,8328,1,89,7,141723520,161023049,1625361,51893332,237751837,73650974,226154401,4096260,3,2496,32008,32030,6,129920279,17451225,66004123,62949790,110252512,46673057,8325,2,71,89,7,1417792,243922696,68842065,18470484,182485975,32269147,86701664,8265,1,90,3,335759887,29049243,65566430,8456,1,90,7,51768192,77484744,55956497,172806357,216016282,241499741,142392737,8453,2,71,90,7,37088512,28642577,1167732499,438686292,285951899,152670751,248948192,49152266,5,10688,256009,64020,192030,192032,4,100491658,70562188,8139409,13736417,24576267,3,3904,128009,64017,2,271059025,29958750,8716,1,89,6,249113545,107770577,33947227,372592669,120094560,338399137,1638477,2,2752,12823,7,52034048,100918344,55899921,112618133,96288470,218559514,135706333,49159181,5,68288,128008,64020,192030,192032,5,337482826,103292492,33293781,15883799,184522142,9229,3,93,94,97,6,256393607,65053897,59925781,97674009,66050398,167637984,8327,1,93,6,98153863,4418252,181941199,67587153,27922583,94002521,10253,1,93,6,66776135,147158152,32626895,95392211,442776032,16907809,984206,4,1856,2569,2572,7710,3,81289557,293434137,32959966,8323,2,71,93,3,104748431,44399195,84273693,8192268,4,1856,64007,64009,64023,5,207330824,685719567,413093591,129225691,62629729,12812,2,71,89,5,85101263,210437335,57424541,20506718,268645216,24577036,3,3904,128009,64021,7,198457600,522822856,298680593,23192724,161272215,17719769,3138401,9219,1,91,5,21740423,570928655,273573975,320450718,151439328,12814,2,71,90,4,115397575,146078156,9378133,430772249,8192142,4,1856,64007,64009,64023,7,42361792,203704199,17126353,135395988,353139486,21509855,185145697,8718,1,90,6,40163593,80270811,498361630,32384479,350345440,280257249,8449,1,94,7,18663488,176865351,818946057,34973716,19215257,407616222,553477856,9222,1,94,5,214548626,16941718,92052571,51878494,111079008,8335,1,94,4,186769351,154866825,97496401,339668382,15368,3,90,95,96,1,165631754,8464,3,93,94,97,3,234795407,46119195,208318496,9233,3,90,95,96,3,7909981,87334750,150812960,24578062,3,3904,128009,64017,5,96322880,305382871,332340381,201342495,219599329,49153042,5,10688,256009,64020,192030,192032,7,186747392,196619975,140349192,259893900,218903444,190164633,312094686,9221,1,97,2,241491399,27184793,12818,2,71,93,2,34775559,18237333,49152275,6,10688,384007,256009,64020,192030,192032,3,96406663,1662421,137517407,0,0,6,28068745822,4520043744,20961125726,796345824,64747097,6646699936,4,30946371,203638340,147346370,1003004805,2,753845854,6208976928,3,472889542,1121211204,330224066,6,1244115423,6148764254,5299893342,16631882910,3603371934,2948638752,9,5085511,354778118,72893760,10195329,159478152,157272841,41304772,50059650,166027205,4,4028367454,18838738526,17663084448,17897904160,3,219555270,298701956,312461957,5,4517089873,615965920,10530747871,16416868190,1374009246,4,1404423,49597706,768694726,204220676,16,2024948179,4497646041,3770995168,12205487055,6800041117,6674961632,644650209,276886807,530679065,8756315552,6538733150,1202489181,17204610910,15007205280,19351631904,7360309281,3,123755521,124862216,106918793,10,3754844620,5509390807,46345396830,32633440,29612696207,5266187865,8762595230,6770243488,2177873888,6052349984,3,166315779,162669382,472431108,9,20072882656,18609345097,1047032407,7800697433,4333949534,10083173856,12329473625,4245726814,6127478368,3,66574720,372701892,9624386,5,7039751774,10700588640,5187696478,5570164638,17429190560,4,3855687,185344774,20763777,400536649,9,14554100318,14037799575,248436055,1964811609,823866720,3810596441,953644638,3828262880,13948960,7,56358723,19483911,14615046,9137665,24025736,138941449,15860101,8,36027384414,75973575648,19392070750,10151822815,17274291806,25129793374,1483122527,33532663712,7,124188938,197822534,121550721,261762952,363230089,702203204,189520002,4,3164189278,5261825630,14708148062,4203464606,6,62465290,36043457,17147400,241603721,196745860,434667141,13,969167308,12923601359,20180017619,1022833246,12161278622,5226652431,6696510240,6400869331,1013875801,9465427040,21534680670,12662003680,29751572513,5,42832451,215419073,59161865,367334340,152111557,9,10705654223,3442393559,14714319392,4546802270,2734847070,1843262622,524149984,8793048926,5246552096,6,653063,175320902,105337416,13284681,10109506,71990661,12,26815848926,10279453152,2358858313,108180055,18273063518,3122705502,4716246361,12265367008,1313822302,9575376734,8150443936,1738348576,2,181295942,51289858]
private theorem ok_40 : checkLeafNats false 21618 G_84 L_40 = true := by decide +kernel
private def L_41 : List Nat := [1000000,0,0,0,6,149364278047841467853842,48653863538646740272230,5143666184990081729723,112688171415051258065946,115565178398710245235715,38936572728447537093662,17,64001,3,6976,32022,32031,128018,2,11968,64015,128036,2,11968,64019,128073,6,2112,32007,32009,32018,32030,32032,384090,3,3904,128009,64017,384108,3,3904,128009,64021,256006,5,8256,64012,64022,64027,64032,384044,4,3904,192007,128009,64021,128009,6,2112,96007,32009,32018,32030,32032,384012,5,10688,384007,256009,64012,192032,480050,7,14016,144007,64012,64017,96024,48027,144031,384026,4,3904,192007,128009,64017,131,1,91,96010,6,6208,24007,32009,16017,24022,24024,4020,6,3975,265,3210,268,2015,2016,133,2,71,96,197,1,96,26,1280729100,8650952719,214876184,5367836704,11420783064,824660448,10827563596,2429616719,9772143190,3797635852,4943164181,29905449759,5259035424,23673603029,1569588187,5323584593,27482076246,9359447128,25348322464,33250280790,4056728920,11785319776,10178319766,7208556059,14105413150,23819585440,0,46,24577152,3,3904,128009,64021,2,78834773,146175328,24578304,3,3904,128009,64017,2,255093770,367173150,24576065,3,3904,128009,64021,6,2501334407,1231272713,1531710858,573608917,1394974239,1555948064,8194305,6,2112,32007,32009,32018,32030,32032,7,96455936,993376391,903857033,99395409,14941397,339891871,703283744,24576066,3,3904,128009,64017,7,111642368,427826119,873833489,544050322,753965467,380436447,439317216,8193154,6,2112,32007,32009,32018,32030,32032,7,93094720,90688007,108309065,134793169,17202069,60079768,273896287,8193155,2,11968,64019,5,69078535,64644361,435819786,341557718,91339552,4098308,3,6976,32022,32031,1,212414944,8192068,2,11968,64019,7,194929536,242152071,160240977,301505619,130583323,363263711,47040032,8192069,2,11968,64015,7,154243328,327510727,223554252,101367121,91071640,223811803,572985695,8194307,2,11968,64015,3,67815957,145384214,252845792,24576070,5,10688,192007,256009,64012,192031,7,425882375,103398793,1043262098,244571221,661154262,72112862,112900768,8199174,6,2112,96007,32009,32018,32030,32032,6,316188871,108938188,7357071,97811667,219739798,46900312,18432071,7,19264,32009,16012,80017,48024,48031,96032,7,11418048,24545735,389325647,106125589,665041942,5981400,495578975,8193159,5,10048,32009,32027,32031,32032,2,53693777,84875734,254088,6,1991,265,3210,268,2015,2016,7,124379520,91932423,39804236,719079570,251383381,36208159,32463328,18434312,7,19264,32009,16012,80017,48024,48031,96032,3,574788682,187152030,89262944,40960260,6,27712,192007,64021,192027,128030,192031,2,2760844,25938328,254083,6,3975,265,3210,268,2015,2016,6,1374445007,515444819,976986198,95355672,1182301599,462476960,9216073,7,2944,8009,16012,32017,48024,48031,24032,1,7357969,9216264,7,2944,8009,16012,32017,48024,48031,24032,7,88703168,726875663,286132563,790017430,273823832,506808927,507325280,30720259,7,14016,144007,64012,64017,96024,48027,144031,7,73930816,478966407,262663441,601775571,312692187,188416287,197837792,8192266,6,2112,32007,32009,32018,32030,32032,7,5686976,157588108,546302543,87921489,140134742,387655192,546783776,8194315,5,10048,32009,32027,32031,32032,1,60216470,254476,6,1991,265,3210,268,2015,2016,4,819313039,624502995,323444703,112494880,8461,1,95,5,89149194,80335820,53322517,423596703,79724448,8329,1,95,7,28921728,129541703,379212426,354160657,83236885,233648414,583306527,8710,1,95,7,138581824,504669255,839174601,259222225,360372757,213090334,252617311,24576135,6,3904,192007,128009,64017,192031,192032,6,398877895,99945097,55537301,290307742,183292959,578543456,24576268,5,10688,192007,256009,64012,192031,6,207789324,624552207,51134225,100432344,734330527,6359648,24577036,3,3904,128009,64021,7,253644416,580452295,568015377,165076693,88657304,275936731,214407647,258572,6,3975,265,3210,268,2015,2016,2,318024079,259110870,9221,1,91,5,109292241,227354454,43077982,52458143,250196384,9222,1,94,7,169287367,53460873,529580498,127805461,379645022,26182239,420133280,8192142,6,2112,32007,32009,32018,32030,32032,1,258070282,24576133,6,3904,384007,128009,64017,192031,192032,3,219265809,354432918,273820448,6151183,6,6208,24007,32009,16017,24022,24024,2,132835861,35691424,30724623,7,14016,144007,64012,64017,96024,48027,144031,3,48382919,466680339,244303135,9216527,7,2944,8009,16012,32017,48024,48031,24032,3,454510988,146023128,144185376,24577040,5,3904,192007,128009,64017,192024,2,21822111,111772128,24576143,5,10688,192007,256009,64012,192031,7,34366016,314832007,191912844,98921489,151115864,488139871,177778144,24577039,4,3904,128009,64017,192024,3,21030229,19361694,95339488,24576144,5,10688,384007,256009,64012,192031,2,139691795,100612063,36864075,7,41408,64009,96012,32021,96024,96031,192032,7,3185216,330109895,143794833,22835026,35583963,5733727,383361632,16384267,6,10048,32009,64024,32027,96031,32032,4,191043926,186769688,284466015,43218976,24578063,3,3904,128009,64017,7,97130112,962544071,1096533577,296824593,531385429,1036029471,258808928,0,0,12,15636136414,54408503902,53700932192,1071219359,1512944288,3662787665,6646162782,17598932320,16280790430,37697291679,3343460254,19846186912,3,194996224,228121857,203140674,5,22700151390,16866353823,13294298527,923596192,7642744864,3,1494558912,254760001,130811074,7,16910656094,4831740554,5826642700,3433780309,11975878038,32031024544,5882435616,1,232576193,6,2089325662,4267586902,19813782,822761375,27244963744,3971405791,3,2863491,150152960,226237058,10,994382304,79713038922,13791068831,12678906975,717305182,17186428310,13602977184,1209530270,16153696159,2084034464,1,1304431936,20,27892195800,11842707936,10286199392,25969533600,3296834326,2093851599,26421982163,46154761174,41240261599,8471270483,5136434271,2534995040,22527456470,2530727128,1235002718,11740198304,22618670623,17523697566,1517410207,40832825248,2,65982724,457932929,10,3555598794,861897173,18859655646,16687051934,28566870,69651010966,18524517790,65652934048,42445092832,22237214752,1,170719360,11,6176317907,10970075605,50114613854,18543948446,3809354400,6065157214,8924104032,37553182102,15308694942,14490548126,6985222176,1,158824897,10,23445418462,24231518814,506081888,5042594974,1260385632,286770582,119748510,4123588511,15972689824,19997804576,1,47070721,18,12080173536,10119680586,12336308830,23089623648,16550011537,20737999510,69471769246,40012960416,4056900374,348091477,3640792158,1812960598,40978367902,518862239,4125148576,16070370847,28303914910,13112514464,2,306650433,6807554,15,14008779358,17820738144,30650987146,50983383710,25713123999,597058316,4645458705,22217610198,227136597,439002200,10948568470,3135014303,667620768,26485397407,947943328,4,59688067,16326469,856670849,224032578,2,10904438686,22042904480,1,137178434,17,2403701196,2584334808,26021409248,52079411808,11290870410,13536023200,4201870102,10987762462,2739610709,4743345238,5102134368,9615623391,5866395032,4834465182,19049310110,569227231,6164576224,1,447519809,15,5041304017,19078435286,7087268318,5109633503,12413530592,778551946,25590051486,3415458572,5430117142,12900975574,8435360862,10538861782,1573369238,12434769304,10365007776,3,11546115,97393792,101900354,18,11447439945,11929813578,2166661713,29907415690,16171954976,33213621214,3973846112,263001301,1470530904,567911775,10582832534,10955228568,5083317663,12547970590,11999315488,17169880991,6437078944,5494835168,1,4248451]
private theorem ok_41 : checkLeafNats false 21618 G_85 L_41 = true := by decide +kernel
private def L_42 : List Nat := [1000000,0,0,0,9,67459959681904002669577,1783418264065104876790,13731061829683596905687,64370669634075960153131,1808122953099044799606,116897179689647412921578,51723825906262662990850,22217083231821556520214,79999242052837356457003,19,64001,7,6016,8018,8027,8030,8031,8032,24033,128018,2,11968,64015,128036,2,11968,64019,128073,5,2112,32009,32018,32030,32033,384090,3,3904,128009,64017,384108,3,3904,128009,64021,3974,5,265,3210,268,2011,2017,384044,5,3904,128009,64021,192032,192033,128009,6,2112,32009,32018,32030,64032,96033,102450,7,3648,12812,12815,12819,25627,25631,25632,131,1,91,115210,6,9152,25609,12817,38422,19224,19232,384012,5,10688,256009,64012,192032,384033,4020,6,265,3210,268,2015,2016,4001,186,1,96,233,1,94,133,1,97,4082,5,265,3210,268,2011,2015,384026,5,3904,128009,64017,192032,192033,22,4699430922,2172796950,6119330380,7361323606,11001528975,5245973141,10479391384,22239003295,15964152480,1410638609,1280668449,286704721,8528413782,890139736,7763002710,9583650145,5980108182,2237822360,1225139611,811767320,1113957918,14470363169,2,3258304,81593857,45,24577152,3,3904,128009,64021,3,349818197,234237470,142433503,24578304,3,3904,128009,64017,3,481265617,73618974,16173983,24576065,3,3904,128009,64021,6,1234864329,1396207434,213314069,944200415,1199257632,2716416609,8194305,5,2112,32009,32018,32030,32033,7,17231488,56095505,2009863122,705950997,200885727,363586656,685174497,24576066,3,3904,128009,64017,7,136982592,103366289,298807378,18308056,379615771,220279455,271849248,8193154,5,2112,32009,32018,32030,32033,7,97280064,418413961,18800536,60493147,19349151,38071456,220714017,8193155,2,11968,64019,5,64749205,273160662,60907678,212721120,197365089,4098308,7,6016,8018,8027,8030,8031,8032,24033,2,37940361,82800609,8192068,2,11968,64019,7,212776384,189220239,6464082,98558555,198971807,26084128,132287905,8192069,2,11968,64015,7,165635712,118720593,134243925,155216091,175715103,232174112,246090465,24576070,6,10688,256009,64012,192031,192032,192033,7,498344201,176645002,59549137,430197654,1363608,503845536,645790305,8199174,6,2112,32009,32018,32030,64032,96033,6,86381833,119091914,18030805,392171222,122120480,85582689,24576071,7,704,256009,128012,64017,192027,192031,192033,6,6593100,240125071,16751505,160048475,107400095,63696929,24577159,6,10688,256009,64012,192027,192031,192033,2,69101014,16613087,254088,5,265,3210,268,2015,2017,7,126023616,57483340,103532369,220153499,129840735,114379168,357283105,82180,7,64,280,155,158,415,416,545,1,118995550,254083,6,265,3210,268,2015,2016,4001,5,164706255,16191192,58109531,171634143,245323297,254216,5,265,3210,268,2011,2015,7,95111808,320680329,128563212,100563093,193970966,297631131,232004257,6553859,7,3648,12812,12815,12819,25627,25631,25632,7,26675264,582905999,538746193,266531605,468463960,781130655,1290739361,8192265,5,2112,32009,32018,32030,32033,6,520955402,61021964,31585041,95154392,215387355,133890911,254474,5,265,3210,268,2015,2017,6,83256714,257652428,144698705,325162331,326156575,451540513,8459,1,95,4,190212041,395525514,30056094,366452383,8332,1,95,7,48552576,207128585,56323532,6922961,21797528,765351135,318759584,8710,1,95,7,183450112,808762697,142777553,229747797,320839327,519568928,554813089,24576135,5,3904,128009,64017,192031,192033,6,52378963,30776726,21682782,115474335,15033376,79938785,24576266,6,10688,256009,64012,192031,192032,192033,7,25105088,21118985,341956433,163593365,281757144,487750367,533897121,6146314,7,3648,96009,16012,16017,48031,48032,96033,2,111921297,127390623,24577034,3,3904,128009,64021,7,235303872,566544719,303657297,31515413,90441304,62442399,39928736,258570,6,265,3210,268,2015,2016,4001,3,23830417,60114454,47848799,9221,1,91,4,23506257,9097055,725472,17437601,9222,1,94,7,19792960,159787529,102674706,80315606,339335199,29593952,187568481,8192141,5,2112,32009,32018,32030,32033,1,33551966,24576133,6,3904,128009,64017,192031,192032,384033,2,42070865,137626326,24576270,6,10688,256009,64012,192027,192031,192033,1,196299297,24577160,7,704,256009,128012,64021,192027,192031,192033,3,38754825,372434890,97960545,8192271,2,11968,64015,5,487458569,6070674,87045910,153049886,218741025,984208,4,1856,2569,2572,7710,3,154145749,187135966,262745503,6558224,7,3648,12812,12815,12819,25627,25631,25632,3,258413461,146785183,283870177,24576144,6,10688,256009,64012,192031,192032,192033,7,37568320,178236425,349737169,38862613,90998367,78884640,366229409,254480,5,265,3210,268,2011,2015,6,1026990154,14074572,70976849,306882715,29129055,135289121,12809,1,97,3,9726154,16990933,65459361,8721,1,97,2,84682526,52089119,24578064,3,3904,128009,64017,7,164916416,430756757,31414360,710512670,392254303,359154720,335010017,24576274,5,3904,128009,64021,192027,192031,3,27556120,48453214,58638687,8194307,2,11968,64015,6,39232076,116029203,47939349,135376598,131062112,139549601,0,0,7,24693359178,504713813,54057599582,6495187551,42137842335,21537633695,48318154657,5,68795714,144366979,80143748,263102149,558653830,3,4593357407,18553934474,17802028447,5,1284531140,147543041,153854085,289441991,362209734,10,8450642505,6104363614,10317955679,35741049482,483504908,11768598,2916975392,7240725910,4775171999,2280212512,2,101285892,109282375,9,11269440073,674091614,12702315103,13865144970,1743385376,1573307734,8125752726,23670687137,9320495009,2,391620613,27954246,9,10998071882,15798489758,18586079903,29944586912,5814305887,6125983072,12815738262,18383783838,13312255903,6,30869000,131452034,89013700,4949313,266524933,97209670,15,5690766111,23343203283,35642569686,15282320352,52511032289,500053203,16259421398,1189852384,3732968856,1885574559,7548401057,9541346849,784111584,7216441313,2872961056,4,75216644,158822017,67335685,81504583,6,6150029919,2339934,4312577366,38169073046,6858627039,7205533664,4,4340932,16264965,135874631,174931270,9,1666781769,6189908574,3797246559,1122980512,4189799766,9780471137,16060712342,6012274590,13422118879,3,49274434,84631169,78494983,8,3826504265,10729353822,10152911455,1304236682,8379458207,8768492959,23125145505,833935393,3,71865027,31219969,185126087,13,4327117385,3759092318,6392570506,31776293534,6451446560,1062417494,10402653409,6100911457,16456353183,13880415648,4975363489,17859958817,443549793,5,35746050,103525315,42592772,13830599,76106182,12,11959087689,5346316938,1962480416,2819679183,41192956886,229921880,14794966230,26121568,24972998038,7551280539,25950889375,106186145,4,25152648,149612611,526551873,93838981,4,17852400222,1901250462,5913905055,8362039329,3,133656451,144116548,60709509,9,13539283529,12079202974,15340515999,2170557206,870261845,8682759265,9038751135,21811034017,17152546849,4,8059010,179519108,302422017,195740359,16,2461642774,7073006174,8461697681,4576207512,408007456,25252324310,11476345824,3540112465,3354129496,10149307486,6376887638,9803363736,1791579551,2657351072,6099871137,11343394849,4,4840008,155522116,222353477,5699399,15,8912552522,1590395486,11680395871,42089169566,18158416544,1449080160,11636643169,4161656216,6643611035,8442664863,16396408737,2984531935,8562407393,14583842849,587597921,4,2903944,190530946,67197697,99558213]
private theorem ok_42 : checkLeafNats false 21618 G_87 L_42 = true := by decide +kernel
private def L_43 : List Nat := [1000000,0,0,0,13,27299181349595201965118,80752423205741137581066,1789510050952512103511,68284428093546781787270,20070954511485941066963,128181475073684618134759,64652829503231688354866,1799298661622155842622,1798691110847182755056,77416589796736638112805,73283546346706060712987,91154621451598377024574,105739776347814960133268,18,64001,3,6976,32022,32031,128018,2,11968,64015,128036,2,11968,64019,201,2,70,94,384090,3,3904,128009,64017,384108,3,3904,128009,64021,134,1,92,384044,4,3904,192007,128009,64021,137,3,70,71,94,384012,5,3904,192006,192007,128009,64021,480050,7,14016,144007,64012,64017,96024,48027,144031,131,1,91,64010,3,6976,32022,32033,233,1,94,128004,3,11968,64006,64019,250,1,97,148,3,70,71,89,384026,4,3904,192007,128009,64017,24,616968204,2851319830,29993456010,2208862614,23261667786,1485099468,3828822486,1605624280,43418075,3468218844,4102378127,261493525,4160492312,707658526,2851369759,3822076705,5063689110,756782161,2230608987,2520134748,1315472481,6377010582,143517081,3374417505,0,45,24577152,3,3904,128009,64021,4,514175623,591342409,185829397,713812441,24578304,3,3904,128009,64017,4,165426438,96821641,103518353,175676447,24576065,3,3904,128009,64021,6,594864903,385689097,5228238,208910037,251939926,431761561,10497,2,70,94,4,240526278,61843015,284042825,148590294,24576066,3,3904,128009,64017,7,1495843718,751068871,592709265,652101334,805278168,109841758,807355103,9346,2,70,94,7,108432256,449035398,31330823,12627153,15571737,292540638,30010463,8193155,2,11968,64019,5,79136711,210728143,829118166,216387865,197196959,4098308,3,6976,32022,32031,2,26549211,194306975,8192068,2,11968,64019,7,165230848,208942471,100978705,139010518,56576216,167084380,476145759,8192069,2,11968,64015,7,133924224,351061447,30133196,55953105,93448216,258097884,328015583,8194307,2,11968,64015,5,39186831,289999379,766281046,342474905,185299871,2048070,6,1024,16007,16009,8025,8031,8033,6,173310470,420156487,323414089,191176842,17971281,435160214,15366,3,70,71,94,3,144101958,248349191,15316169,24576071,5,3904,128009,64017,192025,192027,6,225761807,110638099,184778262,17865307,5595036,392294303,8328,1,89,7,119807552,63535174,418789519,245021714,92580438,82069784,112610911,24578312,5,3904,128009,64017,192025,192027,2,66447497,59512537,6144260,6,4032,32007,16014,16024,16027,32031,4,50372117,5057110,873307,31166556,8323,2,71,89,5,5970953,96539733,34720094,264571487,15301665,8265,3,89,91,97,4,126657423,214606166,86970779,38354081,8456,3,89,91,97,7,18780864,248929607,847895310,265757457,33265429,25702744,474889436,30720259,7,14016,144007,64012,64017,96024,48027,144031,7,30003648,238356999,194997201,96937813,48669400,370975388,762277087,8458,2,70,94,7,8771200,519438342,193462279,944212943,278419605,261367896,477443359,8715,1,89,6,5940550,390302479,81312726,467005081,315316635,115911903,8460,1,95,5,83932937,1709525,18618334,371888415,157750817,8329,1,95,7,98266688,63051271,146339785,153765201,137612245,31069464,499021599,8710,1,95,7,161599168,192139207,438763721,163791185,245981141,2158168,333251039,8327,2,70,95,3,8583564,3648917,31732568,2048267,6,1024,16007,16009,8025,8031,8033,7,1941632,67519174,153769223,112093455,599854873,482838235,99442591,4098315,5,2112,32007,32009,32018,32025,2,68179217,27327007,24577035,3,3904,128009,64021,7,191196416,218217094,500998279,52764625,154573017,415006811,403438559,12811,2,71,89,4,125230087,42891665,198094166,161219423,9221,1,91,5,121595462,73651527,23187409,249482134,27797087,9222,1,94,7,434576198,295326151,78464972,11248981,47448344,417598814,137068319,8325,3,70,71,95,4,6849807,11821521,184238614,111550687,12289160,7,2112,32009,32014,32024,96025,32027,32028,3,96238421,128847062,89084185,8192269,2,11968,64015,2,110247561,21183711,8270,1,97,7,42141639,120481676,42768149,50572760,457359321,408858143,375171041,8448,1,97,7,75913984,58762631,157787721,30721036,18347089,186748377,150745825,4096271,3,6976,32022,32031,5,2907014,38433033,77553814,74786841,5533916,8192079,3,11968,64006,64019,2,196186249,299589654,8449,1,94,4,35274055,565624649,454772886,230941087,8336,1,94,1,210461663,12288081,7,2112,32009,32014,32024,96025,32027,32028,4,41411471,40277331,1488475,141578015,9229,1,92,4,52182406,89151367,62384342,291108767,15369,1,91,2,16504081,15143707,0,0,6,11343348297,10634203807,1010963807,23884834198,49487082911,4046341727,7,84302016,32168897,32395010,34021443,68246532,248638533,103939014,4,10242376287,44250957206,71745697183,8143464417,8,388217920,6133575,43826689,148553346,208028676,166793093,603477576,155254598,7,11936432713,25206837855,115720977,10230182678,6959862742,1552118881,3694876054,3,81724480,338101635,331873988,6,301609429,9901867593,10042204767,12557759894,3755488865,2286004191,3,79268608,184903941,84823688,7,9542377889,8894222943,20929417887,13639751062,7772755361,5779650527,9336543201,6,1034441,330072320,29934855,163169155,346626245,495505864,16,26933707215,10774135254,7787053535,7348761366,1017127711,5404709843,10986603478,11915814099,57463313622,13054293215,7120217439,4138603873,5770519961,6637090207,1998984799,12093994593,5,40408641,52361602,254178500,103927173,152519304,5,12711555670,27015901791,18339877782,21034911126,13313468383,4,411783,30169092,106381960,30724806,9,3600060885,2461000265,4071494239,15576425375,13036234070,11998192991,24343815574,2707121761,5493147615,2,110471431,160036804,9,3200315873,22546326111,2379600652,1319858965,8626918369,1443062869,8333198750,6278620575,6505334369,4,25407242,26685323,210443972,362463816,11,513896853,374555084,1900544469,2362393161,1255301793,32646241,6559925462,3689510233,4408313238,5622494617,1995048542,5,26593225,15465792,16286977,748684,211332104,8,15557771849,1453585169,38109258710,15004812502,2254919062,4543997337,9551115676,14180640353,7,69434880,136178187,16840321,184686210,224475075,59657028,333009736,4,3282330185,10854023775,6703818143,4567082911,4,76966272,212036737,66654340,96587845,11,852201935,3565658579,1331237465,15480644255,10883830550,3355816918,21586928854,7021991263,18150725023,9823630942,5199382113,7,72042816,33697739,37719687,159081090,252631683,300941956,307987528,11,3537543633,4557877723,8832357327,69199336406,6477608031,4526847073,26443510998,29826389398,3391514009,32144176543,3821840351,4,52784835,177220164,68320261,132239496,14,12400284118,5906747871,13854405193,11169514058,1916129873,6602707551,3430785633,556704673,1631954006,1947682133,5053580703,7148058017,6373574559,12052408287,3,50333511,56974979,25462092]
private theorem ok_43 : checkLeafNats false 21618 G_88 L_43 = true := by decide +kernel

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
    (hExcl : True) :
    (21618 : ℚ) / 100000 ≤
      ((edgesOf false).map (fun e => (e.2.2 : ℚ) * Efn e.1 e.2.1)).sum +
      (1 / 5) * (evalLin vec1000A z0 z1 z2 z3 z4 z5 / 1000) := by
  have hG0 : G_24.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ G_24 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 1000, 0, 0, 0⟩ G_67 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩ G_69 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_71 hG0 hG L_32 ok_32)
        (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩ G_72 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_73 hG0 hG L_33 ok_33)
          (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, 0⟩ G_74 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_75 hG0 hG L_34 ok_34)
            (fun _ hG0 hG => split_step ⟨-500, 1000, 1000, 0, 0, 0, 1000⟩ G_76 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_77 hG0 hG L_35 ok_35)
              (fun _ hG0 hG => split_step ⟨1195, -1000, 1000, -1000, -2000, -3000, -1000⟩ G_78 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => split_step ⟨1740, -2000, 0, 0, -4000, -4000, -3000⟩ G_79 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_81 hG0 hG L_36 ok_36)
                  (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_82 hG0 hG L_37 ok_37))
                (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_80 hG0 hG L_38 ok_38))))))
      (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩ G_70 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_83 hG0 hG L_39 ok_39)
        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_84 hG0 hG L_40 ok_40)))
    (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 0, 1000, 1000, 1000⟩ G_68 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_85 hG0 hG L_41 ok_41)
      (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, 0, 0, 0⟩ G_86 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_87 hG0 hG L_42 ok_42)
        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_88 hG0 hG L_43 ok_43)))

end Helpers
end Erdos128_H1_R1_H1_R1_H2_R1_H2_Proof

open Erdos128_H1_R1_H1_R1_H2_R1_H2_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    hExtra trivial
    Helpers.prove_subtree
