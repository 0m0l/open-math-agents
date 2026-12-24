import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H1_R1_H2_R1_H1_Proof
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
  baseFacets ++ [⟨-500, 1000, 1000, 0, 1000, 0, 0⟩, ⟨-500, 1000, 0, 1000, 1000, 0, 0⟩, ⟨500, -1000, -1000, 0, 0, 0, 0⟩, ⟨500, 0, -1000, -1000, 0, 0, 0⟩, ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩, ⟨500, 0, -1000, -1000, 0, -1000, 0⟩]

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
       (0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 1))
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (22 leaves) and Proof of `OMA.solution` -/

private def G_23 : List V7 := initFacets
private def G_25 : List V7 := G_23 ++ [⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_26 : List V7 := G_23 ++ [negV7 ⟨500, -1000, 0, -1000, 0, 0, 0⟩]
private def G_27 : List V7 := G_25 ++ [⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_28 : List V7 := G_25 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, 0, 0⟩]
private def G_29 : List V7 := G_27 ++ [⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_30 : List V7 := G_27 ++ [negV7 ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_31 : List V7 := G_29 ++ [⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_32 : List V7 := G_29 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_33 : List V7 := G_32 ++ [⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_34 : List V7 := G_32 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_35 : List V7 := G_34 ++ [⟨1180, -1000, 1000, -2000, -2000, -3000, 0⟩]
private def G_36 : List V7 := G_34 ++ [negV7 ⟨1180, -1000, 1000, -2000, -2000, -3000, 0⟩]
private def G_37 : List V7 := G_35 ++ [⟨990, -1000, -1000, 1000, -3000, -1000, -2000⟩]
private def G_38 : List V7 := G_35 ++ [negV7 ⟨990, -1000, -1000, 1000, -3000, -1000, -2000⟩]
private def G_39 : List V7 := G_37 ++ [⟨-1460, 2000, 2000, 2000, -1000, 1000, 2000⟩]
private def G_40 : List V7 := G_37 ++ [negV7 ⟨-1460, 2000, 2000, 2000, -1000, 1000, 2000⟩]
private def G_41 : List V7 := G_40 ++ [⟨-1570, 2000, 2000, 3000, 0, 2000, -1000⟩]
private def G_42 : List V7 := G_40 ++ [negV7 ⟨-1570, 2000, 2000, 3000, 0, 2000, -1000⟩]
private def G_43 : List V7 := G_38 ++ [⟨-25, 0, 1000, 0, 1000, -2000, 0⟩]
private def G_44 : List V7 := G_38 ++ [negV7 ⟨-25, 0, 1000, 0, 1000, -2000, 0⟩]
private def G_45 : List V7 := G_44 ++ [⟨-1115, 2000, 2000, 0, -1000, 1000, 2000⟩]
private def G_46 : List V7 := G_44 ++ [negV7 ⟨-1115, 2000, 2000, 0, -1000, 1000, 2000⟩]
private def G_47 : List V7 := G_36 ++ [⟨-1230, 2000, 2000, 1000, -1000, 1000, 2000⟩]
private def G_48 : List V7 := G_36 ++ [negV7 ⟨-1230, 2000, 2000, 1000, -1000, 1000, 2000⟩]
private def G_49 : List V7 := G_48 ++ [⟨-390, 1000, -1000, 2000, -1000, 1000, -2000⟩]
private def G_50 : List V7 := G_48 ++ [negV7 ⟨-390, 1000, -1000, 2000, -1000, 1000, -2000⟩]
private def G_51 : List V7 := G_50 ++ [⟨-1145, 2000, 0, -1000, 2000, 2000, 2000⟩]
private def G_52 : List V7 := G_50 ++ [negV7 ⟨-1145, 2000, 0, -1000, 2000, 2000, 2000⟩]
private def G_53 : List V7 := G_30 ++ [⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_54 : List V7 := G_30 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_55 : List V7 := G_54 ++ [⟨1080, -1000, 1000, -2000, -2000, -3000, 0⟩]
private def G_56 : List V7 := G_54 ++ [negV7 ⟨1080, -1000, 1000, -2000, -2000, -3000, 0⟩]
private def G_57 : List V7 := G_55 ++ [⟨1770, -1000, -2000, -1000, -4000, -2000, -3000⟩]
private def G_58 : List V7 := G_55 ++ [negV7 ⟨1770, -1000, -2000, -1000, -4000, -2000, -3000⟩]
private def G_59 : List V7 := G_57 ++ [⟨790, 0, 0, -1000, -3000, -2000, -1000⟩]
private def G_60 : List V7 := G_57 ++ [negV7 ⟨790, 0, 0, -1000, -3000, -2000, -1000⟩]
private def G_61 : List V7 := G_56 ++ [⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_62 : List V7 := G_56 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_63 : List V7 := G_62 ++ [⟨-325, 1000, -1000, 2000, -1000, 1000, -2000⟩]
private def G_64 : List V7 := G_62 ++ [negV7 ⟨-325, 1000, -1000, 2000, -1000, 1000, -2000⟩]
private def G_65 : List V7 := G_26 ++ [⟨-500, 0, 1000, 1000, 1000, 0, 0⟩]
private def G_66 : List V7 := G_26 ++ [negV7 ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩]

private def L_10 : List Nat := [1000000,0,0,0,3,108819591539066233230448,64743423565054636584037,79433012625517476619421,22,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,640006,5,27712,64021,192027,192030,128033,1152009,7,25792,128009,192013,128020,192022,192024,384034,230450,7,3136,64008,38417,12820,38423,76824,38434,1152026,7,25792,128009,192017,128020,192022,192024,384034,230433,7,3136,64008,38413,12820,38423,76824,38434,131,1,91,133,1,95,104846,7,2956,5649,35542,9816,2718,24033,16930,206,1,97,384017,6,2496,96008,32013,32020,96029,96034,166,2,88,94,230444,6,9152,25609,12821,38422,38424,76834,150,1,94,288048,6,30784,64008,32020,96023,48024,96034,225,2,88,93,71154,7,1036,6609,35543,12696,15771,5598,7137,21,2699084577,17130361751,14371316702,5511922776,15933281505,744822040,234857762,3195962722,6799213976,7832270242,5641967063,10156877279,1160603105,2054317592,2475738657,1700435870,6475433890,14716975074,4554745953,8564336738,1994131618,1,93350784,51,24577152,3,3904,128009,64021,5,639517646,1119876951,383360669,37674143,160417505,24578304,3,3904,128009,64017,5,35090065,615988050,832437591,938825432,271650914,24576065,3,3904,128009,64021,7,133156812,192658900,49427029,280375065,720837599,272722209,502348066,24576066,3,3904,128009,64017,6,444001681,50709010,138277783,378824280,170958241,206644834,24577154,3,3904,128009,64013,3,599303757,1007488151,68199128,24577155,3,32704,64008,64021,3,31052494,201052001,261884258,24577156,3,32704,64008,64013,4,171308367,105671576,60859806,96176546,24578309,3,32704,64008,64013,1,39132514,24576069,3,32704,64008,64021,7,35952448,185182856,107591117,105173,357586199,318680024,39866530,24576068,3,32704,64008,64017,7,392977992,64101901,72639956,208095959,318383064,266558617,238106331,24578307,3,32704,64008,64017,5,205914188,108743760,175180564,99855704,65789410,73735174,7,25792,128009,192013,128020,192022,192024,384034,1,235225570,8327,1,89,7,697623693,773369425,665421077,71119513,449546011,327304543,240008289,14745861,7,3136,64008,38413,12820,38423,76824,38434,7,660454797,173319185,305024341,156699800,371854301,601198430,52032929,8192131,4,2496,32008,32025,32034,3,15988501,32961751,23106018,4546823,7,1036,6609,35543,12696,15771,5598,7137,7,137608128,102883345,606462611,3774296,70352219,238834721,385890,14745859,7,3136,64008,38417,12820,38423,76824,38434,5,413178824,50972813,313408784,179590941,131759582,24576264,3,3904,128009,64013,4,352302605,524484567,32051933,142800289,81920073,7,58304,64016,256024,576025,128027,64029,256033,1,128503650,24576266,3,3904,128009,64017,3,404614289,60081108,68586648,8715,1,89,4,170967441,46171090,335504151,73231000,24578060,3,3904,128009,64017,5,464255360,450896456,227552589,255366039,534475490,24577035,3,3904,128009,64021,6,391613952,517328337,4160020,1119925144,673023645,1030048354,9229,2,88,93,7,4847569,827748820,453599957,357346583,252809627,253692447,323960801,24578062,6,2496,96008,32013,32020,96029,96034,6,27287249,10402708,325028118,232618840,424077217,128738978,9219,2,88,94,6,56772288,191840968,71746637,203990225,139945688,28362017,24576143,3,3904,128009,64021,2,196199841,592660066,24577040,3,3904,128009,64013,7,40636544,61863369,578736209,262691349,660707286,689733400,650386082,4547084,7,1036,6609,35543,12696,15771,5598,7137,4,82826824,31565963,263230231,202429784,1638477,2,2752,12823,7,170750152,50681164,24615245,108428693,259570845,148581150,231373921,36865164,6,56128,224009,32020,96023,192024,96034,2,378578648,68859746,8337,1,93,2,41943511,2377887,14750220,7,3136,64008,38417,12820,38423,76824,38434,5,47112656,538090323,302898519,392406879,336586274,24583181,3,32704,64008,64013,6,43096972,290516687,95223249,237306391,563342040,642043298,36864140,6,21824,160009,64020,192023,96024,192034,5,160201555,18665687,297323289,188831326,260544735,10253,1,93,7,691856651,273749069,268621460,120261077,656568407,485781790,237647522,18432078,6,30784,64008,32020,96023,48024,96034,3,97197073,74936152,41025185,36864267,6,21824,160009,64020,192023,96024,192034,4,545448267,1316404751,263412319,176387938,9220,1,91,3,104875990,23944152,251994401,24578066,3,3904,128009,64013,7,379947469,381462100,910398869,235735831,1143828507,521108958,851983266,14750226,7,3136,64008,38413,12820,38423,76824,38434,2,57923672,288550370,8196619,4,2496,32008,32025,32034,2,7378955,271108815,8722,2,88,93,2,103431503,57882264,8275,1,97,3,234506072,479127393,567726690,8457,2,88,93,1,446245207,10243,1,94,4,103569472,224556681,178155735,208513890,12810,1,94,3,244005391,39549329,144562964,8724,1,94,4,53041615,10786577,64596628,152687703,10245,1,95,5,63938899,86675605,274710681,629970974,422229215,73728277,7,25792,128009,192013,128020,192022,192024,384034,3,183547019,182385551,171870292,24576132,6,2496,96008,32013,32020,96029,96034,6,67373256,479321676,610828813,961237,71027799,26781410,0,0,7,24049075671,39608690145,34556683746,7987361314,9406171233,24725174370,17687443618,0,11,14064702551,14215140449,615134369,5318096216,474035671,17127687649,2832991714,13487171103,799614497,4175423010,8248608865,2,273788033,110962880,13,3208946466,38009054174,991331425,6958941282,16369824984,30621926871,14900745697,35377559010,4554974744,12603254306,7239374945,17590966370,10662209698,1,131591617,10,8206808290,43642426839,10639906264,43031451105,36555609570,16049030689,6926124578,8086591458,32161552481,41261934690,1,153592192,9,2085966935,209032546,11813696983,2836100577,5975619042,5180831265,149554722,22469269601,26522531938,1,39082624,13,197493471,4773491490,1536033747,30502593502,11391530082,5562393761,21049976024,4947719640,3756340706,12371973666,9914021985,19736041570,8215279778,2,21656193,36456256,14,13663388493,13989037011,20369073118,65470616546,5819233439,28788606168,5125072161,6726637016,6180562401,3939923480,20536960542,2411693602,11275057058,5955537058,1,16503488,16,5991469922,6126748568,3458368599,4976976993,2217661591,6794794145,3691603234,4245607895,9215776225,18373670370,25882576415,24176805409,5175055906,1081501282,10244855905,14976436322,2,83482880,188071362,7,245113677,9771513313,22743377439,7039608353,13554529826,85694561,13092796578,2,85739713,277307008,11,4539552479,9312179042,179885090,25238078625,7146083799,7161877985,15726298594,843744798,15324792353,7543228258,3204528290,2,40796865,44765120,16,5803012705,20006007394,12107854814,10651816927,2239140951,1123542114,2016887959,3548513442,33930380759,41438217688,35640165857,31200302562,9103242785,3419366946,28760275041,42722236514,1,243967361,9,17310033367,20697294296,41437836769,8267306466,5218588258,7693072290,14148761697,10080598114,10034665634,2,426145281,40880704,15,10274873953,23491535458,623547344,40963199967,15979390113,21673133218,686921047,23371109847,19888817624,40611497441,39501166050,3682539362,14685083745,13199837282,4105644194,1,86186497,12,50693313487,28267193304,843158754,12385416600,4234229207,10216891934,805488161,3234334242,4561954722,24281528290,81287265,1118222434,1,131952129,16,2175038430,4932170775,2160714776,10393568353,306103394,11517142177,59188774111,3174245720,5658719586,9186866647,2436687320,10721383906,10782766625,9380890146,28154181538,24414857314,3,77903681,173985408,45972482]
private theorem ok_10 : checkLeafNats false 21618 G_31 L_10 = true := by decide +kernel
private def L_11 : List Nat := [1000000,0,0,28797,2,88420598028973705147444,63488863906110867502423,20,768001,5,68288,128008,64016,192034,192035,384018,3,32704,64008,64017,384036,3,32704,64008,64021,320073,7,5952,96014,64023,32024,96033,96034,160035,32108,3,64,16010,16014,448090,7,7232,64017,128023,64024,192033,32034,160035,384006,6,15936,32012,32021,96022,96030,96034,2688044,7,85056,256012,448021,192022,576024,384033,1152035,64009,7,3008,6414,6422,12824,6433,6434,32035,230450,7,3136,64008,12812,38417,38423,76824,38435,2688026,7,85056,256012,448017,192022,576024,384033,1152035,576033,7,14272,160008,32016,96023,192024,96034,192035,131,4,88,94,98,99,133,1,95,142,4,88,94,97,99,307217,7,6848,51208,12817,76823,76831,38434,115235,166,2,88,94,150,1,94,384052,6,2496,96008,32012,32021,96025,96035,206,1,97,19,4097856287,1412031265,11156820771,3253302360,18908030174,16826926305,1071052117,1598084451,17892623779,6881801695,6627948056,3892143649,6649435682,12431824419,3388041118,575236001,6285342627,4229023841,3241736291,1,285265024,44,2049152,3,64,16010,16014,2,293084309,552935959,28674304,7,7232,64017,128023,64024,192033,32034,160035,4,544547409,881147607,317568280,90838241,2048065,3,64,16010,16014,7,66924288,71919816,10686860,291522448,309190167,451354462,813808483,28672066,7,7232,64017,128023,64024,192033,32034,160035,7,559286736,929711569,133203990,291570584,116156961,244131746,504407715,20481154,7,5952,96014,64023,32024,96033,96034,160035,6,1006439630,783020759,201944024,193682849,266584354,522259747,24577155,3,32704,64008,64021,7,178683528,178383504,217189457,12457558,74000024,432307554,273868387,49153156,5,68288,128008,64016,192034,192035,4,21180696,397326753,275677986,471178147,49154309,5,68288,128008,64016,192034,192035,3,361260051,13300063,155188771,24576069,3,32704,64008,64021,7,115437760,226374984,1994316,198384853,349658647,187028383,55225443,24576068,3,32704,64008,64017,7,423286536,859276944,710877329,110264024,400403545,79601890,327642083,24578307,3,32704,64008,64017,3,24109777,587858392,458157859,8192070,6,5824,32010,64023,32024,32033,64035,3,61920079,99027352,236785763,81920071,7,78656,192017,128023,256025,128033,320034,64035,1,48699167,8328,1,89,7,105233600,255754190,258350033,68717334,457733983,28959265,32183522,36864261,7,14272,160008,32016,96023,192024,96034,192035,5,51640655,40299159,199152664,604464418,600631523,24576131,6,2496,96008,32012,32021,96025,96035,7,184910992,825442513,295890069,33023446,229349528,904742111,25764321,14745864,7,1856,12808,12812,25617,76823,38424,38434,7,144230208,91513932,64373712,85571862,61548319,39398113,63290786,14745859,7,3136,64008,12812,38417,38423,76824,38435,6,77888968,8860117,437785,199733982,147589151,29356642,20480265,7,5952,96014,64023,32024,96033,96034,160035,4,870775383,207261983,389962722,932900899,30720074,7,28608,16016,64021,48023,96025,48033,96034,2,120208671,6548129,28672267,7,7232,64017,128023,64024,192033,32034,160035,3,447399832,388228449,541925795,8716,1,89,5,72063560,448330703,93107859,666334807,93353816,28674061,7,7232,64017,128023,64024,192033,32034,160035,5,2154623248,1807361809,156995670,249467234,623468323,2049036,3,64,16010,16014,6,1660724944,1825917201,299242391,411220504,360921249,520603299,7373838,7,1216,6408,12816,38423,19224,38434,19235,7,123881358,377964560,231131025,127445527,163203417,1094451874,1139508643,2048143,3,64,16010,16014,3,350317205,798612577,242260643,20481040,7,5952,96014,64023,32024,96033,96034,160035,7,540153288,1198465232,1904134481,324936213,559720342,241287064,353845731,14746125,7,1856,12808,12812,25617,76823,38424,38434,5,161640072,137039639,213785176,33038626,25082723,1638478,2,2752,12823,7,60280648,150205136,409285073,338984341,239071513,112285278,339192482,8327,3,89,98,99,3,37760719,25073310,177203874,14750221,7,3136,64008,12812,38417,38423,76824,38435,3,226296019,367252247,369242335,49159182,5,68288,128008,64016,192034,192035,5,379249356,79488783,21929427,187624280,290198115,8192141,6,5824,32010,64023,32024,32033,64035,6,376162632,1112323987,343909335,45003992,565870818,85659363,10254,3,89,98,99,6,106826128,360615447,20521176,158267743,151489634,486451747,8192268,6,5824,32010,64023,32024,32033,64035,4,329680712,288819799,154227928,124106466,9220,4,88,94,98,99,7,253877192,317572433,15894615,355263000,339070681,301282978,118758051,20482065,7,5952,96014,64023,32024,96033,96034,160035,7,145065536,469200968,213652625,179012949,139648472,513115737,953176675,12818,4,88,94,98,99,3,287325207,356685602,323429795,36868625,7,14272,160008,32016,96023,192024,96034,192035,3,52609875,29936152,233404387,24580620,6,2496,96008,32012,32021,96025,96035,5,684146639,119183447,276240606,160902050,100322659,7373329,7,1216,6408,12816,38423,19224,38434,19235,2,76369432,234164897,7373066,7,1216,6408,12816,38423,19224,38434,19235,3,5836447,13091938,77094371,36865043,7,14272,160008,32016,96023,192024,96034,192035,3,133136268,119693528,305054627,10243,1,94,3,119770705,47417879,76064994,4,28521768789475,121000526043235,206048768481443,176840168872163,0,10,12892103576,1627805016,11670812119,20646749665,20654179811,21170591267,7346272353,17740646562,48740743331,48669505763,1,802011776,11,4523680855,3748648035,29600912855,54051513825,15198058015,9442072483,20804687969,18473605218,15546132579,2405742755,6407383267,2,185816065,245695424,12,4886053912,49736435159,16128337377,3437032984,379581983,10675693089,5083301410,10005411363,6687254430,19915696225,34560694370,41432885347,1,101624449,9,2368353057,10689610849,11705046487,15200019939,4222666265,7636764190,16250447391,29872101347,624330979,2,356683329,389249728,11,10765808739,320472408,10379236823,38194922977,7166539295,12839589409,4850337315,38365927521,35257268323,8835934370,1021986979,1,159189632,14,3686077347,14172317143,21740430817,30543963618,9413871075,12057904671,5431985697,23384036963,19363710878,34072381537,18515114082,39997438051,9414195363,14066858211,1,34800833,13,1832354575,44638983134,24545490003,29117129944,8127624664,15623063010,15742653982,30048335841,38543235043,41626699874,2314901603,28851980450,37230147747,0,12,52734120856,20681171875,4006708321,9579353442,7357646179,29821662679,19014043105,33617597923,15202690593,42386655330,23786776675,3057375395,1,275677953,7,4052780451,25961944,3184887265,9502516771,25843128418,7893989475,8295741602,1,266090368,16,5380571938,2100560675,11906958287,4511347747,8500540503,8464311650,4853085603,4525442529,16127170079,6874461729,18350536226,2365244963,26472015774,50073401442,35717871715,10578712739,1,99546561,17,13681947427,14606992350,41673544674,9527559255,3366736995,4127987032,22085166551,27851986392,36582901217,2155800034,27972244963,2487973409,3969865634,11145353123,34346358881,2329270434,4120135843,0,14,3860915096,16356803491,6843594199,25623078369,39352251874,53332780515,10014287394,18183288355,15992584289,10231310434,23139563619,41540114594,54017730723,28814907619,1,42098689,17,39712342679,1762091811,1680769953,2813518935,8248984674,427558229,524703073,5576557923,5130790360,26120259041,33118848543,4326630947,18815154078,29686466467,18809391073,35078928481,13817268323,0,20,45699864,3241800483,43936383951,34164544472,42304144350,27983553506,43446080483,10559595618,8105522392,17899308259,3995669857,2928473559,31568016866,19334108643,604890648,6652560926,16044766819,4766525537,15417530530,8900937891,1,175316545,14,32751776739,2436219939,1349756001,21148554451,13295191256,15932663007,44301534435,3614233951,10955142615,3726112287,3440146337,6802442147,16098633825,14243678371,2,60949761,597623936]
private theorem ok_11 : checkLeafNats false 21618 G_33 L_11 = true := by decide +kernel
private def L_12 : List Nat := [1000000,0,0,8449,8,33103138460116008629263,87781796480222912103583,149354525357848661103760,82788138019567745686541,1803126399439267531948,105739620204407964847348,38321658758392463803910,116470162744666266584155,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,2688073,5,47808,320013,128016,384034,384038,2688108,5,47808,128016,320021,384035,384038,448090,5,9152,64017,32034,32035,64038,11520009,7,299904,1448013,200016,1920022,408036,912037,288038,864050,7,10304,272008,32012,112017,144023,144024,48037,864033,7,10304,272008,112013,32016,144023,144024,48037,131,2,71,98,133,1,95,142,2,71,97,206,1,97,166,2,71,99,92160044,7,1987776,2176012,16960021,15360022,3264036,7296037,2304038,150,1,94,11520026,7,257472,472012,1720017,1920022,408036,912037,288038,7697,6,2120,75,845,660,1303,676,2304052,6,9664,640008,128012,192021,384023,192036,921648,7,89536,256008,25612,12821,307223,38436,76837,209,1,93,20,5506990535,11746107862,11434291681,498684388,1652691430,1296290591,1652175823,651482072,11915314147,1077027928,3251647702,7529297118,12498519265,169510244,5465245079,189793701,199624676,2358687717,1957570534,16632100,1,183890304,50,28674304,5,9152,64017,32034,32035,64038,5,262959569,68101975,8445731,89244517,46934950,172032065,5,47808,128016,320021,384035,384038,7,1259264,67456779,365772304,523961939,464924631,496527966,137789028,28672066,5,9152,64017,32034,32035,64038,7,621795208,339380049,208676436,89945943,728084312,300061529,69305893,172033154,5,47808,320013,128016,384034,384038,3,46707472,534297047,3562213,24577155,3,32704,64008,64021,1,170890658,24577156,3,32704,64008,64013,2,280294283,188665807,24578309,3,32704,64008,64013,3,19005515,228500376,404609055,24576069,3,32704,64008,64021,7,101712192,139774216,115104272,198778580,270203545,25012196,63229029,24576068,3,32704,64008,64017,7,69389312,122549004,235958420,262722904,366882009,561821983,127327141,24578307,3,32704,64008,64017,6,758912,105156488,100488081,270723224,68359001,123742948,8326,1,89,7,835460104,623804493,515796369,370543701,27992344,117987353,642534241,55296261,7,10304,272008,112013,32016,144023,144024,48037,2,30179725,20597669,147456131,6,9664,640008,128012,192021,384023,192036,7,24305216,280446216,58076684,41440720,115507993,25078884,92128101,147456262,7,25664,128008,320017,768023,384024,192034,192035,7,96144840,495042188,586160336,579260052,149690902,357484899,48150116,55296259,7,10304,272008,32012,112017,144023,144024,48037,5,221695949,57407376,649557912,91130713,768905886,172032263,5,47808,320013,128016,384034,384038,6,263301389,89522068,657390551,56950818,68119525,56442534,28672264,5,9152,64017,32034,32035,64038,4,153280849,263324578,162346659,100782502,8713,1,89,4,431776151,78039073,68831075,16495078,28674058,5,9152,64017,32034,32035,64038,4,305246848,74531285,766551769,143292773,172033033,5,47808,128016,320021,384035,384038,7,347563776,144530376,382307084,97967892,606822039,11856292,113817317,14746635,7,1856,12808,25613,12816,76823,38424,38434,7,52129728,33759505,14396500,87441752,173131481,113766046,29531109,493580,6,2120,75,845,660,1303,676,2,122875425,53291557,172033037,5,47808,320013,128016,384034,384038,7,159656384,423613005,212962069,10923613,745084318,44315876,306292069,147456522,7,25664,128008,320017,768023,384024,192034,192035,5,121346831,91358993,314237207,149115234,200521443,1638475,2,2752,12823,7,36956992,162258376,56681421,88269201,185055833,147942243,20655396,8334,1,93,5,78533515,191367383,18877144,14953506,14590757,55300618,7,10304,272008,32012,112017,144023,144024,48037,5,119975440,174474773,57372183,26012063,68299236,24583179,3,32704,64008,64013,6,93088967,90461324,64572629,43495704,45434593,39179813,737280138,7,527808,128012,320021,3840023,192036,768037,1152038,6,501157195,99931408,301573075,365388695,40509464,16681061,10251,1,93,7,38537280,152324424,131402637,13732753,322588249,5417828,45845413,58982476,7,89536,256008,25612,12821,307223,38436,76837,1,77160332,737280265,7,527808,128012,320021,3840023,192036,768037,1152038,5,460294411,582960335,282148765,54388830,49181348,9220,2,71,98,4,78915531,74177876,300364695,67572898,172034063,5,47808,320013,128016,384034,384038,7,222320448,222216392,10816396,72658900,231394072,179584601,156979557,147460617,6,9664,640008,128012,192021,384023,192036,3,182027791,232400017,106121250,14745872,7,1856,12808,25613,12816,76823,38424,38434,4,118551627,3962893,233216279,12877732,55297036,7,10304,272008,112013,32016,144023,144024,48037,2,30468615,43137420,10243,1,94,3,595781195,254937811,10591269,9219,2,71,99,5,174588167,135828815,89823574,233026270,17351775,491652,6,2120,75,845,660,1303,676,5,24936916,40535638,71577182,3347231,67247906,172032145,5,47808,128016,320021,384035,384038,5,45648720,423351125,179778327,42445924,126087270,172032146,5,47808,320013,128016,384034,384038,3,331643021,97113124,105896422,10245,1,95,5,26451531,54303635,232986135,167347231,89413923,8275,1,97,2,101392417,195815078,8717,1,93,2,30669463,110473697,10260,2,71,97,3,16614989,66440098,9928230,8199174,4,6976,32022,32030,32035,4,34103751,86538963,28167576,44102881,10257,1,97,2,57660453,7642662,40967178,6,56256,64017,128022,64024,128033,64037,2,5188752,78330837,984202,4,1728,2583,5144,2598,1,27130584,0,0,2,2731357670,724109734,5,94713345,337329794,181320576,377374659,48548036,2,7686796774,3789310118,5,229938880,235246467,156922308,62913285,122434246,10,30300689879,4022883811,10067609062,2593666598,370608037,1986004965,746510502,6685272294,726554917,4517939622,4,416681921,18022274,55116291,62550916,6,9530262999,3571115494,2869429796,431368293,873289957,7613200614,6,278894209,1243522,39057920,359198535,211708869,110898886,9,2532009318,10777134551,8234751448,424154595,928917022,3384567334,2547513253,175933605,9661286630,5,232058625,41673282,28792064,234548483,487254086,12,2247992162,570491861,38976308191,6974608418,1284838487,2168460567,16845493730,541148645,12212971490,3841361893,696797348,6712772774,2,359710081,268436934,12,20319281612,14976807390,4032307942,7248372691,6249886677,5462541541,3322582502,6294910488,649492005,6684448614,11760670622,1326979172,3,205676865,10438727,446433988,12,5551104920,251159576,3289986271,10138113495,5812757982,6084904417,6791857695,1929455137,205621349,4492576934,352713062,5049440678,5,225078017,87693186,44380736,22389380,50792517,5,13339051489,558564900,1098348070,440277158,1198655910,7,130675009,67735042,98129024,5389511,71815363,235903044,186563525,12,21993882079,1986962404,1305244753,1179157606,10249004513,531978149,86247397,475301988,1013139620,1136851109,637499621,103348646,2,164987011,303160644,12,12523324367,7466923106,13565040087,8907507160,8602633698,660764133,8927864294,3299567525,3707365538,1142716581,5295855782,2568812966,4,194041345,77036930,287324676,248174342,3,16478688737,3649713634,450078882,5,248600385,142910722,7585600,302443012,43576133,15,1841332694,761922338,5115347878,1295557598,9249915871,541709655,2091996631,2308896228,12214892006,484750885,1067067294,5207873509,796424356,1261426916,1072413094,2,131181442,420106244,12,26338558927,1608528984,8287130722,3147351333,7993325026,5790647841,2214778789,798291941,6225922213,1125419235,746567973,1210722726,4,159855618,269127,193956740,49287046,10,3009385493,15491814623,2993947999,9003996631,2877036006,3099821599,613976037,4873431142,1467619494,2332969382,3,237811072,115720708,2969477]
private theorem ok_12 : checkLeafNats false 21618 G_39 L_12 = true := by decide +kernel
private def L_13 : List Nat := [1000000,0,0,89777,4,42455332896554219740195,92068431413645146113159,13058614328419078599752,149383403613831744218386,22,30720001,6,2910528,4736013,320020,576036,384037,2304038,3840018,6,360768,8012,680017,72036,48037,288038,10240036,6,966848,128012,1600021,192036,128037,768038,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,332806,6,21568,12812,38422,38430,89633,38438,1024009,7,25152,144013,16016,128022,64033,48036,96037,10272050,7,362304,736012,976017,1584023,1056037,1584038,96039,15360033,7,631296,1832013,200016,792036,528037,3168038,1920039,230403,6,1984,12820,38422,51234,12837,25638,133,1,95,142,2,71,97,206,1,97,336038,6,1216,48012,56022,56024,24035,32038,12288044,7,273216,128012,2240021,1536022,768033,576036,1152037,150,1,94,3072026,7,70464,80012,464017,384022,192033,144036,288037,6144017,7,85824,128013,320020,1536029,576036,384037,768038,54528052,7,1121088,4736012,2624021,6528023,7104036,7680038,1920039,2304048,7,259008,104012,8017,768023,168036,240037,288038,1152120,7,47296,96009,64017,128023,64025,96036,160039,20,2611240998,4139839953,2461471198,1303249686,6576821025,189760358,338617191,2302080036,781194533,1376523620,703001958,3569071525,5408335462,1867208609,6967904228,4965840871,5147252836,5099145318,198457636,384358758,1,65062912,49,24577152,3,3904,128009,64021,3,54430352,475428181,182748326,24578304,3,3904,128009,64017,4,451373841,37344669,63569510,338348327,24576065,3,3904,128009,64021,5,210751189,74592991,280856481,212894180,72692006,24576066,3,3904,128009,64017,7,47115520,237876749,540514129,10062166,190629347,107803621,324855718,24577154,3,3904,128009,64013,4,57202637,128060439,42509412,54773734,655361155,6,966848,128012,1600021,192036,128037,768038,2,221253089,166507428,1966081156,6,2910528,4736013,320020,576036,384037,2304038,2,65039124,147524966,1966082309,6,2910528,4736013,320020,576036,384037,2304038,4,32644493,21848145,135644630,38084517,655360069,6,966848,128012,1600021,192036,128037,768038,7,112331328,264421773,100150225,453925529,19847460,121331173,186243110,245760068,6,360768,8012,680017,72036,48037,288038,7,122502016,18192912,202751129,86147037,43199268,79832293,172763046,245762307,6,360768,8012,680017,72036,48037,288038,7,34680908,58033101,269434000,78071318,246259683,105881637,109615974,73728070,7,47296,96009,64017,128023,64025,96036,160039,2,6008293,63606182,8327,1,89,7,124691136,155193229,106977553,33760157,124382369,5931492,75902182,1231111,5,1088,1609,3217,4825,4834,2,64837985,71459557,983040261,7,631296,1832013,200016,792036,528037,3168038,1920039,5,129796045,18488536,208697378,9735077,118010022,3489792131,7,1121088,4736012,2624021,6528023,7104036,7680038,1920039,6,40967057,176119252,152845469,63261281,61897124,458383334,8192263,7,2688,16017,32023,8034,16035,8038,8039,7,798934220,616092045,124047056,143676193,446035810,188159780,174178086,657408259,7,362304,736012,976017,1584023,1056037,1584038,96039,6,757369740,689551949,171866465,29479972,58779749,370756198,24576264,3,3904,128009,64013,6,344272141,114539860,665829527,33487332,21352677,41940070,24576265,3,3904,128009,64017,4,60964503,1461273,144420900,125155942,8714,1,89,6,569874199,9825373,147531870,280938593,43307108,165594534,24578059,3,3904,128009,64017,6,267401024,404863757,131002512,1278384473,228546340,202158565,24577034,3,3904,128009,64021,6,286489920,536495121,416288149,1933430813,487662949,124066535,262145036,7,57024,384016,128023,896029,672034,352038,480039,6,82790929,135589204,13856342,47710628,36104037,26321318,393218061,7,85824,128013,320020,1536029,576036,384037,768038,4,38768661,201973281,80368292,29991077,24577038,3,3904,128009,64013,5,199531200,107755921,239607065,249725797,136802342,8192523,7,2688,16017,32023,8034,16035,8038,8039,5,67753612,331507159,61756259,163580006,30803559,1638476,2,2752,12823,7,473604557,450698705,474302869,132926617,82514401,88865571,94069670,8335,1,93,4,2918167,64965021,209093922,13633830,657412619,7,362304,736012,976017,1584023,1056037,1584038,96039,4,331234709,168021015,105558177,22217188,1966087180,6,2910528,4736013,320020,576036,384037,2304038,6,164405836,8459029,9906519,53827620,18926758,140289831,73728139,7,47296,96009,64017,128023,64025,96036,160039,5,100598160,223474261,1745956,240926438,141873319,10252,1,93,7,266693133,40029072,55966545,2773462,77191905,66297316,118777638,147456077,7,259008,104012,8017,768023,168036,240037,288038,3,95208780,8358869,5237095,73728266,7,47296,96009,64017,128023,64025,96036,160039,5,199513809,259535892,163699735,85058596,232117606,14746628,6,1984,12820,38422,51234,12837,25638,4,307821713,117019671,45070052,87780518,24578064,3,3904,128009,64013,7,245926976,150243085,161503189,434259289,167950948,177473637,226096998,3489796618,7,1121088,4736012,2624021,6528023,7104036,7680038,1920039,3,157345489,14193940,17999063,262144528,7,57024,384016,128023,896029,672034,352038,480039,3,1518862,119639649,24563684,262144273,7,57024,384016,128023,896029,672034,352038,480039,1,52521318,983041037,7,631296,1832013,200016,792036,528037,3168038,1920039,2,67227861,84438881,10243,1,94,1,274135505,21505027,6,1216,48012,56022,56024,24035,32038,3,15355729,10558821,25088167,393216132,7,85824,128013,320020,1536029,576036,384037,768038,5,148167437,67270100,69448726,30031140,25528805,24576146,3,3904,128009,64021,3,617070871,265213220,99805606,24576147,3,3904,128009,64013,4,118115533,219621392,16071268,212318247,10245,1,95,5,27672012,225276629,302499041,41995428,262634278,8276,1,97,3,414395361,29870052,90062887,8341,1,95,3,446823182,18673055,28714404,0,0,5,7819592806,1123198433,5522004068,1029421414,1977379238,3,42238593,85887874,326484291,6,5522891873,3126289766,4582331879,1332086887,1405176102,1122314662,3,110096897,157764546,148117504,10,674681316,6877242529,21375743447,22224868833,7953933799,3239376996,312682599,444807460,3632253350,287255015,3,479180545,161801152,152473667,9,507745377,13395138007,8083412455,296109927,6617843809,5764413543,23398694,3517729063,435509606,2,296272129,99934400,9,39158886,3052983652,15302948327,13399910497,4753201252,8897841255,114350372,2393389351,67410278,3,145010369,346707714,4716931,17,3235111398,2380825421,1092887389,6131078241,733451364,746562662,1238070564,2878436772,5476287910,1293829602,1504589287,2180368294,1947183204,3302594661,1841875237,5009631654,450357735,2,136341377,66278272,14,18372669918,1958826468,8253727206,1359864614,1054835559,4214371413,7684441188,6806517093,1120401508,3073005735,139696420,4491680037,1670609254,235559399,2,867216385,451952256,15,4298838820,3186950997,1145426791,4736267361,335643748,25280480727,23265383905,616970087,7515539553,10361387111,142731556,870791461,3638245670,777210151,6318492070,3,238175041,318583426,123634496,8,475636583,3584353361,2656413143,14628230625,1866029031,2029082727,2704509221,4647334,3,226095873,194590658,321132224,15,4722512358,1609900838,1911645029,2756555857,606979365,5195110,2786055588,2709763493,4136572375,1876084199,756414565,5222086759,397416615,3707341094,5823654310,2,52381761,39904515,12,2240574545,2181833815,4818498653,3751158886,5177930916,10962564567,10363442657,5456930279,2570143841,4704606311,2235025766,10110966182,2,233062273,153837763,3,5491373537,195344679,2654837158,2,215364609,325130178,16,2178433494,15250715110,1831416676,416506917,647378022,19412257,993645860,4892325285,4091069911,504706916,8644126630,3058976741,6507948132,520390948,365193510,4812503462,1,248284675,13,2042643554,3366446182,34833511,783259044,1407251943,744503205,268744804,2529413221,3121600615,149379365,2624543014,524028262,1898953126,1,454360514,16,9968652774,143700772,2095088551,2373764117,331732309,8071423327,994878820,3820746086,138061222,218453476,2835986279,169805732,146847844,3416279141,860469540,1188964774,2,235113346,88556224]
private theorem ok_13 : checkLeafNats false 21618 G_41 L_13 = true := by decide +kernel
private def L_14 : List Nat := [1000000,0,0,205250,4,16737583419145207610401,1816852174742327071909,96671657094368644167148,106748764187794616665200,20,30720001,6,2910528,4736013,320020,576036,384037,2304038,3840018,6,360768,8012,680017,72036,48037,288038,10240036,6,966848,128012,1600021,192036,128037,768038,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,1024009,7,25152,144013,16016,128022,64033,48036,96037,912050,7,31488,64012,88017,152023,16024,96037,136038,912033,7,31488,88013,64016,152023,16024,96037,136038,230403,6,1984,12820,38422,51234,12837,25638,15360005,7,62976,632013,1880016,72036,48037,288038,1920039,1493390,7,56524,88021,129238,577185,219301,40358,174567,206,1,97,336038,6,1216,48012,56022,56024,24035,32038,15360022,7,55488,1928012,680017,72036,48037,288038,1920039,3072026,7,70464,80012,464017,384022,192033,144036,288037,6144017,7,85824,128013,320020,1536029,576036,384037,768038,18432052,7,361536,1408012,1216021,3072023,2112036,384037,2304038,2304048,7,259008,104012,8017,768023,168036,240037,288038,4608120,7,157376,1024009,128012,64021,1536023,192036,384037,23,173207589,830619687,946336545,323191652,272483173,2345575463,395756625,6497698913,668472421,3889034342,4574594342,2730034535,1462023589,12392543714,1419474407,1339242021,2852849765,8767674470,1409022116,2012432550,189569319,2613807462,850790823,2,32212160,443318401,47,24577152,3,3904,128009,64021,4,153450448,350674965,405427479,195807204,24576065,3,3904,128009,64021,7,11756736,572342670,194262225,241447061,230874263,26946081,145805476,24576066,3,3904,128009,64017,7,371776973,229306320,919250961,172848662,727236824,70989028,55314022,24577154,3,3904,128009,64013,3,172980237,473649102,14204560,655361155,6,966848,128012,1600021,192036,128037,768038,4,27273687,14411620,23268582,20104935,1966081156,6,2910528,4736013,320020,576036,384037,2304038,3,100916065,87661989,82210982,1966082309,6,2910528,4736013,320020,576036,384037,2304038,3,44589504,38333520,153504486,655360069,6,966848,128012,1600021,192036,128037,768038,7,120464640,142344205,49595537,79703383,62312036,8420069,73509862,245760068,6,360768,8012,680017,72036,48037,288038,7,127491456,90701325,8439573,260199575,138613540,23468645,222607846,245762307,6,360768,8012,680017,72036,48037,288038,4,105053708,26383765,125227350,108785251,137797766,7,46028,275669,878615,257885,179745,29988,159783,7,118722176,75248201,636812,69289940,117537111,56653144,128850145,1231110,5,1088,1609,3217,4829,4835,1,43803685,58368261,7,31488,88013,64016,152023,16024,96037,136038,6,24076492,29253204,146443798,5223907,14148134,41391591,1179648131,7,361536,1408012,1216021,3072023,2112036,384037,2304038,7,74055104,115955085,103705108,10466081,94005797,251941094,229913063,21504262,7,5184,48017,112023,56024,24034,24035,8038,7,112068160,30779980,108829589,296221,221001250,52962150,103569255,58368259,7,31488,64012,88017,152023,16024,96037,136038,5,163636480,153782925,161569685,98874470,67633959,24576263,3,3904,128009,64013,6,10485385,248908557,8204050,455590167,80438564,126230821,24576264,3,3904,128009,64017,6,211082001,120091090,87349588,666369111,40151844,120627877,137798153,7,46028,275669,878615,257885,179745,29988,159783,4,1001361,382639447,210659366,110936231,24578058,3,3904,128009,64017,7,263220416,180314060,103755220,1050557527,127771620,16394213,290252774,24577033,3,3904,128009,64021,6,1390277644,1182389200,1726019476,309364375,102413413,195146726,172033035,7,34368,320013,128016,896023,448024,384034,64038,5,83783373,29962008,78371553,22803429,61578087,393218060,7,85824,128013,320020,1536029,576036,384037,768038,2,109896908,41597095,24577037,3,3904,128009,64013,7,188187712,13729612,359557969,155606039,87540644,98367973,301853286,21504522,7,5184,48017,112023,56024,24034,24035,8038,3,125000010,33090892,344255639,1638475,2,2752,12823,7,100705600,41182477,60059989,182082263,23880152,75489762,87947046,58372618,7,31488,64012,88017,152023,16024,96037,136038,3,189251093,113866022,513319,1966087179,6,2910528,4736013,320020,576036,384037,2304038,3,41520524,38874647,16008292,294912138,7,157376,1024009,128012,64021,1536023,192036,384037,7,43696704,70588940,230911957,33224407,14376612,61342053,238928742,10251,1,93,7,4241728,29723081,117830097,47433237,15431588,48431205,29268199,147456076,7,259008,104012,8017,768023,168036,240037,288038,4,97467468,73701141,1677156,56188837,294912265,7,157376,1024009,128012,64021,1536023,192036,384037,6,252770001,135765716,426956119,8293989,200791974,60768935,14746628,6,1984,12820,38422,51234,12837,25638,5,307382929,1782817,154069986,101957670,37959655,24578062,3,3904,128009,64013,7,252126592,186427469,85738192,657786711,162969316,238298597,33333158,1179652617,7,361536,1408012,1216021,3072023,2112036,384037,2304038,4,232567569,116801943,62527138,18913382,172032526,7,34368,320013,128016,896023,448024,384034,64038,1,5327268,172032271,7,34368,320013,128016,896023,448024,384034,64038,1,3305255,58369036,7,31488,88013,64016,152023,16024,96037,136038,3,118048588,11717028,27587109,983042051,7,55488,1928012,680017,72036,48037,288038,1920039,5,4000256,144254870,78286241,35941029,41277223,393216132,7,85824,128013,320020,1536029,576036,384037,768038,4,233161293,314362914,10251557,124276519,24576144,3,3904,128009,64021,2,5746980,10361703,24576145,3,3904,128009,64013,2,334560343,70877158,983042053,7,62976,632013,1880016,72036,48037,288038,1920039,5,8979520,78754389,254142423,5601700,1816999,8274,1,97,1,359888225,52224083,7,53568,56012,8017,96022,216033,96038,24039,1,20320357,983040147,7,62976,632013,1880016,72036,48037,288038,1920039,5,104799817,66716749,333167758,80459617,13216677,29492234,6,6464,102409,12817,38434,192035,76837,3,4462293,65383832,803814,1,3097123244455,0,9,3113989025,950281318,4866983399,1971587172,3513534821,7530932582,6525761895,392423846,3179731367,1,1341688898,8,195388503,6741022054,404890983,12512761303,272799845,308541735,1084881255,1715607975,2,545786691,624113025,7,1852949863,31338448343,994797862,1019951399,1850308965,2934999398,3532376487,2,401834947,75103809,8,13828416983,250422821,2365957671,7989180513,1719093349,588745061,538728806,696834471,1,101765251,6,13529814487,5361317336,1086227941,5988595809,2314119526,2874165607,3,568634691,290659904,118344642,17,364098577,303887460,1742152806,3899295073,803083621,7166580183,1055729127,2476557861,1471789156,963057765,4931426406,1972897958,2080864613,4976707942,2804144487,4216551846,5341952423,1,224808707,16,1172333349,734876454,150672225,3011494997,3304510564,5185561957,41948518,2731681127,1268831716,2747783269,3390896485,3940665702,3545041255,9189798,2373224871,1546488295,2,947909955,197357314,15,2644087393,59327841,4466017639,29294130647,25538446817,1393079780,254567911,2534901272,1382700581,8863762529,2574940261,1704024358,801032487,2090473830,3844123047,2,176002371,406750465,5,384185495,3373356519,321599847,1909160358,1348393383,3,466154883,243385344,388241346,17,1055531877,140866406,776770598,2842948695,1340548455,14427743703,1926333921,926292068,611502245,848775462,917027111,532707685,2689583462,2037356903,4350716326,5651696039,835852775,3,83317699,35901056,264780929,17,958755924,2173981783,3606430818,737956965,370795622,8066581655,2404635810,1078261012,51758370,689534245,9569871319,11003512289,9851287010,3162392673,376080743,7035509158,2076694951,2,319971459,51891458,5,6694359,12352615905,789899621,1631095206,992647591,3,38953731,374268736,218686786,14,72909606,1282224997,49398823,3024479590,5049812439,910669287,4481791525,1153775716,841206055,979482981,1152837990,4448405863,5040658854,4648987047,2,35933763,177464832,14,2058929239,2011563106,2053588069,5355365478,1805726882,383272417,958146661,2257868965,1485887845,2091518310,1971112295,76966310,2979121575,1542547943,2,251093696,465911041,19,11755962977,4194497441,5126452245,2192712728,2024461350,1830442325,1004574052,100095333,87938406,2505098599,1622648279,890308068,6008682008,111539749,4338169957,788842854,1109387623,1085503910,3313670567,0]
private theorem ok_14 : checkLeafNats false 21618 G_42 L_14 = true := by decide +kernel
private def L_15 : List Nat := [1000000,0,0,199924,9,85830162971058268707997,78981897940917335654033,1777656471867263624331,39999256883990671654452,54925132259498231880942,4088748260919727003236,124190917540941356205257,95598394950274043135154,68509261519757281721410,19,128001,2,11968,64011,128018,2,11968,64015,128036,2,11968,64019,384090,3,3904,128009,64017,384108,3,3904,128009,64021,384073,3,3904,128009,64013,128006,4,6976,32022,32030,32035,384044,4,3904,192007,128009,64021,384009,4,3904,192007,128009,64013,76850,6,1856,12807,12815,12817,38424,12838,384026,4,3904,192007,128009,64017,131,2,71,98,133,1,95,142,2,71,97,206,1,97,166,2,88,94,150,1,94,28817,6,768,4807,4811,1613,1620,4838,28852,6,768,4807,1612,4819,1621,4838,20,18923557,6707732935,6436921813,185745889,310014436,2233065957,170111757,3167101733,531825489,3428340567,1513530211,3419112294,979567653,244631064,6958224930,3123754533,1313618022,2985502886,123259237,3309734246,2,188468672,10398529,42,24577152,3,3904,128009,64021,3,434782101,428093144,214159910,24578304,3,3904,128009,64017,6,178635655,95287881,328789777,612465426,730758167,257127832,24576065,3,3904,128009,64021,7,50096896,504857545,158115597,169634325,268962724,59692325,183974,24576066,3,3904,128009,64017,7,25221888,502332743,219046601,186768013,449219601,490925336,274309793,24577154,3,3904,128009,64013,2,442906839,599919064,8192067,2,11968,64019,7,147971456,214956237,9906389,407126360,57223774,121764,310725798,8192068,2,11968,64015,7,81514816,262355405,733123087,189816789,497743960,28027748,312955366,8194309,2,11968,64015,6,7167424,143902092,2658198,443491352,180004385,9050469,73728070,7,6208,320009,128017,64020,384023,576024,192036,2,201960455,5479716,442368071,7,499904,640009,1088017,1152023,960034,192035,384037,1,185572875,294912136,6,67008,128012,320021,1536023,192036,384037,7,117133312,130376593,18917141,251716063,25573473,134088226,9714726,1843459,7,768,4807,4811,1613,1620,14424,4838,7,16505664,113096587,47779729,318077398,92987800,45481893,71642470,1843333,6,768,4807,1612,4819,1621,4838,7,2653184,281412423,385428173,148837972,810231000,987812318,153108582,26214664,7,5568,64017,102423,102424,38434,38435,25638,7,100008064,67802765,525575759,157580496,88435096,35223461,20047590,4915461,6,1856,12807,12815,12817,38424,12838,4,85188672,322083343,769847263,62481766,24576265,3,3904,128009,64013,6,39120201,286651085,316307602,603521367,123801304,158537380,11059274,7,12608,16009,9616,12821,28823,28835,9637,1,27313816,294912523,6,67008,128012,320021,1536023,192036,384037,5,33443660,117893903,304785624,103806757,147282854,24578060,3,3904,128009,64017,7,249945472,183257031,76380108,217872853,746766936,320352927,549510502,24577035,3,3904,128009,64021,7,248217792,687226385,8154005,145841623,671877464,16311013,227578918,98305037,7,20544,160013,64016,384023,384024,288034,96038,3,168689223,449699467,50030486,1845262,6,768,4807,4811,1613,1620,4838,4,274013831,382453450,95767436,37199445,24577039,3,3904,128009,64013,7,165716928,555918343,274864333,318136913,111813791,39468196,48440678,26214924,7,5568,64017,102423,102424,38434,38435,25638,4,103018060,24437841,242719587,606949,1638477,2,2752,12823,7,53684224,110907657,121042124,64689429,138195672,302285730,125145062,184320135,7,25792,224009,384013,224020,576023,192037,288038,5,22191431,20418194,30252567,20817368,13105702,4919820,6,1856,12807,12815,12817,38424,12838,5,513314771,31443093,362645464,68542949,270974630,8199181,2,11968,64011,6,128270535,556157066,110677388,19634903,62420824,74554982,73728140,7,6208,320009,128017,64020,384023,576024,192036,7,36485120,398977287,24289293,35293844,604616664,148319013,205530790,184322061,7,25792,224009,384013,224020,576023,192037,288038,6,138375239,223567627,76554701,32672276,15779158,58378726,73728267,7,6208,320009,128017,64020,384023,576024,192036,7,29416768,142584525,194080529,305795672,44638558,46857058,229951718,9220,2,71,98,5,157160593,29393044,178753878,148369560,222727074,24578064,3,3904,128009,64013,7,194275328,206421191,339600269,84072528,709927255,88256932,55041638,1847819,6,768,4807,1612,4819,1621,4838,4,786066895,154116952,187453794,168381926,98304266,7,20544,160013,64016,384023,384024,288034,96038,5,117440523,70125837,17056664,23665637,18575974,1844238,7,768,4807,4811,1613,1620,14424,4838,3,167676743,343515978,33006353,10245,1,94,4,24574221,72790353,274252385,170763364,9221,2,88,94,5,249871239,144942537,19002385,4855512,31396897,1843332,6,768,4807,4811,1613,1620,4838,7,172742407,370771149,207334993,95192341,102229985,293353122,1109029,24576145,3,3904,128009,64021,2,255525070,57318309,24576146,3,3904,128009,64013,3,164798537,151116237,135119908,10243,1,95,6,172479303,7380107,15125648,11072536,108606629,43134566,0,0,8,6223643237,3461120677,269169765,5372621926,5242869080,3707069925,2878076452,336594470,4,953156544,42380418,118892417,620967939,6,9031816536,2815808870,3933812193,1426703845,2953463320,2953102886,6,158842496,50951364,680851077,113651398,58839042,479249409,11,2145526232,3305185880,11483894424,1426625318,74363992,316052582,8305669601,7630681633,3586156646,67889510,2435922342,5,685286471,23759876,185549253,690722369,251733315,5,1450366433,541636069,10060342817,2892162596,631552358,3,1202747911,274761669,204975233,4,3709469798,4922639832,1933391398,1764403302,3,935093639,140238784,268485697,17,9082233304,475877861,36257784523,885375768,1032997,4669219792,2490819544,2700841957,297739281,2962408482,2283930726,7930922150,599651622,45598232,3693864485,691103845,1970944422,3,300776452,201134273,546931779,10,7960969674,4905120344,4166197862,1707238054,4650930913,737899608,82429464,5616305697,3052722277,144738726,4,556504647,128865730,61602497,1058715779,11,654467541,1924055526,1901240920,5642191461,3420074904,342893669,14121555425,3783681569,5217138212,341920102,4719643046,6,231078023,489007364,502442181,48887938,245173505,133931907,6,3869910488,13331457569,240772645,3515110950,910379174,261990757,3,480190464,304778500,876041923,13,5775253963,11146158552,5328876005,3242136226,9748521752,6141109030,2222843224,81204582,14066550305,641381924,672503910,303863972,607897958,4,171492292,486831557,196331009,171272259,12,4309545809,9206035544,1251337317,5460264038,2213921944,2618303781,13650691544,3689346529,3446044133,2868643361,110679589,2951120422,6,85411400,751359239,366861568,534275909,158913537,404436931,5,522032229,2805523937,486741540,5129963045,3421165670,2,372995392,640760324,15,30090088907,14918144472,9815142885,1691472358,6202319512,13762740902,12535489304,3750888230,3808965457,1161253989,1264735334,868574549,1530955096,1321113124,3441891430,4,245983368,26869632,181915585,500889475,10,1593180625,1779491298,3038986840,521868113,4497679444,6252328024,413824102,9184736408,635029016,247359654,2,373646592,286755525,13,1388642773,532369892,5569618854,3677094933,276390950,6139000036,1057224021,381617508,1486693861,7158519329,729093668,99572005,10864998,2,290223684,240934405]
private theorem ok_15 : checkLeafNats false 21618 G_43 L_15 = true := by decide +kernel
private def L_16 : List Nat := [1000000,0,0,117692,4,119444667841937741497362,37916825208532866929694,55296059508816876872712,64679860553352684291260,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,691273,6,9024,140813,25620,153623,76838,76839,691290,6,10176,89617,51220,153623,76838,76839,3456108,6,70848,128016,320021,768023,384038,384039,3072044,6,51648,256012,64021,1152024,576036,384038,3072009,6,21696,256013,448020,1152024,576036,384038,768050,6,10688,192007,128008,128017,192023,192024,1024026,6,3392,256017,64020,384024,192036,128038,768033,6,10688,192007,128008,128013,192023,192024,131,2,71,98,133,1,95,245390,7,54727,19660,10641,48022,10981,31910,20967,2432078,6,10816,192017,192035,192037,448038,320039,150566,7,26375,19528,16524,13519,38616,12901,12262,47254,7,17863,2252,6735,3217,6757,614,1767,7697,6,2120,75,845,660,1303,676,14592120,7,122688,1408017,1984020,6144023,9216024,2112036,1920039,25648,3,2752,12807,12823,25712,2,2752,12823,19,3373056455,3681907148,3173609941,4796314085,5155955174,1000550887,10213216975,240890583,8329061336,1047295078,3349333223,1795003672,2190878053,7589217765,3785758182,1007421799,1559579046,4463015,20937191,2,55505728,124560961,45,221185152,6,70848,128016,320021,768023,384038,384039,1,314093016,44239104,6,10176,89617,51220,153623,76838,76839,3,349566609,222525719,566464472,221184065,6,70848,128016,320021,768023,384038,384039,7,145546888,13490956,685513427,388355095,601156504,559564831,271848868,44236866,6,10176,89617,51220,153623,76838,76839,6,429979207,538011279,122464273,288389332,111303063,942904344,44237954,6,9024,140813,25620,153623,76838,76839,6,49895623,234672077,154327698,631804951,233776920,91652455,24577155,3,32704,64008,64021,1,406166407,24578308,3,32704,64008,64013,3,221968664,669861,66742886,24576068,3,32704,64008,64021,7,471261836,460594320,560339156,456900311,93313368,436065439,97250916,24576069,3,32704,64008,64017,7,311454535,382058060,301346576,510022932,528656535,302531992,492532191,24578307,3,32704,64008,64017,7,487050439,45322188,42764880,128728532,154712663,326233688,432207711,13312070,7,15296,32017,40023,40034,8035,8037,8039,2,48286031,34370402,294912135,6,67008,128012,320021,1536023,192036,384037,7,1784077,1017451664,1151805713,83271703,72877029,128924198,114817447,49152260,6,10688,192007,128008,128013,192023,192024,4,509114699,208098511,92880337,51852836,147456131,6,9664,640008,128012,192021,384023,192036,6,332781768,568243659,192721551,106626839,170944088,144530085,147456263,7,25664,128008,320017,768023,384024,192034,192035,7,609753740,610941456,506412052,204929302,102109861,56761958,60026151,49152259,6,10688,192007,128008,128017,192023,192024,7,308126536,279555148,110531600,418837332,505495832,146690149,93271526,44237064,6,9024,140813,25620,153623,76838,76839,5,285375691,226352589,794299799,130552100,8721829,21299273,7,24768,25616,12821,64023,76835,12837,12839,1,36538213,44237066,6,10176,89617,51220,153623,76838,76839,3,693726799,161436948,108845730,294912523,6,67008,128012,320021,1536023,192036,384037,1,77918053,44238860,6,10176,89617,51220,153623,76838,76839,7,2131492748,2164066061,176249365,724030167,220352419,276755428,15763111,221185035,6,70848,128016,320021,768023,384038,384039,7,1465031116,1078445584,1674587284,1737651991,100741016,270629412,589473574,14746637,7,1856,12808,25613,12816,76823,38424,38434,5,378368135,467776907,266440335,3241364,209045016,493582,6,2120,75,845,660,1303,676,4,138579399,60555916,78036757,67346983,44237839,6,9024,140813,25620,153623,76838,76839,7,476910472,658911629,751198417,405820245,836059992,239730020,162564518,147456524,7,25664,128008,320017,768023,384024,192034,192035,3,528031511,23473381,49965479,1638477,2,2752,12823,7,95491848,42507789,104563668,209445527,55680728,802603555,190208996,294912134,6,17088,640013,448020,1536023,192036,384037,4,42590535,239510095,4829847,87058584,49156620,6,10688,192007,128008,128017,192023,192024,5,755441491,46470933,6937124,37476005,60374567,24583181,3,32704,64008,64013,5,506447239,62044940,440179607,71307160,6264359,933888140,7,122688,1408017,1984020,6144023,9216024,2112036,1920039,6,10114187,158714960,749864019,462325015,32173732,20116069,294914061,6,17088,640013,448020,1536023,192036,384037,7,132297357,423964752,499226769,135359255,1718309,150903078,32637287,933888267,7,122688,1408017,1984020,6144023,9216024,2112036,1920039,6,103092999,202528139,811334159,163855700,175721444,101330917,9221,2,71,98,4,71070983,49828235,21837924,112266085,44238864,6,9024,140813,25620,153623,76838,76839,7,900897740,955680336,1010576404,301582359,628313368,239898148,58442791,147460619,6,9664,640008,128012,192021,384023,192036,4,394227983,188510615,27415138,65114405,14745865,7,1856,12808,25613,12816,76823,38424,38434,4,168775243,104901079,291354072,19852773,49153038,6,10688,192007,128008,128013,192023,192024,5,262338247,76663884,151885713,209892646,69572711,9634819,7,26375,19528,16524,13519,38616,12901,12262,4,41983628,53670929,36874470,75040423,491653,6,2120,75,845,660,1303,676,7,15177984,128697421,101899412,252814615,26483620,50644389,28562855,221184145,6,70848,128016,320021,768023,384038,384039,5,104080592,278581331,30026277,12305254,9408423,10244,1,95,6,233048973,72469527,60862040,91602338,17346277,36271334,122880082,7,107584,256008,192012,64017,384022,192037,192038,1,8551399,155648083,6,10816,192017,192035,192037,448038,320039,3,144628375,6399718,134473127,15704148,7,54727,19660,10641,48022,10981,31910,20967,3,244230039,36978214,290389671,0,0,6,3595367768,48301110743,3179742693,9764603367,13921711640,1022855527,1,521236033,7,3540452439,1963001303,1147766245,2554078695,9357084184,8822965797,1439164583,3,216802946,254703363,207750785,9,2648568271,37057877463,1423590885,901363174,10874856935,1705068069,231151910,5056059815,2454223335,3,122480194,114047171,149941696,9,9887719896,5504578776,16695326167,4945450533,422992166,392436070,1024330087,211212711,768002535,3,583662147,50384064,138797121,6,2315506775,21025101271,12543698406,6498653735,8701745575,3665705447,2,31364483,265925504,21,34806940111,12890055127,324973080,15041942219,7240626895,6735839959,23765750488,12971946722,2185343845,33972122584,4252075109,2114983205,2113717720,9120998885,791172582,16903144984,7937472037,1602222373,1885829478,8444504487,396294631,2,209957122,591168,14,17553654220,1908437457,754262502,10023490023,411464536,2360857447,12933485651,11924886758,1224725797,1044657447,5105997272,6218888678,14665709080,4298164582,4,28474242,104095811,422428608,9735105,13,7968113125,861573975,787698535,8750904549,4535567842,1743975909,4206188006,7175480807,15802357272,3228001830,750586023,483150117,9347783079,3,44151362,101715011,183417793,3,5113595366,2182551015,120858136,4,103350274,49529603,43150720,469436673,18,13152166351,45218832856,14134288869,393126374,17060319960,651809551,3142378447,6197908453,10628891864,12407739621,7439926743,21784446424,3971945957,12803405286,11103004184,3277432357,6887819686,5934680487,1,8444163,16,37816545743,1828127205,682329188,480945319,6543176920,6179861734,5573666085,21704246743,25501050328,2610087397,12165916134,17377510887,5149709861,174393508,6643464615,5332535783,2,222105282,107321920,6,441778648,2041127767,16557471206,504342052,56870439,415218023,3,213212546,306090432,123500801,15,10929758667,22741131727,30830907864,14295912933,10817278949,11367658579,50233640151,15555179736,10226173158,2792793573,4912350694,3395671588,2685101605,4225328679,5659212263,1,12346817,12,4624720335,1775157733,8912851919,119145559,2658858263,388777253,9289635302,3695957528,3466282534,689867045,2746292647,548485607,1,27902211,14,11981103571,3818828261,25062093528,10888705043,1228588056,815703251,3130434788,3126203863,8775972312,3386500581,3959547367,216909348,979503397,2917390823,0]
private theorem ok_16 : checkLeafNats false 21618 G_45 L_16 = true := by decide +kernel
private def L_17 : List Nat := [1000000,0,0,58269,6,1834784999035318428739,14107214697542454496471,91163547526290349278368,20614041950594104518088,107331931027884973540493,73891603500587361584331,22,2944001,6,274624,384013,64022,192031,64036,192039,6912018,7,637248,192007,32012,992017,576030,96036,384039,39680036,7,3562816,7360021,1152022,1920030,960036,128037,2688039,384073,3,3904,128009,64013,384090,3,3904,128009,64017,384108,3,3904,128009,64021,3072044,6,51648,256012,64021,1152024,576036,384038,3072009,6,21696,256013,448020,1152024,576036,384038,2688050,7,68928,768007,128012,320017,576023,384024,192039,1024026,6,3392,256017,64020,384024,192036,128038,1459233,7,40128,140813,25620,115223,537624,153636,192039,51840003,7,684096,1280013,4160020,7872022,1728037,3840038,6528039,133,1,95,112398,7,4044,593,662,29214,3489,11492,32678,206,1,97,51840038,7,184896,7360012,4480021,7872022,1728037,3840038,6528039,150,1,94,737297,7,14784,56333,48660,61463,99876,15397,92199,18432052,7,299712,1664012,1856021,1536023,2496036,384037,2304039,1536010,6,124992,256017,64020,384024,192036,384038,25648,3,2752,12807,12823,880006,7,55104,80012,168022,120030,72037,80038,32039,23,2597756935,3983843785,2711142865,2289164757,2804388324,22040535526,2125390501,858243860,855958309,1262163025,1836139622,2243368039,3551904934,91059542,1787245924,948954469,9328321944,25361606118,3574265319,6262523429,1925282086,10187950502,762771943,0,46,24577152,3,3904,128009,64021,4,69302729,184277781,287702743,151304548,24578304,3,3904,128009,64017,4,294961425,763250386,301919959,50659108,24576065,3,3904,128009,64021,7,172438665,49324813,139841812,261664085,161260055,228378084,79412390,24576066,3,3904,128009,64017,7,40991552,138185933,432821649,847828311,323033892,730260198,333633831,24577154,3,3904,128009,64013,5,40999241,115533965,599174542,126988120,65198500,2539521155,7,3562816,7360021,1152022,1920030,960036,128037,2688039,7,2117248,671611655,32990157,241367250,454395159,26408420,167442278,188418308,6,274624,384013,64022,192031,64036,192039,3,52077319,58030630,12981223,2539520068,7,3562816,7360021,1152022,1920030,960036,128037,2688039,7,163741248,107141901,53978512,165872663,9197156,28346405,37732199,442368069,7,637248,192007,32012,992017,576030,96036,384039,7,159447744,141829069,49269397,156179287,11187300,65107366,166526695,442370307,7,637248,192007,32012,992017,576030,96036,384039,3,256668935,59333093,108410278,4423750,7,4928,6409,1292,10257,11543,11554,3877,3,17201485,29090660,16423845,294912135,6,67008,128012,320021,1536023,192036,384037,7,127123136,127324748,166639316,357170015,17490597,118232870,15152551,93389060,7,40128,140813,25620,115223,537624,153636,192039,5,217933639,32721677,28648980,6005526,23290022,1179648131,7,299712,1664012,1856021,1536023,2496036,384037,2304039,7,37358272,4865548,294631382,57780248,84939812,183069413,199823143,442368263,7,107328,544012,448017,2688023,864034,480038,384039,7,80209297,869248660,938674389,191902436,130320805,383691110,190636775,172032259,7,68928,768007,128012,320017,576023,384024,192039,7,71386432,72386252,81081748,218947044,183964325,248307622,240147751,24576264,3,3904,128009,64013,6,643168327,324655309,145401618,1059749335,3361124,108498342,44236873,6,48704,64009,128021,115223,115234,38437,3,34805063,19900068,50936807,24576266,3,3904,128009,64017,3,110700807,16677649,147429990,294912523,6,67008,128012,320021,1536023,192036,384037,4,450418775,35508132,80130789,52687143,24578060,3,3904,128009,64017,6,206830912,666180117,263185239,214814616,170173796,227223143,24577035,3,3904,128009,64021,5,364859648,319853388,564294871,194623974,280191463,233473037,7,46272,352013,256016,1152023,480024,576034,96039,6,139055821,42296660,147438564,9955813,322679590,140622567,47187982,7,14784,56333,48660,61463,99876,15397,92199,4,198761799,107460428,28581461,12148068,24577039,3,3904,128009,64013,7,169354304,217364689,84799444,283934551,102046820,247569190,31486951,442368524,7,107328,544012,448017,2688023,864034,480038,384039,6,42889868,381224791,32724056,152625509,58256806,150508583,1638477,2,2752,12823,7,126224332,437487888,436209169,313959703,109084005,105564838,35039015,294912134,6,17088,640013,448020,1536023,192036,384037,6,58591623,1655949,160727508,8195414,21232230,117015207,172036620,7,68928,768007,128012,320017,576023,384024,192039,4,279811797,18296152,12850725,58751015,188423181,6,274624,384013,64022,192031,64036,192039,5,242413959,842238090,382155543,58769752,89636708,73728140,7,6208,320009,128017,64020,384023,576024,192036,7,64773760,114012368,80248213,111102871,27757028,16612005,187925671,294914061,6,17088,640013,448020,1536023,192036,384037,6,138770439,132481293,171339231,35725925,130817126,40140583,73728267,7,6208,320009,128017,64020,384023,576024,192036,6,162002257,118522388,109540695,88785316,30433445,170533159,3317761029,7,684096,1280013,4160020,7872022,1728037,3840038,6528039,7,51204044,3150353,139895380,29165911,15583908,8264677,14433831,24578064,3,3904,128009,64013,7,215352704,840628359,178719629,271996178,1200809495,116091366,16851175,1179652619,7,299712,1664012,1856021,1536023,2496036,384037,2304039,3,285823953,37289637,171567335,233472265,7,46272,352013,256016,1152023,480024,576034,96039,4,45161613,55601636,99935269,105014439,10243,1,94,2,177410453,77818468,47186053,7,14784,56333,48660,61463,99876,15397,92199,4,79555911,89239117,13031128,73333540,24576145,3,3904,128009,64021,4,476523285,137336865,30864868,48723173,24576146,3,3904,128009,64013,1,242090135,10244,1,95,4,160456400,101734675,24294309,37076455,93393424,7,40128,140813,25620,115223,537624,153636,192039,2,19841892,92788454,294912083,6,67008,128012,320021,1536023,192036,384037,1,6201573,8276,1,97,1,70409638,73728085,7,6208,320009,128017,64020,384023,576024,192036,3,192321031,18024216,12320487,0,0,8,977159268,2022962277,6246532199,2346017956,654959974,3329070551,2254395686,2894870823,3,187755392,86420225,363496962,5,1524363877,2430207447,508934436,2105063717,3110500710,3,514918912,13174209,785903683,5,5667070551,53590570455,141740325,625625446,1127827879,2,251685764,115805441,7,2691003863,1765324261,4580431397,4547119398,1792977191,200132966,5905279398,2,874166532,2701253,5,83449190,14025614807,655526182,991369511,110434663,3,513161924,23520005,320129922,17,4105634277,6172176870,684794724,4889183077,6928167783,545215525,1082250327,1357526293,1544602916,851993895,2295748071,60340517,997644583,962423141,1649146214,731900326,197777895,1,301601985,13,6948860364,1799135718,516453217,2430506069,434803812,3142079846,3017442663,11514652119,1631299046,3232990758,954906916,2723981606,2282670503,3,337129412,67246981,94733057,11,27260289623,668045925,794133349,7504905126,4622689445,3258967525,710927910,401086757,520001830,1007524135,4473317798,5,25310020,16817413,150229184,61628161,965715011,8,16725766743,760259429,783049831,2455459301,5449012710,1639048741,754440484,232679783,4,46184581,304172096,79237953,274120579,17,2593735117,854921700,7898894821,1950712295,2699977381,85975821,5452804903,4968711140,810353745,6014272599,5374821735,2978559447,1959482853,357779749,2163677478,1350748455,6668372390,2,7395840,305428803,15,2200424913,43598316119,5039711207,1307460709,2843010151,1030194341,214713636,1437951447,1510647265,4286027237,544785894,707787045,1395288423,514988454,4546324967,4,175327876,18368773,122937856,142028737,3,5340943846,582875493,1255037351,2,235089089,479384899,16,75239892,11402424805,13995524582,8929833447,6749790999,1512227621,383890215,5924828133,6012150759,3233580132,721212517,3235894375,1407432023,1666070439,301541670,3477961126,1,95923781,12,4089790951,3435856977,2750477396,302171238,2747925607,2502206629,8363673062,628226340,585423141,504445223,2890066342,462957031,1,234194307,12,5081268711,2801300326,6866383781,1573102630,564032853,3691218276,5104678373,3005126181,3312809510,380791077,348440871,2122525095,3,328060032,58432642,740473219]
private theorem ok_17 : checkLeafNats false 21618 G_46 L_17 = true := by decide +kernel
private def L_18 : List Nat := [1000000,0,0,129162,8,15548069534246459626537,77869359617769963824187,115329942832696893318189,85224846600232233380915,98534544058962983545923,40714480055236318774402,111169390393423910978698,1808882951140148378994,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,1280073,5,20288,256013,64023,64036,192037,3840108,6,66624,128016,512021,192023,192036,576037,3840090,6,66624,512017,128020,192023,192036,576037,1408006,7,86848,64021,192022,480030,96031,128033,96036,512044,5,10432,192007,64021,64024,64037,1536009,6,21312,576007,256013,64020,192024,192037,768050,6,10688,192007,128008,128017,192023,192024,1536026,6,21312,576007,256017,64020,192024,192037,768033,6,10688,192007,128008,128013,192023,192024,2304003,6,4544,512008,128013,192020,384022,192036,133,1,95,142,2,71,97,206,1,97,151974,7,5447,28936,14476,13589,21718,5470,13604,150,1,94,145,2,71,93,25648,3,2752,12807,12823,1152097,6,21568,64008,160013,96016,384023,96036,20,1735492045,2163233236,21055594966,2385424863,10084995553,1856868836,10981339863,796005151,197903140,1709413476,1463145751,4117701982,433415519,8796415383,6584911327,2295510500,1214887838,579074021,198576420,207849765,2,30031616,33053953,49,245761152,6,66624,128016,512021,192023,192036,576037,4,275974798,344556501,160969111,217202783,245762304,6,66624,512017,128020,192023,192036,576037,6,10153152,62229319,233797777,209847636,249239255,28465182,245760065,6,66624,128016,512021,192023,192036,576037,6,623431431,121369488,178561813,586538647,645673503,258867941,245760066,6,66624,512017,128020,192023,192036,576037,7,29432128,651674439,218208652,515941588,317716951,517272152,116545892,81921154,5,20288,256013,64023,64036,192037,4,160408007,299807693,550316375,70319909,24577155,3,32704,64008,64021,3,107753927,129077137,16839396,24577156,3,32704,64008,64013,5,197617227,123331533,59166612,53306461,6316703,24578309,3,32704,64008,64013,5,89081613,412176014,113085663,52533284,11229157,24576069,3,32704,64008,64021,7,96606400,349843399,160293448,68011212,25229845,100854808,502013917,24576068,3,32704,64008,64017,7,124744832,285841863,158874568,28672845,35693908,315924567,50427236,24578307,3,32704,64008,64017,5,60237511,300808648,24198221,161709077,8910493,65536070,6,20544,320007,64020,512023,192024,192037,3,212104263,1366033,26686436,425984071,7,393024,1088017,1600025,192029,1536034,128036,256037,3,12829534,191011743,7320356,8328,1,89,7,112299392,140081868,114646996,98608214,205682911,14285025,744356,425986312,7,393024,1088017,1600025,192029,1536034,128036,256037,1,21186206,49152261,6,10688,192007,128008,128013,192023,192024,6,228055559,60156744,56867217,11442516,22166295,12830052,8323,2,71,89,6,58876032,447096267,330332815,206037015,374068504,397847007,73728264,6,31552,64008,32012,96017,384023,96036,7,139498624,12668808,40506829,83512917,19549334,222562526,57997860,49152259,6,10688,192007,128008,128017,192023,192024,6,54217664,293727629,76098262,401111838,69433377,69704420,81920265,5,20288,256013,64023,64036,192037,6,386438279,313773389,6785428,631342295,73051933,126652965,196608074,6,199488,256016,64021,1152025,384033,192036,3,24553438,90901087,36888100,245760267,6,66624,512017,128020,192023,192036,576037,1,95446245,8716,1,89,6,184558297,65800605,181211230,39183391,59511393,33657572,245762061,6,66624,512017,128020,192023,192036,576037,7,62564416,677026247,876647500,608715536,170926295,780522717,162709285,245761036,6,66624,128016,512021,192023,192036,576037,6,515294407,1304737165,1959967761,1241395221,1087852759,292639512,73729038,6,21568,64008,160013,96016,384023,96036,7,23626048,466610759,19338444,48507540,171799831,141806296,28123237,10255,2,71,93,5,142144519,170712908,25759701,121523870,6961445,81921040,5,20288,256013,64023,64036,192037,7,171318016,481649607,93157064,151546321,54955157,166411863,259428632,73728525,6,31552,64008,32012,96017,384023,96036,4,430064727,271280030,9388447,128415716,1638478,2,2752,12823,7,44378248,244096268,160388688,95723668,134700829,34100382,250203170,8327,1,93,5,135649863,139745935,234386263,165929566,13212068,49156621,6,10688,192007,128008,128017,192023,192024,4,93823251,263904277,255759703,372391135,24583182,3,32704,64008,64013,5,112298631,23630540,48655445,142002775,45092965,65536141,6,20544,320007,64020,512023,192024,192037,7,67444416,54349645,87189205,142035159,132454296,14554148,43676645,10254,1,93,7,48632256,249346759,26194637,30750868,135350551,88167896,47644453,1638479,3,2752,12807,12823,1,30740556,65536268,6,20544,320007,64020,512023,192024,192037,6,157715079,207184011,564155023,202645399,271547741,73828126,147457028,6,4544,512008,128013,192020,384022,192036,3,126875975,95560271,166706391,81922065,5,20288,256013,64023,64036,192037,7,209963392,389804231,196717709,25671317,441984599,148635864,48238757,12812,2,71,89,3,569139983,4159444,78308957,73728529,6,21568,64008,160013,96016,384023,96036,3,101523591,23439629,34515557,73728266,6,21568,64008,160013,96016,384023,96036,4,52809352,59350923,258064663,113953887,49153039,6,10688,192007,128008,128013,192023,192024,4,134167623,270015692,17385877,47995045,10243,1,94,3,59444181,107999,28684005,9724931,7,5447,28936,14476,13589,21718,5470,13604,3,291468359,77485985,115234533,10258,1,97,3,76455767,64464740,8077861,245760146,6,66624,128016,512021,192023,192036,576037,2,64235935,15851813,8275,1,97,1,156643813,8724,1,94,3,43204754,33187492,31529573,0,0,5,5644395991,3232785893,2238883812,1144670501,3927615845,3,259505024,117409026,796221571,6,450384996,4084020695,991307236,4980397541,70301988,2086824229,4,5907204,512720448,25949505,74570757,5,4829565406,18129335767,6213354980,3125196261,2102061413,5,31488068,437577030,8633089,19853954,361874055,4,22179366359,8855709157,2063943973,584690021,3,656469062,287338565,61926531,6,2550502757,5871654359,779322852,2616072036,3001968933,5284481381,2,765337990,135597184,15,9521050078,2332750559,5623006163,926532567,18957485023,7437886686,3893687583,736241124,767387236,2233616228,2313189279,1700951972,1175693412,288401701,674130277,3,104229830,143729155,629109511,9,4339184076,5641449941,1801278308,7609103205,416724261,12756342231,6976046565,410626340,19020069,5,141570756,736129030,1565633,290017669,83953987,10,9917433055,2054530399,2468300247,3108333017,15553086942,2499429857,5283444197,234887460,2220353829,4142700901,6,97026820,162166470,37833856,89475138,85320453,119072579,8,343245655,7093678999,1109628004,2232366559,3868673508,4668335589,35760228,65423652,5,120630726,160769600,42735105,23776962,550003459,13,1684546004,4817363414,16485720542,20619248095,2558652897,447599076,1236800292,1191744350,285713509,12628309470,8567453214,654931876,1315297573,5,86406276,42925056,54798146,115287429,364473927,15,3375518174,11057935311,8971412575,1569883236,374568222,1652356439,14285178327,5651129816,7456724452,9835927013,4337436516,3682822052,4848109668,206846245,4042602853,4,379450118,60997890,65864259,298063431,5,3542042071,3550971364,1688716773,138868580,300288357,3,299993728,183580801,41091975,14,6394601939,7446663638,10909880798,32097554911,1846530532,1677955806,4423881503,10985309279,354112853,4766123351,2596398437,6131205598,4059441060,5084387300,2,54494466,426281223,11,8321888719,1705292247,5828534749,4104020446,14035354580,1573147748,616441316,3416450533,545610020,1794181413,666229093,2,40421444,23309570,9,3106632149,8118968799,2554405733,4329780575,1945626071,1100322277,1778620324,1982028069,3106040165,2,314466176,140025927]
private theorem ok_18 : checkLeafNats false 21618 G_47 L_18 = true := by decide +kernel
private def L_19 : List Nat := [1000000,0,0,104848,8,1835902631549055466636,47230221655072538219761,31197238247918468500573,62582142198264948964929,112715852074435089581207,39661075799418510654535,92867071025176051334252,115148207422872683070591,20,1408001,6,132416,128007,192013,64029,64031,64037,2816018,7,260544,256007,448017,64025,64029,128030,128037,2816036,7,260544,256007,448021,128025,64030,64031,128037,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,1408006,7,86848,64021,192022,480030,96031,128033,96036,384044,4,3904,192007,128009,64021,384009,4,3904,192007,128009,64013,153612,6,5696,76807,102409,12821,38430,38431,22272050,7,979776,5376007,1088012,1856017,4416023,2112037,1152038,384026,4,3904,192007,128009,64017,22272033,7,859968,5376007,2624013,1856016,4416023,2112037,1152038,3840003,6,76608,128013,320020,768022,192036,384037,133,1,95,142,2,71,97,206,1,97,3840038,6,46656,512012,320021,768022,192036,384037,150,1,94,180,2,71,89,21,4608033,1900957733,6768886241,497935205,122881111,623420513,1431020645,4195857758,6824510815,1436878239,7990642141,12507059681,4667512417,6142821989,1168283492,2164606884,413165478,1529251942,205637925,173721957,2421090662,2,28977664,57225025,46,24577152,3,3904,128009,64021,5,156526855,280435913,49791374,256121749,374005657,24578304,3,3904,128009,64017,2,317458193,391218967,24576065,3,3904,128009,64021,6,803235655,570246665,436615758,3728981,733128089,215318559,24576066,3,3904,128009,64017,7,135795968,89214023,148848145,115733652,53695585,126183589,90533222,24577154,3,3904,128009,64013,5,453453127,316495885,603876119,23193701,20439718,90113155,6,132416,128007,192013,64029,64031,64037,5,66342023,67531853,103741469,176467871,94460837,90114308,6,132416,128007,192013,64029,64031,64037,7,32392896,65213065,79491981,167755920,234174807,52677988,18143654,180224068,7,260544,256007,448021,128025,64030,64031,128037,7,100379648,53249031,36205973,283247069,83038814,81713893,7555302,180224067,7,260544,256007,448017,64025,64029,128030,128037,7,119771008,262266567,17087312,38791252,364933399,61288671,29771237,180226309,7,260544,256007,448017,64025,64029,128030,128037,6,428090567,75667605,243270486,421075033,829662,305547743,8192070,4,1856,64007,64009,64023,2,225646599,15609702,5242951,6,5184,12817,12825,17949,10273,5156,5,41669837,126075094,114806943,3590049,134688101,8328,1,89,7,146109952,45909457,185752850,100813206,29037791,169208993,127700325,1425408260,7,859968,5376007,2624013,1856016,4416023,2112037,1152038,7,408681927,161154761,151990609,36795093,172154462,391992031,31174945,8325,2,71,89,7,46989312,180804359,99083021,101500113,154977119,14144737,92422437,491520073,6,242496,256012,640017,2496023,576036,192037,2,25854417,17455269,491520264,6,242496,256012,640017,2496023,576036,192037,7,156691079,784319184,803622481,74341397,107735521,17060580,1537317,1425408261,7,979776,5376007,1088012,1856017,4416023,2112037,1152038,6,91471616,115539025,77727317,73011286,468400226,147621669,24576266,3,3904,128009,64013,4,199011719,40315209,281647501,606840535,196608075,6,199488,256016,64021,1152025,384033,192036,3,21936583,521685,10745957,24576268,3,3904,128009,64017,4,550993234,29158692,9247461,58109670,8717,1,89,6,76132951,282343577,208641437,189202846,266520417,160778533,24578062,3,3904,128009,64017,7,212830144,167395975,73319817,216998416,103213461,202366679,86371046,24577037,3,3904,128009,64021,7,274302592,367132423,110761741,200477073,448563799,115638373,34910246,491521039,6,182592,1024013,640016,2496023,576036,192037,5,362644999,343620681,7679117,130295250,122899101,10256,2,71,93,4,275181447,97243093,327953694,4975334,24577041,3,3904,128009,64013,7,194346112,51472391,76297612,4873237,138292182,136927838,46956901,491520526,6,242496,256012,640017,2496023,576036,192037,5,46724309,591810647,173578334,225035361,29913510,1638479,2,2752,12823,7,60732544,9378637,88133715,73672148,363402009,5586209,72531300,147457166,7,243008,192007,832009,128016,64021,384023,192038,3,46689557,75648991,36791461,8327,1,93,7,16155584,77374919,55711633,28806484,40734813,115930462,19200485,1425412622,7,979776,5376007,1088012,1856017,4416023,2112037,1152038,5,261244117,331613721,48367070,154081823,141329829,90119183,6,132416,128007,192013,64029,64031,64037,5,171367367,66090762,122695765,149022487,12790169,8192142,4,1856,64007,64009,64023,7,325329223,62100361,89203917,240517584,142110353,352819415,33335270,10255,1,93,6,131486855,369880521,63345745,144340178,117477911,14582182,1638480,3,2752,12807,12823,3,21498133,10242465,18632230,8192269,4,1856,64007,64009,64023,7,384222471,109611596,138933711,165032913,38981527,623005469,164951781,245761027,6,76608,128013,320020,768022,192036,384037,5,119832017,99018519,12373924,76476645,44075814,24578066,3,3904,128009,64013,7,145962880,580025095,644672969,230889485,115503893,735624087,13308774,12813,2,71,89,4,109497361,163437527,4854173,100837157,491520530,6,182592,1024013,640016,2496023,576036,192037,4,25730311,40437261,18458446,201440223,491520267,6,182592,1024013,640016,2496023,576036,192037,1,90309669,1425409040,7,859968,5376007,2624013,1856016,4416023,2112037,1152038,4,92958599,84074837,279610718,46335334,10245,1,94,2,284487305,83061414,245761029,6,46656,512012,320021,768022,192036,384037,5,224715591,28460617,22790738,45831703,3003366,8723,1,98,1,11899877,0,0,3,590550117,165144550,5597100129,2,138650434,995004291,3,3653747799,3306272215,10330322911,3,205883844,432655488,65684037,3,9434124873,42872206807,1451431846,5,39934022,145268743,509938628,2886405,76876995,3,200729062,3984291287,6230464422,6,28352071,355395076,152294786,30945729,96028677,292361091,7,453150167,5182739937,2630620644,159672165,686901094,870676385,66713574,4,343881799,220534084,10212162,81171649,17,3014939109,259445222,786743909,299066453,2422629606,1955706206,898680161,2390275429,913896806,3714684319,3107694039,3442128485,3977156513,6516819877,16085796833,3759908837,3084609510,2,284382660,57003329,12,3375292885,10389754334,1222373862,8604144230,4103103329,132023206,4402988117,3011651031,1844582302,24146008033,11694229605,298686886,4,24096391,608790340,360363520,73004289,8,5203207519,5718177239,11220817374,2991232865,1325840286,1292195749,4348086239,1907525605,5,195283396,170410944,122932097,23247621,534206979,6,3438469797,8748639710,11969025505,1504364005,8151152542,10277836709,7,57987270,67427908,222556544,172061890,27024705,19654533,1120925059,15,4506321374,1443365343,2715070945,10878853605,3742425702,800572326,13993657505,8120292823,2707371486,5236487653,1264199142,841918054,937711462,1060730982,1767856485,2,101449792,158020805,13,666288737,6833435735,4639417433,385520733,4956505185,6241535447,3115943393,2120213989,7632103014,7686674341,6166304678,6097844581,79436134,3,657974084,29266945,875802307,1,9226896865,4,46233734,238309892,268589122,509736451,13,5627675093,15285555679,5341503969,18882146789,3740861783,864515429,604874086,2673915351,15889163749,18429781925,8970344422,1482365285,1770060134,3,179068422,157559684,55600131,8,8969572830,7560069605,931620326,1378494310,1290340261,256571302,1588611169,2268621157,5,85899392,258931906,41076417,67503237,87138051,13,4396360149,4282479177,6821749335,2825409117,17999303265,7847396383,2372859041,3078362453,5053531487,7688619479,9502406497,6637533158,805619809,4,8989124,11822208,100301061,439386819]
private theorem ok_19 : checkLeafNats false 21618 G_49 L_19 = true := by decide +kernel
private def L_20 : List Nat := [1000000,0,0,112217,6,21968648492343617268796,34531458497033446878257,43191717771527286752328,90844593650322341200983,102611966920938171188311,120320386011102309303438,22,928001,6,88512,80007,144013,16023,48037,16038,2784018,7,260544,240007,32012,464017,48023,144037,48038,2784036,7,260544,240007,32012,464021,48023,144037,48038,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,2688006,7,188736,224012,32017,672022,64030,160037,256039,384044,4,3904,192007,128009,64021,384009,4,3904,192007,128009,64013,768050,7,21312,240007,16012,112017,192023,144024,48037,384026,4,3904,192007,128009,64017,768033,7,21312,240007,112013,16016,192023,144024,48037,3840003,6,76608,128013,320020,768022,192036,384037,133,1,95,142,2,71,97,206,1,97,3840038,6,46656,512012,320021,768022,192036,384037,150,1,94,128120,4,1856,64007,64009,64023,29184067,7,230976,2432013,2240020,3072029,3648036,384038,1920039,2304012,7,102208,960007,1088009,128012,192021,384022,192038,145,2,71,93,19,10500575687,1027953109,8668238296,1415389668,7783956967,2927870807,535335781,321967142,4178719909,1279366502,1429501287,9579001317,6061901287,1273763751,547809573,236362085,1414474087,49719718,220879271,3,29755520,34772737,655426,48,24577152,3,3904,128009,64021,5,329156430,68364496,176352661,320143575,35553830,24578304,3,3904,128009,64017,4,191833927,246299281,659606866,367183959,24576065,3,3904,128009,64021,7,347968,859730375,719974409,27317517,376798229,230979415,260454246,24576066,3,3904,128009,64017,7,102727680,84604999,181420681,202807569,140356052,128788694,268640280,24577154,3,3904,128009,64013,6,352429767,17888905,200931341,97816402,556839703,120319320,59393155,6,88512,80007,144013,16023,48037,16038,4,183885,25545949,49166885,90796262,59394308,6,88512,80007,144013,16023,48037,16038,6,101896263,82878416,99495958,105547679,57389477,149138535,178176068,7,260544,240007,32012,464021,48023,144037,48038,7,107114368,416946439,47995021,46298069,401396951,244813085,52087077,178176067,7,260544,240007,32012,464017,48023,144037,48038,7,117606336,325460487,131990477,95105105,432848663,249357976,61444133,178178309,7,260544,240007,32012,464017,48023,144037,48038,2,284252487,16546465,8192070,4,1856,64007,64009,64023,1,58727175,737280071,7,905024,256009,1024017,1088020,3072023,192036,1152039,4,45779917,130404383,51922725,33934438,25600136,6,1792,16012,32021,152023,32038,8039,7,158822720,24343057,249147218,137540950,241793317,25345894,60349159,49152260,7,21312,240007,112013,16016,192023,144024,48037,7,588192967,42140361,96429645,547945746,255399575,188244120,1643750,712704133,7,49344,4800007,640012,928021,3744023,96037,960038,7,119484544,49222791,227011402,4436881,183653458,111524449,31345766,491520264,6,242496,256012,640017,2496023,576036,192037,7,116425216,84682257,89889429,303994006,73599576,183827429,25338151,49152261,7,21312,240007,16012,112017,192023,144024,48037,6,72804928,173890644,205386072,519269663,136042789,123429415,24576265,3,3904,128009,64013,7,25759936,313958791,577392201,142912205,55633876,590018519,87933734,737280074,7,934976,256009,896016,832021,3072023,192036,1152039,2,17313253,20173607,24576267,3,3904,128009,64017,2,20870820,61769445,25600524,6,1792,16012,32021,152023,32038,8039,4,472108887,212819301,46657190,87259175,24578061,3,3904,128009,64017,7,145070656,358776583,141631689,95685136,348576469,563891031,50568870,24577036,3,3904,128009,64021,7,203575936,849385351,377344842,215142033,725034642,786995607,366573208,491521038,6,182592,1024013,640016,2496023,576036,192037,6,661110599,63947149,38247634,91288535,66841752,23154404,10255,2,71,93,4,392691079,21773068,137670933,24218343,24577040,3,3904,128009,64013,7,145669120,349664391,125053837,41892501,166047831,57315224,68167717,491520525,6,242496,256012,640017,2496023,576036,192037,5,449824407,162998430,172220261,5492774,3807591,1638478,2,2752,12823,7,55862464,40262665,105234188,12474641,101914520,268280413,70627623,8327,1,93,5,174263431,17819601,225346898,39949988,3146021,49156621,7,21312,240007,16012,112017,192023,144024,48037,4,315429525,198033943,44061862,88286439,59399182,6,88512,80007,144013,16023,48037,16038,4,270955529,625429962,84257237,228173527,8192141,4,1856,64007,64009,64023,7,93036544,113419271,60156877,14927954,160827671,369458328,8739173,10254,1,93,7,1681536,562827463,171067981,65068628,153454551,14977189,10247142,1638479,3,2752,12807,12823,1,16454983,8192268,4,1856,64007,64009,64023,7,436323591,212505484,139694097,201351060,422495639,188144229,40879910,245761027,6,76608,128013,320020,768022,192036,384037,2,104205581,78310693,24578065,3,3904,128009,64013,7,158532608,294934151,135933897,297208397,250323157,235079127,68156390,712708620,7,49344,4800007,640012,928021,3744023,96037,960038,4,131956817,87023191,35741350,60179239,491520529,6,182592,1024013,640016,2496023,576036,192037,2,33784263,28735437,491520266,6,182592,1024013,640016,2496023,576036,192037,2,108185317,63018790,49153039,7,21312,240007,112013,16016,192023,144024,48037,3,152190471,23986826,86069516,10245,1,94,5,166256583,287713545,19724426,48317717,1496422,245761029,6,46656,512012,320021,768022,192036,384037,5,650580423,425126409,284414474,44661457,52031974,245760274,6,76608,128013,320020,768022,192036,384037,1,407513417,24577043,4,3904,192007,128009,64021,2,6949457,72779237,8323,2,71,93,5,9635712,106432007,148424210,103291287,4843878,491520084,6,242496,256012,640017,2496023,576036,192037,2,29414673,8705637,10261,1,97,2,11163145,89750756,0,0,7,1189827239,6036735077,1419420774,812103127,621168103,499697958,577165670,5,7636931,53011076,372933312,168734657,16535810,7,11322712649,2419143255,3943032165,2048574935,119036262,1265260903,219339175,4,240896517,2791619,212194944,283580225,1,35547784663,3,276035077,19466627,235405124,9,3188351463,5202842199,530203239,2040107943,348206439,7700489687,2786440679,210433575,669329702,4,483302469,292352448,32834817,134539266,3,8369525335,2829891031,2649925095,3,551455557,145139713,235966338,20,2257760293,262627366,6931890654,11271643621,2194039270,6840087397,1147994982,482813013,1034704149,435795238,651605287,188958119,15799645669,1348498918,394360357,170403751,7975110629,123726181,426178982,304269799,1,266981636,10,3537474005,47252419154,4016603735,1694913124,511271525,358962020,3868181412,31040871,4625606103,646650343,4,683409605,95962563,63716932,124245953,11,6806606311,938488407,4632560231,739709861,680785063,3124557157,1064867174,11489793495,5296395751,3452332390,387119527,5,22790597,105216707,191605252,156048512,259615745,6,6626419273,3372123217,2341155941,3167716,5273753509,614799717,3,88420036,223708224,94125761,12,19037577686,1832092132,2648707557,9935974887,4315013797,594728039,1255130469,4953949655,4711130597,56866278,8250025447,1834580326,3,10782848,397288769,15928578,12,10538357221,302334439,2511495847,683791441,2648941669,1152148582,3018994791,13541213655,9262814692,914077990,1958676775,6080416101,2,298691525,109620420,5,2392855013,1376019943,319387942,1286818149,689654183,3,254311044,146331008,49475650,18,4454924749,522301904,35911234006,9899143647,6828487141,4327379431,611238503,4649304869,1345758309,5202723942,1065661543,2657625255,95061333,2327582039,2726565349,2459960807,1014905126,3000301925,0,10,1932104145,6341083621,3104727526,1810944487,5549105751,639267687,274203749,386864421,2600666596,856918374,3,76725632,127106945,103161154,13,2736882128,724054485,10391863781,2406363623,7762993751,862102118,5947257765,46080934,1457673127,285615141,1411167590,332584407,539277735,2,305196032,237549442]
private theorem ok_20 : checkLeafNats false 21618 G_51 L_20 = true := by decide +kernel
private def L_21 : List Nat := [1000000,0,0,128309,4,17101583909201206830128,50673011066861571494999,119584779995046299616400,86006503521950490061909,21,1920001,7,185088,248013,8016,72022,120037,48038,48039,16256018,7,1521984,960007,320012,2688017,896037,320038,128039,24384036,7,2281536,1440007,448012,4096021,1344037,480038,192039,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,6400006,6,326464,1088012,1952022,608036,96037,640038,1200044,7,832,200009,112012,224021,336022,24038,144039,9600009,7,155072,1600009,512013,192016,2688022,192038,1152039,19200050,7,758976,2816012,1280017,576023,576036,2112037,1920039,9600026,7,15296,1600009,1088012,1408017,2688022,192038,1152039,6400033,7,299584,128013,640016,192023,192036,704037,640039,3840003,6,76608,128013,320020,768022,192036,384037,133,1,95,142,2,71,97,206,1,97,3840038,6,46656,512012,320021,768022,192036,384037,150,1,94,1200120,7,28544,400009,112012,24021,264023,24038,144039,1056067,7,3904,80009,48013,80020,48029,192036,96038,7680097,6,182592,1024013,640016,2496023,576036,192037,21,2175963173,16411943393,1310344230,2239210597,3986498846,5611566422,3665323365,2249770342,2839397783,9830720926,8012793255,812549605,1035159014,6545110945,682313636,1068783719,1874516261,2650913126,3409983847,531999142,492882343,2,56309056,28245633,48,24577152,3,3904,128009,64021,4,673327445,309169111,142751398,98476519,24578304,3,3904,128009,64017,6,76437841,532758482,16720343,109869732,142279781,36066726,24576065,3,3904,128009,64021,6,41698633,115323274,135158741,647356129,204612134,306350311,24576066,3,3904,128009,64017,7,810836684,843692301,477609873,82983574,96829988,5532133,240733351,24577154,3,3904,128009,64013,6,134849357,24965970,287371351,297696925,42717413,16552551,122881155,7,185088,248013,8016,72022,120037,48038,48039,4,24003661,118067685,56640294,74249767,122882308,7,185088,248013,8016,72022,120037,48038,48039,6,49334343,88213461,269816031,108845217,63151589,22878374,1560576068,7,2281536,1440007,448012,4096021,1344037,480038,192039,7,153512589,1065124304,1040434705,241531223,93821797,17715494,35941031,1040384067,7,1521984,960007,320012,2688017,896037,320038,128039,7,171150912,18949133,13882388,120166423,15450404,145375973,46889063,1040386309,7,1521984,960007,320012,2688017,896037,320038,128039,4,149124999,248541450,65427276,79928230,76800070,7,28544,400009,112012,24021,264023,24038,144039,3,483601,16435169,50224295,122880071,6,133184,256009,320017,384023,192036,192038,5,87918861,60012822,77698015,7211937,33056742,68812936,7,1472,51212,89621,409623,25633,12836,102438,7,126016640,131800717,85435860,198892632,96329629,270811422,10189095,122882312,6,133184,256009,320017,384023,192036,192038,1,91013665,409600260,7,299584,128013,640016,192023,192036,704037,640039,6,73755463,286663186,82835030,164206305,42097318,84957479,98304133,7,6336,256012,160021,96023,96037,192038,192039,7,92962637,293816209,138365142,826927256,157454373,262668646,74587687,491520264,6,242496,256012,640017,2496023,576036,192037,7,137229836,755406736,749824465,27802070,24144740,110780453,27423142,1228800261,7,758976,2816012,1280017,576023,576036,2112037,1920039,7,159298381,693558548,795363285,398728214,359588,293552869,59672422,24576265,3,3904,128009,64013,7,288675017,150590861,237228244,204165333,371618583,119318488,95022311,122880074,6,133184,256009,320021,384023,192036,192038,1,34797797,24576267,3,3904,128009,64017,1,8056741,68813324,7,1472,51212,89621,409623,25633,12836,102438,6,1106385,392289495,134942302,83500193,138889125,115215206,24578061,3,3904,128009,64017,6,722512269,816110225,1087635349,497177751,160601638,227424679,24577036,3,3904,128009,64021,7,294649280,312642252,267609172,434462615,22501732,210391077,148750183,491521038,6,182592,1024013,640016,2496023,576036,192037,5,98299079,80919950,130319702,2215588,78007655,3735554063,7,1161408,1216017,1600020,4800029,3648037,6528038,7488039,4,11712711,72226252,113988885,21499678,24577040,3,3904,128009,64013,7,1248820620,1127578061,131256277,323241046,112946661,61411558,189761447,491520525,6,242496,256012,640017,2496023,576036,192037,6,141654092,20745941,418210583,114589985,17854500,8643621,1638478,2,2752,12823,7,86959104,101142156,47945300,50757911,60703972,30677413,45580454,92161165,7,139456,608009,32012,144021,96023,96036,144039,1,23066917,8327,1,93,6,26346957,128013458,105483158,5280420,99938021,17489639,1228804621,7,758976,2816012,1280017,576023,576036,2112037,1920039,3,333643861,214110437,136271078,122887182,7,185088,248013,8016,72022,120037,48038,48039,3,421508106,74953493,162469591,76800141,7,28544,400009,112012,24021,264023,24038,144039,7,68033344,22458316,119573847,526241816,16978980,38049829,134796838,10254,1,93,7,10633664,24033420,46052628,5574103,38701989,52831078,67674663,2457600079,7,4114368,4864012,928021,7008023,2400037,1728038,5568039,2,35068231,21629964,76800268,7,28544,400009,112012,24021,264023,24038,144039,7,7441856,383454929,12144596,294021975,145066725,91524262,53673255,245761027,6,76608,128013,320020,768022,192036,384037,5,38732625,196401426,23568023,3611364,33437669,24578065,3,3904,128009,64013,7,226828416,214951117,348096021,28364886,48686821,8213606,268084391,98308620,7,6336,256012,160021,96023,96037,192038,192039,4,151355729,68977751,166488677,9762086,491520529,6,182592,1024013,640016,2496023,576036,192037,1,46845462,491520266,6,182592,1024013,640016,2496023,576036,192037,2,115877989,30108198,409601039,7,299584,128013,640016,192023,192036,704037,640039,1,122431436,10245,1,94,2,109102101,25541287,245761029,6,46656,512012,320021,768022,192036,384037,5,260841927,37842058,26817297,33412132,16532327,245760274,6,76608,128013,320020,768022,192036,384037,2,25138212,11813863,76801043,7,832,200009,112012,224021,336022,24038,144039,2,25461029,33885479,9236,2,71,97,1,68246566,0,0,6,7844451429,4112921702,1963931095,1582389605,2463074663,1545353639,2,264071362,101137857,4,3339493961,3113563493,5038753239,93075879,2,262797760,909239169,4,1174721097,21149713879,3052476519,696707429,1,663935554,6,4563923543,7795054039,36051046,793622631,361683238,90954085,3,736163266,19591488,73543235,7,11885077079,2032588260,6555469927,489384230,614934823,490944870,1726835047,4,315060354,274437120,1051875713,118098691,16,1156592293,3546346277,357491558,9855847,84444247,1340486757,1577993382,234485013,1451001253,1360893350,10544072606,390125543,1767942437,1020311846,2036468071,1838750119,2,170749250,242489283,12,9842622933,2274812385,16297218633,5139608151,7091254180,5528892513,969253990,623265124,1940489575,7003744353,1686693991,834238756,2,788148418,141121985,11,13084017225,15483183703,24996016737,7190717326,758924629,4010964325,3259553126,13109032407,5687494759,65567078,393447846,4,127686978,41296640,134361025,211460931,9,10631201353,1615131729,649110629,486593639,3893196257,561518501,1383549031,578566501,40561062,3,93751938,564611264,222210819,15,434819533,25426510294,5109580262,1578689169,273310500,2832872529,2119763031,558003300,1567990887,7629288805,2672469477,14408337317,1129900327,2182429029,3502332263,1,180409155,14,12328624727,547693655,1659065438,1276757093,327754854,1202554022,26204255703,20549072353,5201139172,12555134885,190052646,7460788581,2330175911,839911911,1,616321282,4,9945272905,13037331937,634141029,111688102,4,78050754,497591808,236581825,104253699,17,22402781654,14520455649,7743316453,2033914342,6195270310,4506420005,2301912165,3313697894,1010603349,1550177623,7846270885,1764026279,2927130727,459073830,3539016037,1562802535,931760551,0,16,1032167889,6835204574,10901795301,2288603622,2725885009,2055025761,1780888676,2385036391,576160935,2130638308,126773157,1502890087,764545319,2150787429,604277094,205232551,3,107514624,181591233,140785283,16,113521104,3773526501,14427308617,3492459095,1148224533,10724811937,14850168159,439080294,605971815,3004736933,7782426071,99919972,6767327335,98760996,96795046,222656935,4,377464258,72522176,252689409,247546243]
private theorem ok_21 : checkLeafNats false 21618 G_52 L_21 = true := by decide +kernel
private def L_22 : List Nat := [1000000,0,0,0,0,21,19201,7,1792,1613,1619,3227,1629,1631,1634,128018,2,11968,64015,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,134,3,89,91,96,19244,5,1088,1609,3221,4832,4834,19209,5,1088,1609,3213,4832,4834,153610,7,13632,19209,12817,12820,38424,57632,19234,128012,6,10048,32009,32025,32031,64032,32034,102450,7,3648,12812,12815,12819,25626,25627,25634,19226,5,1088,1609,3217,4832,4834,48082,6,1024,16009,16026,8027,8029,16030,80033,7,3392,8013,24019,16023,8024,24027,16034,131,1,91,133,1,95,142,1,96,166,2,88,94,17969,7,4819,4183,5403,3037,1822,607,7202,150,1,94,25,2150551583,2110873634,3243115096,3414209119,3079431010,3235275672,20795405215,6283936923,33301718178,409974111,2402133344,13462959458,3334542745,1135785373,1627395486,348321311,2298328608,1193219618,14741493343,815326882,3503236827,1877813150,11317512096,253917090,68057120,0,42,24577152,3,3904,128009,64021,6,558597641,155497290,358062613,904415897,173560094,853426914,24578304,3,3904,128009,64017,5,449555273,289333521,491807767,587337368,402994722,24576065,3,3904,128009,64021,7,86787085,255997012,553158101,684781917,87254878,872172960,124509666,24578305,3,3904,128009,64013,3,38418775,480447960,772865309,24576066,3,3904,128009,64017,7,80363520,46702989,297923025,344245848,310112670,105721696,267051746,24577154,3,3904,128009,64013,6,115005897,247596238,381585303,131071832,685914461,658564194,8193155,2,11968,64019,3,31869336,203043871,242330018,1229956,7,1792,1613,1619,3227,1629,1631,1634,6,312787415,527355867,204070685,113903006,150629343,265021602,1231109,7,1792,1613,1619,3227,1629,1631,1634,5,412032727,102879512,225307355,587715167,183788642,8192069,2,11968,64019,7,118862656,143634253,47556241,443190675,61657048,318934877,181567074,8192068,2,11968,64015,7,212932556,596568205,1106725007,439994773,138327575,91271385,147914082,8194307,2,11968,64015,6,82630221,468726483,118099417,292033947,164568286,169101346,12288070,5,12992,64009,16012,48023,48034,4,153741399,363578520,744048990,341067362,24577159,5,3904,128009,64013,192025,192027,1,4032155,8328,1,89,7,1650752,1874431438,961218705,244138773,95257690,298931291,566712159,8265,1,89,1,172142231,5120261,7,3392,8013,24019,16023,8024,24027,16034,5,43543761,104856914,112739611,16263008,87674978,16384131,5,11968,64019,64025,64030,64034,5,111895959,92688792,328038619,372310878,88493730,8266,1,90,3,106462097,228124562,61161115,8456,1,90,6,94865280,156057289,56641105,248655957,151554072,99525082,6553859,7,3648,12812,12815,12819,25626,25627,25634,6,631817868,553251853,76867477,347227675,91753887,78846370,24576267,3,3904,128009,64013,3,416689353,10192786,591046178,24576076,5,3904,128009,64021,192025,192027,2,62007640,16784610,1228877,5,1088,1609,3221,4832,4834,1,191773,24576270,3,3904,128009,64017,1,365973073,8719,1,89,7,215531537,331104468,208362581,64097497,146585562,661488735,89748898,24577039,3,3904,128009,64021,7,265561536,469484425,186456909,372049620,131648792,533641689,690052123,24578064,3,3904,128009,64017,6,351338944,68209301,293472539,539997853,658408990,135794594,1235985,7,1792,1613,1619,3227,1629,1631,1634,7,6912000,460501777,1269658322,1051312917,142136858,301573789,27493090,24577042,3,3904,128009,64013,7,1531907533,1474536655,1008793233,1540370901,40328984,571324064,97385122,10243,1,94,2,114881472,33787808,9219,2,88,94,5,7497101,13452878,76625173,149022809,123665823,12307,1,96,3,11663561,161498702,8028952,1150993,7,4819,4183,5403,3037,1822,607,7202,6,24545997,37525144,252507355,78413405,77152095,141279714,24578068,3,3904,128009,64013,7,321065024,45536204,8526933,292773595,258700638,369125088,659119842,12289168,6,21568,80009,8012,24023,48024,24034,3,235830936,16201309,339282207,8720,1,90,7,85116941,534794772,862468757,9967832,43337881,85935771,293698402,6558224,7,3648,12812,12815,12819,25626,25627,25634,3,117536341,7634392,458133785,12288144,5,12992,64009,16012,48023,48034,4,106293528,54625693,280852895,285683170,9837584,7,13632,19209,12817,12820,38424,57632,19234,2,307569998,20735138,12811,1,95,3,90539282,30264923,11605282,12288271,5,12992,64009,16012,48023,48034,6,361683159,769583771,178907229,795318046,98798431,536715810,0,0,12,6076109397,4636300578,2549638485,3512898903,10377848152,2602214937,258586143,13898585634,2411824802,17276696283,5071328994,5481547938,0,7,577803345,29210797599,1198929442,15637886882,35401111519,18403268578,15848040610,0,15,1371476002,14690226761,13249028894,5014897506,859043157,2648208734,1300190562,3390551518,5464466968,6240179742,9552533024,2307483170,23202604642,16101689376,11826210978,0,10,70422562,21975818825,5964149346,2963063906,5105223000,182109538,850605600,3251443234,6304081570,15828879074,0,10,21210841673,3508851298,11579405406,784110882,1877325337,3526743581,13840885279,5413869410,4476913570,196274208,0,12,35344400969,6119744074,18455483018,7937708962,1456195031,5977974301,12850017890,7197521757,4933400418,5973452702,2634729376,3899840674,0,15,7193232024,16495592222,3031925845,1096324194,4847326552,4966937950,12156757410,12749350366,20685227544,52588738078,325211680,6046369314,57871562654,22501242786,5240125602,0,17,22173360713,39986688670,1450984287,3065926559,132572503,836441432,308774359,18602431961,12090320350,6009992728,11329586719,1745331746,1677240162,12808628126,33140226015,17310492642,6259407010,0,16,12043809353,4466905678,12044345954,3112452962,5317591950,22295757727,1217377361,16523105426,2388321570,593655125,20567487906,368973342,8067851995,9114560479,462690336,390150306,0,15,38346101321,1825337944,8533201504,2852954722,4385100693,3190215761,3124053083,775841119,3052602722,20069750231,5721069016,10273617503,490559074,256927394,1925384034,0,21,27626123849,25042256535,15983932056,1220899666,1344267106,505402453,7810929752,11173917785,4459652190,46644597906,20536439958,41497732255,8162567458,2347693474,21418800599,21160535512,4546659864,26131396315,15780853470,33452500703,7322281698,0,14,18133070409,37158670926,10041451103,10058138210,16979432290,1663165336,368874590,7951000731,267703639,268944856,4474463768,414025250,5982037723,21420328994,0,16,333582370,60420530761,2200330909,6897693343,1626645282,5066543966,24909001634,19438564510,3049202978,1467209047,1226241368,19438581207,4458731033,1784776290,256927394,13480986592,0,21,15201198665,2682475096,14959150162,565154903,17265489042,6994130072,19992204448,2798966114,7523509654,2432963995,14276789719,18665207262,4196820509,1955673819,5703685854,1105733346,379971426,2106218398,20309051295,4416710562,1591683042,0,23,845332514,26895041097,5011346006,5579846496,322560866,18386388128,22185301,3459913048,22346331487,4704310626,613832096,8700425687,5099210264,10882745945,2806531746,27971380958,511313758,662808418,5405644703,8263804895,4002047968,6086485986,4692666402,0]
private theorem ok_22 : checkLeafNats false 21618 G_53 L_22 = true := by decide +kernel
private def L_23 : List Nat := [1000000,0,0,0,6,52316389064612622986670,19959219501563844856851,96343309543501362938984,66804517173013027800409,39367133643500054349456,132208943515788571100354,19,640001,5,59712,64013,64027,64031,64033,1920018,6,169152,64012,256017,192027,192030,192033,320036,5,27712,64021,32027,32030,32033,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,576006,7,15936,32012,32021,96022,96027,96030,96034,144009,5,5376,32013,16032,8036,8037,4224050,7,78912,640012,64017,768026,960027,960033,192036,240033,6,10752,8013,8016,48024,24027,72033,131,1,91,133,1,95,142,1,96,166,2,88,94,150,1,94,198,1,98,1152044,6,45888,64016,128021,128032,64036,64037,225,2,88,93,209,1,93,19,8107336289,4825701,3381945185,42181477,16481018783,1851499480,862610520,1479808351,5798884760,1594144158,4911912357,12766098911,2135553566,185513509,902354654,7287035806,330852323,6229956581,2258905253,2,32968640,30332033,48,24577152,3,3904,128009,64021,6,102850633,552711758,35364821,46753175,1058226457,334983653,24578304,3,3904,128009,64017,4,57690377,175366738,848752472,190708709,24576065,3,3904,128009,64021,7,30451200,15523217,283583125,140765983,115957984,202039394,51807779,24578305,3,3904,128009,64013,4,73467145,762088978,573106529,1178277,24576066,3,3904,128009,64017,7,15764365,335023056,411725713,219362139,787359,382208544,33593826,24577154,3,3904,128009,64013,6,275865037,820640270,190285911,35874461,24228897,52500451,20481155,5,27712,64021,32027,32030,32033,4,38391710,132783841,10424164,6083813,40961156,5,59712,64013,64027,64031,64033,3,72290904,231505435,194516705,40962309,5,59712,64013,64027,64031,64033,3,58766921,106310798,338756063,20480069,5,27712,64021,32027,32030,32033,7,110724352,81183821,27986961,206560282,70422427,492473185,230884194,122880068,6,169152,64012,256017,192027,192030,192033,7,89411264,68161489,47000212,429568601,349225947,144157601,13429987,122882307,6,169152,64012,256017,192027,192030,192033,6,66779840,90104981,474019355,303773663,97833505,8249508,110592070,6,87104,352009,32013,672023,96036,96037,2,37584472,13513182,8327,1,89,7,694791692,836064013,552224655,60520341,96489174,285667938,14711715,15360261,6,10752,8013,8016,48024,24027,72033,4,206308621,43689687,35150424,12517089,58982531,7,24768,51212,89621,76825,153630,230433,38435,2,413127759,58879969,8455,1,90,7,622254796,570922189,780908559,381606992,65193622,179454434,1147427,270336259,7,78912,640012,64017,768026,960027,960033,192036,4,38106892,223723733,17767192,163649503,24576264,3,3904,128009,64013,3,117115785,35964301,482110871,24576265,3,3904,128009,64017,2,661584337,827300311,8714,1,89,4,5038793,69281297,483083223,27128997,24577034,3,3904,128009,64021,7,277634880,452617037,179538900,624216922,70829403,181329505,146768356,24578059,3,3904,128009,64017,7,600760457,1749519756,1094671053,721758164,994055513,1193544481,9231139,40967180,5,59712,64013,64027,64031,64033,7,34506880,17922313,200844236,7973076,61883927,174059416,13152482,24577037,3,3904,128009,64013,7,165440832,305686097,501965203,10515541,240228826,233258593,143114020,10243,1,94,4,11807053,126927577,33865184,88006437,9219,2,88,94,6,8504448,18427277,129042773,11701915,139789664,9993701,12300,1,97,5,328798857,36329677,142848727,156684952,263520357,24578062,3,3904,128009,64013,6,209746880,186142732,178556437,136116889,140988058,138513316,8715,1,90,3,40552658,269898583,99227544,270340619,7,78912,640012,64017,768026,960027,960033,192036,5,163968014,301849941,281736791,170578463,21740259,110592139,6,87104,352009,32013,672023,96036,96037,6,524265431,419661336,405009179,272605150,365876255,189293025,12808,1,95,1,3293797,110592266,6,87104,352009,32013,672023,96036,96037,5,268724119,439940699,65329309,714361758,392687457,1638476,2,2752,12823,7,22809856,39350601,87254029,117285456,392762714,444084318,28017123,9228,2,88,93,2,15667328,81590737,8719,1,97,6,63189194,97818316,18631317,21491800,97632160,169100709,58987018,7,24768,51212,89621,76825,153630,230433,38435,5,13359055,138868113,56314644,48899485,158490145,10252,1,93,7,83740297,139954317,97254292,144393301,73277850,27748067,16740004,8336,1,93,2,10368607,54298913,9220,1,91,6,91814924,171691729,8155296,102218785,14270691,7315941,36871175,7,15936,32012,32021,96022,96027,96030,96034,1,60098469,8721,1,94,3,187980818,129019617,2640868,10245,1,95,6,233177097,60051150,238472469,179191519,34979744,8970085,10258,1,96,4,135417161,26755598,84455896,15117221,8722,2,88,94,3,61660760,100751841,30923365,49152132,7,23744,64020,64029,32030,96031,192033,32035,4,67800269,46982360,125443293,13073119,15364622,6,10752,8013,8016,48024,24027,72033,2,72654881,7829925,0,0,6,2876990039,1647920024,7872591192,874731033,743220771,2554501025,4,143602626,171073347,289788352,121107140,5,11907899977,1050649681,2145199191,2968045087,10567436257,4,188534914,124731267,331138309,307160129,6,15094825545,5093446232,6618862488,12695205335,431351331,2641241637,5,84953538,156570371,121564101,196114305,537812420,7,1723503717,8288970072,3688052259,708609573,3221518053,4724778917,943311013,4,171387971,5858245,37507905,311603588,8,8068444823,21023744920,2755372113,4467541539,1051944869,32544801,203491426,2642270373,3,178878595,351709381,230488260,14,8487653961,3001844567,4197528413,1470313635,857707799,3787679263,4359570977,1318614753,394942179,11530057630,5374318561,856520676,2274293857,1869400229,3,78358018,130320387,38443716,8,7354278686,11559519198,8085673045,28038366744,44845409822,10358109733,22969391006,21348104101,3,89904642,511328773,91696705,14,6021849673,23006249623,2485613397,26081133454,16671638424,734119141,1664218465,8599848409,2243511774,425629215,2507273765,1313822629,16869750753,5076150373,4,382692931,58289925,10513857,444298116,7,781038153,1151652439,1056687185,382584355,756336357,717514657,4022728737,4,124764738,143170309,149776769,42860676,11,2419937880,1106899864,3040085073,4241913118,2445571493,2758297048,2317067805,901322275,3193493477,3193935969,1996490853,3,76193091,87084353,451754244,13,18760360521,19809841751,9866043992,1643774801,8211031133,101561439,1182786659,933778708,480126423,33066116568,2001491481,648464101,12618680225,4,124637186,257642179,151295045,500576644,5,23566168663,1259008920,865396645,335136741,59119649,1,202231490,12,5413532568,4359337055,435037283,3719673176,22761453016,4827956771,443504357,65632158,2450179999,2903963555,9496623077,3448354917,4,64954562,192478531,21237760,842077828,14,8229454932,4659627099,3158811864,2357573144,2421323294,3789948447,5495137825,7027820069,12467181281,17226852257,7354783653,6321559525,1450313765,496580773,5,48465026,37221315,54840064,45458561,129730948,15,1269212046,8103379989,19396965727,577475937,771507621,10062321112,2190210597,2071291621,7169877918,20916160417,7017510821,1820477407,1766344677,2521835553,1405184165,4,17718723,21395904,30978945,251059140]
private theorem ok_23 : checkLeafNats false 21618 G_59 L_23 = true := by decide +kernel
private def L_24 : List Nat := [1000000,0,0,0,6,119654913955620710470746,41168715286855483849813,58715746055540566967531,55805596353676468864510,91462444368647749158244,142001243527939420027943,21,640001,5,59712,64013,64027,64031,64033,1382418,7,126016,192017,25627,204830,128033,38436,51237,320036,5,27712,64021,32027,32030,32033,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,240006,7,10944,8012,8021,24022,48030,48032,24037,1382409,6,45376,51209,294413,153632,38435,115236,768050,7,25152,102412,64017,15383,199713,84516,107557,6912033,7,298176,256013,448016,384024,1920033,576036,768037,131,1,91,133,1,95,142,1,96,166,2,88,94,150,1,94,453574,7,158025,48140,8597,51486,103136,36131,134053,691244,7,24128,25609,32016,83221,76832,19235,57636,691226,7,24128,25609,83217,32020,76832,19235,57636,3072097,6,34368,448013,64016,960023,576024,192037,209,1,93,2304010,7,188736,384009,64017,128020,640032,320036,256037,21,556634145,9508713057,5712233303,1872720728,3537052644,417932323,335107169,4669031703,196654360,286770468,3967882593,591979875,4193404324,499848932,1427847070,675973091,1872824353,503801956,1826158693,203143395,1228925221,2,160531904,46546881,50,24577152,3,3904,128009,64021,6,611554249,289051402,407949717,752464407,277778851,30148452,24578304,3,3904,128009,64017,4,339156625,134407954,384235928,165207972,24576065,3,3904,128009,64021,7,183733708,51750285,262708693,29531414,325128927,12603361,18441251,24578305,3,3904,128009,64013,3,274534921,1040280786,279856225,24576066,3,3904,128009,64017,7,407230732,225631117,225713105,591649947,231677025,16248803,23972645,24577154,3,3904,128009,64013,6,183383433,227292301,686440142,398318999,358409633,40548963,20481155,5,27712,64021,32027,32030,32033,7,28150092,108458129,113502420,292632470,165977057,28931811,66997989,40961156,5,59712,64013,64027,64031,64033,3,53968596,114520342,30785573,20480069,5,27712,64021,32027,32030,32033,7,134126208,130474193,6477268,104879133,410367969,30911651,116770405,88473668,7,126016,192017,25627,204830,128033,38436,51237,7,132816960,34518865,45025684,109722265,91585246,477739233,48669093,88475907,7,126016,192017,25627,204830,128033,38436,51237,5,312998349,585615375,65668113,397696149,27130532,442368070,6,317248,1664009,64013,2688023,192035,576036,1,12520292,8327,1,89,7,132691904,161866127,128612817,16065429,217986454,74229667,107006693,442368261,7,298176,256013,448016,384024,1920033,576036,768037,6,618885198,20886741,191201110,162826527,3045219,28080612,131072131,7,50112,256012,192021,128030,512033,192035,128037,4,146049676,85775885,230821217,46458853,196608263,6,34368,64012,448017,960023,576024,192037,7,71413968,934045972,1008385173,88181656,179088478,19534753,61877221,49152259,7,25152,102412,64017,15383,199713,84516,107557,5,83572309,159499480,385533151,130289953,25655141,24576264,3,3904,128009,64013,2,424784855,28426200,24576265,3,3904,128009,64017,3,686737481,101002449,517293847,8714,1,89,3,327350551,10236318,65431717,24577034,3,3904,128009,64021,7,362182720,93184077,295028948,383484632,225235295,553471201,19182564,24578059,3,3904,128009,64017,6,281942400,1225621513,505385561,25973789,887943777,43631779,40967180,5,59712,64013,64027,64031,64033,4,553984,84335884,80997781,8995671,24577037,3,3904,128009,64013,7,908177996,485447504,488702228,552972379,459469535,414963169,150085156,10243,1,94,4,21571724,90690317,47836951,842787,9219,2,88,94,3,184087177,178726677,54487908,12300,1,97,4,84077321,22932821,28183779,76524644,24578062,3,3904,128009,64013,7,389625228,986045076,1282552469,614434331,353677409,61570979,29733796,196608523,6,34368,64012,448017,960023,576024,192037,5,259788682,17591701,229857111,4971160,115409893,49156619,7,25152,102412,64017,15383,199713,84516,107557,6,37511438,363707861,5421655,98421089,85044003,102899813,442368139,6,317248,1664009,64013,2688023,192035,576036,7,192161616,270973585,366737875,44531030,529276129,21906531,266374117,442368266,6,317248,1664009,64013,2688023,192035,576036,6,183261393,14884820,193939742,560358049,71278947,231386789,1638476,2,2752,12823,7,90550848,80398225,37358869,7061599,54048033,42869219,136039461,196609036,6,34368,448013,64016,960023,576024,192037,7,300800524,160644045,3740373,23496662,106237729,2024675,21137124,8719,1,97,2,471661066,69653988,131076618,7,50112,256012,192021,128030,512033,192035,128037,3,360535633,271957217,71938085,10252,1,93,6,54538304,151224585,1533709,118295959,13360291,48988580,8336,1,93,3,43164631,115312161,35052197,147463179,7,188736,384009,64017,128020,640032,320036,256037,2,28694990,34019736,196608273,6,34368,448013,64016,960023,576024,192037,3,17606039,137232417,47734373,9220,1,91,6,44814096,204383313,18830036,124115544,196599393,37811621,8722,1,94,1,6610962,10245,1,95,7,238325776,179700885,12203870,17161503,43724385,46242211,15495269,8723,2,88,94,1,29517217,131072132,6,68672,192020,128031,512033,192035,128037,3,24755149,315169106,101178902,147463178,6,177344,256009,128016,64021,768032,192035,1,24453073,131076621,6,68672,192020,128031,512033,192035,128037,4,36118357,573601,3084643,21673252,8276,1,89,2,4218211,9459365,245760078,6,389696,1408009,64016,768023,768024,192036,1,2653923,442372622,7,298176,256013,448016,384024,1920033,576036,768037,2,16316131,32065188,0,0,3,2477335653,232511011,524994853,4,44065920,113129474,172922049,1133281027,3,1712387425,69691491,79972579,5,57010624,12888004,486122625,132179781,1283473667,9,13645283913,516559971,21134665175,564590115,9031964574,6004918180,618006500,1377495076,1246939365,4,222469824,94436609,53788677,833726851,6,5131010647,5360407137,5083420580,1840281636,450336997,214333733,5,64221312,193447364,74966849,134006981,328589315,7,1528476771,441296228,4947264983,818423329,1955972643,3949938789,234510564,4,180040452,458270465,14952517,909543107,12,14613897801,1636107349,3037938787,845325668,346465765,4970653598,3850008484,550811684,6239791201,262088803,3439564901,292751589,2,180651840,312207875,14,13076398693,43823190689,6009647908,2591454293,2423194723,3133986020,8041153886,975627747,4826289700,17220876190,7654262692,10377168928,1246124132,1452443941,2,572932608,75677250,13,3032990281,542786135,1958441573,11631686305,21351097230,29504967576,2161919327,7410476385,572069221,14631941591,3455735267,432006691,1828067557,4,108671616,473051972,55132802,62053889,5,4082008663,5440299621,2596959768,12411746337,228403429,4,220906432,24077700,62420865,189912837,11,4833845906,1088640081,5662373217,4189332837,6856005144,5179836318,8247580644,666310756,82974948,1600178405,267450660,3,431779652,236299905,156374085,11,1412190871,33398772385,3158328419,4338361445,34237109394,627987799,8626439639,13130057176,1406965861,596236516,75471205,4,146398784,175971524,147762949,1116468419,4,845816421,112825891,7916578849,61290725,2,259842368,88680002,13,6706381385,8295170647,4240970527,963859555,7260357845,3133973848,3907655009,389760471,1449993764,181794718,7452669861,5277972452,86431973,4,40394816,107958532,198360965,425581379,16,40219429,907735889,7393014757,10280490068,2640323670,4821533793,1333580901,1924322724,517137944,1840596894,6682638244,1537718181,5947455588,5452789861,919202084,2371041573,5,98364224,152254404,3544193,169414149,229801411,14,1491612233,7773971031,4437947413,508138659,291480917,2952045912,24287708511,8067237217,238487459,940869600,1909823459,3466921956,104941795,800123109,4,102455104,61832065,266654661,547312131]
private theorem ok_24 : checkLeafNats false 21618 G_60 L_24 = true := by decide +kernel
private def L_25 : List Nat := [1000000,0,0,56242,8,100366666349864381455501,97301639472205207428426,101436251829741287425281,116634409461042953372791,22948639340015875958263,46739745185236763450792,15494349076915500098564,67250919751397537162259,18,640001,5,59712,64013,64027,64031,64033,1920018,6,169152,64012,256017,192027,192030,192033,320036,5,27712,64021,32027,32030,32033,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,576006,6,19776,112012,16021,192022,96027,48036,230444,6,6208,12809,12812,115224,38432,38435,1152009,7,11072,64009,128013,192020,576024,192032,192035,144026,7,1024,8009,32017,16020,72024,24032,24035,131,1,91,133,1,95,142,1,96,166,2,88,94,150,1,94,7750,7,192,777,524,529,1560,2336,1572,480050,6,14016,64012,64017,96024,48027,144033,2304010,7,147392,256009,256017,320020,1152024,768032,192035,23,2180665950,2181354134,21330653854,2579206934,16766571297,1873834787,870384420,7985939297,4211700771,12049830998,832529502,1649644832,3842376995,2313114977,31579952536,9079743907,1310275107,272770596,6463837921,1165797409,1947355235,3885574244,303241443,2,250506560,8227713,47,24577152,3,3904,128009,64021,5,78103369,387336014,404538069,367376343,229563107,24578304,3,3904,128009,64017,5,576350089,438418378,927324561,603824536,530231905,24576065,3,3904,128009,64021,7,271824777,17049804,446134484,705995797,4418966,163670627,36938532,24578305,3,3904,128009,64013,7,137411977,106376845,219997780,229690839,101374168,430371617,47460003,24576066,3,3904,128009,64017,7,50630281,178318092,168822480,352516436,123346967,561109144,158134307,24577154,3,3904,128009,64013,6,531525449,99692493,680408142,450611553,113854563,86058660,40961155,5,59712,64013,64027,64031,64033,3,47510545,74976982,415860641,40962308,5,59712,64013,64027,64031,64033,4,44903955,133050582,81772568,18242339,20480068,5,27712,64021,32027,32030,32033,7,1133956108,1141993933,7639444,29255126,346153889,11677283,51113572,122880067,6,169152,64012,256017,192027,192030,192033,7,23178956,1150528148,1069067477,33141846,47176536,135919777,57621412,122882309,6,169152,64012,256017,192027,192030,192033,3,84731405,285735263,288397473,24576070,4,10688,256009,64012,192033,4,11501969,17112792,189941472,227927649,8192071,6,8512,12809,25617,12823,12824,12836,2,244290198,33773988,1130496136,7,156096,1280012,1472021,4608023,384033,960035,1536036,7,591427084,451105168,576276500,153377878,196112856,196820833,35816355,15360260,6,10752,8013,8016,48024,24027,72033,3,26298262,238683679,19100195,221184133,7,99648,352012,352021,384030,960033,192035,96036,7,83649229,305284433,370321877,654108187,18723040,81449251,6602660,638976264,7,117696,128012,1856017,2688023,3072024,384033,576036,7,663307469,768695953,738225813,13166358,120714136,48292001,75502628,30720261,6,14016,64012,64017,96024,48027,144033,7,584727116,253403024,162065620,882896726,73004696,515313633,136742372,3072073,7,3264,4809,1612,6421,4823,4824,4836,2,23695702,39224472,1130496522,7,156096,1280012,1472021,4608023,384033,960035,1536036,5,58303957,375390871,191953761,6888419,63429284,24577034,3,3904,128009,64021,7,1830219600,2249023761,353290516,58644887,675236312,682469473,38015844,24578059,3,3904,128009,64017,7,1191555468,1303027600,1014501076,9893983,591974753,52429667,70154084,40967180,5,59712,64013,64027,64031,64033,2,189515018,101618392,24577037,3,3904,128009,64013,7,1143670348,510143888,989802836,1666326,1084019032,163005025,213453603,10245,1,94,3,17335568,66239523,38148452,9221,2,88,94,4,6501321,57645970,49602456,5783716,12300,1,97,5,273511116,32418261,124857432,124390432,42239523,24578062,3,3904,128009,64013,7,159809353,1233720908,632707408,959262548,789531224,59022368,121994787,638976523,7,117696,128012,1856017,2688023,3072024,384033,576036,6,89704268,79771729,131589271,173240152,120523489,144652132,30724619,6,14016,64012,64017,96024,48027,144033,3,364129237,508747425,5159140,24576139,4,10688,256009,64012,192033,7,87834324,205526229,409600600,322963422,115099231,322175073,127135204,24576266,4,10688,256009,64012,192033,6,338721935,254836566,20795163,147898974,596317985,192258532,1638476,2,2752,12823,7,233231117,291832465,370442453,315696471,418928347,278295774,81676961,106497036,7,24384,224013,32020,448023,512024,64033,96036,6,209071561,56435084,101253140,158489045,185677984,42012835,8719,1,97,2,186673034,19465891,221188618,7,99648,352012,352021,384030,960033,192035,96036,4,463398609,45822808,52857755,148638241,1130498060,7,126144,1664013,1472020,4608023,384033,960035,1536036,7,223401289,65801165,238396560,347334417,338671064,54466785,166222243,1130496135,7,126144,1664013,1472020,4608023,384033,960035,1536036,3,43470040,177819553,23645796,106496265,7,24384,224013,32020,448023,512024,64033,96036,4,77015821,15463128,101747617,10312292,9219,1,91,5,55003401,129038609,1368146,115264343,35719716,36871176,6,19776,112012,16021,192022,96027,48036,2,108870624,16749475,10244,1,95,5,270213001,27409164,264812560,45941137,260863585,12816,1,95,2,52212129,28060708,15364622,6,10752,8013,8016,48024,24027,72033,1,20814435,1130496081,7,156096,1280012,1472021,4608023,384033,960035,1536036,1,89591652,106496526,7,24384,224013,32020,448023,512024,64033,96036,1,42838226,49152078,5,70976,448009,64012,192024,192033,2,61484504,58564193,0,0,3,15062406488,4059498019,337836260,5,173247810,97919107,448544128,47396097,385862660,6,2994516580,3055113569,911062564,4270078051,2883250276,533022948,4,338959683,577575301,291177862,55737092,7,24185569879,594227800,770073688,11041486369,870512163,377043044,296368356,6,385096706,140822915,233985541,61405126,678286081,40719940,6,8559355224,5158635043,1953060388,2322090017,1616627811,2639186020,4,149990082,135947525,54130502,150663617,5,6427996760,8648570273,2824508888,2554512931,2420336740,4,438990018,58289027,141616326,208656964,11,10114011745,460444513,3021866069,1351828579,5883712664,9196184740,6273705505,1774638627,2626848292,13080082529,5158070372,6,12381831,44227586,44809539,933598533,132147398,137776577,11,11384099428,1038066467,4046763093,8453907544,650314849,3157431395,1684157976,2489034273,2576885667,4750247968,501807332,2,604825155,15330438,10,23547966026,11351695959,1603437144,557249444,2922743268,2482574884,1068558241,2865907811,2523080804,1686284516,4,484064770,454342277,196496518,220490500,6,8521974372,1393017496,1019004248,345888801,702314595,125814884,4,117107779,783815877,35408326,160896388,15,1867948689,2438980260,628970467,3989423191,1755547032,977159584,9111344545,9383204376,19794978337,3702412836,2863023843,26855495585,10104068129,13760944225,92055780,5,61030659,604197765,133667014,106054145,46561668,10,53785956951,13191128161,3998942308,1891468632,1705502113,14466897368,1084761624,16123782689,4514960932,16612399137,5,295445058,177060995,164760512,288684097,638914948,1,23030798369,4,164984451,7800128,847341125,84935748,18,5601264277,877589155,3752436388,6656336664,10509509409,1474315359,532718689,840266851,4332684632,34839094688,4548826595,7131825697,278660643,451491364,16932788128,63447619617,6669686820,261187681,3,163900992,47941253,1002640580,14,864023128,2342126673,6340154452,14394971227,423019620,1347515543,6388229272,79996193,22741808545,4543743512,1560147681,8186390625,330078308,796801252,2,127190405,48813892,15,1110794839,1195623012,22832436117,193533153,8632411363,3419284824,34740651551,870426148,3542693795,1737652195,24415246369,13501065313,164186211,684886243,2758662372,4,343361541,27447942,118447041,172806532]
private theorem ok_25 : checkLeafNats false 21618 G_58 L_25 = true := by decide +kernel
private def L_26 : List Nat := [1000000,0,0,0,0,18,2816001,7,266176,256013,64020,128022,384031,384033,64035,8448018,7,777024,1280017,64021,384022,1152030,1152033,192035,140836,7,12736,25621,6422,16030,3231,19233,3235,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,38406,6,1856,3225,9630,6431,9632,3235,2304009,7,59584,128009,640013,192020,384032,192035,1152036,640050,7,24256,128017,64021,64032,256033,64035,64036,672033,7,33984,40013,40016,48022,240033,72035,96036,352003,7,1792,32020,80022,24030,40031,64033,40035,133,1,95,142,1,96,244262,7,12625,39253,47062,56286,37665,32867,18660,177,1,97,150,1,94,2304026,7,71104,128009,128017,448020,384032,192035,1152036,512097,7,7872,48013,48016,128023,32029,32033,48035,20,5312709215,1385001569,2546352740,3098153825,1448346467,13273355167,2828252065,3904083107,1382057316,11061949846,2326414753,13947753951,13760198558,4104259488,5884676003,193243044,5427992548,281212963,7092807716,417306851,0,48,24577152,3,3904,128009,64021,7,4576128,924475593,166408976,29579349,710443479,201469465,1119538532,24578304,3,3904,128009,64017,5,16725504,1716703370,97627552,985929313,268736227,24576065,3,3904,128009,64021,6,514038537,277324176,121002517,891844382,115291679,20754976,24578305,3,3904,128009,64013,3,198093202,443434839,349327457,24576066,3,3904,128009,64017,5,260474129,166000087,211951262,102050531,216585892,24577154,3,3904,128009,64013,5,391264393,156601869,310017742,175739799,493547041,9012355,7,12736,25621,6422,16030,3231,19233,3235,6,27669193,134746514,171266654,75750623,97538720,48330083,180225156,7,266176,256013,64020,128022,384031,384033,64035,4,9820439,251647071,98948449,54328355,180226309,7,266176,256013,64020,128022,384031,384033,64035,4,400485150,444458783,175943715,413278372,9011269,7,12736,25621,6422,16030,3231,19233,3235,7,94604992,59517449,127935121,69458581,74822361,430163425,4529379,540672068,7,777024,1280017,64021,384022,1152030,1152033,192035,7,107067520,160223889,45104533,100216735,119947168,453195681,72023075,540674307,7,777024,1280017,64021,384022,1152030,1152033,192035,4,55074368,44623121,232127510,56661215,90112070,7,64832,640009,64017,256023,320033,64035,384036,3,15860641,69737251,218202468,8327,1,89,7,140354176,69649549,3719824,8637462,322922654,127453729,64405219,43008261,7,33984,40013,40016,48022,240033,72035,96036,7,9881280,463688137,474108429,163005333,502646301,95287456,22817507,57344131,6,27712,64021,128025,192030,192033,128036,4,90014857,13188311,31038233,36882147,1048839,7,320,2065,533,4119,1049,1057,1571,7,96813376,323408144,222735252,124081113,563069790,231180064,67689251,40960259,7,24256,128017,64021,64032,256033,64035,64036,5,131504464,211086869,162952665,780110817,87849827,24576264,3,3904,128009,64013,3,481192841,123596237,167038290,24576265,3,3904,128009,64017,6,196248521,138864337,556515410,95261792,34256419,360906596,8714,1,89,4,419013207,80557981,192715678,40000929,24577034,3,3904,128009,64021,7,333019072,290636113,301267028,298171421,962350367,428981409,346083747,24578059,3,3904,128009,64017,3,406105664,375346385,144683220,180231180,7,266176,256013,64020,128022,384031,384033,64035,6,216901513,168151184,378277586,147726877,140372771,512337572,24577037,3,3904,128009,64013,7,241671808,100699217,61523732,423182870,509909470,286186337,263972452,10243,1,94,4,147338688,4972885,440025759,148758049,12302,1,96,3,104647263,25948707,33458788,12300,1,97,5,36128896,405741465,395575328,202655011,657729508,24578063,3,3904,128009,64013,6,179234560,16546000,121718230,218438881,13886563,99115172,1049099,7,320,2065,533,4119,1049,1057,1571,5,250096974,518955159,455802399,45656417,135447267,40964619,7,24256,128017,64021,64032,256033,64035,64036,4,558864471,449051487,230087459,1132416292,90112139,7,64832,640009,64017,256023,320033,64035,384036,7,29135168,207079245,187087637,89397913,153347807,156318369,23519459,90112266,7,64832,640009,64017,256023,320033,64035,384036,6,163038484,23774877,808651166,126607775,801377697,115643235,1638476,2,2752,12823,7,53536960,331977,20040657,79611285,201449757,268956382,73017443,8199178,5,10048,32009,32031,32032,32036,1,82967521,32769036,7,7872,48013,48016,128023,32029,32033,48035,4,45038656,282392913,125391893,106045790,57348618,6,27712,64021,128025,192030,192033,128036,4,126938001,155463636,120068574,50041379,10252,1,93,6,203122065,284557397,4894301,557055262,195223777,32595875,8717,1,93,3,105833502,51319457,20705571,36871179,7,49088,64009,32013,96020,192032,96035,288036,5,244464270,90874448,66115999,3243361,56562019,114692621,7,46912,192020,256029,64030,320031,384033,256036,2,10316835,126772388,32768272,7,7872,48013,48016,128023,32029,32033,48035,1,21093965,22529028,7,1792,32020,80022,24030,40031,64033,40035,3,428508253,177027870,68948643,2464775,6,1856,3225,9630,6431,9632,3235,3,74352406,129766499,486846692,114688132,7,46912,192020,256029,64030,320031,384033,256036,5,214875799,58396317,145785822,58825631,152084065,8721,1,94,2,38949473,115337444,270336079,7,459328,2240009,128016,192023,768033,576035,1344036,2,19466787,153558500,32768527,7,7872,48013,48016,128023,32029,32033,48035,2,115913183,90666209,2,11526512675,192537549027,0,11,36663939657,11133104739,56529793636,16664294307,51008623524,1913058659,14561473892,4416234979,12316411481,13349669092,22769527076,0,4,15574132190,36442793951,4692383715,8865757156,0,14,18983293513,38217511575,724735075,21926012375,3489588702,6318441956,2198665059,16036399006,6439884707,13049690020,1199724641,765032547,573421795,7276943652,0,9,74670692,7948292771,103343459,5727753689,5496964697,3256006243,25853732772,7697504353,8300873956,0,15,6356378185,26577941079,4568322659,43238765156,11210277539,10195215441,4362622051,6423807332,1805673943,1164949091,4041312163,53253490596,13178230881,4106467,4364589348,0,14,172487523,3261047903,2137056611,3012011479,6900074084,21239031710,13135189921,17237878691,30432831396,23106095073,7360485473,2176751715,3366775012,17958115620,0,15,4594762403,12392416350,11434955876,1957336417,3622511971,10645579230,13225784801,3293820387,14610482660,29053798302,14839293859,68858464164,17868449892,899397859,164903204,0,19,18104355,26424074825,13099360842,4970811993,19817685604,3169976985,1339703971,53770584991,25608230052,2512647523,12527588823,8972719582,5251466724,2533598809,1928476639,3426396195,3903826017,57428196,3238947108,0,11,18522202697,4837778020,5238031267,362693713,440747363,1876506078,6254659161,15218550686,5188200355,1493600483,3500316964,0,15,5751661412,2056422481,504099939,819090723,16208676132,3109639587,1263859159,4402890654,7191164835,18550290399,11463391201,5209491428,14130374755,34028034148,836344035,0,17,30184084041,2754880087,31006511716,16384811671,1327080529,2520171613,30794851,301622548,8570496289,1847702883,15595369943,17000322531,58112488932,7022962785,1758955619,6324930788,21366176036,0,10,12541559396,7623885645,33751917476,128853027,2872165731,1342948835,13678905246,2962466913,1256720611,6181398820,0,16,12680622665,35604513380,3395683606,22729282966,11283215777,12953531875,47373059556,11001571230,7535548319,5370402721,13494097889,11200280675,42331908196,212355299,4784339172,5845936420,0,18,3138171985,3892040801,890684515,4169708695,6852953377,9931474276,6774793630,2798179747,831055713,4380374942,9667078049,13427189667,12497098719,6062708708,7217698913,6977079395,3006527715,5921106148,0,15,24706363977,8309903972,24233218980,1355777059,845624676,10462475865,1552459363,6376236644,31252043679,15794030497,18898286559,18671470563,61461755876,733161571,368265444,0]
private theorem ok_26 : checkLeafNats false 21618 G_61 L_26 = true := by decide +kernel
private def L_27 : List Nat := [1000000,0,0,3618,11,1834167477097075487869,106722032054545848255708,149373630133672762557703,110219059886295642850520,73448817263576741583992,110951942602345420997787,59075964206775066359301,64277050618810570454102,5552451039290600769146,85255411193584157574169,58711590455011207703573,22,2816001,7,266176,256013,64020,128022,384031,384033,64035,6144018,7,571584,864017,224022,960030,800033,128035,32037,128036,2,11968,64019,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384073,3,3904,128009,64013,1280006,7,64832,64021,384030,128031,256032,64035,128036,384044,5,3904,128009,64021,192032,192033,384009,5,3904,128009,64013,192032,192033,364850,7,16512,27212,17617,76830,115233,14435,28837,672033,7,32832,8013,56016,64022,256033,40035,16037,352003,7,1792,32020,80022,24030,40031,64033,40035,133,1,95,30886,7,2444,9811,5590,4190,2593,2979,357,177,1,97,142,1,96,150,1,94,384026,5,3904,128009,64017,192032,192033,384120,4,10688,256009,64012,192033,180,3,89,96,97,32012,6,1024,16009,8025,8031,24032,16033,198,3,89,96,100,21,747331614,4409061409,2275103326,4849746529,1149047395,770511461,20000617110,422564515,666202913,921264990,1429074974,5528577121,3371426915,23176675,14610482782,7018358688,1489491941,13192161312,17259956257,1819035747,1182132325,3,78291712,99928705,120299842,50,24577152,3,3904,128009,64021,4,1551560905,502639189,733370142,998308321,24578304,3,3904,128009,64017,5,447751249,232695063,89241185,48373859,60768805,24576065,3,3904,128009,64021,5,622305033,337297237,447751710,238438559,546962209,24578305,3,3904,128009,64013,4,694220233,348163858,6023645,955757665,24576066,3,3904,128009,64017,7,126059008,659640137,6778316,24449553,196291550,45019040,585684321,24577154,3,3904,128009,64013,6,73009741,538443470,219992477,34883103,572093793,105337252,180225155,7,266176,256013,64020,128022,384031,384033,64035,3,355689033,219633374,567605409,180226308,7,266176,256013,64020,128022,384031,384033,64035,6,114605264,63687701,59175639,171812895,90691425,51118308,8192068,2,11968,64019,7,63556096,31054349,1421553039,401678032,69901087,75669985,26763811,393216067,7,571584,864017,224022,960030,800033,128035,32037,7,74503296,131943693,115929872,809900254,251906977,43208611,176235685,393218309,7,571584,864017,224022,960030,800033,128035,32037,3,69595981,78508255,414498593,24576070,4,10688,256009,64012,192033,3,169416096,350460257,71326629,1228871,5,1088,1609,3217,4825,4836,6,46815497,70422285,132499154,106478038,123517407,26220580,8328,1,89,7,114804681,964088208,1017569617,32117012,125138521,114563039,62583395,43008260,7,32832,8013,56016,64022,256033,40035,16037,5,245311497,43882893,234813394,173753494,306620577,8325,3,89,96,97,7,197827532,449926928,483609105,238102038,180477406,39182305,29784867,13107464,7,4288,6412,19217,51223,12825,12833,19235,7,104771200,160205201,136026645,98126745,123699167,168661153,23870243,23347461,7,16512,27212,17617,76830,115233,14435,28837,7,64125568,17409420,351705872,106396886,641990750,106540385,114417571,24576265,3,3904,128009,64013,1,154106724,24576266,3,3904,128009,64017,3,177579793,33327076,104608613,8715,1,89,7,210814289,107909013,100963033,420252125,346117790,10772577,89700323,24577035,3,3904,128009,64021,7,240893632,65676944,300983444,51928669,345168862,500398625,63049955,24578060,3,3904,128009,64017,5,264071616,145384205,51733782,48372449,55984739,24577037,3,3904,128009,64013,7,179482944,714693321,535476556,33590865,722507542,494614750,531540641,10245,1,94,3,109908745,295140942,198933021,12302,1,96,4,44537941,19029408,9855073,4920933,12303,1,97,6,263306825,151480586,94905941,263555550,152495840,131476193,24578064,3,3904,128009,64013,7,152170880,114998281,176197644,65628497,410665630,523336864,382322145,13107724,7,4288,6412,19217,51223,12825,12833,19235,6,26443093,1806871,384943065,136351902,236477601,69484835,23351820,7,16512,27212,17617,76830,115233,14435,28837,3,200670421,159566681,84395039,24576140,4,10688,256009,64012,192033,7,996478351,298556304,121212181,214881629,144473183,55195041,89992163,24576267,4,10688,256009,64012,192033,6,72278993,192143511,431404446,535915425,69011043,184985380,1638479,2,2752,12823,7,74908288,74744400,49296405,163773149,625837406,156336033,80190755,2055179,6,1024,16009,8025,8031,24032,16033,2,88467857,15160161,32769039,7,7872,48013,48016,128023,32029,32033,48035,7,15670976,637799561,24363084,127357845,63820896,376672801,16228709,12811,3,89,96,97,2,99836625,235597217,8717,1,93,2,95719881,4102681,8327,1,93,6,62993930,112063953,22836830,9353056,13519777,43675173,990220,6,1344,1289,1300,6432,1313,1317,1,28164117,32768273,7,7872,48013,48016,128023,32029,32033,48035,2,151966305,45819620,22529027,7,1792,32020,80022,24030,40031,64033,40035,5,51131648,46282185,59362129,128050132,188365849,81927176,7,64832,64021,384030,128031,256032,64035,128036,1,193361632,32768528,7,7872,48013,48016,128023,32029,32033,48035,1,300302162,8338,1,95,4,1041161,31342231,55056793,71832548,8723,1,100,2,95296146,113799460,13107284,7,4288,6412,19217,51223,12825,12833,19235,2,72679905,38349475,49152131,6,10688,256009,64020,192030,192031,384033,3,42374297,397507038,101118753,1975301,7,2444,9811,5590,4190,2593,2979,357,5,106893777,53573716,43990102,93044513,14524067,10255,1,93,6,456409161,146889045,28342297,50932638,29513567,158390561,8725,1,97,3,341484042,6718174,21887520,0,0,3,10372555337,6756865495,4762793889,5,16644675,278590720,88250500,823011265,396802,2,2941151265,497125475,5,233615493,72378368,387190086,191556679,687415624,5,768877921,17209140695,5593294750,5052704673,714733667,5,283450051,148008773,46181252,39298689,786628552,2,3001915425,2247919715,7,37094656,142735428,180373377,313266182,36174343,10326466,219625224,5,2239677029,2428061089,2113103845,1371080803,640149605,2,89241729,451325192,12,1489609893,24936482206,3615876961,129656675,25085908894,13329713057,7262758819,787584933,921204707,671766501,5983184993,3342833764,4,59887813,77444676,360929478,534040392,10,3360961123,17933230692,7276728990,2363921493,448501088,2190529893,7411242910,4053080037,4368853024,8066250785,5,271129731,88991877,66553793,27031622,528646343,7,6591693399,1846403685,202429796,3747513815,5491299801,19386914721,4634212385,5,141502149,262618560,144693124,412304646,394406984,6,551289445,2220282529,982214499,4970592161,15038355489,72095845,6,165563273,51231109,190871424,34744004,34553734,180970247,11,434872977,7663698597,504489041,399869022,1232553057,21116471198,32939194273,2994952101,2267367456,1832744997,3013822565,5,82205194,234008064,4182855,10348034,256283272,11,5538366025,2484236887,6098932831,11769607268,1369519461,6957221335,2857997925,23047980961,2582792099,299759525,8591046755,8,452487811,122890825,48631877,212760449,474049350,156685127,132381122,597671944,3,7957248033,11778147,720427109,5,60661637,25362244,135816897,192903943,116021826,13,3889848917,7080879199,1844290976,1478886821,2123855774,2960623519,30019291041,18444535716,9524242400,2455820261,7198595105,4603828323,625834085,6,45624261,205988224,91509377,208237382,66888386,837367496,12,1569330257,4948513876,149767254,4256859233,947442787,8161576036,247129251,3513616286,36090054560,31747602337,10241849441,180848997,3,22817731,55089732,171721089,11,3141206617,22531793813,26301781,11422897503,7080547681,358639063,161809889,6022665817,6382012383,7115888608,45738083,6,151284803,2969476,64937473,20724038,41318658,432839368]
private theorem ok_27 : checkLeafNats false 21618 G_63 L_27 = true := by decide +kernel
private def L_28 : List Nat := [1000000,0,0,37913,6,122277145481519424709669,90065904115868549409842,115378488260235765007479,61867578050209682746976,21028441023593112093974,122456609435648509658352,20,2816001,7,266176,256013,64020,128022,384031,384033,64035,4224018,7,389952,32012,608017,192022,576030,576033,96035,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,352006,7,19264,16021,32022,96030,48032,32035,16037,384044,5,3904,128009,64021,192032,192033,384009,5,3904,128009,64013,192032,192033,672050,7,22656,88012,88017,48022,96024,240033,24035,44833,7,2176,1613,1616,3222,6424,16033,1635,352003,7,1792,32020,80022,24030,40031,64033,40035,133,1,95,13734,7,1036,4243,1878,1630,992,1633,1443,142,1,96,150,1,94,384026,5,3904,128009,64017,192032,192033,384120,4,10688,256009,64012,192033,192052,7,3904,16009,32012,16021,16032,80033,16037,384012,6,21696,160009,32021,224032,160033,32037,23,5006721057,2161197665,544248421,4539785891,2262709014,4855087905,2250134309,1027834725,9150747550,2536674334,1867211862,582399075,5241201953,5404849502,188740965,3358422499,4339271141,8251434912,3835975712,1781999649,4894955619,3041040485,8587621,1,223392768,46,24577152,3,3904,128009,64021,5,150804233,450014869,284246103,141235809,146658661,24578304,3,3904,128009,64017,5,501295753,585010641,36606738,647061729,46709731,24576065,3,3904,128009,64021,7,6257408,1208593161,32657617,416145109,609636384,1344853409,166082021,24578305,3,3904,128009,64013,7,42382848,454372553,153937805,54971988,3795224,48242848,633358753,24576066,3,3904,128009,64017,7,116905728,153287113,135249233,68617876,121728278,259168984,284193249,24577154,3,3904,128009,64013,6,620888457,114706898,72127703,747302817,299398948,75289189,8193155,2,11968,64019,5,192022866,15374168,224433312,371771681,17311907,180225156,7,266176,256013,64020,128022,384031,384033,64035,3,23220497,240463136,528351841,180226309,7,266176,256013,64020,128022,384031,384033,64035,4,19484493,2852306,111568470,147886433,8192069,2,11968,64019,7,177245632,29396557,45833488,66493527,251321889,17199587,86061029,270336068,7,389952,32012,608017,192022,576030,576033,96035,7,174384192,46667917,14676689,3230487,170478689,99878115,81948645,270338307,7,389952,32012,608017,192022,576030,576033,96035,5,66944141,79750934,31493144,207198561,4096035,24576070,4,10688,256009,64012,192033,3,1768913,412978656,304854753,15360071,6,15808,32009,40017,48023,24035,24037,3,52017229,140343318,41956901,737280136,7,60224,256009,640012,960021,4224023,192035,1152037,7,150864064,18979789,13943381,118418398,44212833,28805603,46932325,12288131,7,3904,16009,32012,16021,16032,80033,16037,7,61926784,50435597,147325075,26562518,590562654,272542305,132770723,68813064,7,23872,51212,89617,320023,64033,102435,12837,7,128164352,156759308,39244757,4358487,166597857,274470116,913893,43008259,7,22656,88012,88017,48022,96024,240033,24035,7,55754240,249672016,54875734,755093662,103121567,200685025,41018339,24576265,3,3904,128009,64013,1,31758040,24576266,3,3904,128009,64017,1,21094051,737280523,7,60224,256009,640012,960021,4224023,192035,1152037,6,6722385,389228631,325565726,61408417,43423331,68236453,24577035,3,3904,128009,64021,7,301098816,151535241,404978641,11895060,782823521,107693603,2608293,24578060,3,3904,128009,64017,6,176962240,192419853,312462357,226790039,208374561,15330853,24577037,3,3904,128009,64013,7,161185408,132986441,410636748,200018064,335598688,597796321,13895525,12302,1,97,6,174054668,171445523,301687902,51607584,57762017,40538403,24578063,3,3904,128009,64013,6,182639616,322777033,117219596,363110613,366062944,482731361,68813324,7,23872,51212,89617,320023,64033,102435,12837,7,32225229,198115153,151808469,462333271,130242721,64296099,68753509,43012620,7,22656,88012,88017,48022,96024,240033,24035,4,328856149,154439841,61660707,90187045,24576140,4,10688,256009,64012,192033,7,52526336,68046604,48928789,19816791,373517217,155336803,60607269,24576267,4,10688,256009,64012,192033,6,214397969,204713239,656125921,126672227,190387684,171259429,1638478,2,2752,12823,7,108985280,23934028,76109073,238453655,83278625,67971171,55025189,24583179,6,21696,160009,32021,224032,160033,32037,1,31795537,344065038,7,89408,640013,448016,1600023,320033,512035,64037,6,368137226,47913100,57943637,230301344,191152161,5229349,12292619,7,3904,16009,32012,16021,16032,80033,16037,5,161121297,120374622,329416545,87150179,24880933,27034125,7,704,6409,44813,32020,153623,19236,38437,1,220231561,27033735,7,704,6409,44813,32020,153623,19236,38437,5,2998989,8850006,79333983,164289697,40214691,24583180,7,25152,96009,32017,32020,96024,192032,96033,2,69042273,9108005,344064272,7,89408,640013,448016,1600023,320033,512035,64037,5,62838221,15748694,250344225,63621411,62244965,22529028,7,1792,32020,80022,24030,40031,64033,40035,6,241360969,140528337,31207314,133660631,128255457,11348579,344064527,7,89408,640013,448016,1600023,320033,512035,64037,2,129047625,3610977,8337,1,95,4,5369101,52539809,95394596,15730725,8722,1,100,2,44819428,5302373,68812883,7,23872,51212,89617,320023,64033,102435,12837,1,15623139,27035662,7,704,6409,44813,32020,153623,19236,38437,5,206431562,92389077,168918880,205290401,48791845,15360080,6,15808,32009,40021,48023,24035,24037,2,121441878,41775139,10245,1,95,7,1720448,214774670,10993745,172494549,111932320,80028065,994405,0,0,7,13402341961,9474724515,6017979045,18466350177,618771555,475510245,77494369,4,87620033,379994626,849344320,168274435,6,2695553609,2322547299,10095908193,2221827427,2584929637,473512293,5,47351873,190144962,138337348,204639616,542188803,11,1256931913,873612056,789705617,5911637,434214435,6904076320,1904625761,2572007523,974551141,458496227,84187493,4,36684801,75600005,457826690,1187323587,4,1956562469,800348259,2036418661,682039525,5,25819009,253734466,27393028,376950976,437253699,5,480838243,1483924897,6833358947,2359507045,507054309,2,231131717,316779459,15,341508965,1853686883,4994323678,5992527072,2831447265,16403019166,290244005,11557283744,6786381729,7689709665,5806147683,5649496165,70650083,405616869,792947045,4,168062273,79132034,47109252,127136707,6,26880860772,2365399715,12654163297,1319405088,16086820896,395970917,3,193029377,680120770,106855620,14,32299610697,6225810339,3083375525,19458110689,314623317,1429046625,2651616611,2311714149,7389869541,4552509345,2151589987,2178996325,1111832805,997050725,4,176908097,417203778,80837120,215869123,4,26849808969,972060133,2195990629,25823589,4,148150145,94198725,20141250,631048896,15,3489071715,833221265,17460720291,4874613534,5023360096,23081989345,802260318,186942819,55163287457,971016224,15813883937,1606502435,28322617441,15906273379,1156335845,3,240000321,232120708,85197315,12,27857384009,3199861349,1420497699,7351858145,1980593253,2299999715,16095389601,6054471777,12551903331,5744228453,3379017955,4061747429,4,46713345,84946757,621601154,693047683,4,4018803273,1175250261,153995363,63052005,2,126066369,466764928,16,2118226574,9374044837,3326894869,694850328,185029411,412148753,5515174998,2924946533,1466262755,70205941665,4156372899,7896082465,535996453,23437482081,9809766499,138864867,2,124933953,496919875,12,1023300169,5003928227,2659685345,1420563537,6136722516,5060416598,833197155,32600266657,22662121505,1449760803,25152084065,6244780131,3,20903745,700420,124873603,13,13502272073,9813406613,9125909413,20896044257,2645247317,1329526117,8378938785,1837647333,361510437,16719431585,3652110433,5744281699,519018725,2,276098564,250233603]
private theorem ok_28 : checkLeafNats false 21618 G_64 L_28 = true := by decide +kernel
private def L_29 : List Nat := [1000000,0,0,0,7,19079860690081699368008,29294316648019111523395,1833595202658790884415,17589666121890824143886,79131379539681153825828,75868757279615041399809,84575151475189740674052,19,48001,7,4032,8007,8014,8018,8027,8031,8032,128018,2,11968,64015,128036,2,11968,64019,32073,3,64,16014,16018,384108,3,3904,128009,64021,384090,3,3904,128009,64017,384006,5,3904,128009,64021,192027,192030,384044,4,3904,192007,128009,64021,32009,4,64,16007,16014,16018,153612,6,5696,76807,102409,12821,38430,38431,480050,7,14016,144007,64012,64017,96024,48027,144032,384026,4,3904,192007,128009,64017,96033,6,4032,32007,16014,16024,16027,32032,131,1,91,96010,6,6208,24007,32009,16017,24022,24024,166,2,88,94,133,1,95,150,1,94,384052,6,3904,192007,128009,64021,192030,192032,24,664141836,1516716056,1486802974,3195568585,2642883029,17824186838,1762193886,4318839372,263803480,1478431509,9378894619,68951663510,12147000286,26307581014,366990424,1432233054,6954951830,6969828702,8104809880,7674664351,7198053792,1180681752,681719323,1025541662,1,37238528,47,24577152,3,3904,128009,64021,4,673939785,175571406,238511637,79705248,24576065,3,3904,128009,64021,6,1324286599,1025990665,482652373,565316830,806964191,913644256,2050305,3,64,16014,16018,5,756979598,241110033,62285141,169681631,685724320,24576066,3,3904,128009,64017,7,61865152,607732423,417302025,570039633,426847448,554257563,415061344,2049154,3,64,16014,16018,6,212997703,351552969,405918990,50549078,98702040,212430112,8193155,2,11968,64019,5,157106823,246796938,10981516,14861137,66104214,3073156,7,4032,8007,8014,8018,8027,8031,8032,2,252017558,294727136,3074309,7,4032,8007,8014,8018,8027,8031,8032,4,246981718,64634584,44961695,196072608,8192069,2,11968,64019,7,172481280,160137543,125089036,11190609,171345179,170190174,223119776,8192068,2,11968,64015,7,587074695,399417996,2083188238,726233873,527151515,515937951,337112096,8194307,2,11968,64015,3,39215111,20606794,8187409,24576070,5,10688,192007,256009,64012,192032,2,278661063,10872405,2055174,4,64,16007,16014,16018,2,165145799,61214092,24576071,6,10688,256009,64012,192027,192030,192032,7,22873225,38871564,148508494,152137746,164829979,139319967,112838496,9831559,7,5696,102409,12821,76827,38430,38431,76832,3,249768214,982168,63583584,24576136,5,3904,128009,64021,192030,192032,7,131994880,259076361,112905617,425280086,336652568,701932766,700728864,24578312,6,10688,256009,64012,192027,192030,192032,1,82013513,6144261,6,4032,32007,16014,16024,16027,32032,5,134715670,84221592,41217182,125439711,24836896,24576131,6,3904,192007,128009,64021,192030,192032,7,371823559,995260942,150972497,49797074,624455643,597109406,341079520,2728009,7,14217,7820,3217,9624,11739,9630,21344,3,125985297,13624918,35951256,2728200,7,14217,7820,3217,9624,11739,9630,21344,7,154188679,211081681,1105821650,722290965,26332566,482312603,431069279,30720259,7,14016,144007,64012,64017,96024,48027,144032,7,15681216,344583239,828395086,186775576,711616987,813714974,391603296,2048266,3,64,16014,16018,4,1041811655,953627913,172247006,162003104,9832715,7,5696,102409,12821,76827,38430,38431,76832,2,50224790,43128862,12288075,6,3904,128009,64021,96027,96030,96032,5,124832713,1628174,8094165,50872216,206042783,24576268,3,3904,128009,64017,4,218608135,599834633,300662929,148808544,24576525,5,3904,128009,64021,192030,192032,6,384775625,176523409,459305688,121871451,1195814622,347287712,8462,1,96,7,9272768,452126793,214207061,522291544,952880670,38551007,730640416,8329,1,96,7,92797120,62756681,296558929,34414613,278292376,223725790,383120288,8710,1,96,5,178374087,812793418,34122261,108697758,534528864,24576135,5,3904,128009,64017,192031,192032,6,94170121,11210968,82941659,3877470,190852831,77121952,24576527,5,3904,128009,64017,192031,192032,1,163586784,30724624,7,14016,144007,64012,64017,96024,48027,144032,5,42985095,70581333,242774430,288164127,262436960,6151184,6,6208,24007,32009,16017,24022,24024,2,116198677,90951200,24576144,5,10688,192007,256009,64012,192032,7,33234432,230782727,228650581,153701019,219705438,24799967,608174752,2728464,7,14217,7820,3217,9624,11739,9630,21344,5,335256201,85354506,196138325,497514520,438749918,24576269,5,10688,192007,256009,64012,192032,7,13362944,339396103,233732625,266036952,111343259,484830558,669995552,24578064,3,3904,128009,64017,7,311480704,354848585,247390801,26541525,170756760,26812126,287785696,10245,1,95,2,100702030,95435797,24577037,3,3904,128009,64021,7,803173575,3670220558,1673655889,446858581,915516571,801975198,1023703520,24576267,5,3904,128009,64021,192027,192032,5,255968649,128683538,442143702,24701599,373093728,2050065,3,64,16014,16018,5,260638976,664651719,345106057,196246993,63278037,6148625,6,4032,32007,16014,16024,16027,32032,1,12305287,9220,1,91,4,180057287,32369353,89577041,130993816,2049039,3,64,16014,16018,7,217946176,117832327,416435727,225640337,70480085,310497179,77998816,15369,1,91,1,17767313,12818,1,91,1,178184800,0,0,9,109748689,6668939734,20548444745,7489573461,5134595158,10186626142,8188773784,1539163552,9307362846,2,227770177,465289090,5,7972708937,436819040,10414994782,2224027168,948811808,3,41190595,154233220,662073858,11,134689237,6890144222,13966656073,24973816416,12711309973,2362192652,981820501,1010681176,4351681942,8196814238,734893600,2,357024065,175510788,6,2606977494,3846283736,71816856202,7610701206,9253750302,9489225632,3,39883907,90745984,331099586,9,16001556950,914231881,2214806101,14135800408,26180559498,3503981664,430421398,12633671200,1384208416,2,420788480,190648962,17,8526053846,22129144480,4007908118,1242706720,2570408854,18917843934,6705390678,12967486559,2284201312,24288384408,49155106206,12678936088,58117391902,7458022943,23683692064,35415197598,42147153824,2,10509125,378439553,6,8939729504,1743283542,4757443990,1131894302,10037351968,3383683104,2,1173879617,167787460,9,19574288969,7873159818,5000672352,9849091414,10798404958,16251180438,1901635486,14513579936,14041679904,5,112227523,2411072,104540225,218337860,285387458,7,8955855433,1385874008,3044283032,32086963616,1880602142,1962362400,17267709984,3,300736577,56329860,182517890,18,3323085267,775819733,20825149910,2217431519,14831280608,21346599497,10293912150,12553626390,570045208,2843165472,433767640,1511961942,21516326302,738084256,3796559384,9940784670,8884967326,21167712160,3,4358213,79847492,136709890,11,7893139926,8918528472,35334980169,3503682328,20184073167,29064533078,5730890848,13562856608,38747436438,25072797088,10644796958,4,27558406,112568069,127751812,6150658,9,12474073673,2218672736,11538666122,17561183392,19382408598,37185656224,1372124702,5490419232,7953700896,2,237517825,57478914,19,26255884758,9548874208,28777353801,432951893,16438952607,11617522464,6966334558,11168736351,3065877600,4008883414,20246811864,9384887638,512492950,1508287896,9128818080,26128365086,1778017823,14855013920,4453541790,1,39656966,16,5617652175,14179226072,14207103454,2733589065,6531605272,4981003217,12434965472,1880380497,1121694808,6658917782,16252745118,26869147040,627361304,5578143264,4373129120,13078079520,1,30182662,12,1311236565,3179479518,3946533343,16486978122,176231000,9640301152,3167085909,3056678230,1386259807,2516059552,8399570463,1882052128,1,63118916]
private theorem ok_29 : checkLeafNats false 21618 G_28 L_29 = true := by decide +kernel
private def L_30 : List Nat := [1000000,0,0,0,4,1805204008446023894298,1807440184508541908025,112455605109533079243843,122601945477513177074716,17,64001,3,6976,32022,32032,64018,7,6016,8007,8018,8027,24030,16031,8032,128036,2,11968,64019,32073,3,64,16014,16018,384108,3,3904,128009,64021,128090,5,2112,32009,32018,32030,32031,384006,5,3904,128009,64021,192027,192030,384044,4,3904,192007,128009,64021,32009,4,64,16007,16014,16018,64012,5,2112,32007,32009,32014,32030,96033,6,4032,32007,16014,16024,16027,32032,131,1,91,166,2,88,94,32004,3,4032,16014,16030,64010,3,6976,32022,32031,150,1,94,153720,7,5696,76807,102409,12821,38430,38431,76832,26,32910839830,5170204696,4367626267,3567460382,11758571551,19330629664,9451839960,212873695,10035606110,11078804064,43660227486,14388511647,43394122902,6043264155,34372867231,9865123160,2702542171,7846962526,10653165080,35828016670,11226555935,8875030048,61142099870,34372896672,15824308192,22338005024,1,17551936,46,24577152,3,3904,128009,64021,5,1232944519,2055115209,278061141,605435742,191136032,8194304,5,2112,32009,32018,32030,32031,6,1331996681,70966930,669359766,552900891,363157278,2498143,24576065,3,3904,128009,64021,3,466446855,303834453,582354528,2050305,3,64,16014,16018,5,744171849,449352274,4261566038,632537631,4093986080,8192066,5,2112,32009,32018,32030,32031,7,129424960,776392775,708459538,796287576,246001243,1127530526,796190688,2049154,3,64,16014,16018,5,333022215,79658569,1364573726,1062674911,414543328,8193155,2,11968,64019,6,291573075,3328310742,948672152,984878942,645190751,3036220256,4097156,3,6976,32022,32032,6,12151232,719667271,1209917458,598171422,307663071,1026289568,4098309,3,6976,32022,32032,5,538202311,107405397,590081238,230747998,342383711,8192069,2,11968,64019,5,125759625,1293144718,461393234,904809691,1100084062,4096068,7,6016,8007,8018,8027,24030,16031,8032,6,46422985,135682318,19897429,236000854,480287832,741587550,4098307,7,6016,8007,8018,8027,24030,16031,8032,5,352833543,222949705,69952661,70882710,144987935,9830470,7,5696,76807,102409,12821,38430,38431,76832,1,245349974,3072071,7,2048,32009,8024,16027,40030,8031,24032,7,285824,106622921,413413398,90204632,144810267,457691743,473782048,4097159,6,2112,32009,32014,32027,32030,32032,3,8315218,127608278,138760800,24576136,5,3904,128009,64021,192030,192032,7,119532672,71221703,190109906,1062392278,531473112,800213342,1628148832,3074312,7,2048,32009,8024,16027,40030,8031,24032,1,125057758,6144261,6,4032,32007,16014,16024,16027,32032,7,138905543,475258515,2147572950,439313240,536683614,1601293023,2832132512,24576131,6,3904,192007,128009,64021,192030,192032,7,87966857,3750033298,1335092181,77954648,1444091870,277348575,318181664,3072073,7,1024,16009,16024,8027,32030,16031,24032,3,360406166,8543711,265832736,3072264,7,1024,16009,16024,8027,32030,16031,24032,7,93735104,470017865,311787150,463351891,491730902,105368920,689818462,82179,7,64,391,280,155,542,543,416,5,508943318,132160088,430956827,862870111,239103584,8192266,5,2112,32009,32018,32030,32031,5,21865929,87657746,1405876566,489794527,1203654880,24576523,5,3904,128009,64021,192030,192032,6,283213270,375655192,172800091,700585438,108377695,1087756320,2048135,5,64,16014,16018,16030,16032,4,148031879,140223702,200825758,140789215,2052620,6,64,16007,16014,16018,16030,16032,3,355544903,254275733,101596446,2048132,6,64,16007,16014,16018,16030,16032,2,212221909,36970520,8269,1,95,5,930429656,198435291,832239646,146165087,397005600,8448,1,95,6,1146611079,2716671625,177478037,1884189790,277021215,1812513120,2049036,3,64,16014,16018,7,346332928,415006983,473007753,440547797,248961238,282904600,768828062,8462,1,96,4,483615817,145585941,163126872,161305312,8329,1,96,7,71048320,178515975,485527698,104437656,525461534,126763935,751134496,2048079,3,4032,16014,16031,5,165265543,520366153,24680206,57934357,5102624,8710,1,96,7,63028544,129611079,1716504594,882126805,1144721694,474123039,671368480,6148623,6,4032,32007,16014,16024,16027,32032,3,313146567,1111485206,947648160,24576527,5,3904,128009,64021,192027,192032,4,234773257,240353110,186778846,864613152,2050063,3,64,16014,16018,6,185064711,1014118345,199680725,969082966,2280773982,615717535,12806,2,71,96,2,163565255,141443669,9830667,7,5696,76807,102409,12821,38430,38431,76832,6,345995859,2598872342,58795672,727725470,1180782495,2226196064,1026315,5,1024,8007,16009,8030,8032,3,438184990,527444127,228024288,24577035,3,3904,128009,64021,7,361729536,952688711,165134990,214294675,882209048,1943249438,915020448,9220,1,91,6,94969408,640257095,1732304590,528408914,885834011,952299102,24580619,6,3904,192007,128009,64021,192030,192032,3,1328091166,107228831,112523552,15369,1,91,3,51110281,801903510,794090144,8464,1,91,1,207644169,12289160,6,3904,128009,64021,96027,96030,96032,3,510411977,430950558,530520351,0,0,10,8124502496,857633374,76861039199,11865302367,10526242198,25292896158,26130405279,6482233248,19985668063,2271475680,1,203208705,5,38545585566,23867471263,13356594592,2136393631,37683959775,2,36776386,294453760,10,18147983967,596443744,3601401173,34060412254,19465491862,20662105502,17434248734,23133955998,11994933151,39949350880,3,70033409,9705794,102237315,7,86743372383,23002919520,7948645717,13333419358,26105853856,12937525215,21995681824,3,499507585,48925699,276919616,6,17751052894,41859240543,10825205142,22489752990,6052963743,15141713952,2,908994,152147971,15,32961188310,5319180767,24613278176,8599716438,25440715359,30554551199,54713230558,965682526,10333881695,10786948502,8955319710,27502229022,8797833118,6991759263,2407741472,2,319645121,11875074,12,9429524958,23597330911,156783194710,87211782751,110039896672,26113054038,15339562335,23047886240,46185830302,194454370207,35249182687,58107758560,0,13,6776336978,61289480790,371884638,75955749471,66455675488,2791023957,7382238559,22211569566,111505962911,118866892704,513976287,66729912288,72608352288,2,217792899,170868928,9,1430438366,4484076118,31103017567,4533519710,100667889567,127672858528,47432439775,57306208224,4585240608,1,135814144,15,11679801822,3483763167,39306981982,58114413151,31140254623,5065676117,9461429590,26670310750,8222434655,16678450582,10445763999,200914463,65683724190,91990955935,88799799200,3,300660929,62976322,13407168,14,21676749984,167554622870,250857276830,275941119391,183153464736,13151303198,21768296158,28440114912,39274387358,193341196191,146384070560,73216784351,182941276128,13840812064,3,328809153,37644930,1646100480,8,18203779657,56619845014,104956302752,59491448734,110639646623,43826661280,1767069664,30805153824,3,283138,91362883,31004352,12,59116253654,3018654175,29966234198,3206865823,148535526814,24185361823,91569075616,23174399902,100167829407,167554983840,52886558688,51849951264,3,507310337,36408002,1467908544,18,949191113,82090369502,122662408799,43616916638,21524268191,97937183904,26191889622,459286517142,2860467608,14340756894,342676288927,760270230944,45569345054,98173478622,42695440287,58359936928,242745579488,322251331616,1,2656382145,15,43490804182,17940685278,8001725013,6001967704,24479786206,6226863445,87935174046,72983160223,75599918496,15655749534,28057102239,130545768352,25688238047,119408961504,53834000416,1,753339264]
private theorem ok_30 : checkLeafNats false 21618 G_65 L_30 = true := by decide +kernel
private def L_31 : List Nat := [1000000,0,0,0,10,1796890485449741937844,100307432064330735076564,87664226630680231167021,104063199840390642764837,51552128908696037989536,1810968891131935280415,115137046918892198937605,79935110791833110098972,1791516939175668542575,80596455390650458047511,19,384001,3,32704,64008,64013,768018,5,68288,128008,64020,192030,192031,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,768090,5,10688,256009,64020,192030,192031,134,3,89,91,96,384044,4,3904,192007,128009,64021,384009,4,3904,192007,128009,64013,64010,3,6976,32022,32031,384012,5,10688,192007,256009,64016,192030,768033,6,10688,192007,128008,128013,192023,192024,131,1,91,166,2,88,94,15364,4,1856,2569,2576,7710,142,1,96,150,1,94,768026,6,10688,384007,256009,64020,192030,192031,242,3,89,91,95,23,12786942409,5420134872,451264990,98546144,4134224414,6626656843,9189438039,2554204765,44386738904,15195947742,4126192853,9415501022,543077717,7470429656,10473227806,16967349791,154596953,15999153759,6085793501,9027516127,8180275037,2379347871,441448415,0,48,24577152,3,3904,128009,64021,6,1053953671,1042261385,198150357,1165910233,540500894,698592543,49154304,5,10688,256009,64020,192030,192031,7,141302345,47979792,208123668,180469400,223893017,479694493,550469920,24576065,3,3904,128009,64021,3,229260565,13743006,175374367,24578305,3,3904,128009,64013,4,259170823,285542413,715489309,90303519,49152066,5,10688,256009,64020,192030,192031,7,123828032,319965191,28629193,25391701,216687383,20779352,138743839,24577154,3,3904,128009,64013,3,246389511,476930589,316891679,24577155,3,32704,64008,64021,4,115225984,43438611,200969364,97582167,24577156,3,32704,64008,64013,4,365886349,503417556,421750935,269296927,24578309,3,32704,64008,64013,6,141389576,96135763,8050199,93297432,108203038,306268383,24576069,3,32704,64008,64021,6,190382151,391046539,26985235,138333015,218214045,507692254,49152068,5,68288,128008,64020,192030,192031,5,38848967,146109704,155034007,386913246,11102559,49154307,5,68288,128008,64020,192030,192031,6,97713159,130992841,61758037,12339801,21466334,136177183,8192070,4,1856,64007,64009,64023,3,77395335,103526345,35634271,49152071,7,10688,256009,64020,384025,384027,192030,192031,6,12393931,100664653,125516118,16526872,71374235,104601695,49153159,6,10688,256009,64016,192025,384027,192029,3,244357323,89377117,214673055,8328,1,89,7,77426953,192937293,823545556,814580437,263290199,282421016,713278110,8265,1,89,2,32611865,153549855,49152261,6,10688,192007,128008,128013,192023,192024,7,28585984,63248839,210921096,125102797,102462356,345345176,369876185,8323,2,71,89,5,35112256,119000272,140447000,316208606,47186720,8266,3,89,91,95,4,52421267,106624599,4989208,88681375,8456,3,89,91,95,7,66291072,248028232,78235213,99619093,105721625,310120155,271099486,4096259,3,2496,32008,32031,5,41827784,169688919,50871320,222687387,190239519,49152267,5,10688,256009,64020,192030,192031,6,20425032,150054420,172410328,237867289,185584347,151244254,8716,1,89,6,146151433,372256856,7160153,414039325,773096542,61237471,8327,1,93,5,3766089,34833813,653140958,319470815,72159520,8717,1,93,3,120645401,210765790,297328735,12813,2,71,93,4,151834055,118220757,15675870,138871327,8324,2,71,93,3,209887495,534247509,115371800,8270,1,95,5,273858136,38231513,131900189,396023774,245106719,8448,1,95,7,283743239,963003465,610294164,601161109,793462681,259525406,341385759,24577037,3,3904,128009,64013,7,147473408,103326087,479346184,104980432,116744468,41155485,330597598,1638479,2,2752,12823,7,40161344,232073,85276941,35573588,243645078,368111705,94791643,24583183,3,32704,64008,64013,7,50949312,230046414,31613461,58539928,296438041,142185567,88081376,9231,2,88,93,4,228314887,45138707,94870421,121289311,10255,1,93,3,33805973,10969558,91044062,8192268,4,1856,64007,64009,64023,6,476474504,215208587,320344215,192452379,168911262,189318815,983120,4,1856,2569,2576,7711,2,128271239,87431305,49156624,6,10688,192007,128008,128013,192023,192024,4,112873543,264541641,88921166,129966365,8720,2,88,93,1,258497102,24577036,3,3904,128009,64021,7,184981127,635944712,337128909,1297037332,1091246549,74087640,220403609,15368,3,89,91,96,3,60041813,57582878,89240544,9219,2,88,94,5,195098759,87586317,60569941,167136088,35155551,12812,2,71,89,6,142571019,41590356,19332059,131399005,479038494,68451359,9220,1,91,7,66217671,350541448,238075725,94347732,617863125,12831960,384872222,49154312,7,10688,256009,64020,384025,384027,192030,192031,1,267331017,8465,2,88,93,1,83772315,24583174,4,3904,192007,128009,64013,2,324089799,94782089,24576274,4,3904,192007,128009,64013,1,44969749,0,0,8,8879747677,56772158047,11101754271,327173469,7453509209,2365728606,23864895391,3401414624,2,60062208,1261763265,5,6320206431,28073875039,2578737054,29158434719,29390391263,4,1036226,14035331,328026052,189973125,8,15752327646,16921125471,32298984670,1622029653,6568166751,4471977561,1792837215,13340755871,5,2783942,3518407,104498628,40398849,3873733,9,11754369631,3164624094,8312812894,6998685023,2690504281,1354376799,541018014,14262040479,23068579807,2,260081793,222759429,8,14209634783,19104551513,21674996319,5361673824,7779862367,8307464094,3466332063,5319083936,2,3467968,23512965,10,2891276766,16444842526,2154111583,25106903774,14315578271,12077487323,27523073246,2875553310,22060332959,3555198944,6,62129096,2188802,12362304,35849348,234637825,200202693,14,16422662621,26298720734,26032976351,4190073421,4405588562,44341875934,6538929503,909260249,2014438878,17349944926,22470227551,6943889245,21891536799,14575921119,4,54520968,43793604,32330497,1001798597,9,3338543582,519504457,26182734431,19577370078,19250837081,12661380703,19399370591,14263768991,5807482847,3,22127046,106472640,274195332,9,5562442333,33799049951,107070751,6971012830,12635793119,432797533,6043871134,26635745183,22779930591,5,15444233,71619654,131287556,367870657,242509253,15,6722392541,9160188382,4263662047,745620061,15475298911,30872478,12579247134,274957661,5757760862,1198212447,12601488798,4954429017,4613645919,33523550111,1657976799,5,4415042,65108355,58853248,286165572,61894021,11,17693802975,12988236318,19012579935,32630907614,1761145695,707593375,13026084441,25874974430,9319389023,4125865886,24967112607,4,139720649,462142208,302532161,201347845,2,5858112093,3504920479,5,110593990,295055808,23992516,917417729,500491013,8,54360527582,2020238174,6459061087,1989833758,99423710,634381854,5953586777,13819721631,4,71334275,411751680,84596996,199105029,15,9232310744,9071485406,8481399263,11284382238,14924300895,66854552286,801616735,3048428447,1140307155,4355196247,3083142745,22813574878,9303287647,9268463518,24676284319,3,283291072,1131979073,100593989,13,5391663581,25752030,423440969,12080857689,20433318750,1411367822,6517535641,5497041823,3328525855,14374557273,7560976095,6265747293,21170214751,3,47588040,84379777,170957701]
private theorem ok_31 : checkLeafNats false 21618 G_66 L_31 = true := by decide +kernel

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
  have hG0 : G_23.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨500, -1000, 0, -1000, 0, 0, 0⟩ G_23 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, 0, 0⟩ G_25 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ G_27 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩ G_29 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_31 hG0 hG L_10 ok_10)
          (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, 0⟩ G_32 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_33 hG0 hG L_11 ok_11)
            (fun _ hG0 hG => split_step ⟨1180, -1000, 1000, -2000, -2000, -3000, 0⟩ G_34 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => split_step ⟨990, -1000, -1000, 1000, -3000, -1000, -2000⟩ G_35 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => split_step ⟨-1460, 2000, 2000, 2000, -1000, 1000, 2000⟩ G_37 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_39 hG0 hG L_12 ok_12)
                  (fun _ hG0 hG => split_step ⟨-1570, 2000, 2000, 3000, 0, 2000, -1000⟩ G_40 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_41 hG0 hG L_13 ok_13)
                    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_42 hG0 hG L_14 ok_14)))
                (fun _ hG0 hG => split_step ⟨-25, 0, 1000, 0, 1000, -2000, 0⟩ G_38 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_43 hG0 hG L_15 ok_15)
                  (fun _ hG0 hG => split_step ⟨-1115, 2000, 2000, 0, -1000, 1000, 2000⟩ G_44 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_45 hG0 hG L_16 ok_16)
                    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_46 hG0 hG L_17 ok_17))))
              (fun _ hG0 hG => split_step ⟨-1230, 2000, 2000, 1000, -1000, 1000, 2000⟩ G_36 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_47 hG0 hG L_18 ok_18)
                (fun _ hG0 hG => split_step ⟨-390, 1000, -1000, 2000, -1000, 1000, -2000⟩ G_48 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_49 hG0 hG L_19 ok_19)
                  (fun _ hG0 hG => split_step ⟨-1145, 2000, 0, -1000, 2000, 2000, 2000⟩ G_50 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_51 hG0 hG L_20 ok_20)
                    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_52 hG0 hG L_21 ok_21)))))))
        (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩ G_30 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_53 hG0 hG L_22 ok_22)
          (fun _ hG0 hG => split_step ⟨1080, -1000, 1000, -2000, -2000, -3000, 0⟩ G_54 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => split_step ⟨1770, -1000, -2000, -1000, -4000, -2000, -3000⟩ G_55 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => split_step ⟨790, 0, 0, -1000, -3000, -2000, -1000⟩ G_57 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_59 hG0 hG L_23 ok_23)
                (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_60 hG0 hG L_24 ok_24))
              (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_58 hG0 hG L_25 ok_25))
            (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩ G_56 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_61 hG0 hG L_26 ok_26)
              (fun _ hG0 hG => split_step ⟨-325, 1000, -1000, 2000, -1000, 1000, -2000⟩ G_62 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_63 hG0 hG L_27 ok_27)
                (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_64 hG0 hG L_28 ok_28))))))
      (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_28 hG0 hG L_29 ok_29))
    (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩ G_26 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_65 hG0 hG L_30 ok_30)
      (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_66 hG0 hG L_31 ok_31))

end Helpers
end Erdos128_H1_R1_H1_R1_H2_R1_H1_Proof

open Erdos128_H1_R1_H1_R1_H2_R1_H1_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
