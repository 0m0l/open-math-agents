import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

-- Reused by lts-wiki: OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1.H1 states the same proposition as OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1,
-- solved in proofs/Erdos128.erdos_128.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean (LTS 1d53af1). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1d53af1ce1101fd6b86ee19312f89db1d137b8f8/proofs/Erdos128.erdos_128.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)

open scoped BigOperators
open Finset

namespace Erdos128_H1_R1_H1_R1_H1_Proof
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
  baseFacets ++ [⟨500, -1000, -1000, 0, -1000, 0, 0⟩]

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
             0 ≤ N - 2 * c 0 - 2 * c 1 - 2 * c 3)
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
    
    intro g hg
    simp only [initFacets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact hBase_nn g hg
    · subst hg; rw [hhp_iff]; dsimp only; linarith only [hIncl]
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

/- ## Section 5: Per-Leaf Exact Kernel Certificates (36 leaves) and Proof of `OMA.solution` -/

private def G_0 : List V7 := initFacets
private def G_1 : List V7 := G_0 ++ [⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_2 : List V7 := G_0 ++ [negV7 ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩]
private def G_3 : List V7 := G_2 ++ [⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_4 : List V7 := G_2 ++ [negV7 ⟨500, -1000, 0, -1000, -1000, 0, 0⟩]
private def G_5 : List V7 := G_4 ++ [⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_6 : List V7 := G_4 ++ [negV7 ⟨-500, 1000, 0, 1000, 0, 0, 0⟩]
private def G_7 : List V7 := G_5 ++ [⟨500, 0, -1000, -1000, -1000, -1000, 0⟩]
private def G_8 : List V7 := G_5 ++ [negV7 ⟨500, 0, -1000, -1000, -1000, -1000, 0⟩]
private def G_9 : List V7 := G_8 ++ [⟨-500, 0, 1000, 1000, 1000, 0, 0⟩]
private def G_10 : List V7 := G_8 ++ [negV7 ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩]
private def G_11 : List V7 := G_10 ++ [⟨-500, 1000, 0, 0, 1000, 0, 1000⟩]
private def G_12 : List V7 := G_10 ++ [negV7 ⟨-500, 1000, 0, 0, 1000, 0, 1000⟩]
private def G_13 : List V7 := G_12 ++ [⟨-500, 1000, 1000, 0, 0, 0, 1000⟩]
private def G_14 : List V7 := G_12 ++ [negV7 ⟨-500, 1000, 1000, 0, 0, 0, 1000⟩]
private def G_15 : List V7 := G_14 ++ [⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_16 : List V7 := G_14 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩]
private def G_17 : List V7 := G_16 ++ [⟨500, 0, -1000, -1000, 0, -1000, 0⟩]
private def G_18 : List V7 := G_16 ++ [negV7 ⟨500, 0, -1000, -1000, 0, -1000, 0⟩]
private def G_19 : List V7 := G_18 ++ [⟨500, 0, 0, -1000, 0, -1000, -1000⟩]
private def G_20 : List V7 := G_18 ++ [negV7 ⟨500, 0, 0, -1000, 0, -1000, -1000⟩]
private def G_21 : List V7 := G_19 ++ [⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_22 : List V7 := G_19 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩]
private def G_23 : List V7 := G_22 ++ [⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_24 : List V7 := G_22 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_25 : List V7 := G_24 ++ [⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩]
private def G_26 : List V7 := G_24 ++ [negV7 ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩]
private def G_27 : List V7 := G_26 ++ [⟨1065, -1000, 0, -1000, -3000, -1000, -1000⟩]
private def G_28 : List V7 := G_26 ++ [negV7 ⟨1065, -1000, 0, -1000, -3000, -1000, -1000⟩]
private def G_29 : List V7 := G_27 ++ [⟨515, 0, 1000, -2000, 1000, -1000, 1000⟩]
private def G_30 : List V7 := G_27 ++ [negV7 ⟨515, 0, 1000, -2000, 1000, -1000, 1000⟩]
private def G_31 : List V7 := G_29 ++ [⟨500, -1000, 0, 0, 0, -1000, -1000⟩]
private def G_32 : List V7 := G_29 ++ [negV7 ⟨500, -1000, 0, 0, 0, -1000, -1000⟩]
private def G_33 : List V7 := G_32 ++ [⟨-1420, 2000, 2000, 2000, -1000, 1000, 1000⟩]
private def G_34 : List V7 := G_32 ++ [negV7 ⟨-1420, 2000, 2000, 2000, -1000, 1000, 1000⟩]
private def G_35 : List V7 := G_34 ++ [⟨-45, 0, 0, 0, 0, 0, 1000⟩]
private def G_36 : List V7 := G_34 ++ [negV7 ⟨-45, 0, 0, 0, 0, 0, 1000⟩]
private def G_37 : List V7 := G_36 ++ [⟨-925, 2000, 3000, -1000, 1000, 1000, 1000⟩]
private def G_38 : List V7 := G_36 ++ [negV7 ⟨-925, 2000, 3000, -1000, 1000, 1000, 1000⟩]
private def G_39 : List V7 := G_30 ++ [⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩]
private def G_40 : List V7 := G_30 ++ [negV7 ⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩]
private def G_41 : List V7 := G_40 ++ [⟨500, -1000, 0, 0, 0, -1000, -1000⟩]
private def G_42 : List V7 := G_40 ++ [negV7 ⟨500, -1000, 0, 0, 0, -1000, -1000⟩]
private def G_43 : List V7 := G_41 ++ [⟨500, 0, 0, -1000, -1000, -1000, 0⟩]
private def G_44 : List V7 := G_41 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, 0⟩]
private def G_45 : List V7 := G_44 ++ [⟨-1440, 2000, 2000, 2000, -1000, 1000, 1000⟩]
private def G_46 : List V7 := G_44 ++ [negV7 ⟨-1440, 2000, 2000, 2000, -1000, 1000, 1000⟩]
private def G_47 : List V7 := G_20 ++ [⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_48 : List V7 := G_20 ++ [negV7 ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩]
private def G_49 : List V7 := G_47 ++ [⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_50 : List V7 := G_47 ++ [negV7 ⟨500, -1000, 0, 0, -1000, -1000, 0⟩]
private def G_51 : List V7 := G_50 ++ [⟨500, 0, 0, -1000, -1000, -1000, 0⟩]
private def G_52 : List V7 := G_50 ++ [negV7 ⟨500, 0, 0, -1000, -1000, -1000, 0⟩]
private def G_53 : List V7 := G_52 ++ [⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩]
private def G_54 : List V7 := G_52 ++ [negV7 ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩]
private def G_55 : List V7 := G_54 ++ [⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩]
private def G_56 : List V7 := G_54 ++ [negV7 ⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩]
private def G_57 : List V7 := G_56 ++ [⟨-95, 0, 0, 0, 1000, 0, 0⟩]
private def G_58 : List V7 := G_56 ++ [negV7 ⟨-95, 0, 0, 0, 1000, 0, 0⟩]
private def G_59 : List V7 := G_57 ++ [⟨375, 0, 2000, -1000, 0, -1000, 1000⟩]
private def G_60 : List V7 := G_57 ++ [negV7 ⟨375, 0, 2000, -1000, 0, -1000, 1000⟩]
private def G_61 : List V7 := G_59 ++ [⟨-140, 0, 0, 0, 1000, 0, 0⟩]
private def G_62 : List V7 := G_59 ++ [negV7 ⟨-140, 0, 0, 0, 1000, 0, 0⟩]
private def G_63 : List V7 := G_61 ++ [⟨-2480, 2000, 3000, 3000, 2000, 3000, 1000⟩]
private def G_64 : List V7 := G_61 ++ [negV7 ⟨-2480, 2000, 3000, 3000, 2000, 3000, 1000⟩]
private def G_65 : List V7 := G_60 ++ [⟨500, -1000, 0, 0, 0, -1000, 0⟩]
private def G_66 : List V7 := G_60 ++ [negV7 ⟨500, -1000, 0, 0, 0, -1000, 0⟩]
private def G_67 : List V7 := G_66 ++ [⟨-140, 0, 0, 0, 1000, 0, 0⟩]
private def G_68 : List V7 := G_66 ++ [negV7 ⟨-140, 0, 0, 0, 1000, 0, 0⟩]
private def G_69 : List V7 := G_68 ++ [⟨-160, 0, 0, 1000, -1000, 0, 0⟩]
private def G_70 : List V7 := G_68 ++ [negV7 ⟨-160, 0, 0, 1000, -1000, 0, 0⟩]

private def L_0 : List Nat := [1000000,0,1000000,0,8,149404919555229802150975,88204864216283998111039,149400992732868172358740,149416988816250451409948,143367249675615755375635,149414900201357088105522,149411801495496873593910,149416448348964849828897,17,768001,6,68288,192004,128008,64016,192025,192026,384018,3,32704,64008,64017,384036,3,32704,64008,64021,96050,5,3392,32008,16012,48023,48025,768073,6,10688,192004,256009,64016,192025,192026,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,131,2,68,89,76844,6,4544,12808,12812,25621,38425,38426,384009,5,32704,64008,64021,192025,192026,384082,4,3904,192004,128009,64017,1946,5,128,328,652,985,986,384002,6,41664,64004,64006,64017,64022,128024,384034,4,32704,64008,64017,192024,217,1,90,209,2,68,90,23,1469411349,7512912153,18833113493,26190832025,15419351573,9105810003,4593517200,55231603347,1109218072,7053165337,2447782810,6331192341,13291525145,6167933978,22670283992,8347796823,1606649177,221390170,7505978777,24944375256,22541841945,4343186970,6148118170,1,14646656,27,24577152,3,3904,128009,64021,3,191294092,233032277,1641753178,24578304,3,3904,128009,64017,4,276137732,875316937,161697617,128540378,24576065,3,3904,128009,64021,7,8796672,205616838,874315720,241588172,558986197,60374808,95255257,24576066,3,3904,128009,64017,7,235916992,566741124,222093510,1481854536,589409873,528799960,1233486170,49153154,6,10688,192004,256009,64016,192025,192026,6,355539782,452018377,1593064336,1254013841,344763672,107422874,49152259,6,10688,192004,256009,64016,192025,192026,1,141070361,24577156,3,32704,64008,64021,5,331168708,756395272,567012499,625998873,528887514,49153157,6,68288,192004,128008,64016,192025,192026,5,86164484,69279688,176912723,336414809,358310106,6144262,5,3392,32008,16016,48023,48025,2,374418713,70485850,24576070,3,32704,64008,64021,6,128337984,588810884,3842248,165979984,243317461,74977368,24576069,3,32704,64008,64017,7,5719172,246738694,384071176,1024879248,841764369,339514517,226532760,24578308,3,32704,64008,64017,7,605294980,133786440,707987279,9371601,57664024,351124185,184308378,1638663,2,2752,12823,6,1129417476,376691974,187761545,158441998,91557717,639344470,1640711,3,2752,12806,12823,7,174372812,1044500047,38015952,1471520019,664285463,958880793,1121591770,24577032,3,3904,128009,64021,7,355943624,2705698704,2842584529,412181269,279330008,379022553,552925018,24576073,4,3904,192004,128009,64017,7,113008452,557839174,62292492,228170639,371744720,68104465,299897496,24578314,4,3904,192004,128009,64017,1,289334345,49153161,6,10688,576004,256009,64016,192025,192026,3,11512392,1049278223,10024083,24578315,5,32704,64008,64021,192025,192026,7,271600844,392364303,153024272,32088403,146884440,10478809,476410458,49154316,6,10688,576004,256009,64016,192025,192026,2,28233241,55377626,10509,1,90,5,1110642692,281145990,73631689,24700750,606701530,8462,1,90,2,110641162,273705688,8322,1,90,7,33683456,559292300,1576926159,188071952,302210712,384418649,1818606042,8329,2,68,90,6,444137412,797884166,350273232,243789393,305988373,561206168,24578319,6,41664,64004,64006,64017,64022,128024,2,229408521,393220565,24576271,4,32704,64008,64017,192024,3,3831178,17384533,2532441,985360,4,1856,2569,2572,7705,5,295480842,19663511,88848920,11403097,334974490,3,23117733913,45543080985,1641626473817,0,11,673763601,6339023129,30562906521,18772468249,153725301402,7698039577,1535415385,147634918611,768394581,13848048986,25766688346,2,290949249,417697986,12,11264180810,54329937,45006377610,421418065,4651246682,16505963865,2267477466,8689874456,2068497945,16787457625,50147440218,14882064026,4,114507905,18618179,225732,59215682,18,41941909786,9088795034,41674302039,69406671449,86071960154,12537455244,23542624911,5046121107,27757634199,59773330074,11372938009,14776079445,455177302,28218176601,23522497946,14531532312,6780814937,37017896538,1,459042117,15,68129049,29766115737,11520315985,4108030551,6650974809,12475716241,41896403609,145120031386,4000113434,34396349781,4172875097,16433608026,9753621914,8506439128,15661901466,1,98422210,17,17750393113,66075971993,11264180810,54329937,81732186,45006377610,1194341146,20942492697,304706586,421418065,792560729,3843339354,3173176729,2267477466,8689874456,6291310105,14882064026,4,114507905,18618179,225732,59215682,17,15443992853,25163399449,7071998234,61030330777,15837487514,9847808531,50641588826,32709595802,24134325014,4998644687,15412884435,125858774,9826669593,22184670618,9413154329,20208985689,16738424410,3,234499393,89877702,10772162,11,23873385049,1818989146,14239068825,9532867226,10986620249,1503700314,993297945,14194476570,39762851417,34043651674,46585030298,1,52343874,20,2463453193,1188032522,17098014985,2515575193,202117712,81697477207,11446399576,46009623129,81419219546,12040118924,19042812565,8440447638,77789520537,40321606298,4970513749,20674848089,28511901018,28289901977,92257691034,10459059737,1,548315783,9,94867227033,3322687898,17640100441,10285617818,5670138905,6685615193,8398177689,39232366105,49907717786,1,52343874,15,37667549465,5066920218,5217603993,13672366665,24833610394,6906749718,10903110425,31940309967,62898480083,14848340950,58803352787,8382854489,19137820054,18142533017,37216916890,2,17481025,57867076,23,6126657804,4092182801,52669825551,63324275226,1288442639,12416635671,11476505370,146866635731,28287165400,46031287319,11176006681,27885839386,23639340113,30417794135,2707047513,65429664858,18410386777,10703648215,17049478616,25148581401,14733825562,26557113946,78213117594,0,15,31238144273,480637207,22012502298,42114171289,498881050,11991978773,15022146522,1713812505,434816345,2531415450,518055384,12679108057,10896340504,23560812122,15987639962,2,10279108,76331586,12,21859262873,7049535898,6683710025,2146226778,869696281,34374685647,21536457945,231007573,4191487321,9332266520,31402427994,10124572314,2,3716161,93474306,20,42455179537,41754083607,41605288217,7350485393,71723639193,35090256282,8514863624,19737498137,14833558106,1235833625,4574266263,22579278799,21539525658,3756831825,20960736345,57832862810,15452055001,22972454425,39177528858,24845649562,2,235089025,97963264,24,5672583191,3102822425,4707225626,6126657804,4092182801,20661027097,73402876313,12495786394,41952326159,12996940311,50060079642,18861437593,16836109082,8140612560,150731965395,18702476313,23639340113,9800082519,19429323866,12416636247,27753125336,37933258202,22821479961,63479293594,0]
private theorem ok_0 : checkLeafNats false 21618 G_1 L_0 = true := by decide +kernel
private def L_1 : List Nat := [1000000,0,1000000,690503,0,15,25601,5,2752,12804,12823,12825,12827,128018,2,11968,64015,25636,4,2752,12823,12826,12827,128050,5,5696,128015,64023,64024,64027,256073,7,2112,64004,64009,128018,64023,64024,128027,256108,7,2112,64004,64009,128010,64023,64024,128027,384090,3,3904,128009,64017,139,1,89,131,2,68,89,64044,6,4928,32010,32015,32023,32024,64027,32026,5,2368,16017,16023,16024,32027,166,1,90,384006,6,3904,192004,128009,64017,192026,192027,256065,7,2112,192004,64009,128018,64023,64024,128027,384082,4,3904,192004,128009,64017,27,1965584384,11727060996,25753866249,5885792280,50647891993,35666645018,20411674651,161545425167,18292613393,47081992472,9084694810,118158410011,46932890191,22042206810,333767314,58144944793,116710785690,23783457751,6415414353,4129285207,47269422169,93687862363,58783102107,18211894743,47405651481,31159588378,62281995803,0,32,16385152,7,2112,64004,64009,128010,64023,64024,128027,3,645354186,328556570,742393371,24578304,3,3904,128009,64017,4,302322756,701855249,1326499223,549311833,16384065,7,2112,64004,64009,128010,64023,64024,128027,6,3076271306,48612305,6872848215,2289114649,5437737754,4660246107,16386305,7,2112,64004,64009,128018,64023,64024,128027,7,353479104,1664055428,571947657,875757650,764501975,851939416,4385544667,24576066,3,3904,128009,64017,7,452022016,4407507652,1415063881,624275729,139156760,5016285849,3582552475,16385154,7,2112,64004,64009,128018,64023,64024,128027,4,2157184777,740254936,2500743449,37163547,16384259,7,2112,64004,64009,128018,64023,64024,128027,2,100114649,156111899,1639556,4,2752,12823,12826,12827,4,270968969,515512216,789417946,550780571,1639557,5,2752,12804,12823,12825,12827,4,322803652,270694360,1053948889,1673315675,1640710,5,2752,12804,12823,12825,12827,3,575997641,104251162,455442075,8192262,7,7488,64004,64015,128023,64024,64025,128027,1,589589657,1638470,4,2752,12823,12826,12827,7,143351040,1336504004,235600591,611858065,480512855,1828380248,1545235546,8192069,2,11968,64015,7,491543168,1900708484,907859785,31764625,493113368,1831835033,1322904410,8192260,5,5696,128015,64023,64024,64027,2,1766197017,44318875,8194308,2,11968,64015,6,1203842692,1669807055,3270118423,1574756121,739695194,2507608603,1638663,2,2752,12823,4,1632305924,3399137047,669221337,875340379,12290311,6,22592,96004,64009,32017,96023,96027,3,1344915082,561888081,687267801,2055175,4,4032,16004,16010,16027,5,3338718084,2835059666,4070250711,1998314585,4763507291,16385031,7,2112,192004,64009,128010,64023,64024,128027,4,1967158922,423623057,5497784346,3246890395,4096264,5,5824,32010,64023,32025,32027,3,149867204,1973579801,482371035,16385032,7,2112,64004,64009,128010,64023,64024,128027,7,666500544,199467529,872332433,4385505367,2010669848,846206105,1204139803,24576073,4,3904,192004,128009,64017,4,21327561,1003840522,628290392,444745051,16385161,7,2112,192004,64009,128018,64023,64024,128027,3,969346308,1219765783,455939929,16386314,7,2112,192004,64009,128018,64023,64024,128027,3,290258577,89480985,506317402,16384074,7,2112,192004,64009,128010,64023,64024,128027,1,2992267483,12288075,5,22592,64009,32017,96023,96027,6,675517700,2275615055,2990383703,19448985,2275615066,3100082587,4096076,5,5824,32010,64023,32025,32027,2,347416473,23158363,16385035,7,2112,64004,64009,128018,64023,64024,128027,7,585356288,739495690,484818321,566482775,443986136,566482778,436026587,9220,1,90,7,447396800,941887178,4514433295,720726487,973113048,1183609945,2726952347,4097165,6,4928,32010,32015,32023,32024,64027,7,38529216,1184418820,1389538511,2569155095,684092057,633852570,3186979867,4096078,6,4928,32010,32015,32023,32024,64027,7,254171136,472417732,1798318034,215809367,432802776,1094692697,2621339739,2055176,3,4032,16010,16027,3,149867204,938281241,486854235,4,914234056656345,693674300560923,420847058077273,1989510430463707,0,12,29801697561,2751693400,85433832091,39723029465,11610313817,88328406107,100550280665,76002698714,32783877656,284514440731,81340040794,20119922331,0,9,4794487385,17229661273,7764112475,440359744983,420142597594,485911975387,103246153306,96317294171,49072068251,0,20,6025453833,26153566474,48447451416,42838671641,115055358234,22427525721,31661326993,29197628057,703902520282,30916453457,171751445591,51894551641,250566734939,50220123607,643872572890,285879363035,11465864731,245368653402,133902870170,590623659675,0,14,59003695689,75859006040,260922815127,88608695385,97450386523,271042737623,82550765016,453768697305,128914752986,92539516379,102883857944,408007943707,18729690713,187883067034,0,12,161202203,81458012441,5449818395,146433430169,7154946715,6345909339,440359744983,420142597594,484429845979,83371775513,66257442394,44817454747,0,17,125949305114,62433186377,52860502679,177741804185,125933327322,23984833617,48211342423,37568250969,330041087067,155599156379,217765725657,144355440090,40597853721,394249852443,333135799898,65814779546,353016157915,0,9,49021637193,111995138649,15689532505,16157885595,7079663063,41158608411,38699828825,138645493339,27002893978,0,26,23614529545,566648842,14476509201,41998393368,3815182362,65590267931,15014269201,162819154194,114364133655,73909035289,88149901903,46110089809,37747262090,225818071703,137711805080,467482444762,36415841361,71139578969,321419568219,63620498578,432810362007,179654481048,304422241754,119055574553,62889514522,249961510427,0,11,2055377179,49021637193,30730494553,190188839577,9684997209,3824432219,7079663063,2342299099,62848243225,38816306715,27002893978,0,12,321885733851,33229718617,20928439387,138150303191,146064307673,164469753306,106189694427,16354842137,139125175835,233278871130,92081096346,63094466267,0,23,8630444050,6795825175,2441703449,31351136283,88661307665,7451308306,6900531479,45760708888,9816150601,32976204370,103701848727,90201142233,5325685841,18130576466,70638425175,23293953113,154319058011,33567106202,158925603995,64500930007,55909361177,108571031067,107096307290,0,13,3640414489,673829147,15380001353,12421554777,21695058583,39248606171,204327031961,16671163863,7107200475,24687969817,43642906139,27002893978,18122118811,0,18,71235277081,9730433609,46389949016,69933228695,11884245659,143367279577,3037897809,781558874,125332059227,54795752603,120708060631,216398894553,160496162266,4579345883,160198817307,71558940249,214320502362,67084687002,0,18,49589571865,10465919259,19761308233,26340176522,7403111065,20244603546,58976363473,136728646617,304177140699,62586504279,108016768090,36095865947,122377733593,275703498202,44070102491,59727087129,215876990618,307583288987,0,24,9685250066,5039243287,6561824793,31498788891,16680329481,74121117969,55460258074,94411145499,9816150601,10598134354,18556392082,109839344279,122337219225,125275390619,141276853207,5325685841,6941541458,111615128667,22060610711,73316668571,18070529499,32156927513,25999574555,153238980186,0]
private theorem ok_1 : checkLeafNats false 21618 G_3 L_1 = true := by decide +kernel
private def L_2 : List Nat := [1000000,365214,795840,17671,0,18,128001,2,11968,64011,128018,5,11968,64004,64011,64028,64029,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,128090,6,2112,32004,32009,32018,32028,32029,139,1,89,131,2,68,89,51244,6,3648,12811,12816,12819,25628,25629,166,3,68,88,93,384006,6,3904,384004,128009,64021,192025,192029,384065,4,3904,192004,128009,64013,128082,6,2112,96004,32009,32018,32028,32029,15364,5,1856,7684,2569,2576,7709,76809,6,5184,38411,12813,12816,38428,38429,250,1,92,128033,4,3904,128011,64019,64028,384076,5,10688,192004,256009,64016,192029,25,29955788814,440909848,11893981209,368971805,41484456196,2452934928,31725777176,29668421913,43100918045,5510509131,2341175888,11669246547,16181068375,13315719773,22830838606,10648376153,2130928477,62290195347,32861729949,9768199385,6373295448,27170317849,30484145692,19259459101,11452151389,0,34,24577152,3,3904,128009,64021,7,126540992,263438148,1549485139,805034325,1390757975,396251484,1878338013,8194304,6,2112,32004,32009,32018,32028,32029,7,162351616,2687939588,1198385353,99832141,884850960,2170601623,2362424157,24578305,3,3904,128009,64013,3,212906825,99998350,431906393,8192066,6,2112,32004,32009,32018,32028,32029,3,1280970697,311690318,716046809,24577154,3,3904,128009,64013,7,113534976,1334024201,1867177933,259135568,1863514967,764140505,1424696157,8193155,2,11968,64019,5,232656656,323634963,43766805,587134679,746101917,8193156,2,11968,64011,6,158835520,635859851,507316877,402279061,84119064,187449436,8194309,2,11968,64011,5,556486532,253746381,15229138,207675289,77846493,8192261,4,3904,128011,64019,64028,7,93854464,389029188,41084361,24947085,178150288,555634967,1047142109,8192069,2,11968,64019,5,440449412,828404179,39482647,375079640,185253789,8192068,5,11968,64004,64011,64028,64029,4,315287945,338910360,305423129,10197725,8192259,6,3904,64004,128011,64019,128028,64029,1,63326365,8194307,5,11968,64004,64011,64028,64029,4,67242372,306832087,167569880,675498845,1638662,2,2752,12823,6,1716221641,495131725,131112462,1801814167,2132054425,1325162397,12290310,6,22592,96004,64009,32013,96023,96029,5,2539301956,356218384,103992915,379386200,1505443933,990214,5,1856,7684,2569,2576,7709,6,14812105,1170947597,58241678,2034070999,719834649,973695709,24577030,4,3904,192004,128009,64021,6,1246954692,569349261,1639756878,1253008,403225175,3567636061,24577031,3,3904,128009,64021,7,250966464,1975969668,51852873,671903637,969443672,2015924633,642961564,8192072,6,2112,96004,32009,32018,32028,32029,7,77728128,468021956,1047304267,306768,727493523,338297879,573398429,24577160,4,3904,192004,128009,64013,5,1076836932,917880331,1145818967,667399129,1246221085,12288073,5,22592,64009,32013,96023,96029,6,1386078916,692904779,95201427,1207726743,440399064,1856701533,24576074,6,31296,64013,64016,192023,192028,192029,5,8182276,85624407,167894232,134828633,39989533,24577033,3,3904,128009,64013,7,299186624,957468932,843081163,2955039251,984113559,617013212,1310481245,9219,3,68,88,93,7,499733376,111494468,1673663435,1984419283,75238936,671327961,746211228,3277963,6,3648,12811,12816,12819,25628,25629,5,587296651,949959757,61379536,1453856727,1133794333,3276876,6,3648,12811,12816,12819,25628,25629,5,53812036,748507145,290342413,204128786,533507417,8448,1,92,6,1562780292,172655753,561689421,424086229,1229282841,1419426973,8269,1,92,3,503768137,601049756,37387613,8462,2,68,92,4,293947268,784491863,87028380,252236445,8192271,2,11968,64011,3,405778968,120707932,616461277,8192272,6,2112,32004,32009,32018,32028,32029,6,41802880,312095108,296397902,1080277074,562593301,1925471257,4922378,6,5184,38411,12813,12816,38428,38429,6,193417348,427261451,17168464,342618131,207013592,86380253,8193169,4,3904,128011,64019,64028,1,347737757,24583182,6,3904,384004,128009,64021,192025,192029,2,165282116,94265757,3,1287042289693,229963175859741,165662058129245,0,10,49155666201,81559540317,146433102553,5320336270,53128696728,6710387741,5138597335,23899641304,22984836701,33210615645,0,8,7710909001,6593115165,40570373277,69761455575,9223386584,80354956761,18019919325,36785780313,0,17,15889191177,137441423640,3645002009,42134262345,20054921817,585388893,38866686873,3750323216,51654218775,1504052248,16261444953,7691298141,3731699159,46249981464,39325902361,64340166173,21327193949,0,14,143292150045,25573605961,6551503758,52018279320,11650253848,59811513373,17919497560,31596512605,56352851415,130573575640,92513953241,39299474968,73459488345,215001212701,0,10,5858566749,23089054557,3158016919,8834298776,18631611549,68924397015,10585114136,37943776793,18656413273,68284827421,0,14,3505618973,6932992585,29882958551,40880030557,9365681038,18619778071,7936029721,1595679773,11864044889,89240413655,58693101017,32953857561,6660109917,73962841885,0,20,2838372381,29190955288,79411720777,15409410638,64045576793,19832116057,23744684953,27643863964,23823520791,13248836637,54845199576,124416173277,58159687127,36287489496,51611239897,85409912285,42732693016,76705154589,18494977625,27383568221,0,26,9342332937,3741851661,6754349077,16072437784,14038384669,9349984525,100275224856,67090051353,35737665820,9360257616,36570047058,13034492504,12823966297,70794322524,34226946653,6406189901,57511293783,16644612952,5432214544,17740555293,4708513109,43277620569,15260448092,15284946391,48257652248,73545258585,0,15,9119322397,84639982153,137475830361,10095186777,19495011225,26365527063,56782775645,45780977111,30166971864,2167813593,85174015512,73551881757,38114920025,15298311773,62866503453,0,18,36884635918,37662781721,63461892811,81835320016,110680470231,66298057437,36668592984,110334038877,31784514456,2526004243,57668498455,50425115865,44516455773,91385796055,14764168665,120794420701,21410952729,63313450845,0,24,15138709513,15042048014,5592866840,11841232921,10357125149,12705112329,8584487189,10394456348,34724803145,4563153488,30868476501,61652894295,24966030040,2709128013,5751305040,27179971421,5770171408,26228188185,21938709720,17006118237,10652636632,13923550681,6330414616,15950607964,0,15,26001166601,21907980873,72028414552,77350392413,18706305881,119926313879,1583149976,41656869785,6863791120,23009432605,24244495709,45780977111,45835425245,31123740184,28620928541,0,12,44536316189,14237897424,37291713241,578184024,11511718749,17086305303,14977610781,505156825,9001731543,19585078749,4919719449,35286931293,0,17,36321083659,40123937048,135707873561,47729369373,30668186185,18012787292,36098884189,28630594259,11044348823,105051444435,9277531485,43284125144,65665435097,18825037336,227212375577,35924870685,123411101277,0,18,21991596041,46601306382,24545120536,77923512605,8439935561,2178892365,13122507344,29686202968,41581761116,77034005085,8609317710,46467703694,5756650393,21180933469,24436090392,62564640281,106260145757,7453042461,0]
private theorem ok_2 : checkLeafNats false 21618 G_7 L_2 = true := by decide +kernel
private def L_3 : List Nat := [1000000,0,213929,0,9,1843213168700254147684,149414855731226981776414,78229579600714153530418,94985779610806342200521,121196765471414637032572,80221143413831971931207,76379284701059922211970,107611531094335849614529,92465352010988053773433,20,64001,3,6976,32022,32030,128018,2,11968,64015,128036,2,11968,64019,128073,6,2112,32006,32009,32014,32025,32030,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,131,4,70,89,90,94,384044,4,3904,192007,128009,64021,166,1,90,134,2,70,90,128065,7,2112,96006,32009,32014,32025,64026,96030,384082,6,3904,192006,128009,64017,192026,192030,128004,3,11968,64006,64019,128009,7,2112,32006,64007,32009,32014,32025,32030,384012,5,3904,192006,192007,128009,64021,64033,6,4032,16007,16014,16025,16026,32030,15370,4,1856,2569,2572,7705,384076,4,3904,192006,128009,64021,384120,5,10688,192007,256009,64012,192030,26,1579630607,2458832918,15407034393,6774810,5871124510,61609005455,17311670675,5917675926,11661377945,9257386454,5922783706,1521140190,36249588310,13038936670,35642888847,17681670942,33791984527,7947543505,29483037658,18578875481,8952849502,28313298138,5083075926,13642073689,9753130586,25544611422,0,48,24577152,3,3904,128009,64021,4,449838471,357638729,263914709,172636190,24578304,3,3904,128009,64017,4,659069126,135322761,384821713,216275225,24576065,3,3904,128009,64021,6,850368902,540742535,134369417,46619790,456022229,510971038,8194305,6,2112,32006,32009,32014,32025,32030,4,666855366,469366215,390532745,110929361,24576066,3,3904,128009,64017,7,174258688,809841414,15488327,499245839,1164961881,474183962,797189982,8193154,6,2112,32006,32009,32014,32025,32030,5,447313350,934924231,554277897,552817689,990602782,8193155,2,11968,64019,5,276577606,74686284,102740751,386072147,63935518,4097156,3,6976,32022,32030,2,203164167,18433433,4098309,3,6976,32022,32030,3,154196742,156900502,186656414,4096261,6,4032,16007,16014,16025,16026,32030,5,46049294,235647829,132243158,376029529,147066462,8192069,2,11968,64019,7,144700992,853687622,107079239,163441745,517033561,397267034,697446302,8192068,2,11968,64015,7,115341760,620334406,96158599,256585617,788808921,406736602,515863710,73728259,7,68928,192007,256012,64017,384025,192026,576030,7,1057358214,502487943,62251150,82101846,235921689,712612698,560294174,8194307,2,11968,64015,6,31189383,58191631,376256275,249718294,73964633,434744222,983302,4,1856,2569,2572,7710,4,213811975,214427338,105772433,427365598,985350,5,1856,7686,2569,2572,7710,5,5913735,38452051,82802965,446288985,140858910,8199174,3,11968,64006,64019,7,72392960,664281414,667341582,303414289,448479385,215218458,830475294,24577030,6,3904,192006,128009,64021,192026,192030,6,59969606,130060999,31899721,225570510,90282713,117594910,24577031,3,3904,128009,64021,7,215355584,91957318,11390919,164915089,53961493,52509465,199182298,24576072,6,3904,192006,128009,64017,192026,192030,7,7677376,691383046,250953671,465840846,179424597,337116186,579313758,8193160,7,2112,96006,32009,32014,32025,64026,96030,3,267410310,4778321,48756318,24576073,6,10688,192006,192007,256009,64012,192030,3,7959815,214980879,335821790,24576074,5,10688,192007,256009,64012,192030,5,155289862,641460111,524177363,200932502,9371230,8193033,6,2112,32006,32009,32014,32025,32030,7,174883648,1181474438,482022471,299806476,113846549,749468954,866564062,9219,1,90,4,184471751,24172940,88738643,110149278,24577163,4,3904,192007,128009,64021,2,23512345,186825182,24576076,4,3904,192007,128009,64021,5,51958662,143271111,160543574,202350233,456709470,254208,5,265,3210,268,2009,2014,4,871062857,702605841,534475353,248509214,254029,5,265,3210,268,2009,2014,6,181020359,293257299,748539797,897172758,501352601,1804598622,24576270,5,3904,128009,64017,192026,192030,6,173677382,125174799,217645715,312777494,335257242,292397406,24576079,5,3904,128009,64017,192026,192030,7,21970624,37756358,111876105,159796753,187034137,11841050,168955678,24576272,3,3904,128009,64017,1,501462558,8199178,7,2112,32006,64007,32009,32014,32025,32030,3,1373511,36043468,83677971,8193167,7,2112,32006,32009,32014,32025,64026,96030,1,58486302,8465,1,94,5,142071686,95593417,418531406,69861401,330265246,8714,1,94,6,351972231,341401873,391293845,273383897,341039962,314731806,8713,2,70,94,4,67393351,3337738,1485580,87483806,12809,3,70,71,94,2,83791564,32584990,24576263,5,10688,192007,256009,64012,192030,4,20376582,240088975,302331094,100805470,24578311,6,10688,192006,192007,256009,64012,192030,1,82460894,24577034,5,3904,128009,64021,192025,192030,7,6841286,360144263,168404297,685433998,144368273,132888345,123366750,24576257,5,3904,128009,64021,192025,192030,4,613648198,527761097,942693337,939157278,9220,4,70,89,90,94,6,232416775,133609427,62955349,379954902,298416345,439826270,24583175,5,3904,192006,192007,128009,64021,1,299685447,9234,3,89,90,94,2,68584967,214051038,8335,1,94,7,28527488,413240007,131124620,105289745,4175833,338963610,285899870,15375,4,70,89,90,94,2,268760025,50579486,8467,4,70,89,90,94,1,286593886,2,92856063395422,120459834357662,0,7,1137226121,3078758809,21934846366,9458262494,9405396062,1074861397,3011368345,2,125785920,18432129,5,19096760905,382132817,9975846238,25908389278,25109743518,4,470121472,43431042,106511937,76015875,8,31300731465,61551891038,4878357278,598402129,9593549913,14564885598,15147984478,32403134366,1,357567427,7,6967951753,13977432458,22825984409,23195259294,9130648158,551936798,6708667998,2,203257409,179354243,10,12374155657,1575899530,3288355217,41522504089,40351764894,7823679946,18113864342,26533000281,6918984798,12535080537,2,433415296,132018244,14,14553518486,5554819481,24123761110,29518008798,7209865822,9827005214,35605476238,20557558681,5241861075,61208548310,6970983518,7580030163,27876050134,8233682326,4,20007237,26555010,95184897,243523203,9,10795340169,5046403481,27417395614,12070359625,32083743321,19936543326,4819207379,7771375193,12145235870,1,404030081,11,7849419214,10921771477,1031819734,8762831321,775443225,17198699294,49044390873,75109012446,6507349081,7281804958,5212714910,3,189785472,89775681,44113731,14,3895849361,9117061534,9261765193,1820750417,42526974553,27050562142,13017834133,24516440726,10997842585,4297654938,3257713438,3956466777,14082737246,989546073,2,950406,140508801,13,20338925971,170127765,15592546713,2305429914,3378356638,375898581,3267007049,2571547230,2029048606,8192640094,20716578003,4210521301,6428738966,3,46851392,26916930,25566407,12,49338020234,19105272209,55591023001,34350211486,22213210697,7956443742,15182431001,6950785822,155886673,24513217625,9521837150,29837215326,4,2067202,45209224,326597377,246532867,6,16935436873,3456660057,2622092382,46437004889,58894448222,1755621022,1,146850561,16,20508889493,12423786963,11890934345,23994712654,11848074014,85227844566,52769391582,71319057619,16985363670,1946006869,5698549086,11787974038,3089733017,21936858526,12664571486,6359111326,2,86341056,30468360,17,13978149327,5302403539,1754100182,5922783706,5420941790,1210413713,69899363283,67220669398,42054267865,91479204830,5267756113,43192489171,13627880662,32761095574,43411453342,2965890649,17956800414,0,16,6691754385,21514920345,9196548510,1736958425,9659814473,16273117770,1665372753,12065477214,10691138186,7407211157,48773874329,5644321561,7828542553,18812060766,16110331230,21764777566,1,16802118]
private theorem ok_3 : checkLeafNats false 21618 G_9 L_3 = true := by decide +kernel
private def L_4 : List Nat := [1000000,0,0,0,0,19,128001,2,11968,64011,128018,5,11968,64007,64011,64028,64031,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,128090,6,2112,32007,32009,32018,32028,32031,139,1,89,128003,6,3904,128011,64019,64025,64028,64031,384044,4,3904,192007,128009,64021,128006,4,11968,64019,64025,64031,128038,6,3904,64011,128019,64025,64028,64031,15364,5,1856,7687,2569,2576,7711,137,2,66,89,384012,5,10688,384007,256009,64016,192031,250,1,92,128033,4,3904,128011,64019,64028,384014,6,3904,192007,128009,64021,192025,192031,128082,4,11968,64011,64028,64031,128114,5,3904,128011,64019,128028,64031,23,15481450953,23161012693,59442450905,21875081692,24605024735,78193225,14884627036,27256197847,41918354137,5095183199,24852390812,2021491735,47235597458,99444229335,97647482073,22941947103,1697047900,11108328799,63897552343,145672271321,58809636441,50573006431,35790026527,0,42,24577152,3,3904,128009,64021,5,1417673863,905775241,331228946,157908057,871780831,8194304,6,2112,32007,32009,32018,32028,32031,5,7034759,1457775506,269705175,681807001,12325724,24576065,3,3904,128009,64021,4,388818375,669574473,259020309,382571615,24578305,3,3904,128009,64013,1,261340173,8192066,6,2112,32007,32009,32018,32028,32031,7,205804480,566301191,56990411,162211667,154931545,243311580,593337695,24577154,3,3904,128009,64013,6,384267079,52731017,1325184722,732795287,56665116,544830431,8193155,2,11968,64019,7,20444992,597923335,704386953,3716493,278041232,136621017,357602399,8193156,2,11968,64011,7,6169152,7723074,402569415,250799115,47916560,679366359,15815452,8194309,2,11968,64011,4,792603271,310713421,7678354,317083103,8192261,4,3904,128011,64019,64028,7,18911488,61238279,1177280267,443993875,372779865,869405084,601434911,8192069,2,11968,64019,5,225534919,424018955,124738835,601325527,448043743,8192068,5,11968,64007,64011,64028,64031,4,463272391,79563661,21241104,271567967,8192259,6,3904,64007,128011,64019,128028,64031,7,75503808,31084802,99718407,93974613,388304919,241747804,181950495,8194307,5,11968,64007,64011,64028,64031,3,634181191,378584841,119724831,1638662,2,2752,12823,7,18201856,26617410,2343775435,251708621,119696914,9810455,363315999,16386310,5,29888,64002,64018,64023,64031,1,300851079,990214,5,1856,7687,2569,2576,7711,4,483685511,263859977,267452633,778088735,3277830,6,3648,12811,12816,12819,25628,25631,5,234446599,500157385,166095381,20741399,354573660,24577031,3,3904,128009,64021,7,117117120,1458179591,1540219659,982733203,2564831319,1087128281,783729951,8192072,4,11968,64011,64028,64031,3,225895047,245895501,86818655,4916360,6,5184,38411,12813,12816,38428,38431,5,302821575,982693835,1021271255,593673369,413741663,8265,2,66,92,1,110830729,24577034,3,3904,128009,64013,7,51145856,64105218,274319239,113048525,1513421139,113429721,628817628,8193027,6,3904,64011,128019,64025,64028,64031,6,927602631,1630366923,425560403,1753958167,1132073945,1002733983,8448,1,92,7,99000128,336340610,336871184,44146325,788719447,822539868,834629151,8267,1,92,4,479112263,28125333,62242076,170079263,8192268,5,3904,128011,64019,128028,64031,7,88142528,320879298,474658247,21267664,297508053,61651735,804664223,8192077,5,3904,128011,64019,128028,64031,2,401665753,472753631,8192270,2,11968,64011,6,344124167,323723721,241371605,314934873,606533596,768800863,8192271,6,2112,32007,32009,32018,32028,32031,4,213996944,697555,119131541,637473879,15369,2,66,89,1,4248991,1638480,2,2752,12823,7,41292864,716145035,28818064,532784595,16343577,1435105884,225097055,8199184,2,11968,64011,6,1503898951,628012681,683072334,426905365,755053079,1489149343,16385040,6,2112,320011,64016,64019,256028,128031,5,1222371399,614442957,269754446,346899225,318624927,8455,2,66,92,7,57327040,196482,691894471,258477707,308820051,338548695,650441311,24583175,5,10688,384007,256009,64016,192031,1,49268569,3277964,6,3648,12811,12816,12819,25628,25631,3,301784647,161378773,694406620,24576081,4,3904,192007,128009,64021,2,325421769,239808661,8199180,4,11968,64019,64025,64031,1,271877663,10513,2,66,89,1,66390605,8193028,6,3904,128011,64019,64025,64028,64031,7,85143232,390941895,967679698,356451669,128771033,209690652,278366047,8466,2,66,89,4,849874247,693411403,429739021,573747679,3,222370018685407,312657236547039,221138471573471,0,15,1400721567,92644180439,29231829468,3377672777,47394210396,1942361,6199272287,1019597855,1764373719,171301750231,208889501145,79791523295,89206969945,100500403807,6825666332,0,3,7005578079,8862037023,27591960348,0,11,17899475411,18649616853,934097625,8291853023,11009958745,29613937695,14581642451,2548794719,17513195103,42646132508,6946494431,0,10,25410875863,8755495391,18771174233,1573049369,3192628565,1017521503,12220880343,40444327513,96467048031,15886645215,0,12,66025697439,42255847881,30162129369,42418573788,16684671455,12702810697,47764091484,76452333017,33217099353,84577863263,50109994783,37419190239,0,22,8548302873,11567693855,23909052567,60284567705,12013260959,132894118347,1010930133,51848069591,6820287065,27058885325,123007378143,70648653,76407706455,58746164057,9529771159,19939304607,54435546332,940283221,32940873175,74310428252,668456543,33511892767,0,19,1447763977,77907165321,15286841485,159968026783,61506535881,62777164237,108197142990,13267759691,22415565392,143333900889,29176676959,12506854221,40041112407,21808264338,18432451735,15476573535,24011073113,191155844703,27958384607,0,16,68773827017,58405589454,43508937177,23589012041,23305278044,25476182623,12526097239,4166804319,29284529183,46554416339,24035493081,33731663196,28912707033,16279955033,41345656415,52812953375,0,16,37956559317,5994308055,48059863516,12587209183,29602210377,21635662428,5172826975,34370184345,10285450399,11944256727,77998998999,85834290649,25796093407,9766688345,18676573980,42921096991,0,21,2083323929,10234302492,1487405087,14389260435,45392375959,51112501401,39432446111,34193117648,33210917330,13885014485,10928976459,16489230937,36907893461,80616641431,4882416656,31155524639,1167648085,23740405079,44143854937,10808288727,404698719,0,15,6063104031,96258654667,46759293399,30492905945,182377071319,108662895321,132808360671,115698140371,173167961303,178094253273,123875009759,25900860887,28654061017,16366331359,18024064799,0,11,10793239001,11903820252,9896104540,77276099287,59304587993,22799193,10035758303,51571750495,47153702684,61140506399,21553194975,0,18,6218932683,25463476691,65920004572,39632646873,59225752284,77896467167,84971205843,11870303447,26055480537,101052171607,87365584217,4405515612,40918418783,163606115804,9233892831,17116968537,104846485084,126413846303,0,18,102793077195,73528226259,81543741911,85145424345,31374823903,99695932107,43557733075,201049268951,157070590681,121803150047,47305082067,78874039511,96509134041,60488066271,12632757721,22312506975,57986254623,11954636767,0,10,24019444183,32568734169,19012977225,62922904281,5115728729,14453298015,11797804057,1228354783,12921648924,21411182367,0]
private theorem ok_4 : checkLeafNats false 21618 G_11 L_4 = true := by decide +kernel
private def L_5 : List Nat := [1000000,0,0,0,6,119462007607307122750688,37041935703400164703359,43166436761817278626945,59546968662719670969508,34334622137540590879766,138699192560400369794073,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,131,2,68,89,576044,6,10944,64012,64021,96022,192031,96032,134,4,68,89,90,96,166,1,90,153604,6,14912,38404,12808,12821,38422,38432,576009,6,15936,32013,32020,96022,192031,96032,250,1,92,128033,4,2496,32008,32029,32031,142,3,89,90,96,384082,4,3904,192004,128009,64017,242,2,68,92,144012,6,9216,8012,8021,48022,24031,48032,25712,2,2752,12823,51320,5,2752,12823,12828,12831,12832,23,2934813129,18919293390,3243254229,1364402713,5129015895,7795675854,569594652,6806340503,620409813,8665879516,64690848793,64703976537,35234912,1322919072,4643026133,1862149401,4033885657,958694880,815752799,2085287520,1212266268,2028922656,2032470048,0,43,24577152,3,3904,128009,64021,6,195771463,214532239,1649725011,380673303,243085916,496809824,24578304,3,3904,128009,64017,6,672593284,146057609,44652621,908446162,274826967,132504288,24576065,3,3904,128009,64021,6,50753164,157481871,747038547,449006489,544180124,728473504,24578305,3,3904,128009,64013,6,154361545,245840781,43717970,504005207,337873817,144175968,24576066,3,3904,128009,64017,6,63347719,126519880,121028172,408157329,666289302,389996383,24577154,3,3904,128009,64013,6,452140103,741584395,59678863,727541655,402505561,431302112,24577155,3,32704,64008,64021,7,117284100,375958599,1247664587,650031055,25102867,131167255,210506784,24577156,3,32704,64008,64013,6,62100484,87235597,45588882,3423700,55545495,549892121,24578309,3,32704,64008,64013,3,57194520,50497305,144832602,8192261,4,2496,32008,32029,32031,4,72687236,56759563,1044934863,253799831,24576069,3,32704,64008,64021,7,105318276,81753740,221479117,287247312,339932947,13010391,139456608,24576068,3,32704,64008,64017,7,273799684,375768263,430531728,379624913,9029333,24241431,73716056,14745859,7,3136,64008,12812,38417,38423,38424,38431,2,384844249,44362528,24578307,3,32704,64008,64017,5,24702282,193296396,57794193,98360026,9024160,1638662,2,2752,12823,6,65742408,18934796,377983379,230056087,20459807,395425248,4917510,6,8768,19204,6409,6420,19223,19232,5,72600900,84304657,505436249,40098906,242070428,9837574,6,14912,38404,12808,12821,38422,38432,6,141306756,12133960,928267147,143364751,159771159,112446176,24577030,4,3904,192004,128009,64021,7,321514889,12636748,268678612,401215317,22245656,415884313,3072479,24577031,3,3904,128009,64021,7,137420100,460360264,1493822925,1490277585,1254729301,170211031,139229792,24576072,4,3904,192004,128009,64017,7,220132356,246732363,15271116,145743565,114690704,111725719,29244256,3276873,5,2752,12823,12828,12831,12832,2,246018255,379623063,24577034,3,3904,128009,64013,7,158829892,763468237,792830929,1403959763,519629205,456220246,194649688,9219,1,90,7,80571785,31994444,584683412,675555861,46234263,56203288,40219103,8448,1,92,7,105288396,905590866,625748565,121584598,27429532,436390943,270882336,8267,1,92,5,511145092,99503817,61623186,95372183,408821596,8460,2,68,92,7,550814532,125985863,164534732,235089364,1237207,239588061,359860960,24576269,3,32704,64008,64013,3,95808912,19173843,27723802,24576270,3,3904,128009,64017,5,75153872,8342803,76630293,375190169,66910496,36871177,6,15936,32013,32020,96022,192031,96032,6,146710791,18566280,160974731,173918287,14417687,220035936,1638479,2,2752,12823,7,161581320,412642893,362721809,420748245,293307350,35578655,217321376,24583183,3,32704,64008,64013,7,6323712,192596744,59185932,113935701,136624087,82312159,147382944,9231,1,93,7,268519177,424824525,464204881,215711125,7516631,7818264,152140319,3277063,5,2752,12823,12828,12831,12832,3,1519277003,541817935,189805271,36864080,6,10944,64012,64021,96022,192031,96032,6,146298889,32477261,246270226,122213783,420155801,14968800,15372,4,68,89,90,96,4,37323088,28376917,47668759,20006304,9220,2,68,89,3,62520711,198106511,330183251,36864273,6,15936,32013,32020,96022,192031,96032,2,187881743,145306400,9830477,6,14912,38404,12808,12821,38422,38432,2,208368273,18860640,8464,1,95,6,419626702,109126101,33942038,112080345,236134042,52670944,15378,2,68,89,1,70212119,15371,1,89,6,28188873,210302669,56730894,230044119,286040921,194261536,8467,1,89,3,184341773,71541527,87170521,8468,2,68,89,1,90323543,0,0,5,6783251040,32373842848,972469600,34626778912,261826592,1,644617472,5,10113147996,12299924951,11988153945,14169347680,16225666844,3,29436161,35774978,33399683,16,45520687703,9578369632,64964625056,8369005327,21037773719,9143399379,7206073308,66604860627,110644192476,22340883801,12968883552,18857748057,95028717148,42094192224,7533471520,2256070688,1,25279681,6,9724039776,11791422169,22531253459,6564415065,9794618976,8704902944,2,216936320,3325185,11,9391018903,1346270289,1016374364,165123168,4389545305,160064983,12171011673,46437238368,4554311452,12555487008,12933498912,1,14112128,10,18524336736,269812505,7815267159,22135325647,425841625,6617007575,25575646809,6225618524,29254243936,15005845280,1,273841280,14,20736880921,6739026208,578777689,2176111438,28605969239,39908098905,24052548448,19828872345,28082324640,1399362771,8033187287,447104473,1943512672,7056619360,0,17,23141859936,3397718871,69596341143,631600032,8840917980,243004432,12601238553,7000048732,4449940693,2217141719,1464706521,6988473824,2922731097,13781157471,15894238816,2582619936,4202534944,2,69985728,22573700,11,1090446157,1008882519,4702356313,4935496544,41656378263,29005374368,10233943065,20913919187,8267838937,22918465120,789964832,1,5426881,15,5217587481,39102276115,5114294880,19075683027,2505298780,15906718606,789017623,7721690201,3533604055,286717271,729400672,5801002528,20477154905,1231087194,13335988000,2,179060288,112734915,15,26429911319,10465423959,30919299680,13332579100,4613841741,820282199,14207239001,17915110295,4184949785,1509102684,2560181728,1228084825,7891162908,7017895712,3771709280,1,110619333,8,73806705369,10618630999,8309637977,22040019872,9827632480,5916579289,7934047833,25275450976,1,175177472,10,17063403987,9183523347,25184945056,29838652627,4326393175,784307552,13600159321,11086542432,16069617440,10333046816,3,40108672,22980929,20979650,17,11227222297,11178549536,18850136584,32248582675,11512730199,2890973792,2278785817,901546839,480674652,23092302743,11702272975,13642331097,8127489241,2882242007,2647213529,8482043488,9226053408,2,85121152,42809155,20,12946542871,31067844889,5304099415,8693940825,18310201952,59529732761,4790813517,23920096288,5231580252,29683467360,8874173586,3356345557,3932763424,20338009,15401788825,4557387168,8659539418,10450839072,6280402716,317601760,1,42735301]
private theorem ok_5 : checkLeafNats false 21618 G_13 L_5 = true := by decide +kernel
private def L_6 : List Nat := [1000000,0,0,0,9,52130855158602303409166,98654086803473509348640,37464960901981568812368,94163444598740223051123,74554566336547332867403,56743084229679928227069,32946306752314800653471,77639715289018497627402,115564666250291424812269,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,131,2,70,96,19244,5,1088,1609,3221,4825,4833,134,2,70,90,166,1,90,384004,4,32704,192006,64008,64021,19209,5,1088,1609,3213,4825,4833,250,1,92,1185,7,64,72,141,80,215,416,225,142,1,94,384082,4,3904,192004,128009,64017,242,2,68,92,180,2,68,97,384100,4,3904,192004,128009,64021,25712,2,2752,12823,22,4413075481,551460897,12732248345,14780621089,1587798553,8635302481,6001353313,8361058955,6644814479,2866025182,5778764633,295265169,4121048030,6937592865,2065306713,613889310,2576172508,5106034272,5001209441,1060030240,16940885793,16699979681,1,106925440,46,24577152,3,3904,128009,64021,5,407704902,271205962,42854997,402148311,773405409,24578304,3,3904,128009,64017,4,402052166,103733201,254531348,49501335,24576065,3,3904,128009,64021,6,180740998,42634249,842002826,370349077,70583127,137241633,24578305,3,3904,128009,64013,6,99966854,295410573,719705810,51509652,159212631,241743713,24576066,3,3904,128009,64017,7,78471744,290440004,156886860,51911697,260287646,395534432,252293473,24577154,3,3904,128009,64013,6,15522182,92609291,212897805,171095124,513687063,285408161,24577155,3,32704,64008,64021,6,235723716,297955334,187716875,403004943,54379927,351683105,24577156,3,32704,64008,64013,5,50429956,44875272,183828875,123686671,19087904,24578309,3,32704,64008,64013,3,154446282,51993109,43530401,73989,7,64,72,141,80,215,416,225,7,20151936,224772292,296090696,109736461,37848529,92383446,63142873,24576069,3,32704,64008,64021,7,384182084,1160838,107148555,297045261,240591185,116403863,183249569,24576068,3,32704,64008,64017,7,38535552,272474884,38163149,222344084,3591132,182884704,343249377,73987,7,64,72,76,145,215,416,225,4,96818054,2072337,122470930,159175961,24578307,3,32704,64008,64017,7,21873024,575869131,264051724,126472341,17371159,51506976,49711073,1638662,2,2752,12823,7,7655424,382250505,78222605,59351509,13885462,15806169,193689377,1640710,3,2752,12806,12823,1,128951371,24583174,4,32704,192006,64008,64021,5,24175238,260491467,270523855,23305620,61516119,24577030,4,3904,192004,128009,64021,6,129820740,915692298,242532493,30133652,129780569,29860572,24577031,3,3904,128009,64021,7,263027712,84409990,606134984,469950669,80406804,234083991,19680225,24576072,4,3904,192004,128009,64017,7,7888576,12069060,106356358,55946825,108193869,23687888,240810135,24576073,6,22592,64009,32013,96023,96028,96033,3,115393284,302262987,205676943,24577034,3,3904,128009,64013,7,86416960,911956804,72616269,264810065,446442006,263068768,559948449,9219,1,90,7,68236928,18995274,191133136,62549653,19525655,216281756,141328993,8448,1,92,7,109756800,461237705,112683025,333728341,162440343,87302876,246161569,8267,1,92,4,83755652,273248713,266630090,228529687,8460,2,68,92,7,15753856,359011524,376173960,113749709,187024337,13163543,64329952,24576269,3,32704,64008,64013,2,41219980,7930455,24576270,3,3904,128009,64017,6,83581835,18351885,86308884,129863319,213401305,101652705,1235977,5,1088,1609,3213,4825,4833,2,320461331,180878817,1638479,2,2752,12823,7,37619776,121661254,78601868,115369040,197735580,81103902,137606817,24583183,3,32704,64008,64013,7,268702532,20921158,199558729,548898764,450613965,127174741,40338721,9231,1,93,7,14308672,124700941,80961045,38511127,12413340,7386400,85648993,24576263,6,22592,64009,32013,96023,96028,96033,5,90375428,20081926,602525515,612690127,96715671,1228880,5,1088,1609,3221,4825,4833,2,70486477,24885217,15372,2,70,90,2,1048332,81309077,9220,2,70,96,7,515193608,88344587,158941327,54885332,285071127,35401376,125607521,1229073,5,1088,1609,3213,4825,4833,3,103936394,34706060,127750357,24576077,4,32704,192006,64008,64021,4,10089226,42178005,5793047,50853153,6881552,7,1728,17933,10256,15385,30748,23072,38433,4,363409353,277259662,415961,123373793,12294,2,68,97,7,22236608,220192196,46156742,59726281,131699405,1183056,84997402,12807,2,68,97,5,412049995,196147855,87649108,117186199,62572449,12306,1,89,6,63825481,236904461,282208462,146493399,36174681,177563681,15371,1,89,1,138050841,24578316,4,3904,192004,128009,64017,4,311105862,58096393,59544142,149249173,9235,1,89,3,204792717,156176590,80611937,8468,1,89,1,3270177,0,0,3,1122611863,1432368471,1098102817,3,46269569,93644930,477977027,2,16652366423,8358958551,3,31341824,5453508,513951426,11,5620392521,125313689,5890695969,13058663319,4972041185,20331226323,7192671703,898926177,7296907041,8311109665,5095237729,3,127534656,4730565,113461698,6,7066006089,494617377,1126528341,1964811617,3044427223,1097267233,3,9142276,9578885,44027203,10,12906774940,4377420361,163750881,2587596001,1820222748,7296292257,3195557465,7292126816,6251304545,3474319393,2,155227718,215552194,8,12320997785,9831744073,934359639,304714465,11949556705,581076439,204523105,9193572385,4,106974727,189246528,180100870,11884421,8,23749906721,5558825545,2936230477,13760189015,8357921569,10821870817,1353119191,2577802721,3,230967552,182843397,126797378,16,251060809,3505070669,6358233682,684421719,4095300247,3489596193,2460869601,246391897,961201244,13261255905,10806195676,3970405977,9212458590,7079278177,3830732449,3706038177,3,137576320,26646789,66390274,12,4970742049,663122329,7190102605,4665188946,7912989271,10812220385,664163409,14828041441,1875973472,1576773084,5104588449,2282170273,2,93966016,275225157,9,9802769049,2626273,804832345,5022450913,4287350103,5170755031,5576418910,7451711521,7374624865,4,53606212,13482696,177105989,134639426,12,4580991388,27045179977,11818508887,1411625749,209240921,1948365793,7186998425,13101429985,2024642007,7238792673,14668285529,7449708577,4,274385344,86847686,9789893,126600451,2,3660120649,4038988375,5,43695876,79724614,257007173,33606594,466190851,10,16072761929,3067667085,188482649,11487651027,9046414561,1177241047,6844335585,3535382105,2633103393,5740853345,2,293902149,227362307,14,3075510561,12982964633,7909454369,14943711831,15222854236,2417820624,24352789459,21461009377,789026003,20237800672,10892670177,4998800727,4595082716,7330560033,4,80673412,92900870,185064069,617601923,20,198922265,9042592009,6583050521,6818968137,11603440210,26261148249,2846118496,5639697121,9087918930,6203601753,9940353948,23465186273,15299376274,1140835609,651142556,15106369118,9740052064,1097869086,15563560993,120383585,3,166927040,64261382,287498563]
private theorem ok_6 : checkLeafNats false 21618 G_15 L_6 = true := by decide +kernel
private def L_7 : List Nat := [1000000,106448,0,0,2,50629712327377430824181,84727301082826549142611,21,128001,2,11968,64011,512018,7,46016,128018,64023,64028,64031,64032,256034,128036,2,11968,64019,384073,3,3904,128009,64013,384108,3,3904,128009,64021,128090,5,2112,32009,32018,32028,32034,139,1,89,896003,6,27712,64013,128025,192032,128033,192034,384044,5,3904,128009,64021,192031,192034,19206,6,1088,1609,3221,4825,4833,9634,896038,7,19136,192021,128025,128028,192032,128033,320034,15364,4,1856,2569,2576,7714,137,2,66,89,384012,6,3904,192002,128009,64021,192025,192034,250,1,92,161,2,66,96,384014,5,3904,128009,64021,192025,192034,2048114,7,69312,64021,640023,576028,256032,384033,448034,150,1,98,15464,4,1856,2569,2576,7708,169,1,95,24,8154374169,5770559522,8081687122,13262324311,2598584921,5864198748,13110194783,48531784290,3759686489,3893826401,2887058466,7565026450,1361089877,1940596057,8468763996,3780224351,4821673314,4037502425,13886686689,7495693921,1141483292,3124475873,16984893474,646551650,0,46,24577152,3,3904,128009,64021,4,855029513,663154327,959335455,2832546978,8194304,5,2112,32009,32018,32028,32034,6,936491026,603267287,802575065,22397980,41969249,390293730,24576065,3,3904,128009,64021,5,598482569,382508565,428860892,104731999,19641122,24578305,3,3904,128009,64013,4,491121293,333488914,173833175,154891554,8192066,5,2112,32009,32018,32028,32034,7,157303936,85143874,44105426,140774999,340123679,261207968,668494562,24577154,3,3904,128009,64013,5,198375433,41225241,324029916,537802591,857116514,8193155,2,11968,64019,7,47035648,481063243,519441298,522013591,672524575,225724576,1099222562,8193156,2,11968,64011,7,44354688,175668429,298629778,223621847,351382303,186328096,83876258,8194309,2,11968,64011,4,93594187,107781904,249494560,571337442,8453,2,66,96,7,91869376,185384706,188453965,220477970,45850583,332613664,422467554,8192069,2,11968,64019,4,72543757,8559385,67192927,245098402,32768068,7,46016,128018,64023,64028,64031,64032,256034,4,25520578,223499726,193437279,888716066,3277059,6,2752,12823,12828,12831,12832,25634,7,49126720,177613961,133020373,343881049,193199836,336847201,384477730,32770307,7,46016,128018,64023,64028,64031,64032,256034,2,6812873,634201698,1638662,2,2752,12823,7,375242242,1250320,133986005,503836889,312103840,35543585,177524770,3074310,7,3968,16002,8009,8018,16023,8033,16034,2,59255753,308841805,990214,4,1856,2569,2576,7714,4,19965257,239320151,11113308,429555106,14746630,7,6464,38402,25609,51221,38423,76833,38434,6,9048258,86093261,20872846,23657431,52751839,283522466,24577031,3,3904,128009,64021,7,158651968,646772098,499675723,155276496,672481170,34401367,528000672,4096072,7,3968,8009,8018,16023,8028,16033,24034,6,3123074,145724429,29188688,211515929,80626848,76393249,9352,2,66,97,4,208639511,33809376,74340449,477743970,8265,2,66,92,2,124321687,30836511,24577034,3,3904,128009,64013,7,1130915074,117127629,454230546,53420501,270640727,866113120,1047122722,57345027,7,19136,192021,128025,128028,192032,128033,320034,6,57440130,422976521,27769421,371078542,54376735,108411106,8448,1,92,6,32992064,691816450,342974217,430780501,156860759,208029409,8267,1,92,3,666470364,159326113,457939810,131072268,7,69312,64021,640023,576028,256032,384033,448034,7,797097282,32806217,60730581,297456343,218696860,432476641,748788258,131072077,7,69312,64021,640023,576028,256032,384033,448034,2,281215959,109742745,8192270,2,11968,64011,4,496564361,322633564,125645343,779169570,8192271,5,2112,32009,32018,32028,32034,5,261368521,47686349,522444430,136897121,625012002,15369,2,66,89,3,122071893,97639903,27112674,1638480,2,2752,12823,7,122243328,78085314,11477769,114070549,47961180,24137311,151194722,8199184,2,11968,64011,4,85297417,10469582,130366613,165862050,6554640,7,2112,6413,12816,32023,6428,12832,19233,5,152301705,15432462,90726485,65995161,15908514,8455,2,66,92,7,40093698,466420171,279990418,815792855,74005087,141159008,933911906,14746764,7,6464,38402,25609,51221,38423,76833,38434,3,160587733,146234396,22973218,1235980,6,1088,1609,3221,4825,4833,9634,2,90485781,40316194,57345028,6,27712,64013,128025,192032,128033,192034,7,55430656,164597707,81085331,409184151,372178143,97143264,380407010,8465,2,66,89,2,38998549,49087577,983122,4,1856,2569,2576,7708,2,180357321,362448226,8275,1,98,1,202012105,24578066,3,3904,128009,64013,6,5705538,313155081,282538893,207627598,282694551,69222050,10243,1,98,2,384960846,309268375,6554130,7,2112,6413,12816,32023,6428,12832,19233,2,295788301,137156505,12308,1,98,6,397837001,56349909,68288535,264581596,88113247,420976738,12306,1,95,5,11897929,458179597,495648338,190738015,90485794,3,26904382838242,4001794848866,47346728986786,0,11,15033967177,18991026780,28997317337,4807869273,942658402,97027073506,6982870617,92037650018,5200852764,9837099042,36109174946,2,220737152,5861249,8,4710113884,4607350231,9291470425,155530847,31003792994,32459302684,199206690,882890850,1,42207105,12,11693986377,8813134428,17433539289,13033886553,4623004514,1707566114,3821327703,9809622487,1272223321,22864078434,14034183964,2910910498,2,4492096,44714049,7,3611235669,5848675799,21423064546,5438539353,27115906850,12340439074,14740572322,1,54619904,10,19083960924,17173566050,7542281378,4039951961,11693762140,6014649954,20870510364,6622574370,34429026,9842940066,1,9201857,17,40670380761,12351767385,30090076,126735381,4079256601,19829535968,2408699105,3340862805,11973334370,1960551897,16224618079,40083621474,427292450,3660654561,1551935522,10822453346,15776946338,1,104576768,16,29320286809,15307789013,1899836252,14548935575,312353826,594036055,7313204569,9995134304,5953934690,32230708703,10462791138,14544266841,10002224737,5896513503,46511507426,29391722658,1,102669248,15,40215937609,7647044188,10208547426,13209338713,10925642649,7417685017,552514901,477807964,7959016919,15375996385,1572361698,7382034009,11761030940,40908822306,6330701922,1,30299649,9,18116473417,1318666844,6916314713,2563466844,14624818783,9935595292,37708121890,2849032226,37174225058,2,254335808,72085505,21,367259669,655974425,8344064149,45444706889,1409835598,7754329,26627887714,18090513294,2025956257,16073151513,1824326997,14147282263,7247811932,5339026783,43353560418,4040447577,11352614495,847550049,8606943007,35578738466,35436316834,0,14,31851430603,3398095575,28250559200,377717783,3130602707,14776603872,55109276898,3914315225,9271354848,16645285345,12454397410,35264395298,17027569762,32799738018,1,50671681,4,33575970,3342132695,3597207135,5427169442,2,122101056,43246977,12,11792187977,10479825500,19494871769,936944473,8838984604,2075874329,27847742818,2478589730,6128433184,32515397666,7154395234,34246224034,1,37040961,16,4952723490,397968083,62985216729,20490314464,10038366946,12313441491,24072340695,5350839519,16486720736,37833733346,12416058841,10045806048,19229799906,32019736159,4742170592,4586981346,2,237930368,13821313,13,25367183945,13610086994,18703577687,17851552601,8771048290,3880645657,8488272930,2420356437,5754267100,16000685538,7423657561,1424537567,424556514,1,173239040]
private theorem ok_7 : checkLeafNats false 21618 G_17 L_7 = true := by decide +kernel
private def L_8 : List Nat := [1000000,0,302948,0,0,20,768001,6,68288,192006,128008,64016,192033,192036,384018,3,32704,64008,64017,384036,3,32704,64008,64021,768073,6,10688,192006,256009,64016,192033,192036,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,3,94,97,100,768003,6,14144,128008,64012,192022,384033,192036,19244,5,1088,1609,3221,4830,4836,153606,7,832,38406,25608,25612,12821,38422,38433,19238,7,2312,3212,7507,725,4830,9633,4836,384004,4,32704,192006,64008,64021,61449,7,3776,7686,10249,2576,15382,7713,23076,19212,6,1088,9606,1609,3221,4830,4836,4090,5,265,3210,268,2017,2020,384033,5,32704,64008,64021,192033,192036,142,1,94,768082,6,31296,192006,64012,64017,192023,192033,128114,5,4032,32012,32023,64033,32036,384105,5,3904,128009,64021,192033,192036,25,212893726,3557998625,1834836004,25211646366,28661285281,16828092836,25182519838,11431129633,4211724836,635826773,2944402006,5200671509,3397194643,50722993046,5085717525,6845490261,24398951518,28373300321,19433489508,4283405654,11374749025,1236256100,2246833636,14315341731,643344481,0,42,24577152,3,3904,128009,64021,4,559100691,151396373,48418903,338796131,24578304,3,3904,128009,64017,4,1043232198,81407305,7164830,546826337,24576065,3,3904,128009,64021,6,401353670,212489,655054218,268989909,57788631,155240228,49154305,6,10688,192006,256009,64016,192033,192036,5,1077253446,71393353,506157719,599688737,976828644,24576066,3,3904,128009,64017,6,61497928,1515947216,2000879761,414114517,97812766,712658017,49153154,6,10688,192006,256009,64016,192033,192036,7,1151029062,22496969,89396624,4386769,338285847,390461089,692716964,24577155,3,32704,64008,64021,7,1165184646,246992655,676855571,551695191,78055393,61001571,73825444,49153156,6,68288,192006,128008,64016,192033,192036,3,319565894,32967575,359143780,49154309,6,68288,192006,128008,64016,192033,192036,2,471808851,158699812,24576261,5,32704,64008,64021,192033,192036,3,139131102,571501537,143342820,24576069,3,32704,64008,64021,7,401228678,53529552,123182225,266296023,701513377,638914659,195581796,24576068,3,32704,64008,64017,7,398123014,222977416,367972688,416198609,103001623,309143201,246522916,123139,5,128,328,652,993,996,4,124244054,399668958,567046881,201457060,24578307,3,32704,64008,64017,5,164235087,660502803,144881495,77764449,327279396,1638662,2,2752,12823,3,28998,618148321,566745188,1640710,3,2752,12806,12823,4,100406470,157044815,58309719,65483555,24583174,4,32704,192006,64008,64021,5,142169743,274586967,344414305,64385379,381927076,4097030,5,2368,16006,16021,16023,16033,7,1221525126,371419529,1056851472,993361489,57027094,332824545,207363684,24577031,3,3904,128009,64021,6,240872646,247470665,129505100,1279134160,1448794257,6886366,49152072,6,31296,192006,64012,64017,192023,192033,6,551365318,52638856,321535632,189615441,295985367,555218913,12288073,5,12992,64009,16012,48023,48036,5,38884360,905205263,566263443,223072225,52277796,49153034,6,10688,192006,256009,64016,192033,192036,6,314021312,566337094,602591368,42181456,263946263,160216673,1229827,7,2312,3212,7507,725,4830,9633,4836,7,630599686,77595152,134527441,1294107091,122557589,541576983,293261537,254208,5,265,3210,268,2017,2020,4,604628486,219061129,585082001,699117591,254027,5,265,3210,268,2017,2020,6,1030756878,168118096,315480789,570713942,945013153,1280778532,8192268,5,4032,32012,32023,64033,32036,3,98769548,580016083,149472030,8192077,5,4032,32012,32023,64033,32036,4,17872070,282996753,36542177,289014692,49152270,6,68288,192006,128008,64016,192033,192036,1,34233676,24576271,3,3904,128009,64017,1,722790116,1638480,2,2752,12823,6,567707718,265905866,715020,324252373,36582103,330650276,49159184,6,68288,192006,128008,64016,192033,192036,7,21241920,206478856,469346828,570537486,167983582,427005665,294327268,49153040,6,31296,64016,64021,192023,384033,192036,6,774368134,382146186,205372492,360999445,56196119,183305955,12288263,5,12992,64009,16012,48023,48036,2,73673633,188963108,1235975,6,1088,9606,1609,3221,4830,4836,2,298110598,10133857,1228881,5,1088,1609,3221,4830,4836,7,585021510,178609864,162056592,482102483,268941527,452409377,560463012,49153028,6,14144,128008,64012,192022,384033,192036,6,95766080,516605574,783656840,132621452,242276048,559644311,3932434,7,3776,7686,10249,2576,15382,7713,23076,2,176800012,330524243,24576078,4,32704,192006,64008,64021,2,149262668,37903573,1229073,6,1088,1609,3221,4830,9633,14436,5,379153094,230822665,160761422,19631841,109030180,49153165,6,31296,64016,64021,192023,384033,192036,3,639378246,1039988449,1060092964,12294,1,99,7,204905280,754482886,466842377,4027212,34848720,26957462,9260769,9831443,7,832,38406,25608,25612,12821,38422,38433,3,93109647,432047326,468502820,3,20546412704356,55122548701284,48439692216612,0,13,2197672740,4419171297,445772881,5512975460,22812685523,37294318817,37919454436,7741265237,8724194721,27583403428,3303482839,33111877537,5082769508,0,9,9829167689,11517801041,2696426404,5094917201,15915423076,1096021412,5699306967,4526082148,13081151780,0,19,23866294679,78136975777,20916822436,35477086793,7305527886,13880603233,23015473764,1087292196,13056689249,757552228,7721600211,2482341205,15563294167,30754498017,8395785699,31948461540,5345269662,11560343649,660203812,0,10,20352250249,4572996001,42674377124,29879554633,18280206945,30985532004,3875428260,44402640993,90519144548,49893280036,0,19,20549378441,56219681162,9699074449,137027998,39978795425,49714741668,9985294921,495063633,7849828958,15853027937,17126769444,2524005457,21867013217,9023595926,39792748001,4925941662,23086475361,5050603620,30084569316,0,11,9316114831,24954024521,8383689764,3130520657,12424275172,5649769943,2600039905,15494460900,5483587681,6222428260,10123340068,0,11,11247083940,17894015561,9484644961,16696615524,4668986404,9746056403,1096127959,46656169441,44514854372,39967950945,35611977828,0,15,20878872993,8719635017,20398092874,22204605025,16823771748,3541414817,8009491475,156980260,1406698583,8436749523,3768939991,17757410785,11850388964,25031927905,25817442404,0,20,12698857865,16305512862,9959461284,1904046665,11981914721,12313829988,45141754529,18864120595,11164046287,35443872723,801051678,5065802788,72101319891,7560942945,1429054820,15998850462,6710134689,10560710564,2167208033,6975076452,0,12,2486546832,9005408662,2489434697,19580215882,1796437008,7626896403,794694753,6114710628,609752420,9858078177,19792021604,20111079716,0,18,25960952211,47603343777,75609063844,17355346505,4320940618,6334771806,5546955745,6330197089,15262209124,25589195991,16303359203,5775361495,12167575012,2485798817,13114837089,15145146468,2211666148,4500719908,0,10,20293915041,24610275748,14405038665,1448632932,12249719905,11227763812,6434523044,16584374369,22252107876,3401550116,0,12,27657027998,8940646820,19448865353,10819240612,28717966,814425169,15727674465,18066314340,379708757,1645619105,5044820065,1540728932,0,12,68491506063,14357537288,52390851107,866706020,5713720100,37779534803,12565251031,58819003361,4310733795,23592989796,7537882583,10461476772,0,22,3067654180,13335040398,22703325590,24081432990,37956960673,44980003236,14455534153,3799036494,31577539166,39910605409,32647836324,966828942,7539327894,3857056801,4077872228,27250492627,7860032983,3775645598,22783297441,10553743268,19867195489,4231759972,0]
private theorem ok_8 : checkLeafNats false 21618 G_21 L_8 = true := by decide +kernel
private def L_9 : List Nat := [1000000,0,87895,0,4,47619476777179156364495,44095067052599737894210,149377863791814530702639,149376699030556976147551,23,768001,5,68288,128008,64016,192033,192037,384018,3,32704,64008,64017,384036,3,32704,64008,64021,768073,5,10688,256009,64016,192033,192037,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,128003,4,2496,32008,32025,32033,256044,6,11712,64021,32025,32028,32030,64037,768006,5,14144,128008,64012,192022,192036,38438,7,2312,3212,7507,725,4830,9632,4836,896004,7,72256,64016,64022,64030,256035,320036,192037,30729,5,1856,2569,2576,7705,7717,19212,6,1088,1609,3221,4830,4836,9637,250,1,92,142,1,94,512082,6,23232,64017,128023,64033,128036,64037,1536114,7,36672,160012,64017,480023,96028,192032,288033,233,1,98,195,1,97,25712,2,2752,12823,180,1,99,1920056,7,169152,64012,256021,768028,192032,192035,960037,21,1137442841,17243456025,135090768,2892755539,7694000737,22842659429,1475809936,1866986517,1959191589,5304382553,2005607646,824223061,1684387158,7963313509,6187681182,2902304165,13660362201,17862792801,9691293284,28985206373,1710762085,0,47,24577152,3,3904,128009,64021,5,191907978,626147477,137905495,312057892,710279973,24578304,3,3904,128009,64017,6,236793097,374828753,209005913,126865564,665641761,425861093,24576065,3,3904,128009,64021,6,228540620,190014293,10861399,172096227,62989540,165984485,49154305,5,10688,256009,64016,192033,192037,5,25014609,212893015,200105569,111458852,739165093,24576066,3,3904,128009,64017,7,362346056,1222304336,1084821521,89399319,17662625,287402532,423940069,49153154,5,10688,256009,64016,192033,192037,6,224535881,189802254,438259351,439292193,161539172,801500325,24577155,3,32704,64008,64021,7,25253248,451487752,135319756,188554640,220898583,97436515,135101988,49153156,5,68288,128008,64016,192033,192037,3,56524305,157103511,317661093,14745861,6,13376,12808,25616,38423,76832,38437,4,9084492,96538127,223457363,61713433,24576069,3,32704,64008,64021,7,68358976,428193160,53619664,444623895,274457697,272070436,403539493,24576068,3,32704,64008,64017,7,78073088,5128725,8841750,613679265,283327779,2627300,459696293,40960259,5,27712,64017,128028,192032,192035,5,12584337,263440857,3577118,151240868,189547621,24578307,3,32704,64008,64017,5,58383695,486026643,134764835,118348836,7624485,1638662,2,2752,12823,6,150929102,627536,99811159,288047393,1960804,583029605,1640710,4,2752,12823,12836,12837,2,57365838,29694433,57351174,7,72256,64016,64022,64030,256035,320036,192037,5,42092489,46557079,239244129,29290850,321302117,49153030,5,31296,64016,64021,192023,192036,7,100261504,127835081,60291857,134230425,28938977,394801572,227450853,24577031,3,3904,128009,64021,7,185428864,295562056,171403153,469706967,1000577441,253992611,515913701,32768072,6,23232,64017,128023,64033,128036,64037,7,16762560,26841233,76695123,135087061,15317974,91810137,66232097,24576073,6,22592,64009,32021,96023,96028,96037,1,307261583,49153034,5,10688,256009,64016,192033,192037,7,256572608,674893256,129690572,37957713,88285335,382431971,176146340,2458627,7,2312,3212,7507,725,4830,9632,4836,4,116800081,41501921,75506788,415496101,8448,1,92,7,114301248,136358665,88648780,28056981,259334103,44719136,60083745,8267,1,92,6,196128393,82547466,142022677,96640151,83570076,130050149,98304268,7,36672,160012,64017,480023,96028,192032,288033,7,56321728,106952456,61826257,71353877,266849367,150873699,313652068,98304077,7,36672,160012,64017,480023,96028,192032,288033,5,134315407,111364695,43063072,366693089,414336933,49152270,5,68288,128008,64016,192033,192037,1,23985380,1973257,5,1856,2569,2576,7705,7717,1,391565587,1638479,2,2752,12823,7,51214784,145780744,46711825,173533589,50444119,111459364,89659557,49159183,5,68288,128008,64016,192033,192037,7,58074432,87034377,2473937,13266009,45467806,23882916,1612453,65537039,7,25408,128016,320023,128032,256033,64034,64037,7,5509760,21335564,190513621,78940695,5529056,20915939,212617253,24576263,6,22592,64009,32021,96023,96028,96037,3,177121032,212800463,72241059,1235975,6,1088,1609,3221,4830,4836,9637,1,108865253,16384080,6,11712,64021,32025,32028,32030,64037,6,42394185,390796174,22218069,187835351,286704100,579159205,8193028,4,2496,32008,32025,32033,7,104530112,463913032,89661584,230061271,95228961,166189604,183976485,1966353,5,1856,2569,2576,7705,7717,3,636682,21062820,60400677,12294,1,99,6,157053440,63787216,19428821,103856151,52213090,183986276,49153042,5,14144,128008,64012,192022,192036,2,96682519,140070693,8449,1,98,4,156276233,448655393,16111780,353840613,9225,1,98,7,37142464,187568969,52124433,13375639,451812193,133542948,91582757,9355,1,98,3,80038421,154954007,504734245,12807,1,99,4,474952399,157270103,188460513,30983077,8723,1,99,2,34027208,150501856,12810,3,97,99,101,4,302903564,93066579,9022628,163397989,8468,1,89,4,23801801,32976348,101081954,17748709,8196629,4,2496,32008,32025,32033,2,222414945,285187365,8470,1,97,2,127632289,177980389,5,38362710053,743797006885,34056377829,21644880001125,62956169599333,0,12,2623324745,26289197719,21957031009,14472418405,3544880469,447522263,786937441,1143080548,9412642913,29278668901,6205896997,17142516069,1,407244352,5,11305067557,2275800145,9742464471,13093135836,6174431589,1,204378561,8,22705603145,2737746700,11188970597,1304376661,4401165793,99448929,4981524581,6436252005,4,151922752,43523266,13574209,54422979,6,17372861001,4546052709,3522184101,1053209941,3859252837,313866341,0,16,12787003977,3110699612,18187031141,7943987857,3318084377,16328188889,5512709157,1551889489,676791390,1279808985,3136210396,1674642917,7159162467,13381842532,109652261,8420350309,1,12603459,12,7915012681,3566498405,20619580367,535499877,10229851612,4931134945,18587231844,1945798245,10119829601,23311935589,5440231589,29428468069,2,209577856,23932674,10,9258558025,2436285015,31346471521,24413925989,10426221477,4688647639,18570954213,10333542497,24137586789,5093644645,2,115066432,41283842,16,21046182473,9378349649,7354495575,13062959713,2090246801,17623450273,23195644581,324764753,1875879004,7265875045,1266881877,2067936601,1434170841,663442908,226510628,10312337317,1,5944387,15,9101640265,284213849,5375484513,7702066127,3326677969,4820231205,3943466081,630826455,2107528673,12388570597,3881482017,20249806945,17292834917,16311544101,15409490277,1,16960578,9,12653519457,10006537427,14341653717,3807208791,9063085409,7243617637,4296238551,3162810405,19900581,1,79506241,15,18017940041,8534536791,1232196689,606712919,3238057057,7148881367,4132967908,7171966553,19883165281,5919389473,9553184549,3258120101,22496548961,13060180069,3060369573,2,26030208,57035073,7,5448393289,20110570081,10363163237,3685008855,2197833505,13980891233,32973596773,0,12,12444500553,8327664421,2369598415,4724344037,6318671189,7231206757,3876279774,28017649249,1808496228,24866317925,71350052,5292554149,1,209856,12,27108323848,19964989967,9231733285,13958554575,844637153,642647141,3430040787,7545111776,12385142233,19134564449,24528222309,1429465445,2,33737664,10190723,19,11029000777,4845691489,4135326306,9196831333,4984541847,11673195301,1463026775,2255783004,4362143061,1035314526,2940798309,2065020313,3284305372,138798686,15348278881,4424054372,5622773349,1165817765,3224652133,0]
private theorem ok_9 : checkLeafNats false 21618 G_23 L_9 = true := by decide +kernel
private def L_10 : List Nat := [1000000,0,139535,0,10,149380018680426333051986,46665386395710183753065,92880726794771985788011,1842891620949034640437,57923674794061200612699,149377279284305000449209,45469314202879035243569,86062743625317554576673,91613556267759458335880,149380847519031376823340,21,768001,5,68288,128008,64016,192025,192038,384018,3,32704,64008,64017,384036,3,32704,64008,64021,768073,5,10688,256009,64016,192025,192038,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,1280003,7,15424,64017,384022,64025,384032,128037,320038,172,3,94,98,99,96006,6,1664,8008,16012,48022,24037,24038,230438,7,832,25608,25612,12821,38422,38432,38437,640004,7,55616,64021,128022,192030,128035,64037,256038,768009,6,10688,256009,64016,576025,384035,192038,16012,4,256,8009,8022,8035,64033,3,2496,32008,32034,142,1,94,19282,5,1088,1609,3217,4837,4838,250,1,92,233,1,98,195,3,89,101,102,384026,5,3904,128009,64017,192025,192035,24,550867465,7309271577,2543927904,5455798886,1601893329,8808960988,10529706981,3165344793,3218564134,10836583513,7391028326,1626928473,3060819358,1393972709,9066255968,3567511141,8112412262,2052671260,1872041760,6425233445,3258484774,8716237029,1650202854,37599654,1,27078528,49,24577152,3,3904,128009,64021,5,392847305,51092426,316855445,11638302,592499171,24578304,3,3904,128009,64017,5,108801737,551512729,39588508,40496741,905366118,24576065,3,3904,128009,64021,5,378032457,63898186,44124821,85600286,312603235,49154305,5,10688,256009,64016,192025,192038,5,54779665,278956313,137180380,435434979,693567910,24576066,3,3904,128009,64017,6,299813384,1192642064,1529420945,37180501,14387158,23746021,49153154,5,10688,256009,64016,192025,192038,6,718653961,23638606,423509593,306928290,602791139,778936614,24577155,3,32704,64008,64021,5,112461199,420083347,23318942,320829539,503499110,49153156,5,68288,128008,64016,192025,192038,5,104969609,42900814,215965657,6286114,298444134,4096261,3,2496,32008,32034,6,29127884,183043215,167214291,44712670,94334053,172288742,24576069,3,32704,64008,64021,7,70190728,1094584848,1037240657,6236054,126795616,11189666,473344870,24576068,3,32704,64008,64017,7,127054016,268974472,26571408,216792279,243706073,46097763,196329574,40960259,5,27712,64017,128028,192032,192035,7,172844744,226380688,282138769,176222486,267547488,193768549,371849446,24578307,3,32704,64008,64017,3,56259221,284534558,213954531,1638662,2,2752,12823,6,97943561,128287182,178377686,254647321,34995301,300722278,40967174,7,55616,64021,128022,192030,128035,64037,256038,4,61070666,18001041,120896606,231150758,1229830,5,1088,1609,3221,4837,4838,7,463226057,270443472,258857105,337871257,227316512,154538149,384134054,24577031,3,3904,128009,64021,7,604013064,1109266448,1295541201,236715414,538071330,63778147,520196646,1228872,5,1088,1609,3217,4837,4838,7,30108032,65093193,72616592,173533846,120132768,49368293,213119014,24576073,5,3904,128009,64017,192034,192035,2,14096595,8791513,49153034,5,10688,256009,64016,192025,192038,7,144151168,276116748,1879697615,509913360,207223126,411843609,38162981,14746627,7,832,25608,25612,12821,38422,38432,38437,4,426603795,97235350,74724382,22919459,8448,1,92,7,236039561,364193100,534594640,361434513,116023001,340705308,75811491,8267,1,92,3,101983177,4451298,322447462,65536268,6,28224,128017,320023,128032,64034,192037,7,250749960,321184336,500245713,177746965,42006039,102045989,229103974,65536077,6,28224,128017,320023,128032,64034,192037,5,30463633,107005337,35245532,34864549,177840550,24576270,3,3904,128009,64017,3,104294545,290576409,124312805,49159177,6,10688,256009,64016,576025,384035,192038,4,10163916,74186837,30339422,203345891,1638479,2,2752,12823,7,428071056,490017297,201567829,66696662,164949728,25743266,99879011,49159183,5,68288,128008,64016,192025,192038,7,282176,130834058,65065036,49892757,52471454,19026341,414571942,131073039,7,61888,128016,192023,384032,448034,320037,512038,6,7766094,31040277,24100246,241806937,111272158,246997859,24576263,5,3904,128009,64017,192034,192035,6,958499407,792922195,61020887,41085792,5518435,557348070,8272,3,94,98,99,3,75839637,6578140,50013027,81921028,7,15424,64017,384022,64025,384032,128037,320038,7,221568,212629896,92680972,16836885,243179673,68927328,186658083,40960081,7,55616,64021,128022,192030,128035,64037,256038,1,48542364,8464,3,89,98,99,1,17820885,131073165,7,61888,128016,192023,384032,448034,320037,512038,2,17588377,73156134,12294,1,99,7,267009417,1183335184,1135241745,104219094,365214688,80924517,152263782,6145042,6,1664,8008,16012,48022,24037,24038,1,213458854,8449,1,98,5,552178825,270084366,636395353,100591779,310896678,9225,1,98,5,33772681,228677134,243875417,74386274,144970214,9355,1,98,1,56343142,10255,1,102,5,189447882,66320853,165770969,67764316,250047267,8723,1,99,1,17595299,12807,1,99,1,330422694,12810,3,89,99,102,2,19148812,71640222,8714,1,102,1,40522521,8323,1,99,3,26704076,27846351,36529382,8328,1,102,5,30995660,211070351,142969235,120815193,11126757,131072276,7,61888,128016,192023,384032,448034,320037,512038,2,186152025,1573606,0,0,8,9117307417,15379456614,27538240473,19686553177,2945943141,45034014310,2478237478,1262987494,5,51988673,4130050,44443203,594773956,292505413,4,4014990428,7792440921,6412252774,38602553126,6,86616454,327451009,28787394,103592775,207342851,268928773,6,9797612105,798029150,574326361,5578253926,1783998366,9025185958,4,57201665,206603783,108788100,97277573,6,4651553353,17901023846,830448981,6893508198,4425213734,6591068582,4,56423617,12881287,215922628,194132101,8,7386882841,31777514457,11556537446,1445524697,10241549920,7425283685,21212256038,5268613542,5,49534470,3579842,68045831,145776963,9109765,15,10931229286,4549264335,13443175385,9737716947,26000585945,2777965797,5788992921,1820059230,9101985379,16212305510,4347168550,475596704,6036858789,2149726437,403384550,4,7652232,138394689,1091655,418514564,12,22471660121,53817070182,946541324,2834137891,36520428515,532833361,360068188,1403233881,6910244454,2054506268,7361878182,2845591779,2,131516225,224161221,9,3059282505,5931619420,1591878758,1106593123,11717133918,3879126812,22314882854,2179877222,2131380646,6,117824326,59286977,54931143,21484803,5014596,301616773,9,6963507801,31077995110,4808459353,3648132188,2992084569,3850393182,6230976102,1575667493,2180183846,3,37092738,105086212,261111749,9,3981861465,683889246,7151842517,393676118,1125717350,5509105241,19348305502,2575218277,1723836318,6,23131977,67462598,68767297,39212359,26089859,23930628,8,16517206553,38436082278,5140300761,4477908569,446846560,25205380710,8093604006,610167206,6,2285513,311414214,152801409,74707335,71122499,342660484,3,13178896998,10028095065,38477624934,3,8799046,17967298,230195140,11,3127870025,5945414611,44053521369,13134357715,10571982041,7593207011,8714847641,8155354718,10413893221,11391698534,7542642470,5,125565446,32435650,24034951,208986244,25015813,12,37582545433,15922271187,1708061657,7853663203,34075354323,1732449507,718075230,2303075939,6794835558,6653433891,2070784166,2962045350,2,50282753,394338436,11,5321544217,7951123022,1902207886,1179637077,23962555993,12966336101,9406924390,6195930908,8795342630,5095856294,10074888614,5,11610624,109136385,17269954,41006595,58896773]
private theorem ok_10 : checkLeafNats false 21618 G_25 L_10 = true := by decide +kernel
private def L_11 : List Nat := [1000000,0,18533,0,8,85637622172952675009770,1813136423970666843173,61710402084625209935078,64942864699101727372936,74968465246916372925678,31255894483799681553799,72864026186194867625078,75895128878524468067489,24,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,128003,4,2496,32008,32025,32033,64044,4,2944,8021,8038,8039,432006,7,10496,32008,16012,24017,144022,120037,24040,128038,4,2496,32008,32037,32038,864004,7,86336,16009,16012,48021,144022,48037,96040,64009,4,2944,8013,8025,8039,1824012,7,72128,352009,112012,96021,480022,192039,144040,250,1,92,64033,3,2496,32008,32034,142,2,70,102,6912082,7,305984,640009,1088017,1152023,1344033,576037,384040,768114,7,23232,64017,128023,128028,64033,192037,128041,233,1,98,195,1,97,180,1,99,174,1,102,25712,2,2752,12823,24,2329612313,15921190,7752176207,4830233318,38794073,2365600721,13175575513,9762751452,4068213729,16666215397,505824359,403612776,2939016297,635504102,855254620,4697237093,5469939305,218892072,334461030,506398823,1832933734,152193384,1485785449,1191250344,0,49,24577152,3,3904,128009,64021,6,184156489,322336778,231297429,185881623,125817127,122045288,24578304,3,3904,128009,64017,4,229384401,223969682,50617367,302516001,24576065,3,3904,128009,64021,5,318332362,166683605,209898775,89350951,90492776,24578305,3,3904,128009,64013,4,105734993,245643607,63497384,369965161,24576066,3,3904,128009,64017,7,139617216,145166347,389568463,39114196,47435094,61064423,72332456,24577154,3,3904,128009,64013,6,142228425,343411981,376632530,176695831,80545319,22676904,24577155,3,32704,64008,64021,4,80202003,102391845,156980328,145143145,24577156,3,32704,64008,64013,3,87189389,29279009,194102377,24578309,3,32704,64008,64013,6,22640264,2089743,203624979,80699814,32295720,3296937,4096261,3,2496,32008,32034,7,25315200,125489995,93582991,9405076,123600729,2997287,15610024,24576069,3,32704,64008,64021,7,103797504,453237451,116092116,184746071,226742937,19084514,161147429,24576068,3,32704,64008,64017,7,106785152,239121864,3840972,65508689,29970905,196986913,132944873,4096259,3,2496,32008,32028,7,42572416,514162507,590266127,5454548,46559063,586345497,204171813,24578307,3,32704,64008,64017,6,4170128,68214291,210379669,7073751,979045,94888680,1638662,2,2752,12823,7,48542784,159940685,31255184,80640854,203507225,12172449,16242473,55303174,7,86336,16009,16012,48021,144022,48037,96040,3,32076365,106216737,35946025,22119430,7,15808,32009,25616,12821,57623,96037,19240,6,247147334,124760777,17489361,89163346,14814887,1411176,24577031,3,3904,128009,64021,7,283885952,96918664,21923281,173413785,115216033,60747622,468629865,442368072,7,305984,640009,1088017,1152023,1344033,576037,384040,6,134371661,31566354,119091481,115745249,11624994,52305961,16384073,5,12608,32009,96023,32028,32039,2,81936147,29200872,24577034,3,3904,128009,64013,7,173286528,14584523,1329760271,134279509,311286038,34888869,35301288,8193027,4,2496,32008,32037,32038,3,89248907,180758565,284569065,8448,1,92,7,74698048,480699465,259779601,366813397,15796439,44137446,39766311,8267,1,92,1,581739287,49152268,7,23232,64017,128023,128028,64033,192037,128041,7,65899520,355143308,115861968,238734679,36075237,172886888,105284073,49152077,7,23232,64017,128023,128028,64033,192037,128041,2,58639767,143118241,24576270,3,32704,64008,64013,2,68771209,32900257,24576271,3,3904,128009,64017,5,26092424,166884495,176790361,141013473,172020329,4103177,4,2944,8013,8025,8039,2,36978837,26536040,1638480,2,2752,12823,7,77508416,38373832,134478540,10237013,6889447,44945576,64739881,24583184,3,32704,64008,64013,4,228180425,109579989,221001559,46458600,49153040,7,21824,64016,128023,192033,128034,64037,128041,6,404840968,115069519,40836054,29946917,76337510,50416552,16384263,5,12608,32009,96023,32028,32039,5,718445903,83320097,185326373,128920552,431441449,4096081,4,2944,8021,8038,8039,2,6815881,14180840,8193028,4,2496,32008,32025,32033,7,26138752,120129553,9687127,23914597,11793254,73571496,102567913,4096274,4,2944,8013,8025,8039,2,17782281,27782055,55296078,7,86336,16009,16012,48021,144022,48037,96040,2,151803210,26769448,12294,1,99,7,29325888,209221579,134537300,289100503,86837282,19093287,123072936,27649043,7,10496,32008,16012,24017,144022,120037,24040,6,14504655,3423761,4627673,92373030,78253479,29656616,8323,1,99,4,205221839,72289747,156888343,28982760,24576275,3,32704,64008,64017,3,71818697,13477797,12172456,9225,1,98,7,8688640,182452361,50056533,51610839,18743772,380838178,30549479,8449,1,98,6,441676361,277989133,43222994,61404183,40669479,32521448,8724,1,99,3,58427604,77283169,174661545,12309,1,89,1,72128653,12304,1,105,4,515337,5875278,49570583,32122344,12310,2,70,105,4,120493393,17968407,77130913,36100328,12810,2,70,105,4,88182613,165023334,50895847,8922792,8279,2,70,102,2,46510153,41918503,0,0,7,15474242199,4450370537,4963517925,6799123944,2905400921,844490855,118356521,4,61583744,152651649,65044930,541521219,3,5709964759,1881859557,4769442216,4,935976640,142713540,409489345,602328709,8,154285416,658245081,870524385,13864904934,2593831334,5523360167,1531419112,43481641,6,44501574,99205252,172901057,127873794,473196229,352373251,2,2655154761,1956968872,2,194859074,129524035,10,7416770967,113246633,6539039319,1347949927,10078000601,4651976161,402495656,3952794022,4428462504,1594038825,4,278007168,98110726,622889665,47448962,10,1729655529,2940330982,1418585382,19868268134,7166961256,3653990184,1561831526,598550631,118057513,4384258665,4,82821376,235140164,193640965,276825283,8,19625103969,10866418659,35286774758,460776424,844285032,1269340584,8479025577,3355372073,4,234672064,152404164,298286081,476143621,13,19168207433,5428027991,601002593,3682333285,4615340902,1493505063,239490409,20887483863,625440358,3819353703,2984700327,11900807593,2929797673,3,143097920,63724548,89887233,11,6407455127,1743249997,10191217239,9385955938,720360041,7328130529,3121784293,651625960,712853865,9058937254,2264738216,3,66098688,729507009,16728898,10,17957449,4809266409,1860228456,3362010473,25901938135,9524303336,509016296,4266736041,798775848,2775726633,4,196254916,569537,22586821,87246467,7,29816312393,1402851927,5185517015,22009529945,21486507625,1397327656,2257205672,4,188817344,144480708,21431682,132567427,2,1653195351,263141800,5,84753216,106166276,806948481,36634050,233502595,11,18520236774,4947239913,2920793576,27847673446,5482395816,941922663,1433917864,16968124841,3354749416,196692521,1308994153,5,82807172,128857025,118415618,347490565,523950339,10,21344055849,10944357353,376783957,1538290775,861476265,2543097433,956717159,2674899049,3491428713,3271948841,6,1394624,99868932,257661185,111954626,204513477,108516675,16,2145112649,4876964433,10311213657,9154470492,7122838167,276022055,8660053,481666409,1047369175,96560615,19699742297,1731896930,5378582759,3673946536,8164379049,566188520,4,66821639,97664961,69808898,202128581]
private theorem ok_11 : checkLeafNats false 21618 G_31 L_11 = true := by decide +kernel
private def L_12 : List Nat := [1000000,0,0,0,0,22,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,16512073,7,274752,2752013,256016,1920033,384040,1152041,2304042,16512108,7,303552,896016,1472021,1920037,384040,1152041,2304042,5504090,6,104896,832017,640033,128040,384041,768042,139,1,89,1152003,6,14144,128008,64020,192022,192032,192033,64044,4,2944,8021,8038,8039,128038,4,2496,32008,32037,32038,8832004,7,904896,128012,512021,1344022,384037,960040,192041,64009,4,2944,8013,8025,8039,250,1,92,1280033,7,54848,128013,64016,192023,448032,192035,64039,432006,7,10496,32008,16012,24017,144022,120037,24040,776462,7,52108,20049,226198,79718,30759,9832,132713,2048114,7,60736,192017,640023,128028,256032,64033,320037,233,1,98,195,1,97,180,1,99,206,1,105,174,1,102,23,1167483686,1312928615,9948853222,2467562474,1182016551,79307816,1277039697,880890969,4663014630,31393049,224028009,1242695129,827393642,1436055719,3254065382,11311917289,1651042726,4264815017,521157097,503437802,685599273,1260882474,2168167018,0,45,1056769152,7,303552,896016,1472021,1920037,384040,1152041,2304042,5,13858901,376832035,185379688,192388713,323328298,352258304,6,104896,832017,640033,128040,384041,768042,6,477251087,19107153,379989719,69147043,171525672,207388137,1056768065,7,303552,896016,1472021,1920037,384040,1152041,2304042,6,217088789,46530007,464517155,134784742,265430761,144148650,1056770305,7,274752,2752013,256016,1920033,384040,1152041,2304042,5,189224975,107894164,211913367,224555875,48768232,352256066,6,104896,832017,640033,128040,384041,768042,7,560794188,192649488,268669844,303093270,284674848,135304421,22481962,1056769154,7,274752,2752013,256016,1920033,384040,1152041,2304042,4,415036493,268048023,43487528,63330666,24577155,3,32704,64008,64021,1,275447191,24577156,3,32704,64008,64013,4,544611083,162581711,384055831,14535464,24578309,3,32704,64008,64013,5,246182477,52335696,135984023,12754146,36417386,81920261,7,54848,128013,64016,192023,448032,192035,64039,6,26282184,236576527,62120723,115955173,217584614,23662249,24576069,3,32704,64008,64021,7,496982989,482797521,360581717,43535383,350035360,7484961,163910632,24576068,3,32704,64008,64017,7,167114310,683619336,261042893,262940049,188054485,258276577,78279526,49152259,7,30912,51212,89617,115223,268832,115235,38439,7,300832267,725739663,83679060,187257942,232146912,310115681,43466664,24578307,3,32704,64008,64017,5,66547856,233560213,54813415,107030440,27157737,1638662,2,2752,12823,7,24720704,50349197,10630997,3980054,349454176,46795431,116158376,1302530310,7,2156352,896017,704020,6144023,3264033,2688040,1920042,3,135928267,28048788,27418344,260506630,7,192576,358416,51221,614423,1344037,268840,192042,5,146747910,117744781,5158100,69655833,296567529,1056769031,7,303552,896016,1472021,1920037,384040,1152041,2304042,7,232953920,328987600,489610068,348173783,383281952,66944802,593505955,868352072,7,618176,2112017,2048023,3136033,1344037,896040,640042,6,63931277,7963472,319220695,21302497,38287848,66871337,1056769033,7,274752,2752013,256016,1920033,384040,1152041,2304042,7,147010112,787563208,230494801,60978133,52232151,90172455,58768168,8193027,4,2496,32008,32037,32038,5,269386389,113377431,263970083,75640360,48655658,8448,1,92,7,134203712,134790924,194972309,129063190,125161697,72292840,281591594,8266,1,92,3,24834001,446909719,75376233,131072267,7,60736,192017,640023,128028,256032,64033,320037,7,113176896,121302540,15518288,1835799,152807525,92413544,105861738,24576268,3,32704,64008,64013,2,198696783,53652,352256269,6,104896,832017,640033,128040,384041,768042,5,478409035,160761229,136399316,267627991,224268889,4103182,4,2944,8013,8025,8039,2,186260387,2229608,1638479,2,2752,12823,7,26073032,92611148,344931924,371849109,150663575,444384,38663207,24583183,3,32704,64008,64013,6,88134545,172303767,488674979,23640360,231185257,132860714,98305039,7,36672,64013,160016,480023,192032,288033,96034,7,182588360,1508431627,289444687,97626068,449066711,54270307,14878376,9830663,5,9152,51223,12828,12839,12842,4,204666827,816919759,143316439,50508200,73729028,6,14144,128008,64020,192022,192032,192033,7,75207368,163273227,45175311,193539680,234754275,37229991,18021736,4096272,4,2944,8013,8025,8039,1,6185687,565248076,7,904896,128012,512021,1344022,384037,960040,192041,2,37049571,53018282,12294,1,99,7,41800652,155437648,214593620,93445975,415690656,216691425,221998952,27649041,7,10496,32008,16012,24017,144022,120037,24040,5,302561675,101142671,127666457,65416615,47119336,8323,1,99,5,77599499,94397199,3817632,242957475,56272167,24576273,3,32704,64008,64017,6,14480720,89504665,3320806,46268903,131877737,95997674,9230,1,98,7,9075008,40895632,5592661,86275862,236291936,158106153,105642,8449,1,98,5,377449101,247616983,64565416,205969769,156464170,8722,1,99,5,339646411,47654804,407406039,11839713,57425640,12307,1,89,3,12943501,22490344,38249450,15370,1,89,1,236537258,81921044,7,54848,128013,64016,192023,448032,192035,64039,6,128152085,335182182,40841447,121435112,275795753,80019242,260506645,7,184512,409613,179216,614423,1344033,268840,192042,5,53461973,335856038,27860199,458908457,84977770,0,0,9,4350952789,3141625194,888247767,1894606312,5544510953,503866969,445868202,9027967593,3967343274,0,8,4995494871,4636787793,666018903,2717770857,33959347671,14268356073,7942638186,2974812842,0,14,11543499727,581784618,3768235113,13406852323,1647560042,10041079255,459523558,2732873955,2263677158,9736968614,766478823,841542184,429496874,4869110442,0,9,5694956755,6411257059,4717299029,1216083430,1753126377,3122132458,1927125609,2901817962,1365412522,0,13,5209809897,3448849489,3766924393,3510432999,667247850,4810675562,11925108183,17030022633,3312347370,4505770409,1867303399,1246988842,13273180778,0,15,364057320,365314922,15048020943,5800391654,678863914,1581708393,6889293286,2469226088,8045197097,6515013802,10539825574,1531394473,3426073193,5267667562,3853617834,0,16,2188690154,6937666381,2931356522,1249240021,36431299555,14328914918,619226088,1916503017,5567718615,1200821546,1672476135,1548338794,11520485603,8687872422,1402960361,4522244714,0,19,679978,2437387031,1555260202,952898381,1194566672,852927527,4102407273,912393322,921564457,308364648,1879541207,6697895395,7402165737,2562577898,2146219609,4141491817,968194090,325589418,2427832810,0,10,3079369450,5802267469,636896744,729810410,5512898787,585652454,1157744874,5321210278,351422951,1113791018,0,14,3842781904,8779399893,1817838312,811770919,1902920919,11375621603,2150069736,803321450,1020098727,1111554218,235641258,618895847,2017577577,313215658,0,16,7338959657,1038512973,1720320874,3436790735,441869588,1521337625,7703344599,8461653481,1075578346,5135513177,3320092905,1055721897,1308432938,6385240681,8232790634,4053617322,0,6,3164332877,7830750697,1515599449,1579976874,12421672,6282553961,0,11,13564130022,4900012775,2735977699,337216809,7172924887,9467897322,3227104857,1979590883,1508780586,4905294442,5703269034,0,13,8349103063,2442765288,1402090583,937423976,754082922,16953816291,4161590761,12002355430,3220261288,34367975,6497184361,6819678826,1385478826,0,21,3423953705,3192886058,1171669837,1578480473,3656774633,2118255594,156541991,43115754,66389333,6404490595,2368935270,3173205463,2863450342,1109485801,1719970026,1817369000,1850395049,351627690,860735975,725604840,4575173226,0]
private theorem ok_12 : checkLeafNats false 21618 G_33 L_12 = true := by decide +kernel
private def L_13 : List Nat := [1000000,15211,55737,18859,4,69031483421474439611514,106401697836786707944636,41281605083575837695138,126693105413939913573419,19,2560003,7,89024,64020,640025,192028,256033,192034,384042,432001,7,38976,56013,8020,24023,24034,24039,48042,3840038,7,109248,128012,320021,576028,384033,960038,576042,38433,6,1984,6423,6428,19234,6439,12842,998508,7,14784,51216,89621,230423,76834,76839,307241,1632073,7,192,64013,160020,768034,48039,144040,336041,64009,4,2944,8013,8025,8039,4992090,7,59712,320017,512020,1152023,384028,384039,1536041,4096014,7,50496,192017,64025,576038,640039,1536041,512042,139,1,89,233,1,98,206,1,105,896006,6,55616,32017,160038,32040,224041,128042,1152018,6,102976,192017,64023,64028,64039,128042,10112080,7,1069632,1152020,4544023,576034,192039,1088040,1856041,250,1,92,1344004,6,147648,48016,208038,176040,112041,32042,51236,7,4544,8021,3228,1634,3235,1639,4842,64044,4,2944,8021,8038,8039,22,793206809,1107653465,15766283228,24789959650,3584803814,11494532073,3435807850,2242675993,16603375083,5114553954,1757406823,5343348328,2431157867,1501959975,1338648682,2095526,248097191,8258816426,5072194025,783366698,33417898,1375472299,1,258082560,32,63898624,7,14784,51216,89621,230423,76834,76839,307241,7,290605440,99283409,255476500,268170647,459332130,615528355,45480746,8449,1,92,7,2898624,1035231761,614776725,1699848354,83532775,411979176,573870441,104449026,7,192,64013,160020,768034,48039,144040,336041,7,1290203085,1472933201,1252123285,287367959,223985625,335712807,436936042,319488259,7,59712,320017,512020,1152023,384028,384039,1536041,6,792329547,196877588,783866199,388485543,391256938,1047763499,27649156,7,38976,56013,8020,24023,24034,24039,48042,5,185038477,246292,627138263,254555609,451057451,3277957,7,4544,8021,3228,1634,3235,1639,4842,5,6920718,488762773,638623191,92942887,416211691,40960262,6,20672,32012,160023,224028,96033,64042,7,17253056,414204433,443779797,482278369,346912098,196092259,268219432,2457863,6,1984,6423,6428,19234,6439,12842,7,489728,124864141,92031248,297070937,216516770,94961065,71157418,27655176,7,38976,56013,8020,24023,24034,24039,48042,5,145000597,475929495,303283491,187054695,417399337,40961032,6,20672,32016,160023,96033,224034,64042,6,172742733,170874644,835024215,609276185,341539306,431718379,18842633,7,14144,6416,51221,70423,64033,12840,32041,6,17914957,96190551,116201817,163162913,109430570,726791275,57345034,6,55616,32017,160038,32040,224041,128042,7,72367052,26869329,188051668,122814950,76818663,55164264,270127979,8325,1,99,6,474332559,315989716,20478105,18625127,270846698,316085931,2458635,6,1984,6423,6428,19234,6439,12842,6,128600725,48546583,496743779,353860966,1467687,383167145,212992076,7,163264,64020,1536023,320028,192034,512039,384041,2,16243407,43026279,212992256,7,163264,64020,1536023,320028,192034,512039,384041,4,360733327,659193751,104561511,368890538,3276871,7,4544,8021,3228,1634,3235,1639,4842,7,68747392,34982736,463459284,280429399,383421155,2236712,108197994,1638665,2,2752,12823,7,28065536,14650129,77308692,23811737,580092258,233500135,157378986,63897677,7,14784,51216,89621,230423,76834,76839,307241,6,7296080,677301909,351146967,254547111,35069032,869276139,1638472,2,2752,12823,7,46245952,229192273,275213717,64699361,28884710,5089192,23559082,10510,1,89,3,98008599,187645154,66282793,86016079,6,147648,48016,208038,176040,112041,32042,4,217434387,114981079,127093734,64417450,104450317,7,192,64013,160020,768034,48039,144040,336041,6,224916555,147884628,905584983,203584039,28211114,830890283,9360,1,98,5,354305869,496987095,92653273,104298919,113426795,73728068,6,102976,192017,64023,64028,64039,128042,7,45213312,8590992,295133652,256812375,175133923,52886888,58280938,319488081,7,59712,320017,512020,1152023,384028,384039,1536041,7,35275584,589297100,129646292,375186785,588341858,270375014,126293866,2457861,5,1984,6423,25628,6439,12842,6,96800845,308105172,220818967,326572185,180372071,394925290,163841028,7,89024,64020,640025,192028,256033,192034,384042,7,179709325,1191392079,328642901,3470295,236840998,216314791,239099050,73730309,6,102976,192017,64023,64028,64039,128042,6,161766165,195030999,270273186,211276582,56323561,153131434,565248082,7,457152,64012,1216017,2112023,1920033,384040,960041,4,122425357,139991831,236043874,61098,12297,1,99,7,108871181,213964176,237060948,327217047,152273768,229725737,126412970,73728266,6,102976,192017,64023,64028,64039,128042,5,98345488,14276633,205073062,25485095,231234729,0,0,13,43492336591,15320568793,7723635690,3698312281,21952439767,13914891754,32946918891,11876456043,17743677607,44444358825,1384085994,2942790249,4611508906,2,12456385,110164418,7,916481105,15788840407,37406352860,14461920745,49134495531,684591786,50715589355,1,263812802,15,94999523,1683342314,1812239703,9129149911,1754420707,16992691686,133966051,31015872742,4311750890,11343477158,13402536359,2554677674,7098915305,3274734059,4701825706,1,182794881,9,813323622,2168808807,3905906135,352691687,8720857255,489392550,220293543,1696016873,1742539369,3,66390403,318845952,278508226,12,631889,1105524071,40792901081,56426137052,11525543394,9435543017,31091549995,14051129767,13723429353,1501424106,3460295273,5281028843,2,283306945,468063810,14,5530760023,1491674089,3495105638,18973324759,8274208217,5325428202,8813041251,803472998,10411193961,10542049065,3992529063,9243294118,7258626730,2118351531,2,34621441,103007872,14,13881717731,523371494,1498473447,5778576363,10331317735,8138687979,3610392167,9958708841,48331429483,3163416998,10680101290,8692849067,6633253354,19487034027,2,44338945,493792640,19,35181896617,1146667985,3291751767,10137380194,1987597671,4302562775,1613759974,3335026151,39001679337,67956700779,14224402599,1571858601,5759092907,161478886,32451787174,3440904615,13182237161,2531793386,6684719721,1,21820674,16,10983854823,786437159,4182332518,398292074,24644052183,1195259223,29387396578,6212666855,6675863142,2668451435,3259275431,2023270569,32193804459,2261924267,550021607,1336793578,2,69468865,4353154,19,571442133,73307221,6086038630,10514290007,3783140715,16840177111,1975797223,12757472747,1761781346,10965640809,3529869474,9720133799,19791665323,648333539,3356608746,4745537959,95308203,1823111657,484244138,1,207598402,17,13138277327,15792358361,11950289898,5433222617,16998528476,14362490342,2156320231,2285643241,14964823655,10899318378,22680127083,27877963563,1982097579,4076476906,419887595,15501056617,5364869802,1,257022528,8,7570687447,847574498,10900801001,4051924459,20776150635,1193007271,841681318,1161533927,2,11094465,520584448,18,8042632143,4860490726,338093034,3287471335,12603630886,14654621143,29554656742,6247917034,4912952938,20287297323,6759700711,3331140007,6381578666,2030967211,266815975,5609118186,14559554155,7453575850,0,14,14057915351,2541200359,18884445670,11262727658,11640931819,36807612011,5938353963,5498161382,1617025255,21091465638,15445621159,8979220970,8486738602,22758521579,1,101434817,16,5182002089,5166486479,16491623,13046322534,20669617638,745305575,161322474,12290778713,1315739239,21197170283,287578281,7299844326,4521273770,19172981163,3076274666,8800512617,2,167728707,96461122]
private theorem ok_13 : checkLeafNats false 21618 G_35 L_13 = true := by decide +kernel
private def L_14 : List Nat := [1000000,0,0,0,2,71228525538311636196610,76275217103667140281475,18,1408001,7,127424,224013,32020,64035,32039,96042,96043,224003,6,8128,8020,56025,32033,24042,24043,1344004,6,147648,48016,208038,176040,112041,32042,896006,6,55616,32017,160038,32040,224041,128042,64009,4,2944,8013,8025,8039,174,1,102,185580,7,33033,14924,27728,28828,9638,9641,9644,4096014,7,50496,192017,64025,576038,640039,1536041,512042,250,1,92,384073,3,3904,128009,64013,268838,7,6336,35212,12816,38433,67238,28842,28843,139,1,89,384090,3,3904,128009,64017,8448036,7,649536,1280012,1216016,384035,192039,576042,576043,8448018,7,761664,1472017,128020,384035,192039,576042,576043,8448050,7,571584,1472017,128020,384035,192039,576042,4800043,512044,5,16448,64012,64016,64038,64039,180,1,99,22,1102607083,9891210201,1835422759,882074705,2637161766,549873126,5553350123,2291693162,809101098,11159062761,1471216039,1845094826,427448807,3930634729,7361333739,1407125996,506415657,2662824554,6229904043,2247891691,3117521644,576875308,0,39,8448,1,92,7,123160832,167953676,185193166,5545564,53203879,81721193,64019692,11871360,7,33033,14924,27728,28828,9638,9641,9644,6,692812375,775548198,149651303,174358697,157006827,461694572,24578304,3,3904,128009,64017,7,74753920,316187729,73611476,197870999,194773788,46536359,31124332,16384257,5,12608,32009,96023,32028,32039,4,666895119,345620183,43202408,179363242,11871233,7,33033,14924,27728,28828,9638,9641,9644,7,266509184,1850133387,258462289,333595988,457383191,162437671,371762219,12801,1,99,2,105708116,14244759,8258,1,92,1,754049623,9346,1,98,3,66316263,132935081,43335468,15362,1,89,2,13621863,257488105,9219,1,98,6,239786315,99709645,171734996,158615705,30129639,617402603,4103171,4,2944,8013,8025,8039,3,50268390,52991527,31421164,40960260,6,20672,32012,160023,224028,96033,64042,7,52521728,385629708,161404944,278612887,277433249,31093282,208457452,172034308,6,128448,64012,448017,384023,768033,192044,2,3663462,339243,172032069,6,291264,128017,320020,768023,192033,384044,2,99320231,91026027,90113158,7,127424,224013,32020,64035,32039,96042,96043,5,119503179,345581719,149850791,27699048,211506346,90119175,7,127424,224013,32020,64035,32039,96042,96043,6,86384716,60650839,107516201,67899434,157209451,57111084,90112264,7,127424,224013,32020,64035,32039,96042,96043,5,75661017,238618140,5783079,513621161,18471403,540672265,7,571584,1472017,128020,384035,192039,576042,4800043,6,75629709,125737236,246825753,9547809,140566698,280314923,540673161,7,649536,1280012,1216016,384035,192039,576042,576043,6,108854179,78903270,940583,40551594,128329579,118947180,540674313,7,761664,1472017,128020,384035,192039,576042,576043,7,89462976,128536140,111045968,94732262,70491752,6130985,56036586,17204233,7,6336,35212,12816,38433,67238,28842,28843,6,2590336,62886221,92873553,61588967,36236328,164153771,24577034,3,3904,128009,64013,7,27036621,1266299152,1347269905,1454679,320533603,14657000,207908906,1638667,2,2752,12823,7,28301568,1373864843,137283857,76509911,128317287,31808040,22130027,86023179,6,147648,48016,208038,176040,112041,32042,1,39269143,17204235,6,7872,51212,44816,38423,76833,19244,6,11100236,26136657,64970918,73634537,74756394,47193196,540672076,7,649536,1280012,1216016,384035,192039,576042,576043,7,71733632,137001933,106551761,89804439,73911719,98397800,460582763,22528268,7,23936,56013,8020,16035,8039,24042,200043,7,20850048,380197197,1073774735,153000144,190190937,53900458,332286507,90114316,7,127424,224013,32020,64035,32039,96042,96043,5,36824912,132033894,26234217,110571242,226511276,1638471,2,2752,12823,7,102639680,118898700,78325520,189766241,16099240,85700841,37295788,24576077,3,3904,128009,64017,7,69662208,48658381,44812881,312672358,43548328,6106857,189565354,540672070,7,761664,1472017,128020,384035,192039,576042,576043,7,103490880,140354957,309429071,28330279,67767528,50677034,650336875,24578318,3,3904,128009,64013,5,46756244,545810135,235721959,79230184,198267690,24576271,3,3904,128009,64013,2,24461197,200081940,172032080,6,128448,64012,448017,384023,768033,192044,3,66644621,171890964,111770218,24576145,3,3904,128009,64013,1,456071010,24577165,3,3904,128009,64013,4,170696973,42828882,363296727,86407143,11870286,7,33033,14924,27728,28828,9638,9641,9644,6,34307340,201373911,42432611,334757542,1343275,234560300,8329,1,99,1,1146794,8462,1,98,6,113274829,144747282,352283682,26825767,186146857,159490796,0,0,14,632833002,15692097001,2515531244,1696463275,2770455017,3180878314,1165580780,35687787113,95291648619,7893166700,5593696938,103064312555,36026055404,2972244780,1,64841728,8,580363303,29484713431,12795397609,668543463,3590019561,1232042476,7156288105,1628719724,2,757758081,154519488,14,13283189711,18504123881,1909409964,18536941803,4636932519,7820868011,1057335785,1499204074,3965823468,2986588842,5712624299,7222115051,8535022316,482278188,2,40044993,368023232,11,2807023063,4137743847,1934694567,6551468454,6825855402,2904881579,1675090407,5675960937,1896925867,8943524587,8900029164,2,117068033,57824640,16,2938413991,384627793,332178903,8275305961,19194959339,5604558316,2528503975,46917804,323836391,5437577705,13115640299,7075822060,390638123,8928283244,12148722412,2156694316,1,615095425,16,734180071,4284208106,102921297,3697776087,366700007,4546451046,99595882,5057459820,3068729770,1015265767,3226290666,5317777899,2890717801,3954866858,11931589291,3275299564,1,133456769,17,7681721196,1397994447,62504154083,688153706,3056276967,18727429737,3456996972,1507428579,4152203498,3326409126,9673804202,3025648105,1480489450,12919876075,3723975273,12515031723,10336922348,2,308759745,427066496,17,1866634087,507737131,19620443305,11019380183,12629173724,24676959721,4034946663,20016621161,6446073452,4594628380,3089881255,11614435497,18439747755,5180352684,3797064106,5098605033,4096424684,2,133517313,96734976,10,763601767,19114759119,14152766442,7743911383,2486462060,3344791721,930916839,1715943914,8915630763,5217082092,2,71327745,419326272,18,1869759335,5000782891,16323665,603755607,11187844567,827037287,3544581740,2396211367,2216147113,3486374060,358304170,57260519,2159905259,3323091564,2226219690,8355052203,5447248619,12217965292,1,131898816,12,2104103783,4877931498,561935511,18442782167,3209237996,4877850215,4901337579,115698281,7768361580,5162343082,19824454315,2503506668,2,219535937,84950208,10,332063591,4333872599,3742922217,3693111463,2834520236,2760047019,632437223,1494461033,2738899564,9737415403,2,353518785,108280256,21,31003140838,1945985771,8800900047,1271710759,13767761,4800341286,195925481,3312014828,3104544355,4727613612,4809030055,4154157482,3588368873,1277819370,4932487659,1750497772,5114337900,7311817386,12888484523,8738118379,2387532524,0,14,8559334351,1697448999,394372183,2423109079,4901365351,6756055267,106555879,2150439401,1247615466,8033708652,2273028778,4353194667,12226501355,19593349868,1,98360384,15,12018279895,6123677863,5427824870,4140947689,1032906987,5862312358,2666453418,136333799,1177512425,2986007020,15857195628,10991889067,11546393323,28998212332,1315605292,2,143055425,375420032]
private theorem ok_14 : checkLeafNats false 21618 G_37 L_14 = true := by decide +kernel
private def L_15 : List Nat := [1000000,532,0,0,2,66546759012912902227073,149365213808956019758142,18,7808001,6,718912,1344013,704035,64039,384042,192044,704003,6,34432,64013,8023,104041,80042,88044,1344004,6,147648,48016,208038,176040,112041,32042,896006,6,55616,32017,160038,32040,224041,128042,64009,4,2944,8013,8025,8039,174,1,102,384108,3,3904,128009,64021,109562,6,6857,7180,49687,11111,27881,16492,4096014,7,50496,192017,64025,576038,640039,1536041,512042,384073,3,3904,128009,64013,2112038,7,78336,160012,352021,24023,312041,240042,264044,139,1,89,384090,3,3904,128009,64017,23424036,7,2162496,128016,3776021,2112035,192039,1152042,576044,64044,4,2944,8021,8038,8039,180,1,99,23424018,7,2162496,3776017,128020,2112035,192039,1152042,576044,4736050,6,347072,512012,768023,960035,64042,832044,19,980632423,1019397159,702719078,1194218601,162559082,1647461484,4133218534,960661737,2946247080,748472807,96983528,3872655849,708606442,7858960937,1610140204,226179690,5871659628,442583724,1383037740,2,10800256,15718913,40,7004416,6,6857,7180,49687,11111,27881,16492,7,85748736,494689865,367403788,144922960,633789911,13419175,51518824,24577152,3,3904,128009,64021,6,411995157,617123991,63457443,320965799,42935336,640317801,24578304,3,3904,128009,64017,4,610939922,97496615,286040809,138473068,49152257,7,32832,96009,32012,32017,288023,96034,96039,6,242366223,2083985,557856983,327842024,57773930,362938476,24577025,3,3904,128009,64021,7,239835264,555742221,511582865,852049303,261542823,356422314,224259947,12801,1,99,4,66807821,114405458,71394647,45519208,7004226,6,6857,7180,49687,11111,27881,16492,1,22794007,9346,1,98,2,594659799,205081127,9219,1,98,7,522702797,50436048,2379025,94473433,65724647,448837417,150371434,4103171,4,2944,8013,8025,8039,1,47013543,90112260,6,71744,64012,784023,336041,96042,176044,7,72571648,189530700,174331728,621644951,92159208,55668649,65126442,135170308,6,124608,128017,224020,864023,672041,192042,3,96479383,32772391,246256745,4096069,6,6848,6409,6420,25623,6440,6441,2,72442647,116357479,499713158,6,718912,1344013,704035,64039,384042,192044,6,2947921,12233172,251314583,44008039,202888232,196674604,86016071,6,147648,48016,208038,176040,112041,32042,1,181972695,499719176,6,718912,1344013,704035,64039,384042,192044,6,83273934,1918928,27298709,11711911,78021224,102328489,499712263,6,718912,1344013,704035,64039,384042,192044,6,19077332,29567703,50056488,325967977,996778,140408172,303104265,6,347072,512012,768023,960035,64042,832044,5,107645709,67131028,178147817,185744106,149508588,1499137161,7,2162496,128016,3776021,2112035,192039,1152042,576044,4,53533521,29155863,19018599,63786603,1499138313,7,2162496,3776017,128020,2112035,192039,1152042,576044,7,271291468,691051472,507402769,175161303,95854951,106745640,61213356,135169033,7,78336,160012,352021,24023,312041,240042,264044,7,95826317,16488529,92837399,54536295,136861800,91498027,61493932,24577034,3,3904,128009,64013,6,168600512,360880844,12941269,29031847,518020072,1215576619,4098315,6,6848,6409,6420,25623,6440,6441,2,17190935,106815724,1638667,2,2752,12823,7,60184384,218844557,5279057,134186727,122546344,33156009,56359146,86023179,6,147648,48016,208038,176040,112041,32042,1,33128360,135169035,6,124608,224016,128021,864023,672041,192042,5,7188262,62289513,67505322,42309675,9317548,1499136076,7,2162496,128016,3776021,2112035,192039,1152042,576044,7,74070144,1425869,56154640,91384359,36356649,66411754,12378156,909312268,7,911424,832013,2368016,2304023,2880035,192042,2496044,7,695165324,670107469,94148688,28251415,134713832,104874729,140297004,499714316,6,718912,1344013,704035,64039,384042,192044,5,5650832,98662371,12890663,41971624,40308522,1638472,2,2752,12823,7,110115264,81062860,93162640,339919895,207020969,123386090,92705708,24576077,3,3904,128009,64017,7,732700300,900625293,379187665,109196503,249846952,178074602,703037867,1499136070,7,2162496,3776017,128020,2112035,192039,1152042,576044,7,681059788,499742925,160687696,141790359,110438311,238364650,83173228,135168078,6,124608,128017,224020,864023,672041,192042,5,73280013,132977300,58595927,112671146,15516524,24576143,3,3904,128009,64013,2,251159885,206801815,24577165,3,3904,128009,64013,4,717115666,29995671,45441895,46106540,24578320,3,3904,128009,64013,1,29120680,24576273,3,3904,128009,64013,4,232248589,253437906,10120855,69075180,8329,1,99,3,100423632,144413205,80860841,45057030,6,34432,64013,8023,104041,80042,88044,7,2034496,187710349,114578645,195784087,78140711,64752105,32896427,24576080,3,3904,128009,64021,5,126564309,345683479,149203367,135911720,254283433,0,0,14,2775974823,1425519916,790615399,14990591447,2660197863,15199593961,9458456745,1429522664,8293247465,4041001514,3833031212,16937495145,2724768428,4140862252,2,71962112,656224065,7,7199048615,37472097751,40593245673,1912920231,868637159,9368697321,21571041897,2,397012480,211804033,13,2710836073,146457511,1190737004,3510560103,5436741079,11819608298,937068968,87919018,1330170343,957077992,906926569,3055766186,2176944940,2,27477184,294172481,10,13645845975,3119814119,3242014185,691910823,4351015403,59714089,8135842347,2988903017,380840618,1030785836,2,148849600,154412417,16,11356988247,4375507879,227468369,2894312553,552338583,412382508,5959415143,658884071,5582317033,7510025708,137075176,200567273,7008258604,4403018345,573651564,5454945068,2,253662272,250599553,14,848745321,4129252823,372086249,47954147,9258674410,3812862188,9728952746,1041918439,540625386,6701873643,5664672361,4864305772,2353478314,1805834924,2,52528384,106855041,14,3598951788,7015441879,1285817826,12279137767,44184864995,26965256422,25448839402,4092000678,10148579817,1239689706,1125308908,19281873514,5957397100,3437427436,2,168006720,193809281,18,12090450537,1468920663,3480683367,1906467689,1794446247,835785836,23461205143,9147131177,21339510242,2132358633,1767433708,2039625895,269343207,5706250729,1054075372,2933844521,2731166251,1725168428,2,16977856,152062721,11,642941783,12839322473,4864033703,536261736,5397628010,39419525347,6121355498,2311670186,330754535,2086201900,1309198956,2,460882624,151876609,18,4181140311,428770215,733451372,1775428905,1983083880,178492778,4749501911,10920351202,4796921321,9220839591,2843343082,7291902187,3615033770,421902823,339044841,2182552105,4436843051,457218860,2,70796416,267486529,14,4261729385,12235507159,8743314921,10105800938,1102768615,316074473,1898691052,6238435881,13615278635,3197856361,5483510442,442542763,2734889644,2548751148,1,170657217,7,3249402791,300799015,2359940567,11979871721,1167317609,3842513516,410000172,2,254478656,82174401,20,1204605798,457442153,5970662380,1412006951,1852552300,17532073129,3698447831,6432097769,169068778,11059636650,337234407,1966168553,1839643115,834460140,2210564649,1990482475,1827392044,865643113,6653794986,475319084,0,14,996959271,41186410,885978220,1570674154,4637210858,4574099880,482826727,730577385,1925593580,930740777,1617426986,708487724,4931095145,600857388,1,84730432,18,2675974185,5345178409,743150439,509420651,2106315943,14329894359,4550616551,26108024297,8814609899,1088546284,5868267687,4011112675,34375239910,5580667369,202275369,5283506731,24008944233,6005922412,2,55738752,32517441]
private theorem ok_15 : checkLeafNats false 21618 G_38 L_15 = true := by decide +kernel
private def L_16 : List Nat := [1000000,0,0,0,0,20,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,175561,7,18445,23118,1494,55585,33959,24616,72297,2176108,7,7616,512014,64021,640037,384039,256040,768041,121690,7,18001,3158,29153,11173,25447,21160,60265,139,1,89,128003,4,2496,32008,32025,32033,64044,4,2944,8021,8038,8039,128038,4,2496,32008,32037,32038,153604,5,14912,12808,12821,38422,38441,64009,4,2944,8013,8025,8039,144122,7,1792,16017,8021,16023,8039,32040,40041,364833,7,19392,134408,35213,35216,67223,9639,38440,307206,7,6336,38408,25617,12821,115222,76837,38441,142,3,89,102,105,352082,7,19904,48017,32023,64033,16037,16040,80041,1920105,7,8768,192013,576014,320023,64039,256040,128041,195,1,97,180,1,99,21,3274932262,250085417,21909135913,32922035110,4327515047,6567715791,10148955094,17094841446,2940322920,8035869801,1347028326,4710335849,15327692195,2615010727,3505579494,9504450152,1765546088,12987807976,14281509222,241789415,6665939433,0,42,139265152,7,7616,512014,64021,640037,384039,256040,768041,5,328142933,160589542,408374247,271411496,1265311273,7784704,7,18001,3158,29153,11173,25447,21160,60265,4,179228113,304966118,31130983,443870057,139264065,7,7616,512014,64021,640037,384039,256040,768041,5,467270115,266250086,159470375,440719016,1457094761,11233537,7,18445,23118,1494,55585,33959,24616,72297,3,248449483,54685012,459184407,7782466,7,18001,3158,29153,11173,25447,21160,60265,7,643707592,146452109,704778065,605457429,207739479,41865319,293892648,11232386,7,18445,23118,1494,55585,33959,24616,72297,4,556516107,315678797,378147479,270982761,24577155,3,32704,64008,64021,2,39858512,181883287,24577156,3,32704,64008,64013,4,888180683,335732303,491202327,58615720,24578309,3,32704,64008,64013,4,60100749,130246096,131531991,18675880,23347461,7,19392,134408,35213,35216,67223,9639,38440,7,10834944,617316751,76315349,177522775,131120161,359382499,94842793,24576069,3,32704,64008,64021,7,13710912,364063816,108313168,273604054,373563425,107680613,329820905,24576068,3,32704,64008,64017,7,627726792,126717901,67266065,70387861,162009430,437040101,166975017,24576259,7,23488,112008,48017,16021,48023,48035,48040,6,238141768,291060427,555405588,559949014,53589351,689681705,24578307,3,32704,64008,64017,6,476217429,30097763,253256102,81984295,121109032,81798505,1638662,2,2752,12823,5,103278095,105014356,89878617,86503720,226601065,9837574,5,14912,12808,12821,38422,38441,2,342623307,638612329,19661830,7,15936,38414,12816,12821,38423,76837,38441,7,43085888,109976904,113106896,165558356,316828822,215660839,144213672,139265031,7,7616,512014,64021,640037,384039,256040,768041,7,291430016,962737736,177099469,34457685,180938455,68318501,205384872,22528072,7,19904,48017,32023,64033,16037,16040,80041,5,430162635,1801101,158699284,131870824,501551465,11232265,7,18445,23118,1494,55585,33959,24616,72297,6,59295360,407374088,609909329,569600981,288036054,135380709,8193027,4,2496,32008,32037,32038,5,128503691,41434704,90039955,562720535,195284963,9216256,7,1792,16017,8021,16023,8039,32040,40041,6,108642560,274695310,494328721,649077141,204936726,32008167,9216074,7,1792,16017,8021,16023,8039,32040,40041,3,89920487,600001512,1393357161,22118667,7,12608,32008,32017,115223,19233,57637,19240,7,80138112,259769803,205767313,368232149,11628758,165706277,22087721,24576268,3,32704,64008,64013,2,81593940,55486183,7782669,7,18001,3158,29153,11173,25447,21160,60265,3,719097485,538982297,643165929,4103182,4,2944,8013,8025,8039,4,127197731,213111334,38936231,111655593,1638479,2,2752,12823,5,187307795,6384661,293707747,390484518,15937449,24583183,3,32704,64008,64013,6,100267328,721259342,306140241,84897493,164195031,64175399,221185039,7,94784,320008,192013,448016,1152023,768033,192040,5,335330959,198432083,188823142,285343272,937544617,1229063,5,1216,6423,3239,3240,6441,4,67027784,520257931,936192143,31959329,4096080,4,2944,8021,8038,8039,1,103129062,8193028,4,2496,32008,32025,32033,3,137534037,169903847,197688872,9830476,5,14912,12808,12821,38422,38441,3,121248615,27677736,55219817,155648272,7,44864,512008,192013,192016,256023,384039,320040,3,101371431,95019176,230254377,12294,1,99,7,15394752,412144712,314809421,18728464,248834582,41094311,267895528,19661841,7,6336,38408,25617,12821,115222,76837,38441,2,196178191,454331686,8323,1,99,4,354577443,17221735,420713832,516909289,122881038,7,8768,192013,576014,320023,64039,256040,128041,7,195589197,564485838,241541140,67822230,124682663,149032424,283613609,122880257,7,8768,192013,576014,320023,64039,256040,128041,2,158670925,56866471,8722,1,99,3,259376712,473872203,9463255,12307,1,89,3,259250573,142263591,195510889,6,400050378344,586770463144,1430960876008,20562385910312,312378876545577,576077237729897,0,13,825557544,5697176425,44479046883,824235349,16768898408,47651915113,6123682215,34225850792,56435444137,2945763815,5501258216,20669614569,15259159081,0,9,16369914831,5033673832,20710548585,4997851368,2326931943,8456530408,10362374633,21564303912,42636888617,0,17,12272595497,30191637455,843768936,8289313897,24808563923,43591165155,988738857,15705912745,7980660963,5493012712,2756159910,17948588456,4523112935,4934293992,21036157417,12658235944,31091087913,0,13,4143977576,18618574051,13902025961,2046604629,1799129318,29658605990,7884478887,21597886888,72316348841,7280224744,21340367337,1643403816,5523561001,0,16,33199301606,4371309649,13203580008,39740605545,6417241447,36786206057,13355050403,10718733801,20777711848,18120104359,24013474216,1439152615,3050965480,19259599337,12806761000,21719841321,0,17,5656687527,26422739919,22003594216,6332216422,5110404201,10907591907,26223355177,452580712,6618740135,3018737128,3011357094,1036937639,1940597223,10462075368,24637356521,17532881448,29551929897,0,14,8318296909,1853809511,831738728,28141790179,6535464041,1317487912,9648936233,4680554087,15359088232,34625775209,13203943,900970984,6585002473,373615144,0,20,131665959,4163199016,2929266729,2029236776,769983439,4319613968,1409070183,15882450025,44756186345,36791591,4628518249,3806668199,15059940777,3472479848,13250578659,1054742758,29286459816,969005543,14255520233,17606806057,0,18,6062039784,5823673165,40445821903,6329844713,129352743,4484015144,2435069287,20727403881,4972628072,2296518883,13157210342,2387220839,836942184,3885132137,4933237158,2529372583,15224273320,373615144,0,16,19177173545,1666176016,2615661589,2504238119,4980577384,12219405417,22394877289,17191822760,46139069865,19090847976,413682023,17460250984,2505824678,4940904871,12345665960,1519671785,0,14,67351463,2915062696,7934870479,10133685609,955708887,9366280614,5857290664,23347026345,4747987431,17042676200,39544601065,20406549032,89145903657,93331548777,0,11,3368501800,8380887912,1703666537,9025680295,3269477416,21775176745,4267894185,511281256,2473699750,1345448359,2093640104,0,17,4489085798,6364390248,70416769961,11713319887,8107738217,26679432419,1471423782,3748447591,6767949160,10247099753,2709194153,2422724968,4608072167,15605021160,24361507305,10659408424,31760439849,0,13,16123744803,5511471656,3172570063,18075861987,8906163304,7425385577,8038786275,4143859304,1863547107,8814897384,36600707305,85203431,9044978153,0,21,747647016,8589721641,4150166349,4120536167,10428904552,12294739049,160789799,14672749923,1840145768,13362275689,4201833959,5940692457,6064010841,1670531299,22866004198,10331465960,11181160870,4127525288,2005531111,5184059881,1827686952,0]
private theorem ok_16 : checkLeafNats false 21618 G_39 L_16 = true := by decide +kernel
private def L_17 : List Nat := [1000000,0,30508,0,0,21,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,3,97,105,107,307203,6,5824,64008,12820,38422,76833,38441,4608044,7,277056,128016,704021,192022,384040,384041,1344043,1536006,7,35392,256008,64017,384022,192033,576037,384043,1728038,7,11584,448008,128017,224021,288022,384037,96040,768004,6,68288,128008,64016,192033,192037,384043,1152009,7,68544,208013,16016,48022,96040,96041,336043,153612,5,9152,25609,12821,38422,38443,512122,7,3264,64009,64017,32021,96023,64040,32043,2304033,6,165056,320008,256016,192033,192040,576042,184974,7,2889,5649,67350,8289,58853,16808,75499,512082,6,23232,64017,128023,192033,64037,128043,287721,7,62793,20685,28944,32279,29800,24810,2539,195,1,97,180,3,101,106,107,21,1674428968,1738240613,13589111403,1139102440,21023204310,190608353,1454035984,10012722277,8634352747,16473564374,7954011361,4033267051,1078621608,16540710314,866289067,204060133,5691930725,7222749288,6184552805,2742253928,9288342059,0,44,24577152,3,3904,128009,64021,6,361159694,173589077,822384151,330829669,50223848,805807019,24578304,3,3904,128009,64017,5,57926417,969333399,196582241,37146981,254355304,24576065,3,3904,128009,64021,2,677777573,1207292651,24578305,3,3904,128009,64013,3,106181844,300712407,181183850,24576066,3,3904,128009,64017,7,206632008,666583695,49832721,649361431,415580065,1072059749,218100203,24577154,3,3904,128009,64013,4,587697165,518067415,113016552,182992619,24577155,3,32704,64008,64021,4,54250112,10562249,40533073,298004267,24577156,3,32704,64008,64013,6,85753728,337163016,60499792,93537812,152690593,82517032,24578309,3,32704,64008,64013,6,16113672,352831055,551278099,527485605,27106858,785164075,147456261,6,165056,320008,256016,192033,192040,576042,6,61074312,292609165,25025232,470539745,288845162,168745963,24576069,3,32704,64008,64021,5,292982159,82038039,189002977,385516389,346509162,24576068,3,32704,64008,64017,3,504799563,271068111,9661930,61440259,7,56896,256008,160017,96021,96023,96040,96042,5,935860619,210542607,127286678,309602785,632172331,24578307,3,32704,64008,64017,6,148667150,91536661,375518103,754565605,143944040,655999211,1638662,2,2752,12823,6,421412941,90996562,28938964,107556631,52292321,95292523,49159174,6,68288,128008,64016,192033,192037,384043,2,30127185,10202923,32769030,6,21824,64016,128023,64033,192037,128043,7,80842176,106561481,27569680,71071575,74669601,129308453,50675563,24577031,3,3904,128009,64021,7,282516544,612686799,64822481,285853141,804377697,134819432,1026936362,32768072,6,23232,64017,128023,192033,64037,128043,1,84503565,27648073,7,29248,80009,8016,168023,48040,24042,120043,1,624015,24577034,3,3904,128009,64013,7,45267008,1188860104,5304529,281300180,230497814,758621925,755008427,110593027,7,11584,448008,128017,224021,288022,384037,96040,6,54633216,72003213,47190544,119311831,137471016,42108971,32768256,7,3264,64009,64017,32021,96023,64040,32043,7,139282816,231182024,81345424,916317271,1182152417,1084523749,1081543659,32768075,7,3264,64009,64017,32021,96023,64040,32043,3,444261911,524848872,1540597227,22118668,7,12608,32008,32017,115223,19233,57637,19240,7,34353920,559352392,137210641,212037397,420274775,274674021,757327851,22118477,7,12608,32008,32017,115223,19233,57637,19240,4,132823447,735031009,131450664,289469163,24576270,3,32704,64008,64013,4,199382934,344698721,98350824,581778283,24576271,3,3904,128009,64017,5,858440651,230884749,267078864,1359125782,1307992043,73735177,7,68544,208013,16016,48022,96040,96041,336043,2,222677519,548443603,1638480,2,2752,12823,7,120098312,364732749,440550801,574156437,140849111,341396449,396334187,24583184,3,32704,64008,64013,7,101969352,176007441,374568403,152888853,114741271,140632869,54215147,141313040,7,73152,16013,304016,576023,624033,96040,240042,7,8645888,117889997,33732433,90208488,57721449,160915434,58157099,27648263,7,29248,80009,8016,168023,48040,24042,120043,2,788535247,57738346,294912081,7,277056,128016,704021,192022,384040,384041,1344043,3,60299469,208918414,302061355,19661828,6,5824,64008,12820,38422,76833,38441,7,7529920,32155857,236313367,79847457,368153061,311966250,675958507,49152078,6,68288,128008,64016,192033,192037,384043,2,269568215,4025963,417792273,7,314304,320013,704016,960040,768041,1152042,1536043,3,195732361,127060823,112899944,12294,3,101,106,107,7,27629184,284302536,42775245,304513876,2445160,234170410,75892331,98305042,7,35392,256008,64017,384022,192033,576037,384043,6,4044096,330369487,50220757,123281815,346936805,246662250,8323,3,101,106,107,4,50586187,106346454,56462437,11258346,18408457,7,62793,20685,28944,32279,29800,24810,2539,6,501134797,120179986,733573271,1034336225,227870760,1689088043,18407681,7,62793,20685,28944,32279,29800,24810,2539,3,58294093,51424161,134640619,8723,3,101,106,107,5,403906699,333060943,21744212,353157089,496858730,12308,3,97,105,107,2,45865357,81950222,3,207421271214443,12261971094059,74639707925227,0,9,4709503595,3337552808,36177384363,9792099691,10275481047,37275047397,45597255147,8687008104,16644143659,0,8,763536465,466891883,34325329367,20445689320,1175459307,7956478504,9909234219,17020386027,0,12,17740129175,19940725733,4276302955,44631516371,371336616,2539935147,11686570088,8547846504,12157659498,6214769192,20954618411,9336064747,0,10,7653007979,14742373739,7855810007,45620794853,34603718123,1887033448,26819414373,6945667432,10704783723,20232841771,0,18,17125430248,5398815825,21845587031,21055439969,3366691941,1689715816,46498157675,69898466667,50096551383,54770800097,41150010853,41701279208,66804413931,41471580261,49413818475,41709656424,6086470184,18749561387,0,14,651624975,1751499368,3310244695,1613706152,18703111119,26744976357,26530497515,13074207955,354432363,182650984,14254672229,16035481961,6375541291,3961981610,0,13,967655979,21161771593,8528008165,12515042411,27407340773,25503814891,7690016225,30706321765,26144414056,3058575721,3959540075,5071059496,19143404075,0,23,2088173608,6723956779,1138754121,32775094881,5779403368,27443974763,10437792619,976733205,201991269,8167326824,6004630635,3400783061,13267555621,4759090536,12730619351,3042018785,4368422373,6492263912,20485821931,3995830632,6558108010,8787188267,6274935467,0,18,30713881161,4020671080,2022085480,8793346967,574264271,8451773463,2539848744,8897180715,12561785962,48394896545,12109104427,10406671767,11443185067,21960304101,8096782433,16415811688,1654118952,9238075947,0,13,5344371240,3542299493,1610982251,7743783895,818697232,2866828395,27935282341,22720214250,337888741,5433235560,8264391016,11314072107,15343491755,0,19,15512916553,6943650391,6101262952,10603123307,10420675405,1823060887,11885052879,764539937,323531819,24678581719,14309979621,3958351336,25792697835,21791348840,4870199653,1940425064,4992633384,24619760171,6373980907,0,9,9454600808,11693707883,510624811,1118324840,63481608549,17267292520,63651494251,8071080491,22611524331,0,16,24790458981,15202284136,34856657515,2757485480,18750493647,3243672683,20610389226,2074703191,5910881643,22055183831,42666550757,4976977384,48808949227,19917944933,5537085544,32160426,0,14,18888577544,730841611,10658099754,1358639819,9965683434,24047399887,6560789482,1058100267,392975571,6087443819,1310193128,11316476459,2277952171,16734075627,0,18,29630206561,6651368040,41141957227,3196982093,26640855905,6178112360,38029214571,5801202600,2283066384,1817973782,4142588971,14232606167,15649146977,22064478312,2111281515,1984875048,15441562155,2437556841,0]
private theorem ok_17 : checkLeafNats false 21618 G_43 L_17 = true := by decide +kernel
private def L_18 : List Nat := [1000000,0,0,0,3,75297134266366594280833,78326657231236727096347,74778827935970491317457,24,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,896073,5,11456,128006,192013,128037,128044,2688108,6,40128,384006,128016,320021,384037,384044,2688090,6,40128,384006,320017,128020,384037,384044,139,2,70,105,768003,5,14144,128008,64020,192022,192043,64044,4,2944,8021,8038,8039,768006,6,14144,192006,128008,64012,192022,192037,128038,4,2496,32008,32037,32038,1728009,7,75968,224013,32020,128022,224039,32040,32041,1689612,7,72768,652806,64012,217621,230422,192039,38444,20352122,7,264384,1088012,1472017,2880023,576037,1920040,1536044,268833,7,19776,38408,6413,25616,19240,57642,19243,142,2,70,102,768082,6,31296,192006,64017,64020,192023,192037,4608105,7,36672,448013,448016,576023,384040,192043,384044,195,2,70,107,180,1,99,174,1,102,384004,4,32704,192006,64008,64021,768100,6,31296,192006,64016,64021,192023,192037,25680,3,2752,12806,12823,23,5512871958,16234627478,9144824233,10165584299,505856534,3224457768,4836553259,1629561550,6098195152,7055815400,1365644054,18049090451,5026835,382280746,2141144150,1288479973,10471126246,9114113431,2714047911,4530399467,240298538,3032537708,2355387051,1,106406016,48,172033152,6,40128,384006,128016,320021,384037,384044,5,475650758,533654165,427753891,48528998,60851564,172034304,6,40128,384006,320017,128020,384037,384044,4,578956038,269882447,159104081,193780326,172032065,6,40128,384006,128016,320021,384037,384044,4,160017734,70442261,281887011,167492332,57346305,5,11456,128006,192013,128037,128044,5,486184838,25705741,77431895,472076842,21982124,172032066,6,40128,384006,320017,128020,384037,384044,7,108983488,76348616,779223823,241339413,119565015,46010149,107715240,57345154,5,11456,128006,192013,128037,128044,4,508265101,108271255,198776746,22117099,24577155,3,32704,64008,64021,4,289766918,415254627,74831786,63793771,24577156,3,32704,64008,64013,6,276245254,49658189,34091496,80551337,329028778,14301228,24578309,3,32704,64008,64013,4,245966470,159408328,118076515,123091045,17203461,7,19776,38408,6413,25616,19240,57642,19243,7,10159360,47952136,461901387,17970833,42339734,79354343,58943912,24576069,3,32704,64008,64021,7,31163776,243363014,401118989,369440079,81485782,536614371,608789541,24576068,3,32704,64008,64017,7,41638976,244129030,761174216,105220941,5278289,154239382,313658469,28672259,7,29632,64008,64012,32017,32040,96042,32043,7,52486528,58073864,528604747,144899281,131290774,116709797,11182376,24578307,3,32704,64008,64017,4,473227334,463632595,33105699,153622694,1638662,2,2752,12823,6,187105094,155873741,133411028,21328296,154567658,11340652,24583174,4,32704,192006,64008,64021,5,22239629,100741140,32690263,3181674,33336939,49153030,6,31296,192006,64016,64021,192023,192037,7,60715136,153664582,59253900,19524757,120931990,151096101,148213548,172033031,6,40128,384006,128016,320021,384037,384044,7,221041088,40441286,648632205,435752401,10830359,801642403,416996837,49152072,6,31296,192006,64017,64020,192023,192037,7,44638342,163062477,46939156,77494883,23143207,21430634,98939756,90112073,5,97984,64012,256023,192042,256044,2,271790479,47087267,57345034,5,11456,128006,192013,128037,128044,7,121628288,309089030,749813770,950126927,515357654,867669027,336029221,8193027,4,2496,32008,32037,32038,2,497554443,33065175,1302528256,7,264384,1088012,1472017,2880023,576037,1920040,1536044,7,139157056,307924934,141493836,72244624,384163607,416430117,230193836,49152267,5,31296,64012,64017,192023,192043,7,55659392,173533510,58234897,249875669,172455703,313938659,81487077,49152076,5,31296,64012,64017,192023,192043,6,166337990,113305297,116222418,26731880,287828587,30405996,24576269,3,32704,64008,64013,2,29522060,39629713,172032270,6,40128,384006,320017,128020,384037,384044,4,302704006,922057163,95135757,19012586,110599177,7,75968,224013,32020,128022,224039,32040,32041,1,206892053,1638479,2,2752,12823,7,61776768,16722440,32571852,127001877,2231255,176394147,9086631,24583183,3,32704,64008,64013,7,48087424,115222214,323464778,10335120,8465175,721891,1815591,49153039,5,31296,64013,64016,192023,192043,4,292634182,384130195,30830051,16275558,90112263,5,97984,64012,256023,192042,256044,3,69942662,379938511,258575722,4096080,4,2944,8021,8038,8039,2,4671061,125904163,49153028,5,14144,128008,64020,192022,192043,7,40622848,21878790,116144200,21284684,58018128,179337879,68357418,24576077,4,32704,192006,64008,64021,2,41401429,129005228,155648272,7,92864,64013,192016,256039,192040,256041,384042,2,205644934,85031148,12294,1,99,7,74844096,217447563,178407695,119518359,111130915,2625640,132517803,49153041,6,14144,192006,128008,64012,192022,192037,4,265962118,320070611,2950805,70171621,8323,1,99,6,35484496,114292053,227953494,36885993,96518571,8244972,294913033,7,36672,448013,448016,576023,384040,192043,384044,7,24181888,562638093,147016401,335495383,61076392,196324715,128027500,294912257,7,36672,448013,448016,576023,384040,192043,384044,3,269288902,88609485,97376556,8722,1,99,2,413585578,269067243,12307,2,70,105,3,185068877,20711191,136078444,4097044,5,2368,16006,16013,16023,16037,2,28265990,49320805,15360,2,70,102,1,139105004,15381,2,70,105,1,74845292,9238,2,70,105,1,89750380,8279,1,102,1,35183852,0,0,8,22573752724,6329266600,19544404394,1240237397,8790435299,1378077225,1450261097,1092823852,2,178304321,50029504,5,2788897873,15988250071,3011667435,6403697004,5246483244,1,180481856,17,9576407467,3555185068,2138157911,672432997,243110807,232952783,907367445,29279372499,531444963,219993429,7958787543,2522383851,1246017763,7520254314,3076147564,5742709484,6279928620,1,282725570,6,3699929512,8626745772,1482347861,987875560,723638636,2583198508,1,451687937,20,13257322892,20123980175,6947049879,5517095336,9421095338,2314625452,4727202600,14320493419,2220450897,55141478,956237077,6046278949,2636453158,9789823208,7569701228,1455577512,181516844,17644059307,6556961516,5653781292,1,333277632,11,7812469160,10135462634,10056418255,3520333160,211192040,1081215340,7294384550,1227819564,647318187,6692784876,7476407084,1,76903234,9,5504786829,7100277160,3090670348,159064847,2530374508,25647997923,3312215400,4934773158,539482924,3,73001986,137969409,98116800,17,691425677,3147792808,20276887979,6631969196,1837912789,271725397,3883775084,2269508780,7064638825,11423577450,1448478059,1349002711,11124016613,1197614572,5432035560,9298709228,2711976748,1,157919424,20,17453224333,8355926420,11220939177,9776505258,3696595789,12208173902,6265205608,7519601515,12672918479,3426284522,2952680492,207070314,202388758,5155222956,1072978284,15620389290,873585192,37128745,5955619563,3368565484,0,16,3803853197,2971787668,2824069544,13643714987,369062764,1118565392,6089450729,1359946986,648938856,5817628010,3748394455,5582947813,5887551721,1151822187,5707193068,1035856684,1,49325056,13,28990931351,3051905451,9798742444,12036121322,3082126157,2460304727,14350165463,5199316453,1084508395,4883949932,1557924522,4184972012,6979808044,1,111830849,3,7756969451,1384549100,2718337836,1,365033153,10,9086906792,1820488105,12012946383,436704620,8413906391,6783617251,1393416554,8957495660,19580942762,8784849708,2,113033985,48244864,13,6892638632,20033040938,4790363114,557392977,4724413527,504407274,12273931690,1044850149,2128983528,3052419434,3386276266,1001437740,2201918252,1,41399617,19,220819500,8646762893,4044800404,5031121303,7472726440,6314316202,410665772,598156109,564196200,1364960296,4725224747,3455358252,6581732843,3039102444,5435775340,1970534888,218892842,2158148267,2451688236,2,116117441,101745536]
private theorem ok_18 : checkLeafNats false 21618 G_45 L_18 = true := by decide +kernel
private def L_19 : List Nat := [1000000,0,24513,0,4,53321014142972802014238,103745384191479951609003,149378499919733446839298,73546827428997932041374,23,20736001,7,1964736,2944013,64020,384039,192041,1152042,1344044,604178,7,55104,12812,102417,12839,2600,33322,41004,9062436,7,827712,217612,1484821,192039,38440,499242,614444,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,2,70,105,432003,7,15552,8013,32020,72022,24040,48043,48044,64044,4,2944,8021,8038,8039,1792006,6,56256,320006,192012,448022,320037,128044,560038,7,20224,32012,24021,56037,104038,24040,72044,8448004,7,798912,3648006,64012,1216021,384035,192039,576044,1728009,7,75968,224013,32020,128022,224039,32040,32041,1536012,7,62912,576006,64009,64012,192021,192022,192039,3648122,7,14784,480009,256012,256017,672023,96039,384040,3264033,7,273216,32013,320016,288040,864042,96043,192044,142,2,70,102,768082,6,31296,192006,64017,64020,192023,192037,226281,7,29385,21837,1166,21456,41687,5991,23848,195,2,70,107,180,1,99,174,1,102,198,2,70,101,24,621547559,3974823977,4287627308,22655787407,607007142,3557392807,4172734889,5341061740,4783313705,304329575,1334944620,8720286631,621323345,973309030,5707195689,3004364140,491378090,3450160556,1129133545,710678887,5994981802,1583057384,167795241,2149739052,0,46,24577152,3,3904,128009,64021,6,12699974,313052170,348097301,158947543,381091043,82234023,24578304,3,3904,128009,64017,5,15311366,113240081,314469204,32072744,70127468,24576065,3,3904,128009,64021,4,283138758,218617813,122557079,87619175,24578305,3,3904,128009,64013,5,245339590,259277394,39919511,93558183,302278314,24576066,3,3904,128009,64017,7,148649536,82302353,12755861,6192663,451192867,140619816,313812780,24577154,3,3904,128009,64013,4,311486157,249639506,345626391,124307626,579994755,7,827712,217612,1484821,192039,38440,499242,614444,1,5290019,1327105156,7,1964736,2944013,64020,384039,192041,1152042,1344044,5,19534157,16970919,38081129,132845290,157839340,1327106309,7,1964736,2944013,64020,384039,192041,1152042,1344044,4,41937292,153400725,70892518,46949548,208896261,7,273216,32013,320016,288040,864042,96043,192044,7,398144518,130671884,227238861,41651729,269213987,76552491,106141356,579993669,7,827712,217612,1484821,192039,38440,499242,614444,7,222119888,907391188,620983765,3090855,45991976,96484778,89573356,38666308,7,55104,12812,102417,12839,2600,33322,41004,7,470900556,526422800,567632980,151493603,78587495,67424872,259050220,270336259,7,320448,627212,281617,115223,422440,1036842,307244,7,708442246,39507789,608032336,593469777,115724903,205029480,189797164,38668547,7,55104,12812,102417,12839,2600,33322,41004,5,99108428,209738261,26755415,101945507,172727724,1638662,2,2752,12823,7,255238342,203126924,359707728,341130708,37543783,29636456,37170220,540679174,7,798912,3648006,64012,1216021,384035,192039,576044,3,410524422,57966248,64175532,49153030,6,31296,192006,64016,64021,192023,192037,5,12883085,12089744,41806935,120219114,131409131,24577031,3,3904,128009,64021,7,230728902,1645836493,1599725969,1520338837,52549095,330704874,157918828,49152072,6,31296,192006,64017,64020,192023,192037,7,203211014,110491853,51875472,60366996,140076183,86905957,58589164,46694473,7,36672,115209,12812,12817,307223,96039,19240,3,65319953,125271779,56195308,24577034,3,3904,128009,64013,7,183649606,1429635724,1217230477,165393169,623145251,57251751,498581804,35841027,7,20224,32012,24021,56037,104038,24040,72044,5,43936144,91611939,4185895,144953770,133726252,233472256,7,14784,480009,256012,256017,672023,96039,384040,7,191415814,416773769,264467213,485582609,434754581,512835299,349159403,233472075,7,14784,480009,256012,256017,672023,96039,384040,3,139823497,72863893,350646615,49152268,5,31296,64012,64017,192023,192043,7,424969926,529513932,288731024,63410068,212768471,234706346,45895532,49152077,5,31296,64012,64017,192023,192043,6,44179661,6326418,90163988,19806743,89704619,57255148,1327104270,7,1964736,2944013,64020,384039,192041,1152042,1344044,5,45164678,19671242,14827153,134920358,51942376,24576271,3,3904,128009,64017,5,365413830,102512781,74862567,121196328,5212458,1638480,2,2752,12823,7,81319430,115967185,359423444,556338965,57664599,60279207,108615082,1327111184,7,1964736,2944013,64020,384039,192041,1152042,1344044,4,80825230,165342485,146054039,6166951,49153040,5,31296,64013,64016,192023,192043,6,211829702,144825617,107722597,14655910,11877288,175368428,46694663,7,36672,115209,12812,12817,307223,96039,19240,6,66618118,201237393,139617879,52056547,115346026,157735660,4096081,4,2944,8021,8038,8039,1,4538279,27649028,7,15552,8013,32020,72022,24040,48043,48044,7,3020,58615821,54756948,147554263,42582375,79319272,115622506,49153165,5,31296,64013,64016,192023,192043,1,156142698,12294,1,99,6,56780045,121796436,145406103,32111592,225915882,49458732,114689042,6,56256,320006,192012,448022,320037,128044,3,268201862,92284010,27636396,8323,1,99,4,45052486,74624551,365765866,263435052,14476297,7,29385,21837,1166,21456,41687,5991,23848,7,380429769,80634765,283203216,409135442,141689559,160266535,130779688,14475521,7,29385,21837,1166,21456,41687,5991,23848,3,131860294,245337609,195992845,8723,1,99,2,16414861,177227050,12308,2,70,105,1,164076877,4097045,5,2368,16006,16013,16023,16037,4,179735430,212633545,66549927,17726952,12309,2,70,106,3,42060757,225355811,112135340,12304,1,106,4,492296518,40540305,128461160,69079084,8726,1,106,3,98821642,63295125,125345379,0,0,9,13857558925,1624351144,14606332330,106718055,1464329559,17937663447,9922246119,8407329258,17380801196,3,63990912,328831489,27979970,3,8813208137,19667932631,594979303,3,435344067,23225729,61540546,8,3948499368,16696353353,11962393175,6619317607,1630918103,7480834470,2255931815,3983084332,4,32222403,493231424,32397505,385284930,0,4,244205955,55768256,152694209,185187266,14,19625050519,1420112296,3478217289,4393230935,2639606568,675062870,6780240998,834524268,877360487,7883445736,383854952,4666202535,3479083564,285063788,2,61702467,375836417,12,10217607591,255092072,4444207336,10348194025,4875913638,3288181161,1204509100,147204583,5126187500,3178707564,3450084010,8213748524,2,33621059,288686529,13,1033286055,4618019242,2997191511,5177021411,11863139479,357606887,1196508648,4574926314,15333161187,5889181926,9476225260,1485289894,3008092588,3,133515971,96585153,80362626,17,10058486184,18312925769,7821398610,8349074007,839557735,4686865000,1179148941,618275669,458654631,1120207893,2111546472,4299924839,2490480087,898725352,859494759,2396330407,479300072,2,173168001,290644674,16,15728869778,160407975,9171935656,10056098218,2252100169,7504122445,288514664,1344484135,4733068136,1577817191,2041480300,675911144,1345681831,2369223148,1952471592,1847069227,3,184880835,322215553,264874562,10,23020327497,3068912232,3184186024,644720087,677160424,1475692775,3847805351,241187308,2156108460,2424769324,2,61685955,152782977,10,10929451432,14049899081,23322145367,1453249644,2473969111,1889310183,3217873384,1907612139,101980780,3220908844,3,211745475,316918016,784353730,1,10130264663,3,114624707,498228864,183295553,12,12486676904,1992672231,47465576,3410760809,1140926698,2946742695,305138089,8663910826,6025562540,176142823,4663237100,9541917484,3,258527360,106865409,205615874,11,4940200,4721464298,1722086487,677012579,2831894760,501250536,3777591785,4060994028,4217317994,10141285036,5088992044,4,6498691,457857856,66875521,579142018,17,7207539089,1339408791,9607405992,441197137,15557734999,6906659431,345138023,746316904,3963053223,118633832,4811638247,1353262568,7984863654,5930174892,943319527,2011179496,2050521642,3,177503875,163637184,641385858]
private theorem ok_19 : checkLeafNats false 21618 G_46 L_19 = true := by decide +kernel
private def L_20 : List Nat := [1000000,0,0,0,3,68223661244498142884987,95680470974471050675400,70594860488886454232259,24,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,3840073,7,40256,960013,128018,1024023,320039,64040,1216042,9344108,7,156736,1920014,832021,2048023,640039,128040,2432042,9600090,7,148672,960017,2176018,2048023,640039,128040,2432042,139,2,70,105,307203,6,5824,64008,12820,38422,76833,38441,432044,7,17024,16017,80021,32022,56039,8040,8041,1728038,7,11584,448008,128017,224021,288022,384037,96040,384004,4,32704,192006,64008,64021,1728009,7,75968,224013,32020,128022,224039,32040,32041,11136122,7,93888,1184017,352021,3264023,672039,1248040,1440042,364833,7,19392,134408,35213,35216,67223,9639,38440,368654,7,24337,10069,102934,72803,12903,42857,124266,512082,6,23232,128006,64017,128023,64033,64037,358505,7,1088,38413,102414,76823,12839,38440,12842,64006,3,2496,32008,32042,195,1,97,180,1,99,206,1,106,1344048,7,153536,224008,64020,384023,384035,96039,96040,25680,3,2752,12806,12823,25712,2,2752,12823,23,2505183273,1361899562,21248197033,29432889897,12934595114,1364751055,316687207,9890194383,1875100628,778634209,5845885987,211444841,6457873514,743867619,4213933417,7992776042,5263226282,14814336489,94054632,1457465832,3364354537,2583853546,1325832744,1,21802496,45,598017152,7,156736,1920014,832021,2048023,640039,128040,2432042,5,221827534,135494421,717788119,111609575,122693738,614402304,7,148672,960017,2176018,2048023,640039,128040,2432042,5,510953675,1031836559,73045140,368413079,17380968,598016065,7,156736,1920014,832021,2048023,640039,128040,2432042,3,6638615,89959843,317169130,245762305,7,40256,960013,128018,1024023,320039,64040,1216042,6,314685062,234264141,10759762,21301844,259852439,48997799,614400066,7,148672,960017,2176018,2048023,640039,128040,2432042,7,63801617,539910036,558131605,54730915,377948773,17876456,439969705,245761154,7,40256,960013,128018,1024023,320039,64040,1216042,5,102163789,362265806,398801879,240728423,4343400,24577155,3,32704,64008,64021,2,68115211,95310995,24577156,3,32704,64008,64013,6,399961547,6193487,55028180,38595991,22195169,6029800,24578309,3,32704,64008,64013,6,15952070,106381328,109202710,294186979,8561831,511683242,23347461,7,19392,134408,35213,35216,67223,9639,38440,7,156478536,546919435,546070991,55460247,321001377,483188131,60247528,24576069,3,32704,64008,64021,7,380619334,208137485,239772180,262438165,56066647,10625185,323912163,24576068,3,32704,64008,64017,7,251567117,136849489,17086037,232899670,307405345,993893091,88097065,24576259,7,23488,112008,48017,16021,48023,48035,48040,7,322504072,94649421,204917200,426880468,204691222,110806561,289101672,24578307,3,32704,64008,64017,6,127418310,54023184,35321107,870122275,234963237,594353898,1638662,2,2752,12823,7,30145350,439967757,275703505,205105237,267169430,313548515,57599015,49153030,6,31296,192006,64016,64021,192023,192037,6,4432848,61928727,48526881,36087077,26527336,83304490,598017031,7,156736,1920014,832021,2048023,640039,128040,2432042,7,96212296,86181840,2340048468,2100836757,6818007,969463587,11921960,32768072,6,23232,128006,64017,128023,64033,64037,7,71803083,108200461,231840015,92922135,216145123,30923173,12558760,245761033,7,40256,960013,128018,1024023,320039,64040,1216042,7,1165600710,1364834440,75677837,491088593,551057173,179368215,169653925,110593027,7,11584,448008,128017,224021,288022,384037,96040,2,610655331,191300201,712704256,7,93888,1184017,352021,3264023,672039,1248040,1440042,7,909959622,284124368,806880721,885353301,1023713303,96614371,180305383,712704074,7,93888,1184017,352021,3264023,672039,1248040,1440042,2,12746088,517428650,22118667,7,12608,32008,32017,115223,19233,57637,19240,7,329210950,19985296,536457236,637896917,413706519,44069859,204453093,24576268,3,32704,64008,64013,5,479755910,133750925,42352231,227157480,175042538,614400269,7,148672,960017,2176018,2048023,640039,128040,2432042,3,377208333,45568020,10975080,1638478,2,2752,12823,7,559195846,431032397,355536529,524399957,230716823,50359649,94373736,24583182,3,32704,64008,64013,4,61608789,9449687,31420771,59870250,221185038,7,94784,320008,192013,448016,1152023,768033,192040,6,118521606,419858696,23701643,229904463,156558679,32293089,61440263,6,52288,64018,512023,160039,32040,128042,4,34377734,175358731,790677647,83605667,27648079,7,17024,16017,80021,32022,56039,8040,8041,1,634576,19661828,6,5824,64008,12820,38422,76833,38441,7,48343488,56746312,8036305,7504340,64970145,119776739,159388968,24576076,4,32704,192006,64008,64021,3,140747607,237321827,145298280,12294,1,99,6,253540166,252404363,1146829,135927380,262782243,3433447,4097040,3,2496,32008,32042,5,364737926,56499600,16171475,457315427,496316266,8323,1,99,6,48967944,194565451,157378259,263946903,172239393,26615272,22938641,7,1088,38413,102414,76823,12839,38440,12842,5,638010381,355122450,268315799,215856424,82545322,22937857,7,1088,38413,102414,76823,12839,38440,12842,2,288141847,156215271,8722,1,99,2,128443211,95504212,12307,2,70,105,2,34849767,6561768,86016084,7,153536,224008,64020,384023,384035,96039,96040,3,27092903,94487400,14658346,8277,1,106,2,154135783,357236266,8278,3,99,105,106,2,57031527,56810282,23600128,7,24337,10069,102934,72803,12903,42857,124266,2,10040423,67995240,23348244,7,19392,134408,35213,35216,67223,9639,38440,4,75966421,1057557603,6387432,650629994,23593047,7,24337,10069,102934,72803,12903,42857,124266,1,126032151,0,0,12,3394868135,9054618851,1694582120,26343867863,6389761511,26900915690,6390757603,493599208,4804671978,634542632,1704729130,9188481706,1,68314688,5,32216593879,3639326183,49895433706,1447746024,3777604074,2,106418048,670315137,13,2946220951,22072185807,12658455779,12960003543,3313989095,21006120426,28580026601,27004332266,1760405992,7225506282,16031357482,3448248937,11658128042,1,141201280,9,10062185699,348505429,2476893539,12884583895,1677628906,53928036579,3241109736,45707184362,31338220202,1,89329025,15,2789253991,3504268199,30559089615,43511710691,1237718055,325620823,1549898856,17651684458,7681610920,1917339112,3809195498,860256744,255052265,9548093930,5107472938,0,13,3767415720,13441975247,6885135331,2091709927,395695592,21887010282,3383068899,22009710825,7771625706,846109160,2966243818,17388993066,13065775786,1,136399552,14,12334429015,6386266983,80783184867,103859240,1337177194,14972507369,485877096,8938231271,28025526499,25317828842,10296547818,2783701546,430594665,8661818026,2,15542016,353718017,16,1343877991,6073930663,887010216,2308326440,1055085649,6790481047,4509467946,638825813,1418655080,8291399127,3868886503,264067559,881605096,6432786922,454175272,2141080106,1,267110145,17,1340404433,4293939943,4515189591,595194727,48319714255,53554349027,2586121193,286635113,6905026007,1052886504,6173611498,958355559,2819582179,12638677226,4103076330,452033066,3367643818,0,13,2684211624,2255061863,374899733,1483908136,3022492713,5655872618,3750278615,5790864871,1946457578,68196840,4481047018,4556900906,8850991721,3,85785920,78207553,21065090,10,12527465423,10145170409,26994320855,8834180583,49945699818,4062718184,587446760,13881358826,564136490,29903866538,1,189489280,7,1686205287,7156295127,646596835,4172998890,239782376,9946237418,12218120874,1,130288961,16,1824633256,14385476010,25046446819,23592014569,3027256271,1502614486,19360793577,472298535,1284834410,36249179607,15361488359,45846943210,6982625512,5575907561,15335193066,5910043306,1,200193152,12,2431836559,9976214051,11497534415,60276896995,931222761,3107775848,13009745367,14001752297,1095621096,2457692650,3402959402,3230030506,2,11129728,89619778,20,5511795089,3206120295,1433908072,3990356970,1141175377,612635815,5069382824,29562660067,1763091797,15420159447,6003496423,170862056,37048432873,63623145706,292014568,1682274794,601082408,10776697386,1703107178,18366950058,1,66580352]
private theorem ok_20 : checkLeafNats false 21618 G_42 L_20 = true := by decide +kernel
private def L_21 : List Nat := [1000000,0,110432,0,10,51183096923433793029605,66591579788554383967473,116805674532619688129581,119790784686708498679125,46781826363563469997790,1801608481096108071977,23860243000741436921293,54177963169636133567796,115507328201326571078973,72137757693346079902911,22,128001,2,11968,64011,128018,2,11968,64015,1920036,7,159936,16016,256021,144022,144032,336035,48039,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,896003,6,20288,64011,64020,192022,192032,64039,768044,6,10688,256009,64016,192025,384035,192038,33798,7,1344,3078,4108,1045,13846,1571,4647,7680038,7,78144,1088012,704021,1728022,1728032,192035,576039,4224004,7,390336,1536006,64016,448021,576022,768035,192039,384009,5,3904,128009,64013,192025,192035,16012,4,256,8009,8022,8035,250,1,92,640033,5,27712,64013,192032,128034,192035,142,2,70,102,512082,6,33728,64006,64009,64017,64023,64039,233,1,98,174,1,102,96067,5,2048,16009,8013,24025,24039,384026,5,3904,128009,64017,192025,192035,22,1873555481,1398927399,7328440719,12400423321,108147107,1440334415,8363565657,11733471843,4706968345,334242919,200115606,70575590,4127917664,8192427622,1044260455,1451566887,3117070374,347596839,23750768870,2305083623,344893862,2010220967,1,90132224,49,24577152,3,3904,128009,64021,6,337117254,629357321,62182474,117662613,163663255,611877411,24578304,3,3904,128009,64017,6,143440838,201797841,321786770,132303892,234185687,79543719,24576065,3,3904,128009,64021,5,100014214,334506057,198117706,188825493,280676003,24578305,3,3904,128009,64013,4,8849094,213169741,452825938,554789923,24576066,3,3904,128009,64017,7,125024768,61510214,80727629,104756559,1065262169,1045332835,248744551,24577154,3,3904,128009,64013,3,231882765,220964951,25716962,122881155,7,159936,16016,256021,144022,144032,336035,48039,2,333418915,29821095,8193156,2,11968,64011,6,333372875,130939671,429451033,39595744,236809699,110259687,8194309,2,11968,64011,6,306315782,284155086,38842581,101093974,29958694,39254183,40960261,5,27712,64013,192032,128034,192035,7,26125120,489276491,108581009,144235478,185237856,389995619,48566119,122880069,7,159936,16016,256021,144022,144032,336035,48039,7,63847552,53071305,111102925,27312916,54807703,41295136,31839271,8192068,2,11968,64015,7,91259456,3543377,2373461,134594966,146890144,341769187,54987175,40960259,5,27712,64017,128028,192032,192035,7,45155008,80933510,832456138,215133005,109065361,713707993,226132967,8194307,2,11968,64015,6,266781766,203453963,145798544,114399894,731481699,92717991,1638662,2,2752,12823,7,19337728,1307974,80009675,71317005,33228560,14987225,10506147,1640710,3,2752,12806,12823,3,50316749,224214418,137916825,270343174,7,390336,1536006,64016,448021,576022,768035,192039,4,48358221,127336210,150942871,13351079,3933190,7,3648,7686,7689,2576,10261,7703,7719,7,32355968,11040454,34403665,71396884,165121366,106700835,9271719,24577031,3,3904,128009,64021,7,225988416,99764173,88858772,4874134,304842848,381382755,21937127,32768072,6,33728,64006,64009,64017,64023,64039,7,15147264,14602121,156239309,87337044,187776217,6030176,43771815,49152073,6,10688,256009,64020,192028,192034,384035,2,32337931,20047693,24577034,3,3904,128009,64013,7,168917632,828026891,208556940,189626577,103840982,28011481,334165027,491521027,7,78144,1088012,704021,1728022,1728032,192035,576039,4,612038,175672011,2693071,19716903,8448,1,92,7,45838464,523659593,40097936,171994901,199169314,284098851,151305062,8267,1,92,5,154465034,153293905,400981847,25448358,60140071,122880268,7,85056,64012,64017,384023,384028,192032,192039,7,71486976,267203782,48070924,137525845,265688087,488541411,69511975,122880077,7,85056,64012,64017,384023,384028,192032,192039,2,8825105,77615591,8192270,2,11968,64011,4,83176006,489005386,19466705,38695719,24576271,3,3904,128009,64017,6,75043846,395651593,3835985,23074521,69135270,75348647,24583177,5,3904,128009,64013,192025,192035,2,33586467,51706598,1638480,2,2752,12823,7,114671808,67233286,6066381,49261205,21483991,90482659,2024103,8199184,2,11968,64011,7,9422412,29172881,119030933,29569431,162779491,143312806,51271847,122881040,7,75072,128013,128016,384023,192032,384034,192039,2,15958022,54914339,49152263,6,10688,256009,64020,192028,192034,384035,6,470049099,707005135,126165655,24549209,498598947,121677031,3933324,7,3648,7686,7689,2576,10261,7703,7719,1,31719207,49152081,6,10688,256009,64016,192025,384035,192038,1,7859363,2169868,7,1344,3078,4108,1045,13846,1571,4647,2,48904010,87266069,57345028,6,20288,64011,64020,192022,192032,64039,3,48934802,9290900,213125027,270336078,7,390336,1536006,64016,448021,576022,768035,192039,4,30257094,81958537,129056803,7817766,12294,1,99,5,48446656,28621318,101424393,137583510,37964899,2163730,7,1344,3078,4108,1045,13846,1571,4647,3,9032454,60607561,15430098,8323,1,99,3,40344976,223973971,28718179,3933203,7,3648,7686,7689,10253,2576,7703,7719,2,43023046,27702883,9225,1,98,3,107627849,234327630,25999206,8449,1,98,3,50884934,589450121,106030285,9355,1,98,1,87772493,8724,1,99,3,13597067,88168013,69638999,6145032,5,2048,16009,8013,24025,24039,2,136219787,59719639,122880277,7,75072,128013,128016,384023,192032,384034,192039,1,5172491,0,0,5,19037012375,2775888487,540161507,4485600742,284956263,6,106051073,76015810,365648323,30336768,774757124,74048773,4,2053182055,17867650519,264545767,2304141542,5,523583233,98753922,101928006,246278211,304790848,4,613680599,1424730279,13104859366,3709655462,6,88901441,115045186,219253702,127604359,263936260,144871429,4,2009032151,629618275,6826539238,771709351,5,130588481,224381314,631942,228632131,15188357,9,3723842121,5415801431,2110415718,270779239,2022782246,1716880860,1641358951,2458638503,17966299366,4,210943873,217410498,51902983,106706885,11,6865871255,6185853337,3269063079,23030186979,14175515865,15727113625,20749837923,21982644454,8141297895,1294952870,8146405799,3,227141958,18538116,223975429,10,2356281933,3109393109,22297285606,12424086627,2316887655,23822379235,15017146598,1950189799,11473205670,5557111207,4,10414024,166299264,114108676,44307013,10,1985515929,71815590,416752231,1204282023,2213102950,3722106327,2178492003,1149921510,2077551015,41736679,6,68640385,10818242,96880646,231587587,140857472,389619204,16,16568935,28016915430,1774163031,1523586147,8487716316,3468428774,2567816803,1321772646,2932569703,5533996835,2037356327,1956575399,51890406,5100157350,574470567,1043356135,3,306100930,59044487,75435460,11,10084024714,1025958289,4086444631,9397834391,676512419,9890973027,254653911,132310631,8257136870,2903337191,1380190631,7,22365954,103471430,128859267,56086151,8300032,288951748,265477,10,4739965335,255087014,4530094679,914772583,68088917,3878573527,1481557479,650536547,1356527846,7341795559,5,201477249,324358534,262339459,426977031,276159684,2,4004022502,392280487,6,150035521,33363522,73904390,174820355,564331847,270126660,14,2894770585,358633884,409658069,6807360227,31532266214,2353959765,984261479,7854785571,271733799,1044735203,994674279,8808188067,3378665639,3616508135,3,264443782,398859591,430494084,4,2445034534,2362643943,3710478563,2755672295,5,193461313,52907842,152868998,159069507,252119428,19,88777126,13639119433,2771550802,29020761,907657820,9229554274,1639260,407458727,5240824870,8709223580,326108501,274060710,3208455639,2245490146,2351601255,913103010,1850837159,179005667,244455847,3,48030281,274426051,7420741]
private theorem ok_21 : checkLeafNats false 21618 G_28 L_21 = true := by decide +kernel
private def L_22 : List Nat := [1000000,1086493,1037485,785505,0,21,128001,5,11968,64004,64019,64035,64037,128018,2,11968,64015,128036,2,11968,64019,128073,7,5696,64004,128019,64023,128035,64036,128037,128108,6,5696,128019,64023,64035,64036,64037,128090,7,5696,64015,64019,64023,64035,64036,64037,128011,5,3904,64015,128019,128035,64037,64003,3,2496,32008,32035,2604,7,192,1295,5139,1303,2595,1316,2597,64006,3,2496,32008,32036,128038,4,3904,64015,128019,64035,128004,5,11968,64004,64019,64036,64037,128009,4,11968,64019,64035,64037,128012,4,11968,64019,64036,64037,32122,7,832,32015,64019,32023,48035,16036,32037,128033,6,10688,64008,128019,64023,128035,64037,128014,6,3904,64015,128019,64035,64036,64037,48082,7,2432,16004,16015,16023,8035,16036,8037,128114,5,5696,64015,64019,64023,64035,203,1,99,206,1,100,21,26979614720,64775536655,140717506579,25043345431,74841280547,20957077540,10388090917,81974567187,17051926807,84558852387,1926881572,25338151205,43844006423,28148777507,25393496612,39241835475,34642093015,103651869667,23939511525,7263831523,24868325,0,50,8193152,6,5696,128019,64023,64035,64036,64037,3,6948098323,360722519,688799077,8194304,7,5696,64015,64019,64023,64035,64036,64037,6,1069333060,2135963151,316361495,648766307,73157348,503250917,8192065,6,5696,128019,64023,64035,64036,64037,5,707946304,8776601107,1270127255,790946659,1568353125,8194305,7,5696,64004,128019,64023,128035,64036,128037,7,50847744,407716612,1176446415,1722512087,4404970083,1682681828,3234672037,8192066,7,5696,64015,64019,64023,64035,64036,64037,6,2231994560,1211536836,2014746255,7634839,1958752547,1086162789,8193154,7,5696,64004,128019,64023,128035,64036,128037,7,1823475136,1814229252,4389604303,313600855,527261731,218011556,1102420069,8193155,2,11968,64019,5,1635685128,30715087,2538091987,8501988,452175781,8193156,5,11968,64004,64019,64035,64037,5,529267204,104586579,121504087,31491684,826510629,8194309,5,11968,64004,64019,64035,64037,4,638103300,337242888,343279140,159510757,8192261,6,10688,64008,128019,64023,128035,64037,3,275716484,422797139,19066007,8192069,2,11968,64019,5,748413632,142932292,401543624,1349036883,1556822179,8192068,2,11968,64015,5,1068363968,664443848,390314063,729237731,633088293,164099,6,192,2575,3859,1303,2595,1317,3,212612,250382600,623268751,8194307,2,11968,64015,3,86949640,918831183,1463268947,1638662,2,2752,12823,3,346002116,68810711,445235301,1640710,5,2752,12804,12823,12836,12837,5,62864783,92714327,248944227,385999332,196364197,8199174,5,11968,64004,64019,64036,64037,5,267928132,390401235,90510167,98264420,466748133,8193030,7,5696,64004,128019,64023,64035,64036,64037,6,476351616,37138756,612184531,158244951,470595876,272742117,8193031,6,5696,128019,64023,64035,64036,64037,3,615812544,448445971,197572963,3072072,7,2432,16004,16015,16023,8035,16036,8037,4,432686276,122988559,56516823,154193381,8193160,7,5696,128004,128019,64023,128035,64036,128037,4,197291012,15370184,236431247,171095461,4096073,7,5696,32015,96019,64023,64035,32036,64037,5,1201212367,224545559,178449123,279422692,759356261,8193034,7,5696,64004,128019,64023,128035,64036,128037,4,699967104,975512851,372780311,95038179,8193027,4,3904,64015,128019,64035,5,1190935552,409842952,1044150095,1971083667,358881893,2048256,7,832,32015,64019,32023,48035,16036,32037,2,354621523,439140323,2048075,7,832,32015,64019,32023,48035,16036,32037,3,359070999,757792547,574498981,8192268,5,5696,64015,64019,64023,64035,3,61770831,209401751,202855716,8192077,5,5696,64015,64019,64023,64035,5,10034816,794797380,1036207887,276304292,556454885,8192270,5,11968,64004,64019,64035,64037,6,745597775,1000730451,455841879,777520803,208829412,51600037,8192271,7,5696,64015,64019,64023,64035,64036,64037,6,1047946436,2656488591,171613271,584936099,83913828,620291813,8199177,4,11968,64019,64035,64037,3,46834376,111384911,83881829,1638480,2,2752,12823,5,3126151891,1091843031,2031678115,677827684,1443881573,8199184,5,11968,64004,64019,64035,64037,6,350533967,2437960339,1057378647,1421420707,749094116,942931813,8193040,6,5696,64004,128019,64023,128035,64037,5,12186176,20421455,11164631,95347427,43617061,4096263,7,5696,32015,96019,64023,64035,32036,64037,3,625411987,247023127,25860580,8193164,7,5696,64004,128019,64023,64035,64036,64037,2,52849683,584558167,163921,7,192,1295,5139,1303,2595,1316,2597,6,833746240,309979784,353991379,224121943,397980771,229772837,4103180,3,2496,32008,32036,1,6810583,4097028,3,2496,32008,32035,5,1084502784,1854577924,304816008,159351951,153690213,8192274,4,11968,64019,64035,64037,6,95677184,240657988,201632595,227081495,165809508,483153445,8192078,5,11968,64004,64019,64036,64037,6,72484160,1534002259,106237975,560574691,117595108,187413413,164113,6,192,1295,5139,1303,3875,2597,2,209496840,286360803,2048275,6,4416,16015,32019,16023,16035,16037,4,181480580,33048419,114655332,54561253,16386323,7,37696,64004,64015,64019,64023,64036,128037,4,249095812,198316168,618756451,542393957,8193043,2,11968,64019,4,2394250372,602957896,2165428579,1996672677,8192257,5,5696,128019,64023,128035,64037,3,2062662788,134526307,510026853,8193033,5,5696,128019,64023,128035,64037,4,100865984,642629071,19927959,341239139,8193044,6,10688,64008,128019,64023,128035,64037,3,917185619,53370724,209623205,2048084,6,4416,16015,32019,16023,16035,16037,4,1004135315,131102179,187423204,26328997,8193163,5,5696,128019,64023,128035,64037,3,148531479,183346275,56006436,8,157433810677797,91975273427237,338588609008613,1559720575931603,143759515227363,517003927791063,54984739792356,6391907301605,0,15,36566568995,22508609572,28716531749,46716469519,26157363491,17996468516,31026790927,91818775075,37379584548,91588797391,131536872419,49997280229,376907125971,36761474263,28915029220,0,9,54601838627,103094796580,204886557647,76763558871,49140503523,148162245604,237380588755,14038983909,10674075095,0,14,31910035471,21595226135,19659771940,27595141157,30866235656,35624534307,14233739784,120661078543,13386461715,17940194255,18472235991,6786536659,3566822885,1183758629,0,11,3075100691,28164735012,17288552727,120237363727,70344192547,97463317455,70876767203,394971555027,29786924260,726857175,4570220837,0,12,1565388823,60848332835,7158837284,13919543333,17322979599,29263110435,28385378596,74390512591,13299114967,98058707940,144123704531,4885911012,0,11,20448321555,21451952165,30529323272,22247485731,33979814181,101460668943,92066501139,6218801701,37099987941,3930289636,19534436709,0,9,4646363159,22088040484,6277234725,36308996371,64823271715,8723382564,18194145573,21436286180,5921600983,0,18,60111331343,8745226259,18240413719,6161858595,18043043876,16026021925,53140521235,10545987863,12409266468,38672282127,149111566867,12294951887,1787118564,7491962083,20450731479,17812927972,2501171492,173205861,0,13,6264549399,556621859,17795657764,3131760904,61832311055,56095047971,9340978127,17840088023,1122718692,34122974435,3701003493,12875392485,5510453541,0,13,15196950563,868524068,64921325843,11011891492,55174214159,165806875155,8751358931,37941597155,29354312677,6117717463,27047069155,16807163365,19933972708,0,14,6774480904,5986009123,1352585253,11096899859,5506715940,23155515685,47874556424,45089944079,4837855763,4802991055,2450076644,704722148,3921409495,4898064613,0,15,39561855011,29686013989,110753112328,143868183,108787220771,36100419877,3623207895,35184788453,31843435731,21940077796,46936257765,540460503,9885399269,3955345700,2758478117,0,7,4156522767,84131021075,69133324815,42883834387,25377178853,4204562659,7980161317,0,15,37702332424,80584708111,22079213832,26097148175,6251614501,79402684936,87900393999,224683868691,36412429263,34161578963,3618530276,16678659045,8331936983,15244118244,9931942117,0,15,13685018643,3936919589,8923754767,2800890148,11673428261,29455991304,15011619791,2136941539,3917894629,2962920663,12303807715,2696373719,5138974181,15003207909,1225042212,0]
private theorem ok_22 : checkLeafNats false 21618 G_49 L_22 = true := by decide +kernel
private def L_23 : List Nat := [100000,25736,34410,35735,0,19,128001,2,11968,64011,128018,2,11968,64015,128036,2,11968,64019,201,4,68,98,99,102,236,3,98,101,102,64090,7,2432,16015,16023,8028,32035,8037,24038,139,3,96,99,102,64003,3,2496,32008,32035,48044,7,1984,32019,8028,8032,8034,16035,24038,64006,5,2496,32008,32035,32037,32038,166,3,96,101,102,128004,4,11968,64011,64037,64038,256009,6,11968,64011,64032,64034,64035,128038,250,1,92,64033,3,2496,32008,32034,142,4,96,99,101,166,242,2,68,92,203,1,99,206,3,99,101,102,25,3306844171,1817202711,1674162208,804753446,206041376,2877092134,7261622819,6629524183,249418460,998372066,14585680611,3418702566,3002483663,1061467095,2124231648,4108100579,2404783078,2662106336,3716552151,10991138275,2789709286,6459655971,432355365,2952132646,643516646,0,41,9344,3,98,101,102,7,948288,142061323,229190803,139469463,41567714,109538083,76623846,4098304,7,2432,16015,16023,8028,32035,8037,24038,4,182728715,143646607,138553111,107929446,8257,3,98,101,102,6,15548032,87838347,49425999,77723475,18313829,82571558,10497,4,68,98,99,102,5,192342283,240247831,26495008,36212835,134717542,4096066,7,2432,16015,16023,8028,32035,8037,24038,6,23174208,69293579,24904915,73111264,68878562,56057957,9346,4,68,98,99,102,5,320930315,48505551,113766551,24071456,164070050,8193155,2,11968,64019,5,45655560,68385419,4512723,48973029,75697958,8193156,2,11968,64011,5,119875915,55902675,61016215,10286178,13160163,8194309,2,11968,64011,5,153314059,3877583,58935959,5448480,38460582,4096261,3,2496,32008,32034,4,45233039,23606167,5257957,22954534,8192069,2,11968,64019,6,7136256,207516811,141198543,64315859,60222935,57777634,8192068,2,11968,64015,7,12863872,249316299,101285839,81318551,65145314,32038691,98793574,4096259,3,2496,32008,32028,7,37778184,89655563,6180435,5069472,13445539,13140517,31870502,8194307,2,11968,64015,2,23532168,1365835,1638662,2,2752,12823,5,348488,50330635,1920399,20310039,7010534,1640710,5,2752,12804,12823,12835,12838,4,567371,44696343,65852323,30571686,8199174,4,11968,64011,64037,64038,5,1187140,61314952,14689615,2472535,13137251,9222,4,68,98,101,102,7,1862848,59805203,1818135,11556380,39879458,52829093,66322342,9223,3,98,101,102,6,10684480,106486091,8401167,77979159,64247968,20283110,3072072,7,2432,16004,16015,16023,24035,8037,16038,6,13637512,17624719,109094035,56841303,92278755,8787813,9352,4,132,98,99,102,6,5257924,38282827,62471119,31083607,100710563,26290726,3276873,5,2752,12823,12828,12834,12838,1,2580448,9226,4,68,98,99,102,7,13189760,70599755,401643023,331617043,122046691,118503333,273753894,9219,3,96,101,102,7,5164864,34161683,124411607,8332828,56574496,20107554,11774757,8448,1,92,7,8061248,51783759,54114711,43769244,130581795,81425125,69496678,8267,1,92,1,7593571,8460,2,68,92,7,5327488,84243467,67300815,67535955,19507543,9974949,57924518,8192269,2,11968,64011,3,4955851,113737235,89495075,4096270,7,2432,16015,16023,8028,32035,8037,24038,5,117574283,97489487,11197399,126195811,39967718,16391177,6,11968,64011,64032,64034,64035,128038,3,44462799,3529888,8314918,1638479,2,2752,12823,1,11785312,8199183,2,11968,64011,6,99083407,224195667,26401751,35117660,69979171,23764262,9231,2,68,98,7,1253184,207729355,123939095,377442,137085027,60034853,221713766,9356,4,68,98,101,102,3,7163716,62269347,230821,4097028,3,2496,32008,32035,7,726656,6208011,50648783,31635731,73599456,65734757,161222822,16384272,6,11968,64011,64032,64034,64035,128038,5,68007563,31635475,47473303,163827235,46960998,16386321,5,37696,64011,64015,64023,64038,5,51645387,17468687,15089175,23235744,6353701,8193041,2,11968,64019,7,28812676,115181519,22556247,96327778,139999715,50042981,172939238,8449,1,98,5,37483272,95622991,124124243,4426912,248772387,9225,1,98,6,235740363,138015059,146304215,11703010,223100899,188833958,4097042,3,2496,32008,32034,5,84033423,243775123,91938967,132873891,10515877,5,52403378660579,10465974769830,107528197572835,92014322870502,37001449343398,0,8,1039036707,7256576995,1915041239,9083446755,3157820902,556029734,297052389,2030758118,0,12,202138147,5861049295,1440719846,2915890406,5645895127,9891620323,1314153958,4587734819,1530287910,727566368,2793601062,2146867558,0,12,2586771750,10465952459,3005486051,2510435555,5071005143,3797919200,8019465699,7601887011,7015020326,1078970400,2222221347,722876454,0,12,14468010723,11437871846,9068745699,1988867543,1773110752,7804143075,3978851814,1709598502,992536611,98813990,567126243,2676201702,0,9,31739939,8743408355,1162769359,9828386019,6214849766,3388212695,8472135139,3572201510,1033984163,0,19,248934432,143610144,5473509899,10353439435,5156606679,2049925856,2177582039,288023520,5513028579,396383206,15721669843,3732505824,16944334051,4995872226,908641766,97740572,4494989350,8607275171,807389542,0,14,530513958,8188858659,2245135,20593312459,12470788823,20112872163,13641732838,350331855,2141172960,1719391462,4035974615,3983967718,301889573,15989766307,0,18,765505571,816775206,3774107942,8046547659,7621702368,17751745251,11041067750,2419405775,12791452643,12617012448,9939051747,14305707238,271156695,5399963104,10072528675,9594804006,507869218,3072227750,0,12,739061795,7167353547,9940595427,3751707366,7023440847,1854383072,6461944806,9071314150,1547834848,8086214115,1495828646,2141173987,0,19,932913171,857620515,1428459558,447033875,866226895,12786504403,117080796,4535886560,1855136723,3334501335,3636216803,2089751781,2391152092,2954302944,2849535459,1977521637,4404872998,930281510,3524749670,0,11,2015055907,249815334,3536593416,6029034187,4112311247,1655915491,1190225367,3024418595,2516989987,799184934,2786998630,0,9,271671331,3215720995,3841852134,2370253798,1396123095,707331552,4373689830,2445019171,608774502,0,21,1822433315,1122342,4486152467,412483872,2264203558,10256486944,2169340619,3399029459,563290848,1478288098,52044755,7099200471,8122426339,14194615511,9236882659,7409612006,449967575,3754653148,3863660000,8016267302,10543286435,0,10,63479846,2391830819,1536704806,4428517896,4926132963,5302535119,7523132387,4921717984,3040859366,2056587622,0,17,114626598,562417952,643248422,2043793931,3720913611,6872666848,4441256678,6088713167,4205540311,1713509344,7110833123,3721044966,1257673955,3360478688,2193372643,2864699171,2969442342,0]
private theorem ok_23 : checkLeafNats false 21618 G_51 L_23 = true := by decide +kernel
private def L_24 : List Nat := [100000,0,18800,0,8,107860791455119604499689,94618214673605781419063,84141616961836273867785,91306735030740146896011,149377394891664977472665,101996660100831818345549,84583185898143595590662,96534370214648610427961,20,32001,5,2368,8008,8022,8034,8039,384018,3,32704,64008,64017,384036,3,32704,64008,64021,32073,5,256,8009,8022,8034,8039,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,2,71,99,64003,3,2496,32008,32035,384044,4,3904,192007,128009,64021,64006,3,2496,32008,32036,153638,6,832,25608,25612,12821,38422,38438,192004,5,15936,32012,32021,96022,96039,32009,6,256,16007,8009,8022,8034,8039,46476,7,34759,19401,3916,7765,11734,11556,23271,64033,3,2496,32008,32034,142,2,71,100,768114,5,31296,64012,64017,192023,192038,203,1,99,206,1,100,233,1,98,22,789618723,26853836,978874831,657719763,1268507095,2954482147,241189391,434565715,1316975203,96752423,1573127119,1634657379,673891548,1080890594,456525159,201844194,393045475,2466436903,823957667,401860903,30734759,549489127,1,12667648,39,24577152,3,3904,128009,64021,4,28139273,58556949,12933783,6644455,24578304,3,3904,128009,64017,4,12757703,47219409,109123299,5952743,24576065,3,3904,128009,64021,5,17450887,15869897,28862026,3533525,58136423,2050305,5,256,8009,8022,8034,8039,4,46512455,28577161,16244132,47646311,24576066,3,3904,128009,64017,7,59278279,127077712,127583953,25168726,6744034,25786726,98498727,2049154,5,256,8009,8022,8034,8039,5,11266247,51930697,66473186,4479203,58960935,24577155,3,32704,64008,64021,3,73781587,11236516,38225191,2049156,5,2368,8008,8022,8034,8039,3,9684807,15183651,8090791,2050309,5,2368,8008,8022,8034,8039,3,186887,11653967,9553767,4096261,3,2496,32008,32034,4,9626503,1884623,5461591,23885991,24576069,3,32704,64008,64021,7,36960778,81313360,79928337,61181078,29532066,34072742,20657191,24576068,3,32704,64008,64017,7,14225920,3079889,14329365,25699990,11469410,534756,16032294,4096259,3,2496,32008,32028,7,120882063,34401872,8199249,42531414,16370466,12733414,31765415,1638662,2,2752,12823,7,42046215,23232457,6801232,14507537,32225251,5808548,20034919,985350,4,1856,2569,2572,7719,2,7550419,15550183,73729030,6,73152,64012,256021,192036,192038,384039,7,20515015,49863376,49899217,22267350,10655074,13055654,59544295,24577031,3,3904,128009,64021,7,70335303,122882576,140117457,7771413,21071190,13792994,51182951,18432072,6,19008,32012,32017,48036,48038,96039,7,3606912,2786897,39203670,16449442,2457060,18247398,27037927,2663560,7,3264,3216,1622,3235,4836,6438,16039,3,5306887,8763875,18342503,8192073,4,1856,64007,64009,64023,4,27719,9541135,7231315,4777943,2049034,5,256,8009,8022,8034,8039,7,18276672,70239431,53725192,59146636,8499985,39964438,58535399,9831427,6,832,25608,25612,12821,38422,38438,2,997461,18339175,8448,1,92,7,40725063,22022665,21342412,41462864,17042065,19251415,7296999,8267,1,92,5,41957578,6045329,21738007,10024284,21685351,49152268,5,31296,64012,64017,192023,192038,7,42128264,40327500,26841744,4831185,19164452,1893478,34740519,49152077,5,31296,64012,64017,192023,192038,4,12451279,13787223,31560867,16359655,24576270,3,3904,128009,64017,1,13081063,1638479,2,2752,12823,7,1713095,31332552,21056844,40749904,35369873,12306646,16798183,2055183,5,2368,8008,8022,8034,8039,4,601363,13502741,1028516,11691239,19661839,7,13376,12808,25616,38423,38434,76838,38439,4,32416519,21945737,3465884,1446499,8192263,4,1856,64007,64009,64023,6,14664136,58479951,55603603,4937303,6344038,29015591,73729164,6,73152,64012,256021,192036,192038,384039,3,17981583,18208211,8435879,4097028,3,2496,32008,32035,5,30452679,9871255,8759522,9558051,32256871,2048272,6,256,16007,8009,8022,8034,8039,3,20664419,1113764,1065959,24577041,3,32704,64008,64021,5,81806791,8759689,1231458,26901283,13689383,8449,1,98,4,55030599,25990921,61628643,58703975,9225,1,98,4,23916615,42064777,37138894,2634787,4097042,3,2496,32008,32034,2,1744908,1429220,24576275,3,32704,64008,64017,2,12452807,8763367,3,260256471207,17879449696487,5472679623143,0,14,3837166031,8056992227,10896740839,3291959907,7980131,1615537255,1532380503,256103908,101165223,840464611,736012516,3210320103,253520295,3735202279,3,6363585,13627330,1627843,9,856318563,60629967,110203985,1481106531,774657127,2546238951,1979033379,429025063,1293998311,3,4660865,8663107,71343040,9,217342415,3289059795,1374089686,635748836,1933423079,1145811495,132387623,510039143,781866455,3,15278017,9643332,10391875,6,48021967,609432039,907780707,108512599,1236432679,1124202983,5,15275969,2840709,1902660,1997251,4849920,15,57483720,3297997267,1375101411,312947338,382276241,252953244,499823267,49230631,1995985831,378807377,1670644835,197071972,29267047,177252131,497392103,3,3373189,1676420,9228224,19,331558947,650883556,943391207,1126994447,6411223571,1166967318,2777858595,664232484,947389395,2177455062,1531421668,1620640871,1685714275,951289191,621053347,759530919,873830628,115194086,906406311,3,261318,2759428,27649472,12,1791406547,253600214,328315364,706466403,1699488423,6610211747,4400763815,1623385299,243800227,1081878695,2896799971,47696295,3,1231044,2000643,9406080,13,2048852451,1658749539,287146596,2433213091,51340369,1283404903,304620885,2099303767,37602658,529364327,949614759,492779748,537176487,3,14540421,1591044,6405248,14,1317020111,594424273,2552029667,4253049443,101511975,2911978447,227497319,104752599,1826866983,901589155,3096975587,1980221671,442534183,1512249831,3,4546245,1104196,9153600,19,155959335,549765576,507568598,1411510755,81465828,613597795,954413863,369976227,185291748,196719697,3236119763,1446491351,548455767,550770023,928302499,1419154855,1207097511,147175651,583420327,4,6259394,5254,1532036,907203,15,4866347464,1148801487,1864040915,6209987043,2534478311,463069795,454427299,203240231,2665640911,174777447,3152700631,1332737511,583497507,91064487,949701031,2,24581634,11613763,5,3051504099,3008864743,1100628579,2267420899,1072675047,3,51649,12422147,4461248,17,1034510799,64115158,4138271203,2536456676,2102366728,724476431,884593315,409936675,361980711,3423253455,1027371990,493999203,692438375,848918311,3003005156,561821988,1105062183,1,635844,10,3863159251,77423078,383242915,435127207,1621390287,1277310055,3193234643,1721193687,5547488487,939108839,1,7492995,17,2771812808,966287823,624656854,3271684579,1742508516,524829223,93172305,578356007,2939319267,369493073,21140580,37200999,1501287843,1056213219,1067690212,209918247,199469479,2,4671239,3291844]
private theorem ok_24 : checkLeafNats false 21618 G_53 L_24 = true := by decide +kernel
private def L_25 : List Nat := [1000000,0,59305,9477,12,149386969641057642664990,108279345995247320614191,125073590513574367016025,53866246886791962125879,1839465104784591946778,55655988176300510864641,1812022981201782598841,107189539924455142245626,61930619359249417432225,87830281228987866106909,84435756061205763384356,63994528997760706180245,20,384001,3,32704,64008,64013,384018,3,32704,64008,64017,384036,3,32704,64008,64021,384073,3,3904,128009,64013,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,2,71,99,768003,5,14144,128008,64020,192022,192038,384044,4,3904,192007,128009,64021,96006,6,1664,8008,16012,48022,24038,24040,153638,6,832,25608,25612,12821,38422,38438,153604,5,14912,12808,12821,38422,38440,384009,4,3904,192007,128009,64013,768012,6,10048,384007,320009,64021,192022,192040,250,1,92,64033,3,2496,32008,32034,142,4,71,99,103,104,203,1,99,206,3,99,103,104,233,1,98,23,757960739,815514060,8868630991,4766962131,10339275223,10096611811,2984579619,1902035495,2592367569,3032851412,12614775778,12520174566,20912825319,687252515,329696339,5147153512,8485692647,675390819,7568205223,4612548055,17731216867,1705335014,1047271912,1,186380864,40,24577152,3,3904,128009,64021,5,427420615,239049609,234505294,448435351,270219496,24578304,3,3904,128009,64017,4,89774347,210076180,396213463,451498019,24576065,3,3904,128009,64021,6,508896519,376650313,79086158,286205333,68374311,510407336,24578305,3,3904,128009,64013,6,252537351,117339337,205463181,170568658,271899223,112748520,24576066,3,3904,128009,64017,7,126956864,24608263,233933192,122159373,267379729,270373270,204873448,24577154,3,3904,128009,64013,5,339958727,271308873,248291277,355345431,242709032,24577155,3,32704,64008,64021,4,131115911,20836559,95593811,300505832,24577156,3,32704,64008,64013,5,12043143,278381643,115431247,33556055,87595688,24578309,3,32704,64008,64013,5,57583943,130220104,56981523,150896982,358295336,4096261,3,2496,32008,32034,7,167690888,151354189,164552912,178287761,89850530,45272742,1721767,24576069,3,32704,64008,64021,7,161204296,558543052,519735117,28698641,6787287,381318818,73338662,24576068,3,32704,64008,64017,7,186993095,119154312,694822800,690411665,12315989,71540823,128402406,4096259,3,2496,32008,32028,7,564464328,336786637,50848400,243351889,339204198,547007463,356722536,24578307,3,32704,64008,64017,4,122056711,9141705,32621646,239712808,1638662,2,2752,12823,7,251961479,133886409,315587597,159080465,121873877,184650198,7287075,9837574,5,14912,12808,12821,38422,38440,2,69984271,67587304,1229830,5,1088,1609,3221,4838,4840,7,7159944,77902924,105683472,165785428,56189975,105755302,159301096,24577031,3,3904,128009,64021,7,137888768,312456967,126748240,864897619,386204308,419271452,90668262,1228872,5,1088,1609,3217,4838,4840,7,113773320,175660941,30459793,154225941,24453910,276673187,88258920,1229960,5,1088,1609,3213,4838,4840,4,204456011,118592527,75421911,63314595,8192073,4,1856,64007,64009,64023,3,114552263,5252491,58754728,24577034,3,3904,128009,64013,7,264171271,257183112,812060876,586172560,642105428,29838230,17244710,9831427,6,832,25608,25612,12821,38422,38438,3,132836551,106092755,81994344,8448,1,92,7,392199239,263439561,588178193,671008149,285036439,703206946,373853160,8267,1,92,2,193273827,55703016,49152268,5,31296,64012,64017,192023,192038,7,72752640,299779272,931408,119489621,383581463,4169702,294512232,49152077,5,31296,64012,64017,192023,192038,2,375536079,16849047,24576270,3,32704,64008,64013,4,34994441,115660305,74562919,16358696,24576271,3,3904,128009,64017,4,202190664,268353295,60442275,33841960,1638480,2,2752,12823,7,43555784,598052048,619399121,37751381,65261463,50613734,83114984,24583184,3,32704,64008,64013,6,139034567,362326099,17957525,99875863,195584359,91716328,49153040,5,31296,64013,64016,192023,192038,6,89558663,5830153,27068749,166809810,48346135,92102440,8192263,4,1856,64007,64009,64023,5,580033224,54808203,336847695,283303511,217332392,6151180,6,1664,8008,16012,48022,24038,24040,2,237214739,90292519,49153028,5,14144,128008,64020,192022,192038,5,66739783,35171272,267257739,96536783,151264535,24577041,3,32704,64008,64021,5,206505223,64783435,100193101,32237780,85132707,8449,1,98,3,197342919,415240905,128200077,9225,1,98,3,51799693,78507426,131489443,4097042,3,2496,32008,32034,5,81537031,128722570,7570071,206464103,118463144,24576275,3,32704,64008,64017,2,264736327,275776073,0,0,9,1032368727,12114698903,4565627555,4601402147,179418211,9566471639,2924877283,5639222760,6445377768,4,1946689,320511490,303747459,153544576,7,4068996195,279086551,13697435107,30504801768,10209601315,4433230051,5345167848,7,75864193,84090180,24878341,98100802,251182150,984786567,108171072,5,9182704083,3559109095,1964057512,270509416,3476075991,6,132973249,76810376,46454981,51101958,155524291,164636672,3,8794662359,6619489768,16854046952,5,60346500,80896517,258686914,47849475,19547456,6,14098006615,890634856,4422952035,6569604579,2932263080,3463948515,4,64388036,176451782,61650887,227205568,18,1070911951,1729602019,2095112712,1952191015,15616275147,3314385751,36242355155,13176091606,29689615571,1337451747,11363788007,7533725027,2260075939,5773379031,1316541928,10529065191,6760298728,11242428904,3,24466761,112080132,48713285,14,4157723091,13329244631,17499431400,533492301,11644281431,6249337448,3389633367,10319414114,6615798627,11188364136,23570371491,6427423719,13467453667,5823265000,3,159206081,112355524,78288071,11,2492916195,16756961768,114549416,557933283,1237771368,1512224215,8773416419,3293791720,1531160360,6514874855,1947498984,7,1826954,6011012,91744011,59918914,177517831,90619139,269041600,12,3900289512,1562378851,5050074063,5000643543,25494160359,10978583783,210507223,2606044643,16686180515,5537626339,8662235368,653076968,5,29355781,8252866,121689031,254580547,233910720,16,97796567,1584861667,3518841431,8634430051,900391635,1483084584,439976847,4465746839,2142901205,1323209704,9455760547,9366979816,3586430247,7117821415,6019196392,8016927208,5,41883976,96006724,36717381,57531270,62609728,9,5525651919,11805069795,13145363043,263312359,4649788776,2210444759,2262960296,272390376,4419078632,3,40649025,384372038,519094275,5,8610706915,1798432552,4367788259,2222893288,3967597032,6,40628865,32926148,161989,29736322,194595335,443036995,14,17463161288,16007352787,10693317091,26076099283,13992940263,5784355752,14652990439,1444127767,1256506583,89040232,5278074339,116316328,19123050727,15628630504,3,224966278,401824771,178247232,9,10969530824,12022080099,3635160040,11321128147,8809755880,440886743,9009161704,1094932904,161032744,3,70994824,61098117,114399875,11,3973013963,16478065123,1288290792,11679838793,634557911,4175804195,709306531,11591633123,7107090663,12406131176,873720360,7,5315594,21621953,27471812,26145611,44483074,158480903,142008576]
private theorem ok_25 : checkLeafNats false 21618 G_55 L_25 = true := by decide +kernel
private def L_26 : List Nat := [1000000,0,0,91019,2,99670082655049543107812,79429140180113412086876,20,192001,5,14784,32007,32016,32020,32043,179203,6,11584,12820,38422,12835,38440,76843,1536004,7,149568,64012,102421,345622,115236,153642,345643,102406,5,6208,12812,38422,12836,38443,2304009,7,33856,320009,128016,192020,192022,960040,384042,250,1,92,384090,3,3904,128009,64017,384026,4,3904,192007,128009,64017,142,2,70,103,230444,7,3904,12809,25621,19228,57639,57640,38442,384108,3,3904,128009,64021,384012,5,10048,64009,64022,128039,64042,203,1,99,12105,7,2953,1488,1492,1315,680,682,364,139,2,70,104,768050,7,58176,192007,64012,64017,192023,192040,192043,384018,4,36672,64007,64017,64043,6438,3,448,3239,3243,384036,4,36672,64007,64021,64043,1536082,7,125376,288017,32020,192036,64042,448043,160044,25,796917766,2781704227,9212297256,12521381931,4836098449,317637012,7014191511,421663146,543134156,6782493140,6960505316,1275437548,2201588328,4100993835,1937142824,619267153,623117415,70726763,6523770147,844653860,5715789283,13424162603,1924155626,15140456683,263408299,0,38,8448,1,92,7,338291463,2169041,379299668,567456597,596605207,123753578,359765291,24578304,3,3904,128009,64017,5,258349585,248024148,395513315,396024232,126748715,24577025,3,3904,128009,64021,7,320596352,125301457,335010581,332534871,368227548,310932200,232562794,36866305,5,17344,128009,32020,192028,96042,1,99453329,8258,1,92,5,487265162,23355159,660651356,55284264,85280556,155648067,7,34368,128016,256023,1344028,384040,448042,64044,7,545463559,30304400,70118353,140528724,162235351,186462250,982909355,4916227,7,832,3209,1616,1620,28840,9642,14444,7,29693120,332158542,251962775,284242588,1024619939,829069672,514327850,147463171,7,33856,320009,128016,192020,192022,960040,384042,2,1032341,4376167,344064260,7,381888,448012,640017,768023,768040,1536043,576044,7,273070278,19806599,512610704,613619793,355113813,75422826,1102525611,12288261,5,14784,32007,32016,32020,32043,3,181988369,176107235,335015204,12290310,5,14784,32007,32016,32020,32043,6,8689557,111681879,953095975,25058088,388337514,209305324,24576262,7,25536,96007,64016,32020,96023,96040,96043,7,87787648,685736199,224779664,371517844,147430743,34945320,1197235691,16386311,6,18624,64006,32016,32020,64043,32044,4,200097350,329816199,213202792,455641387,1638472,2,2752,12823,7,95733376,21824265,24263952,257162261,27533271,194666724,11990762,98304069,7,149568,64012,102421,345622,115236,153642,345643,4,169082382,34358421,125732900,62021548,12295176,5,14784,32007,32016,32020,32043,6,120803018,62722700,11711057,131011556,74801194,151990443,98304073,7,125376,288017,32020,192036,64042,448043,160044,5,612912210,22938775,430290280,296324330,88922540,24576074,4,36672,64007,64017,64043,7,109499136,643896135,178715408,60819348,139077860,54379752,942278635,11475979,6,11584,12820,38422,12835,38440,76843,2,84467496,196264811,16385161,6,18624,64006,32016,32020,64043,32044,3,40546503,233477544,490906475,12289162,5,14784,32007,32016,32020,32043,3,916579048,213940458,424967083,11469834,6,11584,12820,38422,12835,38440,76843,3,20200725,214143831,359451563,1638668,3,2752,12807,12823,1,51050663,24577036,4,36672,64007,64021,64043,5,7602321,254682772,620104744,232087274,1155976555,24577165,4,36672,64007,64021,64043,5,102512469,35412631,319357095,93063594,36991340,24578317,4,36672,64007,64017,64043,3,5981575,108120936,179758890,49152269,7,58176,192007,64012,64017,192023,192040,192043,7,134342784,127922700,239190868,128387414,327087780,509860072,441679979,98311182,7,149568,64012,102421,345622,115236,153642,345643,5,174622866,35229795,39756202,146800299,55469804,1638670,2,2752,12823,7,541721799,74445193,207741200,283302228,254656092,101295908,47992426,770319,7,2953,1488,1492,1315,680,682,364,4,857722531,777691496,686586730,214895275,772368,7,2953,1488,1492,1315,680,682,364,6,106152526,10194019,179748008,178980138,1106071787,114104748,771089,7,2953,1488,1492,1315,680,682,364,7,113217408,1133915079,206345420,190157073,70783719,16228586,1496811435,771218,7,2953,1488,1492,1315,680,682,364,3,662512040,197709418,315335020,24576082,3,3904,128009,64017,7,114341968,1100846804,1032323413,234930454,107194152,3077866,968096683,36864081,5,17344,128009,32020,192028,96042,1,322972520,122880079,6,38592,384009,64016,64021,576036,192042,2,193707415,59718378,344064075,7,381888,448012,640017,768023,768040,1536043,576044,4,111285319,120758673,146652264,486972971,147458323,7,33856,320009,128016,192020,192022,960040,384042,1,210686695,0,0,16,7261684183,15237526184,39023497899,1247659114,3182200279,8995735016,24122058218,13833180651,36964935467,10323339491,11281938986,37531675179,900880940,2098506410,20461017771,27133496044,1,230078976,7,15505249387,2793883115,7775077868,6559136298,2752211626,13111397099,580025132,1,448587136,14,7168512487,10711548392,57348719083,806716203,7243019371,2297128277,4588201452,1031825642,5933435367,4156066346,10102495915,184351404,28427811563,2901371692,1,30295232,13,4771815911,3999396331,2853786731,2282857813,6384747863,15271745002,3766130156,5921462763,9926973992,3648129578,16667720235,16330529515,490072876,1,170820800,16,10677027223,10427720167,1846199377,3270263908,3980219495,19130365227,11119035875,444696043,4108548328,7208847912,8992922154,34867051051,3928488492,23447485099,1618733803,6666423020,1,62472640,21,3835478059,3884224918,22574727591,7343518123,3380109777,6552261091,3647934948,24470573544,48438677995,11511292715,715793494,6223197287,2205959274,3335312682,22325589291,4157912424,3993733351,14911924519,6713788970,3209681579,14751959787,0,14,6482526636,11504214507,1267344298,7596541291,2746795499,10573629667,13163104490,9528379628,7113222436,109126138411,1007561386,17724181163,937986732,86751763179,2,622356096,187644033,18,1659105749,17901859303,7960642026,33178010091,2749596459,2928587816,1180427364,2815136875,4175353173,11011851688,2111223268,2582816236,1836562728,34862299624,4258818538,5978749419,9360779818,1940126508,1,106325312,18,19842523601,13081448919,9907626603,4362674984,5648851754,3996107857,13705204823,3211564139,1699345703,4723778922,2857096663,47190517227,15983167275,2839665130,3833686568,25736329771,10224347692,11663366827,1,186051392,18,3363643816,14381208035,11904643559,264127527,405738600,7427986539,3175986517,8053450071,18873013607,2108982636,4227601831,1103193512,5593041192,7608056107,34120940011,2154175018,21379848875,7847586539,1,156672,12,7492583912,74987094507,2070500522,3116705260,1922378219,36323924520,28419242538,16271354411,5621004970,3952556716,85125446379,340998956,2,56360000,91081473,4,5311375914,20917213739,56755329771,57346860,2,428850624,757797057,19,8536355222,1788477905,46146642408,69564989931,1837974315,1769440277,20394337323,30397735,28994667819,715695445,3641058666,719349155,8433117415,42717514216,8880470506,27461401067,6860614186,22209727019,45806230251,0,12,4241859047,4959941098,73394901483,4050572075,370459754,1162884459,2695865835,36371507688,2934843944,11888257578,1108310699,51069414123,1,167817345,17,24333373859,9214906792,6777954787,16923558376,74502634,7531959378,389620820,407348323,150115434,11789980779,22765446315,10786960875,607484135,11339028776,580704746,2483862059,178277034,2,78666112,269037953]
private theorem ok_26 : checkLeafNats false 21618 G_63 L_26 = true := by decide +kernel
private def L_27 : List Nat := [1000000,0,162899,246368,2,90445809950239412503804,77440998962275127159844,19,537601,7,46272,64016,192018,153640,51242,204843,25644,1664003,7,122048,64016,192018,448035,384040,768043,192044,614404,7,65088,32016,32021,115236,38442,115243,57644,3200006,7,254144,64016,192035,832036,576039,1344043,384044,2057,4,64,547,1064,554,250,1,92,384090,3,3904,128009,64017,2688026,7,47296,512009,256017,576028,576040,192042,384044,2688014,7,18368,256009,64016,768036,384039,192040,384044,768044,7,11712,64021,64028,64034,256039,128040,128042,384108,3,3904,128009,64021,203,1,99,4169,4,64,1058,1571,554,256011,5,2112,89635,76840,12842,25644,1344050,7,103104,176017,112021,480023,480040,288043,144044,2688036,7,255168,64016,448021,192023,192040,384043,192044,6438,3,448,3239,3243,896018,6,88384,128017,64023,64040,128043,64044,6514,3,448,3228,3243,25,11387596835,1978011688,8907305003,5951496236,413398060,7218721874,368399459,2639627368,178369642,5981299819,28791297187,10845140331,1105114920,27148982059,10489923816,12557736170,46492453099,8545675500,7083247912,956803370,3261098472,1667320300,13163829931,3398367916,3035994860,0,35,8448,1,92,7,324103504,171171665,228785109,719195031,254436444,61870756,89925482,24578304,3,3904,128009,64017,7,567919120,1375094481,1080537763,862004264,262945194,359291371,302465580,24577025,3,3904,128009,64021,6,308767744,157611089,296293269,116730455,306472618,147570284,73730305,6,31808,256009,128017,192028,192034,192042,3,38514007,698901867,38761580,8258,1,92,4,293754186,137496529,13969239,377618027,147456067,7,34752,64021,256023,1088028,320034,256040,384042,7,115126992,15057361,486705682,743488919,445187560,292515115,385385324,9219,1,98,4,719600142,832868963,162159594,237616939,138243,4,64,547,1064,554,2,39090581,13309547,409860,3,448,3228,3243,7,63542656,96053322,51402641,132901973,234484516,185323882,978876971,34406661,7,46272,64016,192018,153640,51242,204843,25644,5,91672142,172036515,499019492,21482922,7979051,34408710,7,46272,64016,192018,153640,51242,204843,25644,5,156528654,12967715,90816296,175876714,318813804,81920262,7,108224,64016,192023,64034,768040,192042,576043,7,473193168,543237585,289607058,241930583,740773928,129608938,1006480427,2623751,7,3136,5136,10258,5143,12835,2602,15403,1,292825003,1638472,2,2752,12823,7,93482880,13490705,290974997,178781924,29419050,383908139,56674028,39321669,7,65088,32016,32021,115236,38442,115243,57644,2,32114069,21883172,34413576,7,46272,64016,192018,153640,51242,204843,25644,4,7268053,121933220,50810730,13833900,40960073,6,50368,64017,128018,128023,128036,192043,6,495572434,381928087,625328360,167644522,311243755,5698348,57344074,6,88384,128017,64023,64040,128043,64044,7,178468544,173743888,544966162,565455144,25244010,649545899,174720620,34407562,7,46272,64016,192018,153640,51242,204843,25644,5,203694243,182837352,93134570,691231787,190142380,106497034,7,122048,64016,192018,448035,384040,768043,192044,4,16010343,50249000,170083499,65594476,7170315,6,13952,16018,40023,8040,8042,16044,1,26426961,40960267,7,69184,16016,16021,416023,192040,32042,112044,3,249500170,102204964,72384876,172033035,7,255168,64016,448021,192023,192040,384043,192044,6,750797330,204418519,375197027,891487016,412424938,1294229355,172033164,7,255168,64016,448021,192023,192040,384043,192044,4,165219413,112833063,111426987,240978476,57346316,6,88384,128017,64023,64040,128043,64044,4,548189198,31797096,162913578,37240683,86016268,7,103104,176017,112021,480023,480040,288043,144044,7,885116560,1057200657,546268451,437081960,3464234,1296184235,384275436,1638669,2,2752,12823,7,19415936,54243921,221215058,953379298,21941226,98301355,310541356,262414,4,64,1058,1571,554,4,152922897,129166615,413855587,33853546,263311,4,64,1058,1571,554,2,35917271,369515560,263184,4,64,1058,1571,554,7,199094656,107248273,99161493,1238436247,322088296,145061291,690934380,264465,4,64,1058,1571,554,4,1377508387,1175886120,973646954,1099360939,131346,4,64,547,1064,554,3,81056394,130177365,1449060,24576079,3,3904,128009,64017,7,724086096,521042641,32347861,271517092,142479146,631542059,60690860,73728080,6,31808,256009,128017,192028,192034,192042,1,113529768,172032070,7,255168,64016,448021,192023,192040,384043,192044,7,603540496,551920081,329604754,217762148,518597800,137713898,389882539,4,54478131243,64200115439083,200298010286635,232911273884395,0,19,467076203,19871212690,14202782890,3909588140,3286967656,18794108267,14733534679,15481005544,16699577834,11897288171,4934620652,27120703275,19149879523,1897982506,6223997484,59361962,9945082539,8339454636,1025784620,1,100824064,11,1410651052,3790562794,47464183275,3071539436,34413935144,20523117098,28382341675,2258389548,612903595,10998274796,3647630124,1,456692672,14,2228503596,828982378,5424080213,7811155428,604588259,27746588908,2510080554,8524962347,3072272940,18919217835,1748138668,17848425195,19628886764,11309361964,2,54499584,159102209,15,6373675627,13537165995,219354218,2071942485,1732593004,3642193367,9872774634,3047036395,5222749995,8925173992,1284475180,15059995176,37134891563,11194718955,1176447788,1,113844352,18,13212783211,2716492460,11271414883,17180615851,2717361512,1797576044,11548493283,3378222564,8119739882,43982452203,4335085036,30023649451,10748672300,29187467816,21576501802,60388928043,32058112683,4561595052,1,325657280,17,3213669419,7489561770,479348053,13012387176,88831459,3339548138,3496380651,29038082284,7617026344,14494165291,13877500458,14202874412,1638927018,13612092075,4886350508,33814055660,9936214828,1,788283393,15,19347796899,1379767445,1898546519,4636968300,12916676055,12507923948,30871636196,6939797739,8825116970,1733216748,22143523371,9649408556,7262374571,14367103724,6268656428,1,314294208,17,5100217000,5216306517,16969188712,3584587115,6094300524,9681892843,2875132131,3736578284,7218575656,888719658,1377724906,3358644778,6169008683,17960897068,5398530731,33029667564,6343523116,1,45764800,14,18167411307,13621424811,4206400619,37784986792,81036121559,29774894568,70097626604,35546183467,23541123624,11296819754,18831952428,8695650987,12346596076,17469254444,1,497257920,20,307921575,2297250472,27956105899,946045996,1187173483,4243494229,2434082135,14227277159,1042306412,2534700520,3969497315,4575316267,8095709671,9837124076,5419313706,10509466156,8675404459,3431865067,33524861676,4029111084,1,162703105,13,306328940,4854879715,403768810,7181530603,16599755243,5921143276,54841440808,25284143658,45598521899,5275507244,78707243755,39890647788,6384143148,2,41501696,118588865,13,637588139,2572153963,5019751914,16988821736,11893700843,1611852012,14541081128,9843800618,22996498987,6300813868,29105986283,16572627692,4340087596,1,338471680,14,10014827432,696022060,10268398699,1923130709,1729062252,5416732970,9247963626,14835501608,28440554027,17443932716,214489772,28031634155,40224373484,7469456172,2,120636224,25806785,13,11024901480,10371786091,774276586,8382363115,993220844,7782398506,1801210411,19387308588,1571285674,9930431147,15687760619,42010196716,5431622444,2,40905856,119316993,16,976663210,1702536298,42823488675,43685414059,16921335267,9727591914,10612009131,1124735208,27080935660,13977774632,16912149034,34860587564,9605651115,21327751852,33136286444,13982508,2,132828800,688759617]
private theorem ok_27 : checkLeafNats false 21618 G_64 L_27 = true := by decide +kernel
private def L_28 : List Nat := [1000000,0,217592,14394,12,137655009034105627526335,1808042920810792662626,46683317087419429272772,149366298941959575192896,149360486170070492208290,17119464672296187141788,61881752842415223391311,91665615931476260258866,109375262874494147020076,149372744134810957815076,80902894166615681615303,66754973702357289846069,24,48036,4,4224,8007,8021,8041,25638,3,1216,12839,12841,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,2,70,104,384044,4,9792,64007,64021,128043,179203,6,8128,12820,38422,12835,38440,76841,384073,3,3904,128009,64013,174,1,103,48018,4,4224,8007,8017,8041,203,1,99,142,2,70,103,206,1,100,384012,7,12352,12821,51222,38436,64039,51242,76843,48001,4,4224,8007,8013,8041,768004,7,67008,32012,51221,172822,57636,172841,76842,384009,4,9792,64007,64013,128043,250,1,92,10246,5,448,1292,3862,1316,3881,384050,7,24768,96007,32012,32017,96023,96040,96041,1920016,7,226368,448007,128017,64020,384023,64041,192042,384033,7,24768,96007,32013,32016,96023,96040,96041,25697,3,1216,12834,12841,233,1,98,21,3204968463,8313205127,4837425547,3057881492,2057732520,649445846,52281827,29426148,1423430371,747475684,10959848207,2981409749,3393332188,24227308515,1225716711,97973227,3851228265,6757255401,3005335786,2422372841,1298328105,2,15754432,79639681,42,24576064,3,3904,128009,64017,7,133581568,10248781,508323345,498898391,18135843,437826728,507059689,24577025,3,3904,128009,64013,7,139603456,1751949963,620862796,23129300,360500700,89198504,28807019,3072066,4,4224,8007,8017,8041,7,135358144,170371974,123380167,70043601,18154580,214562024,353306793,3072067,4,4224,8007,8021,8041,7,148874432,120603597,310762319,3514196,100544407,127665640,6748778,24577028,6,24768,32016,32021,96023,96036,96041,7,82056262,100122375,648077,15408276,33285782,262513513,68204650,24576069,6,24768,32017,32020,96023,96036,96041,7,30947776,5829254,107479693,17767764,102770071,140047785,9803498,24577030,3,3904,128009,64021,7,198863936,19627404,710578131,393995028,137471191,161955432,36966699,3073159,4,4224,8007,8021,8041,5,83733639,142448723,42025559,97856489,58199338,12289032,4,11072,64009,32013,96041,1,142749863,24576073,3,3904,128009,64021,5,62749516,251533909,155587991,154835306,64573483,3073034,4,4224,8007,8021,8041,3,51149451,104860372,60286440,1638475,2,2752,12823,7,87019648,91900038,23541447,102416908,24486677,141871337,24316714,24577036,7,24768,96007,32013,32016,96023,96040,96041,3,102693909,9660836,15775463,1638477,3,1216,12828,12841,1,27769167,8462,1,92,7,43251520,465404553,68435276,267719509,519907607,40592746,417459947,8271,1,92,3,41772625,82880087,176371049,1638672,3,1216,12828,12841,7,44143488,133133321,91567692,101653777,144167767,609419753,149903338,3072273,4,4224,8007,8013,8041,4,106744774,61951121,149382372,75546601,24578320,6,24768,32017,32020,96023,96036,96041,4,146055381,100253475,81840551,66569704,180224262,7,34752,256007,64021,256023,1344028,576034,384042,5,297124615,376435151,169766039,703204649,118962410,180224082,7,34752,256007,64021,256023,1344028,576034,384042,2,63058639,69134056,8457,1,98,6,94901975,199021154,726061987,50445672,287300970,164858219,24578313,3,3904,128009,64013,3,64249879,3605737,167380010,24576275,3,3904,128009,64013,2,582542287,113919895,10516,1,99,1,344106979,24577152,3,3904,128009,64013,5,109241037,406829975,280582947,295533416,334066794,3074311,4,4224,8007,8017,8041,7,13900608,277431239,248445643,67154835,197845399,279982761,23978602,24576259,7,24768,96007,32013,32016,96023,96040,96041,6,274540107,21049487,1827476,85220823,214132712,152782441,3074307,4,4224,8007,8013,8041,5,100434438,207129171,59814358,90729385,84950378,1638660,2,2752,12823,7,64624640,133162887,209745037,14172437,27566358,1362346,142817707,24576277,3,3904,128009,64017,5,28348173,210767254,511943267,364116008,301341098,11469826,6,8128,12820,38422,12835,38440,76841,5,54773895,117823567,245202455,109361576,123838249,1639435,3,1216,12834,12841,5,4942662,51206155,26683028,62384547,144698345,24578318,3,3904,128009,64017,4,616684102,56184519,454728911,418821801,3079179,4,4224,8007,8013,8041,4,57195532,64534997,130309911,33095978,3073154,4,4224,8007,8013,8041,4,167909127,109701515,35071572,87200362,40962308,6,63424,64020,256023,128036,64041,64042,2,10345315,3117736,24577166,3,3904,128009,64021,5,193577930,201901013,119335319,99264170,126138923,24576263,7,24768,96007,32012,32017,96023,96040,96041,7,38336320,71299335,120890833,87417493,505246998,37696296,501978089,9238,2,70,103,1,48386282,656407,5,448,1292,3862,1316,3881,5,1598983,21131987,68611349,78385896,59503082,12289157,4,11072,64009,32013,96041,3,205760907,25554580,10950376,0,0,11,946164515,314069967,5641459031,12046337379,22183626212,7191954922,8073488615,2343467242,8085506601,5591702058,1638660715,5,598459202,410635203,5331268,274538437,158373952,6,304211025,8089634263,3300808163,4108252644,3129882858,4711828010,6,999776450,169809796,332622981,94302534,208219968,625920065,3,2978584023,12142458339,981711082,6,330486595,136900743,327550533,39179334,106354496,241186689,3,3702080983,3505862116,1402370282,5,57546114,32544515,35882119,137321222,57471240,9,3734561873,5181776995,9317217751,11475998179,7555922148,9295423721,12324420137,2268965418,2056612459,3,800294786,79625540,223585089,7,15130829544,7126283236,2184651751,5609100771,4070967530,8810715689,1352141354,7,89016393,17156291,52931719,365861701,390946186,44355595,69646664,12,990393128,5452026787,29674505191,140715368,8043451875,30999931107,937613540,15228725482,10723871016,302721512,3723344490,16291215979,4,45527305,394055178,112450504,105542657,14,26333561256,70640682,997872739,12452058583,3217892835,18851440100,1060042979,14863952100,3935828202,8787544299,2223946024,6314735915,322382378,8829770347,7,111641602,357526723,29640388,17621189,53220806,109380234,6209160,13,9056682447,6117466979,7234876367,5685740519,14453753315,917153252,10524821731,11720644842,2147543336,1161488681,4602710570,4246948458,2076699243,6,39470025,9067267,84734021,415739402,96677888,239879048,10,237375947,2256212451,1878184682,1265595735,3300652503,9418872292,288508138,8157358634,2763393642,9056856683,8,68591881,21900804,127053445,42538246,243872394,147391104,81702280,123598785,8,3479077347,908583715,6936232936,4798703063,4398773731,11530921444,13125257450,451922603,6,129233287,791198597,138763398,572655882,157582080,27565249,3,616981975,2034804963,5222611498,7,53593987,16125255,205671685,176116358,331990346,34466048,47256456,13,9809248680,38257103,1840427496,668820199,4608373711,1859150823,456438760,3260290340,1901778215,3011114468,6362433770,3706661162,5342235177,6,20166599,7419716,694723525,605904842,48419200,228935873,9,22369361,452269143,1416705123,3182577111,6577411561,34506986,1138051307,2634717738,1788263018,5,18430082,312135045,85496326,43709323,49646336,15,14239502760,679518819,12287918692,977482347,737981329,12889215907,15451091944,2568688996,1955841508,19031922155,2056587491,3957627179,5810006569,6167161386,5581089515,5,269236937,167464650,224839936,18014280,143795265]
private theorem ok_28 : checkLeafNats false 21618 G_62 L_28 = true := by decide +kernel
private def L_29 : List Nat := [1000000,0,373102,0,3,50310619299920707824973,80026370886188681481283,78181768536214388685890,20,128036,2,11968,64019,640038,6,30272,64012,192019,128022,128041,64042,768073,5,10688,256009,64016,192035,192043,512003,6,32064,128022,64035,128041,64042,128043,384108,3,3904,128009,64021,1536001,7,148672,128016,128022,192035,128041,64042,512043,203,1,99,206,1,100,384090,3,3904,128009,64017,142,3,100,103,107,174,1,103,139,3,99,103,107,128018,2,11968,64015,11532,7,3849,3914,1941,3926,1892,1895,7659,384044,5,3904,128009,64021,192039,192043,1152009,7,16832,448009,64016,192022,192039,192040,576043,3840050,7,316224,832012,64021,384023,384040,576042,1728043,1920033,7,168768,224016,128021,192023,192040,288042,864043,250,1,92,10246,5,448,1292,3862,1316,3881,24,3351707684,2636361769,3386077226,4986830891,5213672042,2306667305,10675008298,2421343274,4663493731,9000494180,9435583595,19081196772,8372217193,15079257508,7510590890,12684625323,21671585251,10405402409,15777917155,6540921124,4235831594,7880784425,2047294057,11641285291,1,164372288,40,24576064,3,3904,128009,64017,7,176227584,91524172,86078928,252220823,1049383272,1099571177,521815851,49153025,5,10688,256009,64016,192035,192043,7,185074176,201407049,792365836,1084603797,25984663,1048487972,3107197611,40961026,6,30272,64012,192019,128022,128041,64042,7,4264320,9625676,49260437,147598039,262703460,34089065,16041322,24577027,3,3904,128009,64021,7,159314112,401882508,674507029,535172118,302019625,193387370,1153376171,32769028,6,32064,128022,64035,128041,64042,128043,6,103129033,247350990,95454167,197517928,187459626,702153259,8453,1,92,7,817325705,169621580,306951573,235880471,88808804,142089961,377995691,8193030,2,11968,64019,4,88486217,274717219,61191656,245663659,122881031,7,168768,224016,128021,192023,192040,288042,864043,1,4687116,8192072,2,11968,64019,7,176147840,25032400,433125270,237083619,416859881,279849450,63667179,98305156,7,148672,128016,128022,192035,128041,64042,512043,3,119204553,204910474,73007595,1638473,2,2752,12823,7,3523968,257310729,57261137,719102165,264552855,947834340,2038581099,1638474,4,2752,12823,12836,12843,5,156211215,515827812,285869543,483610026,784159851,73728071,7,117312,128012,128021,192023,192028,192040,576043,1,77749589,8192068,2,11968,64015,7,131790464,37278348,81725201,440066262,19722276,659976361,104268842,8194306,2,11968,64015,5,24818198,50040868,76647271,70133098,113468139,245760258,7,316224,832012,64021,384023,384040,576042,1728043,6,91770764,525590160,461740753,202219286,453450089,14535146,1638667,2,2752,12823,7,583805321,565546832,569548433,20657494,139533161,119824554,495906539,1640715,4,2752,12823,12836,12843,1,191245799,24577035,6,24768,32016,32021,96023,96036,96041,7,49826896,18412049,143734550,78872099,297316196,91818601,156000747,49159179,7,66624,32012,128021,96022,288036,96041,384043,3,128312723,160790057,524133163,24576259,5,3904,128009,64021,192028,192043,3,186781220,125704489,636762795,33036,6,73,206,151,99,168,107,1,657934691,245760077,7,272832,64012,256017,1344023,192036,576041,384042,3,234607697,411190122,497547563,12288078,4,11072,64009,32017,96041,7,1040330441,210388944,332366229,47499478,451783908,499061353,1352690155,49153166,6,47168,256009,64016,192035,384041,192043,2,28370583,288537323,24576076,3,3904,128009,64021,4,400120969,131875415,14284835,22156331,122880264,7,168768,224016,128021,192023,192040,288042,864043,2,215420772,266171499,245760271,7,272832,64012,256017,1344023,192036,576041,384042,7,2555968,175487564,141381205,166170582,277199652,624751657,864325227,24577157,3,3904,128009,64021,2,344666702,389355287,98306312,7,148672,128016,128022,192035,128041,64042,512043,1,260635671,49152272,5,10688,256009,64016,192035,192043,5,87885393,15462615,273301283,31865642,529458347,24576273,3,3904,128009,64017,2,384179684,837064299,24578309,3,3904,128009,64017,5,993865,523670545,356566231,995632675,500554212,49154316,5,10688,256009,64016,192035,192043,2,88780425,107616931,98304274,7,148672,128016,128022,192035,128041,64042,512043,2,2725777,202725355,33811,6,73,206,151,99,168,107,4,104615113,32646545,427227811,433015912,49153152,5,10688,256009,64016,192035,192043,4,237124745,570132375,1447720163,838395947,8193154,2,11968,64019,4,558349139,51409703,44359786,503920107,49153034,6,47168,256009,64016,192035,384041,192043,3,75389322,124273621,92109355,24576083,5,3904,128009,64021,192028,192043,6,267325580,43919761,15605335,316518761,184647722,659313323,2,211796204185899,2270733449899,0,14,19545420388,82063977,2348077867,10102367146,8873895255,4067988842,21150168491,9998775767,5054056675,66448001252,28488399144,3251694058,2888194601,28852951723,0,11,13790618667,84980817,9302197348,8417207659,9664718251,21311247831,48183786,9598589547,3892624042,32250743467,70378236651,2,213841537,631685120,16,9854689879,4542722859,3154043799,10244060138,28853454035,34716570858,4754199787,17403532759,14095291875,16639928547,4445882663,6781209065,1270299242,59202644587,1906580138,19064277675,1,396690817,11,8068538979,1500615780,13998687339,128087511,28654016739,54962354411,4348557604,3923880234,667540138,2837932715,22645693163,2,54813185,62025408,19,8037311082,12557124241,2571113233,8668394539,1069319249,3424973911,586933354,21060334820,33873069476,63449765291,43891156451,4038231530,699992298,17914845476,13840767273,17038465322,3710310887,56600824427,19347335851,1,48892482,21,4302635051,37747675947,7083586537,93445878995,159662613732,83175343338,45398201707,1074615722,135177266603,1131890135,20333528547,14657788131,92840397092,46849902887,64435505450,94271088939,8921692649,17417865706,115345549931,9791777450,75133651627,2,160270145,245768704,15,1622405719,16179085931,14175011735,14491632548,11844969515,11009058026,9203127658,11764065751,60892755427,26154915307,121654761699,14164252968,12359662057,4036098601,6129515115,0,16,4950356553,39525306980,3648508523,6851023659,11155149719,9625252907,3630658659,4928038229,5205574999,7654163818,6840813015,34009605611,8300026152,24597203243,1034295914,3548363435,1,141133696,19,88142423,5350302762,33145943,5071451236,8913859689,8374957163,762885351,11578242282,3804910955,5012825514,18788120035,914999076,143565342947,41904789799,40667285803,3057646058,1949170217,4205263403,2135116458,0,19,854725207,2978783843,2123944746,13159072555,6417245135,42210026707,7460865258,8218944873,458356074,6364165483,7423092139,7938635223,12406491363,10188835108,13396150567,1246046506,8342030635,1200699881,20972792427,1,27139201,14,18648154697,23416078947,8785318698,557638634,5022803044,13508195435,3425596887,11873200363,6745946404,29260212519,8347744554,7709358379,1587784298,14068820651,1,304315457,5,1881142059,5423143139,6328212138,3805866667,37917100779,0,20,8951669546,18386604843,10179982291,5316822115,825541739,40860947667,3823502569,10635269354,5351212388,29994112420,37675136427,20613977571,20293212455,17840576810,8849803753,6867794410,42393295403,39396260459,1258846890,9994341035,1,109907585,12,580498218,11267818707,1926427882,16929674601,1134204267,6491940331,1908906474,4948769385,24875584107,3543272106,22801975979,38654405355,1,82606848,18,7797867089,4987867818,9298424615,14923432747,1332003921,5613438055,1557288040,9716860011,1779496356,8230110635,3824436711,2699925731,46179293412,45302769899,30413932839,2716338474,9005717993,7619869291,2,127984256,92764610]
private theorem ok_29 : checkLeafNats false 21618 G_65 L_29 = true := by decide +kernel
private def L_30 : List Nat := [1000000,0,130617,0,8,80535191861378969150891,102747509060611699158412,93561047765657336767562,53034476251651063727187,44851327490991191137619,99737550601852818291863,61847257832713820783632,93987101763871629642939,20,25638,7,1472,2567,2572,2581,5142,2602,7724,1920003,7,120384,192007,128013,128020,384022,192042,576044,384036,4,36672,64007,64021,64044,384090,3,3904,128009,64017,384108,3,3904,128009,64021,384073,3,3904,128009,64013,139,2,70,104,142,3,70,71,107,384001,4,36672,64007,64013,64044,384044,4,3904,192007,128009,64021,102406,6,6208,12806,12812,38422,12843,38444,384009,4,3904,192007,128009,64013,384018,4,36672,64007,64017,64044,1920050,7,153408,832007,64012,128017,576023,192042,256044,384026,4,3904,192007,128009,64017,192114,6,15168,16017,64023,16042,16043,32044,6435,3,448,3240,3244,248,2,66,92,233,1,98,768033,7,58176,192007,64013,64016,192023,192040,192044,22,257736711,822460458,330481799,6480068778,904634828,6756266453,10458714595,723641194,2110211153,3302484,8407774312,12948767852,589047146,6176687468,82056618,219428268,3393181484,13451151532,143956522,2499607084,6180780716,2615192299,2,46823808,162169089,30,24577024,3,3904,128009,64013,7,119272960,324040194,476647047,300700620,15700885,293949590,692880172,24577025,3,3904,128009,64021,7,181813824,664299650,153162311,167844689,200296212,85750954,304868332,24576066,3,3904,128009,64017,7,183614848,107272322,263388497,144140052,9791895,144105384,567481772,24576067,4,36672,64007,64021,64044,7,81562304,101508226,62701447,101738640,20792021,44151978,41832748,24576068,4,36672,64007,64017,64044,7,115680896,444848642,358720519,10900304,82802645,150877226,1034051692,122880261,7,153408,832007,64012,128017,576023,192042,256044,7,54620288,782849538,356504457,112289420,194150289,645182550,374719464,1638662,2,2752,12823,7,79086528,2136386,445013382,19148679,211050573,64572437,210290536,1638471,2,2752,12823,7,98250688,197280194,74600582,101477831,107385937,143016277,366877100,8456,1,92,7,11508480,260766210,575109769,628969873,232389653,615346530,680790764,24576073,4,30784,128009,64017,192044,7,22722240,340675010,122528839,87674896,141050772,175900566,213031400,9226,1,98,2,268419917,21468584,12288267,6,15168,16017,64023,16042,16043,32044,7,28075968,566777730,136757062,400202951,280364369,268696917,2277756460,24578316,3,3904,128009,64013,5,306406274,343859079,492527305,106864013,213725352,24576269,3,3904,128009,64013,4,158838662,49312785,186129239,389683436,49152259,7,58176,192007,64013,64016,192023,192040,192044,7,7114752,649070594,27594951,32705617,44042898,99197482,572732012,24578307,4,36672,64007,64013,64044,7,48710720,623288134,466398407,89682257,150345301,20603234,145109866,147456270,7,154944,256013,256016,768023,192035,192042,384044,3,54861255,7466517,63172076,24576271,4,3904,192007,128009,64013,2,44710989,78890339,24577154,3,3904,128009,64013,6,252361730,125907655,363864969,125010509,29441042,226375447,8460,1,98,1,33946893,8449,2,66,92,5,80964546,615077062,726699207,560175511,501928236,8266,2,66,92,3,70777095,111417813,184006103,24578305,4,3904,192002,128009,64017,4,36987220,65551203,10009192,32957036,24576272,4,3904,192002,128009,64017,4,22048262,113056327,10202573,4789347,122880273,7,120384,192007,128013,128020,384022,192042,576044,1,127474275,6554642,6,6208,12806,12812,38422,12843,38444,4,142015106,172515910,736455,97462354,24577160,3,3904,128009,64021,4,66521794,124175495,55689481,446577045,24576076,3,3904,128009,64021,6,328401666,44071110,81271111,137615177,343794634,112823383,9224,1,107,1,35469382,9235,2,70,107,1,10612075,0,0,18,2456281132,49680502956,996168145,11946410452,11613536748,4443714344,1373848362,27169873,5268743252,16954119276,9077536044,1907242346,8793769450,9541274155,20364724780,8985258,1264368299,30839233324,2,96026050,688864577,7,7475872151,5871280620,4130247767,2369836140,5792265687,20652168684,60430531372,4,24290690,130210755,249831748,478306049,9,18722156716,2943250839,3274904021,68785865196,1153180524,4666450988,841283051,42539690,41849346860,5,84204101,3806406,426959296,55216708,224883265,8,10067923435,2531234412,1441248597,6683723115,5440050647,9869527596,3567770284,5365279468,3,42804483,9794372,232254721,23,2121035794,397033512,39674130578,12320952483,14493298856,20764701155,32839639634,19231052387,7629521682,1446380323,525931341,796345172,5536863084,13917754450,6911382632,1744630956,5322089748,9862948136,37130495276,15293207971,1565485224,2972400170,32733485612,0,18,21133537324,54185046188,11859263894,18940055979,5625885136,1507688917,7988204010,1188131861,3411919894,275067947,13709370476,9171551532,1122837846,4648220008,962659734,7255156140,67786070572,52483025708,2,107615431,92038275,20,39081603466,7828009356,1671950741,5508637079,1165324716,21112570316,4784136661,11035648491,14482100716,12795069001,17706070627,21594301091,5387002536,15349695146,1429242668,237327211,1416770859,2172020067,16754936363,41483401964,1,106498368,19,3193708937,5226717581,20844396942,2253250978,3731661219,13978362280,4031451606,5336322536,441872874,9132138987,1074688492,2368512620,5494407971,6342202219,6151042408,6640448995,817374699,9527798316,1067059948,2,301945664,142795268,17,1044627626,11822940332,17418207660,28394435020,487801297,2133127659,61277065708,27695162156,972010346,3264799784,653255765,8302253143,12555514988,508691733,19341936107,9781462508,22007249708,2,81452482,87831107,21,574587278,482570645,5502357911,1004425640,2984591786,10231599531,4393820620,777544149,19948425707,10280841708,10081698455,347611944,1422414634,1407550252,3368952919,2512090475,2697397612,6880826859,1115835052,8640248556,222436140,3,22584903,40186944,61823684,13,5468074391,583315880,6228050346,3336950187,12689826280,3610010090,7954691436,5311313367,18426226147,15442978284,9610517036,3741985452,81060567852,3,208544771,184601344,69523716,3,142758572,3088696428,766994659,2,2722178,256465731,17,11874886038,8232010152,14009487787,1632747984,319050197,17673314774,5895311850,790778709,29592818540,1486332949,2840618006,3425571884,175244648,10454496684,2209917164,19093441068,2343140140,3,73199491,25739716,24035073,7,1454944426,17231978987,10144940524,3555607639,449918293,3892819435,12258859756,3,10156162,34579712,77647364,21,11809640611,1046606221,22043214243,3334898088,16695341517,4756333027,669917769,929411665,975090258,20846850647,2542273123,1675199309,11438834540,10851103651,2912715816,3211330706,13727626391,14062947,487351715,8312673704,14103640620,3,27518082,143600709,14172484]
private theorem ok_30 : checkLeafNats false 21618 G_67 L_30 = true := by decide +kernel
private def L_31 : List Nat := [1000000,0,178075,30919,9,114562475551459161195766,74117211090104914854971,27814607824410661082201,60137285028939067182654,50802896252306269965547,83697573926868046394692,71318082738779570252995,149368520996411867823429,74710864391773527950360,22,48036,4,4224,8007,8021,8041,16038,7,704,1607,1612,1621,3222,4841,1642,480003,7,23616,48007,32013,32020,96022,144041,48042,384073,3,3904,128009,64013,384108,3,3904,128009,64021,48001,4,4224,8007,8013,8041,203,1,99,206,2,70,107,384090,3,3904,128009,64017,384009,4,9792,64007,64013,128044,384026,4,9792,64007,64017,128044,10246,6,448,1286,1292,3862,3881,1323,142,3,70,71,107,32139,7,7110,6023,2445,84,5142,3690,4973,48018,4,4224,8007,8017,8041,384044,4,9792,64007,64021,128044,48016,5,4224,24002,8007,8017,8041,48004,5,4224,24006,8007,8021,8041,1920050,7,141888,832007,64012,128017,576023,256041,192042,238,1,107,384033,7,24768,96007,32013,32016,96023,96040,96041,384012,7,2496,96002,96006,32012,32021,96022,96044,22,673865770,6390997162,4008649094,1987404167,18226913679,1125552553,3753030058,2333401543,5305725418,187843051,1562084075,311165905,4641223659,184734801,443507799,2288600170,269350125,188581226,1835124183,6455196266,2056325739,3415292525,1,79648640,39,24576064,3,3904,128009,64017,7,48257984,469814274,266114250,231889804,243932369,1167039273,897621997,24577025,3,3904,128009,64013,7,129440832,953764738,599422535,274830220,175415060,391595542,805239337,24577026,3,3904,128009,64021,7,122986048,679572866,222697927,297251025,201840341,164589654,681814569,1025027,7,704,1607,1612,1621,3222,4841,1642,6,402702790,79025671,54045711,584146387,249291927,141863465,30721028,7,23616,48007,32013,32020,96022,144041,48042,6,74242306,72763846,75357127,414301259,83854743,228660717,9830661,7,1856,16009,12812,6417,28823,9642,28845,7,10321600,402336642,1877925834,351592397,81932948,156922775,97372713,3073030,4,4224,8007,8021,8041,4,293113734,518332427,37763789,209046701,24577031,7,24768,96007,32013,32016,96023,96040,96041,1,57511637,3072072,4,4224,8007,8021,8041,7,138557824,76354125,41788112,14248150,116480553,88439210,26640043,3073156,4,4224,8007,8013,8041,4,172338822,112496459,69495636,246884073,3072068,4,4224,8007,8017,8041,7,119359808,16881670,86294535,32756364,53958229,240074152,287487849,24576265,6,27456,32017,128023,64041,32042,32043,7,258371458,201637383,159460881,225960597,214197463,162706088,436512425,3074307,4,4224,8007,8017,8041,3,153632967,47835147,278523923,983298,6,448,3842,1289,1292,3863,3885,5,35427270,486377415,46601487,309041815,517411625,147456266,7,137664,256013,256016,768023,192035,384041,192042,1,87044295,983115,6,448,3842,1289,1292,3863,3885,1,380177935,1638476,2,2752,12823,7,68413504,26626306,118621127,46161548,95245589,243840169,157749101,1638669,2,2752,12823,7,61390848,385323270,52328967,90242957,47649360,90938539,41911020,1640717,3,2752,12806,12823,1,43339927,49152270,7,4288,80009,64013,96016,144023,48042,144045,3,302995846,101407693,31159054,12288079,4,11072,64009,32017,96041,7,33253376,132185282,42066951,128050573,47675984,108286742,210655337,10512,1,99,2,70655779,184046509,49153169,7,4288,80009,64013,96016,144023,48042,144045,4,121545926,78601293,566582615,196673133,24576274,3,3904,128009,64013,4,231281158,127114765,262133335,73985837,3073155,4,4224,8007,8021,8041,3,69935495,90405135,62560083,3073043,4,4224,8007,8013,8041,3,120455306,104242764,20246037,24576078,3,3904,128009,64021,4,417903234,244914118,124642965,188749079,24577157,3,3904,128009,64021,3,367791829,22052119,371013997,147457036,7,137664,256013,256016,768023,192035,384041,192042,6,14615686,23779719,127942419,14549270,21096681,964970,3074312,4,4224,8007,8013,8041,5,38879559,423208271,123476371,85537623,90690025,24576264,7,24768,96007,32013,32016,96023,96040,96041,5,193132098,74993606,15267975,89345483,79862224,49153035,7,4288,80009,64013,96016,144023,48042,144045,5,347107270,470904654,89263447,272969187,252663981,3079180,4,4224,8007,8013,8041,4,230753606,123965127,121459603,174575703,12289037,4,11072,64009,32021,96041,7,16420352,86144322,40179911,37613069,8546708,67644374,292492009,24578309,3,3904,128009,64017,6,989837510,372644759,107318883,642199017,77239018,777095787,24576276,3,3904,128009,64017,3,559285766,780224199,1175889803,3079181,5,4224,24006,8007,8021,8041,5,24662470,103126863,62459668,21180631,43799725,24576085,6,27456,32017,128023,64041,32042,32043,6,357617030,156561,79651796,198073239,122673065,69785066,122880259,7,141888,832007,64012,128017,576023,256041,192042,7,46135168,203130754,1184329,109319884,136893908,199109718,403512553,0,0,11,3387937197,1915249130,14221173455,6730584877,20632986605,251978794,6423360855,2333992407,23520660077,14019787499,159517421,4,11358145,215026818,226939072,310676931,4,24393695661,31154193879,7742309866,11507533291,4,258164162,4144192,71161411,626908996,7,20698612119,26995835299,12010464727,12786316771,2744940013,6950161005,4528093933,4,252957185,148963395,315911428,116958981,3,16365621655,5804573101,801445355,5,141038465,79299394,386115648,28063235,665408197,17,13583413649,112617865623,5385716131,1313792426,67444183467,11430998445,13003690659,1935680291,6065542253,50838836695,21708817898,18433947115,51497903597,8993269996,775674541,32940616429,651504493,4,169705158,5021634,318801543,242436741,13,2577211562,6030684619,20973191635,8699642345,1946169834,14376469195,22727578323,9200124650,926168297,9325712618,2012653034,2499528173,163023466,3,100392070,71339267,356936005,8,8256938403,1568621004,10303668691,12259656659,16069035501,11437881571,2721667755,2453117613,3,28835846,152308100,510099141,14,8877572494,11138253219,19847496107,3305763306,7515386797,2662065130,1974010925,7102346711,3073304035,2032637418,7363581419,8558753261,998169197,16529758957,4,75249992,192271170,78801792,53975943,20,1320390679,1647772049,11646587287,6300922275,16701374893,6595953105,3538604503,6402068973,3651224273,28128191213,22680654637,6615421866,8399696941,7060186199,9857226071,4707001815,11104893155,14332365035,19709573741,3548531435,3,27012616,6598401,275605891,11,5236867498,15986266541,8550945235,5943202282,408552493,4289090925,192849367,5195564515,1637131754,5437875693,1298582122,5,50080840,47897666,369878528,63304643,78108869,9,21927596439,47932748203,36613124525,2397422058,3039397335,15837140459,3929740781,4499417325,9209825901,6,80554945,388576576,294073859,43229639,130579012,397311365,3,6553884141,2627598573,12205734509,7,188502470,27806529,107195968,172363459,160016263,158564292,333879045,11,14231470506,5034140075,12603814317,12104720843,6767157715,22307955177,2400989674,13304533715,2867225322,1207805418,4238203498,5,20598920,29667074,157016003,77912708,282792325,11,599576746,3581985194,16910250411,22306599341,387207627,3870704727,576922733,295630314,2020173291,1420977645,13317479149,3,20547266,17207040,125131267,20,23696482697,3129729425,4999926164,20948185495,36295340459,16587702701,4493058647,3183055467,8517403245,9673437867,688476845,5336413027,744043811,3036898647,6137382251,9130181997,14790186455,6281942507,18882348525,9458572077,0]
private theorem ok_31 : checkLeafNats false 21618 G_69 L_31 = true := by decide +kernel
private def L_32 : List Nat := [1000000,0,108924,24501,7,82789878335124737385478,149377676059853229509759,40839361577048810372433,72767953869496760341831,65257768993570315879489,48451755042496040977629,74103348822268195062903,23,48036,4,4224,8007,8021,8041,112038,7,6656,16007,8012,8021,8022,16042,24045,134403,7,7488,19207,12813,12820,9622,19242,28845,384073,3,3904,128009,64013,384108,3,3904,128009,64021,48001,4,4224,8007,8013,8041,203,1,99,206,2,70,107,384090,3,3904,128009,64017,384076,4,3904,192006,128009,64021,384009,4,9792,64007,64013,128044,384026,4,9792,64007,64017,128044,345606,7,20928,12812,22417,96022,9642,48043,96045,142,3,70,71,107,139,2,70,104,48018,4,4224,8007,8017,8041,25648,3,2752,12807,12823,384044,4,9792,64007,64021,128044,512004,5,49472,192006,64007,64021,64045,1920050,7,141888,832007,64012,128017,576023,256041,192042,384033,7,24768,96007,32013,32016,96023,96040,96041,378362,7,19977,23116,33105,89879,39394,29994,89900,174,2,71,107,21,341508138,583118893,12698677418,9627341195,5607387533,4800168340,451355085,1338966480,5056430568,60031786,9111303147,382927953,2215281770,56517741,1359009133,3248133546,4289620522,10216143466,2047560429,7059180333,2248162157,2,41910656,14908545,37,24576064,3,3904,128009,64017,7,770548162,564870860,386379796,405543383,632527400,59001450,560320173,24577025,3,3904,128009,64013,7,404760258,815854412,1020596109,1689966159,222766480,428043500,366526701,24577026,3,3904,128009,64021,7,949756738,683280845,1025791889,841825045,599879272,90200876,658326957,7169027,7,6656,16007,8012,8021,8022,16042,24045,6,171701127,41304844,76764885,239374743,134290796,323587373,8602628,7,7488,19207,12813,12820,9622,19242,28845,6,148028487,222091277,120442388,266422295,17584488,68217836,24207621,7,19977,23116,33105,89879,39394,29994,89900,7,1022677314,47902470,259625100,380058004,390088087,85270505,1094381867,3073030,4,4224,8007,8021,8041,4,222798150,549770059,3203917,61253076,24577031,7,24768,96007,32013,32016,96023,96040,96041,5,17429703,120604044,94528149,130025132,184078509,3072072,4,4224,8007,8021,8041,7,744589890,204556812,215075408,293125844,131774115,218292138,304400877,3073156,4,4224,8007,8013,8041,4,47343627,42650511,60590676,29148439,3072068,4,4224,8007,8017,8041,7,498015239,41836749,603434132,645369109,38623337,3989482,311333421,122880073,7,141888,832007,64012,128017,576023,256041,192042,3,168567575,114085482,133497005,24576266,6,27456,32017,128023,64041,32042,32043,7,515787138,316279110,261505223,221982796,40521677,102212821,894984617,1638471,3,2752,12807,12823,1,31395627,3074307,4,4224,8007,8017,8041,6,52803650,512801670,192462407,101753357,51749456,102621101,327938,3,192,2583,2604,6,421981895,157097355,464086991,362824279,258565225,160736429,147456267,7,137664,256013,256016,768023,192035,384041,192042,2,173686535,327684653,327756,3,192,2583,2604,2,57676759,88942893,1638477,2,2752,12823,7,319353090,400554701,505154449,441515413,133729128,21080106,97659245,1638670,2,2752,12823,7,244797890,292841158,64761165,211209108,178462101,239002728,119619053,1640718,3,2752,12806,12823,1,3036301,8463,1,98,3,139111821,191686414,264911724,24578319,3,3904,128009,64013,5,13188418,120794758,159218317,508833175,314739308,8464,1,99,1,44847971,12288081,4,11072,64009,32017,96041,7,5785216,287512770,116489488,222801300,307148841,92629418,93674795,9362,1,98,1,60138775,24576275,3,3904,128009,64013,2,71050630,71824717,9228,1,98,5,3863561,399760142,207315671,201562979,28652,24576079,3,3904,128009,64021,6,187632642,438045638,105318222,224536917,555822167,404653804,24577157,3,3904,128009,64021,2,155663445,65720236,24578309,3,3904,128009,64017,6,1047138758,16103758,604761047,482249955,225838955,43596781,24576276,3,3904,128009,64017,6,232689222,600517639,710014091,158436886,15325288,94193066,24576264,7,24768,96007,32013,32016,96023,96040,96041,7,30268160,207743682,202798407,78573837,141422548,62817708,71989101,122880259,7,141888,832007,64012,128017,576023,256041,192042,7,45597824,467498882,247657868,89857361,357365096,106011369,140971114,3072277,4,4224,8007,8013,8041,5,118402823,151452364,16113514,189263403,11223852,4916238,6,5696,6409,6416,19223,19243,19245,7,244612493,210901969,103784533,204113687,39656298,60047083,205230124,12289046,4,11072,64009,32013,96041,5,19303111,7190480,63985621,68757356,29236717,0,0,15,1427632527,3633254804,2589098,218616269,576999892,2167165777,2342483245,2102121834,4179154411,9048806892,9714272491,3716544748,15755947,2381540012,1784269547,3,269478913,88185538,1253447747,5,31049766359,8625858019,1524651498,13342053867,505940653,4,35176068,83129989,334048128,204472898,7,17071038871,5663756707,27650781677,9144509911,5912872419,1798847212,14076889965,5,215948612,56714112,77496449,60865538,183040323,4,125653399,1751601578,6045069805,1002384045,4,86786884,77377797,337131905,777829059,18,17816740241,13465940394,15029867095,7076405867,20123222819,289715050,8137827179,1268487083,14477812823,36409431511,44973041123,23647225323,26420356588,15849715947,758765805,670726701,17559309036,2693344045,2,183259268,67704194,15,537100458,24616083915,18282082767,5773156842,27205112301,7596843728,10815378131,6509687511,11366875885,15810225133,201860138,172365288,14686074349,3796769389,4820875949,1,116371396,14,4658700715,9562018221,14464541132,1949397457,10654167788,272622677,3625800813,7906370859,8261756204,9556457699,2946734700,32033450,3271932587,4410849964,2,216175237,340452288,13,1025188266,6566621611,6884602285,10694959595,3241927149,630359139,4296619437,6933239255,16014317027,2420385258,4312659435,12131195693,5716618093,6,14208709,32896582,96226944,288305601,62590210,8260227,17,1137967255,670925226,2841997739,22010511823,1276887853,14448509783,526644177,5598893165,1036567831,3911861591,607606248,16499172843,3938121196,5029759203,6676138731,5712026349,3320867629,4,23824518,467857216,312430273,69384387,16,1757970602,17236394,3337490892,21295569,10688782827,3483886061,272434026,2624754602,138007594,1519563885,164201773,3653547491,9984370155,3039053293,2021067436,10012982061,4,121818628,114924357,266287937,11998595,10,28517437847,39057047979,15123268012,7773807082,763220461,6713045997,5850334679,7141746155,2105539245,19918068589,5,103539524,20343429,39211520,258406081,69377090,1,1057045357,5,7421508,167788037,143595136,543648449,656200835,16,996606357,13769703851,11370885549,9098760651,622449107,2016215511,23374434792,17649844717,270090956,1078342507,1134588949,932467755,2309633453,14741580333,680143533,2662677357,3,57146884,3144000,130992451,6,2683072682,1530368464,26400874989,3371250775,2276619754,3145251693,4,46054532,40649600,344744641,57906818,19,66855083,4978860433,15183987115,10280272300,6911935052,4012200529,26194141783,5483369066,14100034156,4350743651,10388895083,3959407980,1806337495,1618621923,977487339,3690579436,28475914988,28056492781,1933220652,1,19626438]
private theorem ok_32 : checkLeafNats false 21618 G_70 L_32 = true := by decide +kernel
private def L_33 : List Nat := [1000000,0,132911,0,8,104573390039500341292264,62719815624757218254145,123609172605435570603333,109582753123836366996759,1791986325320385039545,90219584681384509228187,42264372555297240800376,120213626484783353275647,22,384001,3,32704,64008,64013,768003,5,14144,128008,64020,192022,192038,128038,4,2496,32008,32037,32039,768033,6,46272,192008,64013,64016,192023,192040,142,2,70,103,384009,4,15552,64007,64013,128041,201,2,66,99,640108,6,11328,128014,64021,128023,128036,128041,192090,6,3264,16017,16020,48023,48036,48041,139,2,70,104,2688105,7,18624,128013,320016,960023,576035,384040,576041,203,1,99,206,1,100,384018,3,32704,64008,64017,768050,6,46272,192008,64012,64017,192023,192040,102406,5,832,38404,12812,38422,12836,2688122,7,18624,320012,128017,960023,576035,384040,576041,384044,4,15552,64007,64021,128041,384036,3,32704,64008,64021,768012,7,13632,192002,192006,64012,64021,192022,192041,174,1,103,64065,5,2368,16004,16013,16023,16036,22,605978665,10800001191,2019676328,6675243431,1507013032,10404803044,16566178279,12007035432,2225742631,2059395944,6204707689,9370948579,7896835044,1912157287,369701993,9240020196,901191062,10434958823,7316874729,9963465001,1923381673,2518264425,2,921088,42353665,38,172032256,7,18624,320012,128017,960023,576035,384040,576041,7,111433792,190276620,188538004,802205335,646475492,16343656,180647081,40961025,6,11328,128014,64021,128023,128036,128041,7,1086812674,598788616,668389388,355760336,460222484,241408870,204016808,9218,2,66,99,7,158837824,457552130,45071302,733054152,128768844,155226129,18712297,12288259,6,3264,16017,16020,48023,48036,48041,5,131311558,451931147,139690383,321651030,169326883,24583172,3,32704,64008,64013,6,398417158,69546572,256954703,372875859,126198359,161349801,49152261,5,31296,64012,64017,192023,192038,7,23889664,190697666,304252678,282307528,217875852,117354896,120418470,24577158,3,32704,64008,64021,2,79848135,154419347,49153031,5,14144,128008,64020,192022,192038,5,617642827,46930964,262553047,22679907,175410089,49152264,6,46272,192008,64013,64016,192023,192040,7,23040192,6659394,207560582,312179336,49471117,1927505,16743383,49153033,6,31296,192004,64016,64021,192023,192036,7,9483328,80602306,254541446,71458888,36019469,8354453,31404071,6554634,5,832,38404,12812,38422,12836,4,57946630,314733327,22405395,114527465,24577035,3,32704,64008,64021,6,38029318,307367563,50503437,159927060,72943587,46068457,49153036,6,46272,192008,64013,64016,192023,192040,6,90308294,125898700,98941971,132985429,100656612,332702441,24577159,3,32704,64008,64013,4,276309707,200068431,42468884,152684055,40960077,6,11328,128014,64021,128023,128036,128041,5,1125561542,374671507,189368789,299873751,594319337,24576071,3,32704,64008,64017,7,34698694,373243016,609169040,545859601,58002772,48716710,116978791,10509,2,66,99,3,234086157,252894871,134969193,172032269,7,18624,128013,320016,960023,576035,384040,576041,5,114232070,188725325,382134670,562998423,625765801,49152262,6,46272,192008,64012,64017,192023,192040,7,22470144,454067848,72547213,43626193,172098468,29362472,250121641,24578310,3,32704,64008,64017,6,83231942,14906892,295972179,132247765,58140631,177604452,1638468,2,2752,12823,7,16450114,243484870,119859144,50528908,82547797,241514519,87052709,1638665,2,2752,12823,7,72104832,139744774,109834439,15840072,84524493,13372497,33884260,8462,2,66,99,1,231613702,24576266,3,32704,64008,64017,4,243190406,431401291,296274639,89115991,204879,3,192,1623,1641,4,173368326,14027847,97784584,5575699,205057,3,192,1623,1641,3,358233032,308127503,157898903,24576080,4,32704,192006,64008,64021,4,61720012,234427983,9690643,124453015,49152081,6,31296,192006,64017,64020,192023,192037,7,550592,24877058,17160333,245395856,87467415,44595619,74537252,24576072,3,32704,64008,64021,7,79019584,97701506,74227720,221143309,135223189,66539671,108284136,12288082,6,3264,16017,16020,48023,48036,48041,7,17483648,1207126786,61560968,224720588,396492241,371287398,163250856,49152083,5,31296,64012,64017,192023,192038,5,185476614,395296335,76450833,26524116,201665815,49153028,5,31296,64013,64016,192023,192038,7,14156992,120624774,333768648,131133069,158752084,350274263,118010790,8193030,4,2496,32008,32037,32039,5,185062018,17925766,45856203,462559571,249290711,40961152,6,11328,128014,64021,128023,128036,128041,3,257432341,299712087,272641641,9362,2,66,99,5,247789638,178313933,284185943,41776099,291392105,1638484,3,2752,12806,12823,2,87983443,127057257,9237,1,103,1,75340905,4097044,5,2368,16004,16013,16023,16036,4,120850837,1653655,43596136,260040169,0,0,11,8897098147,6298059176,5644669353,26356957903,11386151913,10106828247,1807263203,23940683236,14227970276,19192424681,12507937065,4,35242434,103288963,352944832,316511489,9,1500869009,4425609623,19422429603,889128023,30684075479,41358067171,5013841380,8228750825,45260593385,3,170887236,460444165,147566278,9,8009716841,32936400343,43617318371,3732280804,17322223081,12734028003,41758787817,4792187177,14597020265,2,69590787,281288896,1,12261327255,3,340743044,218805893,426479552,20,30666305699,268652945,8557367703,1970827684,21684285865,813679313,358949667,1198945111,27863618467,18351629284,1963525137,2215228502,4299314275,11612443753,1739519273,29836502487,29397984739,54346053097,8034920680,22372756073,0,17,30938890639,3615994257,4772262307,24017736105,873460179,26085044939,154411752,2910384983,4550333335,80782291,10000733415,9957307863,16449009123,30059095529,31663167721,2722203945,5231782505,4,18897347,189976704,31919622,27705345,13,10049126807,8343585235,9460589284,41385690067,13598479332,16981349353,2358064233,21673252,974533929,3918124515,15150532073,16486336739,1412147817,4,283541700,339965317,10026822,1683021697,16,870023209,7874609449,2890011019,8969605539,8202723881,4034528035,626807657,4094014435,5991519273,933786711,4645811427,161396068,14093952483,7863916004,26500540713,8446781865,4,11130050,96805829,135842112,213173574,13,2216952215,7761293731,9915048361,13020561871,10999399119,3646653137,18324415209,5084398435,2339177431,4835309028,12823930345,12798970083,9675143785,2,13370823,650311425,14,15360917923,11850248617,8363774435,6316614371,4277502947,3237061719,2244363369,3914454487,16733570531,14945723876,15143347689,15000594665,129308969,8450431593,2,10809797,191252800,12,27049886103,24566964643,2539139492,8704684457,5029720931,16879486423,26669241827,810735076,54286312937,48271018217,1973909801,35113265769,3,68788035,87337541,184891008,3,12168245673,6001558999,334182633,4,42879875,258083013,392310528,387062657,10,7994196387,21888917929,24892715475,139232169,24252515799,32436499940,53092812265,30427212009,175335721,25895033449,1,225727616,9,5906186959,6045631575,2623702227,15802607075,1549522404,7756437737,5550864676,17752107305,4801563241,3,43239744,24868102,92042049,19,3775684644,2870722601,1476235427,2396450985,17758491043,7127003683,257729316,1335415651,10035032937,7372297303,1505518691,4098311268,4200359017,5810070999,15695844836,17203983849,5520005416,10076440873,3139574313,3,14005637,30363008,97727686]
private theorem ok_33 : checkLeafNats false 21618 G_58 L_33 = true := by decide +kernel
private def L_34 : List Nat := [1000000,0,467537,25502,8,64383842186637713974407,149357643401920551408656,75973815771773678339081,67883161523659959985431,73990286379042267546682,87554804198960759483480,77815643904592800457750,77429307962589352307723,19,1024001,7,86208,128004,192006,64016,128022,192035,320036,384018,3,32704,64008,64017,384036,3,32704,64008,64021,768073,6,10688,192006,256009,64016,192035,192036,384090,3,3904,128009,64017,384108,3,3904,128009,64021,139,3,94,99,100,64003,3,2496,32008,32035,384044,5,3904,128009,64021,192030,192036,134,2,68,94,192038,5,2496,96008,32012,32021,96035,384004,4,32704,192006,64008,64021,16009,4,256,8009,8022,8036,384012,6,3904,192006,128009,64021,192030,192036,4090,5,265,3210,268,2019,2020,142,1,94,384082,4,3904,192004,128009,64017,203,1,99,384076,4,3904,192006,128009,64021,24,13523415075,7320318238,32317731,5284360484,1163235718,474636689,19827057054,28090675619,2722488913,1542361699,14685426447,5125006116,11443815441,4412896286,45114811428,11557184593,5422277718,14331769955,54165628004,6972118430,9043224484,10077235427,24522131684,885397796,1,132660160,42,24577152,3,3904,128009,64021,2,423930761,232932117,24578304,3,3904,128009,64017,5,64149574,47283727,222987217,148703447,1213831843,24576065,3,3904,128009,64021,5,363663430,189239369,169428170,192026007,20677540,49154305,6,10688,192006,256009,64016,192035,192036,6,892908998,760878281,33775377,20517854,767549795,1469604772,24576066,3,3904,128009,64017,7,1527371716,982982598,1132734217,382369809,1545807774,399437603,2783115236,49153154,6,10688,192006,256009,64016,192035,192036,5,550613318,1307187081,94886743,85989027,873323236,24577155,3,32704,64008,64021,4,355623494,271439183,320895699,100453911,65538308,7,86208,128004,192006,64016,128022,192035,320036,1,134685079,24576260,5,32704,64008,64021,192035,192036,3,83662470,179031075,37812964,24576068,3,32704,64008,64021,7,131199232,355671684,103565257,41030412,84697424,504902371,335604964,24576069,3,32704,64008,64017,7,163249344,195051076,76238732,68658133,347826582,579520227,535981988,123139,5,128,328,652,995,996,6,109406854,53676172,271798927,261685331,337267742,314484900,24578307,3,32704,64008,64017,6,374617028,13347718,119000520,5130835,619428451,297289380,1638662,2,2752,12823,7,31159680,32781444,21422086,91693385,27082257,61967203,186284964,24583174,4,32704,192006,64008,64021,5,431722374,99783439,61811025,57830423,277849252,24577030,4,3904,192004,128009,64021,7,64310985,702831824,749999761,114181717,32756638,130857251,338416676,24577031,3,3904,128009,64021,7,174889664,287341572,539738246,83537868,142768789,79447390,850443876,24576072,4,3904,192004,128009,64017,7,33685248,288758980,413738249,72041356,62571088,96876835,319363044,24576073,4,10688,256009,64012,192036,5,178603972,4308486,652559119,353482771,12294935,49153034,6,10688,192006,256009,64016,192035,192036,7,186343040,649456196,319708236,59359953,688020054,204285987,324582692,12289027,5,2496,96008,32012,32021,96035,5,258462150,710353491,210664087,141876963,182017700,254208,5,265,3210,268,2019,2020,4,682798479,128861207,143347939,349831716,254027,5,265,3210,268,2019,2020,6,196884998,481193929,742161550,258694551,167189795,153933540,8192268,6,4032,32004,32012,32023,64035,32036,5,179449924,488058694,89700175,348564435,154976663,8192077,6,4032,32004,32012,32023,64035,32036,5,79580804,93408518,85431496,140047119,449838115,65536270,7,86208,128004,192006,64016,128022,192035,320036,2,184679567,102308051,1031177,4,256,8009,8022,8036,1,126955526,1638479,2,2752,12823,7,21486592,40639300,309668806,24812940,204272789,277587486,605407588,65543183,7,86208,128004,192006,64016,128022,192035,320036,5,26945996,9875087,34502611,64375447,278909347,49153039,7,31296,192004,64016,64021,192023,384035,192036,7,19473856,558162950,3079817,142324044,77382288,64509854,202988772,24576263,4,10688,256009,64012,192036,4,47329414,66665999,87879827,93569572,24576080,5,3904,128009,64021,192030,192036,3,54034261,189742622,451346084,4097029,3,2496,32008,32035,4,522407366,25231761,531174051,556414564,24576078,4,32704,192006,64008,64021,4,7569228,26517519,54475870,63455972,49153165,7,31296,192004,64016,64021,192023,384035,192036,3,128906502,13714211,145667428,985361,5,1856,7686,2569,2572,7716,3,95341065,122333022,107792868,983313,4,1856,2569,2572,7716,1,15520198,24577041,3,32704,64008,64021,5,556012102,163700374,108910814,843460899,626450596,12809,1,100,2,67261836,6395279,12810,2,70,100,2,71193292,72786835,8338,1,100,1,112687689,12303,1,100,3,105178054,41361558,33020131,0,0,11,19779207587,54515106212,12689568394,28855596003,41274364900,17643787491,38264186084,17090586019,1787135460,5593692387,43161159972,1,140223489,4,13939548771,15363949667,16774518231,17677788643,5,22389506,310355267,66848132,216483584,497449985,10,27184877860,39042113939,1136271779,1938330148,8448181220,47816934628,3755525591,6922987747,43943360740,21624002852,3,91809860,483900288,241506817,4,10843669091,22841156836,12577682903,2158205156,2,434029376,2403969,18,42090037641,16547713425,3283890590,10690752931,51092160932,853885539,13080048419,43464803286,36058227684,135836753,8694187095,32914306147,6003795044,4936435159,5565650404,3413862307,42909898980,16770152740,4,507737795,98030981,145920192,21117633,14,33078817167,3233841566,9343369635,24696304164,6464553559,13283758691,8469963427,52191843556,2215671139,6537622934,4056348119,3412309475,60251429092,9166080292,3,92788931,31196868,500744704,14,992731535,1096221073,15845446051,10479391140,17017639511,74955072099,858030860,22646916003,1311917139,64479929572,2283242967,24836224483,23162242532,72972359908,1,481954624,14,5283365265,17707757987,6981185956,7214281289,184291940,4545839779,2348049316,780469329,1692951639,1009046627,19322971619,11282380260,9298602212,3318303012,3,138479555,32472836,49903105,20,63281516943,17495634334,4485640803,4852499107,22705988367,12524516118,6563480356,23281677263,204247655379,5817725911,13123658724,17111032931,82204828883,2194400470,2846254302,11431769316,1814042014,13135456164,3485206755,34246121700,1,291348035,11,5951643940,18934387087,24352285091,11081970275,753300452,258716771,3362899172,298059223,17145169379,6063515875,37368629476,3,131626371,28221638,134065920,12,33763385743,420454819,15868334691,4684104355,17089774543,56606884836,58080466148,9578751396,14887114199,2736416676,60302477540,17168247076,4,85256066,51780359,432186624,33183105,7,81146978723,36292800932,41830523491,830551012,29600295139,82408499428,6816987428,0,11,3551048081,21500236190,32111653283,16993759652,15038243415,12707443663,69308806116,3694711907,51881473252,11730290147,50248296676,2,481841600,37781249,13,32038035748,13584470408,24812646799,53514961315,16923763108,3536429604,13763326563,525603491,3936547791,23240164324,5380670551,46433106148,4759120164,2,8057410,404911424,19,3710017558,4256141603,4034892068,6311788940,10674323857,14794879382,6453236131,33255469604,6197178966,4070134563,15925330724,3119260694,1115640868,6432822371,2263909476,4296942934,5599700382,8586364835,52779944164,2,42480771,503025344]
private theorem ok_34 : checkLeafNats false 21618 G_48 L_34 = true := by decide +kernel
private def L_35 : List Nat := [1000000,27437,434025,23059,9,36464853136994197060732,1810347531982511834220,1774482998906807850223,1829846486594589334626,79397272910320508427388,1809380726058791291945,106184397341372392066205,1806289360271621510173,93284356547776149382198,19,25601,4,2752,12823,12825,12828,128018,2,11968,64015,128036,2,11968,64019,178,2,71,91,32073,3,64,16014,16018,384108,3,3904,128009,64021,384090,3,3904,128009,64017,139,1,89,131,3,89,91,92,384044,4,3904,192007,128009,64021,32009,4,64,16007,16014,16018,166,1,90,384006,5,3904,128009,64017,192026,192028,32065,5,64,16014,16018,16027,16028,3982,5,265,3210,268,2009,2012,133,1,92,256104,5,21952,64007,128009,64023,64024,242,1,91,384082,5,3904,128009,64017,192027,192028,18,1336496153,4984480201,5202014670,9577640407,12068753881,6957191644,25552888407,24789717593,14648836700,11828998940,441861073,14672495705,58805482652,4841530713,22050137436,7444350425,28963477084,16101205788,4,17353984,7249153,215117250,124479555,44,24577152,3,3904,128009,64021,4,503098951,784092297,420512469,374590487,24578304,3,3904,128009,64017,4,410728201,595172497,26218706,249072795,24576065,3,3904,128009,64021,6,522115719,137862729,586233930,6192021,690278039,1148775708,2050305,3,64,16014,16018,7,1041664,681338951,869931721,334964050,778216663,452582105,672056860,24576066,3,3904,128009,64017,7,91797312,582189447,355414799,768262226,805261911,506404440,1552090332,2049154,3,64,16014,16018,6,387393287,896800137,974350418,1191625751,689103321,1557148892,2048259,3,64,16014,16018,4,120912140,161930195,162767767,19765338,8193156,2,11968,64019,5,245759943,30591436,83302479,114746131,238012887,1639557,4,2752,12823,12825,12828,4,165403847,6616847,136557655,71422556,1640710,4,2752,12823,12825,12828,4,19500499,163134807,135356889,340157404,3277062,6,1856,12807,38423,12824,25625,25628,6,37797769,217316626,313884887,61734745,32308251,259933468,8192070,2,11968,64019,7,39694656,373467655,157586380,432699790,1598707026,494638360,756339996,8192069,2,11968,64015,7,126289024,140073031,108462289,336457810,240009559,305550040,455226012,8452,2,71,91,4,135101455,5858137,5359642,50452380,8194308,2,11968,64015,7,605720391,253501330,39806103,335486808,8722969,431965275,930176220,1638663,2,2752,12823,7,386262791,220058697,61079822,972487250,141801368,21473049,629546780,12290311,5,22592,64009,32017,96023,96028,5,194660236,88326547,1047833,123428698,250517212,990215,4,1856,2569,2572,7708,6,24332999,30403721,160886930,695962263,487758041,540629212,24577031,5,3904,128009,64021,192027,192028,6,33885703,241263310,5887189,165920407,159652953,54269084,8192264,4,1856,64007,64009,64023,6,706238159,200322451,1219246231,554379929,50654362,457705948,24577032,3,3904,128009,64021,7,135885312,459263943,43513425,501361298,77104920,416128475,332548124,24576073,5,3904,128009,64017,192027,192028,7,40728768,62209799,1417809,613068754,189165143,78352024,549260252,2049161,5,64,16014,16018,16027,16028,3,198409495,206751833,254240476,24577162,5,3904,128009,64021,192027,192028,1,41862666,6144075,6,2368,48007,80009,16017,48023,48028,3,127811663,74279313,238979804,8192076,4,1856,64007,64009,64023,5,128067207,60432585,61237269,91952279,170749660,2049035,3,64,16014,16018,7,207394048,13126215,101928908,615837007,199474517,132135383,206892380,2055180,4,64,16007,16014,16018,2,46391431,1221002,9220,1,90,6,58311623,138927123,10840341,177801175,60116249,325787420,24577165,4,3904,192007,128009,64021,2,78467351,223985628,1638478,2,2752,12823,7,45794560,332200647,210793161,77241100,130227733,70906775,354456603,1645582,4,2752,12823,12825,12828,3,3311943,32509578,323725148,990223,4,1856,2569,2572,7705,2,265345815,254310553,12815,2,71,91,4,119374220,62737811,45560725,194951703,12803,1,92,6,181869836,185798159,572355219,251186199,2434714,1553052,8192143,4,1856,64007,64009,64023,6,260201543,582247177,502837330,402881815,709589849,1002174364,9360,1,92,2,16563852,48594771,24577039,4,3904,128009,64017,192024,3,255002249,53546709,24056668,8458,1,91,7,1502144,67417737,291857932,1051525975,143361626,252905051,724031068,24578314,5,3904,128009,64017,192027,192028,3,103579273,11774549,187346073,2048273,4,64,16007,16014,16018,2,41644487,21044821,2050322,4,64,16007,16014,16018,2,96543001,11058460,9221,3,89,91,92,5,66244679,56808010,17155276,28836757,32289241,8719,1,91,4,389894793,23840849,203491995,596608604,0,0,7,5987095324,29985555420,22284952663,33330648153,7837763031,19666740700,35791189596,3,18730244,204372482,368192579,5,16834503257,3236779356,43621705305,87029679708,22038636316,4,586217733,37295681,111854850,186174339,10,30963536471,4668363353,8624632473,6308746012,27499123932,6376863065,7006664028,10559051353,4208244314,27791910492,4,561631685,31291072,241189377,377228546,5,9219961625,8858305625,9907946844,51364484700,37067462428,2,169953473,140886978,8,2272428617,1502503511,24909960153,16360555737,3741218012,6789293529,4107982428,18229147420,4,141101125,425432769,324472578,262903299,13,1386209745,6859227607,8498622940,13588345431,2804654873,1544938268,3053327441,37017793753,2095134041,21608891863,10543961561,253458010,25197578012,3,7894212,361276418,1182979,17,25358000591,42479292887,25993359945,90392801879,88557130329,14933365401,80017261212,4386530060,632939477,12927775955,2335511765,15062005081,1762973018,21892007260,68435158492,21794461273,34566186588,2,414254853,2085894,9,8920650327,10678031001,28524614300,3617788697,4493521692,7887361113,12220310876,4245108183,811464281,4,146874311,57541440,129543041,41611074,10,53407425111,47892464217,928404252,18153198543,18845361305,6619239772,37765080537,30343411164,38315288153,42816751196,4,193317893,3666884,425343937,401764418,12,3711058391,4391981529,15578087900,4620706389,6179996247,4350349913,4669678545,2860049497,1329997020,9741542748,16561645020,4706760281,3,3759236,5239302,38416963,15,64519508441,24467136988,18538922583,33443353177,32572515292,660354129,1465349210,25188910233,28111160540,19190298071,59326236121,67062183388,276080217,44661216860,15071745820,3,46946500,23551680,737125186,6,17551376969,19359707735,26204037721,7014708313,6996215257,7017686617,4,65776005,101571520,148161025,188661059,13,839176652,493179660,3014271761,6706479897,38229582809,34215359452,374187225,28305544412,10968085977,30471828956,34196686428,11955844764,41846908700,3,65735493,1249092,580802562,11,2684920268,10460955087,1579844057,9504805839,13242348508,10397586521,39783331036,34791454172,6582044249,24128652892,13992249116,5,69207301,1863240,21918144,17064577,5155650,16,665444377,11725468105,6716621273,4035228124,22143087177,12510036554,3642884693,1071489820,24282211292,16686494809,56323699932,549090649,9453643225,10634745308,957183578,4758447708,3,15716038,158882881,13860035]
private theorem ok_35 : checkLeafNats false 21618 G_6 L_35 = true := by decide +kernel

private lemma prove_subtree (z0 z1 z2 z3 z4 z5 : ℚ) (Efn : Nat → Nat → ℚ)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hz3 : 0 ≤ z3) (hz4 : 0 ≤ z4) (hz5 : 0 ≤ z5)
    (hz6 : 0 ≤ 1 - z0 - z1 - z2 - z3 - z4 - z5)
    (hE_nn : ∀ i j, 0 ≤ Efn i j)
    (heV_hi : ((edgesOf false).map (fun e => Efn e.1 e.2.1)).sum ≤ 11335 / 100000)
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
  have hG0 : G_0.getD 0 zeroV7 = ⟨1000, 0, 0, 0, 0, 0, 0⟩ := rfl
  exact split_step ⟨-500, 0, 1000, 1000, 0, 0, 1000⟩ G_0 z0 z1 z2 z3 z4 z5 hG0 hG
    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_1 hG0 hG L_0 ok_0)
    (fun _ hG0 hG => split_step ⟨500, -1000, 0, -1000, -1000, 0, 0⟩ G_2 z0 z1 z2 z3 z4 z5 hG0 hG
      (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_3 hG0 hG L_1 ok_1)
      (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 1000, 0, 0, 0⟩ G_4 z0 z1 z2 z3 z4 z5 hG0 hG
        (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, -1000, -1000, 0⟩ G_5 z0 z1 z2 z3 z4 z5 hG0 hG
          (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_7 hG0 hG L_2 ok_2)
          (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 1000, 0, 0⟩ G_8 z0 z1 z2 z3 z4 z5 hG0 hG
            (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_9 hG0 hG L_3 ok_3)
            (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 0, 1000, 0, 1000⟩ G_10 z0 z1 z2 z3 z4 z5 hG0 hG
              (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_11 hG0 hG L_4 ok_4)
              (fun _ hG0 hG => split_step ⟨-500, 1000, 1000, 0, 0, 0, 1000⟩ G_12 z0 z1 z2 z3 z4 z5 hG0 hG
                (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_13 hG0 hG L_5 ok_5)
                (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, -1000⟩ G_14 z0 z1 z2 z3 z4 z5 hG0 hG
                  (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_15 hG0 hG L_6 ok_6)
                  (fun _ hG0 hG => split_step ⟨500, 0, -1000, -1000, 0, -1000, 0⟩ G_16 z0 z1 z2 z3 z4 z5 hG0 hG
                    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_17 hG0 hG L_7 ok_7)
                    (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, 0, -1000, -1000⟩ G_18 z0 z1 z2 z3 z4 z5 hG0 hG
                      (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, -1000⟩ G_19 z0 z1 z2 z3 z4 z5 hG0 hG
                        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_21 hG0 hG L_8 ok_8)
                        (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, 0⟩ G_22 z0 z1 z2 z3 z4 z5 hG0 hG
                          (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_23 hG0 hG L_9 ok_9)
                          (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩ G_24 z0 z1 z2 z3 z4 z5 hG0 hG
                            (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_25 hG0 hG L_10 ok_10)
                            (fun _ hG0 hG => split_step ⟨1065, -1000, 0, -1000, -3000, -1000, -1000⟩ G_26 z0 z1 z2 z3 z4 z5 hG0 hG
                              (fun _ hG0 hG => split_step ⟨515, 0, 1000, -2000, 1000, -1000, 1000⟩ G_27 z0 z1 z2 z3 z4 z5 hG0 hG
                                (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, 0, -1000, -1000⟩ G_29 z0 z1 z2 z3 z4 z5 hG0 hG
                                  (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_31 hG0 hG L_11 ok_11)
                                  (fun _ hG0 hG => split_step ⟨-1420, 2000, 2000, 2000, -1000, 1000, 1000⟩ G_32 z0 z1 z2 z3 z4 z5 hG0 hG
                                    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_33 hG0 hG L_12 ok_12)
                                    (fun _ hG0 hG => split_step ⟨-45, 0, 0, 0, 0, 0, 1000⟩ G_34 z0 z1 z2 z3 z4 z5 hG0 hG
                                      (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_35 hG0 hG L_13 ok_13)
                                      (fun _ hG0 hG => split_step ⟨-925, 2000, 3000, -1000, 1000, 1000, 1000⟩ G_36 z0 z1 z2 z3 z4 z5 hG0 hG
                                        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_37 hG0 hG L_14 ok_14)
                                        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_38 hG0 hG L_15 ok_15)))))
                                (fun _ hG0 hG => split_step ⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩ G_30 z0 z1 z2 z3 z4 z5 hG0 hG
                                  (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_39 hG0 hG L_16 ok_16)
                                  (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, 0, -1000, -1000⟩ G_40 z0 z1 z2 z3 z4 z5 hG0 hG
                                    (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, 0⟩ G_41 z0 z1 z2 z3 z4 z5 hG0 hG
                                      (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_43 hG0 hG L_17 ok_17)
                                      (fun _ hG0 hG => split_step ⟨-1440, 2000, 2000, 2000, -1000, 1000, 1000⟩ G_44 z0 z1 z2 z3 z4 z5 hG0 hG
                                        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_45 hG0 hG L_18 ok_18)
                                        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_46 hG0 hG L_19 ok_19)))
                                    (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_42 hG0 hG L_20 ok_20))))
                              (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_28 hG0 hG L_21 ok_21)))))
                      (fun _ hG0 hG => split_step ⟨-500, 1000, 0, 0, 0, 1000, 1000⟩ G_20 z0 z1 z2 z3 z4 z5 hG0 hG
                        (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, -1000, -1000, 0⟩ G_47 z0 z1 z2 z3 z4 z5 hG0 hG
                          (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_49 hG0 hG L_22 ok_22)
                          (fun _ hG0 hG => split_step ⟨500, 0, 0, -1000, -1000, -1000, 0⟩ G_50 z0 z1 z2 z3 z4 z5 hG0 hG
                            (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_51 hG0 hG L_23 ok_23)
                            (fun _ hG0 hG => split_step ⟨-500, 0, 1000, 1000, 1000, 0, 1000⟩ G_52 z0 z1 z2 z3 z4 z5 hG0 hG
                              (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_53 hG0 hG L_24 ok_24)
                              (fun _ hG0 hG => split_step ⟨-500, 1000, 1000, 0, 1000, 0, 1000⟩ G_54 z0 z1 z2 z3 z4 z5 hG0 hG
                                (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_55 hG0 hG L_25 ok_25)
                                (fun _ hG0 hG => split_step ⟨-95, 0, 0, 0, 1000, 0, 0⟩ G_56 z0 z1 z2 z3 z4 z5 hG0 hG
                                  (fun _ hG0 hG => split_step ⟨375, 0, 2000, -1000, 0, -1000, 1000⟩ G_57 z0 z1 z2 z3 z4 z5 hG0 hG
                                    (fun _ hG0 hG => split_step ⟨-140, 0, 0, 0, 1000, 0, 0⟩ G_59 z0 z1 z2 z3 z4 z5 hG0 hG
                                      (fun _ hG0 hG => split_step ⟨-2480, 2000, 3000, 3000, 2000, 3000, 1000⟩ G_61 z0 z1 z2 z3 z4 z5 hG0 hG
                                        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_63 hG0 hG L_26 ok_26)
                                        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_64 hG0 hG L_27 ok_27))
                                      (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_62 hG0 hG L_28 ok_28))
                                    (fun _ hG0 hG => split_step ⟨500, -1000, 0, 0, 0, -1000, 0⟩ G_60 z0 z1 z2 z3 z4 z5 hG0 hG
                                      (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_65 hG0 hG L_29 ok_29)
                                      (fun _ hG0 hG => split_step ⟨-140, 0, 0, 0, 1000, 0, 0⟩ G_66 z0 z1 z2 z3 z4 z5 hG0 hG
                                        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_67 hG0 hG L_30 ok_30)
                                        (fun _ hG0 hG => split_step ⟨-160, 0, 0, 1000, -1000, 0, 0⟩ G_68 z0 z1 z2 z3 z4 z5 hG0 hG
                                          (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_69 hG0 hG L_31 ok_31)
                                          (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_70 hG0 hG L_32 ok_32)))))
                                  (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_58 hG0 hG L_33 ok_33))))))
                        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_48 hG0 hG L_34 ok_34)))))))))
        (fun _ hG0 hG => checkLeafNats_sound false 21618 z0 z1 z2 z3 z4 z5 Efn hz0 hz1 hz2 hz3 hz4 hz5 hz6 hE_nn heV_hi heA4 heA5 heA6 hcut_sound G_6 hG0 hG L_35 ok_35)))

end Helpers
end Erdos128_H1_R1_H1_R1_H1_Proof

open Erdos128_H1_R1_H1_R1_H1_Proof in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
