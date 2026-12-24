import OMAReductions.R_Erdos128_erdos_128_R4
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Reduction Erdos128.erdos_128.R4.H2.R1 of step Erdos128.erdos_128.R4.H2

Splits `OMA.R_Erdos128_erdos_128_R4.H2` cleanly by 3-colorability into:
- `H1`: 3-colorable `R4.H2` (`G.Colorable 3`),
- `H2`: non-3-colorable `R4.H2` (`¬ G.Colorable 3`),

while pre-proving and bundling 4 unconditional `SimpleGraph V` structural
theorems directly into BOTH leaves:
1. **Upgraded Pentagon Obstruction** (`S₁(i) = N(c_{i+1})`, `S₂(i) = N(c_{i+3}) \ N(c_{i+1})`):
   For every pentagon `c` with `|S₁(i)| ≤ n/2 ≤ |S₁(i)| + |S₂(i)|`,
   `n² + 10 * ∑_i e(D_i, T_i) + 10 * ∑_i e(T_i, T_{i+1}) < 10 * e(G[V \ B])`.
2. **Diameter-2 Uncovered Independence Cap** (`astra-02` Pass 37):
   For every locally `|B|`-minimizing pentagon `c` with `∀ i, |T_i| ≤ 1`,
   `5 * |B| < 2 * n + 2 * (|D| - 5)`.
3. **Proper-Subset Donor-Degree Bound** (`astra-06` Pass 38):
   For every `(n/2 + r)`-set `H` (`r < n/2`) and `2r`-element donor pool `T ⊆ H`,
   `∃ U ⊆ T`, `|U| = r`, `50 * e(G[U]) ≤ 4 * r²`, and
   `∑_{u ∈ U} d_H(u) + (n² / 50 + 1) ≤ e(G[H]) + 4 * r² / 50`.
4. **Universal Tight-Extension Crossing Bound** (`astra-06` Pass 30):
   For every `k`-set minimum `m`, min internal degree `lam ≥ 1` (`k + 1 ≤ n`), and
   `(k - 1)`-core `W` (`e(G[W]) + lam = m`),
   `(n - k + 1) * lam + (n - k - 1) ≤ e(W, V \ W)`.
-/

namespace OMA.R_Erdos128_erdos_128_R4_H2_R1

open Finset BigOperators
open scoped Classical

/-- **H1 (3-Colorable `R4.H2` with Pre-Proved Structural Invariants):** -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 → Even (Fintype.card V) →
    (∀ R : Finset V, #R < Fintype.card V → ∃ S ⊆ R, 2 * #S + 1 ≥ #R ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ #R ^ 2) →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * #I + 2 * Fintype.card V < 25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    G.Colorable 3 →
    (∀ c : Fin 5 → V, (∀ i, G.Adj (c i) (c (i + 1))) →
      (∀ i x, (∀ j, G.Adj (Function.update c i x j) (Function.update c i x (j + 1))) →
        #(univ.filter fun v => ∀ j, ¬ G.Adj v (c j)) ≤ #(univ.filter fun v => ∀ j, ¬ G.Adj v (Function.update c i x j))) →
      (∀ i, #(univ.filter fun v => G.Adj v (c i) ∧ ∀ j ≠ i, ¬ G.Adj v (c j)) ≤ 1) →
      5 * #(univ.filter fun v => ∀ j, ¬ G.Adj v (c j)) <
        2 * Fintype.card V + 2 * (#(univ.filter fun v => ∃ i, G.Adj v (c (i - 1)) ∧ G.Adj v (c (i + 1))) - 5)) →
    (∀ m r, Fintype.card V = 2 * m → r < m → ∀ H T : Finset V, #H = m + r → T ⊆ H → #T = 2 * r →
      ∃ U ⊆ T, #U = r ∧ 50 * (G.induce (U : Set V)).edgeSet.ncard ≤ 4 * r ^ 2 ∧
        (∑ u ∈ U, #(H.filter (G.Adj u))) + (Fintype.card V ^ 2 / 50 + 1) ≤
          (G.induce (H : Set V)).edgeSet.ncard + 4 * r ^ 2 / 50) →
    (∀ k l m, 1 ≤ l → k + 1 ≤ Fintype.card V → ∀ W : Finset V, #W + 1 = k →
      (∀ T : Finset V, #T = k → m ≤ (G.induce (T : Set V)).edgeSet.ncard) →
      (∀ T : Finset V, #T = k → (G.induce (T : Set V)).edgeSet.ncard = m → ∀ u ∈ T, l ≤ #(T.filter (G.Adj u))) →
      (G.induce (W : Set V)).edgeSet.ncard + l = m →
      (Fintype.card V - k + 1) * l + (Fintype.card V - k - 1) ≤ ∑ p ∈ univ \ W, #(W.filter (G.Adj p))) →
    False

/-- **H2 (Non-3-Colorable `R4.H2` with Pre-Proved Structural Invariants):** -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 → Even (Fintype.card V) →
    (∀ R : Finset V, #R < Fintype.card V → ∃ S ⊆ R, 2 * #S + 1 ≥ #R ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ #R ^ 2) →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * #I + 2 * Fintype.card V < 25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.Colorable 3 →
    (∀ c : Fin 5 → V, (∀ i, G.Adj (c i) (c (i + 1))) →
      (∀ i x, (∀ j, G.Adj (Function.update c i x j) (Function.update c i x (j + 1))) →
        #(univ.filter fun v => ∀ j, ¬ G.Adj v (c j)) ≤ #(univ.filter fun v => ∀ j, ¬ G.Adj v (Function.update c i x j))) →
      (∀ i, #(univ.filter fun v => G.Adj v (c i) ∧ ∀ j ≠ i, ¬ G.Adj v (c j)) ≤ 1) →
      5 * #(univ.filter fun v => ∀ j, ¬ G.Adj v (c j)) <
        2 * Fintype.card V + 2 * (#(univ.filter fun v => ∃ i, G.Adj v (c (i - 1)) ∧ G.Adj v (c (i + 1))) - 5)) →
    (∀ m r, Fintype.card V = 2 * m → r < m → ∀ H T : Finset V, #H = m + r → T ⊆ H → #T = 2 * r →
      ∃ U ⊆ T, #U = r ∧ 50 * (G.induce (U : Set V)).edgeSet.ncard ≤ 4 * r ^ 2 ∧
        (∑ u ∈ U, #(H.filter (G.Adj u))) + (Fintype.card V ^ 2 / 50 + 1) ≤
          (G.induce (H : Set V)).edgeSet.ncard + 4 * r ^ 2 / 50) →
    (∀ k l m, 1 ≤ l → k + 1 ≤ Fintype.card V → ∀ W : Finset V, #W + 1 = k →
      (∀ T : Finset V, #T = k → m ≤ (G.induce (T : Set V)).edgeSet.ncard) →
      (∀ T : Finset V, #T = k → (G.induce (T : Set V)).edgeSet.ncard = m → ∀ u ∈ T, l ≤ #(T.filter (G.Adj u))) →
      (G.induce (W : Set V)).edgeSet.ncard + l = m →
      (Fintype.card V - k + 1) * l + (Fintype.card V - k - 1) ≤ ∑ p ∈ univ \ W, #(W.filter (G.Adj p))) →
    False

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def uncoveredSet (G : SimpleGraph V) (c : Fin 5 → V) : Finset V :=
  by classical exact Finset.univ.filter (fun v => ∀ i : Fin 5, ¬ G.Adj v (c i))

private noncomputable def doubleCol (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Finset V :=
  by classical exact Finset.univ.filter (fun v => G.Adj v (c (i - 1)) ∧ G.Adj v (c (i + 1)))

private noncomputable def privateSet (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Finset V :=
  by classical exact Finset.univ.filter (fun v => G.Adj v (c i) ∧ ∀ j : Fin 5, j ≠ i → ¬ G.Adj v (c j))

private noncomputable def allDouble (G : SimpleGraph V) (c : Fin 5 → V) : Finset V :=
  by classical exact Finset.univ.filter (fun v => ∃ i : Fin 5, G.Adj v (c (i - 1)) ∧ G.Adj v (c (i + 1)))

private noncomputable def rotS1 (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Finset V :=
  by classical exact Finset.univ.filter (fun v => G.Adj v (c (i + 1)))

private noncomputable def rotS2 (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Finset V :=
  by classical exact Finset.univ.filter (fun v => G.Adj v (c (i + 3)) ∧ ¬ G.Adj v (c (i + 1)))

private noncomputable def crossEdges (G : SimpleGraph V) (X Y : Finset V) : ℕ :=
  by classical exact ∑ u ∈ X, (Y.filter (G.Adj u)).card

omit [Fintype V] [DecidableEq V] in
private lemma two_mul_edge_ncard (G : SimpleGraph V) (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, (S.filter (G.Adj u)).card := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = (G.induce (S : Set V)).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => (S.filter (G.Adj u)).card)]
  apply Finset.sum_congr rfl; intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1; ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩; exact ⟨v, hv, hadj, rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma edge_ncard_mono (G : SimpleGraph V) {A B : Finset V} (hAB : A ⊆ B) :
    (G.induce (A : Set V)).edgeSet.ncard ≤ (G.induce (B : Set V)).edgeSet.ncard := by
  classical
  suffices h2 : 2 * (G.induce (A : Set V)).edgeSet.ncard ≤
      2 * (G.induce (B : Set V)).edgeSet.ncard by omega
  rw [two_mul_edge_ncard, two_mul_edge_ncard]
  calc ∑ u ∈ A, (A.filter (G.Adj u)).card
      ≤ ∑ u ∈ A, (B.filter (G.Adj u)).card :=
        Finset.sum_le_sum (fun u _ => Finset.card_le_card (Finset.filter_subset_filter _ hAB))
    _ ≤ ∑ u ∈ B, (B.filter (G.Adj u)).card := Finset.sum_le_sum_of_subset hAB

omit [Fintype V] [DecidableEq V] in
private lemma sum_filter_adj_comm (G : SimpleGraph V) (X Y : Finset V) :
    ∑ x ∈ X, (Y.filter (G.Adj x)).card = ∑ y ∈ Y, (X.filter (G.Adj y)).card := by
  classical
  have h1 : ∀ A B : Finset V, ∑ a ∈ A, (B.filter (G.Adj a)).card =
      ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    intro A B; apply Finset.sum_congr rfl; intro a _; simp
  rw [h1, h1, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have h' : ¬ G.Adj y x := fun h1 => h h1.symm; simp [h, h']

omit [Fintype V] in
private lemma no_adj_consecutive_anchors (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (c : Fin 5 → V) (hc : ∀ i : Fin 5, G.Adj (c i) (c (i + 1)))
    (v : V) (i : Fin 5) (h1 : G.Adj v (c i)) (h2 : G.Adj v (c (i + 1))) : False := by
  have htri : G.IsNClique 3 {v, c i, c (i + 1)} := by
    rw [SimpleGraph.isNClique_iff]; refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact h1
      · exact h2
      · exact h1.symm
      · exact absurd rfl hxy
      · exact hc i
      · exact h2.symm
      · exact (hc i).symm
      · exact absurd rfl hxy
    · have hne1 : v ≠ c i := h1.ne
      have hne2 : v ≠ c (i + 1) := h2.ne
      have hne3 : c i ≠ c (i + 1) := (hc i).ne
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
  exact htf {v, c i, c (i + 1)} htri

omit [Fintype V] in
private lemma nbr_indep_of_triangle_free (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (x : V) {u v : V} (hu : G.Adj x u) (hv : G.Adj x v) : ¬ G.Adj u v := by
  intro huv
  have htri : G.IsNClique 3 {x, u, v} := by
    rw [SimpleGraph.isNClique_iff]; refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hu
      · exact hv
      · exact hu.symm
      · exact absurd rfl hab
      · exact huv
      · exact hv.symm
      · exact huv.symm
      · exact absurd rfl hab
    · have h1 : x ≠ u := hu.ne
      have h2 : x ≠ v := hv.ne
      have h3 : u ≠ v := huv.ne
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  exact htf {x, u, v} htri

/- ### Part 1: Proof of Structural Invariant 1 (Upgraded Pentagon Obstruction) -/

private lemma crossEdges_eq_double_sum (G : SimpleGraph V) (X Y : Finset V) :
    crossEdges G X Y = ∑ u : V, ∑ v : V, if G.Adj u v then (if u ∈ X ∧ v ∈ Y then 1 else 0) else 0 := by
  classical
  dsimp only [crossEdges]
  have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then (if u ∈ X ∧ v ∈ Y then 1 else 0) else 0) =
      if u ∈ X then (Y.filter (G.Adj u)).card else 0 := by
    intro u; by_cases hu : u ∈ X
    · simp only [hu, true_and, if_true]
      calc ∑ v : V, (if G.Adj u v then (if v ∈ Y then 1 else 0) else 0)
          = ∑ v : V, (if v ∈ Y.filter (G.Adj u) then 1 else 0) := by
            apply Finset.sum_congr rfl; intro v _
            by_cases h : G.Adj u v <;> by_cases hv : v ∈ Y <;> simp [h, hv]
        _ = (Y.filter (G.Adj u)).card := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    · simp [hu]
  simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]

omit [Fintype V] [DecidableEq V] in
private lemma crossEdges_comm (G : SimpleGraph V) (X Y : Finset V) :
    crossEdges G X Y = crossEdges G Y X := sum_filter_adj_comm G X Y

private lemma upgraded_pentagon_disjoint_edge_sum (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (c : Fin 5 → V) (hc : ∀ i : Fin 5, G.Adj (c i) (c (i + 1))) :
    (∑ i : Fin 5, crossEdges G (rotS1 G c i) (rotS2 G c i)) +
    (∑ i : Fin 5, crossEdges G (doubleCol G c i) (privateSet G c i)) +
    (∑ i : Fin 5, crossEdges G (privateSet G c i) (privateSet G c (i + 1))) =
      (G.induce ((Finset.univ \ uncoveredSet G c : Finset V) : Set V)).edgeSet.ncard := by
  classical
  suffices h2 :
      2 * ((∑ i : Fin 5, crossEdges G (rotS1 G c i) (rotS2 G c i)) +
           (∑ i : Fin 5, crossEdges G (doubleCol G c i) (privateSet G c i)) +
           (∑ i : Fin 5, crossEdges G (privateSet G c i) (privateSet G c (i + 1)))) =
      2 * (G.induce ((Finset.univ \ uncoveredSet G c : Finset V) : Set V)).edgeSet.ncard by omega
  rw [two_mul_edge_ncard]
  have hcross_sum : ∀ X Y : Finset V,
      2 * crossEdges G X Y =
        ∑ u : V, ∑ v : V, if G.Adj u v then
          (if u ∈ X ∧ v ∈ Y then 1 else 0) + (if u ∈ Y ∧ v ∈ X then 1 else 0) else 0 := by
    intro X Y
    have h1 := crossEdges_eq_double_sum G X Y
    have h2' : crossEdges G X Y = ∑ u : V, ∑ v : V, if G.Adj u v then (if u ∈ Y ∧ v ∈ X then 1 else 0) else 0 := by
      rw [crossEdges_comm, crossEdges_eq_double_sum]
    calc 2 * crossEdges G X Y = crossEdges G X Y + crossEdges G X Y := by omega
      _ = (∑ u : V, ∑ v : V, if G.Adj u v then (if u ∈ X ∧ v ∈ Y then 1 else 0) else 0) +
          (∑ u : V, ∑ v : V, if G.Adj u v then (if u ∈ Y ∧ v ∈ X then 1 else 0) else 0) := by
            conv_lhs => arg 1; rw [h1]
            conv_lhs => arg 2; rw [h2']
      _ = _ := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro u _
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro v _
            split_ifs <;> omega
  have hrhs : ∑ u ∈ Finset.univ \ uncoveredSet G c, ((Finset.univ \ uncoveredSet G c).filter (G.Adj u)).card =
      ∑ u : V, ∑ v : V, if G.Adj u v then
        (if u ∉ uncoveredSet G c ∧ v ∉ uncoveredSet G c then 1 else 0) else 0 := by
    have hinner : ∀ u : V,
        (∑ v : V, if G.Adj u v then (if u ∉ uncoveredSet G c ∧ v ∉ uncoveredSet G c then 1 else 0) else 0) =
        if u ∈ Finset.univ \ uncoveredSet G c then ((Finset.univ \ uncoveredSet G c).filter (G.Adj u)).card else 0 := by
      intro u; by_cases hu : u ∈ Finset.univ \ uncoveredSet G c
      · have hu' : u ∉ uncoveredSet G c := (Finset.mem_sdiff.mp hu).2
        simp only [hu, if_true]
        calc ∑ v : V, (if G.Adj u v then (if u ∉ uncoveredSet G c ∧ v ∉ uncoveredSet G c then 1 else 0) else 0)
            = ∑ v : V, (if v ∈ (Finset.univ \ uncoveredSet G c).filter (G.Adj u) then 1 else 0) := by
              apply Finset.sum_congr rfl; intro v _
              by_cases h : G.Adj u v <;> by_cases hv : v ∈ uncoveredSet G c <;> simp [h, hu', hv]
          _ = ((Finset.univ \ uncoveredSet G c).filter (G.Adj u)).card := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
      · have hu' : u ∈ uncoveredSet G c := by simpa using hu
        simp [hu, hu']
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hrhs, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp_rw [hcross_sum]
  have hcomm2 : ∀ f : Fin 5 → V → V → ℕ,
      ∑ i : Fin 5, ∑ u : V, ∑ v : V, f i u v = ∑ u : V, ∑ v : V, ∑ i : Fin 5, f i u v := by
    intro f; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
  have hL : (∑ i : Fin 5, ∑ u : V, ∑ v : V, if G.Adj u v then
        (if u ∈ rotS1 G c i ∧ v ∈ rotS2 G c i then 1 else 0) +
        (if u ∈ rotS2 G c i ∧ v ∈ rotS1 G c i then 1 else 0) else 0) +
      (∑ i : Fin 5, ∑ u : V, ∑ v : V, if G.Adj u v then
        (if u ∈ doubleCol G c i ∧ v ∈ privateSet G c i then 1 else 0) +
        (if u ∈ privateSet G c i ∧ v ∈ doubleCol G c i then 1 else 0) else 0) +
      (∑ i : Fin 5, ∑ u : V, ∑ v : V, if G.Adj u v then
        (if u ∈ privateSet G c i ∧ v ∈ privateSet G c (i + 1) then 1 else 0) +
        (if u ∈ privateSet G c (i + 1) ∧ v ∈ privateSet G c i then 1 else 0) else 0) =
      ∑ u : V, ∑ v : V, if G.Adj u v then
        ((∑ i : Fin 5, ((if u ∈ rotS1 G c i ∧ v ∈ rotS2 G c i then 1 else 0) +
                        (if u ∈ rotS2 G c i ∧ v ∈ rotS1 G c i then 1 else 0))) +
         (∑ i : Fin 5, ((if u ∈ doubleCol G c i ∧ v ∈ privateSet G c i then 1 else 0) +
                        (if u ∈ privateSet G c i ∧ v ∈ doubleCol G c i then 1 else 0))) +
         (∑ i : Fin 5, ((if u ∈ privateSet G c i ∧ v ∈ privateSet G c (i + 1) then 1 else 0) +
                        (if u ∈ privateSet G c (i + 1) ∧ v ∈ privateSet G c i then 1 else 0)))) else 0 := by
    rw [hcomm2, hcomm2, hcomm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    by_cases huv : G.Adj u v <;> simp [huv]
  rw [hL]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  by_cases huv : G.Adj u v
  · simp only [huv, if_true]
    let bu : Fin 5 → Bool := fun i => decide (G.Adj u (c i))
    let bv : Fin 5 → Bool := fun i => decide (G.Adj v (c i))
    have hbu : ∀ i : Fin 5, ¬ (bu i = true ∧ bu (i + 1) = true) := fun i ⟨h1, h2⟩ =>
      no_adj_consecutive_anchors G htf c hc u i (of_decide_eq_true h1) (of_decide_eq_true h2)
    have hbv : ∀ i : Fin 5, ¬ (bv i = true ∧ bv (i + 1) = true) := fun i ⟨h1, h2⟩ =>
      no_adj_consecutive_anchors G htf c hc v i (of_decide_eq_true h1) (of_decide_eq_true h2)
    have hbuv : ∀ i : Fin 5, ¬ (bu i = true ∧ bv i = true) := fun i ⟨h1, h2⟩ =>
      nbr_indep_of_triangle_free G htf (c i) (of_decide_eq_true h1).symm (of_decide_eq_true h2).symm huv
    have hm_S1 : ∀ w (bw : Fin 5 → Bool), (∀ i, bw i = decide (G.Adj w (c i))) →
        ∀ i, (w ∈ rotS1 G c i) ↔ bw (i + 1) = true := by intro w bw hbw i; simp [rotS1, hbw]
    have hm_S2 : ∀ w (bw : Fin 5 → Bool), (∀ i, bw i = decide (G.Adj w (c i))) →
        ∀ i, (w ∈ rotS2 G c i) ↔ (bw (i + 3) = true ∧ bw (i + 1) = false) := by intro w bw hbw i; simp [rotS2, hbw]
    have hm_D : ∀ w (bw : Fin 5 → Bool), (∀ i, bw i = decide (G.Adj w (c i))) →
        ∀ i, (w ∈ doubleCol G c i) ↔ (bw (i - 1) = true ∧ bw (i + 1) = true) := by intro w bw hbw i; simp [doubleCol, hbw]
    have hm_T : ∀ w (bw : Fin 5 → Bool), (∀ i, bw i = decide (G.Adj w (c i))) →
        ∀ i, (w ∈ privateSet G c i) ↔ (bw i = true ∧ ∀ j : Fin 5, j ≠ i → bw j = false) := by intro w bw hbw i; simp [privateSet, hbw]
    have hm_B : ∀ w (bw : Fin 5 → Bool), (∀ i, bw i = decide (G.Adj w (c i))) →
        ((w ∉ uncoveredSet G c) ↔ ∃ i : Fin 5, bw i = true) := by intro w bw hbw; simp [uncoveredSet, hbw]
    simp only [hm_S1 u bu (fun _ => rfl), hm_S1 v bv (fun _ => rfl),
      hm_S2 u bu (fun _ => rfl), hm_S2 v bv (fun _ => rfl),
      hm_D u bu (fun _ => rfl), hm_D v bv (fun _ => rfl),
      hm_T u bu (fun _ => rfl), hm_T v bv (fun _ => rfl),
      hm_B u bu (fun _ => rfl), hm_B v bv (fun _ => rfl)]
    have hbool : ∀ (a b : Fin 5 → Bool),
        (∀ i : Fin 5, ¬ (a i = true ∧ a (i + 1) = true)) →
        (∀ i : Fin 5, ¬ (b i = true ∧ b (i + 1) = true)) →
        (∀ i : Fin 5, ¬ (a i = true ∧ b i = true)) →
        ((∑ i : Fin 5, ((if a (i + 1) = true ∧ b (i + 3) = true ∧ b (i + 1) = false then 1 else 0) +
                        (if (a (i + 3) = true ∧ a (i + 1) = false) ∧ b (i + 1) = true then 1 else 0))) +
         (∑ i : Fin 5, ((if (a (i - 1) = true ∧ a (i + 1) = true) ∧ b i = true ∧ ∀ j, j ≠ i → b j = false then 1 else 0) +
                        (if (a i = true ∧ ∀ j, j ≠ i → a j = false) ∧ b (i - 1) = true ∧ b (i + 1) = true then 1 else 0))) +
         (∑ i : Fin 5, ((if (a i = true ∧ ∀ j, j ≠ i → a j = false) ∧ b (i + 1) = true ∧ ∀ j, j ≠ i + 1 → b j = false then 1 else 0) +
                        (if (a (i + 1) = true ∧ ∀ j, j ≠ i + 1 → a j = false) ∧ b i = true ∧ ∀ j, j ≠ i → b j = false then 1 else 0)))) =
        if (∃ i : Fin 5, a i = true) ∧ (∃ i : Fin 5, b i = true) then 1 else 0 := by
      decide
    exact hbool bu bv hbu hbv hbuv
  · simp [huv]

private lemma inv1_upgraded_pentagon (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (heven : Even (Fintype.card V))
    (hbad : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : Fin 5 → V) (hc : ∀ i : Fin 5, G.Adj (c i) (c (i + 1)))
    (_hlo : ∀ i : Fin 5, 2 * (rotS1 G c i).card ≤ Fintype.card V)
    (hhi : ∀ i : Fin 5, Fintype.card V ≤ 2 * ((rotS1 G c i).card + (rotS2 G c i).card)) :
    Fintype.card V ^ 2 +
      10 * (∑ i : Fin 5, crossEdges G (doubleCol G c i) (privateSet G c i)) +
      10 * (∑ i : Fin 5, crossEdges G (privateSet G c i) (privateSet G c (i + 1))) <
      10 * (G.induce ((Finset.univ \ uncoveredSet G c : Finset V) : Set V)).edgeSet.ncard := by
  classical
  -- For each i, S1(i) ∪ S2(i) has size ≥ k = n/2, so any k-subset containing S1(i) inside S1(i) ∪ S2(i)
  -- has at most e(S1(i), S2(i)) edges! (No fractional rounding even needed for the f_i ≤ 1 bound!)
  obtain ⟨k, hk⟩ := heven
  have hrot : ∀ i : Fin 5, Fintype.card V ^ 2 < 50 * crossEdges G (rotS1 G c i) (rotS2 G c i) := by
    intro i
    have hdisj : Disjoint (rotS1 G c i) (rotS2 G c i) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [rotS1, rotS2, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hv2.2 hv1
    have hcard_ge : k ≤ (rotS1 G c i ∪ rotS2 G c i).card := by
      rw [Finset.card_union_of_disjoint hdisj]; have := hhi i; omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard_ge
    have hgt : Fintype.card V ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard := by
      apply hbad (S : Set V)
      rw [Set.ncard_coe_finset, hS_card]; omega
    have hmono := edge_ncard_mono G hS_sub
    have hU_edge : (G.induce ((rotS1 G c i ∪ rotS2 G c i : Finset V) : Set V)).edgeSet.ncard =
        crossEdges G (rotS1 G c i) (rotS2 G c i) := by
      suffices h2 : 2 * (G.induce ((rotS1 G c i ∪ rotS2 G c i : Finset V) : Set V)).edgeSet.ncard =
          2 * crossEdges G (rotS1 G c i) (rotS2 G c i) by omega
      rw [two_mul_edge_ncard, Finset.sum_union hdisj]
      have hsp : ∀ x : V, ((rotS1 G c i ∪ rotS2 G c i).filter (G.Adj x)).card =
          ((rotS1 G c i).filter (G.Adj x)).card + ((rotS2 G c i).filter (G.Adj x)).card := fun x => by
        rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      simp_rw [hsp, Finset.sum_add_distrib]
      have h11 : ∑ u ∈ rotS1 G c i, ((rotS1 G c i).filter (G.Adj u)).card = 0 := by
        apply Finset.sum_eq_zero; intro u hu
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v hv
        simp only [rotS1, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        exact nbr_indep_of_triangle_free G htf (c (i + 1)) hu.symm hv.symm
      have h22 : ∑ u ∈ rotS2 G c i, ((rotS2 G c i).filter (G.Adj u)).card = 0 := by
        apply Finset.sum_eq_zero; intro u hu
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v hv
        simp only [rotS2, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        exact nbr_indep_of_triangle_free G htf (c (i + 3)) hu.1.symm hv.1.symm
      have h21 : ∑ u ∈ rotS2 G c i, ((rotS1 G c i).filter (G.Adj u)).card =
          crossEdges G (rotS1 G c i) (rotS2 G c i) := sum_filter_adj_comm G (rotS2 G c i) (rotS1 G c i)
      dsimp only [crossEdges] at h21 ⊢
      omega
    omega
  have hsum5 : 5 * Fintype.card V ^ 2 < 50 * ∑ i : Fin 5, crossEdges G (rotS1 G c i) (rotS2 G c i) := by
    have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 5))) Finset.univ_nonempty
      (fun i _ => hrot i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum] at hlt
    exact hlt
  have hdisj := upgraded_pentagon_disjoint_edge_sum G htf c hc
  omega

/- ### Part 2: Proof of Structural Invariant 2 (Diameter-2 Uncovered Independence Cap) -/

omit [Fintype V] in
private lemma pentagon_injective (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (c : Fin 5 → V) (hc : ∀ i : Fin 5, G.Adj (c i) (c (i + 1))) :
    Function.Injective c := by
  intro i j hij
  by_contra hne
  have hcases : (j = i + 1) ∨ (i = j + 1) ∨ (j = i + 2) ∨ (i = j + 2) := by
    revert hne; fin_cases i <;> fin_cases j <;> decide
  rcases hcases with rfl | rfl | rfl | rfl
  · exact (hc i).ne hij
  · exact (hc j).ne hij.symm
  · have h34 : (i + 3) + 1 = i + 4 := by abel
    have h40 : (i + 4) + 1 = i := by fin_cases i <;> decide
    have h23 : (i + 2) + 1 = i + 3 := by abel
    have h4 : G.Adj (c (i + 4)) (c i) := by simpa [h40] using hc (i + 4)
    have h5 : G.Adj (c i) (c (i + 3)) := by
      have h := hc (i + 2); rw [h23, ← hij] at h; exact h
    have h6 : G.Adj (c i) (c ((i + 3) + 1)) := by rw [h34]; exact h4.symm
    exact no_adj_consecutive_anchors G htf c hc (c i) (i + 3) h5 h6
  · have h34 : (j + 3) + 1 = j + 4 := by abel
    have h40 : (j + 4) + 1 = j := by fin_cases j <;> decide
    have h23 : (j + 2) + 1 = j + 3 := by abel
    have h4 : G.Adj (c (j + 4)) (c j) := by simpa [h40] using hc (j + 4)
    have h5 : G.Adj (c j) (c (j + 3)) := by
      have h := hc (j + 2); rw [h23, hij] at h; exact h
    have h6 : G.Adj (c j) (c ((j + 3) + 1)) := by rw [h34]; exact h4.symm
    exact no_adj_consecutive_anchors G htf c hc (c j) (j + 3) h5 h6

private lemma inv2_diam2_uncovered (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (hdiam2 : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (c : Fin 5 → V) (hc : ∀ i : Fin 5, G.Adj (c i) (c (i + 1)))
    (hmin : ∀ (i : Fin 5) (x : V),
      (∀ j : Fin 5, G.Adj (Function.update c i x j) (Function.update c i x (j + 1))) →
      (uncoveredSet G c).card ≤ (uncoveredSet G (Function.update c i x)).card)
    (hT1 : ∀ i : Fin 5, (privateSet G c i).card ≤ 1) :
    5 * (uncoveredSet G c).card < 2 * Fintype.card V + 2 * ((allDouble G c).card - 5) := by
  classical
  let B := uncoveredSet G c
  let D := allDouble G c
  let A : Finset V := Finset.univ.image c
  have hA_sub : A ⊆ D := by
    intro v hv
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨i, rfl⟩ := hv
    simp only [D, allDouble, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨i, ?_, hc i⟩
    have h1 : (i - 1) + 1 = i := by abel
    have h2 := hc (i - 1); rw [h1] at h2; exact h2.symm
  have hA_card : A.card = 5 := by
    rw [Finset.card_image_of_injective _ (pentagon_injective G htf c hc), Finset.card_univ, Fintype.card_fin]
  let D_non := D \ A
  have hD_non_card : D_non.card = D.card - 5 := by
    have hu := Finset.card_sdiff_add_card_eq_card hA_sub
    rw [hA_card] at hu; dsimp only [D_non]; omega
  -- Single-anchor replacement: every x ∈ D_i sees at most |T_i| ≤ 1 vertices of B
  have hBdeg_le1 : ∀ x ∈ D, (B.filter (G.Adj x)).card ≤ 1 := by
    intro x hxD
    simp only [D, allDouble, Finset.mem_filter, Finset.mem_univ, true_and] at hxD
    obtain ⟨i, h1, h2⟩ := hxD
    let c' := Function.update c i x
    have hc' : ∀ j : Fin 5, G.Adj (c' j) (c' (j + 1)) := by
      intro j; dsimp only [c']
      by_cases hj1 : j = i
      · subst hj1
        have hne : j + 1 ≠ j := by fin_cases j <;> decide
        simp only [Function.update_self, Function.update_of_ne hne]; exact h2
      · by_cases hj2 : j + 1 = i
        · have hj : j = i - 1 := by rw [← hj2]; abel
          subst hj
          have hne : i - 1 ≠ i := by fin_cases i <;> decide
          have hplus : i - 1 + 1 = i := by abel
          rw [hplus, Function.update_of_ne hne, Function.update_self]; exact h1.symm
        · rw [Function.update_of_ne hj1, Function.update_of_ne hj2]; exact hc j
    let B' := uncoveredSet G c'
    have hle : B.card ≤ B'.card := hmin i x hc'
    have hsub_T : B' \ B ⊆ privateSet G c i := by
      intro v hv
      simp only [B, B', uncoveredSet, privateSet, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv ⊢
      have hother : ∀ j : Fin 5, j ≠ i → ¬ G.Adj v (c j) := by
        intro j hji; have h := hv.1 j; dsimp only [c'] at h; rwa [Function.update_of_ne hji] at h
      refine ⟨?_, hother⟩
      by_contra hnoti; apply hv.2; intro j
      by_cases hji : j = i
      · subst hji; exact hnoti
      · exact hother j hji
    have hsub_loss : B.filter (G.Adj x) ⊆ B \ B' := by
      intro v hv
      simp only [B, B', uncoveredSet, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv ⊢
      refine ⟨hv.1, fun hall => ?_⟩
      have h := hall i; dsimp only [c'] at h; rw [Function.update_self] at h
      exact h hv.2.symm
    have hdiff_le : (B \ B').card ≤ (B' \ B).card := by
      have s1 := Finset.card_sdiff_add_card_inter B B'
      have s2 := Finset.card_sdiff_add_card_inter B' B
      rw [Finset.inter_comm] at s2; omega
    exact le_trans (Finset.card_le_card hsub_loss) (le_trans hdiff_le (le_trans (Finset.card_le_card hsub_T) (hT1 i)))
  let reached : Fin 5 → Finset V := fun j =>
    B.filter (fun v => ∃ x ∈ D, G.Adj v x ∧ G.Adj x (c j))
  have hx_two : ∀ x ∈ D, (Finset.univ.filter (fun j : Fin 5 => G.Adj x (c j))).card ≤ 2 := by
    intro x _
    let bx : Fin 5 → Bool := fun j => decide (G.Adj x (c j))
    have hbx : ∀ j : Fin 5, ¬ (bx j = true ∧ bx (j + 1) = true) := fun j ⟨h1, h2⟩ =>
      no_adj_consecutive_anchors G htf c hc x j (of_decide_eq_true h1) (of_decide_eq_true h2)
    have hbool : ∀ a : Fin 5 → Bool,
        (∀ j : Fin 5, ¬ (a j = true ∧ a (j + 1) = true)) →
        (Finset.univ.filter (fun j : Fin 5 => a j = true)).card ≤ 2 := by decide
    have hcard : (Finset.univ.filter (fun j : Fin 5 => G.Adj x (c j))).card =
        (Finset.univ.filter (fun j : Fin 5 => bx j = true)).card := by congr 1; ext j; simp [bx]
    rw [hcard]; exact hbool bx hbx
  have hsum_r : ∑ j : Fin 5, (reached j).card ≤ 2 * D_non.card := by
    have h1 : ∀ j : Fin 5, (reached j).card ≤
        ∑ x ∈ D_non, if G.Adj x (c j) then (B.filter (G.Adj x)).card else 0 := by
      intro j
      have hsub_u : reached j ⊆ (D_non.filter (fun x => G.Adj x (c j))).biUnion (fun x => B.filter (G.Adj x)) := by
        intro v hv
        simp only [reached, Finset.mem_filter] at hv
        obtain ⟨hvB, x, hxD, hvx, hxc⟩ := hv
        rw [Finset.mem_biUnion]
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxD, ?_⟩, hxc⟩,
          Finset.mem_filter.mpr ⟨hvB, hvx.symm⟩⟩
        intro hxA
        simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at hxA
        obtain ⟨i, rfl⟩ := hxA
        simp only [B, uncoveredSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
        exact hvB i hvx
      calc (reached j).card
          ≤ ((D_non.filter (fun x => G.Adj x (c j))).biUnion (fun x => B.filter (G.Adj x))).card :=
            Finset.card_le_card hsub_u
        _ ≤ ∑ x ∈ D_non.filter (fun x => G.Adj x (c j)), (B.filter (G.Adj x)).card := Finset.card_biUnion_le
        _ = ∑ x ∈ D_non, if G.Adj x (c j) then (B.filter (G.Adj x)).card else 0 := by rw [Finset.sum_filter]
    calc ∑ j : Fin 5, (reached j).card
        ≤ ∑ j : Fin 5, ∑ x ∈ D_non, if G.Adj x (c j) then (B.filter (G.Adj x)).card else 0 :=
          Finset.sum_le_sum (fun j _ => h1 j)
      _ = ∑ x ∈ D_non, ∑ j : Fin 5, if G.Adj x (c j) then (B.filter (G.Adj x)).card else 0 := Finset.sum_comm
      _ = ∑ x ∈ D_non, (Finset.univ.filter (fun j : Fin 5 => G.Adj x (c j))).card * (B.filter (G.Adj x)).card := by
          apply Finset.sum_congr rfl; intro x _; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ _x ∈ D_non, 2 * 1 :=
          Finset.sum_le_sum (fun x hx => Nat.mul_le_mul (hx_two x (Finset.mem_sdiff.mp hx).1)
            (hBdeg_le1 x (Finset.mem_sdiff.mp hx).1))
      _ = 2 * D_non.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  obtain ⟨j0, _, hj0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 5)) (fun j => (reached j).card) Finset.univ_nonempty
  have h5r : 5 * (reached j0).card ≤ 2 * (D.card - 5) := by
    have h5 : 5 * (reached j0).card ≤ ∑ j : Fin 5, (reached j).card := by
      calc 5 * (reached j0).card = ∑ _j : Fin 5, (reached j0).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ j : Fin 5, (reached j).card := Finset.sum_le_sum (fun j _ => hj0_min j (Finset.mem_univ j))
    rw [hD_non_card] at hsum_r; omega
  let Rem := B \ reached j0
  have hRem_card : Rem.card + (reached j0).card = B.card := by
    have hu := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B : reached j0 ⊆ B)
    dsimp only [Rem]; omega
  -- Every v ∈ Rem sees some t ∈ privateSet G c j0; since |T_{j0}| ≤ 1, Rem is independent!
  have hRem_ind : G.IsIndepSet (Rem : Set V) := by
    intro u hu v hv _ huv
    have hcov : ∀ z ∈ Rem, ∃ t ∈ privateSet G c j0, G.Adj z t := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hz_not_adj : ¬ G.Adj z (c j0) := (Finset.mem_filter.mp hz.1).2 j0
      have hz_ne : z ≠ c j0 := by
        rintro rfl
        have hmem := hA_sub (Finset.mem_image_of_mem c (Finset.mem_univ j0))
        obtain ⟨i, h1, _⟩ := (Finset.mem_filter.mp hmem).2
        exact (Finset.mem_filter.mp hz.1).2 (i - 1) h1
      obtain ⟨w, hzw, hwc⟩ := hdiam2 z (c j0) hz_ne hz_not_adj
      refine ⟨w, ?_, hzw⟩
      simp only [privateSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hwc.symm, fun j hjne hwcj => ?_⟩
      have hwD : w ∈ D := by
        simp only [D, allDouble, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcases : j = j0 + 1 ∨ j0 = j + 1 ∨ j = j0 + 2 ∨ j0 = j + 2 := by
          revert hjne; fin_cases j <;> fin_cases j0 <;> decide
        rcases hcases with rfl | rfl | rfl | rfl
        · exact False.elim (no_adj_consecutive_anchors G htf c hc w j0 hwc.symm hwcj)
        · exact False.elim (no_adj_consecutive_anchors G htf c hc w j hwcj hwc.symm)
        · refine ⟨j0 + 1, ?_, ?_⟩
          · have h1 : (j0 + 1) - 1 = j0 := by abel
            rw [h1]; exact hwc.symm
          · have h2 : (j0 + 1) + 1 = j0 + 2 := by abel
            rw [h2]; exact hwcj
        · refine ⟨j + 1, ?_, ?_⟩
          · have h1 : (j + 1) - 1 = j := by abel
            rw [h1]; exact hwcj
          · have h2 : (j + 1) + 1 = j + 2 := by abel
            rw [h2]; exact hwc.symm
      exact hz.2 (Finset.mem_filter.mpr ⟨hz.1, w, hwD, hzw, hwc.symm⟩)
    obtain ⟨t1, ht1, hut1⟩ := hcov u hu
    obtain ⟨t2, ht2, hvt2⟩ := hcov v hv
    have ht_eq : t1 = t2 := Finset.card_le_one.mp (hT1 j0) t1 ht1 t2 ht2
    subst ht_eq
    exact nbr_indep_of_triangle_free G htf t1 hut1.symm hvt2.symm huv
  have hlt := halpha (Rem : Set V) hRem_ind
  rw [Set.ncard_coe_finset] at hlt
  dsimp only [B, D] at hRem_card h5r
  omega

/- ### Part 3: Proof of Structural Invariant 3 (Proper-Subset Donor-Degree Bound) -/

private lemma inv3_donor_degree (G : SimpleGraph V)
    (hsub : ∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2)
    (hbad : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (m r : ℕ) (hn : Fintype.card V = 2 * m) (hr_lt : r < m)
    (H T : Finset V) (hH_card : H.card = m + r) (hTH : T ⊆ H) (hT_card : T.card = 2 * r) :
    ∃ U : Finset V, U ⊆ T ∧ U.card = r ∧
      50 * (G.induce (U : Set V)).edgeSet.ncard ≤ 4 * r ^ 2 ∧
      (∑ u ∈ U, (H.filter (G.Adj u)).card) + (Fintype.card V ^ 2 / 50 + 1) ≤
        (G.induce (H : Set V)).edgeSet.ncard + 4 * r ^ 2 / 50 := by
  classical
  obtain ⟨U', hU'T, hU'card, hU'edge⟩ := hsub T (by omega)
  obtain ⟨U, hUU', hU_card⟩ := Finset.exists_subset_card_eq (by omega : r ≤ U'.card)
  have hUT : U ⊆ T := hUU'.trans hU'T
  have hUH : U ⊆ H := hUT.trans hTH
  have hU_edge50 : 50 * (G.induce (U : Set V)).edgeSet.ncard ≤ 4 * r ^ 2 := by
    have hmono := edge_ncard_mono G hUU'
    have hsq : T.card ^ 2 = 4 * r ^ 2 := by rw [hT_card]; ring
    omega
  have hS_card : (H \ U).card = m := by
    have hs := Finset.card_sdiff_add_card_eq_card hUH; omega
  have hS_gt : Fintype.card V ^ 2 < 50 * (G.induce ((H \ U : Finset V) : Set V)).edgeSet.ncard := by
    apply hbad ((H \ U : Finset V) : Set V)
    rw [Set.ncard_coe_finset, hS_card]; omega
  have hdel : (G.induce ((H \ U : Finset V) : Set V)).edgeSet.ncard +
      (∑ u ∈ U, (H.filter (G.Adj u)).card) =
      (G.induce (H : Set V)).edgeSet.ncard + (G.induce (U : Set V)).edgeSet.ncard := by
    suffices h2 : 2 * (G.induce ((H \ U : Finset V) : Set V)).edgeSet.ncard +
        2 * (∑ u ∈ U, (H.filter (G.Adj u)).card) =
        2 * (G.induce (H : Set V)).edgeSet.ncard + 2 * (G.induce (U : Set V)).edgeSet.ncard by omega
    rw [two_mul_edge_ncard, two_mul_edge_ncard, two_mul_edge_ncard]
    have hd : Disjoint U (H \ U) := Finset.disjoint_sdiff
    have hu : U ∪ (H \ U) = H := Finset.union_sdiff_of_subset hUH
    have hsplit : ∀ x : V, (H.filter (G.Adj x)).card =
        (U.filter (G.Adj x)).card + ((H \ U).filter (G.Adj x)).card := fun x => by
      conv_lhs => rw [← hu]
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
    have hH_sum : ∑ x ∈ H, (H.filter (G.Adj x)).card =
        (∑ u ∈ U, (H.filter (G.Adj u)).card) + (∑ v ∈ H \ U, (H.filter (G.Adj v)).card) := by
      rw [← Finset.sum_union hd, hu]
    have hS_sum : ∑ v ∈ H \ U, (H.filter (G.Adj v)).card =
        (∑ v ∈ H \ U, (U.filter (G.Adj v)).card) + (∑ v ∈ H \ U, ((H \ U).filter (G.Adj v)).card) := by
      simp_rw [hsplit, Finset.sum_add_distrib]
    have hU_sum : ∑ u ∈ U, (H.filter (G.Adj u)).card =
        (∑ u ∈ U, (U.filter (G.Adj u)).card) + (∑ u ∈ U, ((H \ U).filter (G.Adj u)).card) := by
      simp_rw [hsplit, Finset.sum_add_distrib]
    have hcross := sum_filter_adj_comm G (H \ U) U
    omega
  refine ⟨U, hUT, hU_card, hU_edge50, ?_⟩
  omega

/- ### Part 4: Proof of Structural Invariant 4 (Universal Tight-Extension Crossing Bound) -/

omit [Fintype V] in
private lemma edge_ncard_insert (G : SimpleGraph V) (W : Finset V) (p : V) (hp : p ∉ W) :
    (G.induce ((insert p W : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (W : Set V)).edgeSet.ncard + (W.filter (G.Adj p)).card := by
  classical
  suffices h2 : 2 * (G.induce ((insert p W : Finset V) : Set V)).edgeSet.ncard =
      2 * (G.induce (W : Set V)).edgeSet.ncard + 2 * (W.filter (G.Adj p)).card by omega
  rw [two_mul_edge_ncard, two_mul_edge_ncard, Finset.sum_insert hp]
  have hp_not_adj : ¬ G.Adj p p := G.loopless.irrefl p
  have hp_term : ((insert p W).filter (G.Adj p)).card = (W.filter (G.Adj p)).card := by
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hv, hadj⟩; exact absurd hadj hp_not_adj; exact ⟨hv, hadj⟩
    · rintro ⟨hv, hadj⟩; exact ⟨Or.inr hv, hadj⟩
  have hW_term : ∑ u ∈ W, ((insert p W).filter (G.Adj u)).card =
      (∑ u ∈ W, (W.filter (G.Adj u)).card) + (W.filter (G.Adj p)).card := by
    have hsplit : ∀ u ∈ W, ((insert p W).filter (G.Adj u)).card =
        (W.filter (G.Adj u)).card + (if G.Adj p u then 1 else 0) := by
      intro u _
      by_cases hadj : G.Adj p u
      · have h1 : (insert p W).filter (G.Adj u) = insert p (W.filter (G.Adj u)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hv, h⟩; exact Or.inl rfl; exact Or.inr ⟨hv, h⟩
          · rintro (rfl | ⟨hv, h⟩); exact ⟨Or.inl rfl, hadj.symm⟩; exact ⟨Or.inr hv, h⟩
        rw [h1, Finset.card_insert_of_notMem (fun h => hp (Finset.mem_filter.mp h).1), if_pos hadj]
      · have h1 : (insert p W).filter (G.Adj u) = W.filter (G.Adj u) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hv, h⟩; exact absurd h.symm hadj; exact ⟨hv, h⟩
          · rintro ⟨hv, h⟩; exact ⟨Or.inr hv, h⟩
        rw [h1, if_neg hadj, add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.card_filter]
  omega

omit [Fintype V] in
private lemma deg_insert_of_ne (G : SimpleGraph V) (W : Finset V) (p x : V) (hp : p ∉ W) :
    ((insert p W).filter (G.Adj x)).card =
      (W.filter (G.Adj x)).card + (if G.Adj x p then 1 else 0) := by
  classical
  by_cases hadj : G.Adj x p
  · have h1 : (insert p W).filter (G.Adj x) = insert p (W.filter (G.Adj x)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, h⟩; exact Or.inl rfl; exact Or.inr ⟨hv, h⟩
      · rintro (rfl | ⟨hv, h⟩); exact ⟨Or.inl rfl, hadj⟩; exact ⟨Or.inr hv, h⟩
    rw [h1, Finset.card_insert_of_notMem (fun h => hp (Finset.mem_filter.mp h).1), if_pos hadj]
  · have h1 : (insert p W).filter (G.Adj x) = W.filter (G.Adj x) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, h⟩; exact absurd h hadj; exact ⟨hv, h⟩
      · rintro ⟨hv, h⟩; exact ⟨Or.inr hv, h⟩
    rw [h1, if_neg hadj, add_zero]

private lemma inv4_tight_extensions (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (k lam m : ℕ) (hlam_pos : 1 ≤ lam) (hk_lt : k + 1 ≤ Fintype.card V)
    (W : Finset V) (hW_card : W.card + 1 = k)
    (hmin : ∀ T : Finset V, T.card = k → m ≤ (G.induce (T : Set V)).edgeSet.ncard)
    (hlam_min : ∀ T : Finset V, T.card = k →
      (G.induce (T : Set V)).edgeSet.ncard = m → ∀ u ∈ T, lam ≤ (T.filter (G.Adj u)).card)
    (hW_edge : (G.induce (W : Set V)).edgeSet.ncard + lam = m) :
    (Fintype.card V - k + 1) * lam + (Fintype.card V - k - 1) ≤
      ∑ p ∈ Finset.univ \ W, (W.filter (G.Adj p)).card := by
  classical
  let Out := Finset.univ \ W
  let Tight := Out.filter (fun p => (W.filter (G.Adj p)).card = lam)
  have hTight_sub : Tight ⊆ Out := Finset.filter_subset _ _
  have hOut_card : Out.card = Fintype.card V - W.card := by
    dsimp only [Out]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hge_out : ∀ p ∈ Out, lam ≤ (W.filter (G.Adj p)).card := by
    intro p hp
    have hp_not : p ∉ W := (Finset.mem_sdiff.mp hp).2
    have hle := hmin (insert p W) (by rw [Finset.card_insert_of_notMem hp_not]; omega)
    rw [edge_ncard_insert G W p hp_not] at hle; omega
  have hTight_adj : ∀ p ∈ Tight, ∀ q ∈ Tight, p ≠ q → G.Adj p q := by
    intro p hp q hq hpq
    by_contra hadj
    simp only [Tight, Out, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp hq
    obtain ⟨hp_not, hp_deg⟩ := hp
    obtain ⟨hq_not, hq_deg⟩ := hq
    have hno : ∀ w ∈ W, ¬ G.Adj p w := by
      intro w hw hpw
      let a : ℕ := if G.Adj w p then 1 else 0
      let b : ℕ := if G.Adj w q then 1 else 0
      let d : ℕ := (W.filter (G.Adj w)).card
      have hWp_c : (insert p W).card = k := by rw [Finset.card_insert_of_notMem hp_not]; omega
      have hWp_e : (G.induce ((insert p W : Finset V) : Set V)).edgeSet.ncard = m := by
        rw [edge_ncard_insert G W p hp_not, hp_deg, hW_edge]
      have hWq_c : (insert q W).card = k := by rw [Finset.card_insert_of_notMem hq_not]; omega
      have hWq_e : (G.induce ((insert q W : Finset V) : Set V)).edgeSet.ncard = m := by
        rw [edge_ncard_insert G W q hq_not, hq_deg, hW_edge]
      have hlam_a : lam ≤ d + a := by
        have h := hlam_min (insert p W) hWp_c hWp_e w (Finset.mem_insert_of_mem hw)
        rw [deg_insert_of_ne G W p w hp_not] at h; exact h
      have hlam_b : lam ≤ d + b := by
        have h := hlam_min (insert q W) hWq_c hWq_e w (Finset.mem_insert_of_mem hw)
        rw [deg_insert_of_ne G W q w hq_not] at h; exact h
      let W' := W.erase w
      have hp_not' : p ∉ W' := fun h => hp_not (Finset.mem_of_mem_erase h)
      have hq_not' : q ∉ insert p W' := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hpq.symm, fun h => hq_not (Finset.mem_of_mem_erase h)⟩
      let C := insert q (insert p W')
      have hC_min : m ≤ (G.induce (C : Set V)).edgeSet.ncard := by
        apply hmin C
        dsimp only [C, W']
        rw [Finset.card_insert_of_notMem hq_not', Finset.card_insert_of_notMem hp_not', Finset.card_erase_of_mem hw]
        have : 1 ≤ W.card := Finset.card_pos.mpr ⟨w, hw⟩; omega
      have hC_e : (G.induce (C : Set V)).edgeSet.ncard =
          (G.induce (W' : Set V)).edgeSet.ncard + (W'.filter (G.Adj p)).card +
          ((insert p W').filter (G.Adj q)).card := by
        dsimp only [C]; rw [edge_ncard_insert G (insert p W') q hq_not', edge_ncard_insert G W' p hp_not']
      have hW'_e : (G.induce (W' : Set V)).edgeSet.ncard + d = (G.induce (W : Set V)).edgeSet.ncard := by
        have hins := edge_ncard_insert G (W.erase w) w (Finset.notMem_erase w W)
        rw [Finset.insert_erase hw] at hins
        have hdeg : ((W.erase w).filter (G.Adj w)).card = d := by
          congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hv⟩, h⟩ => ⟨hv, h⟩, fun ⟨hv, h⟩ => ⟨⟨h.ne.symm, hv⟩, h⟩⟩
        dsimp only [W']; omega
      have hdp : (W'.filter (G.Adj p)).card + a = lam := by
        have h := deg_insert_of_ne G (W.erase w) w p (Finset.notMem_erase w W)
        rw [Finset.insert_erase hw] at h
        have hsym : (if G.Adj p w then 1 else 0) = a := by
          dsimp only [a]; by_cases h' : G.Adj p w
          · simp [h', h'.symm]
          · have h'' : ¬ G.Adj w p := fun h1 => h' h1.symm; simp [h', h'']
        dsimp only [W']; omega
      have hdq : ((insert p W').filter (G.Adj q)).card + b = lam := by
        rw [deg_insert_of_ne G W' p q hp_not', if_neg (fun h => hadj h.symm), add_zero]
        have h := deg_insert_of_ne G (W.erase w) w q (Finset.notMem_erase w W)
        rw [Finset.insert_erase hw] at h
        have hsym : (if G.Adj q w then 1 else 0) = b := by
          dsimp only [b]; by_cases h' : G.Adj q w
          · simp [h', h'.symm]
          · have h'' : ¬ G.Adj w q := fun h1 => h' h1.symm; simp [h', h'']
        dsimp only [W']; omega
      have ha1 : a = 1 := by dsimp only [a]; rw [if_pos hpw.symm]
      omega
    have hemp : W.filter (G.Adj p) = ∅ := by rw [Finset.filter_eq_empty_iff]; exact hno
    rw [hemp, Finset.card_empty] at hp_deg; omega
  have hTight_le2 : Tight.card ≤ 2 := by
    by_contra hgt
    obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ Tight.card)
    have hcl : G.IsNClique 3 S3 := by
      rw [SimpleGraph.isNClique_iff]
      exact ⟨fun x hx y hy hxy => hTight_adj x (hS3_sub hx) y (hS3_sub hy) hxy, hS3_card⟩
    exact htf S3 hcl
  have hStrict_card : (Out \ Tight).card = Out.card - Tight.card := by
    have hu := Finset.card_sdiff_add_card_eq_card hTight_sub; omega
  have hsplit : ∑ p ∈ Out, (W.filter (G.Adj p)).card =
      Tight.card * lam + ∑ p ∈ Out \ Tight, (W.filter (G.Adj p)).card := by
    have hu : ∑ p ∈ Out, (W.filter (G.Adj p)).card =
        (∑ p ∈ Tight, (W.filter (G.Adj p)).card) + ∑ p ∈ Out \ Tight, (W.filter (G.Adj p)).card := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff (s := Tight) (t := Out)),
        Finset.union_sdiff_of_subset hTight_sub]
    rw [hu]; congr 1
    have hconst : ∀ p ∈ Tight, (W.filter (G.Adj p)).card = lam := fun p hp => (Finset.mem_filter.mp hp).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hStrict_sum : (Out \ Tight).card * (lam + 1) ≤ ∑ p ∈ Out \ Tight, (W.filter (G.Adj p)).card := by
    calc (Out \ Tight).card * (lam + 1) = ∑ _p ∈ Out \ Tight, (lam + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ Out \ Tight, (W.filter (G.Adj p)).card := Finset.sum_le_sum (fun p hp => by
          rw [Finset.mem_sdiff] at hp
          have h1 := hge_out p hp.1
          have h2 : (W.filter (G.Adj p)).card ≠ lam := fun heq => hp.2 (Finset.mem_filter.mpr ⟨hp.1, heq⟩)
          omega)
  have hFinal : Out.card * lam + (Out.card - 2) ≤ Tight.card * lam + (Out.card - Tight.card) * (lam + 1) := by
    have hle : Tight.card ≤ Out.card := Finset.card_le_card hTight_sub
    have h1 : Tight.card * lam + (Out.card - Tight.card) * (lam + 1) = Out.card * lam + (Out.card - Tight.card) := by
      zify [hle]; ring
    omega
  have hOut_eq1 : Out.card = Fintype.card V - k + 1 := by omega
  have hOut_eq2 : Out.card - 2 = Fintype.card V - k - 1 := by omega
  rw [hOut_eq2, hOut_eq1] at hFinal
  rw [hStrict_card, hOut_eq1] at hStrict_sum
  change (Fintype.card V - k + 1) * lam + (Fintype.card V - k - 1) ≤ ∑ p ∈ Out, (W.filter (G.Adj p)).card
  rw [hsplit]; omega

end Helpers

/-- **Main Reduction Theorem (`Erdos128.erdos_128.R4.H2.R1`):** -/
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R4.H2 := by
  classical
  intro h1 h2 V _ G hTF hEven hSub hDiam2 hAlpha hNbr hLowDeg hBad
  have hi2 := inv2_diam2_uncovered G hTF hDiam2 hAlpha
  have hi3 := inv3_donor_degree G hSub hBad
  have hi4 := inv4_tight_extensions G hTF
  by_cases h3col : G.Colorable 3
  · exact h1 V G hTF hEven hSub hDiam2 hAlpha hNbr hLowDeg hBad h3col hi2 hi3 hi4
  · exact h2 V G hTF hEven hSub hDiam2 hAlpha hNbr hLowDeg hBad h3col hi2 hi3 hi4

end OMA.R_Erdos128_erdos_128_R4_H2_R1
