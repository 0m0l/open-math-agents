import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1

/-!
# Reduction of `opg-uniquely-hamiltonian-graphs.R1.H4.R1.H2`

Proves unconditionally for Sheehan's 4-regular conjecture:
1. Every 4-regular graph with a Hamilton cycle has `5 ≤ Fintype.card V` (`4 = degree v < |V|`).
2. The `Fintype.card V = 5` case (`G = K_5`) holds unconditionally: fixing any bijection
   `e : Fin 5 ≃ V`, the pentagon cycle `e 0 → e 1 → e 2 → e 3 → e 4 → e 0` and the star-pentagram
   cycle `e 0 → e 2 → e 4 → e 1 → e 3 → e 0` are two Hamilton cycles of `G` with distinct edge sets
   (`s(e 0, e 1)` belongs to the first and not the second), so at least one differs from any given
   Hamilton cycle `c`.

Splits the remaining `6 ≤ Fintype.card V` 4-regular graphs by bipartiteness:
- `H1`: bipartite 4-regular graphs (`G.Colorable 2`, forcing `Even (Fintype.card V)` and `8 ≤ |V|`),
  and
- `H2`: non-bipartite 4-regular graphs (`¬ G.Colorable 2`, `6 ≤ Fintype.card V`).
-/

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1_H2_R1

open OMA.S_opg_uniquely_hamiltonian_graphs

private lemma adj_iff_ne_of_reg4_card5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (h5 : Fintype.card V = 5) (a b : V) :
    G.Adj a b ↔ a ≠ b := by
  constructor
  · exact G.ne_of_adj
  · intro hab
    have hsub : G.neighborFinset a ⊆ Finset.univ.erase a := by
      intro w hw
      exact Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G a w).mp hw)).symm, Finset.mem_univ w⟩
    have hcard : (G.neighborFinset a).card = (Finset.univ.erase a).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg a,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, h5]
    have hEq : G.neighborFinset a = Finset.univ.erase a :=
      Finset.eq_of_subset_of_card_le hsub hcard.ge
    have hb : b ∈ G.neighborFinset a := by
      rw [hEq]
      exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    exact (SimpleGraph.mem_neighborFinset G a b).mp hb

private lemma mk_five_ham {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcomp : ∀ a b : V, G.Adj a b ↔ a ≠ b)
    (x₀ x₁ x₂ x₃ x₄ : V)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h04 : x₀ ≠ x₄)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (hcov : ∀ w : V, w = x₀ ∨ w = x₁ ∨ w = x₂ ∨ w = x₃ ∨ w = x₄) :
    let d : G.Walk x₀ x₀ :=
      .cons ((hcomp x₀ x₁).mpr h01)
        (.cons ((hcomp x₁ x₂).mpr h12)
          (.cons ((hcomp x₂ x₃).mpr h23)
            (.cons ((hcomp x₃ x₄).mpr h34)
              (.cons ((hcomp x₄ x₀).mpr h04.symm) .nil))))
    IsHamiltonCycle G d ∧
      d.edges.toFinset = {s(x₀, x₁), s(x₁, x₂), s(x₂, x₃), s(x₃, x₄), s(x₄, x₀)} := by
  intro d
  have hsupp : d.support = [x₀, x₁, x₂, x₃, x₄, x₀] := rfl
  have hedges : d.edges = [s(x₀, x₁), s(x₁, x₂), s(x₂, x₃), s(x₃, x₄), s(x₄, x₀)] := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [hedges]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        Sym2.eq_iff, List.nodup_nil, and_true]
      tauto
    · intro hnil
      have hlen := congrArg SimpleGraph.Walk.length hnil
      simp [d] at hlen
    · rw [hsupp]
      simp only [List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true]
      tauto
  · intro w
    rw [hsupp]
    rcases hcov w with rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [hedges]
    simp

private lemma case_card_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (h5 : Fintype.card V = 5)
    (v : V) (c : G.Walk v v) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset := by
  have hcomp : ∀ a b : V, G.Adj a b ↔ a ≠ b := adj_iff_ne_of_reg4_card5 hreg h5
  let e : Fin 5 ≃ V := (Fintype.equivFinOfCardEq h5).symm
  have hne : ∀ i j : Fin 5, i ≠ j → e i ≠ e j := fun i j hij h => hij (e.injective h)
  have hcov : ∀ w : V, w = e 0 ∨ w = e 1 ∨ w = e 2 ∨ w = e 3 ∨ w = e 4 := by
    intro w
    have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
    rw [hw]
    generalize e.symm w = k
    fin_cases k <;> simp
  have hd1 := mk_five_ham hcomp (e 0) (e 1) (e 2) (e 3) (e 4)
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 0 4 (by decide))
    (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 1 4 (by decide))
    (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 3 4 (by decide)) hcov
  have hd2 := mk_five_ham hcomp (e 0) (e 2) (e 4) (e 1) (e 3)
    (hne 0 2 (by decide)) (hne 0 4 (by decide)) (hne 0 1 (by decide)) (hne 0 3 (by decide))
    (hne 2 4 (by decide)) (hne 2 1 (by decide)) (hne 2 3 (by decide))
    (hne 4 1 (by decide)) (hne 4 3 (by decide)) (hne 1 3 (by decide))
    (fun w => by rcases hcov w with rfl | rfl | rfl | rfl | rfl <;> tauto)
  let d₁ : G.Walk (e 0) (e 0) :=
    .cons ((hcomp (e 0) (e 1)).mpr (hne 0 1 (by decide)))
      (.cons ((hcomp (e 1) (e 2)).mpr (hne 1 2 (by decide)))
        (.cons ((hcomp (e 2) (e 3)).mpr (hne 2 3 (by decide)))
          (.cons ((hcomp (e 3) (e 4)).mpr (hne 3 4 (by decide)))
            (.cons ((hcomp (e 4) (e 0)).mpr (hne 0 4 (by decide)).symm) .nil))))
  let d₂ : G.Walk (e 0) (e 0) :=
    .cons ((hcomp (e 0) (e 2)).mpr (hne 0 2 (by decide)))
      (.cons ((hcomp (e 2) (e 4)).mpr (hne 2 4 (by decide)))
        (.cons ((hcomp (e 4) (e 1)).mpr (hne 4 1 (by decide)))
          (.cons ((hcomp (e 1) (e 3)).mpr (hne 1 3 (by decide)))
            (.cons ((hcomp (e 3) (e 0)).mpr (hne 0 3 (by decide)).symm) .nil))))
  have hdiff : d₁.edges.toFinset ≠ d₂.edges.toFinset := by
    intro heq
    have hmem1 : s(e 0, e 1) ∈ d₁.edges.toFinset := by
      rw [hd1.2]; simp
    rw [heq, hd2.2] at hmem1
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, e.injective.eq_iff] at hmem1
    revert hmem1
    decide
  by_cases hEq : d₁.edges.toFinset = c.edges.toFinset
  · exact ⟨e 0, d₂, hd2.1, fun h => hdiff (hEq.trans h.symm)⟩
  · exact ⟨e 0, d₁, hd1.1, hEq⟩

/-- Bipartite 4-regular graphs on `6 ≤ Fintype.card V` vertices are not uniquely Hamiltonian. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → G.Colorable 2 → G.IsRegularOfDegree 4 →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

/-- Non-bipartite 4-regular graphs on `6 ≤ Fintype.card V` vertices are not uniquely Hamiltonian. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → ¬ G.Colorable 2 → G.IsRegularOfDegree 4 →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 → OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1.H2 := by
  intro hbip hnonbip V _ _ G _ hreg v c hc
  have h5 : 5 ≤ Fintype.card V := by
    have hlt := G.degree_lt_card_verts v
    rw [hreg v] at hlt
    omega
  by_cases hcard5 : Fintype.card V = 5
  · exact case_card_five G hreg hcard5 v c
  · have h6 : 6 ≤ Fintype.card V := by omega
    by_cases hcol : G.Colorable 2
    · exact hbip V G h6 hcol hreg v c hc
    · exact hnonbip V G h6 hcol hreg v c hc

end OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1_H2_R1
