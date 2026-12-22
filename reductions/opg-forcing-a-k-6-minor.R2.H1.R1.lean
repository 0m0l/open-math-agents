import OMAReductions.R_opg_forcing_a_k_6_minor_R2

namespace OMA.R_opg_forcing_a_k_6_minor_R2_H1_R1

open OMA.S_opg_forcing_a_k_6_minor

/-- 7-regular graphs of order `≥ 20` (including the tight extremal case `|V| = 20`, `|E| = 70`):
every finite 7-regular graph on at least `20` vertices contains a `K_6`-minor. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    20 ≤ Fintype.card V → (∀ v, G.degree v = 7) → HasCompleteMinor G 6

/-- Non-regular graphs of order `≥ 21` with minimum degree `≥ 7`, at least `20` vertices of
degree `7`, at least one vertex of degree `≥ 8`, and `|E| ≤ 4|V| - 10`:
every such graph contains a `K_6`-minor. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    21 ≤ Fintype.card V →
    (∀ v, 7 ≤ G.degree v) →
    (∃ v, 8 ≤ G.degree v) →
    20 ≤ (Finset.univ.filter fun v : V => G.degree v = 7).card →
    7 * Fintype.card V < 2 * G.edgeFinset.card →
    G.edgeFinset.card ≤ 4 * Fintype.card V - 10 →
    HasCompleteMinor G 6

section

/-- Handshaking lower bound with degree-7 excess counting:
if `∀ v, 7 ≤ deg(v)` and `|E| ≤ 4|V| - 10`, then at least `20` vertices have degree exactly `7`,
and in particular `20 ≤ |V|`. -/
private lemma card_deg_seven_ge_twenty {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin7 : ∀ v : V, 7 ≤ G.degree v)
    (hedge : G.edgeFinset.card ≤ 4 * Fintype.card V - 10) :
    20 ≤ (Finset.univ.filter fun v : V => G.degree v = 7).card ∧ 20 ≤ Fintype.card V := by
  classical
  let S7 : Finset V := Finset.univ.filter fun v : V => G.degree v = 7
  let S8 : Finset V := Finset.univ.filter fun v : V => ¬ G.degree v = 7
  have hpart : S7.card + S8.card = Fintype.card V := by
    have hdisj : Disjoint S7 S8 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : S7 ∪ S8 = Finset.univ := Finset.filter_union_filter_not_eq _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hsum_split : (∑ v : V, G.degree v) = (∑ v ∈ S7, G.degree v) + (∑ v ∈ S8, G.degree v) := by
    simpa [S7, S8] using (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun v : V => G.degree v = 7) (f := fun v : V => G.degree v)).symm
  have hS7_sum : (∑ v ∈ S7, G.degree v) = 7 * S7.card := by
    calc
      (∑ v ∈ S7, G.degree v) = ∑ _v ∈ S7, 7 := by
        refine Finset.sum_congr rfl ?_
        intro v hv
        exact (Finset.mem_filter.mp hv).2
      _ = 7 * S7.card := by simp [mul_comm]
  have hS8_sum : 8 * S8.card ≤ ∑ v ∈ S8, G.degree v := by
    calc
      8 * S8.card = ∑ _v ∈ S8, 8 := by simp [mul_comm]
      _ ≤ ∑ v ∈ S8, G.degree v := by
        refine Finset.sum_le_sum ?_
        intro v hv
        have hne : G.degree v ≠ 7 := (Finset.mem_filter.mp hv).2
        have hge := hmin7 v
        omega
  have hshake : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hS7_le : S7.card ≤ Fintype.card V := by omega
  have h20_S7 : 20 ≤ S7.card := by omega
  exact ⟨h20_S7, le_trans h20_S7 hS7_le⟩

/-- Strict excess lemma: if `∀ v, 7 ≤ deg(v)` and `∃ v, 8 ≤ deg(v)`, then `7 * |V| < 2 * |E|`. -/
private lemma seven_mul_card_lt_twice_edges {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin7 : ∀ v : V, 7 ≤ G.degree v)
    (hex8 : ∃ v : V, 8 ≤ G.degree v) :
    7 * Fintype.card V < 2 * G.edgeFinset.card := by
  rcases hex8 with ⟨v0, hv0⟩
  have hshake : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hstrict : (∑ _v : V, 7) < ∑ v : V, G.degree v := by
    refine Finset.sum_lt_sum (fun v _ => hmin7 v) ⟨v0, Finset.mem_univ v0, by omega⟩
  have hconst : (∑ _v : V, 7) = 7 * Fintype.card V := by simp [mul_comm]
  omega

end

theorem main : H1 → H2 → OMA.R_opg_forcing_a_k_6_minor_R2.H1 := by
  intro h1 h2 V _ _ G _ hmin7 hedge
  rcases card_deg_seven_ge_twenty G hmin7 hedge with ⟨hS7, hcard20⟩
  by_cases hreg : ∀ v : V, G.degree v = 7
  · exact h1 V G hcard20 hreg
  · push Not at hreg
    rcases hreg with ⟨v0, hv0⟩
    have hex8 : ∃ v : V, 8 ≤ G.degree v := ⟨v0, by have := hmin7 v0; omega⟩
    have hstrict := seven_mul_card_lt_twice_edges G hmin7 hex8
    have hcard21 : 21 ≤ Fintype.card V := by omega
    exact h2 V G hcard21 hmin7 hex8 hS7 hstrict hedge

end OMA.R_opg_forcing_a_k_6_minor_R2_H1_R1
