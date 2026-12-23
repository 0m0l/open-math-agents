import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1

/-! Split the even regular bipartite problem by how many cross edges are missing at each vertex. -/

open Finset SimpleGraph LinearArboricityConjecture

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1

/-- The complete bipartite and complete-minus-matching orders. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    2 ≤ k → (Fintype.card V = 4*k ∨ Fintype.card V = 4*k+2) →
    G.Connected → G.IsBipartite → (∀ v, G.degree v = 2*k) →
      HasLinearForestDecomposition G (k+1)

/-- Two missing cross edges per vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    2 ≤ k → Fintype.card V = 4*k+4 →
    G.Connected → G.IsBipartite → (∀ v, G.degree v = 2*k) →
      HasLinearForestDecomposition G (k+1)

/-- At least three missing cross edges per vertex. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    2 ≤ k → 4*k+6 ≤ Fintype.card V →
    G.Connected → G.IsBipartite → (∀ v, G.degree v = 2*k) →
      HasLinearForestDecomposition G (k+1)

private theorem balanced_cardinality (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) (hV : 0 < Fintype.card V)
    (hb : G.IsBipartite) (hr : ∀ v, G.degree v = d) :
    ∃ sides : ℕ, d ≤ sides ∧ Fintype.card V = 2*sides := by
  classical
  obtain ⟨s,t,hs⟩ := hb.exists_isBipartiteWith
  have ht : t = sᶜ := by
    ext v
    constructor
    · intro hv
      exact hs.disjoint.subset_compl_left hv
    · intro hn
      obtain ⟨w,hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hr]; exact hd)
      rcases hs.mem_of_adj hw with h|h
      · exact (hn h.1).elim
      · exact h.1
  subst t
  have hb' : G.IsBipartiteWith (↑s.toFinset : Set V) (↑(sᶜ : Set V).toFinset : Set V) := by
    simpa only [Set.coe_toFinset] using hs
  have he := G.isBipartiteWith_sum_degrees_eq hb'
  simp only [hr,sum_const,Nat.nsmul_eq_mul] at he
  have hsame : s.toFinset.card = (sᶜ : Set V).toFinset.card := Nat.eq_of_mul_eq_mul_right hd he
  have hcomp : (sᶜ : Set V).toFinset.card = Fintype.card V - s.toFinset.card := by
    rw [show (sᶜ : Set V).toFinset = s.toFinsetᶜ by ext v; simp,card_compl]
  have hl : s.toFinset.card ≤ Fintype.card V := card_le_univ _
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hV
  obtain ⟨w,hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hr]; exact hd)
  have ht_mem : ∃ x : V, x ∈ (sᶜ : Set V).toFinset := by
    rcases hs.mem_of_adj hw with h|h
    · exact ⟨w,Set.mem_toFinset.mpr h.2⟩
    · exact ⟨v,Set.mem_toFinset.mpr h.1⟩
  obtain ⟨x,hx⟩ := ht_mem
  have hbound := G.isBipartiteWith_degree_le' hb' hx
  rw [hr] at hbound
  exact ⟨s.toFinset.card,hbound,by omega⟩

theorem main : H1 → H2 → H3 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 V _ G _ k hk hsize hconn hbi hreg
  obtain ⟨m,hm,he⟩ := balanced_cardinality V G (by omega) (by omega) hbi hreg
  by_cases hdense : Fintype.card V ≤ 4*k+2
  · exact h1 V G k hk (by omega) hconn hbi hreg
  · by_cases htwo : Fintype.card V = 4*k+4
    · exact h2 V G k hk htwo hconn hbi hreg
    · exact h3 V G k hk (by omega) hconn hbi hreg

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1
