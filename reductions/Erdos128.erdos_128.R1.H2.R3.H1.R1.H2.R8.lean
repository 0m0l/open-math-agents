import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1

-- Reduction Erdos128.erdos_128.R1.H2.R3.H1.R1.H2.R8 of step Erdos128.erdos_128.R1.H2.R3.H1.R1.H2
-- Credit: @faddat
--
-- High-degree discharge. In a triangle-free graph the neighborhood of v is independent.
-- If 11 * n ≤ 24 * deg(v) and 2 * deg(v) + 1 < n, pad that neighborhood up to n / 2.
-- The padded set S satisfies 25 * (internal degree sum) ≤ n ^ 2, by the product bound
-- (n / 2 - deg) * (n / 2 + deg - 1) and a nonnegative polynomial certificate.
-- The remaining hypotheses keep every degree strictly below 11 * n / 24 and split on
-- whether the graph has at most n ^ 2 / 12 edges.

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R8

open Finset

-- Low maximum degree, at most n^2/12 edges.
def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    (∀ v : V, 24 * (G.neighborFinset v).card < 11 * Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    12 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

-- Low maximum degree, more than n^2/12 edges.
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    (∀ v : V, 24 * (G.neighborFinset v).card < 11 * Fintype.card V) →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

lemma mul_pad_even (A U : ℕ) :
    4 * (A + 12 * U) ^ 2 + 25 * U =
      25 * U * (2 * A + 23 * U) + (4 * A ^ 2 + 46 * U * A + U ^ 2 + 25 * U) := by
  ring

lemma pad_even (A U : ℕ) (_hU : 1 ≤ U) :
    25 * U * (2 * A + 23 * U - 1) ≤ 4 * (A + 12 * U) ^ 2 := by
  have hpos : 1 ≤ 2 * A + 23 * U := by omega
  have hsplit : 2 * A + 23 * U = (2 * A + 23 * U - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  have hEq : 4 * (A + 12 * U) ^ 2 =
      25 * U * (2 * A + 23 * U - 1) + (4 * A ^ 2 + 46 * U * A + U ^ 2 + 25 * U) := by
    apply Nat.add_right_cancel (m := 25 * U)
    calc
      4 * (A + 12 * U) ^ 2 + 25 * U
          = 25 * U * (2 * A + 23 * U) + (4 * A ^ 2 + 46 * U * A + U ^ 2 + 25 * U) := mul_pad_even A U
      _ = 25 * U * ((2 * A + 23 * U - 1) + 1) + (4 * A ^ 2 + 46 * U * A + U ^ 2 + 25 * U) := by
        conv_lhs => rw [hsplit]
      _ = 25 * U * (2 * A + 23 * U - 1) + 25 * U + (4 * A ^ 2 + 46 * U * A + U ^ 2 + 25 * U) := by
        ring
      _ = (25 * U * (2 * A + 23 * U - 1) + (4 * A ^ 2 + 46 * U * A + U ^ 2 + 25 * U)) + 25 * U := by
        ring
  rw [hEq]
  exact Nat.le_add_right _ _

lemma mul_pad_odd (K U : ℕ) :
    (2 * K + 24 * U + 1) ^ 2 + 25 * U =
      25 * U * (2 * K + 23 * U) + (4 * K ^ 2 + 46 * K * U + 4 * K + U ^ 2 + 73 * U + 1) := by
  ring

lemma pad_odd (K U : ℕ) (_hU : 1 ≤ U) :
    25 * U * (2 * K + 23 * U - 1) ≤ (2 * K + 24 * U + 1) ^ 2 := by
  have hpos : 1 ≤ 2 * K + 23 * U := by omega
  have hsplit : 2 * K + 23 * U = (2 * K + 23 * U - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  have hEq : (2 * K + 24 * U + 1) ^ 2 =
      25 * U * (2 * K + 23 * U - 1) +
        (4 * K ^ 2 + 46 * K * U + 4 * K + U ^ 2 + 73 * U + 1) := by
    apply Nat.add_right_cancel (m := 25 * U)
    calc
      (2 * K + 24 * U + 1) ^ 2 + 25 * U
          = 25 * U * (2 * K + 23 * U) + (4 * K ^ 2 + 46 * K * U + 4 * K + U ^ 2 + 73 * U + 1) :=
            mul_pad_odd K U
      _ = 25 * U * ((2 * K + 23 * U - 1) + 1) +
            (4 * K ^ 2 + 46 * K * U + 4 * K + U ^ 2 + 73 * U + 1) := by
        conv_lhs => rw [hsplit]
      _ = 25 * U * (2 * K + 23 * U - 1) + 25 * U +
            (4 * K ^ 2 + 46 * K * U + 4 * K + U ^ 2 + 73 * U + 1) := by ring
      _ = (25 * U * (2 * K + 23 * U - 1) +
            (4 * K ^ 2 + 46 * K * U + 4 * K + U ^ 2 + 73 * U + 1)) + 25 * U := by ring
  rw [hEq]
  exact Nat.le_add_right _ _

lemma pad_nat (n d : ℕ) (hsmall : 2 * d + 1 < n) (hbig : 11 * n ≤ 24 * d) :
    25 * (n / 2 - d) * (n / 2 + d - 1) ≤ n ^ 2 := by
  set s := n / 2
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  have hdiv : n = 2 * s + n % 2 := (Nat.div_add_mod n 2).symm
  have hds : d ≤ s := by omega
  set U := s - d
  have hUs : s = U + d := (Nat.sub_add_cancel hds).symm
  have hU1 : 1 ≤ U := by omega
  rcases hmod with h0 | h1
  · have hn : n = 2 * s := by omega
    have hAle : 11 * s ≤ 12 * d := by omega
    set A := 12 * d - 11 * s
    have hAc : A + 11 * s = 12 * d := Nat.sub_add_cancel hAle
    have hdA : d = A + 11 * U := by omega
    have hsA : s = A + 12 * U := by omega
    have hform : s + d - 1 = 2 * A + 23 * U - 1 := by omega
    calc
      25 * (s - d) * (s + d - 1) = 25 * U * (s + d - 1) := by rw [show s - d = U from rfl]
      _ = 25 * U * (2 * A + 23 * U - 1) := by rw [hform]
      _ ≤ 4 * (A + 12 * U) ^ 2 := pad_even A U hU1
      _ = 4 * s ^ 2 := by rw [hsA]
      _ = n ^ 2 := by rw [hn]; ring
  · have hn : n = 2 * s + 1 := by omega
    have hAle : 11 * s ≤ 12 * d := by omega
    set K := 12 * d - 11 * s
    have hKc : K + 11 * s = 12 * d := Nat.sub_add_cancel hAle
    have hdK : d = K + 11 * U := by omega
    have hsK : s = K + 12 * U := by omega
    have hform : s + d - 1 = 2 * K + 23 * U - 1 := by omega
    have hnK : n = 2 * K + 24 * U + 1 := by rw [hn, hsK]; ring
    calc
      25 * (s - d) * (s + d - 1) = 25 * U * (s + d - 1) := by rw [show s - d = U from rfl]
      _ = 25 * U * (2 * K + 23 * U - 1) := by rw [hform]
      _ ≤ (2 * K + 24 * U + 1) ^ 2 := pad_odd K U hU1
      _ = n ^ 2 := by rw [hnK]

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma nbhd_indep (hcf : G.CliqueFree 3) (v : V) :
    ∀ u ∈ G.neighborFinset v, ∀ w ∈ G.neighborFinset v, ¬ G.Adj u w := by
  intro u hu w hw hadj
  have hvu : G.Adj v u := by simpa [SimpleGraph.mem_neighborFinset] using hu
  have hvw : G.Adj v w := by simpa [SimpleGraph.mem_neighborFinset] using hw
  by_cases hne : u = w
  · subst hne
    exact G.irrefl hadj
  · exact hcf {v, u, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hvu, hvw, hadj⟩)

lemma sum_le_pad (N P : Finset V) (hdisj : Disjoint N P)
    (hN : ∀ u ∈ N, ∀ w ∈ N, ¬ G.Adj u w) (hP : 1 ≤ (N ∪ P).card) :
    ∑ u ∈ N ∪ P, ((N ∪ P).filter (G.Adj u)).card ≤ P.card * (N.card + (N ∪ P).card - 1) := by
  set S := N ∪ P
  have hSN : ∀ u ∈ N, (S.filter (G.Adj u)) ⊆ P := by
    intro u hu x hx
    obtain ⟨hxS, hxA⟩ := mem_filter.mp hx
    rcases mem_union.mp hxS with hxN | hxP
    · exact (hN u hu x hxN hxA).elim
    · exact hxP
  have hSP : ∀ u ∈ P, (S.filter (G.Adj u)) ⊆ S.erase u := by
    intro u _ x hx
    obtain ⟨hxS, hxA⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨?_, hxS⟩
    intro heq
    subst heq
    exact G.irrefl hxA
  have hsumN : ∑ u ∈ N, (S.filter (G.Adj u)).card ≤ N.card * P.card := by
    calc
      ∑ u ∈ N, (S.filter (G.Adj u)).card ≤ ∑ _u ∈ N, P.card :=
        Finset.sum_le_sum fun u hu => card_le_card (hSN u hu)
      _ = N.card * P.card := by rw [Finset.sum_const, smul_eq_mul]
  have hterm : ∀ u ∈ P, (S.filter (G.Adj u)).card ≤ S.card - 1 := by
    intro u hu
    have huS : u ∈ S := mem_union.mpr (Or.inr hu)
    exact le_trans (card_le_card (hSP u hu)) (le_of_eq (card_erase_of_mem huS))
  have hsumP : ∑ u ∈ P, (S.filter (G.Adj u)).card ≤ P.card * (S.card - 1) := by
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, smul_eq_mul]
  have hsplit : ∑ u ∈ S, (S.filter (G.Adj u)).card =
      ∑ u ∈ N, (S.filter (G.Adj u)).card + ∑ u ∈ P, (S.filter (G.Adj u)).card := by
    simpa [S] using (Finset.sum_union (f := fun u => (S.filter (G.Adj u)).card) hdisj)
  have hjoin : N.card * P.card + P.card * (S.card - 1) = P.card * (N.card + (S.card - 1)) := by
    ring
  have hshift : N.card + (S.card - 1) = N.card + S.card - 1 := by omega
  calc
    ∑ u ∈ S, (S.filter (G.Adj u)).card
        = ∑ u ∈ N, (S.filter (G.Adj u)).card + ∑ u ∈ P, (S.filter (G.Adj u)).card := hsplit
    _ ≤ N.card * P.card + P.card * (S.card - 1) := Nat.add_le_add hsumN hsumP
    _ = P.card * (N.card + S.card - 1) := by rw [hjoin, hshift]

lemma half_of_high_degree (hcf : G.CliqueFree 3) (v : V)
    (hsmall : 2 * (G.neighborFinset v).card + 1 < Fintype.card V)
    (hbig : 11 * Fintype.card V ≤ 24 * (G.neighborFinset v).card) :
    ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
      25 * (∑ u ∈ S, (S.filter (G.Adj u)).card) ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V
  set d := (G.neighborFinset v).card
  set s := n / 2
  set N := G.neighborFinset v
  have hNcard : N.card = d := rfl
  have hvN : v ∉ N := G.notMem_neighborFinset_self v
  have hdiv : n = 2 * s + n % 2 := (Nat.div_add_mod n 2).symm
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  have hds : d ≤ s := by omega
  set U := s - d
  have hU1 : 1 ≤ U := by omega
  have hUs : s = U + d := (Nat.sub_add_cancel hds).symm
  have hout : (((univ : Finset V) \ N).erase v).card = n - d - 1 := by
    have hvrest : v ∈ (univ : Finset V) \ N := mem_sdiff.mpr ⟨mem_univ v, hvN⟩
    rw [card_erase_of_mem hvrest, card_sdiff_of_subset (subset_univ N), card_univ, hNcard]
  have hUle : U ≤ (((univ : Finset V) \ N).erase v).card := by
    rw [hout]
    omega
  obtain ⟨P, hPsub, hPcard⟩ := exists_subset_card_eq hUle
  have hdisj : Disjoint N P := by
    rw [Finset.disjoint_left]
    intro x hxN hxP
    have hxout : x ∈ ((univ : Finset V) \ N).erase v := hPsub hxP
    exact (mem_sdiff.mp (mem_of_mem_erase hxout)).2 hxN
  set S := N ∪ P
  have hScard : S.card = s := by
    rw [card_union_of_disjoint hdisj, hNcard, hPcard, hUs]
    omega
  have hSpos : 1 ≤ S.card := by omega
  have hsum := sum_le_pad G N P hdisj (nbhd_indep G hcf v) (by simpa [S] using hSpos)
  have hprod : P.card * (N.card + S.card - 1) = U * (s + d - 1) := by
    rw [hPcard, hNcard, hScard]
    congr 1
    omega
  have hnum : 25 * U * (s + d - 1) ≤ n ^ 2 := by
    simpa [s, U] using pad_nat n d hsmall hbig
  refine ⟨S, ?_, ?_⟩
  · rw [hScard]
    omega
  · calc
      25 * (∑ u ∈ S, (S.filter (G.Adj u)).card)
          ≤ 25 * (P.card * (N.card + S.card - 1)) := Nat.mul_le_mul_left 25 (by simpa [S] using hsum)
      _ = 25 * (U * (s + d - 1)) := by rw [hprod]
      _ = 25 * U * (s + d - 1) := by ring
      _ ≤ n ^ 2 := hnum

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1.H2 := by
  intro hSparse hOpen
  classical
  intro V _ G hcf hdeg hlow hhi
  by_cases hBig : ∃ v : V, 11 * Fintype.card V ≤ 24 * (G.neighborFinset v).card
  · obtain ⟨v, hv⟩ := hBig
    exact half_of_high_degree G hcf v (hdeg v) hv
  · push Not at hBig
    have hLowDeg : ∀ v : V, 24 * (G.neighborFinset v).card < 11 * Fintype.card V := by
      intro v
      exact hBig v
    by_cases hFew : 12 * G.edgeSet.ncard ≤ Fintype.card V ^ 2
    · exact hSparse V G hcf hdeg hLowDeg hlow hFew
    · have hMany : Fintype.card V ^ 2 < 12 * G.edgeSet.ncard := by omega
      exact hOpen V G hcf hdeg hLowDeg hMany hhi

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R8
