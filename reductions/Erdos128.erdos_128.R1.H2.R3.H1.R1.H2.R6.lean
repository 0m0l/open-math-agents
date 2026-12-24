import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Sparse halves: C4-free graphs cannot sit in the middle window

A triangle-free graph with no 4-cycle has at most one common neighbor for every pair of
vertices, so `∑ d(v)(d(v)-1) ≤ n(n-1)`. Cauchy and the handshaking lemma then give
`4e^2 ≤ n^2(n-1) + 2en`. For `n ≥ 45` this is incompatible with `25e ≥ 2n^2 + 1`.
The two hypotheses that remain are the finite range `n < 45` and graphs that do contain a 4-cycle.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R6

open Finset

/-- The bounded-degree middle window on fewer than 45 vertices. -/
def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    Fintype.card V < 45 →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

/-- The bounded-degree middle window when the graph contains a 4-cycle. -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ a b c d : V, a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ a ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

lemma sq_eq_mul_pred_add (d : ℕ) : d ^ 2 = d * (d - 1) + d := by
  cases d with
  | zero => simp [pow_two]
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_two]
    rw [Nat.mul_succ]

/-- `4e^2 ≤ n^2(n-1) + 2en` contradicts `25e ≥ 2n^2+1` once `n ≥ 45`. -/
lemma c4_edge_contra (n e : ℕ) (hn : 45 ≤ n) (he : 2 * n * n + 1 ≤ 25 * e)
    (hup : 4 * e * e ≤ n * n * (n - 1) + 2 * e * n) : False := by
  set nI : ℤ := (n : ℤ)
  set eI : ℤ := (e : ℤ)
  have hnI : (45 : ℤ) ≤ nI := Int.ofNat_le.mpr hn
  have heI : 2 * nI * nI + 1 ≤ 25 * eI := by
    have hcast := Int.ofNat_le.mpr he
    simpa [nI, eI, Nat.cast_add, Nat.cast_mul] using hcast
  have h1n : 1 ≤ n := by omega
  have hnm1 : ((n - 1 : ℕ) : ℤ) = nI - 1 := Nat.cast_sub h1n
  have hrhs : ((n * n * (n - 1) + 2 * e * n : ℕ) : ℤ) =
      nI * nI * (nI - 1) + 2 * eI * nI := by
    simp only [Nat.cast_add, Nat.cast_mul, hnm1]
    ring
  have hlhs : ((4 * e * e : ℕ) : ℤ) = 4 * eI * eI := by
    simp [eI, Nat.cast_mul]
  have hupI : 4 * eI * eI ≤ nI * nI * (nI - 1) + 2 * eI * nI := by
    have hcast : ((4 * e * e : ℕ) : ℤ) ≤ ((n * n * (n - 1) + 2 * e * n : ℕ) : ℤ) := by
      exact_mod_cast hup
    linarith
  set X : ℤ := 25 * eI
  set N : ℤ := 2 * nI * nI + 1
  have hNX : N ≤ X := by simpa [X, N] using heI
  have hmul : 4 * X * X ≤ 625 * nI * nI * (nI - 1) + 50 * nI * X := by
    have hX : 4 * X * X = 625 * (4 * eI * eI) := by simp only [X]; ring
    have hR : 625 * (nI * nI * (nI - 1) + 2 * eI * nI) =
        625 * nI * nI * (nI - 1) + 50 * nI * X := by simp only [X]; ring
    have hnonneg : (0 : ℤ) ≤ 625 := by omega
    have hineq : 625 * (4 * eI * eI) ≤ 625 * (nI * nI * (nI - 1) + 2 * eI * nI) :=
      mul_le_mul_of_nonneg_left hupI hnonneg
    linarith
  have hmono : 4 * N * N - 50 * nI * N ≤ 4 * X * X - 50 * nI * X := by
    have hfac : 4 * X * X - 50 * nI * X - (4 * N * N - 50 * nI * N) =
        (X - N) * (4 * (X + N) - 50 * nI) := by ring
    have hdiff : 0 ≤ X - N := by linarith
    have hcoef : 0 ≤ 4 * (X + N) - 50 * nI := by
      have hdrop : 8 * N - 50 * nI ≤ 4 * (X + N) - 50 * nI := by linarith
      have hid : 8 * N - 50 * nI = 16 * nI * nI + 8 - 50 * nI := by simp only [N]; ring
      have hpos8 : 0 ≤ 16 * nI * nI + 8 - 50 * nI := by
        have heq : 16 * nI * nI + 8 - 50 * nI =
            16 * (nI - 45) ^ 2 + 1390 * (nI - 45) + 30158 := by ring
        have ht : 0 ≤ nI - 45 := by linarith
        have hsq : 0 ≤ (nI - 45) ^ 2 := sq_nonneg _
        nlinarith
      linarith
    have : 0 ≤ (X - N) * (4 * (X + N) - 50 * nI) := mul_nonneg hdiff hcoef
    linarith
  have hkey : 4 * N * N - 50 * nI * N - 625 * nI * nI * (nI - 1) =
      nI * nI * (16 * nI * nI - 725 * nI + 625) + (16 * nI * nI - 50 * nI + 4) := by
    simp only [N]
    ring
  have hquad : 0 < nI * nI * (16 * nI * nI - 725 * nI + 625) + (16 * nI * nI - 50 * nI + 4) := by
    have hq : 16 * nI * nI - 725 * nI + 625 =
        16 * (nI - 45) ^ 2 + 715 * (nI - 45) + 400 := by ring
    have hl : 16 * nI * nI - 50 * nI + 4 =
        16 * (nI - 45) ^ 2 + 1390 * (nI - 45) + 30154 := by ring
    have ht : 0 ≤ nI - 45 := by linarith
    have hsq : 0 ≤ (nI - 45) ^ 2 := sq_nonneg _
    have hn2 : 0 ≤ nI * nI := mul_self_nonneg nI
    nlinarith
  have hpos : 0 < 4 * N * N - 50 * nI * N - 625 * nI * nI * (nI - 1) := by
    rw [hkey]
    exact hquad
  have hnonpos : 4 * X * X - 50 * nI * X - 625 * nI * nI * (nI - 1) ≤ 0 := by linarith
  linarith

lemma sum_deg_pred_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hTri : G.CliqueFree 3)
    (hC4 : ∀ a b c d : V, a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) :
    ∑ v, G.degree v * (G.degree v - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  let T : Finset (Σ _ : V, V × V) := Finset.univ.sigma fun v => (G.neighborFinset v).offDiag
  have hcard : #T = ∑ v, G.degree v * (G.degree v - 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree]
    exact (mul_tsub_one (G.degree v) (G.degree v)).symm
  let f : (Σ _ : V, V × V) → V × V := fun p => p.2
  have hmap : Set.MapsTo f (↑T) (↑((Finset.univ : Finset V).offDiag)) := by
    intro p hp
    have hp2 : p.2 ∈ (G.neighborFinset p.1).offDiag := (Finset.mem_sigma.mp hp).2
    have hmem := Finset.mem_offDiag.mp hp2
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hmem.2.2⟩
  have hinj : Set.InjOn f (T : Set _) := by
    intro p hp q hq hfeq
    have hv : p.1 = q.1 := by
      by_contra hne
      have hp2 : p.2 ∈ (G.neighborFinset p.1).offDiag := (Finset.mem_sigma.mp hp).2
      have hq2 : q.2 ∈ (G.neighborFinset q.1).offDiag := (Finset.mem_sigma.mp hq).2
      rw [Finset.mem_offDiag] at hp2 hq2
      have hadjpu : G.Adj p.1 p.2.1 := (G.mem_neighborFinset _ _).1 hp2.1
      have hadjpw : G.Adj p.1 p.2.2 := (G.mem_neighborFinset _ _).1 hp2.2.1
      have hneuw : p.2.1 ≠ p.2.2 := hp2.2.2
      have hadjqu : G.Adj q.1 q.2.1 := (G.mem_neighborFinset _ _).1 hq2.1
      have hadjqw : G.Adj q.1 q.2.2 := (G.mem_neighborFinset _ _).1 hq2.2.1
      have h2eq : p.2 = q.2 := hfeq
      rw [← h2eq] at hadjqu hadjqw
      by_cases huw : G.Adj p.2.1 p.2.2
      · exact hTri {p.2.1, p.2.2, p.1}
          (SimpleGraph.is3Clique_triple_iff.mpr ⟨huw, hadjpu.symm, hadjpw.symm⟩)
      · exact hC4 p.2.1 p.1 p.2.2 q.1 hadjpu.ne.symm hadjpw.ne hadjqw.ne.symm hadjqu.ne hneuw hne
          ⟨hadjpu.symm, hadjpw, hadjqw.symm, hadjqu⟩
    cases p with
    | mk v pw =>
      cases q with
      | mk v' qw =>
        cases hv
        cases hfeq
        rfl
  have hle : #T ≤ #((Finset.univ : Finset V).offDiag) :=
    Finset.card_le_card_of_injOn f hmap hinj
  have hoff : #((Finset.univ : Finset V).offDiag) =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ]
    exact (mul_tsub_one (Fintype.card V) (Fintype.card V)).symm
  calc
    ∑ v, G.degree v * (G.degree v - 1) = #T := hcard.symm
    _ ≤ #((Finset.univ : Finset V).offDiag) := hle
    _ = Fintype.card V * (Fintype.card V - 1) := hoff

lemma noC4_edge_ineq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hTri : G.CliqueFree 3)
    (hC4 : ∀ a b c d : V, a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) :
    4 * G.edgeFinset.card * G.edgeFinset.card ≤
      Fintype.card V * Fintype.card V * (Fintype.card V - 1) +
        2 * G.edgeFinset.card * Fintype.card V := by
  have hpred := sum_deg_pred_le G hTri hC4
  have hhand : ∑ v, G.degree v = 2 * G.edgeFinset.card := by
    simpa using G.sum_degrees_eq_twice_card_edges
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
    (f := fun v => G.degree v)
  have hsplit : ∑ v, G.degree v ^ 2 =
      ∑ v, G.degree v * (G.degree v - 1) + ∑ v, G.degree v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => sq_eq_mul_pred_add (G.degree v)
  have hsq : (∑ v, G.degree v) ^ 2 ≤
      Fintype.card V * (∑ v, G.degree v * (G.degree v - 1) + ∑ v, G.degree v) := by
    have hcs' : (∑ v, G.degree v) ^ 2 ≤ Fintype.card V * ∑ v, G.degree v ^ 2 := by
      simpa [Finset.card_univ] using hcs
    simpa [hsplit] using hcs'
  have hbound : (2 * G.edgeFinset.card) ^ 2 ≤
      Fintype.card V * (Fintype.card V * (Fintype.card V - 1) + 2 * G.edgeFinset.card) := by
    rw [← hhand]
    calc
      (∑ v, G.degree v) ^ 2
          ≤ Fintype.card V * (∑ v, G.degree v * (G.degree v - 1) + ∑ v, G.degree v) := hsq
      _ ≤ Fintype.card V *
            (Fintype.card V * (Fintype.card V - 1) + ∑ v, G.degree v) := by
          apply Nat.mul_le_mul_left
          exact Nat.add_le_add_right hpred _
  have hpow : (2 * G.edgeFinset.card) ^ 2 = 4 * G.edgeFinset.card * G.edgeFinset.card := by
    rw [pow_two]
    ring
  have hdist : Fintype.card V * (Fintype.card V * (Fintype.card V - 1) + 2 * G.edgeFinset.card) =
      Fintype.card V * Fintype.card V * (Fintype.card V - 1) +
        2 * G.edgeFinset.card * Fintype.card V := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (Fintype.card V) (2 * G.edgeFinset.card)]
  calc
    4 * G.edgeFinset.card * G.edgeFinset.card = (2 * G.edgeFinset.card) ^ 2 := hpow.symm
    _ ≤ Fintype.card V * (Fintype.card V * (Fintype.card V - 1) + 2 * G.edgeFinset.card) := hbound
    _ = Fintype.card V * Fintype.card V * (Fintype.card V - 1) +
          2 * G.edgeFinset.card * Fintype.card V := hdist

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1.H2 := by
  classical
  intro hSmall hCycle
  intro V _ G hTri hDeg hLow hUp
  by_cases hn : Fintype.card V < 45
  · exact hSmall V G hTri hDeg hLow hUp hn
  · by_cases hc : ∃ a b c d : V, a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ a ≠ c ∧ b ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    · exact hCycle V G hTri hDeg hLow hUp hc
    · exfalso
      have hn45 : 45 ≤ Fintype.card V := by omega
      have hC4 : ∀ a b c d : V, a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
          ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) := by
        intro a b c d h1 h2 h3 h4 h5 h6 hedges
        exact hc ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, hedges.1, hedges.2.1, hedges.2.2.1,
          hedges.2.2.2⟩
      have heq : G.edgeSet.ncard = G.edgeFinset.card := by
        rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
      have hupEdge : 4 * G.edgeSet.ncard * G.edgeSet.ncard ≤
          Fintype.card V * Fintype.card V * (Fintype.card V - 1) +
            2 * G.edgeSet.ncard * Fintype.card V := by
        simpa [heq] using noC4_edge_ineq G hTri hC4
      have hlowEdge : 2 * Fintype.card V * Fintype.card V + 1 ≤ 25 * G.edgeSet.ncard := by
        have h := hLow
        rw [pow_two, ← Nat.mul_assoc] at h
        omega
      exact c4_edge_contra (Fintype.card V) G.edgeSet.ncard hn45 hlowEdge hupEdge

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R6
