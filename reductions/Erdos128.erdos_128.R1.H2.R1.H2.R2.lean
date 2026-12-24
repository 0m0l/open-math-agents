import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# C4-free graphs are out of the upper-middle window

The target is every triangle-free graph in the upper-middle range `3 n² / 20 < e < n² / 5`.
A triangle-free graph with no 4-cycle has
at most one common neighbor for every ordered pair, so `∑ d(v)(d(v) - 1) ≤ n(n - 1)`. Cauchy
and the handshaking lemma give `4 e² ≤ n² (n - 1) + 2 e n`. For every `n ≥ 14` this contradicts
`3 n² < 20 e`.

What remains is the finite range `n < 14`, and the graphs that do contain a 4-cycle.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R2

open Finset Classical

/-- The upper-middle claim on fewer than 14 vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    Fintype.card V < 14 →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- The same claim when the graph contains a 4-cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ a b c d : V, a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ a ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

lemma sq_eq_mul_pred_add (d : ℕ) : d ^ 2 = d * (d - 1) + d := by
  cases d with
  | zero => simp [pow_two]
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_two]
    rw [Nat.mul_succ]

/-- `4e² ≤ n²(n - 1) + 2en` contradicts `3n² < 20e` once `n ≥ 14`. -/
lemma c4_edge_contra (n e : ℕ) (hn : 14 ≤ n) (he : 3 * n * n < 20 * e)
    (hup : 4 * e * e ≤ n * n * (n - 1) + 2 * e * n) : False := by
  have h1n : 1 ≤ n := by omega
  have he1 : 3 * n * n + 1 ≤ 20 * e := by omega
  set nR : ℝ := (n : ℝ)
  set eR : ℝ := (e : ℝ)
  have hnR : (14 : ℝ) ≤ nR := by
    simpa [nR] using (Nat.cast_le (α := ℝ)).mpr hn
  have heR : 3 * nR * nR + 1 ≤ 20 * eR := by
    simpa [nR, eR, Nat.cast_add, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr he1
  set a : ℝ := (3 * nR * nR + 1) / 20
  have hae : a ≤ eR := by
    have h20 : (0 : ℝ) < 20 := by norm_num
    rw [div_le_iff₀ h20]
    linarith
  have ha4 : nR / 4 ≤ a := by
    have h20 : (0 : ℝ) < 20 := by norm_num
    have h4 : (0 : ℝ) < 4 := by norm_num
    rw [div_le_div_iff₀ h4 h20]
    nlinarith
  have hinc : 4 * a * a - 2 * nR * a ≤ 4 * eR * eR - 2 * nR * eR := by
    have hfac : 4 * eR * eR - 2 * nR * eR - (4 * a * a - 2 * nR * a) =
        (eR - a) * (4 * (eR + a) - 2 * nR) := by ring
    have hdiff : 0 ≤ eR - a := by linarith
    have hcoef : 0 ≤ 4 * (eR + a) - 2 * nR := by nlinarith
    have hmul : 0 ≤ (eR - a) * (4 * (eR + a) - 2 * nR) := mul_nonneg hdiff hcoef
    linarith
  have hpoly : 0 < 9 * nR ^ 4 - 130 * nR ^ 3 + 106 * nR ^ 2 - 10 * nR + 1 := by
    have ht : 0 ≤ nR - 14 := by linarith
    have h2 : 0 ≤ (nR - 14) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (nR - 14) ^ 3 := by
      have : (nR - 14) ^ 3 = (nR - 14) ^ 2 * (nR - 14) := by ring
      exact this.symm ▸ mul_nonneg h2 ht
    have h4 : 0 ≤ (nR - 14) ^ 4 := by
      have : (nR - 14) ^ 4 = (nR - 14) ^ 2 * (nR - 14) ^ 2 := by ring
      exact this.symm ▸ mul_nonneg h2 h2
    have hsplit : 9 * nR ^ 4 - 130 * nR ^ 3 + 106 * nR ^ 2 - 10 * nR + 1 =
        9 * (nR - 14) ^ 4 + 374 * (nR - 14) ^ 3 + 5230 * (nR - 14) ^ 2 +
          25302 * (nR - 14) + 9661 := by ring
    linarith
  have hid : (nR * nR * (nR - 1)) * 100 +
      (9 * nR ^ 4 - 130 * nR ^ 3 + 106 * nR ^ 2 - 10 * nR + 1) =
      100 * (4 * a * a - 2 * nR * a) := by
    simp only [a]
    ring
  have hgt : nR * nR * (nR - 1) < 4 * a * a - 2 * nR * a := by
    have h100 : (0 : ℝ) ≤ 100 := by norm_num
    have hineq : nR * nR * (nR - 1) * 100 < (4 * a * a - 2 * nR * a) * 100 := by
      have : nR * nR * (nR - 1) * 100 < 100 * (4 * a * a - 2 * nR * a) := by linarith
      linarith
    exact lt_of_mul_lt_mul_right hineq h100
  have hstrict : nR * nR * (nR - 1) + 2 * nR * eR < 4 * eR * eR := by linarith
  have hnm1 : ((n - 1 : ℕ) : ℝ) = nR - 1 := by
    simp only [nR]
    rw [Nat.cast_sub h1n]
    norm_cast
  have hrhs : ((n * n * (n - 1) + 2 * e * n : ℕ) : ℝ) =
      nR * nR * (nR - 1) + 2 * eR * nR := by
    simp only [nR, eR, Nat.cast_add, Nat.cast_mul, hnm1]
    ring
  have hlhs : ((4 * e * e : ℕ) : ℝ) = 4 * eR * eR := by
    simp only [eR, Nat.cast_mul]
    ring
  have hupR : 4 * eR * eR ≤ nR * nR * (nR - 1) + 2 * eR * nR := by
    have hcast : ((4 * e * e : ℕ) : ℝ) ≤ ((n * n * (n - 1) + 2 * e * n : ℕ) : ℝ) := by
      exact_mod_cast hup
    linarith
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
      · exact hC4 p.2.1 p.1 p.2.2 q.1 (G.ne_of_adj hadjpu).symm (G.ne_of_adj hadjpw)
          (G.ne_of_adj hadjqw).symm (G.ne_of_adj hadjqu) hneuw hne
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

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1.H2 := by
  classical
  intro hSmall hCycle
  intro V _ G hTri hLow hHigh
  by_cases hn : Fintype.card V < 14
  · exact hSmall V G hTri hLow hHigh hn
  · by_cases hc : ∃ a b c d : V, a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ a ≠ c ∧ b ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    · exact hCycle V G hTri hLow hHigh hc
    · exfalso
      have hn14 : 14 ≤ Fintype.card V := by omega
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
      have hlowEdge : 3 * Fintype.card V * Fintype.card V < 20 * G.edgeSet.ncard := by
        have h := hLow
        rw [pow_two, ← Nat.mul_assoc] at h
        exact h
      exact c4_edge_contra (Fintype.card V) G.edgeSet.ncard hn14 hlowEdge hupEdge

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R2
