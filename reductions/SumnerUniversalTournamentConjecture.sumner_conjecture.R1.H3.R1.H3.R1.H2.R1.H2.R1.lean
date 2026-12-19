import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1

-- Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3.R1.H2.R1.H2.R1 of step SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3.R1.H2.R1.H2
-- Credit: @rafajero

open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
    Fintype.card W = n → IsOrientedTree D →
    let L := univ.filter (fun w : W => (univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
    2 ≤ n-L.card → ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
      Fintype.card V = 2*n-2 → G.IsTournament → (10 ≤ L.card ∧ (∀ p ∈ univ.filter (fun p : W => (univ.filter (fun z : W => D.Adj p z ∨ D.Adj z p)).card ≠ 1), (L.filter (D.Adj p)).card + (L.filter (fun q => D.Adj q p)).card ≤ 1) ∧
      (∀ v, n-5 ≤ (univ.filter (G.Adj v)).card ∧ n-5 ≤ (univ.filter (fun u => G.Adj u v)).card)) → Embeds D G

def H2 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, (univ.filter (fun z : W => D.Adj z x)).card = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A →
            (univ.filter (fun z : W => D.Adj y z)).card = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      let L := univ.filter (fun w : W =>
      (univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      4 < L.card → n + 4 ≤ 3 * L.card → 5 ≤ n - L.card →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, (univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1 ∧
          (univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2) →
        let B := univ.filter (fun v : V =>
      (univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2 ∧
      (univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1)
        L.card ≤ B.card →
        (∃ x : V, (univ.filter (fun u : V => G.Adj x u)).card + 4 < n ∨
          n + 1 < (univ.filter (fun u : V => G.Adj x u)).card) →
        ¬ (10 ≤ L.card ∧ (∀ p ∈ univ.filter (fun p : W => (univ.filter (fun z : W => D.Adj p z ∨ D.Adj z p)).card ≠ 1), (L.filter (D.Adj p)).card + (L.filter (fun q => D.Adj q p)).card ≤ 1) ∧
      (∀ v, n-5 ≤ (univ.filter (G.Adj v)).card ∧ n-5 ≤ (univ.filter (fun u => G.Adj u v)).card)) → Embeds D G

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hn W _ _ D _ hw ht ht4 L hk h3 hc V _ _ G _ hv hg hconn hex B hB hout
  classical
  by_cases covered : 10 ≤ L.card ∧ (∀ p ∈ univ.filter (fun p : W => (univ.filter (fun z : W => D.Adj p z ∨ D.Adj z p)).card ≠ 1), (L.filter (D.Adj p)).card + (L.filter (fun q => D.Adj q p)).card ≤ 1) ∧
      (∀ v, n-5 ≤ (univ.filter (G.Adj v)).card ∧ n-5 ≤ (univ.filter (fun u => G.Adj u v)).card)
  · exact h1 n (by omega) D hw ht (show 2 ≤ n-L.card by omega) G hv hg covered
  · exact h2 n hn D hw ht ht4 hk h3 hc G hv hg hconn hex hB hout covered

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1
