import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1`

Splits Odd-First `H-BRE` (`OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1.H3`, all odd `n >= 11`)
at the purely algebraic closed-form threshold `n_alg = 501`:
* `H1`: Purely algebraic zero-loop tail for all odd `n >= 501` (`r_o in {0, 1, 2, 3}`,
  closed by `TestAlgPolys` + 6 elementary cycle/core lemmas).
* `H2`: Compact finite odd regime `11 <= n <= 499` (`245` odd integers, closed via exact
  integer kernel reflection).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1

open SimpleGraph

/-- Purely algebraic closed-form tail of Odd-First H-BRE for all odd `n >= 501`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 501 ≤ n → Odd n →
    2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ v : Fin m, (G.induce {u : Fin m | u ≠ v}).Connected) →
      ¬ G.IsBipartite →
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Compact finite odd regime of Odd-First H-BRE for odd `11 <= n <= 499` (`245` odd orders). -/
def H2 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 499 → Odd n →
    2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ v : Fin m, (G.induce {u : Fin m | u ≠ v}).Connected) →
      ¬ G.IsBipartite →
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro hTail hFin n m hn hodd hm_lo hm_hi G hdec hconn hnb hind hno
  by_cases h501 : 501 ≤ n
  · exact hTail n m h501 hodd hm_lo hm_hi G hconn hnb hind hno
  · have h499 : n ≤ 499 := by
      rcases hodd with ⟨k, rfl⟩
      omega
    exact hFin n m hn h499 hodd hm_lo hm_hi G hconn hnb hind hno

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1
