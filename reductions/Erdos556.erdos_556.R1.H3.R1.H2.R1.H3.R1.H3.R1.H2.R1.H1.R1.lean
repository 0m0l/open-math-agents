import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1`

Modular split of Case `r_o = 0` (`11 <= n <= 499` odd, `C_{>= n}`-odd-free 2-connected non-bipartite `G`):
* `H1`: No `(k + 1)`-AsymDFLY bipartite core exists in a 2-connected non-bipartite `C_{>= n}`-odd-free graph.
* `H2`: Any `C_{>= n}`-odd-free graph with `alpha(G) <= (3*n - 1)/2` and no `(k + 1)`-AsymDFLY core
  satisfies `6 * (e(G) + k * (4*n - 3 - m)) < (4*n - 3) * (4*n - 4)`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1

open SimpleGraph Finset

/-- No `(k + 1)`-AsymDFLY core in a 2-connected non-bipartite `C_{>= n}`-odd-free graph. -/
def H1 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ v : Fin m, (G.induce {u | u ≠ v}).Connected) → ¬ G.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ G)) →
      ∀ A B : Finset (Fin m), Disjoint A B →
        (n + 1) / 2 ≤ A.card → A.card ≤ B.card →
        (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) →
        (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) →
        False

/-- Edge bound for `C_{>= n}`-odd-free graphs with `alpha <= (3*n - 1)/2` and no `(k + 1)`-AsymDFLY core. -/
def H2 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ G)) →
      (∀ A B : Finset (Fin m), Disjoint A B →
        (n + 1) / 2 ≤ A.card → A.card ≤ B.card →
        (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) →
        (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) →
        False) →
      6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n m hn _hn499 hodd hm_lo hm_hi G hdec hconn hnb hind hno
  exact h2 n m hn hodd hm_lo hm_hi G hind hno (h1 n m hn hodd hm_lo hm_hi G hconn hnb hno)

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
