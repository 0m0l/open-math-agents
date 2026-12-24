import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1`

Splits the `r_o = 0` edge bound (`H1.R1.H1.R1.H2`) cleanly into two self-contained modules:
* `H1`: Voss-Zuluaga (1977) peeling for 2-connected non-bipartite `C_{>= n}`-odd-free graphs (`11 <= n <= 499` odd).
* `H2`: Block-cut + DFLY peeling edge bound `e(G) <= k * (m - 1) + 6 * k` given a peeling oracle.
* `main`: Closes `6 * (e(G) + k * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)` in 10 lines of arithmetic.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph Finset

/-- Voss-Zuluaga (1977) peeling for `11 <= n <= 499` odd. -/
def H1 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → Odd n → n ≤ m →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ v : Fin m, (G.induce {u | u ≠ v}).Connected) → ¬ G.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ G)) →
      ∃ v : Fin m, G.degree v ≤ (n - 1) / 2

/-- Block-cut + DFLY peeling edge bound `e(G) <= k * (m - 1) + 6 * k` given a peeling oracle. -/
def H2 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    (∀ r : ℕ, n ≤ r → r ≤ m →
      ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
        ∃ v : Fin r, H.degree v ≤ (n - 1) / 2) →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ G)) →
      (∀ A B : Finset (Fin m), Disjoint A B →
        (n + 1) / 2 ≤ A.card → A.card ≤ B.card →
        (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) →
        (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) →
        False) →
      G.edgeFinset.card ≤ ((n - 1) / 2) * (m - 1) + 6 * ((n - 1) / 2)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n m hn hodd hm_lo hm_hi G hdec hind hno hnodfly
  have hbd := h2 n m hn hodd hm_lo hm_hi
    (fun r hr _ H _ h2c hnb hnoH => h1 n r hn hodd hr H h2c hnb hnoH)
    G hind hno hnodfly
  rcases hodd with ⟨k, rfl⟩
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv] at hbd ⊢
  have htot : G.edgeFinset.card + k * (4 * (2 * k + 1) - 3 - m) ≤ k * (8 * k) + 6 * k := by
    have hmul : k * (m - 1) + k * (4 * (2 * k + 1) - 3 - m) = k * (8 * k) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  have h1' : 4 * (2 * k + 1) - 3 = 8 * k + 1 := by omega
  have h2' : 4 * (2 * k + 1) - 4 = 8 * k := by omega
  rw [h1'] at htot
  rw [h1', h2']
  nlinarith

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
