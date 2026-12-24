import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1`

Splits Voss-Zuluaga (1977) peeling (`Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1`) cleanly into two sub-512 KiB proofs:
* `H1`: Classical cycle backbone on `Fin m` (Dirac 1952 Hamiltonian, Bondy 1971 non-bipartite predecessor,
  and Dirac 1952 2-connected long cycle).
* `H2`: Voss-Zuluaga (1977) peeling from the three classical cycle theorems.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset

/-- Classical cycle backbone on `Fin m`: Dirac Hamiltonian, Bondy non-bipartite, Dirac long cycle. -/
def H1 : Prop :=
  (∀ m : ℕ, 3 ≤ m → ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
    (∀ v : Fin m, m ≤ 2 * G.degree v) → cycleGraph m ⊑ G) ∧
  (∀ m : ℕ, 4 ≤ m → ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
    ¬ G.IsBipartite → cycleGraph m ⊑ G → ¬ (cycleGraph (m - 1) ⊑ G) →
    4 * G.edgeFinset.card < m * m) ∧
  (∀ m d : ℕ, 2 ≤ d → 3 ≤ m → ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
    (∀ v : Fin m, (G.induce {u | u ≠ v}).Connected) →
    (∀ v : Fin m, d ≤ G.degree v) →
    ∃ c : ℕ, min m (2 * d) ≤ c ∧ cycleGraph c ⊑ G)

/-- Voss-Zuluaga (1977) peeling given the three classical cycle theorems. -/
def H2 : Prop :=
  (
  (∀ m : ℕ, 3 ≤ m → ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
    (∀ v : Fin m, m ≤ 2 * G.degree v) → cycleGraph m ⊑ G) ∧
  (∀ m : ℕ, 4 ≤ m → ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
    ¬ G.IsBipartite → cycleGraph m ⊑ G → ¬ (cycleGraph (m - 1) ⊑ G) →
    4 * G.edgeFinset.card < m * m) ∧
  (∀ m d : ℕ, 2 ≤ d → 3 ≤ m → ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
    (∀ v : Fin m, (G.induce {u | u ≠ v}).Connected) →
    (∀ v : Fin m, d ≤ G.degree v) →
    ∃ c : ℕ, min m (2 * d) ≤ c ∧ cycleGraph c ⊑ G)
  ) →
  ∀ n m : ℕ, 55 ≤ n → Odd n → n ≤ m →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ v : Fin m, (G.induce {u | u ≠ v}).Connected) → ¬ G.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ G)) →
      ∃ v : Fin m, G.degree v ≤ (n - 1) / 2

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
