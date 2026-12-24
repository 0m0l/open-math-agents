import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1`

Top-level reduction for all odd `n >= 9`:
* `H1` isolates the single boundary order `n = 9` (`R_3(C_9) <= 33`).
* `H2` establishes the Universal Sharp Nikiforov-Schelp Independence Floor:
  in any `C_n`-free 3-edge-colouring of `K_{4n-3}` (`n >= 11` odd), every colour class
  has independence number at most `(3 * n - 1) / 2`.
* `H3` closes all odd `n >= 11` assuming the universal independence floor `H2`
  (via block-cut tree decomposition into a dominant 2-connected bipartite block or a
  dominant 2-connected non-bipartite block closed by Odd-First H-BRE).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1

open SimpleGraph

/-- Base odd case `n = 9`: every 3-edge-colouring of `K_{33}` contains a monochromatic `C_9`. -/
def H1 : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 33),
    (⊤ : SimpleGraph (Fin 33)).IsEdgeColouring c → ∃ i, cycleGraph 9 ⊑ c i

/-- Universal Sharp Independence Floor for all odd `n >= 11`: in any `C_n`-free 3-colouring
of `K_{4n-3}`, every independent set of any colour class has size at most `(3 * n - 1) / 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → Odd n →
    ∀ c : Fin 3 → SimpleGraph (Fin (4 * n - 3)),
      (⊤ : SimpleGraph (Fin (4 * n - 3))).IsEdgeColouring c →
      (∀ i, ¬ (cycleGraph n ⊑ c i)) →
      ∀ i, ∀ S : Finset (Fin (4 * n - 3)),
        (∀ u ∈ S, ∀ v ∈ S, ¬ (c i).Adj u v) → S.card ≤ (3 * n - 1) / 2

/-- Main odd theorem for all odd `n >= 11` given the universal independence floor
`alpha(c i) <= (3 * n - 1) / 2` for every colour class. -/
def H3 : Prop :=
  ∀ n : ℕ, 11 ≤ n → Odd n →
    ∀ c : Fin 3 → SimpleGraph (Fin (4 * n - 3)),
      (⊤ : SimpleGraph (Fin (4 * n - 3))).IsEdgeColouring c →
      (∀ i, ∀ S : Finset (Fin (4 * n - 3)),
        (∀ u ∈ S, ∀ v ∈ S, ¬ (c i).Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ∃ i, cycleGraph n ⊑ c i

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1.H2 := by
  intro h9 hAlpha hOdd11 n hn hodd c hc
  by_cases hEq : n = 9
  · subst hEq
    exact h9 c hc
  · have hn11 : 11 ≤ n := by
      rcases hodd with ⟨k, rfl⟩
      omega
    by_contra hNo
    have hNo' : ∀ i, ¬ (cycleGraph n ⊑ c i) := fun i hi => hNo ⟨i, hi⟩
    have hInd := hAlpha n hn11 hodd c hc hNo'
    exact hNo (hOdd11 n hn11 hodd c hc hInd)

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1
