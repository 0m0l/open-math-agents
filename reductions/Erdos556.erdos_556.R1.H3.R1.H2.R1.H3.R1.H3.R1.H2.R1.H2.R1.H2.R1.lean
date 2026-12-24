import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1`

Splits Case `r_o = 1` lower core (`11 <= n <= 159` odd) at `n = 109`:
* `H1`: Purely algebraic middle range `109 <= n <= 159` (`26` odd orders, closed via
  Voss-Zuluaga + `1A` + `1B` + `1C` with tightened `ThmD1_n`, `ThmC1 (+14)`, and zero-remainder
  cluster-effective `SubthreshDFLY` `asym_dfly_cross_cluster`).
* `H2`: Compact bottom core `11 <= n <= 107` (`49` odd orders).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset

/-- Case `r_o = 1` middle range (`109 <= n` odd, covering `109 <= n <= 159`). -/
def H1 : Prop :=
  ∀ n m : ℕ, 109 ≤ n → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Case `r_o = 1` bottom core (`11 <= n <= 107` odd). -/
def H2 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 107 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro hHi hLo n m hn hn159 hodd hm_lo hm_hi G hdec hind hno L1 hne1 f1 hL1_ge hL1_odd hf1 hm1 hrem
  by_cases h109 : 109 ≤ n
  · exact @hHi n m h109 hodd hm_lo hm_hi G hdec hind hno L1 hne1 f1 hL1_ge hL1_odd hf1 hm1 hrem
  · have h107 : n ≤ 107 := by rcases hodd with ⟨k, rfl⟩; omega
    exact @hLo n m hn h107 hodd hm_lo hm_hi G hdec hind hno L1 hne1 f1 hL1_ge hL1_odd hf1 hm1 hrem

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
