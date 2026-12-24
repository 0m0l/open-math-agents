import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1`

Splits Case `r_o = 1` bottom core (`11 <= n <= 107` odd) at `n = 55`:
* `H1`: Purely algebraic lower-middle range `55 <= n <= 107` (`27` odd orders, closed via
  Voss-Zuluaga + unified `1A` (`L1 >= n + 14`) + `1C` (`n + 2 <= L1 <= n + 12`) with `P_2`
  common-neighbor peeling `S_lo = S \ H_big`, `ThmD1_n`, `ThmC1 (+14)`, and `asym_dfly_cross_cluster`).
* `H2`: Tiny finite core `11 <= n <= 53` (`22` odd orders).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset

/-- Case `r_o = 1` lower-middle algebraic range (`55 <= n` odd, covering `55 <= n <= 107`). -/
def H1 : Prop :=
  ∀ n m : ℕ, 55 ≤ n → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Case `r_o = 1` tiny finite core (`11 <= n <= 53` odd, `22` odd orders). -/
def H2 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 53 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hHi hLo n m hn hn107 hodd hm_lo hm_hi G hdec hind hno L1 hne1 f1 hL1_ge hL1_odd hf1 hm1 hrem
  by_cases h55 : 55 ≤ n
  · exact @hHi n m h55 hodd hm_lo hm_hi G hdec hind hno L1 hne1 f1 hL1_ge hL1_odd hf1 hm1 hrem
  · have h53 : n ≤ 53 := by rcases hodd with ⟨k, rfl⟩; omega
    exact @hLo n m hn h53 hodd hm_lo hm_hi G hdec hind hno L1 hne1 f1 hL1_ge hL1_odd hf1 hm1 hrem

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
