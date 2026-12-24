import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H4.R1`

Splits Case `r_o = 3` (`11 <= n <= 499` odd) at `n = 177`:
* `H1`: Purely algebraic upper range `177 <= n <= 499` (`162` odd orders, closed in one file by
  Theorem D1 + Diamond `K = 16` + 1-Pivot Global Diagonal + Theorem C1 + `external_deg_bound`).
* `H2`: Compact lower core `11 <= n <= 175` (`83` odd orders).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1

open SimpleGraph Finset

/-- Case `r_o = 3` upper range (`177 <= n <= 499` odd). -/
def H1 : Prop :=
  ∀ n m : ℕ, 177 ≤ n → n ≤ 499 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 L3 : ℕ) [NeZero L1] [NeZero L2] [NeZero L3]
        (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m) (f3 : Fin L3 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ L3 → Odd L1 → Odd L2 → Odd L3 →
        (∀ i j, f1 i ≠ f2 j) → (∀ i j, f1 i ≠ f3 j) → (∀ i j, f2 i ≠ f3 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) → (∀ j, G.Adj (f3 j) (f3 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        (∀ L', n ≤ L' → L' < L3 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Case `r_o = 3` lower core (`11 <= n <= 175` odd). -/
def H2 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 175 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 L3 : ℕ) [NeZero L1] [NeZero L2] [NeZero L3]
        (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m) (f3 : Fin L3 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ L3 → Odd L1 → Odd L2 → Odd L3 →
        (∀ i j, f1 i ≠ f2 j) → (∀ i j, f1 i ≠ f3 j) → (∀ i j, f2 i ≠ f3 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) → (∀ j, G.Adj (f3 j) (f3 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        (∀ L', n ≤ L' → L' < L3 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro hHi hLo n m hn hn499 hodd hm_lo hm_hi G hdec hind hno L1 L2 L3 hne1 hne2 hne3 f1 f2 f3
    hL1_ge hL12 hL23 hL1_odd hL2_odd hL3_odd hd12 hd13 hd23 ha1 ha2 ha3 hm1 hm2 hm3
  by_cases h177 : 177 ≤ n
  · exact @hHi n m h177 hn499 hodd hm_lo hm_hi G hdec hno L1 L2 L3 hne1 hne2 hne3 f1 f2 f3
      hL1_ge hL12 hL23 hL1_odd hL2_odd hL3_odd hd12 hd13 hd23 ha1 ha2 ha3 hm1 hm2 hm3
  · have h175 : n ≤ 175 := by rcases hodd with ⟨k, rfl⟩; omega
    exact @hLo n m hn h175 hodd hm_lo hm_hi G hdec hind hno L1 L2 L3 hne1 hne2 hne3 f1 f2 f3
      hL1_ge hL12 hL23 hL1_odd hL2_odd hL3_odd hd12 hd13 hd23 ha1 ha2 ha3 hm1 hm2 hm3

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
