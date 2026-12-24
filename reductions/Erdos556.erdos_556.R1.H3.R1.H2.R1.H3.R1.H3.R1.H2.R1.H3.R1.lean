import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1`

Splits Case `r_o = 2` (`11 <= n <= 499` odd, 2 disjoint shortest odd cycles `O_1, O_2` and
`C_{>= n}`-odd-free remainder `S'`) at `n = 261`:
* `H1`: Purely algebraic upper range `261 <= n` odd (covering `261 <= n <= 499`, `120` odd orders).
* `H2`: Remaining lower core `11 <= n <= 259` odd (`125` odd orders).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1

open SimpleGraph Finset

/-- Case `r_o = 2` upper range (`261 <= n` odd, covering `261 <= n <= 499`). -/
def H1 : Prop :=
  ∀ n m : ℕ, 261 ≤ n → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Case `r_o = 2` lower core (`11 <= n <= 259` odd). -/
def H2 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 259 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro hHi hLo n m hn _hn499 hodd hm_lo hm_hi G hdec hind hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 ho1 ho2 hd hf1 hf2 hm1 hm2 hrem
  by_cases h261 : 261 ≤ n
  · exact @hHi n m h261 hodd hm_lo hm_hi G hdec hind hno L1 L2 hne1 hne2 f1 f2
      hL1 hL12 ho1 ho2 hd hf1 hf2 hm1 hm2 hrem
  · have h259 : n ≤ 259 := by rcases hodd with ⟨k, rfl⟩; omega
    exact @hLo n m hn h259 hodd hm_lo hm_hi G hdec hind hno L1 L2 hne1 hne2 f1 f2
      hL1 hL12 ho1 ho2 hd hf1 hf2 hm1 hm2 hrem

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
