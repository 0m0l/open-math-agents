import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1`

Splits `Q4.H4` (Case `r_o = 2`, `11 <= n <= 63` odd, `27` odd orders) into three components:
* `H1`: Regime `2A` (`n + 14 <= L2`) for ALL `11 <= n <= 63` odd (`27` odd orders).
* `H2`: Regime `2B` (`L2 <= n + 12`), Band `41 <= n <= 63` odd (`12` odd orders).
* `H3`: Regime `2B` (`L2 <= n + 12`), Final Tiny Core `11 <= n <= 39` odd (`15` odd orders).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

open SimpleGraph Finset

/-- Regime `2A` (`11 <= n <= 63` odd, `n + 14 <= L2`) given VZ peeling. -/
def H1 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 63 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    (∀ r : ℕ, n ≤ r → r ≤ m → ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
      (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r, H.degree v ≤ (n - 1) / 2) →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → n + 14 ≤ L2 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Regime `2B` (`41 <= n <= 63` odd, `L2 <= n + 12`) given VZ peeling. -/
def H2 : Prop :=
  ∀ n m : ℕ, 41 ≤ n → n ≤ 63 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    (∀ r : ℕ, n ≤ r → r ≤ m → ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
      (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r, H.degree v ≤ (n - 1) / 2) →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Regime `2B` (`11 <= n <= 39` odd, `L2 <= n + 12`) given VZ peeling. -/
def H3 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 39 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    (∀ r : ℕ, n ≤ r → r ≤ m → ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
      (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r, H.degree v ≤ (n - 1) / 2) →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 n m hn hn63 hodd hm_lo hm_hi hvz G hdec hind hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 ho1 ho2 hd hf1 hf2 hm1 hm2 hrem
  rcases hodd with ⟨k, rfl⟩
  rcases ho2 with ⟨j, rfl⟩
  by_cases hB : 2 * j + 1 ≤ (2 * k + 1) + 12
  · by_cases h41 : 41 ≤ 2 * k + 1
    · exact @h2 (2 * k + 1) m h41 hn63 ⟨k, rfl⟩ hm_lo hm_hi hvz G hdec hind hno L1 (2 * j + 1)
        hne1 hne2 f1 f2 hL1 hL12 hB ho1 ⟨j, rfl⟩ hd hf1 hf2 hm1 hm2 hrem
    · exact @h3 (2 * k + 1) m hn (by omega) ⟨k, rfl⟩ hm_lo hm_hi hvz G hdec hind hno L1 (2 * j + 1)
        hne1 hne2 f1 f2 hL1 hL12 hB ho1 ⟨j, rfl⟩ hd hf1 hf2 hm1 hm2 hrem
  · exact @h1 (2 * k + 1) m hn hn63 ⟨k, rfl⟩ hm_lo hm_hi hvz G hdec hind hno L1 (2 * j + 1)
      hne1 hne2 f1 f2 hL1 hL12 (by omega) ho1 ⟨j, rfl⟩ hd hf1 hf2 hm1 hm2 hrem

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
