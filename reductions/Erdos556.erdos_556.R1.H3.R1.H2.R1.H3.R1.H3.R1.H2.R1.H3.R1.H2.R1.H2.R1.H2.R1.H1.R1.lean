import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1`

Splits Case `r_o = 2` (`81 <= n <= 107` odd) into Voss-Zuluaga peeling plus two regimes of `L2`:
* `H1`: Voss-Zuluaga (1977) peeling for `81 <= n` odd.
* `H2`: Regime `2A` (`n + 14 <= L2`).
* `H3`: Regime `2B` (`n + 2 <= L1 <= L2 <= n + 12`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph Finset

/-- Voss-Zuluaga (1977) peeling for `81 <= n` odd. -/
def H1 : Prop :=
  ∀ n m : ℕ, 81 ≤ n → Odd n → n ≤ m →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ v : Fin m, (G.induce {u | u ≠ v}).Connected) → ¬ G.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ G)) →
      ∃ v : Fin m, G.degree v ≤ (n - 1) / 2

/-- Regime `2A` (`81 <= n <= 107` odd, `n + 14 <= L2`) given a Voss-Zuluaga peeling oracle. -/
def H2 : Prop :=
  ∀ n m : ℕ, 81 ≤ n → n ≤ 107 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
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

/-- Regime `2B` (`81 <= n <= 107` odd, `n + 2 <= L1 <= L2 <= n + 12`) given a Voss-Zuluaga peeling oracle. -/
def H3 : Prop :=
  ∀ n m : ℕ, 81 ≤ n → n ≤ 107 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 n m hn hn107 hodd hm_lo hm_hi G hdec hind hno L1 L2 hne1 hne2 f1 f2 hL1 hL12 ho1 ho2 hd hf1 hf2 hm1 hm2 hrem
  have hvz : ∀ r : ℕ, n ≤ r → r ≤ m → ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
      (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r, H.degree v ≤ (n - 1) / 2 :=
    fun r hr _ H _ hc hnb hnoH => h1 n r hn hodd hr H hc hnb hnoH
  rcases hodd with ⟨k, rfl⟩
  rcases ho2 with ⟨j, rfl⟩
  by_cases hB : 2 * j + 1 ≤ (2 * k + 1) + 12
  · exact @h3 (2 * k + 1) m hn hn107 ⟨k, rfl⟩ hm_lo hm_hi hvz G hdec hind hno L1 (2 * j + 1) hne1 hne2 f1 f2
      hL1 hL12 hB ho1 ⟨j, rfl⟩ hd hf1 hf2 hm1 hm2 hrem
  · exact @h2 (2 * k + 1) m hn hn107 ⟨k, rfl⟩ hm_lo hm_hi hvz G hdec hind hno L1 (2 * j + 1) hne1 hne2 f1 f2
      hL1 hL12 (by omega) ho1 ⟨j, rfl⟩ hd hf1 hf2 hm1 hm2 hrem

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
