import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1`

Splits Case `r_o = 1` tiny finite core (`11 <= n <= 53` odd) into four modular sub-512 KiB leaves:
* `H1`: Voss-Zuluaga (1977) peeling for all odd `n >= 11`.
* `H2`: Internal odd-cycle chord oracle (`e(O) <= eO_clean(n, L1)` via `ThmD1_n` and `thm_eO_11_13`).
* `H3`: External cross-degree oracle (`a0`, `C1`, `P2`, and sharp `L1 in {13,15,17,19,21,23,29}`).
* `H4`: Main assembly for `11 <= n <= 53` odd given `H1`, `H2`, `H3`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset

private def VZ11 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → Odd n → n ≤ m →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ v : Fin m, (G.induce {u | u ≠ v}).Connected) → ¬ G.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ G)) →
      ∃ v : Fin m, G.degree v ≤ (n - 1) / 2

private def EOOracle : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 53 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        let O : Finset (Fin m) := Finset.univ.image f1
        let M := (n - 5) / 2
        (G.induce (O : Set (Fin m))).edgeFinset.card ≤
          min ((n - 1) / 2 * L1) (L1 + 2 + (M / 3) * L1 + (M % 3) * ((L1 - 1) / 2)) ∧
        (n = 11 → L1 = 13 → (G.induce (O : Set (Fin m))).edgeFinset.card ≤ 26)

private def CrossOracle : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 53 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
        (∀ u, u ∉ Set.range f1 → dO u ≤ min ((L1 - 1) / 2) ((4 * L1) / (L1 - n + 6))) ∧
        (∀ u v, u ∉ Set.range f1 → v ∉ Set.range f1 → u ≠ v →
          min (dO u) (dO v) ≤ (3 * L1 + 14) / 8 ∧
          (L1 = 13 → min (dO u) (dO v) ≤ 4) ∧
          (L1 = 19 → min (dO u) (dO v) ≤ 7 ∧ (8 ≤ max (dO u) (dO v) → min (dO u) (dO v) ≤ 6))) ∧
        (∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
          u ≠ v → G.Adj u w → G.Adj w v →
          min (dO u) (dO v) ≤ (if 4 ≤ L1 - n then L1 / 3 else (L1 + 4) / 3) ∧
          (L1 = 15 → min (dO u) (dO v) ≤ 4) ∧
          (L1 = 17 → min (dO u) (dO v) ≤ 5) ∧
          ((L1 = 21 ∨ L1 = 23 ∨ L1 = 29) → 3 * min (dO u) (dO v) ≤ L1 + 2))

private def TinyGoal : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 53 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Voss-Zuluaga (1977) peeling for all odd `n >= 11`. -/
def H1 : Prop := VZ11

/-- Internal odd-cycle chord oracle (`11 <= n <= 53` odd). -/
def H2 : Prop := EOOracle

/-- External cross-degree oracle (`11 <= n <= 53` odd). -/
def H3 : Prop := CrossOracle

/-- Main assembly for `11 <= n <= 53` odd given `VZ11`, `EOOracle`, and `CrossOracle`. -/
def H4 : Prop := VZ11 → EOOracle → CrossOracle → TinyGoal

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 h3 h4 => h4 h1 h2 h3

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
