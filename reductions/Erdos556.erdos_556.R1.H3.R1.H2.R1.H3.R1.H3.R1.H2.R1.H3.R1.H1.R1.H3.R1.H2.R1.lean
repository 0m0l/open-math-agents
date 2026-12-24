import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1`

Splits Regime `2B-SubA` (`261 <= n` odd, `n + 2 <= L1 <= L2 <= n + 16`) cleanly into two
sub-512 KiB proof leaves:
* `H1`: Sharp O-O cross-edge bounds (`4*L2` at `L2 = L1`, `12*L2` at `L2 = L1 + 2`,
  and `(4*(L2 - L1) + 12)*L2` for `L2 - L1 <= 14`) on `Fin m`.
* `H2`: Regime `2B-SubA` algebraic closure given the sharp O-O cross-edge oracle.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1

open SimpleGraph Finset

/-- Sharp O-O cross-edge bounds on `Fin m`. -/
def H1 : Prop :=
  ∀ (m L1 L2 : ℕ) [NeZero L1] [NeZero L2] (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
    50 ≤ L1 → L1 ≤ L2 → L2 - L1 ≤ 14 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
    (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
    ¬ (cycleGraph (L1 - 2) ⊑ G) →
    let cr := (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card
    cr ≤ (4 * (L2 - L1) + 12) * L2 ∧ (L2 = L1 → cr ≤ 4 * L2) ∧ (L2 = L1 + 2 → cr ≤ 12 * L2)

/-- Regime `2B-SubA` given the sharp O-O cross-edge oracle. -/
def H2 : Prop :=
  (∀ (m L1 L2 : ℕ) [NeZero L1] [NeZero L2] (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
    50 ≤ L1 → L1 ≤ L2 → L2 - L1 ≤ 14 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
    (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
    ¬ (cycleGraph (L1 - 2) ⊑ G) →
    let cr := (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card
    cr ≤ (4 * (L2 - L1) + 12) * L2 ∧ (L2 = L1 → cr ≤ 4 * L2) ∧ (L2 = L1 + 2 → cr ≤ 12 * L2)) →
  ∀ n m : ℕ, 261 ≤ n → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 16 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
        let eS := (G.induce (S : Set (Fin m))).edgeFinset.card
        ((S.card ≤ n - 1 ∧ eS ≤ ((n - 1) / 2) * S.card) ∨
         (n - 1 ≤ S.card ∧ ∃ t : ℕ, 3 ≤ t ∧ t ≤ n - 1 ∧
           4 * eS + (n - 1) ^ 2 ≤ 2 * (n - 1) * S.card + t ^ 2 + 5 * (n - 1) ∧
           (n ≤ 6 * t → ∃ H0 : Finset (Fin m), H0 ⊆ S ∧ H0.card = t ∧
             ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card))) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
