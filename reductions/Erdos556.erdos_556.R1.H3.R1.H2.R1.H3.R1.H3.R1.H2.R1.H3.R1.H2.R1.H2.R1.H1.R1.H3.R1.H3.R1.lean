import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1`

Splits Regime `2B-SubB` (`109 <= n <= 149` odd, `n + 2 <= L1 <= L2 <= n + 12`) cleanly into two
sub-512 KiB proof leaves:
* `H1`: 5-way Sharp O-O cross-edge oracle (`global_diag`, `equal`, `gap2`, `gap4`, `four_clique`).
* `H2`: Regime `2B-SubB` algebraic closure given the specialized O-O bounds.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

open SimpleGraph Finset

/-- 5-way Sharp O-O cross-edge bounds on `Fin m` (`50 <= L1 <= L2 <= L1 + 10`). -/
def H1 : Prop :=
  ∀ (m L1 L2 : ℕ) [NeZero L1] [NeZero L2] (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
    50 ≤ L1 → L1 ≤ L2 → L2 - L1 ≤ 10 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
    (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
    ¬ (cycleGraph (L1 - 2) ⊑ G) →
    let cr := (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card
    cr ≤ (4 * (L2 - L1) + 12) * L2 ∧ (L2 = L1 → cr ≤ 4 * L2) ∧
      (L2 = L1 + 2 → cr ≤ 12 * L2) ∧ (L2 = L1 + 4 → cr ≤ 18 * L2) ∧ 4 * cr ≤ L1 * L2

/-- Regime `2B-SubB` (`109 <= n <= 149` odd, `L2 <= n + 12`) given specialized O-O bounds. -/
def H2 : Prop :=
  ∀ n m : ℕ, 109 ≤ n → n ≤ 149 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        let cr := (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card
        cr ≤ (4 * (L2 - L1) + 12) * L2 → (L2 = L1 → cr ≤ 4 * L2) →
        (L2 = L1 + 2 → cr ≤ 12 * L2) → (L2 = L1 + 4 → cr ≤ 18 * L2) → 4 * cr ≤ L1 * L2 →
        ∀ (S A B : Finset (Fin m)),
          S = Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2) →
          (∀ T : Finset (Fin m), T ⊆ S → (G.induce (T : Set (Fin m))).edgeFinset.card ≤ ((n - 1) / 2) * T.card) →
          n - 1 ≤ S.card → A ⊆ S → B ⊆ S → Disjoint A B →
          n ≤ 6 * A.card → A.card ≤ B.card → B.card ≤ (3 * n - 1) / 2 →
          (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) →
          (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) →
          8 * (G.induce (S : Set (Fin m))).edgeFinset.card ≤
            (A.card + B.card) ^ 2 + 4 * A.card * B.card +
              4 * (n - 1) * (S.card - (A.card + B.card)) + 4 * S.card →
          6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 n m hn hn149 hodd hm_lo hm_hi G _ hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2 S A B hSeq hsubS hSge hAS hBS hdAB hA6 hAB hBhi hdA hdB heS
  have hno_pred1 : ¬ (cycleGraph (L1 - 2) ⊑ G) := by
    refine hm1 (L1 - 2) (by omega) (by omega) ?_
    rcases ho1 with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩
  obtain ⟨hgd, heq, hgap2, hgap4, h4c⟩ := h1 m L1 L2 G f1 f2 (by omega) hL12 (by omega) ho1 ho2 hd hf1 hf2 hno_pred1
  exact @h2 n m hn hn149 hodd hm_lo hm_hi G _ hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2 hgd heq hgap2 hgap4 h4c S A B hSeq hsubS hSge hAS hBS hdAB hA6 hAB hBhi hdA hdB heS

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
