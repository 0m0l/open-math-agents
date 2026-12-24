import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1`

Splits Regime `2B-SubA` (`65 <= n <= 79` odd, `n + 2 <= L1 <= L2 <= n + 12`) cleanly into two
sub-512 KiB proof leaves:
* `H1`: 5-way Sharp O-O cross-edge oracle (`equal <= 4*L2`, `gap2 <= 9*L2`, `gap4 <= 13*L2`, `gap6 <= 16*L2`, `four_clique`).
* `H2`: Regime `2B-SubA` closure via `OddCycleLib_2_ThmD1` + `OddP2Split_v2` + `OddWillCross` + exact `decide`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open SimpleGraph Finset

/-- 5-way Sharp O-O cross-edge bounds on `Fin m` (`13 <= L1 <= L2 <= 2*L1 - 7`). -/
def H1 : Prop :=
  ∀ (m L1 L2 : ℕ) [NeZero L1] [NeZero L2] (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
    13 ≤ L1 → L1 ≤ L2 → L2 ≤ 2 * L1 - 7 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
    (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
    ¬ (cycleGraph (L1 - 2) ⊑ G) →
    let cr := (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card
    (L2 = L1 → cr ≤ 4 * L2) ∧ (L2 = L1 + 2 → cr ≤ 9 * L2) ∧
      (L2 = L1 + 4 → cr ≤ 13 * L2) ∧ (L2 = L1 + 6 → cr ≤ 16 * L2) ∧ 4 * cr ≤ L1 * L2

/-- Regime `2B-SubA` (`65 <= n <= 79` odd, `L2 <= n + 12`) given specialized O-O bounds. -/
def H2 : Prop :=
  ∀ n m : ℕ, 65 ≤ n → n ≤ 79 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        let cr := (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card
        (L2 = L1 → cr ≤ 4 * L2) → (L2 = L1 + 2 → cr ≤ 9 * L2) →
        (L2 = L1 + 4 → cr ≤ 13 * L2) → (L2 = L1 + 6 → cr ≤ 16 * L2) → 4 * cr ≤ L1 * L2 →
        let k := (n - 1) / 2
        let fa := (fun k t m' => if m' ≤ t then m' * (m' - 1) / 2 else if m' ≤ 2 * k then t * (t - 1) / 2 + ((m' + 1) / 2) * ((m' + 2) / 2) - ((t + 1) / 2) * ((t + 2) / 2) else t * (t - 1) / 2 + k * (k + 1) - ((t + 1) / 2) * ((t + 2) / 2) + k * (m' - 2 * k)) k
        let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
        let eS := (G.induce (S : Set (Fin m))).edgeFinset.card
        ((S.card ≤ 2 * k ∧ eS ≤ k * S.card) ∨
         (2 * k ≤ S.card ∧ ∃ t : ℕ, 3 ≤ t ∧ t ≤ 2 * k ∧ eS ≤ fa t S.card ∧
           (∀ U : Finset (Fin m), U ⊆ S →
             2 * eS ≤ 2 * (G.induce ((S \ U : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + 2 * (S.card - U.card) + U.card →
             2 * eS ≤ 2 * fa t (S.card - U.card) + 2 * (S.card - U.card) + U.card) ∧
           (4 ≤ t → ∃ H0 : Finset (Fin m), H0 ⊆ S ∧ H0.card = t ∧
             ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card))) →
        6 * (G.edgeFinset.card + k * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 n m hn hn79 hodd hm_lo hm_hi G _ hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
  dsimp only
  intro hsubA
  have hno_pred1 : ¬ (cycleGraph (L1 - 2) ⊑ G) := by
    refine hm1 (L1 - 2) (by omega) (by omega) ?_
    rcases ho1 with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩
  obtain ⟨heq, hgap2, hgap4, hgap6, h4c⟩ := h1 m L1 L2 G f1 f2 (by omega) hL12 (by omega) ho1 ho2 hd hf1 hf2 hno_pred1
  exact @h2 n m hn hn79 hodd hm_lo hm_hi G _ hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2 heq hgap2 hgap4 hgap6 h4c hsubA

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
