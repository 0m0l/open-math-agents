import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1`

Splits Regime `2B-SubB` (`11 <= n <= 39` odd, final 15 odd orders) into:
* `H1`: Combined `e(C1) + e(C2) + cr(C1, C2)` + single-vertex `a0` + linear small-`L` `C1` cross bounds.
* `H2`: Regime `2B-SubB` (`11 <= n <= 39` odd) closure via `OddShiftDFLY` + `asym_dfly_dp2_km1_exact`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1

open SimpleGraph Finset

private def SubBEdgeC1Prop : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 39 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
  ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
  ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
  n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
  (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
  (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
  (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
  let k := (n - 1) / 2
  let d1 := L1 - n
  let d2 := L2 - n
  let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
  let eO := fun L => if k = 5 ∧ L = 13 then 26 else L + 2 + ((k - 2) / 3) * L + ((k - 2) % 3) * ((L - 1) / 2)
  let c12 := if L2 ≤ 2 * L1 - 7 then min (L1 * L2 / 4) (if L2 = L1 then (if L1 = 13 then 40 else if L1 = 15 then 52 else if L1 = 17 then 59 else if L1 = 19 then 68 else if L1 = 21 then 76 else 4 * L1) else if L2 = L1 + 2 then 8 * L2 else if L2 = L1 + 4 then 11 * L2 else if L2 = L1 + 6 then 14 * L2 else L1 * L2) else L1 * L2
  let a0 := fun L d => min ((L - 1) / 2) ((4 * L) / (d + 6))
  let crR := fun L d r => if d = 2 ∧ L = 13 then 32 * r + 16 else if d = 2 ∧ L = 15 then 40 * r + 16 else if d = 2 ∧ L = 17 then 56 * r + 8 else if d = 2 ∧ L = 19 then 56 * r + 16 else if d = 2 ∧ L = 21 then 56 * r + 24 else min (8 * a0 L d * r) ((3 * L + 14) * r + L)
  (G.induce (univ.image f1 : Set (Fin m))).edgeFinset.card + (G.induce (univ.image f2 : Set (Fin m))).edgeFinset.card +
    (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤ eO L1 + eO L2 + c12 ∧
  (∀ v ∈ S, (Finset.univ.filter (fun i : Fin L1 => G.Adj v (f1 i))).card ≤ a0 L1 d1 ∧ (Finset.univ.filter (fun j : Fin L2 => G.Adj v (f2 j))).card ≤ a0 L2 d2) ∧
  (∀ R ⊆ S, 8 * ∑ v ∈ R, (Finset.univ.filter (fun i : Fin L1 => G.Adj v (f1 i))).card ≤ crR L1 d1 R.card ∧
            8 * ∑ v ∈ R, (Finset.univ.filter (fun j : Fin L2 => G.Adj v (f2 j))).card ≤ crR L2 d2 R.card)

private def SubBCloseProp : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 39 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
  ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
  ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
  n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
  (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
  let k := (n - 1) / 2
  let d1 := L1 - n
  let d2 := L2 - n
  let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
  let eO := fun L => if k = 5 ∧ L = 13 then 26 else L + 2 + ((k - 2) / 3) * L + ((k - 2) % 3) * ((L - 1) / 2)
  let c12 := if L2 ≤ 2 * L1 - 7 then min (L1 * L2 / 4) (if L2 = L1 then (if L1 = 13 then 40 else if L1 = 15 then 52 else if L1 = 17 then 59 else if L1 = 19 then 68 else if L1 = 21 then 76 else 4 * L1) else if L2 = L1 + 2 then 8 * L2 else if L2 = L1 + 4 then 11 * L2 else if L2 = L1 + 6 then 14 * L2 else L1 * L2) else L1 * L2
  let a0 := fun L d => min ((L - 1) / 2) ((4 * L) / (d + 6))
  let crR := fun L d r => if d = 2 ∧ L = 13 then 32 * r + 16 else if d = 2 ∧ L = 15 then 40 * r + 16 else if d = 2 ∧ L = 17 then 56 * r + 8 else if d = 2 ∧ L = 19 then 56 * r + 16 else if d = 2 ∧ L = 21 then 56 * r + 24 else min (8 * a0 L d * r) ((3 * L + 14) * r + L)
  (G.induce (univ.image f1 : Set (Fin m))).edgeFinset.card + (G.induce (univ.image f2 : Set (Fin m))).edgeFinset.card +
    (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤ eO L1 + eO L2 + c12 →
  (∀ v ∈ S, (Finset.univ.filter (fun i : Fin L1 => G.Adj v (f1 i))).card ≤ a0 L1 d1 ∧ (Finset.univ.filter (fun j : Fin L2 => G.Adj v (f2 j))).card ≤ a0 L2 d2) →
  (∀ R ⊆ S, 8 * ∑ v ∈ R, (Finset.univ.filter (fun i : Fin L1 => G.Adj v (f1 i))).card ≤ crR L1 d1 R.card ∧
            8 * ∑ v ∈ R, (Finset.univ.filter (fun j : Fin L2 => G.Adj v (f2 j))).card ≤ crR L2 d2 R.card) →
  ∀ A B : Finset (Fin m), 2 * k ≤ S.card → A ⊆ S → B ⊆ S → Disjoint A B → 4 * k + 1 ≤ 5 * A.card → A.card ≤ B.card → B.card ≤ 3 * k + 1 →
  (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) → (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) →
  8 * (G.induce (S : Set (Fin m))).edgeFinset.card + 8 * k ≤ (A.card + B.card) ^ 2 + 4 * A.card * B.card + 8 * k * (S.card - (A.card + B.card)) + 12 * S.card →
  6 * (G.edgeFinset.card + k * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Combined `eO + O-O v4` and small-`L` `C1` linear cross bounds (`11 <= n <= 39` odd). -/
def H1 : Prop := SubBEdgeC1Prop

/-- Regime `2B-SubB` (`11 <= n <= 39` odd) closure given `H1`. -/
def H2 : Prop := SubBCloseProp

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 n m hn hn39 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2 k S A B hS_def hS2k hAS hBS hdisjAB hA5 hAB hBhi hdA hdB h8e
  subst hS_def
  obtain ⟨heC, ha0, hcrR⟩ := @h1 n m hn hn39 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
  exact @h2 n m hn hn39 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 heC ha0 hcrR A B hS2k hAS hBS hdisjAB hA5 hAB hBhi hdA hdB h8e

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
