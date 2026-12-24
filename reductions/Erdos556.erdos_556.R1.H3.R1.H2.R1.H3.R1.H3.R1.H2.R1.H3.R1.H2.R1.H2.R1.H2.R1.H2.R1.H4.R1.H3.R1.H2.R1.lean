import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H2.R1`

Splits Regime `2B-SubA` (`11 <= n <= 39` odd, final 15 odd orders of Odd Erdős Problem 556) into 4 decoupled leaves:
* `H1`: `EdgeCapProp` (`e(C1) + e(C2) + cr(C1, C2)` via `OddSharpOO_v3` + `equal_oo_bound_v4` + `ThmD1`).
* `H2`: `C1P2Prop` (single-vertex `a0` + linear small-`L` `C1` cross bounds + `P_2 (d = 2)` threshold `tp2d2Val`).
* `H3`: Regime `2B-SubA` closure for `11 <= n <= 23` odd (`k = 5..11`).
* `H4`: Regime `2B-SubA` closure for `25 <= n <= 39` odd (`k = 12..19`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1

open SimpleGraph Finset

private def eOVal (k L : ℕ) : ℕ :=
  if k = 5 ∧ L = 13 then 26 else L + 2 + ((k - 2) / 3) * L + ((k - 2) % 3) * ((L - 1) / 2)

private def c12Val (L1 L2 : ℕ) : ℕ :=
  if L2 ≤ 2 * L1 - 7 then
    min (L1 * L2 / 4)
      (if L2 = L1 then
        if L1 = 13 then 40 else if L1 = 15 then 52 else if L1 = 17 then 59
        else if L1 = 19 then 68 else if L1 = 21 then 76 else 4 * L1
       else if L2 = L1 + 2 then 8 * L2 else if L2 = L1 + 4 then 11 * L2 else if L2 = L1 + 6 then 14 * L2 else L1 * L2)
  else L1 * L2

private def a0Val (L d : ℕ) : ℕ :=
  min ((L - 1) / 2) ((4 * L) / (d + 6))

private def crRVal (L d r : ℕ) : ℕ :=
  if r = 0 then 0
  else if d = 2 ∧ L = 13 then (if r = 1 then 48 else 32 * r + 8)
  else if d = 2 ∧ L = 15 then 40 * r + 16
  else if d = 2 ∧ L = 17 then 56 * r + 8
  else if d = 2 ∧ L = 19 then 56 * r + 16
  else if d = 2 ∧ L = 21 then 56 * r + 24
  else min (8 * a0Val L d * r) ((3 * L + 14) * r + L)

private def tp2d2Val (L : ℕ) : ℕ :=
  if L = 13 then 4
  else if L = 15 then 4
  else if L = 17 then 5
  else if L = 21 ∨ L = 23 ∨ L = 29 then (L + 2) / 3
  else (L + 4) / 3

private def EdgeCapProp : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 39 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        let k := (n - 1) / 2
        (G.induce (univ.image f1 : Set (Fin m))).edgeFinset.card ≤ eOVal k L1 ∧
          (G.induce (univ.image f2 : Set (Fin m))).edgeFinset.card ≤ eOVal k L2 ∧
          (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤ c12Val L1 L2

private def C1P2Prop : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 39 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        let d1 := L1 - n
        let d2 := L2 - n
        let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
        (∀ v ∈ S, (Finset.univ.filter (fun i : Fin L1 => G.Adj v (f1 i))).card ≤ a0Val L1 d1 ∧ (Finset.univ.filter (fun j : Fin L2 => G.Adj v (f2 j))).card ≤ a0Val L2 d2) ∧
        (∀ R : Finset (Fin m), (∀ v ∈ R, v ∉ Set.range f1) → 8 * ∑ v ∈ R, (Finset.univ.filter (fun i : Fin L1 => G.Adj v (f1 i))).card ≤ crRVal L1 d1 R.card) ∧
        (∀ R ⊆ S, 8 * ∑ v ∈ R, (Finset.univ.filter (fun j : Fin L2 => G.Adj v (f2 j))).card ≤ crRVal L2 d2 R.card) ∧
        (L1 = n + 2 → ∀ u ∈ S, ∀ w ∈ S, ∀ v ∈ S, u ≠ v → u ≠ w → w ≠ v → G.Adj u w → G.Adj w v →
          min (Finset.univ.filter (fun i : Fin L1 => G.Adj u (f1 i))).card (Finset.univ.filter (fun i : Fin L1 => G.Adj v (f1 i))).card ≤ tp2d2Val L1) ∧
        (L2 = n + 2 → ∀ u ∈ S, ∀ w ∈ S, ∀ v ∈ S, u ≠ v → u ≠ w → w ≠ v → G.Adj u w → G.Adj w v →
          min (Finset.univ.filter (fun j : Fin L2 => G.Adj u (f2 j))).card (Finset.univ.filter (fun j : Fin L2 => G.Adj v (f2 j))).card ≤ tp2d2Val L2)

private def SubABand (lo hi : ℕ) : Prop :=
  ∀ n m : ℕ, lo ≤ n → n ≤ hi → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ n + 12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        let k := (n - 1) / 2
        let fa := (fun k t m' => if m' ≤ t then m' * (m' - 1) / 2 else if m' ≤ 2 * k then t * (t - 1) / 2 + ((m' + 1) / 2) * ((m' + 2) / 2) - ((t + 1) / 2) * ((t + 2) / 2) else t * (t - 1) / 2 + k * (k + 1) - ((t + 1) / 2) * ((t + 2) / 2) + k * (m' - 2 * k)) k
        let S := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
        let eS := (G.induce (S : Set (Fin m))).edgeFinset.card
        ((S.card < 2 * k) ∨
         (2 * k ≤ S.card ∧ ∃ t : ℕ, 3 ≤ t ∧ t ≤ 2 * k ∧ eS ≤ fa t S.card ∧
           (∀ U : Finset (Fin m), U ⊆ S →
             8 * eS + 8 * k ≤
               8 * (G.induce ((S \ U : Finset (Fin m)) : Set (Fin m))).edgeFinset.card +
                 8 * k * U.card + 8 * S.card + 4 * U.card →
             (G.induce ((S \ U : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ fa t (S.card - U.card)) ∧
           (4 ≤ t → ∃ H0 : Finset (Fin m), H0 ⊆ S ∧ H0.card = t ∧
             ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card))) →
        6 * (G.edgeFinset.card + k * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

def H1 : Prop := EdgeCapProp

def H2 : Prop := C1P2Prop

def H3 : Prop := EdgeCapProp → C1P2Prop → SubABand 11 23

def H4 : Prop := EdgeCapProp → C1P2Prop → SubABand 25 39

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n m hn hn39 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
  by_cases h23 : n ≤ 23
  · exact @h3 h1 h2 n m hn h23 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2
      hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
  · have h25 : 25 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
    exact @h4 h1 h2 n m h25 hn39 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2
      hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
