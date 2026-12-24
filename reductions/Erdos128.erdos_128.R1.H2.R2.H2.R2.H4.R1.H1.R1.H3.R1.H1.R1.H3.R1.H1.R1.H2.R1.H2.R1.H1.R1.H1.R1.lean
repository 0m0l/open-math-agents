import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Split the cycle palette and retain the degree bounds forced by the maximum edge. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let a j := (g j).1; let b j := c (a j)
  let U := N (a 0) ∪ N (a 2)
  let I := N (a 0) ∩ N (a 2)
  G.CliqueFree 3 → 36 ≤ n → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
  3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
  n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → 2 * n ^ 2 < 125 * E (N u ∪ N v) →
  (∀ x, 10 * d x < 3 * n) →
  (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ j, G.Adj (a j) (a (j + 1))) →
  (∀ x, (univ.filter fun j => G.Adj x (a j)).card ≤ 2) →
  (∀ (x : R) j, G.Adj (a (j - 1)) x.1 → G.Adj (a (j + 1)) x.1 → d x.1 ≤ d (a j)) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n / 2) : ℚ) ≤ ∑ x, w x →
    (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
    ∀ T, Disjoint S T → G.IsIndepSet T →
    S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
    (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
  (∀ j, n < 4 * d (a j) ↔ j = 0 ∨ j = 2) →
  2 * U.ncard < n → n < 2 * (U ∪ {x | c x = b 0}).ncard →
  (∀ x ∈ U, 4 * d x < n) → (∀ x ∈ I, ∀ y ∈ U, ¬ G.Adj x y) →
  b 0 = b 2 → b 3 = b 1 → n < 2 * (U.ncard + I.ncard) →
  b 0 = c u → 24*n < 100*d v →
  (∀ x ∈ U, n + 4*d x < 4*(d u+d v)) →
  (∀ x ∈ N v, d x ≤ d u) → b 1 = c v → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let a j := (g j).1; let b j := c (a j)
  let U := N (a 0) ∪ N (a 2)
  let I := N (a 0) ∩ N (a 2)
  G.CliqueFree 3 → 36 ≤ n → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
  3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
  n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → 2 * n ^ 2 < 125 * E (N u ∪ N v) →
  (∀ x, 10 * d x < 3 * n) →
  (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ j, G.Adj (a j) (a (j + 1))) →
  (∀ x, (univ.filter fun j => G.Adj x (a j)).card ≤ 2) →
  (∀ (x : R) j, G.Adj (a (j - 1)) x.1 → G.Adj (a (j + 1)) x.1 → d x.1 ≤ d (a j)) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n / 2) : ℚ) ≤ ∑ x, w x →
    (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
    ∀ T, Disjoint S T → G.IsIndepSet T →
    S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
    (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
  (∀ j, n < 4 * d (a j) ↔ j = 0 ∨ j = 2) →
  2 * U.ncard < n → n < 2 * (U ∪ {x | c x = b 0}).ncard →
  (∀ x ∈ U, 4 * d x < n) → (∀ x ∈ I, ∀ y ∈ U, ¬ G.Adj x y) →
  b 0 = b 2 → b 3 = b 1 → n < 2 * (U.ncard + I.ncard) →
  b 0 = c u → 24*n < 100*d v →
  (∀ x ∈ U, n + 4*d x < 4*(d u+d v)) →
  (∀ x ∈ N v, d x ≤ d u) → b 4 = c v → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ V _ G _ c u v g n e N d E R q a b U I hTF hn huv hdu h41
    helo hehi h4 hmax hsum hR hRhi hElo hEhi hEuv hd hc hInd hPair hCycle hInj
    hFilter hHits hCut hMix hHigh hU hUC hLow hIso hSame hRepeat hAvoid hUI hcu
  have hv : 24*n < 100*d v := by omega
  have hUcap (x : V) (hx : x ∈ U) : n + 4*d x < 4*(d u + d v) := by
    rcases hx with h | h
    · have hh := (hHigh 0).2 (Or.inl rfl)
      have hm := hmax (a 0) x h
      omega
    · have hh := (hHigh 2).2 (Or.inr rfl)
      have hm := hmax (a 2) x h
      omega
  have hVcap (x : V) (hx : x ∈ N v) : d x ≤ d u := by
    have hm := hmax v x hx
    omega
  have hpal : b 1 = c v ∨ b 4 = c v := by
    have h01 : c u ≠ b 1 := fun h => c.valid (hCycle 0) (hcu.trans h)
    have h34 : b 1 ≠ b 4 := fun h => c.valid (hCycle 3) (hRepeat.trans h)
    have h40 : b 4 ≠ c u := fun h => c.valid (hCycle 4) (h.trans hcu.symm)
    exact (by decide : ∀ p q t s : Fin 3, p ≠ q → p ≠ t → t ≠ s → s ≠ p →
      t = q ∨ s = q) _ _ _ _ (c.valid huv) h01 h34 h40
  rcases hpal with hp | hp
  · exact h₁ V G c u v g hTF hn huv hdu h41 helo hehi h4 hmax hsum hR hRhi hElo hEhi
      hEuv hd hc hInd hPair hCycle hFilter hHits hCut hMix hHigh hU hUC hLow hIso hSame
      hRepeat hUI hcu hv hUcap hVcap hp
  · exact h₂ V G c u v g hTF hn huv hdu h41 helo hehi h4 hmax hsum hR hRhi hElo hEhi
      hEuv hd hc hInd hPair hCycle hFilter hHits hCut hMix hHigh hU hUC hLow hIso hSame
      hRepeat hUI hcu hv hUcap hVcap hp

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

