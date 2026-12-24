import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Rotate the cycle to put the high anchors at 0 and 2. Reflect it so that
positions 1 and 3 share a color. Then split by the high anchors' color
relative to the endpoints of the maximum-degree-sum edge. -/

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
  (∀ j, G.Adj (a j) (a (j + 1))) → Function.Injective g →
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
  b 0 = b 2 → b 3 = b 1 → (∀ x ∈ U, c x ≠ b 0) → n < 2 * (U.ncard + I.ncard) →
  b 0 = c u → False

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
  (∀ j, G.Adj (a j) (a (j + 1))) → Function.Injective g →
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
  b 0 = b 2 → b 3 = b 1 → (∀ x ∈ U, c x ≠ b 0) → n < 2 * (U.ncard + I.ncard) →
  b 0 = c v → False

def H3 : Prop :=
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
  (∀ j, G.Adj (a j) (a (j + 1))) → Function.Injective g →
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
  b 0 = b 2 → b 3 = b 1 → (∀ x ∈ U, c x ≠ b 0) → n < 2 * (U.ncard + I.ncard) →
  b 0 ≠ c u ∧ b 0 ≠ c v → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ h₃ V _ G _ c u v g i n e N d E R q a b U I
    hTF hn huv hdu h41 helo hehi h4 hmax hsum hR hRhi hElo hEhi hEuv hd hc hInd
    hPair hCycle hInj hFilter hReplace hCut hMix hHigh hU hUC hLow hIso hColor hAvoid
  have hpal : b (i + 3) = b (i + 1) ∨ b (i + 4) = b (i + 1) := by
    have h01 : b i ≠ b (i + 1) := c.valid (hCycle i)
    have h23 : b i ≠ b (i + 3) := by
      rw [hColor]
      exact c.valid (by simpa [add_assoc] using hCycle (i + 2))
    have h34 : b (i + 3) ≠ b (i + 4) :=
      c.valid (by simpa [add_assoc] using hCycle (i + 3))
    have h40 : b (i + 4) ≠ b i := c.valid (by simpa [add_assoc] using hCycle (i + 4))
    exact (by decide : ∀ a b d e : Fin 3, a ≠ b → a ≠ d → d ≠ e → e ≠ a →
      d = b ∨ e = b) _ _ _ _ h01 h23 h34 h40
  have run (f : Fin 5 ≃ Fin 5)
      (hstep : ∀ j, (f (j - 1) = f j - 1 ∧ f (j + 1) = f j + 1) ∨
                      (f (j - 1) = f j + 1 ∧ f (j + 1) = f j - 1))
      (hends : (f 0 = i ∧ f 2 = i + 2) ∨ (f 0 = i + 2 ∧ f 2 = i))
      (hRepeat : b (f 3) = b (f 1)) : False := by
    let g' := g ∘ f
    have hcycle' (j : Fin 5) : G.Adj (g' j).1 (g' (j + 1)).1 := by
      change G.Adj (a (f j)) (a (f (j + 1)))
      rcases hstep j with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]
        exact hCycle _
      · rw [h]
        exact (by simpa using hCycle (f j - 1) : G.Adj (a (f j - 1)) (a (f j))).symm
    have hfilter' (x : V) : #(univ.filter fun j => G.Adj x (g' j).1) ≤ 2 := by
      convert hFilter x using 1
      apply Finset.card_bij (fun j _ => f j)
      · intro j hj
        simpa [g', a] using hj
      · intro j _ k _ h
        exact f.injective h
      · intro j hj
        refine ⟨f.symm j, ?_, f.apply_symm_apply j⟩
        simpa [g', a] using hj
    have hreplace' (x : R) (j : Fin 5) :
        G.Adj (g' (j - 1)).1 x.1 → G.Adj (g' (j + 1)).1 x.1 → d x.1 ≤ d (g' j).1 := by
      change G.Adj (a (f (j - 1))) x.1 → G.Adj (a (f (j + 1))) x.1 → d x.1 ≤ d (a (f j))
      rcases hstep j with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr]
      · exact hReplace x (f j)
      · exact fun h k => hReplace x (f j) k h
    have high' (j : Fin 5) : n < 4 * d (g' j).1 ↔ j = 0 ∨ j = 2 := by
      change n < 4 * d (a (f j)) ↔ _
      rw [hHigh]
      rcases hends with ⟨hf0, hf2⟩ | ⟨hf0, hf2⟩
      · rw [← hf2, ← hf0]
        simp
      · rw [← hf0, ← hf2]
        simp [or_comm]
    have hUnion : N (g' 0).1 ∪ N (g' 2).1 = U := by
      change N (a (f 0)) ∪ N (a (f 2)) = U
      rcases hends with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h0, h2]
      exact Set.union_comm _ _
    have hInter : N (g' 0).1 ∩ N (g' 2).1 = I := by
      change N (a (f 0)) ∩ N (a (f 2)) = I
      rcases hends with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h0, h2]
      exact Set.inter_comm _ _
    have hFirst : c (g' 0).1 = b i := by
      change b (f 0) = b i
      rcases hends with ⟨h0, _⟩ | ⟨h0, _⟩
      · rw [h0]
      · rw [h0, ← hColor]
    have hSame : c (g' 0).1 = c (g' 2).1 := by
      change b (f 0) = b (f 2)
      rcases hends with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h0, h2]
      · exact hColor
      · exact hColor.symm
    have hU' : 2 * (N (g' 0).1 ∪ N (g' 2).1).ncard < n := by rwa [hUnion]
    have hUC' : n < 2 * ((N (g' 0).1 ∪ N (g' 2).1) ∪ {x | c x = c (g' 0).1}).ncard := by
      rwa [hUnion, hFirst]
    have hLow' : ∀ x ∈ N (g' 0).1 ∪ N (g' 2).1, 4 * d x < n := by rwa [hUnion]
    have hIso' : ∀ x ∈ N (g' 0).1 ∩ N (g' 2).1,
        ∀ y ∈ N (g' 0).1 ∪ N (g' 2).1, ¬ G.Adj x y := by rwa [hInter, hUnion]
    have hAvoid' : ∀ x ∈ N (g' 0).1 ∪ N (g' 2).1, c x ≠ c (g' 0).1 := by
      rwa [hUnion, hFirst]
    have hOverlap : n < 2 * ((N (g' 0).1 ∪ N (g' 2).1).ncard +
        (N (g' 0).1 ∩ N (g' 2).1).ncard) := by
      rw [hUnion, hInter]
      have ha := (hHigh i).2 (Or.inl rfl)
      have hb := (hHigh (i + 2)).2 (Or.inr rfl)
      have hc := Set.ncard_union_add_ncard_inter (N (a i)) (N (a (i + 2)))
      change U.ncard + I.ncard = d (a i) + d (a (i + 2)) at hc
      omega
    by_cases hcu : c (g' 0).1 = c u
    · exact h₁ V G c u v g' hTF hn huv hdu h41 helo hehi h4 hmax hsum hR hRhi hElo hEhi
        hEuv hd hc hInd hPair hcycle' (hInj.comp f.injective) hfilter' hreplace' hCut hMix
        high' hU' hUC' hLow' hIso' hSame hRepeat hAvoid' hOverlap hcu
    by_cases hcv : c (g' 0).1 = c v
    · exact h₂ V G c u v g' hTF hn huv hdu h41 helo hehi h4 hmax hsum hR hRhi hElo hEhi
        hEuv hd hc hInd hPair hcycle' (hInj.comp f.injective) hfilter' hreplace' hCut hMix
        high' hU' hUC' hLow' hIso' hSame hRepeat hAvoid' hOverlap hcv
    exact h₃ V G c u v g' hTF hn huv hdu h41 helo hehi h4 hmax hsum hR hRhi hElo hEhi
      hEuv hd hc hInd hPair hcycle' (hInj.comp f.injective) hfilter' hreplace' hCut hMix
      high' hU' hUC' hLow' hIso' hSame hRepeat hAvoid' hOverlap ⟨hcu, hcv⟩
  rcases hpal with h | h
  · let f : Fin 5 ≃ Fin 5 :=
      ⟨fun j => i + j, fun j => j - i,
        (by decide : ∀ x y : Fin 5, (x + y) - x = y) i,
        (by decide : ∀ x y : Fin 5, x + (y - x) = y) i⟩
    apply run f
    · intro j
      exact Or.inl ((by decide : ∀ x y : Fin 5, x + (y - 1) = x + y - 1 ∧
        x + (y + 1) = x + y + 1) i j)
    · exact Or.inl ⟨add_zero i, rfl⟩
    · exact h
  · let f : Fin 5 ≃ Fin 5 :=
      ⟨fun j => i + (2 - j), fun j => 2 - (j - i),
        (by decide : ∀ x y : Fin 5, 2 - (x + (2 - y) - x) = y) i,
        (by decide : ∀ x y : Fin 5, x + (2 - (2 - (y - x))) = y) i⟩
    apply run f
    · intro j
      exact Or.inr ((by decide : ∀ x y : Fin 5, x + (2 - (y - 1)) = x + (2 - y) + 1 ∧
        x + (2 - (y + 1)) = x + (2 - y) - 1) i j)
    · exact Or.inr ⟨rfl, add_zero i⟩
    · exact h

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
