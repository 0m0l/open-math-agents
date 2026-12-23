import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1

/-!
The high-degree vertices of the residual five-cycle form an independent set.
If there are two, their common neighborhood must absorb the excess of their
degree sum over half the order. Neighbors of every high anchor have degree
strictly below one quarter of the order.
-/

open scoped Classical
open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-- Exactly one high anchor. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V)
    (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)) (i : Fin 5),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
    let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
    G.CliqueFree 3 → 36 ≤ n → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
    3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
    n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → 2 * n ^ 2 < 125 * E (N u ∪ N v) →
    (∀ x, 10 * d x < 3 * n) →
    (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∀ j, G.Adj (g j).1 (g (j + 1)).1) → Function.Injective g →
    (∑ i, d (g i).1) ≤ 2 * n →
    (∀ x, (univ.filter fun j => G.Adj x (g j).1).card ≤ 2) →
    (∀ (x : R) j, G.Adj (g (j - 1)).1 x.1 → G.Adj (g (j + 1)).1 x.1 → d x.1 ≤ d (g j).1) →
    (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (↑(n / 2) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
    (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
      ∀ T, Disjoint S T → G.IsIndepSet T →
      S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
      (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
    (∀ j x, n < 4 * d (g j).1 → G.Adj (g j).1 x → 4 * d x < n) →
    (∀ j, n < 4 * d (g j).1 ↔ j = i) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- Two high anchors at distance two, with a lower bound on their overlap. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V)
    (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)) (i : Fin 5),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
    let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
    G.CliqueFree 3 → 36 ≤ n → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
    3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
    n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → 2 * n ^ 2 < 125 * E (N u ∪ N v) →
    (∀ x, 10 * d x < 3 * n) →
    (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∀ j, G.Adj (g j).1 (g (j + 1)).1) → Function.Injective g →
    (∑ i, d (g i).1) ≤ 2 * n →
    (∀ x, (univ.filter fun j => G.Adj x (g j).1).card ≤ 2) →
    (∀ (x : R) j, G.Adj (g (j - 1)).1 x.1 → G.Adj (g (j + 1)).1 x.1 → d x.1 ≤ d (g j).1) →
    (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (↑(n / 2) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
    (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
      ∀ T, Disjoint S T → G.IsIndepSet T →
      S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
      (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
    (∀ j x, n < 4 * d (g j).1 → G.Adj (g j).1 x → 4 * d x < n) →
    (∀ j, n < 4 * d (g j).1 ↔ j = i ∨ j = i + 2) →
    2 * (d (g i).1 + d (g (i + 2)).1) < n + 2 * (N (g i).1 ∩ N (g (i + 2)).1).ncard →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro hOne hTwo V instV G instG c u v g n e N d E R q p ht hn huv hdu h41
    hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi huvlo hdeg _hmin hc hind hpair
    hcycle hinj hsum hfilter hreplace hcuts hmixed hhigh
  obtain ⟨i, hi, _, _⟩ := hhigh
  have edgeBound : 2 * (d u + d v) ≤ n := by omega
  have lowNeighbor (j : Fin 5) (x : V) (hj : n < 4 * d (g j).1)
      (h : G.Adj (g j).1 x) : 4 * d x < n := by
    have := hmax _ _ h
    omega
  have notAdjacent (a b : Fin 5)
      (ha : n < 4 * d (g a).1) (hb : n < 4 * d (g b).1) :
      ¬ G.Adj (g a).1 (g b).1 := fun hab =>
    (Nat.not_lt_of_ge (Nat.le_of_lt hb)) (lowNeighbor a (g b).1 ha hab)
  have possible (a b : Fin 5)
      (ha : n < 4 * d (g a).1) (hb : n < 4 * d (g b).1) :
      b = a ∨ b = a + 2 ∨ b = a + 3 := by
    have positions := (by decide : ∀ a b : Fin 5,
      b = a ∨ b = a + 2 ∨ b = a + 3 ∨ b = a + 1 ∨ b + 1 = a) a b
    rcases positions with h | h | h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (notAdjacent a (a + 1) ha hb (hcycle a)).elim
    · exact (notAdjacent b a hb ha (h ▸ hcycle b)).elim
  have solveTwo (a : Fin 5) (ha : n < 4 * d (g a).1)
      (hb : n < 4 * d (g (a + 2)).1) :
      ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2 := by
    have pair (j : Fin 5) : n < 4 * d (g j).1 ↔ j = a ∨ j = a + 2 := by
      constructor
      · intro hj
        rcases possible a j ha hj with h | h | rfl
        · exact Or.inl h
        · exact Or.inr h
        · have eq := (by decide : ∀ a : Fin 5, (a + 2) + 1 = a + 3) a
          exact (notAdjacent (a + 2) (a + 3) hb hj (eq ▸ hcycle (a + 2))).elim
      · rintro (rfl | rfl)
        · exact ha
        · exact hb
    have unionBound := hpair _ _ (notAdjacent a (a + 2) ha hb)
    have counting : (N (g a).1 ∪ N (g (a + 2)).1).ncard +
        (N (g a).1 ∩ N (g (a + 2)).1).ncard =
        d (g a).1 + d (g (a + 2)).1 := Set.ncard_union_add_ncard_inter _ _
    have overlap : 2 * (d (g a).1 + d (g (a + 2)).1) <
        n + 2 * (N (g a).1 ∩ N (g (a + 2)).1).ncard := by
      omega
    exact hTwo V G c u v g a ht hn huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo
      hrhi huvlo hdeg hc hind hpair hcycle hinj hsum hfilter hreplace hcuts hmixed lowNeighbor pair overlap
  by_cases hOther : ∃ j, j ≠ i ∧ n < 4 * d (g j).1
  · obtain ⟨j, hji, hj⟩ := hOther
    rcases possible i j hi hj with h | rfl | rfl
    · exact (hji h).elim
    · exact solveTwo i hi hj
    · have eq := (by decide : ∀ i : Fin 5, (i + 3) + 2 = i) i
      exact solveTwo (i + 3) hj (eq.symm ▸ hi)
  · have only (j : Fin 5) : n < 4 * d (g j).1 ↔ j = i := by
      constructor
      · intro hj
        by_contra hji
        exact hOther ⟨j, hji, hj⟩
      · rintro rfl
        exact hi
    exact hOne V G c u v g i ht hn huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo
      hrhi huvlo hdeg hc hind hpair hcycle hinj hsum hfilter hreplace hcuts hmixed lowNeighbor only

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
