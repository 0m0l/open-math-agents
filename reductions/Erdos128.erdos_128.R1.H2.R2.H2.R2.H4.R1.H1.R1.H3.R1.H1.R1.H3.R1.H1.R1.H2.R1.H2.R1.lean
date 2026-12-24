import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-!
The two high anchors either share a color or have distinct colors.
In the latter case, their common neighbors have the middle vertex's color.
The middle color occurs either once or twice on the cycle.
The union of the two neighborhoods can be padded to half using the first
anchor's color. Common neighbors have no edges into the union.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-- The high anchors share a color, and the union avoids that color. -/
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
    let a j := (g j).1
    let b j := c (a j)
    let U := N (a i) ∪ N (a (i + 2))
    let I := N (a i) ∩ N (a (i + 2))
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
    (∀ j, n < 4 * d (a j) ↔ j = i ∨ j = i + 2) →
    2 * U.ncard < n → n < 2 * (U ∪ {x | c x = b i}).ncard →
    (∀ x ∈ U, 4 * d x < n) → (∀ x ∈ I, ∀ y ∈ U, ¬ G.Adj x y) →
    b i = b (i + 2) → (∀ x ∈ U, c x ≠ b i) →
    False

/-- The high anchors differ in color, and the middle color occurs once. -/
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
    let a j := (g j).1
    let b j := c (a j)
    let U := N (a i) ∪ N (a (i + 2))
    let I := N (a i) ∩ N (a (i + 2))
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
    (∀ j, n < 4 * d (a j) ↔ j = i ∨ j = i + 2) →
    2 * U.ncard < n → n < 2 * (U ∪ {x | c x = b i}).ncard →
    (∀ x ∈ U, 4 * d x < n) → (∀ x ∈ I, ∀ y ∈ U, ¬ G.Adj x y) →
    b i ≠ b (i + 2) → (∀ x ∈ I, c x = b (i + 1)) →
    b (i + 1) ≠ b (i + 3) → b (i + 1) ≠ b (i + 4) →
    False

/-- The high anchors differ in color, and the middle color occurs twice. -/
def H3 : Prop :=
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
    let a j := (g j).1
    let b j := c (a j)
    let U := N (a i) ∪ N (a (i + 2))
    let I := N (a i) ∩ N (a (i + 2))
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
    (∀ j, n < 4 * d (a j) ↔ j = i ∨ j = i + 2) →
    2 * U.ncard < n → n < 2 * (U ∪ {x | c x = b i}).ncard →
    (∀ x ∈ U, 4 * d x < n) → (∀ x ∈ I, ∀ y ∈ U, ¬ G.Adj x y) →
    b i ≠ b (i + 2) → (∀ x ∈ I, c x = b (i + 1)) →
    (b (i + 1) = b (i + 3) ∨ b (i + 1) = b (i + 4)) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro hequal hsingle hrepeat V instV G instG c u v g i n e N d E R q p ht hn huv hdu h41
    hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi huvlo hdeg hc hind hpair hcycle hinj
    _hsum hfilter hreplace _hcuts hmixed hlow hhigh hoverlap
  classical
  by_contra hno
  let a (j : Fin 5) := (g j).1
  let b (j : Fin 5) := c (a j)
  let U := N (a i) ∪ N (a (i + 2))
  let I := N (a i) ∩ N (a (i + 2))
  have hfloor (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hm : (↑(n / 2) : ℚ) ≤ ∑ x, w x) :
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0 := by
    by_contra! hcost
    exact hno (fractional_sparse_half G w hw hm hcost)
  have hleft : n < 4 * d (a i) := (hhigh i).2 (Or.inl rfl)
  have hright : n < 4 * d (a (i + 2)) := (hhigh (i + 2)).2 (Or.inr rfl)
  have hcount : U.ncard + I.ncard = d (a i) + d (a (i + 2)) :=
    Set.ncard_union_add_ncard_inter _ _
  change 2 * (d (a i) + d (a (i + 2))) < n + 2 * I.ncard at hoverlap
  have hU : 2 * U.ncard < n := by omega
  have hcap (x : V) (hx : x ∈ U) : 4 * d x < n := by
    rcases hx with h | h
    · exact hlow i x hleft h
    · exact hlow (i + 2) x hright h
  have hiso (x : V) (hx : x ∈ I) (y : V) (hy : y ∈ U) : ¬ G.Adj x y := by
    intro hxy
    rcases hy with h | h
    · exact G.isIndepSet_neighborSet_of_triangleFree ht (a i) hx.1 h hxy.ne hxy
    · exact G.isIndepSet_neighborSet_of_triangleFree ht (a (i + 2)) hx.2 h hxy.ne hxy
  have hcover : n < 2 * (U ∪ {x | c x = b i}).ncard := by
    let C : Set V := {x | c x = b i}
    have hdis : Disjoint (N (a i)) C := by
      rw [Set.disjoint_left]
      intro x hx hcx
      exact c.valid (show G.Adj (a i) x from hx) hcx.symm
    have heq : (N (a i) ∪ C).ncard = d (a i) + C.ncard :=
      Set.ncard_union_eq hdis
    have hle : (N (a i) ∪ C).ncard ≤ (U ∪ C).ncard :=
      Set.ncard_le_ncard (Set.union_subset_union Set.subset_union_left (Set.Subset.refl C))
    have hc' : n < 4 * C.ncard := hc (b i)
    change n < 2 * (U ∪ C).ncard
    omega
  by_cases heq : b i = b (i + 2)
  · have hav (x : V) (hx : x ∈ U) : c x ≠ b i := by
      rcases hx with hx | hx
      · exact (c.valid (show G.Adj (a i) x from hx)).symm
      · rw [heq]
        exact (c.valid (show G.Adj (a (i + 2)) x from hx)).symm
    exact hequal V G c u v g i ht hn huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize
      hrlo hrhi huvlo hdeg hc hind hpair hcycle hinj hfilter hreplace hfloor hmixed
      hhigh hU hcover hcap hiso heq hav
  · have hmidleft : b (i + 1) ≠ b i := (c.valid (hcycle i)).symm
    have hmidright : b (i + 1) ≠ b (i + 2) := by
      have hpos := (by decide : ∀ j : Fin 5, (j + 1) + 1 = j + 2) i
      exact c.valid (hpos ▸ hcycle (i + 1))
    have hone (x : V) (hx : x ∈ I) : c x = b (i + 1) :=
      (by decide : ∀ s t m x : Fin 3, s ≠ t → m ≠ s → m ≠ t → x ≠ s → x ≠ t → x = m)
        (b i) (b (i + 2)) (b (i + 1)) (c x) heq hmidleft hmidright
        (c.valid (show G.Adj (a i) x from hx.1)).symm
        (c.valid (show G.Adj (a (i + 2)) x from hx.2)).symm
    by_cases htwice : b (i + 1) = b (i + 3) ∨ b (i + 1) = b (i + 4)
    · exact hrepeat V G c u v g i ht hn huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize
        hrlo hrhi huvlo hdeg hc hind hpair hcycle hinj hfilter hreplace hfloor hmixed
        hhigh hU hcover hcap hiso heq hone htwice
    · exact hsingle V G c u v g i ht hn huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize
        hrlo hrhi huvlo hdeg hc hind hpair hcycle hinj hfilter hreplace hfloor hmixed
        hhigh hU hcover hcap hiso heq hone (fun h => htwice (Or.inl h)) (fun h => htwice (Or.inr h))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
