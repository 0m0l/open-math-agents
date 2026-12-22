import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1

/-!
A proper three-coloring of a five-cycle has two repeated colors and one
singleton color. Compare the singleton color with the endpoints of the
distinguished edge. Record the anchor neighborhood constraints in each case.
-/

open scoped Classical
open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1

private def remainder {V : Type} (G : SimpleGraph V) (u v : V) : Set V :=
  Set.univ \ (G.neighborSet u ∪ G.neighborSet v)

private def label {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v x : V) :
    Fin 3 × Fin 3 :=
  (c x, if x ∈ G.neighborSet u then 0 else if x ∈ G.neighborSet v then 1 else 2)

private def Core {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V) : Prop :=
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := remainder G u v
    G.CliqueFree 3 ∧ 36 ≤ n ∧ G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧
    3 * n ^ 2 < 25 * e ∧ 8 * e ≤ n ^ 2 ∧ 4 * e ≤ n * (d u + d v) ∧
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
    d u + d v + R.ncard = n ∧ n ≤ 2 * R.ncard ∧ 25 * R.ncard < 13 * n ∧
    n ^ 2 < 50 * E R ∧ 200 * E R < 9 * n ^ 2 ∧ 2 * n ^ 2 < 125 * E (N u ∪ N v) ∧
    (∀ x, 10 * d x < 3 * n) ∧ (∃ x, 4 * d x ≤ n) ∧
    (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) ∧
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) ∧
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) ∧
    let q := label G c u v
    (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
      ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
      S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
      (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S))

private def SparseHalf {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 ∧
    50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

private def IsCycle {V : Type} {G : SimpleGraph V} {u v : V}
    (g : Fin 5 → remainder G u v) : Prop :=
  (∀ i, G.Adj (g i).1 (g (i + 1)).1) ∧ Function.Injective g

private def Hits {V : Type} {G : SimpleGraph V} {u v : V}
    (g : Fin 5 → remainder G u v) (x : V) (i : Fin 5) : Prop :=
  G.Adj (g (i - 1)).1 x ∧ G.Adj (g (i + 1)).1 x

private noncomputable def degree_sum {V : Type} {G : SimpleGraph V} {u v : V}
    (g : Fin 5 → remainder G u v) : ℕ :=
  ∑ i, (G.neighborSet (g i).1).ncard

private def Profile {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) {u v : V} (g : Fin 5 → remainder G u v) : Prop :=
  let n := Fintype.card V
  let p := fun x => (label G c u v x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  IsCycle g ∧
  degree_sum g ≤ 2 * n ∧
  (∀ x : V, (univ.filter fun i : Fin 5 => G.Adj x (g i).1).card ≤ 2) ∧
  (∀ (x : remainder G u v) i, Hits g x.1 i →
    (G.neighborSet x.1).ncard ≤ (G.neighborSet (g i).1).ncard) ∧
  (∀ x y i j, G.Adj x y → Hits g x i → Hits g y j → j = i + 1 ∨ j = i - 1) ∧
  (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
    (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0)

private lemma prev_next (i : Fin 5) : (i - 1) + 1 = i :=
  (by decide : ∀ i : Fin 5, (i - 1) + 1 = i) i

private lemma triangle {V : Type} {G : SimpleGraph V} (ht : G.CliqueFree 3)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False :=
  ht {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

private lemma adjacent_centers {V : Type} {G : SimpleGraph V} {u v : V}
    (ht : G.CliqueFree 3) {g : Fin 5 → remainder G u v} {x y : V} {i j : Fin 5}
    (hxy : G.Adj x y) (hx : Hits g x i) (hy : Hits g y j) :
    j = i + 1 ∨ j = i - 1 := by
  by_contra h
  have shared : ∃ k : Fin 5, (k = i - 1 ∨ k = i + 1) ∧ (k = j - 1 ∨ k = j + 1) :=
    (by decide : ∀ i j : Fin 5, ¬ (j = i + 1 ∨ j = i - 1) →
      ∃ k : Fin 5, (k = i - 1 ∨ k = i + 1) ∧ (k = j - 1 ∨ k = j + 1)) i j h
  obtain ⟨k, hkx, hky⟩ := shared
  have adjx : G.Adj (g k).1 x := hkx.elim (fun e => e.symm ▸ hx.1) (fun e => e.symm ▸ hx.2)
  have adjy : G.Adj (g k).1 y := hky.elim (fun e => e.symm ▸ hy.1) (fun e => e.symm ▸ hy.2)
  exact triangle ht adjx adjy hxy

private lemma induced_cycle {V : Type} {G : SimpleGraph V} {u v : V}
    (ht : G.CliqueFree 3) {g : Fin 5 → remainder G u v} (hg : IsCycle g)
    (i j : Fin 5) : G.Adj (g i).1 (g j).1 ↔ j = i + 1 ∨ j = i - 1 := by
  have rev (k : Fin 5) : G.Adj (g k).1 (g (k - 1)).1 := by
    simpa only [prev_next] using (hg.1 (k - 1)).symm
  constructor
  · intro hij
    have pos : j = i ∨ j = i + 1 ∨ j = i - 1 ∨ j = (i + 1) + 1 ∨ j = (i - 1) - 1 :=
      (by decide : ∀ a b : Fin 5, b = a ∨ b = a + 1 ∨ b = a - 1 ∨
        b = (a + 1) + 1 ∨ b = (a - 1) - 1) i j
    rcases pos with rfl | rfl | rfl | rfl | rfl
    · exact (hij.ne rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (triangle ht (hg.1 i) hij (hg.1 (i + 1))).elim
    · exact (triangle ht (rev i) hij (rev (i - 1))).elim
  · rintro (rfl | rfl)
    · exact hg.1 i
    · exact rev i

private def SingletonColor (a : Fin 5 → Fin 3) (k : Fin 5) : Prop :=
  a (k + 1) = a (k + 3) ∧ a (k + 2) = a (k + 4) ∧
  (∀ i, i ≠ k → a i ≠ a k)

private lemma singleton_color (a : Fin 5 → Fin 3) (ha : ∀ i, a i ≠ a (i + 1)) :
    ∃ k, SingletonColor a k := by
  have finite : ∀ a b c d e : Fin 3, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a →
      let f : Fin 5 → Fin 3 := ![a, b, c, d, e]
      ∃ k, f (k + 1) = f (k + 3) ∧ f (k + 2) = f (k + 4) ∧
        (∀ i, i ≠ k → f i ≠ f k) := by decide
  have eq : (![a 0, a 1, a 2, a 3, a 4] : Fin 5 → Fin 3) = a := by
    funext i
    fin_cases i <;> rfl
  simpa only [SingletonColor, eq] using finite (a 0) (a 1) (a 2) (a 3) (a 4)
    (ha 0) (ha 1) (ha 2) (ha 3) (ha 4)

private def AnchorBounds {V : Type} [Fintype V] {G : SimpleGraph V} {u v : V}
    (g : Fin 5 → remainder G u v) : Prop :=
  let n := Fintype.card V
  let N := G.neighborSet
  (∀ i, 4 * (N (g i).1).ncard ≤ n) ∧
  (∀ i j, G.Adj (g i).1 (g j).1 ↔ j = i + 1 ∨ j = i - 1) ∧
  (∀ i : Fin 5, 2 * (N (g i).1 ∪ N (g (i + 2)).1).ncard < n) ∧
  (∀ i x y, x ∈ N (g i).1 → y ∈ N (g i).1 → ¬ G.Adj x y)

private def ColorBounds {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) : Prop :=
  ∀ i, let s := ({x | c x = i} : Set V).ncard
    Fintype.card V < 4 * s ∧ 8 * s < 3 * Fintype.card V

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V)
    (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)) (k : Fin 5),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let q := fun x => (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
    let p := fun x => (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
    G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
    3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
    n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → (∀ x, 10 * d x < 3 * n) →
    (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∀ i : Fin 5, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
    (∀ x : V, (univ.filter fun i : Fin 5 => G.Adj x (g i).1).card ≤ 2) →
    (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
    (∀ i, 4 * d (g i).1 ≤ n) →
    (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
    (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
      ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
      S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
      (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
    c (g (k + 1)).1 = c (g (k + 3)).1 → c (g (k + 2)).1 = c (g (k + 4)).1 →
    (∀ i, i ≠ k → c (g i).1 ≠ c (g k).1) → c (g k).1 = c u →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V)
    (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)) (k : Fin 5),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let q := fun x => (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
    let p := fun x => (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
    G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
    3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
    n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → (∀ x, 10 * d x < 3 * n) →
    (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∀ i : Fin 5, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
    (∀ x : V, (univ.filter fun i : Fin 5 => G.Adj x (g i).1).card ≤ 2) →
    (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
    (∀ i, 4 * d (g i).1 ≤ n) →
    (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
    (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
      ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
      S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
      (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
    c (g (k + 1)).1 = c (g (k + 3)).1 → c (g (k + 2)).1 = c (g (k + 4)).1 →
    (∀ i, i ≠ k → c (g i).1 ≠ c (g k).1) → c (g k).1 = c v →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V)
    (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)) (k : Fin 5),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let q := fun x => (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
    let p := fun x => (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
    G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
    3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
    n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → (∀ x, 10 * d x < 3 * n) →
    (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∀ i : Fin 5, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
    (∀ x : V, (univ.filter fun i : Fin 5 => G.Adj x (g i).1).card ≤ 2) →
    (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
    (∀ i, 4 * d (g i).1 ≤ n) →
    (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
    (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
      ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
      S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
      (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
    c (g (k + 1)).1 = c (g (k + 3)).1 → c (g (k + 2)).1 = c (g (k + 4)).1 →
    (∀ i, i ≠ k → c (g i).1 ≠ c (g k).1) → (c (g k).1 ≠ c u ∧ c (g k).1 ≠ c v) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro hU hV hOther V instV G instG c u v g n e N d E R q p ht _hn huv hdu h41 hlo hhi h4
    hmax hcard hhalf hsize hrlo hrhi _huvlo hdeg _hmin hc hind hpair hcycle hinj _hsum hfilter
    hreplace hcuts hmixed hlow
  by_contra hno
  obtain ⟨k, hk⟩ := singleton_color (fun j => c (g j).1) (fun i => c.valid (hcycle i))
  by_cases hu : c (g k).1 = c u
  · exact hno (hU V G c u v g k ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hpair hcycle hinj hfilter hreplace hlow hcuts hmixed hk.1 hk.2.1 hk.2.2 hu)
  by_cases hv : c (g k).1 = c v
  · exact hno (hV V G c u v g k ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hpair hcycle hinj hfilter hreplace hlow hcuts hmixed hk.1 hk.2.1 hk.2.2 hv)
  · exact hno (hOther V G c u v g k ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hpair hcycle hinj hfilter hreplace hlow hcuts hmixed hk.1 hk.2.1 hk.2.2 ⟨hu, hv⟩)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
