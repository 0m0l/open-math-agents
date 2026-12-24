import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1

/-!
Orient the residual five-cycle so the singleton is at 0 and the first
repeated color is the color of u. Compare the coverage sets formed by a
color class and the neighborhoods of its three distinguished vertices.
The larger set covers at least half the graph.
-/

open scoped Classical
open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1

private def remainder {V : Type} (G : SimpleGraph V) (u v : V) : Set V :=
  Set.univ \ (G.neighborSet u ∪ G.neighborSet v)

private def label {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v x : V) :
    Fin 3 × Fin 3 :=
  (c x, if x ∈ G.neighborSet u then 0 else if x ∈ G.neighborSet v then 1 else 2)

private def MixedCuts {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V) : Prop :=
  let n := Fintype.card V
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let q := label G c u v
  ∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
    ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
    S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
    (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)

private def GraphData {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V) : Prop :=
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := remainder G u v
    G.CliqueFree 3 ∧ G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧
    3 * n ^ 2 < 25 * e ∧ 8 * e ≤ n ^ 2 ∧ 4 * e ≤ n * (d u + d v) ∧
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
    d u + d v + R.ncard = n ∧ n ≤ 2 * R.ncard ∧ 25 * R.ncard < 13 * n ∧
    n ^ 2 < 50 * E R ∧ 200 * E R < 9 * n ^ 2 ∧
    (∀ x, 10 * d x < 3 * n) ∧
    (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) ∧
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) ∧
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) ∧
    MixedCuts G c u v

private def SparseHalf {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 ∧
    50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

private def IsCycle {V : Type} {G : SimpleGraph V} {u v : V}
    (g : Fin 5 → remainder G u v) : Prop :=
  (∀ i, G.Adj (g i).1 (g (i + 1)).1) ∧ Function.Injective g

private def Hits {V : Type} {G : SimpleGraph V} {u v : V}
    (g : Fin 5 → remainder G u v) (x : V) (i : Fin 5) : Prop :=
  G.Adj (g (i - 1)).1 x ∧ G.Adj (g (i + 1)).1 x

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

private def CycleData {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) {u v : V} (g : Fin 5 → remainder G u v) : Prop :=
  let n := Fintype.card V
  let d := fun x => (G.neighborSet x).ncard
  let p := fun x => (label G c u v x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  IsCycle g ∧
  c (g 0).1 ≠ c u ∧ c (g 0).1 ≠ c v ∧
  c (g 1).1 = c u ∧ c (g 2).1 = c v ∧ c (g 3).1 = c u ∧ c (g 4).1 = c v ∧
  (∀ i, 4 * d (g i).1 ≤ n) ∧
  (∀ i j, G.Adj (g i).1 (g j).1 ↔ j = i + 1 ∨ j = i - 1) ∧
  (∀ x : V, (univ.filter fun i : Fin 5 => G.Adj x (g i).1).card ≤ 2) ∧
  (∀ (x : remainder G u v) i, Hits g x.1 i → d x.1 ≤ d (g i).1) ∧
  (∀ x y i j, G.Adj x y → Hits g x i → Hits g y j → j = i + 1 ∨ j = i - 1) ∧
  (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
    (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0)

private def fiber {V : Type} {G : SimpleGraph V} (c : G.Coloring (Fin 3)) (i : Fin 3) : Set V :=
  {x | c x = i}

private def coverage {V : Type} {G : SimpleGraph V} (c : G.Coloring (Fin 3))
    (u a b : V) : Set V :=
  fiber c (c u) ∪ G.neighborSet u ∪ G.neighborSet a ∪ G.neighborSet b

private def index (k : Fin 5) (reverse : Bool) (i : Fin 5) : Fin 5 :=
  if reverse then k - i else k + i

private lemma index_injective (k : Fin 5) (r : Bool) : Function.Injective (index k r) :=
  (by decide : ∀ k r, Function.Injective (index k r)) k r

private lemma index_step (k i : Fin 5) (r : Bool) :
    (index k r (i - 1) = index k r i - 1 ∧ index k r (i + 1) = index k r i + 1) ∨
    (index k r (i - 1) = index k r i + 1 ∧ index k r (i + 1) = index k r i - 1) :=
  (by decide : ∀ k i r,
    (index k r (i - 1) = index k r i - 1 ∧ index k r (i + 1) = index k r i + 1) ∨
    (index k r (i - 1) = index k r i + 1 ∧ index k r (i + 1) = index k r i - 1)) k i r

private lemma palette {a b s x y : Fin 3}
    (hab : a ≠ b) (hsa : s ≠ a) (hsb : s ≠ b)
    (hxs : x ≠ s) (hys : y ≠ s) (hxy : x ≠ y) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) :=
  (by decide : ∀ a b s x y : Fin 3, a ≠ b → s ≠ a → s ≠ b →
    x ≠ s → y ≠ s → x ≠ y → (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    a b s x y hab hsa hsb hxs hys hxy

private lemma coverage_sum {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) {u v : V} {s : Fin 3}
    (hab : c u ≠ c v) (hsa : s ≠ c u) (hsb : s ≠ c v)
    (hs : 8 * (fiber c s).ncard < 3 * Fintype.card V)
    (hd : 12 * Fintype.card V < 25 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (a b a' b' : V) :
    Fintype.card V ≤ (coverage c u a b).ncard + (coverage c v a' b').ncard := by
  have habDis : Disjoint (fiber c (c u)) (fiber c (c v)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => hab (h₁.symm.trans h₂)
  have hsDis : Disjoint (fiber c (c u) ∪ fiber c (c v)) (fiber c s) := by
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) hxs
    · exact hsa (hxs.symm.trans hx)
    · exact hsb (hxs.symm.trans hx)
  have allColors : (fiber c (c u) ∪ fiber c (c v)) ∪ fiber c s = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact (by decide : ∀ a b s x : Fin 3, a ≠ b → s ≠ a → s ≠ b →
      (x = a ∨ x = b) ∨ x = s) (c u) (c v) s (c x) hab hsa hsb
  have hsum : (fiber c (c u)).ncard + (fiber c (c v)).ncard + (fiber c s).ncard =
      Fintype.card V := by
    rw [← Set.ncard_union_eq habDis, ← Set.ncard_union_eq hsDis, allColors, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have base (z a b : V) : (fiber c (c z)).ncard + (G.neighborSet z).ncard ≤
      (coverage c z a b).ncard := by
    have dis : Disjoint (fiber c (c z)) (G.neighborSet z) :=
      Set.disjoint_left.mpr fun _ hc hz => c.valid hz hc.symm
    rw [← Set.ncard_union_eq dis]
    apply Set.ncard_le_ncard (ht := Set.toFinite _)
    intro x hx
    exact Or.inl (Or.inl hx)
  have hu := base u a b
  have hv := base v a' b'
  omega

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  let cov z a b := {x | c x = c z} ∪ N z ∪ N a ∪ N b
  let U := cov u (g 1).1 (g 3).1; let W := cov v (g 2).1 (g 4).1
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
  3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
  n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → (∀ x, 10 * d x < 3 * n) →
  (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
  (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
  c (g 0).1 ≠ c u ∧ c (g 0).1 ≠ c v ∧ c (g 1).1 = c u ∧ c (g 2).1 = c v ∧
   c (g 3).1 = c u ∧ c (g 4).1 = c v →
  (∀ i, 4 * d (g i).1 ≤ n) →
  (∀ x : V, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
   (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
   ∀ T : Set V, Disjoint S T → G.IsIndepSet T → S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
   (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
  W.ncard ≤ U.ncard → n ≤ 2 * U.ncard → n ^ 2 < 50 * E U →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  let cov z a b := {x | c x = c z} ∪ N z ∪ N a ∪ N b
  let U := cov u (g 1).1 (g 3).1; let W := cov v (g 2).1 (g 4).1
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
  3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
  n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → (∀ x, 10 * d x < 3 * n) →
  (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
  (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
  c (g 0).1 ≠ c u ∧ c (g 0).1 ≠ c v ∧ c (g 1).1 = c u ∧ c (g 2).1 = c v ∧
   c (g 3).1 = c u ∧ c (g 4).1 = c v →
  (∀ i, 4 * d (g i).1 ≤ n) →
  (∀ x : V, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
   (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
   ∀ T : Set V, Disjoint S T → G.IsIndepSet T → S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
   (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
  U.ncard < W.ncard → n ≤ 2 * W.ncard → n ^ 2 < 50 * E W →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro hU hW V instV G instG c u v g k n e N d E R q p ht huv hdu h41 hlo hhi h4
    hmax hcard hhalf hsize hrlo hrhi hdeg hc hind hpair hcycle hinj hfilter hreplace
    hlow hcuts hmixed h13 h24 hsingle hthird
  have core : GraphData G c u v :=
    ⟨ht, huv, hdu, h41, hlo, hhi, h4, hmax, hcard, hhalf, hsize, hrlo, hrhi,
      hdeg, hc, hind, hpair, hmixed⟩
  have prev (i : Fin 5) : G.Adj (g i).1 (g (i - 1)).1 := by
    simpa only [prev_next] using (hcycle (i - 1)).symm
  have next_color : c (g (k + 1)).1 ≠ c (g (k + 2)).1 := by
    rw [show k + 2 = (k + 1) + 1 from (by decide : ∀ k : Fin 5, k + 2 = (k + 1) + 1) k]
    exact c.valid (hcycle (k + 1))
  have orientation := palette (c.valid huv) hthird.1 hthird.2
    (hsingle (k + 1) ((by decide : ∀ k : Fin 5, k + 1 ≠ k) k))
    (hsingle (k + 2) ((by decide : ∀ k : Fin 5, k + 2 ≠ k) k))
    next_color
  let r : Bool := decide (c (g (k + 1)).1 = c v)
  let f := index k r
  let a := g ∘ f
  have h0 : f 0 = k := (by decide : ∀ k r, index k r 0 = k) k r
  have seq (i : Fin 5) := index_step k i r
  have cycle : IsCycle a := by
    refine ⟨?_, hinj.comp (index_injective k r)⟩
    intro i
    change G.Adj (g (f i)).1 (g (f (i + 1))).1
    rcases seq i with ⟨_, h⟩ | ⟨_, h⟩
    · rw [show f (i + 1) = f i + 1 from h]
      exact hcycle (f i)
    · rw [show f (i + 1) = f i - 1 from h]
      exact prev (f i)
  have pos : c (a 1).1 = c u ∧ c (a 2).1 = c v ∧
      c (a 3).1 = c u ∧ c (a 4).1 = c v := by
    rcases orientation with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have rr : r = false := decide_eq_false (hu ▸ c.valid huv)
      change c (g (f 1)).1 = c u ∧ c (g (f 2)).1 = c v ∧
        c (g (f 3)).1 = c u ∧ c (g (f 4)).1 = c v
      simp only [f, rr, index, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hu, hv, h13.symm.trans hu, h24.symm.trans hv⟩
    · have rr : r = true := decide_eq_true hv
      change c (g (f 1)).1 = c u ∧ c (g (f 2)).1 = c v ∧
        c (g (f 3)).1 = c u ∧ c (g (f 4)).1 = c v
      simp only [f, rr, index, ↓reduceIte]
      rw [(by decide : ∀ k : Fin 5, k - 1 = k + 4) k,
        (by decide : ∀ k : Fin 5, k - 2 = k + 3) k,
        (by decide : ∀ k : Fin 5, k - 3 = k + 2) k,
        (by decide : ∀ k : Fin 5, k - 4 = k + 1) k]
      exact ⟨h24.symm.trans hu, h13.symm.trans hv, hu, hv⟩
  have third : c (a 0).1 ≠ c u ∧ c (a 0).1 ≠ c v := by
    change c (g (f 0)).1 ≠ c u ∧ c (g (f 0)).1 ≠ c v
    rwa [h0]
  have profiles : CycleData c a := by
    refine ⟨cycle, third.1, third.2, pos.1, pos.2.1, pos.2.2.1, pos.2.2.2,
      fun j => hlow (f j), induced_cycle ht cycle, ?_, ?_,
      fun _ _ _ _ hxy hx hy => adjacent_centers ht hxy hx hy, ?_⟩
    · intro x
      apply le_trans _ (hfilter x)
      apply Finset.card_le_card_of_injOn f
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · exact (index_injective k r).injOn
    · intro x i hx
      obtain ⟨hl, hr⟩ := hx
      change G.Adj (g (f (i - 1))).1 x.1 at hl
      change G.Adj (g (f (i + 1))).1 x.1 at hr
      rcases seq i with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · rw [show f (i - 1) = f i - 1 from hL] at hl
        rw [show f (i + 1) = f i + 1 from hR] at hr
        exact hreplace x (f i) hl hr
      · rw [show f (i - 1) = f i + 1 from hL] at hl
        rw [show f (i + 1) = f i - 1 from hR] at hr
        exact hreplace x (f i) hr hl
    · intro w hw hm
      exact hcuts (fun z => w (z.1, z.2 ∘ f)) (fun z => hw (z.1, z.2 ∘ f)) hm
  let U := coverage c u (a 1).1 (a 3).1
  let W := coverage c v (a 2).1 (a 4).1
  have hsind : G.IsIndepSet (fiber c (c (a 0).1)) :=
    fun x hx y hy _ hxy => c.valid hxy ((show c x = c (a 0).1 from hx).trans
      (show c y = c (a 0).1 from hy).symm)
  have hd : 12 * n < 25 * (d u + d v) := by omega
  have hsum : n ≤ U.ncard + W.ncard :=
    coverage_sum c (c.valid huv) third.1 third.2 (hind _ hsind) hd
      (a 1).1 (a 3).1 (a 2).1 (a 4).1
  obtain ⟨_, _, _, _, _, _, _, hlow_a, _, hfilt_a, hrep_a, _, hcuts_a⟩ := profiles
  by_contra hno
  by_cases h : W.ncard ≤ U.ncard
  · have hhalfU : n ≤ 2 * U.ncard := by omega
    have hEU : n ^ 2 < 50 * E U := by
      by_contra! hEU
      exact hno ⟨U, by omega, hEU⟩
    exact hno (hU V G c u v a ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hpair cycle.1 cycle.2
      ⟨third.1, third.2, pos.1, pos.2.1, pos.2.2.1, pos.2.2.2⟩
      hlow_a hfilt_a (fun x i ha hb => hrep_a x i ⟨ha, hb⟩) hcuts_a hmixed h hhalfU hEU)
  · have hhalfW : n ≤ 2 * W.ncard := by omega
    have hEW : n ^ 2 < 50 * E W := by
      by_contra! hEW
      exact hno ⟨W, by omega, hEW⟩
    exact hno (hW V G c u v a ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hpair cycle.1 cycle.2
      ⟨third.1, third.2, pos.1, pos.2.1, pos.2.2.1, pos.2.2.2⟩
      hlow_a hfilt_a (fun x i ha hb => hrep_a x i ⟨ha, hb⟩) hcuts_a hmixed
      (Nat.lt_of_not_ge h) hhalfW hEW)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
