import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1

/-!
Let `n` be the graph order, `e` the edge count, and `a` the size of any
color class. The two-color cuts imply `3*n^2*a + n^3 < 50*e*a`.
The degree cap on `v` and the bound on `e` then give `n < 2*(d u+a)`.

The singleton color can therefore fill the union of the two anchor
neighborhoods to half the order. The remaining cases depend on whether
those neighborhoods share a vertex.
-/

open scoped Classical
open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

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
    G.CliqueFree 3 ∧ G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧
    3 * n ^ 2 < 25 * e ∧ 8 * e ≤ n ^ 2 ∧ 4 * e ≤ n * (d u + d v) ∧
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
    d u + d v + R.ncard = n ∧ n ≤ 2 * R.ncard ∧ 25 * R.ncard < 13 * n ∧
    n ^ 2 < 50 * E R ∧ 200 * E R < 9 * n ^ 2 ∧
    (∀ x, 10 * d x < 3 * n) ∧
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

private def Profile {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) {u v : V} (g : Fin 5 → remainder G u v) : Prop :=
  let n := Fintype.card V
  let p := fun x => (label G c u v x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  IsCycle g ∧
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

private def PaletteCut {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
    ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y,
      if G.Adj x y then w x * w y else 0

private def colorClass {V : Type} {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) (i : Fin 3) : Set V := {x | c x = i}

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (B.filter (G.Adj x)).card

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  simp only [crossEdges, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]

private lemma crossEdges_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (hA : G.IsIndepSet (A : Set V)) :
    crossEdges G A A = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun y hy hxy => hA hx hy hxy.ne hxy

private lemma weight_term {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
      (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
        (crossEdges G A B : ℚ) * s * t := by
  have step (x y : V) :
      (if G.Adj x y then (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
      (if x ∈ A then if y ∈ B then if G.Adj x y then s * t else 0 else 0 else 0) := by
    split_ifs <;> simp_all
  calc
    _ = ∑ x : V, if x ∈ A then ∑ y ∈ B, if G.Adj x y then s * t else 0 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [step]
      by_cases hx : x ∈ A
      · simp only [hx, if_true]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · simp [hx]
    _ = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then s * t else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = _ := by
      simp only [crossEdges, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma weighted_pair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    let w := fun x => (if x ∈ A then s else 0) + (if x ∈ B then t else 0)
    (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
      (crossEdges G A A : ℚ) * s ^ 2 + 2 * crossEdges G A B * s * t +
        crossEdges G B B * t ^ 2 := by
  intro w
  dsimp only [w]
  simp_rw [add_mul, mul_add, ite_add_zero, Finset.sum_add_distrib, weight_term,
    crossEdges_comm G B A]
  ring

private lemma mixed_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cut : PaletteCut G)
    (A B : Finset V) (hAB : Disjoint A B)
    (hB : G.IsIndepSet (B : Set V))
    (hsmall : (A.card : ℚ) < (Fintype.card V : ℚ) / 2)
    (hlarge : (Fintype.card V : ℚ) / 2 ≤ (A.card : ℚ) + B.card) :
    (Fintype.card V : ℚ)^2 * B.card <
      25 * crossEdges G A A * B.card +
      50 * crossEdges G A B * ((Fintype.card V : ℚ) / 2 - A.card) := by
  let t : ℚ := ((Fintype.card V : ℚ) / 2 - A.card) / B.card
  have hBpos : (0 : ℚ) < B.card := by linarith
  have ht : 0 ≤ t ∧ t ≤ 1 :=
    ⟨div_nonneg (by linarith) hBpos.le, (div_le_one hBpos).mpr (by linarith)⟩
  let w : V → ℚ := fun x => (if x ∈ A then 1 else 0) + (if x ∈ B then t else 0)
  have hbox (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    dsimp [w]
    by_cases ha : x ∈ A
    · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
      simp [ha, hb]
    · by_cases hb : x ∈ B <;> simp [ha, hb, ht.1, ht.2]
  have hmass : (∑ x, w x) = (Fintype.card V : ℚ) / 2 := by
    simp [w, Finset.sum_add_distrib, t, mul_div_cancel₀ _ hBpos.ne']
  have hfloor : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) / 2 := by
    have hn : 2 * (Fintype.card V / 2) ≤ Fintype.card V := by omega
    have hn' : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by
      exact_mod_cast hn
    linarith
  have h := cut w hbox (hmass ▸ hfloor)
  change _ < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0) at h
  rw [show (∑ x, ∑ y, if G.Adj x y then w x * w y else 0) = _ from
    weighted_pair G A B 1 t, crossEdges_zero G B hB] at h
  have hh := mul_lt_mul_of_pos_right h hBpos
  dsimp [t] at hh
  field_simp [hBpos.ne'] at hh
  nlinarith only [hh]

private lemma color_pair_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cut : PaletteCut G)
    (A B : Finset V) (hAB : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hsmall : (A.card : ℚ) < (Fintype.card V : ℚ) / 2)
    (hlarge : (Fintype.card V : ℚ) / 2 ≤ (A.card : ℚ) + B.card) :
    (Fintype.card V : ℚ)^2 * B.card <
      50 * crossEdges G A B * ((Fintype.card V : ℚ) / 2 - A.card) := by
  have h := mixed_floor G cut A B hAB hB hsmall hlarge
  simpa [crossEdges_zero G A hA] using h

private lemma arithmetic_floor (n a b c x y z e : ℚ)
    (ha : 0 < a) (hb : 0 < n/2-b) (hc : 0 < n/2-c)
    (hs : a+b+c=n) (he : e=x+y+z)
    (hx : n^2*a < 50*x*(n/2-b)) (hy : n^2*a < 50*y*(n/2-c))
    (hza : n^2*b < 50*z*(n/2-c)) (hzb : n^2*c < 50*z*(n/2-b)) :
    3*n^2*a + n^3 < 50*e*a := by
  set p := n/2-b with hp
  set q := n/2-c with hq
  have hsum : p + q = a := by linarith
  have hsq : 4*(p*q) ≤ a^2 := by rw [← hsum]; nlinarith only [sq_nonneg (p-q)]
  have sum_xy : n^2 * a * (p+q) < 50*(x+y)*(p*q) := by
    nlinarith only [mul_lt_mul_of_pos_right hx hc, mul_lt_mul_of_pos_right hy hb]
  have hxy : 4*n^2 < 50*(x+y) := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_right h (mul_nonneg hb.le hc.le)
    have h2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg n)
    rw [hsum] at sum_xy
    nlinarith only [sum_xy,h1,h2]
  have hz : n^2*(n-a) < 50*z*a := by
    have hnsub : n-a=b+c := by linarith
    rw [hnsub, ← hsum]
    nlinarith only [hza,hzb]
  have h := mul_lt_mul_of_pos_right hxy ha
  rw [he]
  nlinarith only [h,hz]

private lemma degree_room (n a e du dv : ℚ) (hn : 0 < n)
    (hd : 10*dv < 3*n) (he : 4*e ≤ n*(du+dv))
    (hfloor : 3*n^2*a + n^3 < 50*e*a) (ha : 0 < a) :
    n/2 < du+a := by
  by_contra! h
  have hb : 4*e < n*(4*n/5-a) := by
    have hs : du+dv < 4*n/5-a := by linarith
    exact he.trans_lt (mul_lt_mul_of_pos_left hs hn)
  have h₁ := mul_lt_mul_of_pos_right hb ha
  have h₂ : 0 ≤ n * ((a - 7*n/25)^2 + n^2/625) := by positivity
  nlinarith only [h₁,h₂,hfloor]
private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint A B) :
    crossEdges G (A ∪ B) C = crossEdges G A C + crossEdges G B C := by
  simp only [crossEdges, Finset.sum_union h]

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint B C) :
    crossEdges G A (B ∪ C) = crossEdges G A B + crossEdges G A C := by
  rw [crossEdges_comm G A, crossEdges_union_left G B C A h,
    crossEdges_comm G B A, crossEdges_comm G C A]

private lemma crossEdges_univ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    crossEdges G univ univ = 2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard G]
  simp only [crossEdges, ncard_neighborSet_eq_card_filter G]

private lemma partition_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hC : G.IsIndepSet (C : Set V)) (hu : (A ∪ B) ∪ C = univ) :
    G.edgeSet.ncard = crossEdges G A B + crossEdges G A C + crossEdges G B C := by
  have hd : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC,hBC⟩
  have h := crossEdges_univ G
  rw [← hu, crossEdges_union_left G _ _ _ hd, crossEdges_union_left G A B _ hAB,
    crossEdges_union_right G A _ _ hd, crossEdges_union_right G B _ _ hd,
    crossEdges_union_right G C _ _ hd, crossEdges_union_right G A A B hAB,
    crossEdges_union_right G B A B hAB, crossEdges_union_right G C A B hAB,
    crossEdges_zero G A hA, crossEdges_zero G B hB, crossEdges_zero G C hC,
    crossEdges_comm G B A, crossEdges_comm G C A, crossEdges_comm G C B] at h
  omega

private lemma color_room {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 3)) (u v : V)
    (cut : PaletteCut G) (bounds : ColorBounds c)
    (hdeg : 10 * (G.neighborSet v).ncard < 3 * Fintype.card V)
    (hedge : 4 * G.edgeSet.ncard ≤
      Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (i : Fin 3) : Fintype.card V < 2 * ((G.neighborSet u).ncard + (colorClass c i).ncard) := by
  have cases3 : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ x, x = i ∨ x = j ∨ x = k := by
    decide
  obtain ⟨j,k,hij,hik,hjk,hall⟩ := cases3 i
  let F (r : Fin 3) : Finset V := univ.filter (fun x => c x = r)
  have hF (r : Fin 3) : (F r : Set V) = colorClass c r := by
    ext x
    simp [F,colorClass]
  have hcard (r : Fin 3) : (colorClass c r).ncard = (F r).card := by
    rw [← hF, Set.ncard_coe_finset]
  have hi (r : Fin 3) : G.IsIndepSet (F r : Set V) := by
    rw [hF]
    exact fun x hx y hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have disj {r s : Fin 3} (hne : r ≠ s) : Disjoint (F r) (F s) := by
    exact Finset.disjoint_left.mpr fun x hx hy =>
      hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have hu : (F i ∪ F j) ∪ F k = univ := by
    ext x
    simpa [F,or_assoc] using hall (c x)
  have hn_nat : (F i).card + (F j).card + (F k).card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (disj hij),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨disj hik, disj hjk⟩),
      hu, Finset.card_univ]
  have mass (r : Fin 3) :
      (Fintype.card V : ℚ) < 4 * ((F r).card : ℚ) ∧
      8 * ((F r).card : ℚ) < 3 * (Fintype.card V : ℚ) := by
    have hr := bounds r
    change _ < 4 * (colorClass c r).ncard ∧ 8 * (colorClass c r).ncard < _ at hr
    rw [hcard] at hr
    exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
  have pair {r s : Fin 3} (hne : r ≠ s) :
      (Fintype.card V : ℚ)^2 * (F s).card <
        50 * crossEdges G (F r) (F s) * ((Fintype.card V : ℚ)/2 - (F r).card) :=
    color_pair_floor G cut (F r) (F s) (disj hne) (hi r) (hi s)
      (by linarith [(mass r).2]) (by linarith [(mass r).1,(mass s).1])
  have hx := pair hij.symm
  rw [crossEdges_comm G (F j) (F i)] at hx
  have hy := pair hik.symm
  rw [crossEdges_comm G (F k) (F i)] at hy
  have hz := pair hjk.symm
  rw [crossEdges_comm G (F k) (F j)] at hz
  have hsum : ((F i).card : ℚ) + (F j).card + (F k).card = Fintype.card V := by
    exact_mod_cast hn_nat
  have hE : (G.edgeSet.ncard : ℚ) =
      (crossEdges G (F i) (F j) : ℚ) + crossEdges G (F i) (F k) + crossEdges G (F j) (F k) := by
    exact_mod_cast partition_edges G (F i) (F j) (F k) (disj hij) (disj hik) (disj hjk)
      (hi i) (hi j) (hi k) hu
  have hn : (0 : ℚ) < Fintype.card V := by
    have hn0 : (0 : ℚ) ≤ Fintype.card V := by positivity
    linarith [(mass i).2]
  have ha : (0 : ℚ) < (F i).card := by linarith [(mass i).1]
  have bound := arithmetic_floor (Fintype.card V) (F i).card (F j).card (F k).card
    (crossEdges G (F i) (F j)) (crossEdges G (F i) (F k)) (crossEdges G (F j) (F k))
    G.edgeSet.ncard ha (by linarith [(mass j).2]) (by linarith [(mass k).2])
    hsum hE hx hy hz (pair hjk)
  have hdv : (10 : ℚ) * (G.neighborSet v).ncard < 3 * (Fintype.card V : ℚ) := by
    exact_mod_cast hdeg
  have he : (4 : ℚ) * G.edgeSet.ncard ≤
      (Fintype.card V : ℚ) * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) := by
    exact_mod_cast hedge
  have hroom := degree_room _ _ _ _ _ hn hdv he bound ha
  rw [hcard]
  have result : (Fintype.card V : ℚ) < 2 * ((G.neighborSet u).ncard + (F i).card) := by
    linarith
  exact_mod_cast result
private def AnchorCut {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring (Fin 3)) (u z : V) : Prop :=
  let n := Fintype.card V
  let N := G.neighborSet
  let A := N u ∪ N z
  let B := colorClass c (c u)
  let cross := ∑ x ∈ A.toFinset, (B.toFinset.filter (G.Adj x)).card
  Disjoint A B ∧ 2 * A.ncard < n ∧ n < 2 * (A.ncard + B.ncard) ∧
  (∀ x y, x ∈ A → y ∈ A → G.Adj x y →
    (x ∈ N u \ N z ∧ y ∈ N z \ N u) ∨ (x ∈ N z \ N u ∧ y ∈ N u \ N z)) ∧
  (n : ℚ)^2 * B.ncard <
    50 * ((G.induce A).edgeSet.ncard * (B.ncard : ℚ) +
      (n / 2 - A.ncard : ℚ) * cross)

private lemma anchor_cut {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring (Fin 3)) (u z : V)
    (ht : G.CliqueFree 3) (hcolor : c z = c u) (cut : PaletteCut G)
    (hsmall : 2 * (G.neighborSet u ∪ G.neighborSet z).ncard < Fintype.card V)
    (hroom : Fintype.card V < 2 * ((G.neighborSet u).ncard + (colorClass c (c u)).ncard)) :
    AnchorCut G c u z := by
  classical
  let A := G.neighborSet u ∪ G.neighborSet z
  let B := colorClass c (c u)
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hb
    rcases hx with hu | hz
    · exact c.valid hu hb.symm
    · exact c.valid hz (hcolor.trans hb.symm)
  have hind : G.IsIndepSet B := fun x hx y hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have hlarge : Fintype.card V < 2 * (A.ncard + B.ncard) := by
    change Fintype.card V < 2 * ((G.neighborSet u).ncard + B.ncard) at hroom
    have hmono := Set.ncard_le_ncard (show G.neighborSet u ⊆ A from Set.subset_union_left)
    omega
  refine ⟨hd, hsmall, hlarge, ?_, ?_⟩
  · intro x y hx hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (triangle ht hx hy hxy).elim
    · exact Or.inl ⟨⟨hx, fun h => triangle ht h hy hxy⟩,
        ⟨hy, fun h => triangle ht hx h hxy⟩⟩
    · exact Or.inr ⟨⟨hx, fun h => triangle ht h hy hxy⟩,
        ⟨hy, fun h => triangle ht hx h hxy⟩⟩
    · exact (triangle ht hx hy hxy).elim
  · have ca : ((A.toFinset : Finset V) : Set V) = A := Set.coe_toFinset A
    have cb : ((B.toFinset : Finset V) : Set V) = B := Set.coe_toFinset B
    have hd' : Disjoint A.toFinset B.toFinset := by
      rw [← Finset.disjoint_coe, ca, cb]
      exact hd
    have hsmall' : (A.toFinset.card : ℚ) < (Fintype.card V : ℚ) / 2 := by
      rw [← Set.ncard_eq_toFinset_card']
      have hq : (2 : ℚ) * A.ncard < (Fintype.card V : ℚ) := by exact_mod_cast hsmall
      linarith
    have hlarge' : (Fintype.card V : ℚ) / 2 ≤ (A.toFinset.card : ℚ) + B.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
      have hq : (Fintype.card V : ℚ) < 2 * ((A.ncard : ℚ) + B.ncard) := by exact_mod_cast hlarge
      linarith
    have h := mixed_floor G cut A.toFinset B.toFinset hd' (by simpa only [cb] using hind) hsmall' hlarge'
    have hdiag := two_mul_induce_edgeSet_ncard G A.toFinset
    rw [ca] at hdiag
    change 2 * (G.induce A).edgeSet.ncard = crossEdges G A.toFinset A.toFinset at hdiag
    rw [← hdiag, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card'] at h
    push_cast at h
    have h' : (Fintype.card V : ℚ)^2 * B.ncard <
        50 * (((G.induce A).edgeSet.ncard : ℚ) * B.ncard +
          ((Fintype.card V : ℚ) / 2 - A.ncard) * crossEdges G A.toFinset B.toFinset) := by
      nlinarith only [h]
    simpa only [crossEdges, A, B] using h'

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)) (k : Fin 5),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let A := N u ∪ N (g k).1; let B := {x | c x = c u}
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
  3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
  n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → (∀ x, 10 * d x < 3 * n) →
  (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
  (∀ x : V, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ i, 4 * d (g i).1 ≤ n) → c (g (k + 1)).1 = c (g (k + 3)).1 →
  c (g (k + 2)).1 = c (g (k + 4)).1 → (∀ i, i ≠ k → c (g i).1 ≠ c (g k).1) → c (g k).1 = c u →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}; ∀ T, Disjoint S T → G.IsIndepSet T →
   S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
   (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  (∀ i, n < 2 * (d u + ({x | c x = i} : Set V).ncard)) →
  (n : ℚ) ^ 2 * B.ncard < 50 * ((E A : ℚ) * B.ncard + ((n : ℚ) / 2 - A.ncard) *
   ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x))) →
  Disjoint (N u) (N (g k).1) → ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)) (k : Fin 5),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let A := N u ∪ N (g k).1; let B := {x | c x = c u}
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
  3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
  n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → (∀ x, 10 * d x < 3 * n) →
  (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
  (∀ x : V, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ i, 4 * d (g i).1 ≤ n) → c (g (k + 1)).1 = c (g (k + 3)).1 →
  c (g (k + 2)).1 = c (g (k + 4)).1 → (∀ i, i ≠ k → c (g i).1 ≠ c (g k).1) → c (g k).1 = c u →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}; ∀ T, Disjoint S T → G.IsIndepSet T →
   S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
   (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  (∀ i, n < 2 * (d u + ({x | c x = i} : Set V).ncard)) →
  (n : ℚ) ^ 2 * B.ncard < 50 * ((E A : ℚ) * B.ncard + ((n : ℚ) / 2 - A.ncard) *
   ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x))) →
  (∃ x, x ∈ N u ∩ N (g k).1) → ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro hD hO V instV G instG c u v g k n e N d E R q p ht huv hdu h41 hlo hhi h4
    hmax hcard hhalf hsize hrlo hrhi hdeg hc hind hpair hcycle hinj hfilter hreplace
    hlow _hcuts hmixed h13 h24 hsingle hcolor
  classical
  by_contra hno
  have cut : PaletteCut G := by
    intro w hw hmass
    by_contra! hcost
    exact hno (fractional_sparse_half G w hw hmass hcost)
  have colors : ColorBounds c := by
    intro i
    refine ⟨hc i, hind _ ?_⟩
    exact fun x hx y hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have room := color_room G c u v cut colors (hdeg v) h4
  have hu : ¬ G.Adj u (g k).1 := fun h => (g k).2.2 (Or.inl h)
  have mixed := anchor_cut G c u (g k).1 ht hcolor cut (hpair _ _ hu) (room (c u))
  by_cases disj : Disjoint (N u) (N (g k).1)
  · exact hno (hD V G c u v g k ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hpair hcycle hinj hfilter (fun x i ha hb => hreplace x i ha hb)
      hlow h13 h24 hsingle hcolor hmixed cut room (by convert mixed.2.2.2.2 <;> rfl) disj)
  · have overlap : ∃ x, x ∈ N u ∩ N (g k).1 := by
      by_contra! hempty
      exact disj (Set.disjoint_left.mpr fun x hx hy => hempty x ⟨hx, hy⟩)
    exact hno (hO V G c u v g k ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hpair hcycle hinj hfilter (fun x i ha hb => hreplace x i ha hb)
      hlow h13 h24 hsingle hcolor hmixed cut room (by convert mixed.2.2.2.2 <;> rfl) overlap)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
