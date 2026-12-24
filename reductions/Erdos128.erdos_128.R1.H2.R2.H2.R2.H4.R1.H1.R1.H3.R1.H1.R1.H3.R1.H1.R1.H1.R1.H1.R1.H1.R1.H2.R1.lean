import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Normalize the five-cycle so the singleton vertex is at index zero and
indices one and three share the color of v. Tighten the color-class
lower bounds to 4*n < 13*|C_i|, deduce 26*q < 5*n, n^2 < 50*x, and
n^2*p < 50*x*(n/2 - b), then split on whether P ∪ B exceeds 221*n/400.
-/

open scoped Classical
open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

private lemma cross_comm {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    ∑ x ∈ A, #(B.filter (G.Adj x)) = ∑ x ∈ B, #(A.filter (G.Adj x)) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]

private lemma cross_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (hA : G.IsIndepSet (A : Set V)) :
    ∑ x ∈ A, #(A.filter (G.Adj x)) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun y hy hxy => hA hx hy hxy.ne hxy

private lemma weight_term {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
      (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
        ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * s * t := by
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
      simp only [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma weighted_pair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    let w := fun x => (if x ∈ A then s else 0) + (if x ∈ B then t else 0)
    (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
      ((∑ x ∈ A, #(A.filter (G.Adj x)) : ℕ) : ℚ) * s ^ 2 +
        2 * ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * s * t +
        ((∑ x ∈ B, #(B.filter (G.Adj x)) : ℕ) : ℚ) * t ^ 2 := by
  intro w
  dsimp only [w]
  simp_rw [add_mul, mul_add, ite_add_zero, Finset.sum_add_distrib, weight_term, cross_comm G B A]
  ring

private lemma mixed_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (A B : Finset V) (hAB : Disjoint A B) (hB : G.IsIndepSet (B : Set V))
    (hsmall : (A.card : ℚ) < (Fintype.card V : ℚ) / 2)
    (hlarge : (Fintype.card V : ℚ) / 2 ≤ (A.card : ℚ) + B.card) :
    (Fintype.card V : ℚ) ^ 2 * B.card <
      25 * ((∑ x ∈ A, #(A.filter (G.Adj x)) : ℕ) : ℚ) * B.card +
      50 * ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * ((Fintype.card V : ℚ) / 2 - A.card) := by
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
    have hn' : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
    linarith
  have h := cut w hbox (hmass ▸ hfloor)
  rw [weighted_pair G A B 1 t, cross_zero G B hB] at h
  have hh := mul_lt_mul_of_pos_right h hBpos
  dsimp [t] at hh
  field_simp [hBpos.ne'] at hh
  nlinarith only [hh]

private lemma arithmetic_floor (n a b c x y z e : ℚ)
    (ha : 0 < a) (hb : 0 < n / 2 - b) (hc : 0 < n / 2 - c)
    (hs : a + b + c = n) (he : e = x + y + z)
    (hx : n ^ 2 * a < 50 * x * (n / 2 - b)) (hy : n ^ 2 * a < 50 * y * (n / 2 - c))
    (hza : n ^ 2 * b < 50 * z * (n / 2 - c)) (hzb : n ^ 2 * c < 50 * z * (n / 2 - b)) :
    3 * n ^ 2 * a + n ^ 3 < 50 * e * a := by
  set p := n / 2 - b
  set q := n / 2 - c
  have hsum : p + q = a := by dsimp only [p, q]; linarith
  have hsq : 4 * (p * q) ≤ a ^ 2 := by rw [← hsum]; nlinarith only [sq_nonneg (p - q)]
  have sum_xy : n ^ 2 * a * (p + q) < 50 * (x + y) * (p * q) := by
    nlinarith only [mul_lt_mul_of_pos_right hx hc, mul_lt_mul_of_pos_right hy hb]
  have hxy : 4 * n ^ 2 < 50 * (x + y) := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_right h (mul_nonneg hb.le hc.le)
    have h2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg n)
    rw [hsum] at sum_xy
    nlinarith only [sum_xy, h1, h2]
  have hz : n ^ 2 * (n - a) < 50 * z * a := by
    have hnsub : n - a = b + c := by linarith
    rw [hnsub, ← hsum]
    nlinarith only [hza, hzb]
  have h := mul_lt_mul_of_pos_right hxy ha
  rw [he]
  nlinarith only [h, hz]

private lemma degree_room (n a e du dv : ℚ) (hn : 0 < n)
    (hd : 10 * dv < 3 * n) (he : 4 * e ≤ n * (du + dv))
    (hfloor : 3 * n ^ 2 * a + n ^ 3 < 50 * e * a) (ha : 0 < a) :
    n / 2 < du + a := by
  by_contra! h
  have hb : 4 * e < n * (4 * n / 5 - a) := by
    have hs : du + dv < 4 * n / 5 - a := by linarith
    exact he.trans_lt (mul_lt_mul_of_pos_left hs hn)
  have h₁ := mul_lt_mul_of_pos_right hb ha
  have h₂ : 0 ≤ n * ((a - 7 * n / 25) ^ 2 + n ^ 2 / 625) := by positivity
  nlinarith only [h₁, h₂, hfloor]

private lemma cross_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint A B) :
    ∑ x ∈ A ∪ B, #(C.filter (G.Adj x)) =
      ∑ x ∈ A, #(C.filter (G.Adj x)) + ∑ x ∈ B, #(C.filter (G.Adj x)) :=
  Finset.sum_union h

private lemma cross_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint B C) :
    ∑ x ∈ A, #((B ∪ C).filter (G.Adj x)) =
      ∑ x ∈ A, #(B.filter (G.Adj x)) + ∑ x ∈ A, #(C.filter (G.Adj x)) := by
  rw [cross_comm G A, cross_union_left G B C A h, cross_comm G B A, cross_comm G C A]

private lemma partition_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hC : G.IsIndepSet (C : Set V)) (hu : (A ∪ B) ∪ C = univ) :
    G.edgeSet.ncard = ∑ x ∈ A, #(B.filter (G.Adj x)) +
      ∑ x ∈ A, #(C.filter (G.Adj x)) + ∑ x ∈ B, #(C.filter (G.Adj x)) := by
  have hd : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have h : ∑ x ∈ (univ : Finset V), #((univ : Finset V).filter (G.Adj x)) = 2 * G.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard G]
    exact Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm
  rw [← hu, cross_union_left G _ _ _ hd, cross_union_left G A B _ hAB,
    cross_union_right G A _ _ hd, cross_union_right G B _ _ hd,
    cross_union_right G C _ _ hd, cross_union_right G A A B hAB,
    cross_union_right G B A B hAB, cross_union_right G C A B hAB,
    cross_zero G A hA, cross_zero G B hB, cross_zero G C hC,
    cross_comm G B A, cross_comm G C A, cross_comm G C B] at h
  omega

private lemma color_room_and_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 3)) (u v : V)
    (cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (hc : ∀ i, Fintype.card V < 4 * ({x | c x = i} : Set V).ncard)
    (hind : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V)
    (hdeg : 10 * (G.neighborSet v).ncard < 3 * Fintype.card V)
    (hhi : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (hedge : 4 * G.edgeSet.ncard ≤
      Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (i : Fin 3) :
    Fintype.card V < 2 * ((G.neighborSet u).ncard + ({x | c x = i} : Set V).ncard) ∧
      4 * Fintype.card V < 13 * ({x | c x = i} : Set V).ncard := by
  have cases3 : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ x, x = i ∨ x = j ∨ x = k := by decide
  obtain ⟨j, k, hij, hik, hjk, hall⟩ := cases3 i
  let F (r : Fin 3) : Finset V := univ.filter (fun x => c x = r)
  have hF (r : Fin 3) : (F r : Set V) = {x | c x = r} := by ext x; simp [F]
  have hcard (r : Fin 3) : ({x | c x = r} : Set V).ncard = (F r).card := by
    rw [← hF, Set.ncard_coe_finset]
  have hi (r : Fin 3) : G.IsIndepSet (F r : Set V) := by
    rw [hF]; exact fun x hx y hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have disj {r s : Fin 3} (hne : r ≠ s) : Disjoint (F r) (F s) :=
    Finset.disjoint_left.mpr fun x hx hy =>
      hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have hu : (F i ∪ F j) ∪ F k = univ := by
    ext x; simpa [F, or_assoc] using hall (c x)
  have hn_nat : (F i).card + (F j).card + (F k).card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (disj hij),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨disj hik, disj hjk⟩),
      hu, Finset.card_univ]
  have mass (r : Fin 3) :
      (Fintype.card V : ℚ) < 4 * ((F r).card : ℚ) ∧ 8 * ((F r).card : ℚ) < 3 * (Fintype.card V : ℚ) := by
    have h1 := hc r
    have h2 := hind {x | c x = r} (fun x hx y hy _ hxy => c.valid hxy (hx.trans hy.symm))
    rw [hcard] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have pair {r s : Fin 3} (hne : r ≠ s) :
      (Fintype.card V : ℚ) ^ 2 * (F s).card <
        50 * ((∑ x ∈ F r, #((F s).filter (G.Adj x)) : ℕ) : ℚ) * ((Fintype.card V : ℚ) / 2 - (F r).card) := by
    have hm := mixed_floor G cut (F r) (F s) (disj hne) (hi s)
      (by linarith [(mass r).2]) (by linarith [(mass r).1, (mass s).1])
    simpa [cross_zero G (F r) (hi r)] using hm
  have hx := pair hij.symm
  rw [cross_comm G (F j) (F i)] at hx
  have hy := pair hik.symm
  rw [cross_comm G (F k) (F i)] at hy
  have hz := pair hjk.symm
  rw [cross_comm G (F k) (F j)] at hz
  have hsum : ((F i).card : ℚ) + (F j).card + (F k).card = Fintype.card V := by exact_mod_cast hn_nat
  have hE : (G.edgeSet.ncard : ℚ) =
      ((∑ x ∈ F i, #((F j).filter (G.Adj x)) : ℕ) : ℚ) +
      ((∑ x ∈ F i, #((F k).filter (G.Adj x)) : ℕ) : ℚ) +
      ((∑ x ∈ F j, #((F k).filter (G.Adj x)) : ℕ) : ℚ) := by
    exact_mod_cast partition_edges G (F i) (F j) (F k) (disj hij) (disj hik) (disj hjk)
      (hi i) (hi j) (hi k) hu
  have hn : (0 : ℚ) < Fintype.card V := by
    have hn0 : (0 : ℚ) ≤ Fintype.card V := by positivity
    linarith [(mass i).2]
  have ha : (0 : ℚ) < (F i).card := by linarith [(mass i).1]
  have bound := arithmetic_floor (Fintype.card V) (F i).card (F j).card (F k).card
    ((∑ x ∈ F i, #((F j).filter (G.Adj x)) : ℕ) : ℚ)
    ((∑ x ∈ F i, #((F k).filter (G.Adj x)) : ℕ) : ℚ)
    ((∑ x ∈ F j, #((F k).filter (G.Adj x)) : ℕ) : ℚ) G.edgeSet.ncard
    ha (by linarith [(mass j).2]) (by linarith [(mass k).2]) hsum hE hx hy hz (pair hjk)
  have hdv : (10 : ℚ) * (G.neighborSet v).ncard < 3 * (Fintype.card V : ℚ) := by exact_mod_cast hdeg
  have he : (4 : ℚ) * G.edgeSet.ncard ≤
      (Fintype.card V : ℚ) * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) := by exact_mod_cast hedge
  have hroom := degree_room _ _ _ _ _ hn hdv he bound ha
  have h8e : (8 : ℚ) * G.edgeSet.ncard ≤ (Fintype.card V : ℚ) ^ 2 := by exact_mod_cast hhi
  have h13q : 4 * (Fintype.card V : ℚ) ^ 3 < 13 * (Fintype.card V : ℚ) ^ 2 * (F i).card := by
    nlinarith [mul_le_mul_of_nonneg_right h8e ha.le]
  have h13 : 4 * (Fintype.card V : ℚ) < 13 * ((F i).card : ℚ) := by
    have hn2 : (0 : ℚ) < (Fintype.card V : ℚ) ^ 2 := by positivity
    nlinarith
  rw [hcard]
  exact ⟨by exact_mod_cast (show (Fintype.card V : ℚ) < 2 * ((G.neighborSet u).ncard + (F i).card) by linarith),
    by exact_mod_cast h13⟩

private lemma induce_union_indep_edge_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Set V)
    (hAB : Disjoint A B) (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) :
    (G.induce (A ∪ B)).edgeSet.ncard = ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x)) := by
  have h1 := two_mul_induce_edgeSet_ncard G (A ∪ B).toFinset
  have hd : Disjoint A.toFinset B.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hAB
  have hAA : ∑ x ∈ A.toFinset, #(A.toFinset.filter (G.Adj x)) = 0 :=
    cross_zero G A.toFinset (by simpa only [Set.coe_toFinset] using hA)
  have hBB : ∑ x ∈ B.toFinset, #(B.toFinset.filter (G.Adj x)) = 0 :=
    cross_zero G B.toFinset (by simpa only [Set.coe_toFinset] using hB)
  rw [Set.coe_toFinset] at h1
  rw [Set.toFinset_union, cross_union_left G _ _ _ hd,
    cross_union_right G A.toFinset A.toFinset B.toFinset hd,
    cross_union_right G B.toFinset A.toFinset B.toFinset hd,
    hAA, hBB, cross_comm G B.toFinset A.toFinset] at h1
  omega

private lemma bipartite_cut_ineq {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (A B : Set V) (hAB : Disjoint A B) (hA : G.IsIndepSet A) (hB : G.IsIndepSet B)
    (hsmall : 2 * A.ncard < Fintype.card V)
    (hlarge : Fintype.card V ≤ 2 * (A.ncard + B.ncard)) :
    (Fintype.card V : ℚ) ^ 2 * B.ncard <
      50 * ((G.induce (A ∪ B)).edgeSet.ncard : ℚ) * ((Fintype.card V : ℚ) / 2 - A.ncard) := by
  classical
  have hs : (A.toFinset.card : ℚ) < (Fintype.card V : ℚ) / 2 := by
    rw [← Set.ncard_eq_toFinset_card']
    have hq : (2 : ℚ) * A.ncard < Fintype.card V := by exact_mod_cast hsmall
    linarith
  have hl : (Fintype.card V : ℚ) / 2 ≤ (A.toFinset.card : ℚ) + B.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
    have hq : (Fintype.card V : ℚ) ≤ 2 * (A.ncard + B.ncard) := by exact_mod_cast hlarge
    linarith
  have h1 := mixed_floor G cut A.toFinset B.toFinset
    (by simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hAB)
    (by simpa only [Set.coe_toFinset] using hB) hs hl
  rw [cross_zero G A.toFinset (by simpa only [Set.coe_toFinset] using hA),
    ← induce_union_indep_edge_ncard G A B hAB hA hB,
    ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card'] at h1
  simpa using h1

private lemma idx_inj (k : Fin 5) (r : Bool) :
    Function.Injective (fun i : Fin 5 => if r then k + i else k - i) :=
  (by decide : ∀ k : Fin 5, ∀ r : Bool, Function.Injective (fun i : Fin 5 => if r then k + i else k - i)) k r

private lemma idx_adj (k i : Fin 5) (r : Bool) :
    (if r then k + (i + 1) else k - (i + 1)) = (if r then k + i else k - i) + 1 ∨
    (if r then k + (i + 1) else k - (i + 1)) = (if r then k + i else k - i) - 1 :=
  (by decide : ∀ k i : Fin 5, ∀ r : Bool,
    (if r then k + (i + 1) else k - (i + 1)) = (if r then k + i else k - i) + 1 ∨
    (if r then k + (i + 1) else k - (i + 1)) = (if r then k + i else k - i) - 1) k i r

private lemma idx_nbrs (k i : Fin 5) (r : Bool) :
    let idx := fun t : Fin 5 => if r then k + t else k - t
    (idx (i - 1) = idx i - 1 ∧ idx (i + 1) = idx i + 1) ∨
    (idx (i - 1) = idx i + 1 ∧ idx (i + 1) = idx i - 1) :=
  (by decide : ∀ k i : Fin 5, ∀ r : Bool,
    let idx := fun t : Fin 5 => if r then k + t else k - t
    (idx (i - 1) = idx i - 1 ∧ idx (i + 1) = idx i + 1) ∨
    (idx (i - 1) = idx i + 1 ∧ idx (i + 1) = idx i - 1)) k i r

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u ∪ N v)
  ∀ (g : Fin 5 → R),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d z := (N z).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard; let C i := {z | c z = i}
  let P := N u; let Q := N (g 0).1; let B := C (c u)
  let p := P.ncard; let q := Q.ncard; let b := B.ncard
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*p →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(p+d v) → 2*(p+d v) ≤ n →
  (∀ a z, G.Adj a z → d a+d z ≤ p+d v) → (∀ z, 10*d z < 3*n) →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ i, n < 2*(p+(C i).ncard)) → 25*R.ncard < 13*n →
  (∀ i, 4*n < 13*(C i).ncard) →
  (∀ a z, ¬ G.Adj a z → 2*(N a ∪ N z).ncard < n) →
  n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ z : V, #(univ.filter fun i : Fin 5 => G.Adj z (g i).1) ≤ 2) →
  (∀ (z : R) i, G.Adj (g (i-1)).1 z.1 → G.Adj (g (i+1)).1 z.1 → d z.1 ≤ d (g i).1) →
  c (g 0).1 = c u → c (g 1).1 = c v → c (g 2).1 ≠ c u → c (g 2).1 ≠ c v →
  c (g 3).1 = c v → c (g 4).1 = c (g 2).1 →
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ z, w z →
    (n : ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
  (∀ i, 4*d (g i).1 ≤ n) → Disjoint P Q → 2*(p+q) < n →
  n^2 < 50*x → (n^2/50+1)*b ≤ (n/2-p)*x → (n : ℚ)^2*p < 50*(x : ℚ)*((n : ℚ)/2-b) →
  m+x ≤ p*d v → m+y ≤ q*(p+d v-q) →
  (n : ℚ)^2*b < 50*((m : ℚ)*b+(n/2-((p : ℚ)+q))*(x+y)) →
  2*(q+b) < n → 26*q < 5*n →
  (n : ℚ)^2*p < 50*((y : ℚ)*p+(n/2-((q : ℚ)+b))*(m+x)) →
  221*n < 400*(p+b) → 2*n^2 < 79*x → False

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u ∪ N v)
  ∀ (g : Fin 5 → R),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d z := (N z).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard; let C i := {z | c z = i}
  let P := N u; let Q := N (g 0).1; let B := C (c u)
  let p := P.ncard; let q := Q.ncard; let b := B.ncard
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*p →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(p+d v) → 2*(p+d v) ≤ n →
  (∀ a z, G.Adj a z → d a+d z ≤ p+d v) → (∀ z, 10*d z < 3*n) →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ i, n < 2*(p+(C i).ncard)) → 25*R.ncard < 13*n →
  (∀ i, 4*n < 13*(C i).ncard) →
  (∀ a z, ¬ G.Adj a z → 2*(N a ∪ N z).ncard < n) →
  n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ z : V, #(univ.filter fun i : Fin 5 => G.Adj z (g i).1) ≤ 2) →
  (∀ (z : R) i, G.Adj (g (i-1)).1 z.1 → G.Adj (g (i+1)).1 z.1 → d z.1 ≤ d (g i).1) →
  c (g 0).1 = c u → c (g 1).1 = c v → c (g 2).1 ≠ c u → c (g 2).1 ≠ c v →
  c (g 3).1 = c v → c (g 4).1 = c (g 2).1 →
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ z, w z →
    (n : ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
  (∀ i, 4*d (g i).1 ≤ n) → Disjoint P Q → 2*(p+q) < n →
  n^2 < 50*x → (n^2/50+1)*b ≤ (n/2-p)*x → (n : ℚ)^2*p < 50*(x : ℚ)*((n : ℚ)/2-b) →
  m+x ≤ p*d v → m+y ≤ q*(p+d v-q) →
  (n : ℚ)^2*b < 50*((m : ℚ)*b+(n/2-((p : ℚ)+q))*(x+y)) →
  2*(q+b) < n → 26*q < 5*n →
  (n : ℚ)^2*p < 50*((y : ℚ)*p+(n/2-((q : ℚ)+b))*(m+x)) →
  400*(p+b) ≤ 221*n → 5200*p < 1273*n →
  221*n < 400*(C (c v) ∪ N v).ncard → 4*n^2 < 165*E (C (c v) ∪ N v) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hHigh hLow V instV G instG c u v N R g k n e d E P Q B p q b m x y
    ht huv hdu h41 hlo hhi h4 hsmall hmax hdeg hind hroom hRsize hc hpair hERlo hERhi
    hcycle hinj hfilter hreplace h13 h24 hcut hlow hnost hcol hdis hsize hmixP
    hbudgetP hbudgetQ hanchor hqb hcutQBP
  classical
  exfalso
  have hpdu : p = d u := rfl
  have hbu : b = ({z | c z = c u} : Set V).ncard := rfl
  have hc13 : ∀ i, 4 * n < 13 * ({z | c z = i} : Set V).ncard := fun i =>
    (color_room_and_floor G c u v hcut hc hind (hdeg v) hhi h4 i).2
  have hb13 : 4 * n < 13 * b := by rw [hbu]; exact hc13 (c u)
  have hq26 : 26 * q < 5 * n := by omega
  let r : Bool := decide (c (g (k + 1)).1 = c v)
  let idx : Fin 5 → Fin 5 := fun i => if r then k + i else k - i
  let g' : Fin 5 → R := fun i => g (idx i)
  have hg'_cycle : ∀ i, G.Adj (g' i).1 (g' (i + 1)).1 := by
    intro i
    rcases idx_adj k i r with h | h
    · change G.Adj (g (idx i)).1 (g (if r then k + (i + 1) else k - (i + 1))).1
      rw [h]
      exact hcycle (idx i)
    · change G.Adj (g (idx i)).1 (g (if r then k + (i + 1) else k - (i + 1))).1
      rw [h]
      have hsub := hcycle (idx i - 1)
      have hpn : idx i - 1 + 1 = idx i := (by decide : ∀ t : Fin 5, t - 1 + 1 = t) (idx i)
      rw [hpn] at hsub
      exact hsub.symm
  have hg'_inj : Function.Injective g' := hinj.comp (idx_inj k r)
  have hg'_filter : ∀ z : V, #(univ.filter fun i : Fin 5 => G.Adj z (g' i).1) ≤ 2 := by
    intro z
    have hcard : #(univ.filter fun i : Fin 5 => G.Adj z (g' i).1) =
        #((univ.filter fun i : Fin 5 => G.Adj z (g' i).1).image idx) :=
      (Finset.card_image_of_injective _ (idx_inj k r)).symm
    rw [hcard]
    refine (Finset.card_le_card ?_).trans (hfilter z)
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have hg'_rep : ∀ (z : R) i, G.Adj (g' (i - 1)).1 z.1 → G.Adj (g' (i + 1)).1 z.1 →
      d z.1 ≤ d (g' i).1 := by
    intro z i h1 h2
    dsimp only [g', idx] at h1 h2 ⊢
    rcases idx_nbrs k i r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · dsimp only at ha hb
      rw [ha] at h1; rw [hb] at h2
      exact hreplace z (idx i) h1 h2
    · dsimp only at ha hb
      rw [ha] at h1; rw [hb] at h2
      exact hreplace z (idx i) h2 h1
  have hg'_low : ∀ i, 4 * d (g' i).1 ≤ n := fun i => hlow (idx i)
  have h0 : idx 0 = k := by simp [idx]
  have hg'0 : (g' 0).1 = (g k).1 := by simp [g', h0]
  have hg'_colors : c (g' 0).1 = c u ∧ c (g' 1).1 = c v ∧ c (g' 2).1 ≠ c u ∧
      c (g' 2).1 ≠ c v ∧ c (g' 3).1 = c v ∧ c (g' 4).1 = c (g' 2).1 := by
    have hc0 : c (g' 0).1 = c u := by simp only [g', h0, hcol]
    have hne1 : c (g (k + 1)).1 ≠ c u :=
      hnost (k + 1) ((by decide : ∀ t : Fin 5, t + 1 ≠ t) k)
    have hne2 : c (g (k + 2)).1 ≠ c u :=
      hnost (k + 2) ((by decide : ∀ t : Fin 5, t + 2 ≠ t) k)
    have h12 : c (g (k + 1)).1 ≠ c (g (k + 2)).1 := by
      have ha := hcycle (k + 1)
      have hadd : (k + 1) + 1 = k + 2 := (by decide : ∀ t : Fin 5, (t + 1) + 1 = t + 2) k
      rw [hadd] at ha
      exact c.valid ha
    have huv_ne : c u ≠ c v := c.valid huv
    by_cases hcase : c (g (k + 1)).1 = c v
    · have hr : r = true := decide_eq_true hcase
      have h1 : idx 1 = k + 1 := by simp [idx, hr]
      have h2 : idx 2 = k + 2 := by simp [idx, hr]
      have h3 : idx 3 = k + 3 := by simp [idx, hr]
      have h4' : idx 4 = k + 4 := by simp [idx, hr]
      have hne2v : c (g (k + 2)).1 ≠ c v := fun h => h12 (hcase.trans h.symm)
      refine ⟨hc0, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [g', h1, hcase]
      · simp only [g', h2, hne2, ne_eq, not_false_eq_true]
      · simp only [g', h2, hne2v, ne_eq, not_false_eq_true]
      · simp only [g', h3, ← h13, hcase]
      · simp only [g', h4', h2, ← h24]
    · have hr : r = false := decide_eq_false hcase
      have h1 : idx 1 = k + 4 := (by decide : ∀ t : Fin 5, t - 1 = t + 4) k ▸ by simp [idx, hr]
      have h2 : idx 2 = k + 3 := (by decide : ∀ t : Fin 5, t - 2 = t + 3) k ▸ by simp [idx, hr]
      have h3 : idx 3 = k + 2 := (by decide : ∀ t : Fin 5, t - 3 = t + 2) k ▸ by simp [idx, hr]
      have h4' : idx 4 = k + 1 := (by decide : ∀ t : Fin 5, t - 4 = t + 1) k ▸ by simp [idx, hr]
      have hc2v : c (g (k + 2)).1 = c v :=
        (by decide : ∀ a b c1 c2 : Fin 3, a ≠ b → c1 ≠ a → c2 ≠ a → c1 ≠ c2 → c1 ≠ b → c2 = b)
          (c u) (c v) (c (g (k + 1)).1) (c (g (k + 2)).1) huv_ne hne1 hne2 h12 hcase
      refine ⟨hc0, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [g', h1, ← h24, hc2v]
      · simp only [g', h2, ← h13, hne1, ne_eq, not_false_eq_true]
      · simp only [g', h2, ← h13, hcase, ne_eq, not_false_eq_true]
      · simp only [g', h3, hc2v]
      · simp only [g', h4', h2, ← h13]
  have hPind : G.IsIndepSet P := by
    intro a ha z hz _ haz
    exact ht {u, a, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hz, haz⟩)
  have hBind : G.IsIndepSet B := fun a ha z hz _ haz => c.valid haz (ha.trans hz.symm)
  have hPB : Disjoint P B := Set.disjoint_left.mpr fun z hz hb => c.valid hz hb.symm
  have hx50 : n ^ 2 < 50 * x := by
    have hPBhalf : (n / 2 : ℕ) ≤ (P ∪ B).ncard := by
      have hPBcard : (P ∪ B).ncard = p + b := Set.ncard_union_eq hPB
      have hroom_u := hroom (c u)
      omega
    let S : Finset V := (P ∪ B).toFinset
    have hS : (S : Set V) = P ∪ B := Set.coe_toFinset (P ∪ B)
    let w : V → ℚ := fun z => if z ∈ S then 1 else 0
    have hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1 := fun z => by dsimp [w]; split_ifs <;> norm_num
    have hmass : ((n / 2 : ℕ) : ℚ) ≤ ∑ z, w z := by
      have hsum_w : ∑ z, w z = (S.card : ℚ) := by simp [w]
      have hScard : S.card = (P ∪ B).ncard := by rw [← hS, Set.ncard_coe_finset]
      rw [hsum_w, hScard]
      exact_mod_cast hPBhalf
    have hcw := hcut w hw hmass
    have hsumE : (∑ a : V, ∑ z : V, if G.Adj a z then w a * w z else 0) = 2 * (x : ℚ) := by
      have h2 := two_mul_induce_edgeSet_ncard G S
      rw [hS] at h2
      have h2q : (2 * (x : ℚ)) = ((∑ a ∈ S, #(S.filter (G.Adj a)) : ℕ) : ℚ) := by
        exact_mod_cast h2
      have hwt := weight_term G S S 1 1
      change (∑ a : V, ∑ z : V, if G.Adj a z then w a * w z else 0) = _ at hwt
      rw [hwt, ← h2q, mul_one, mul_one]
    rw [hsumE] at hcw
    exact_mod_cast (show (n : ℚ) ^ 2 < 50 * (x : ℚ) by linarith)
  have hcutBP : (n : ℚ) ^ 2 * p < 50 * (x : ℚ) * ((n : ℚ) / 2 - b) := by
    have hbhalf : 2 * b < n := by
      have hb3 := hind B hBind
      omega
    have hPBroom : n ≤ 2 * (b + p) := by
      have hru := hroom (c u)
      omega
    have hbi := bipartite_cut_ineq G hcut B P hPB.symm hBind hPind hbhalf hPBroom
    rwa [Set.union_comm] at hbi
  have hnpos : 0 < n := by omega
  have hppos : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hdvpos : (0 : ℚ) < d v := by exact_mod_cast (show 0 < d v by omega)
  have hdis' : Disjoint (N u) (N (g' 0).1) := by rw [hg'0]; exact hdis
  have hsize' : 2 * ((N u).ncard + (N (g' 0).1).ncard) < n := by rw [hg'0]; exact hsize
  have hbP' : E (N u ∪ N (g' 0).1) + E (N u ∪ {z | c z = c u}) ≤ (N u).ncard * d v := by
    rw [hg'0]; exact hbudgetP
  have hbQ' : E (N u ∪ N (g' 0).1) + E (N (g' 0).1 ∪ {z | c z = c u}) ≤
      (N (g' 0).1).ncard * ((N u).ncard + d v - (N (g' 0).1).ncard) := by
    rw [hg'0]; exact hbudgetQ
  have hanch' : (n : ℚ) ^ 2 * ({z | c z = c u} : Set V).ncard <
      50 * ((E (N u ∪ N (g' 0).1) : ℚ) * ({z | c z = c u} : Set V).ncard +
        (n / 2 - (((N u).ncard : ℚ) + (N (g' 0).1).ncard)) *
          (E (N u ∪ {z | c z = c u}) + E (N (g' 0).1 ∪ {z | c z = c u}))) := by
    rw [hg'0]; exact hanchor
  have hqbp' : (n : ℚ) ^ 2 * (N u).ncard <
      50 * ((E (N (g' 0).1 ∪ {z | c z = c u}) : ℚ) * (N u).ncard +
        (n / 2 - (((N (g' 0).1).ncard : ℚ) + ({z | c z = c u} : Set V).ncard)) *
          (E (N u ∪ N (g' 0).1) + E (N u ∪ {z | c z = c u}))) := by
    rw [hg'0]; exact hcutQBP
  have hq26' : 26 * (N (g' 0).1).ncard < 5 * n := by rw [hg'0]; exact hq26
  have hqb' : 2 * ((N (g' 0).1).ncard + ({z | c z = c u} : Set V).ncard) < n := by
    rw [hg'0]; exact hqb
  by_cases hBigU : 221 * n < 400 * (p + b)
  · have hx79 : 2 * n ^ 2 < 79 * x := by
      have h4p : 4 * p ≤ n := by omega
      have h4pq : 4 * (p : ℚ) ≤ n := by exact_mod_cast h4p
      have hbigq : 221 * (n : ℚ) < 400 * ((p : ℚ) + b) := by exact_mod_cast hBigU
      have hstep : 100 * ((n : ℚ) / 2 - b) < 79 * p := by linarith
      have hxnn : (0 : ℚ) ≤ x := by positivity
      have hmul : (n : ℚ) ^ 2 * p < (79 / 2 : ℚ) * x * p := by nlinarith only [hcutBP, hstep, hxnn]
      have hlt : (n : ℚ) ^ 2 < (79 / 2 : ℚ) * x := lt_of_mul_lt_mul_right hmul hppos.le
      exact_mod_cast (show 2 * (n : ℚ) ^ 2 < 79 * (x : ℚ) by linarith)
    exact hHigh V G c u v g' ht huv hdu h41 hlo hhi h4 hsmall hmax hdeg hind hroom
      hRsize hc13 hpair hERlo hERhi hg'_cycle hg'_inj hg'_filter hg'_rep
      hg'_colors.1 hg'_colors.2.1 hg'_colors.2.2.1 hg'_colors.2.2.2.1
      hg'_colors.2.2.2.2.1 hg'_colors.2.2.2.2.2 hcut hg'_low
      hdis' hsize' hx50 hmixP hcutBP hbP' hbQ' hanch' hqb' hq26' hqbp'
      hBigU hx79
  · have hSmallU : 400 * (p + b) ≤ 221 * n := le_of_not_gt hBigU
    have hpCap : 5200 * p < 1273 * n := by omega
    let Cv : Set V := {z | c z = c v}
    let s : Fin 3 := (g' 2).1 |> c
    let Cs : Set V := {z | c z = s}
    have huv_ne : c u ≠ c v := c.valid huv
    have hsu : s ≠ c u := hg'_colors.2.2.1
    have hsv : s ≠ c v := hg'_colors.2.2.2.1
    have hCover : ∀ z : V, (c z = c u ∨ c z = c v) ∨ c z = s :=
      fun z => (by decide : ∀ a b t i : Fin 3, a ≠ b → t ≠ a → t ≠ b → (i = a ∨ i = b) ∨ i = t)
        (c u) (c v) s (c z) huv_ne hsu hsv
    have hBCv : Disjoint B Cv :=
      Set.disjoint_left.mpr fun _ h1 h2 => huv_ne (h1.symm.trans h2)
    have hBCs : Disjoint (B ∪ Cv) Cs := by
      apply Set.disjoint_left.mpr
      rintro z (h1 | h2) h3
      · exact hsu (h3.symm.trans h1)
      · exact hsv (h3.symm.trans h2)
    have hAll : (B ∪ Cv) ∪ Cs = Set.univ := Set.eq_univ_of_forall hCover
    have hSum : b + Cv.ncard + Cs.ncard = n := by
      change B.ncard + Cv.ncard + Cs.ncard = n
      rw [← Set.ncard_union_eq hBCv, ← Set.ncard_union_eq hBCs, hAll, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    have hCsInd : G.IsIndepSet Cs := fun a ha z hz _ haz => c.valid haz (ha.trans hz.symm)
    have hCs8 : 8 * Cs.ncard < 3 * n := hind Cs hCsInd
    have hCvInd : G.IsIndepSet Cv := fun a ha z hz _ haz => c.valid haz (ha.trans hz.symm)
    have hNvInd : G.IsIndepSet (N v) := by
      intro a ha z hz _ haz
      exact ht {v, a, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hz, haz⟩)
    have hCvNv : Disjoint Cv (N v) :=
      Set.disjoint_left.mpr fun _ hz hn => c.valid hn hz.symm
    have hBvCard : (Cv ∪ N v).ncard = Cv.ncard + d v := Set.ncard_union_eq hCvNv
    have h4n : 12 * n < 25 * (p + d v) := by
      have h3n : 3 * n ^ 2 < 25 * e := hlo
      have h4e : 4 * e ≤ n * (p + d v) := h4
      have : n * (12 * n) < n * (25 * (p + d v)) := by nlinarith only [h3n, h4e]
      exact Nat.lt_of_mul_lt_mul_left this
    have hBigV : 221 * n < 400 * (Cv ∪ N v).ncard := by omega
    have hBv165 : 4 * n ^ 2 < 165 * E (Cv ∪ N v) := by
      have hCv_half : 2 * Cv.ncard < n := by
        have hCv8 := hind Cv hCvInd
        omega
      have hBv_half : n ≤ 2 * (Cv.ncard + d v) := by omega
      have hcutBv := bipartite_cut_ineq G hcut Cv (N v) hCvNv hCvInd hNvInd hCv_half hBv_half
      have hBigVq : 221 * (n : ℚ) < 400 * ((Cv.ncard : ℚ) + d v) := by
        exact_mod_cast (show 221 * n < 400 * (Cv.ncard + d v) by omega)
      have hdegvq : 10 * (d v : ℚ) < 3 * n := by exact_mod_cast hdeg v
      have hstep : 40 * ((n : ℚ) / 2 - Cv.ncard) < 33 * d v := by linarith
      have hEnn : (0 : ℚ) ≤ E (Cv ∪ N v) := by positivity
      have hmul : (n : ℚ) ^ 2 * d v < (165 / 4 : ℚ) * E (Cv ∪ N v) * d v := by
        nlinarith only [hcutBv, hstep, hEnn]
      have hlt : (n : ℚ) ^ 2 < (165 / 4 : ℚ) * E (Cv ∪ N v) :=
        lt_of_mul_lt_mul_right hmul hdvpos.le
      exact_mod_cast (show 4 * (n : ℚ) ^ 2 < 165 * (E (Cv ∪ N v) : ℚ) by linarith)
    exact hLow V G c u v g' ht huv hdu h41 hlo hhi h4 hsmall hmax hdeg hind hroom
      hRsize hc13 hpair hERlo hERhi hg'_cycle hg'_inj hg'_filter hg'_rep
      hg'_colors.1 hg'_colors.2.1 hg'_colors.2.2.1 hg'_colors.2.2.2.1
      hg'_colors.2.2.2.2.1 hg'_colors.2.2.2.2.2 hcut hg'_low
      hdis' hsize' hx50 hmixP hcutBP hbP' hbQ' hanch' hqb' hq26' hqbp'
      hSmallU hpCap hBigV hBv165

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
