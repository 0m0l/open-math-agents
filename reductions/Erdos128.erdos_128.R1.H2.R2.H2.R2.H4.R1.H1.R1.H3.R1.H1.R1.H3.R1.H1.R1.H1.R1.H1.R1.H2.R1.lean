import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
Orient the five-cycle so the singleton vertex is at index zero and indices one
and three share the color of v. Tighten all color-class lower bounds to
4*n < 13*|C_i|, decompose the overlap I = N(u) ∩ N(g_0) inside the anchor cut
and degree budgets, and split by whether N(g_0) ∪ C(u) and N(u) ∪ C(u) reach
the relevant thresholds.
-/

open scoped Classical
open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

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

private lemma cross_disj_indep {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (hAB : Disjoint A B)
    (hI : G.IsIndepSet ((A ∪ B : Finset V) : Set V)) :
    ∑ x ∈ A, #(B.filter (G.Adj x)) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y hy hxy
  have hne : x ≠ y := fun h => Finset.disjoint_left.mp hAB hx (h ▸ hy)
  exact hI (by simp [hx]) (by simp [hy]) hne hxy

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

private lemma toFinset_congr {V : Type} {S T : Set V} [Fintype S] [Fintype T]
    (h : S = T) : S.toFinset = T.toFinset := by
  ext w
  simp only [Set.mem_toFinset, h]

private lemma cross_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hk : ∀ x ∈ A, (G.neighborSet x).ncard ≤ k) :
    ∑ x ∈ A, #(B.filter (G.Adj x)) ≤ A.card * k := by
  calc
    ∑ x ∈ A, #(B.filter (G.Adj x))
      ≤ ∑ x ∈ A, (G.neighborSet x).ncard := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [ncard_neighborSet_eq_card_filter G x]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ ≤ ∑ _x ∈ A, k := Finset.sum_le_sum hk
    _ = A.card * k := by simp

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
    have hn' : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by
      exact_mod_cast hn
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
  have _hroom := degree_room _ _ _ _ _ hn hdv he bound ha
  have h8e : (8 : ℚ) * G.edgeSet.ncard ≤ (Fintype.card V : ℚ) ^ 2 := by exact_mod_cast hhi
  have h13q : 4 * (Fintype.card V : ℚ) ^ 3 < 13 * (Fintype.card V : ℚ) ^ 2 * (F i).card := by
    nlinarith [mul_le_mul_of_nonneg_right h8e ha.le]
  have h13 : 4 * (Fintype.card V : ℚ) < 13 * ((F i).card : ℚ) := by
    have hn2 : (0 : ℚ) < (Fintype.card V : ℚ) ^ 2 := by positivity
    nlinarith
  rw [hcard]
  exact_mod_cast h13

private lemma union_edges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Set V) (hd : Disjoint S T) :
    (G.induce (S ∪ T)).edgeSet.ncard =
      (G.induce S).edgeSet.ncard + (G.induce T).edgeSet.ncard +
        ∑ x ∈ S.toFinset, #(T.toFinset.filter (G.Adj x)) := by
  have hf : Disjoint S.toFinset T.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hd
  have hS := two_mul_induce_edgeSet_ncard G S.toFinset
  have hT := two_mul_induce_edgeSet_ncard G T.toFinset
  have hU := two_mul_induce_edgeSet_ncard G (S ∪ T).toFinset
  rw [Set.coe_toFinset] at hS hT hU
  rw [Set.toFinset_union, cross_union_left G _ _ _ hf,
    cross_union_right G S.toFinset S.toFinset T.toFinset hf,
    cross_union_right G T.toFinset S.toFinset T.toFinset hf,
    cross_comm G T.toFinset S.toFinset] at hU
  omega

private lemma induce_union_indep_edge_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Set V)
    (hAB : Disjoint A B) (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) :
    (G.induce (A ∪ B)).edgeSet.ncard = ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x)) := by
  have h := union_edges G A B hAB
  have hA0 : ∑ x ∈ A.toFinset, #(A.toFinset.filter (G.Adj x)) = 0 :=
    cross_zero G A.toFinset (by simpa only [Set.coe_toFinset] using hA)
  have hB0 : ∑ x ∈ B.toFinset, #(B.toFinset.filter (G.Adj x)) = 0 :=
    cross_zero G B.toFinset (by simpa only [Set.coe_toFinset] using hB)
  have h2A := two_mul_induce_edgeSet_ncard G A.toFinset
  have h2B := two_mul_induce_edgeSet_ncard G B.toFinset
  rw [Set.coe_toFinset] at h2A h2B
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
  have h1 := mixed_floor G cut A.toFinset B.toFinset
    (by simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hAB)
    (by simpa only [Set.coe_toFinset] using hB)
    (by
      rw [← Set.ncard_eq_toFinset_card']
      have hq : (2 : ℚ) * A.ncard < Fintype.card V := by exact_mod_cast hsmall
      linarith)
    (by
      rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
      have hq : (Fintype.card V : ℚ) ≤ 2 * (A.ncard + B.ncard) := by exact_mod_cast hlarge
      linarith)
  rw [cross_zero G A.toFinset (by simpa only [Set.coe_toFinset] using hA),
    ← induce_union_indep_edge_ncard G A B hAB hA hB,
    ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card'] at h1
  simpa using h1

private lemma union_cut_one {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (S : Set V) (hlarge : Fintype.card V / 2 ≤ S.ncard) :
    Fintype.card V ^ 2 < 50 * (G.induce S).edgeSet.ncard := by
  classical
  let w : V → ℚ := fun x => if x ∈ S then 1 else 0
  have hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x => by dsimp [w]; split_ifs <;> norm_num
  have hmass : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x := by
    simp only [w, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfc : #(univ.filter fun x => x ∈ S) = S.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
    rw [hfc]
    exact_mod_cast hlarge
  have hcw := cut w hw hmass
  have hsumE : (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
      2 * ((G.induce S).edgeSet.ncard : ℚ) := by
    have h2 := two_mul_induce_edgeSet_ncard G S.toFinset
    rw [Set.coe_toFinset] at h2
    have h2q : (2 * ((G.induce S).edgeSet.ncard : ℚ)) =
        ((∑ x ∈ S.toFinset, #(S.toFinset.filter (G.Adj x)) : ℕ) : ℚ) := by
      exact_mod_cast h2
    rw [h2q]
    push_cast
    simp only [Finset.card_filter]
    push_cast
    calc
      (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
          ∑ x ∈ S.toFinset, ∑ y, if G.Adj x y then w x * w y else 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        have hx' : x ∉ S := by simpa [Set.mem_toFinset] using hx
        simp [w, hx']
      _ = ∑ x ∈ S.toFinset, ∑ y ∈ S.toFinset, if G.Adj x y then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' : x ∈ S := by simpa [Set.mem_toFinset] using hx
        calc
          _ = ∑ y ∈ S.toFinset, if G.Adj x y then w x * w y else 0 := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro y _ hy
            have hy' : y ∉ S := by simpa [Set.mem_toFinset] using hy
            simp [w, hy']
          _ = _ := by
            apply Finset.sum_congr rfl
            intro y hy
            have hy' : y ∈ S := by simpa [Set.mem_toFinset] using hy
            simp [w, hx', hy']
  rw [hsumE] at hcw
  exact_mod_cast (show (Fintype.card V : ℚ) ^ 2 < 50 * ((G.induce S).edgeSet.ncard : ℚ) by linarith)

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
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d w := (N w).ncard
  let E S := (G.induce S).edgeSet.ncard; let C i := {w | c w = i}
  let P := N u; let Q := N (g 0).1; let I := P ∩ Q; let B := C (c u)
  let p := P.ncard; let q := Q.ncard; let o := I.ncard; let b := B.ncard
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B); let z := E (I ∪ B)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*p →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(p+d v) → 2*(p+d v) ≤ n →
  12*n < 25*(p+d v) → (∀ a w, G.Adj a w → d a+d w ≤ p+d v) → (∀ w, 10*d w < 3*n) →
  (∀ J, G.IsIndepSet J → 8*J.ncard < 3*n) → (∀ i, n < 2*(p+(C i).ncard)) →
  25*R.ncard < 13*n → (∀ i, 4*n < 13*(C i).ncard) →
  (∀ a w, ¬ G.Adj a w → 2*(N a ∪ N w).ncard < n) → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ w, #(univ.filter fun i : Fin 5 => G.Adj w (g i).1) ≤ 2) →
  (∀ (w : R) i, G.Adj (g (i-1)).1 w.1 → G.Adj (g (i+1)).1 w.1 → d w.1 ≤ d (g i).1) →
  c (g 0).1 = c u → c (g 1).1 = c v → c (g 2).1 ≠ c u → c (g 2).1 ≠ c v →
  c (g 3).1 = c v → c (g 4).1 = c (g 2).1 →
  (∀ w : V → ℚ, (∀ a, 0 ≤ w a ∧ w a ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ a, w a →
    (n : ℚ)^2 < 25*∑ a, ∑ a2, if G.Adj a a2 then w a*w a2 else 0) →
  (∀ i, 4*d (g i).1 ≤ n) → 1 ≤ o → o ≤ p → o ≤ q → 2*(p+q-o) < n →
  n^2 < 50*x → (n : ℚ)^2*p < 50*(x : ℚ)*((n : ℚ)/2-b) →
  2*o ≤ z → m+x ≤ (p-o)*d v+z → z ≤ o*d v → m+y ≤ (q-o)*(p+d v-q)+z → z ≤ o*(p+d v-q) →
  (n : ℚ)^2*b < 50*((m : ℚ)*b+((n : ℚ)/2-((p : ℚ)+q-o))*((x : ℚ)+y-z)) →
  n ≤ 2*(q+b) → n < 8*q → n^2 < 50*y →
  (n : ℚ)^2*b < 50*(y : ℚ)*((n : ℚ)/2-q) → (n : ℚ)^2*q < 50*(y : ℚ)*((n : ℚ)/2-b) →
  221*n < 400*(p+b) → 2*n^2 < 79*x → ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u ∪ N v)
  ∀ (g : Fin 5 → R),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d w := (N w).ncard
  let E S := (G.induce S).edgeSet.ncard; let C i := {w | c w = i}
  let P := N u; let Q := N (g 0).1; let I := P ∩ Q; let B := C (c u)
  let p := P.ncard; let q := Q.ncard; let o := I.ncard; let b := B.ncard
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B); let z := E (I ∪ B)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*p →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(p+d v) → 2*(p+d v) ≤ n →
  12*n < 25*(p+d v) → (∀ a w, G.Adj a w → d a+d w ≤ p+d v) → (∀ w, 10*d w < 3*n) →
  (∀ J, G.IsIndepSet J → 8*J.ncard < 3*n) → (∀ i, n < 2*(p+(C i).ncard)) →
  25*R.ncard < 13*n → (∀ i, 4*n < 13*(C i).ncard) →
  (∀ a w, ¬ G.Adj a w → 2*(N a ∪ N w).ncard < n) → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ w, #(univ.filter fun i : Fin 5 => G.Adj w (g i).1) ≤ 2) →
  (∀ (w : R) i, G.Adj (g (i-1)).1 w.1 → G.Adj (g (i+1)).1 w.1 → d w.1 ≤ d (g i).1) →
  c (g 0).1 = c u → c (g 1).1 = c v → c (g 2).1 ≠ c u → c (g 2).1 ≠ c v →
  c (g 3).1 = c v → c (g 4).1 = c (g 2).1 →
  (∀ w : V → ℚ, (∀ a, 0 ≤ w a ∧ w a ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ a, w a →
    (n : ℚ)^2 < 25*∑ a, ∑ a2, if G.Adj a a2 then w a*w a2 else 0) →
  (∀ i, 4*d (g i).1 ≤ n) → 1 ≤ o → o ≤ p → o ≤ q → 2*(p+q-o) < n →
  n^2 < 50*x → (n : ℚ)^2*p < 50*(x : ℚ)*((n : ℚ)/2-b) →
  2*o ≤ z → m+x ≤ (p-o)*d v+z → z ≤ o*d v → m+y ≤ (q-o)*(p+d v-q)+z → z ≤ o*(p+d v-q) →
  (n : ℚ)^2*b < 50*((m : ℚ)*b+((n : ℚ)/2-((p : ℚ)+q-o))*((x : ℚ)+y-z)) →
  n ≤ 2*(q+b) → n < 8*q → n^2 < 50*y →
  (n : ℚ)^2*b < 50*(y : ℚ)*((n : ℚ)/2-q) → (n : ℚ)^2*q < 50*(y : ℚ)*((n : ℚ)/2-b) →
  400*(p+b) ≤ 221*n → 5200*p < 1273*n →
  221*n < 400*(C (c v) ∪ N v).ncard → 4*n^2 < 165*E (C (c v) ∪ N v) →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H3 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u ∪ N v)
  ∀ (g : Fin 5 → R),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d w := (N w).ncard
  let E S := (G.induce S).edgeSet.ncard; let C i := {w | c w = i}
  let P := N u; let Q := N (g 0).1; let I := P ∩ Q; let B := C (c u)
  let p := P.ncard; let q := Q.ncard; let o := I.ncard; let b := B.ncard
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B); let z := E (I ∪ B)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*p →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(p+d v) → 2*(p+d v) ≤ n →
  12*n < 25*(p+d v) → (∀ a w, G.Adj a w → d a+d w ≤ p+d v) → (∀ w, 10*d w < 3*n) →
  (∀ J, G.IsIndepSet J → 8*J.ncard < 3*n) → (∀ i, n < 2*(p+(C i).ncard)) →
  25*R.ncard < 13*n → (∀ i, 4*n < 13*(C i).ncard) →
  (∀ a w, ¬ G.Adj a w → 2*(N a ∪ N w).ncard < n) → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ w, #(univ.filter fun i : Fin 5 => G.Adj w (g i).1) ≤ 2) →
  (∀ (w : R) i, G.Adj (g (i-1)).1 w.1 → G.Adj (g (i+1)).1 w.1 → d w.1 ≤ d (g i).1) →
  c (g 0).1 = c u → c (g 1).1 = c v → c (g 2).1 ≠ c u → c (g 2).1 ≠ c v →
  c (g 3).1 = c v → c (g 4).1 = c (g 2).1 →
  (∀ w : V → ℚ, (∀ a, 0 ≤ w a ∧ w a ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ a, w a →
    (n : ℚ)^2 < 25*∑ a, ∑ a2, if G.Adj a a2 then w a*w a2 else 0) →
  (∀ i, 4*d (g i).1 ≤ n) → 1 ≤ o → o ≤ p → o ≤ q → 2*(p+q-o) < n →
  n^2 < 50*x → (n : ℚ)^2*p < 50*(x : ℚ)*((n : ℚ)/2-b) →
  2*o ≤ z → m+x ≤ (p-o)*d v+z → z ≤ o*d v → m+y ≤ (q-o)*(p+d v-q)+z → z ≤ o*(p+d v-q) →
  (n : ℚ)^2*b < 50*((m : ℚ)*b+((n : ℚ)/2-((p : ℚ)+q-o))*((x : ℚ)+y-z)) →
  2*(q+b) < n → 26*q < 5*n → q < p →
  (n : ℚ)^2*((p : ℚ)-o) < 50*((y : ℚ)*((p : ℚ)-o)+((n : ℚ)/2-((q : ℚ)+b))*((m : ℚ)+x-z)) →
  221*n < 400*(p+b) → 2*n^2 < 79*x → ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H4 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u ∪ N v)
  ∀ (g : Fin 5 → R),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d w := (N w).ncard
  let E S := (G.induce S).edgeSet.ncard; let C i := {w | c w = i}
  let P := N u; let Q := N (g 0).1; let I := P ∩ Q; let B := C (c u)
  let p := P.ncard; let q := Q.ncard; let o := I.ncard; let b := B.ncard
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B); let z := E (I ∪ B)
  G.CliqueFree 3→G.Adj u v→d u ≤ d v→41*n < 250*p→3*n^2 < 25*e→8*e ≤ n^2→
  4*e ≤ n*(p+d v)→2*(p+d v) ≤ n→12*n < 25*(p+d v)→(∀ a w, G.Adj a w → d a+d w ≤ p+d v)→
  (∀ w, 10*d w < 3*n)→(∀ J, G.IsIndepSet J → 8*J.ncard < 3*n)→(∀ i, n < 2*(p+(C i).ncard))→
  25*R.ncard < 13*n→(∀ i, 4*n < 13*(C i).ncard)→(∀ a w, ¬ G.Adj a w → 2*(N a ∪ N w).ncard < n)→
  n^2 < 50*E R→200*E R < 9*n^2→(∀ i, G.Adj (g i).1 (g (i+1)).1)→Function.Injective g→
  (∀ w, #(univ.filter fun i : Fin 5 => G.Adj w (g i).1) ≤ 2)→
  (∀ (w : R) i, G.Adj (g (i-1)).1 w.1 → G.Adj (g (i+1)).1 w.1 → d w.1 ≤ d (g i).1)→
  c (g 0).1 = c u→c (g 1).1 = c v→c (g 2).1 ≠ c u→c (g 2).1 ≠ c v→c (g 3).1 = c v→c (g 4).1 = c (g 2).1→
  (∀ w : V → ℚ, (∀ a, 0 ≤ w a ∧ w a ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ a, w a →
    (n : ℚ)^2 < 25*∑ a, ∑ a2, if G.Adj a a2 then w a*w a2 else 0)→
  (∀ i, 4*d (g i).1 ≤ n) → 1 ≤ o → o ≤ p → o ≤ q → 2*(p+q-o) < n→
  n^2 < 50*x→(n : ℚ)^2*p < 50*(x : ℚ)*((n : ℚ)/2-b)→
  2*o ≤ z→m+x ≤ (p-o)*d v+z→z ≤ o*d v→m+y ≤ (q-o)*(p+d v-q)+z→z ≤ o*(p+d v-q)→
  (n : ℚ)^2*b < 50*((m : ℚ)*b+((n : ℚ)/2-((p : ℚ)+q-o))*((x : ℚ)+y-z))→
  2*(q+b) < n→26*q < 5*n→q < p→
  (n : ℚ)^2*((p : ℚ)-o) < 50*((y : ℚ)*((p : ℚ)-o)+((n : ℚ)/2-((q : ℚ)+b))*((m : ℚ)+x-z))→
  400*(p+b) ≤ 221*n→5200*p < 1273*n→221*n < 400*(C (c v) ∪ N v).ncard→
  4*n^2 < 165*E (C (c v) ∪ N v)→∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 V instV G instG c u v g k n e N d E R A B _q
    ht huv hdu h41 hlo hhi h4e hmax hcard hhalf hsize hrlo hrhi hdeg hc hind hpair
    hcycle hinj hfilter hreplace hlow h13 h24 hsingle hcol _hmixed hcut hroom hanchor hoverlap
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  classical
  have h2pdv : 2 * (d u + d v) ≤ n := by omega
  have h12n : 12 * n < 25 * (d u + d v) := by
    have hprod : n * (12 * n) < n * (25 * (d u + d v)) := by nlinarith only [hlo, h4e]
    exact Nat.lt_of_mul_lt_mul_left hprod
  have hc13 : ∀ i, 4 * n < 13 * ({w | c w = i} : Set V).ncard := fun i =>
    color_room_and_floor G c u v hcut hc hind (hdeg v) hhi h4e i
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
  have hg'_filter : ∀ w : V, #(univ.filter fun i : Fin 5 => G.Adj w (g' i).1) ≤ 2 := by
    intro w
    have hcardf : #(univ.filter fun i : Fin 5 => G.Adj w (g' i).1) =
        #((univ.filter fun i : Fin 5 => G.Adj w (g' i).1).image idx) :=
      (Finset.card_image_of_injective _ (idx_inj k r)).symm
    rw [hcardf]
    refine (Finset.card_le_card ?_).trans (hfilter w)
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have hg'_rep : ∀ (w : R) i, G.Adj (g' (i - 1)).1 w.1 → G.Adj (g' (i + 1)).1 w.1 →
      d w.1 ≤ d (g' i).1 := by
    intro w i ha hb
    dsimp only [g', idx] at ha hb ⊢
    rcases idx_nbrs k i r with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · dsimp only at h1' h2'
      rw [h1'] at ha; rw [h2'] at hb
      exact hreplace w (idx i) ha hb
    · dsimp only at h1' h2'
      rw [h1'] at ha; rw [h2'] at hb
      exact hreplace w (idx i) hb ha
  have hg'_low : ∀ i, 4 * d (g' i).1 ≤ n := fun i => hlow (idx i)
  have h0 : idx 0 = k := by simp [idx]
  have hg'0 : (g' 0).1 = (g k).1 := by simp [g', h0]
  have hg'_colors : c (g' 0).1 = c u ∧ c (g' 1).1 = c v ∧ c (g' 2).1 ≠ c u ∧
      c (g' 2).1 ≠ c v ∧ c (g' 3).1 = c v ∧ c (g' 4).1 = c (g' 2).1 := by
    have hc0 : c (g' 0).1 = c u := by simp only [g', h0, hcol]
    have hne1 : c (g (k + 1)).1 ≠ c u := by
      intro heq
      exact hsingle (k + 1) ((by decide : ∀ t : Fin 5, t + 1 ≠ t) k) (heq.trans hcol.symm)
    have hne2 : c (g (k + 2)).1 ≠ c u := by
      intro heq
      exact hsingle (k + 2) ((by decide : ∀ t : Fin 5, t + 2 ≠ t) k) (heq.trans hcol.symm)
    have h12 : c (g (k + 1)).1 ≠ c (g (k + 2)).1 := by
      have ha := hcycle (k + 1)
      have hadd : (k + 1) + 1 = k + 2 := (by decide : ∀ t : Fin 5, (t + 1) + 1 = t + 2) k
      rw [hadd] at ha
      exact c.valid ha
    have huv_ne : c u ≠ c v := c.valid huv
    by_cases hcase : c (g (k + 1)).1 = c v
    · have hr : r = true := decide_eq_true hcase
      have h1' : idx 1 = k + 1 := by simp [idx, hr]
      have h2' : idx 2 = k + 2 := by simp [idx, hr]
      have h3' : idx 3 = k + 3 := by simp [idx, hr]
      have h4' : idx 4 = k + 4 := by simp [idx, hr]
      have hne2v : c (g (k + 2)).1 ≠ c v := fun h => h12 (hcase.trans h.symm)
      refine ⟨hc0, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [g', h1', hcase]
      · simp only [g', h2', hne2, ne_eq, not_false_eq_true]
      · simp only [g', h2', hne2v, ne_eq, not_false_eq_true]
      · simp only [g', h3', ← h13, hcase]
      · simp only [g', h4', h2', ← h24]
    · have hr : r = false := decide_eq_false hcase
      have h1' : idx 1 = k + 4 := (by decide : ∀ t : Fin 5, t - 1 = t + 4) k ▸ by simp [idx, hr]
      have h2' : idx 2 = k + 3 := (by decide : ∀ t : Fin 5, t - 2 = t + 3) k ▸ by simp [idx, hr]
      have h3' : idx 3 = k + 2 := (by decide : ∀ t : Fin 5, t - 3 = t + 2) k ▸ by simp [idx, hr]
      have h4' : idx 4 = k + 1 := (by decide : ∀ t : Fin 5, t - 4 = t + 1) k ▸ by simp [idx, hr]
      have hc2v : c (g (k + 2)).1 = c v :=
        (by decide : ∀ a b c1 c2 : Fin 3, a ≠ b → c1 ≠ a → c2 ≠ a → c1 ≠ c2 → c1 ≠ b → c2 = b)
          (c u) (c v) (c (g (k + 1)).1) (c (g (k + 2)).1) huv_ne hne1 hne2 h12 hcase
      refine ⟨hc0, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [g', h1', ← h24, hc2v]
      · simp only [g', h2', ← h13, hne1, ne_eq, not_false_eq_true]
      · simp only [g', h2', ← h13, hcase, ne_eq, not_false_eq_true]
      · simp only [g', h3', hc2v]
      · simp only [g', h4', h2', ← h13]
  let P := N u
  let Q := N (g' 0).1
  let I := P ∩ Q
  let P' := P \ Q
  let Q' := Q \ P
  let p := P.ncard
  let q := Q.ncard
  let o := I.ncard
  let b := B.ncard
  let m := E (P ∪ Q)
  let x := E (P ∪ B)
  let y := E (Q ∪ B)
  let z := E (I ∪ B)
  have hQeq : Q = N (g k).1 := by simp only [Q, hg'0]
  have hAeq : P ∪ Q = A := by simp only [A, P, hQeq]
  have hroomB : n < 2 * (p + b) := hroom (c u)
  have hnpos : 0 < n := by
    have h41' : 41 * n < 250 * p := h41
    omega
  have ho_pos : 1 ≤ o := by
    obtain ⟨w, hw⟩ := hoverlap
    have hwI : w ∈ I := by simpa only [I, P, hQeq] using hw
    exact (Set.ncard_pos (Set.toFinite I)).mpr ⟨w, hwI⟩
  have ho_le_p : o ≤ p := Set.ncard_le_ncard Set.inter_subset_left
  have ho_le_q : o ≤ q := Set.ncard_le_ncard Set.inter_subset_right
  have hAq_lt : ¬ G.Adj u (g' 0).1 := by
    rw [hg'0]
    exact fun h => (g k).2.2 (Or.inl h)
  have hA_half : 2 * (P ∪ Q).ncard < n := hpair u (g' 0).1 hAq_lt
  have hA_card : (P ∪ Q).ncard + o = p + q := Set.ncard_union_add_ncard_inter P Q
  have h2pqo : 2 * (p + q - o) < n := by omega
  have hPind : G.IsIndepSet P := fun a ha w hw _ haw =>
    ht {u, a, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hw, haw⟩)
  have hQind : G.IsIndepSet Q := fun a ha w hw _ haw =>
    ht {(g' 0).1, a, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hw, haw⟩)
  have hIind : G.IsIndepSet I := hPind.mono Set.inter_subset_left
  have hP'ind : G.IsIndepSet P' := hPind.mono Set.sdiff_subset
  have hQ'ind : G.IsIndepSet Q' := hQind.mono Set.sdiff_subset
  have hBind : G.IsIndepSet B := fun a ha w hw _ haw => c.valid haw (ha.trans hw.symm)
  have hPB : Disjoint P B := Set.disjoint_left.mpr fun w hw hb => c.valid hw hb.symm
  have hQB : Disjoint Q B := Set.disjoint_left.mpr fun w hw hb => c.valid hw (hg'_colors.1.trans hb.symm)
  have hIB : Disjoint I B := hPB.mono_left Set.inter_subset_left
  have hP'B : Disjoint P' B := hPB.mono_left Set.sdiff_subset
  have hQ'B : Disjoint Q' B := hQB.mono_left Set.sdiff_subset
  have hAB : Disjoint (P ∪ Q) B := Set.disjoint_union_left.mpr ⟨hPB, hQB⟩
  have hP'I : Disjoint P' I := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
  have hQ'I : Disjoint Q' I := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
  have hPQ' : Disjoint P Q' := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  have hQP' : Disjoint Q P' := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  have hP'Q' : Disjoint P' Q' := hPQ'.mono_left Set.sdiff_subset
  have hPuQ' : P ∪ Q' = P ∪ Q := by
    ext w
    by_cases hw : w ∈ P <;> simp [Q', hw]
  have hQuP' : Q ∪ P' = P ∪ Q := by
    ext w
    by_cases hw : w ∈ Q <;> simp [P', hw, or_comm]
  have hP'uI : P' ∪ I = P := by
    ext w
    simp only [Set.mem_union, P', I, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hQ'uI : Q' ∪ I = Q := by
    ext w
    simp only [Set.mem_union, Q', I, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hP'card : P'.ncard = p - o := by
    have h := Set.ncard_union_eq hP'I
    rw [hP'uI] at h
    omega
  have hQ'card : Q'.ncard = q - o := by
    have h := Set.ncard_union_eq hQ'I
    rw [hQ'uI] at h
    omega
  have hx_eq : x = ∑ w ∈ P.toFinset, #(B.toFinset.filter (G.Adj w)) := by
    convert induce_union_indep_edge_ncard G P B hPB hPind hBind
  have hy_eq : y = ∑ w ∈ Q.toFinset, #(B.toFinset.filter (G.Adj w)) := by
    convert induce_union_indep_edge_ncard G Q B hQB hQind hBind
  have hz_eq : z = ∑ w ∈ I.toFinset, #(B.toFinset.filter (G.Adj w)) := by
    convert induce_union_indep_edge_ncard G I B hIB hIind hBind
  have hm_PQ' : m = ∑ w ∈ P.toFinset, #(Q'.toFinset.filter (G.Adj w)) := by
    change E (P ∪ Q) = _
    rw [← hPuQ']
    convert induce_union_indep_edge_ncard G P Q' hPQ' hPind hQ'ind
  have hm_QP' : m = ∑ w ∈ Q.toFinset, #(P'.toFinset.filter (G.Adj w)) := by
    change E (P ∪ Q) = _
    rw [← hQuP']
    convert induce_union_indep_edge_ncard G Q P' hQP' hQind hP'ind
  have hm_P'Q' : m = ∑ w ∈ P'.toFinset, #(Q'.toFinset.filter (G.Adj w)) := by
    have hf : Disjoint P'.toFinset I.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hP'I
    have hfI : Disjoint I.toFinset Q'.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hQ'I.symm
    have hI0 : ∑ w ∈ I.toFinset, #(Q'.toFinset.filter (G.Adj w)) = 0 := by
      apply cross_disj_indep G I.toFinset Q'.toFinset hfI
      rwa [Finset.coe_union, Set.coe_toFinset, Set.coe_toFinset, Set.union_comm, hQ'uI]
    rw [hm_PQ', ← toFinset_congr hP'uI, Set.toFinset_union, cross_union_left G _ _ _ hf,
      hI0, add_zero]
  have hx_split : x = ∑ w ∈ P'.toFinset, #(B.toFinset.filter (G.Adj w)) + z := by
    have hf : Disjoint P'.toFinset I.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hP'I
    rw [hx_eq, ← toFinset_congr hP'uI, Set.toFinset_union, cross_union_left G _ _ _ hf,
      ← hz_eq]
  have hy_split : y = ∑ w ∈ Q'.toFinset, #(B.toFinset.filter (G.Adj w)) + z := by
    have hf : Disjoint Q'.toFinset I.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hQ'I
    rw [hy_eq, ← toFinset_congr hQ'uI, Set.toFinset_union, cross_union_left G _ _ _ hf,
      ← hz_eq]
  have hcrossAB : ∑ w ∈ (P ∪ Q).toFinset, #(B.toFinset.filter (G.Adj w)) + z = x + y := by
    have hf : Disjoint P.toFinset Q'.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hPQ'
    have hsum_eq : ∑ w ∈ (P ∪ Q).toFinset, #(B.toFinset.filter (G.Adj w)) =
        ∑ w ∈ P.toFinset, #(B.toFinset.filter (G.Adj w)) +
        ∑ w ∈ Q'.toFinset, #(B.toFinset.filter (G.Adj w)) := by
      rw [← toFinset_congr hPuQ', Set.toFinset_union, cross_union_left G _ _ _ hf]
    rw [hsum_eq, ← hx_eq]
    omega
  have hx50 : n ^ 2 < 50 * x := by
    apply union_cut_one G hcut (P ∪ B)
    have hPBc : (P ∪ B).ncard = p + b := Set.ncard_union_eq hPB
    omega
  have hcutBP : (n : ℚ) ^ 2 * p < 50 * (x : ℚ) * ((n : ℚ) / 2 - b) := by
    have hBhalf : 2 * b < n := by
      have hB8 := hind B hBind
      omega
    have hBProom : n ≤ 2 * (b + p) := by
      omega
    have hbi := bipartite_cut_ineq G hcut B P hPB.symm hBind hPind hBhalf hBProom
    rwa [Set.union_comm] at hbi
  have h2o_le_z : 2 * o ≤ z := by
    have huB : u ∈ B.toFinset := (Set.mem_toFinset).mpr rfl
    have hgkB : (g' 0).1 ∈ B.toFinset := (Set.mem_toFinset).mpr hg'_colors.1
    have hne_ugk : u ≠ (g' 0).1 := by
      intro heq
      have huNv : u ∈ N v := huv.symm
      rw [heq] at huNv
      exact (g' 0).2.2 (Or.inr huNv)
    have hsub (w : V) (hw : w ∈ I.toFinset) : 2 ≤ #(B.toFinset.filter (G.Adj w)) := by
      have hwI : w ∈ I := (Set.mem_toFinset).mp hw
      have hpair_sub : ({u, (g' 0).1} : Finset V) ⊆ B.toFinset.filter (G.Adj w) := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨huB, hwI.1.symm⟩
        · exact Finset.mem_filter.mpr ⟨hgkB, hwI.2.symm⟩
      have hcard2 : #({u, (g' 0).1} : Finset V) = 2 := Finset.card_pair hne_ugk
      exact hcard2 ▸ Finset.card_le_card hpair_sub
    have hsum := Finset.sum_le_sum hsub
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    rw [← hz_eq, ← Set.ncard_eq_toFinset_card'] at hsum
    exact (Nat.mul_comm 2 o) ▸ hsum
  have hbudgetP' : m + x ≤ (p - o) * d v + z := by
    have hf : Disjoint Q'.toFinset B.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hQ'B
    have hbnd := cross_bound G P'.toFinset (Q'.toFinset ∪ B.toFinset) (d v) (fun w hw => by
      have hwP : w ∈ P := Set.sdiff_subset ((Set.mem_toFinset).mp hw)
      have hh := hmax u w hwP
      change d w ≤ d v
      omega)
    rw [cross_union_right G _ _ _ hf, ← hm_P'Q', ← Set.ncard_eq_toFinset_card', hP'card] at hbnd
    omega
  have hbudgetI_dv : z ≤ o * d v := by
    have hbnd := cross_bound G I.toFinset B.toFinset (d v) (fun w hw => by
      have hwP : w ∈ P := Set.inter_subset_left ((Set.mem_toFinset).mp hw)
      have hh := hmax u w hwP
      change d w ≤ d v
      omega)
    rw [← hz_eq, ← Set.ncard_eq_toFinset_card'] at hbnd
    exact hbnd
  have hbudgetQ' : m + y ≤ (q - o) * (p + d v - q) + z := by
    have hf : Disjoint P'.toFinset B.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hP'B
    have hbnd := cross_bound G Q'.toFinset (P'.toFinset ∪ B.toFinset) (p + d v - q) (fun w hw => by
      have hwQ : w ∈ Q := Set.sdiff_subset ((Set.mem_toFinset).mp hw)
      have hh := hmax (g' 0).1 w hwQ
      change q + d w ≤ p + d v at hh
      change d w ≤ p + d v - q
      omega)
    rw [cross_union_right G _ _ _ hf, cross_comm G Q'.toFinset P'.toFinset, ← hm_P'Q',
      ← Set.ncard_eq_toFinset_card', hQ'card] at hbnd
    omega
  have hbudgetI_q : z ≤ o * (p + d v - q) := by
    have hbnd := cross_bound G I.toFinset B.toFinset (p + d v - q) (fun w hw => by
      have hwQ : w ∈ Q := Set.inter_subset_right ((Set.mem_toFinset).mp hw)
      have hh := hmax (g' 0).1 w hwQ
      change q + d w ≤ p + d v at hh
      change d w ≤ p + d v - q
      omega)
    rw [← hz_eq, ← Set.ncard_eq_toFinset_card'] at hbnd
    exact hbnd
  have hanchor' : (n : ℚ) ^ 2 * b <
      50 * ((m : ℚ) * b + ((n : ℚ) / 2 - ((p : ℚ) + q - o)) * ((x : ℚ) + y - z)) := by
    have h1 : ((P ∪ Q).ncard : ℚ) = (p : ℚ) + q - o := by
      have hq : ((P ∪ Q).ncard : ℚ) + o = p + q := by exact_mod_cast hA_card
      linarith
    have h2 : ((∑ w ∈ (P ∪ Q).toFinset, #(B.toFinset.filter (G.Adj w)) : ℕ) : ℚ) =
        (x : ℚ) + y - z := by
      have hq : ((∑ w ∈ (P ∪ Q).toFinset, #(B.toFinset.filter (G.Adj w)) : ℕ) : ℚ) +
          z = x + y := by exact_mod_cast hcrossAB
      linarith
    have hE : E A = m := congrArg E hAeq.symm
    have hcardA : A.ncard = (P ∪ Q).ncard := congrArg Set.ncard hAeq.symm
    have hfinA : A.toFinset = (P ∪ Q).toFinset := toFinset_congr hAeq.symm
    rwa [hE, hcardA, hfinA, h1, h2] at hanchor
  have hpb_case :
      (221 * n < 400 * (p + b) ∧ 2 * n ^ 2 < 79 * x) ∨
      (400 * (p + b) ≤ 221 * n ∧ 5200 * p < 1273 * n ∧
        221 * n < 400 * ({w | c w = c v} ∪ N v).ncard ∧
        4 * n ^ 2 < 165 * E ({w | c w = c v} ∪ N v)) := by
    have hppos : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hdvpos : (0 : ℚ) < d v := by exact_mod_cast (show 0 < d v by omega)
    by_cases hBigU : 221 * n < 400 * (p + b)
    · refine Or.inl ⟨hBigU, ?_⟩
      have h4p : 4 * p ≤ n := by
        have hpu : p ≤ d v := hdu
        have hsum : 2 * (p + d v) ≤ n := h2pdv
        omega
      have h4pq : 4 * (p : ℚ) ≤ n := by exact_mod_cast h4p
      have hbigq : 221 * (n : ℚ) < 400 * ((p : ℚ) + b) := by exact_mod_cast hBigU
      have hstep : 100 * ((n : ℚ) / 2 - b) < 79 * p := by linarith
      have hxnn : (0 : ℚ) ≤ x := by positivity
      have hmul : (n : ℚ) ^ 2 * p < (79 / 2 : ℚ) * x * p := by
        linarith only [hcutBP, mul_le_mul_of_nonneg_left hstep.le hxnn]
      have hlt : (n : ℚ) ^ 2 < (79 / 2 : ℚ) * x := lt_of_mul_lt_mul_right hmul hppos.le
      exact_mod_cast (show 2 * (n : ℚ) ^ 2 < 79 * (x : ℚ) by linarith)
    · have hSmallU : 400 * (p + b) ≤ 221 * n := le_of_not_gt hBigU
      have hb13 : 4 * n < 13 * b := hc13 (c u)
      have hpCap : 5200 * p < 1273 * n := by omega
      let Cv : Set V := {w | c w = c v}
      let s : Fin 3 := c (g' 2).1
      let Cs : Set V := {w | c w = s}
      have huv_ne : c u ≠ c v := c.valid huv
      have hsu : s ≠ c u := hg'_colors.2.2.1
      have hsv : s ≠ c v := hg'_colors.2.2.2.1
      have hCover : ∀ w : V, (c w = c u ∨ c w = c v) ∨ c w = s :=
        fun w => (by decide : ∀ a b t i : Fin 3, a ≠ b → t ≠ a → t ≠ b → (i = a ∨ i = b) ∨ i = t)
          (c u) (c v) s (c w) huv_ne hsu hsv
      have hBCv : Disjoint B Cv :=
        Set.disjoint_left.mpr fun _ ha hb => huv_ne (ha.symm.trans hb)
      have hBCs : Disjoint (B ∪ Cv) Cs := by
        apply Set.disjoint_left.mpr
        rintro w (ha | hb) hs'
        · exact hsu (hs'.symm.trans ha)
        · exact hsv (hs'.symm.trans hb)
      have hAll : (B ∪ Cv) ∪ Cs = Set.univ := Set.eq_univ_of_forall hCover
      have hSum : b + Cv.ncard + Cs.ncard = n := by
        change B.ncard + Cv.ncard + Cs.ncard = n
        rw [← Set.ncard_union_eq hBCv, ← Set.ncard_union_eq hBCs, hAll, Set.ncard_univ,
          Nat.card_eq_fintype_card]
      have hCsInd : G.IsIndepSet Cs := fun a ha w hw _ haw => c.valid haw (ha.trans hw.symm)
      have hCs8 : 8 * Cs.ncard < 3 * n := hind Cs hCsInd
      have hCvInd : G.IsIndepSet Cv := fun a ha w hw _ haw => c.valid haw (ha.trans hw.symm)
      have hNvInd : G.IsIndepSet (N v) := fun a ha w hw _ haw =>
        ht {v, a, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hw, haw⟩)
      have hCvNv : Disjoint Cv (N v) :=
        Set.disjoint_left.mpr fun _ hw hn => c.valid hn hw.symm
      have hBvCard : (Cv ∪ N v).ncard = Cv.ncard + d v := Set.ncard_union_eq hCvNv
      have hBigVsum : 221 * n < 400 * (Cv.ncard + d v) := by
        have hdegreeSum : 12 * n < 25 * (p + d v) := h12n
        omega
      have hBigV : 221 * n < 400 * (Cv ∪ N v).ncard := by
        rwa [hBvCard]
      have hBv165 : 4 * n ^ 2 < 165 * E (Cv ∪ N v) := by
        have hCv_half : 2 * Cv.ncard < n := by
          have hCv8 := hind Cv hCvInd
          omega
        have hBv_half : n ≤ 2 * (Cv.ncard + d v) := by omega
        have hcutBv := bipartite_cut_ineq G hcut Cv (N v) hCvNv hCvInd hNvInd hCv_half hBv_half
        have hBigVq : 221 * (n : ℚ) < 400 * ((Cv.ncard : ℚ) + d v) := by
          exact_mod_cast hBigVsum
        have hdegvq : 10 * (d v : ℚ) < 3 * n := by exact_mod_cast hdeg v
        have hstep : 40 * ((n : ℚ) / 2 - Cv.ncard) < 33 * d v := by linarith
        have hEnn : (0 : ℚ) ≤ E (Cv ∪ N v) := by positivity
        have hmul : (n : ℚ) ^ 2 * d v < (165 / 4 : ℚ) * E (Cv ∪ N v) * d v := by
          linarith only [hcutBv, mul_le_mul_of_nonneg_left hstep.le hEnn]
        have hlt : (n : ℚ) ^ 2 < (165 / 4 : ℚ) * E (Cv ∪ N v) :=
          lt_of_mul_lt_mul_right hmul hdvpos.le
        exact_mod_cast (show 4 * (n : ℚ) ^ 2 < 165 * (E (Cv ∪ N v) : ℚ) by linarith)
      exact Or.inr ⟨hSmallU, hpCap, hBigV, hBv165⟩
  by_cases hqb : n ≤ 2 * (q + b)
  · have hq8 : n < 8 * q := by
      have hB8 := hind B hBind
      omega
    have hy50 : n ^ 2 < 50 * y := by
      apply union_cut_one G hcut (Q ∪ B)
      have hQBc : (Q ∪ B).ncard = q + b := Set.ncard_union_eq hQB
      omega
    have hQhalf : 2 * q < n := by
      have h4q := hg'_low 0
      omega
    have hcutQB : (n : ℚ) ^ 2 * b < 50 * (y : ℚ) * ((n : ℚ) / 2 - q) :=
      bipartite_cut_ineq G hcut Q B hQB hQind hBind hQhalf hqb
    have hcutBQ : (n : ℚ) ^ 2 * q < 50 * (y : ℚ) * ((n : ℚ) / 2 - b) := by
      have hBhalf : 2 * b < n := by
        have hB8 := hind B hBind
        omega
      have hbi := bipartite_cut_ineq G hcut B Q hQB.symm hBind hQind hBhalf (by omega)
      rwa [Set.union_comm] at hbi
    rcases hpb_case with ⟨hBigU, hx79⟩ | ⟨hSmallU, hpCap, hBigV, hBv165⟩
    · exact h1 V G c u v g' ht huv hdu h41 hlo hhi h4e h2pdv h12n hmax hdeg hind hroom
        hsize hc13 hpair hrlo hrhi hg'_cycle hg'_inj hg'_filter hg'_rep
        hg'_colors.1 hg'_colors.2.1 hg'_colors.2.2.1 hg'_colors.2.2.2.1
        hg'_colors.2.2.2.2.1 hg'_colors.2.2.2.2.2 hcut hg'_low
        ho_pos ho_le_p ho_le_q h2pqo hx50 hcutBP h2o_le_z hbudgetP' hbudgetI_dv
        hbudgetQ' hbudgetI_q hanchor' hqb hq8 hy50 hcutQB hcutBQ hBigU hx79
    · exact h2 V G c u v g' ht huv hdu h41 hlo hhi h4e h2pdv h12n hmax hdeg hind hroom
        hsize hc13 hpair hrlo hrhi hg'_cycle hg'_inj hg'_filter hg'_rep
        hg'_colors.1 hg'_colors.2.1 hg'_colors.2.2.1 hg'_colors.2.2.2.1
        hg'_colors.2.2.2.2.1 hg'_colors.2.2.2.2.2 hcut hg'_low
        ho_pos ho_le_p ho_le_q h2pqo hx50 hcutBP h2o_le_z hbudgetP' hbudgetI_dv
        hbudgetQ' hbudgetI_q hanchor' hqb hq8 hy50 hcutQB hcutBQ hSmallU hpCap hBigV hBv165
  · have hqblt : 2 * (q + b) < n := lt_of_not_ge hqb
    have hq26 : 26 * q < 5 * n := by
      have hb13 : 4 * n < 13 * b := hc13 (c u)
      omega
    have hqp : q < p := by
      omega
    have hcutQBP' : (n : ℚ) ^ 2 * ((p : ℚ) - o) <
        50 * ((y : ℚ) * ((p : ℚ) - o) + ((n : ℚ) / 2 - ((q : ℚ) + b)) * ((m : ℚ) + x - z)) := by
      have hSdis : Disjoint (Q ∪ B) P' := Set.disjoint_union_left.mpr ⟨hQP', hP'B.symm⟩
      have hSsmall : (((Q ∪ B).toFinset).card : ℚ) < (n : ℚ) / 2 := by
        rw [← Set.ncard_eq_toFinset_card', Set.ncard_union_eq hQB, Nat.cast_add]
        have hq : (2 : ℚ) * ((q : ℚ) + b) < n := by exact_mod_cast hqblt
        linarith
      have hSlarge : (n : ℚ) / 2 ≤ (((Q ∪ B).toFinset).card : ℚ) + (P'.toFinset).card := by
        rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card',
          Set.ncard_union_eq hQB, Nat.cast_add, hP'card]
        have hnat : n ≤ 2 * (q + b + (p - o)) := by omega
        have hq : (n : ℚ) ≤ 2 * ((q : ℚ) + b + ((p - o : ℕ) : ℚ)) := by exact_mod_cast hnat
        linarith
      have hmix := mixed_floor G hcut (Q ∪ B).toFinset P'.toFinset
        (by simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hSdis)
        (by simpa only [Set.coe_toFinset] using hP'ind)
        hSsmall hSlarge
      have hEQB : ∑ w ∈ (Q ∪ B).toFinset, #((Q ∪ B).toFinset.filter (G.Adj w)) = 2 * y := by
        have h2 := two_mul_induce_edgeSet_ncard G (Q ∪ B).toFinset
        rw [Set.coe_toFinset] at h2
        exact h2.symm
      have hcrossS : ∑ w ∈ (Q ∪ B).toFinset, #(P'.toFinset.filter (G.Adj w)) + z = m + x := by
        have hfQB : Disjoint Q.toFinset B.toFinset := by
          simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hQB
        rw [Set.toFinset_union, cross_union_left G _ _ _ hfQB, ← hm_QP',
          cross_comm G B.toFinset P'.toFinset, hx_split, Nat.add_assoc]
      have hcastP' : (P'.toFinset.card : ℚ) = (p : ℚ) - o := by
        rw [← Set.ncard_eq_toFinset_card', hP'card]
        exact Nat.cast_sub ho_le_p
      have hcastQB : ((Q ∪ B).toFinset.card : ℚ) = (q : ℚ) + b := by
        rw [← Set.ncard_eq_toFinset_card', Set.ncard_union_eq hQB]
        push_cast; rfl
      have hcastCross : ((∑ w ∈ (Q ∪ B).toFinset, #(P'.toFinset.filter (G.Adj w)) : ℕ) : ℚ) =
          (m : ℚ) + x - z := by
        have hq : ((∑ w ∈ (Q ∪ B).toFinset, #(P'.toFinset.filter (G.Adj w)) : ℕ) : ℚ) + z = m + x := by
          exact_mod_cast hcrossS
        linarith
      change (n : ℚ) ^ 2 * (P'.toFinset.card : ℚ) <
        25 * ((∑ w ∈ (Q ∪ B).toFinset, #((Q ∪ B).toFinset.filter (G.Adj w)) : ℕ) : ℚ) *
          (P'.toFinset.card : ℚ) +
        50 * ((∑ w ∈ (Q ∪ B).toFinset, #(P'.toFinset.filter (G.Adj w)) : ℕ) : ℚ) *
          ((n : ℚ) / 2 - ((Q ∪ B).toFinset.card : ℚ)) at hmix
      rw [hEQB, Nat.cast_mul, Nat.cast_ofNat, hcastP', hcastQB, hcastCross] at hmix
      linarith only [hmix]
    rcases hpb_case with ⟨hBigU, hx79⟩ | ⟨hSmallU, hpCap, hBigV, hBv165⟩
    · exact h3 V G c u v g' ht huv hdu h41 hlo hhi h4e h2pdv h12n hmax hdeg hind hroom
        hsize hc13 hpair hrlo hrhi hg'_cycle hg'_inj hg'_filter hg'_rep
        hg'_colors.1 hg'_colors.2.1 hg'_colors.2.2.1 hg'_colors.2.2.2.1
        hg'_colors.2.2.2.2.1 hg'_colors.2.2.2.2.2 hcut hg'_low
        ho_pos ho_le_p ho_le_q h2pqo hx50 hcutBP h2o_le_z hbudgetP' hbudgetI_dv
        hbudgetQ' hbudgetI_q hanchor' hqblt hq26 hqp hcutQBP' hBigU hx79
    · exact h4 V G c u v g' ht huv hdu h41 hlo hhi h4e h2pdv h12n hmax hdeg hind hroom
        hsize hc13 hpair hrlo hrhi hg'_cycle hg'_inj hg'_filter hg'_rep
        hg'_colors.1 hg'_colors.2.1 hg'_colors.2.2.1 hg'_colors.2.2.2.1
        hg'_colors.2.2.2.2.1 hg'_colors.2.2.2.2.2 hcut hg'_low
        ho_pos ho_le_p ho_le_q h2pqo hx50 hcutBP h2o_le_z hbudgetP' hbudgetI_dv
        hbudgetQ' hbudgetI_q hanchor' hqblt hq26 hqp hcutQBP' hSmallU hpCap hBigV hBv165

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
