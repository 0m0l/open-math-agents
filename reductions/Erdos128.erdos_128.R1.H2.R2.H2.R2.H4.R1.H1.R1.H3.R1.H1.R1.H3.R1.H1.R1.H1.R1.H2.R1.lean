import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1

/-!
Orient the residual five-cycle so the singleton vertex `g 0` has color `c v` and the
adjacent vertices `g 1`, `g 3` have color `c u`. Derive the global fractional cut,
the tightened color-class lower bound `4 * n < 13 * |C_i|`, the color-room inequality
`n < 2 * (d u + |C_i|)`, and the mixed anchor cut on `N v ∪ N (g 0)` against the `c v`
color class, then split on whether `N v` and `N (g 0)` are disjoint or overlap.
-/

open scoped Classical
open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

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

private lemma anchor_mixed {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring (Fin 3)) (u v z : V)
    (hdu : (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard)
    (hcolor : c z = c v)
    (cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (hsmall : 2 * (G.neighborSet v ∪ G.neighborSet z).ncard < Fintype.card V)
    (hroom : Fintype.card V < 2 * ((G.neighborSet u).ncard + ({x | c x = c v} : Set V).ncard)) :
    let A := G.neighborSet v ∪ G.neighborSet z
    let B := {x | c x = c v}
    (Fintype.card V : ℚ) ^ 2 * B.ncard <
      50 * (((G.induce A).edgeSet.ncard : ℚ) * B.ncard +
        ((Fintype.card V : ℚ) / 2 - A.ncard) * ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x))) := by
  classical
  let A := G.neighborSet v ∪ G.neighborSet z
  let B := {x | c x = c v}
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hb
    rcases hx with hv | hz
    · exact c.valid hv hb.symm
    · exact c.valid hz (hcolor.trans hb.symm)
  have hind : G.IsIndepSet B := fun x hx y hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have hlarge : Fintype.card V < 2 * (A.ncard + B.ncard) := by
    change Fintype.card V < 2 * ((G.neighborSet u).ncard + B.ncard) at hroom
    have hmono := Set.ncard_le_ncard (show G.neighborSet v ⊆ A from Set.subset_union_left) (Set.toFinite A)
    omega
  have ca : ((A.toFinset : Finset V) : Set V) = A := Set.coe_toFinset A
  have cb : ((B.toFinset : Finset V) : Set V) = B := Set.coe_toFinset B
  have hd' : Disjoint A.toFinset B.toFinset := by
    rw [← Finset.disjoint_coe, ca, cb]; exact hd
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
  rw [← hdiag, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card'] at h
  push_cast at h
  have hcast : ((∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x)) : ℕ) : ℚ) =
      ∑ x ∈ A.toFinset, (#(B.toFinset.filter (G.Adj x)) : ℚ) := by push_cast; rfl
  rw [← hcast] at h
  have h2 : (2 : ℚ) * ((G.induce A).edgeSet.ncard : ℚ) * (B.ncard : ℚ) * 25 =
      50 * ((G.induce A).edgeSet.ncard : ℚ) * (B.ncard : ℚ) := by ring
  nlinarith only [h, h2]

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
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let A := N v ∪ N (g 0).1; let B := {x | c x = c v}
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
  3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
  n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → (∀ x, 10 * d x < 3 * n) →
  (∀ i, 4 * n < 13 * ({x | c x = i} : Set V).ncard) →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
  (∀ x : V, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ i, 4 * d (g i).1 ≤ n) →
  c (g 0).1 = c v ∧ c (g 1).1 = c u ∧ c (g 2).1 ≠ c u ∧ c (g 2).1 ≠ c v ∧
   c (g 3).1 = c u ∧ c (g 4).1 = c (g 2).1 →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}; ∀ T, Disjoint S T → G.IsIndepSet T →
   S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
   (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  (∀ i, n < 2 * (d u + ({x | c x = i} : Set V).ncard)) →
  (n : ℚ) ^ 2 * B.ncard < 50 * ((E A : ℚ) * B.ncard + ((n : ℚ) / 2 - A.ncard) *
   ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x))) →
  Disjoint (N v) (N (g 0).1) → ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let A := N v ∪ N (g 0).1; let B := {x | c x = c v}
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
  3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
  n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → (∀ x, 10 * d x < 3 * n) →
  (∀ i, 4 * n < 13 * ({x | c x = i} : Set V).ncard) →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
  (∀ x : V, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ i, 4 * d (g i).1 ≤ n) →
  c (g 0).1 = c v ∧ c (g 1).1 = c u ∧ c (g 2).1 ≠ c u ∧ c (g 2).1 ≠ c v ∧
   c (g 3).1 = c u ∧ c (g 4).1 = c (g 2).1 →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}; ∀ T, Disjoint S T → G.IsIndepSet T →
   S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
   (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  (∀ i, n < 2 * (d u + ({x | c x = i} : Set V).ncard)) →
  (n : ℚ) ^ 2 * B.ncard < 50 * ((E A : ℚ) * B.ncard + ((n : ℚ) / 2 - A.ncard) *
   ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x))) →
  (∃ x, x ∈ N v ∩ N (g 0).1) → ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro hD hO V instV G instG c u v g k n e N d E R q p ht huv hdu h41 hlo hhi h4
    hmax hcard hhalf hsize hrlo hrhi hdeg hc hind hpair hcycle hinj hfilter hreplace
    hlow _hcuts hmixed h13 h24 hsingle hcv
  classical
  by_contra hno
  have cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0 := by
    intro w hw hmass
    by_contra! hcost
    exact hno (fractional_sparse_half G w hw hmass (by linarith))
  have rf : ∀ i, n < 2 * (d u + ({x | c x = i} : Set V).ncard) ∧
      4 * n < 13 * ({x | c x = i} : Set V).ncard :=
    fun i => color_room_and_floor G c u v cut hc hind (hdeg v) hhi h4 i
  have room : ∀ i, n < 2 * (d u + ({x | c x = i} : Set V).ncard) := fun i => (rf i).1
  have hc13 : ∀ i, 4 * n < 13 * ({x | c x = i} : Set V).ncard := fun i => (rf i).2
  let r : Bool := decide (c (g (k + 1)).1 = c u)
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
  have hg'_filter : ∀ x : V, #(univ.filter fun i : Fin 5 => G.Adj x (g' i).1) ≤ 2 := by
    intro x
    have hcard : #(univ.filter fun i : Fin 5 => G.Adj x (g' i).1) =
        #((univ.filter fun i : Fin 5 => G.Adj x (g' i).1).image idx) :=
      (Finset.card_image_of_injective _ (idx_inj k r)).symm
    rw [hcard]
    refine (Finset.card_le_card ?_).trans (hfilter x)
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have hg'_rep : ∀ (x : R) i, G.Adj (g' (i - 1)).1 x.1 → G.Adj (g' (i + 1)).1 x.1 →
      d x.1 ≤ d (g' i).1 := by
    intro x i h1 h2
    dsimp only [g', idx] at h1 h2 ⊢
    rcases idx_nbrs k i r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · dsimp only at ha hb
      rw [ha] at h1; rw [hb] at h2
      exact hreplace x (idx i) h1 h2
    · dsimp only at ha hb
      rw [ha] at h1; rw [hb] at h2
      exact hreplace x (idx i) h2 h1
  have hg'_low : ∀ i, 4 * d (g' i).1 ≤ n := fun i => hlow (idx i)
  have hg'_colors : c (g' 0).1 = c v ∧ c (g' 1).1 = c u ∧ c (g' 2).1 ≠ c u ∧
      c (g' 2).1 ≠ c v ∧ c (g' 3).1 = c u ∧ c (g' 4).1 = c (g' 2).1 := by
    have h0 : idx 0 = k := by simp [idx]
    have hc0 : c (g' 0).1 = c v := by simp only [g', h0, hcv]
    have hne1 : c (g (k + 1)).1 ≠ c v := by
      simpa only [hcv] using hsingle (k + 1) ((by decide : ∀ t : Fin 5, t + 1 ≠ t) k)
    have hne2 : c (g (k + 2)).1 ≠ c v := by
      simpa only [hcv] using hsingle (k + 2) ((by decide : ∀ t : Fin 5, t + 2 ≠ t) k)
    have h12 : c (g (k + 1)).1 ≠ c (g (k + 2)).1 := by
      have ha := hcycle (k + 1)
      have hadd : (k + 1) + 1 = k + 2 := (by decide : ∀ t : Fin 5, (t + 1) + 1 = t + 2) k
      rw [hadd] at ha
      exact c.valid ha
    have huv_ne : c u ≠ c v := c.valid huv
    by_cases hcase : c (g (k + 1)).1 = c u
    · have hr : r = true := decide_eq_true hcase
      have h1 : idx 1 = k + 1 := by simp [idx, hr]
      have h2 : idx 2 = k + 2 := by simp [idx, hr]
      have h3 : idx 3 = k + 3 := by simp [idx, hr]
      have h4' : idx 4 = k + 4 := by simp [idx, hr]
      have hne2u : c (g (k + 2)).1 ≠ c u := fun h => h12 (hcase.trans h.symm)
      refine ⟨hc0, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [g', h1, hcase]
      · simp only [g', h2, hne2u, ne_eq, not_false_eq_true]
      · simp only [g', h2, hne2, ne_eq, not_false_eq_true]
      · simp only [g', h3, ← h13, hcase]
      · simp only [g', h4', h2, ← h24]
    · have hr : r = false := decide_eq_false hcase
      have h1 : idx 1 = k + 4 := (by decide : ∀ t : Fin 5, t - 1 = t + 4) k ▸ by simp [idx, hr]
      have h2 : idx 2 = k + 3 := (by decide : ∀ t : Fin 5, t - 2 = t + 3) k ▸ by simp [idx, hr]
      have h3 : idx 3 = k + 2 := (by decide : ∀ t : Fin 5, t - 3 = t + 2) k ▸ by simp [idx, hr]
      have h4' : idx 4 = k + 1 := (by decide : ∀ t : Fin 5, t - 4 = t + 1) k ▸ by simp [idx, hr]
      have hc2u : c (g (k + 2)).1 = c u :=
        (by decide : ∀ a b x y : Fin 3, a ≠ b → x ≠ b → y ≠ b → x ≠ y → x ≠ a → y = a)
          (c u) (c v) (c (g (k + 1)).1) (c (g (k + 2)).1) huv_ne hne1 hne2 h12 hcase
      refine ⟨hc0, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [g', h1, ← h24, hc2u]
      · simp only [g', h2, ← h13, hcase, ne_eq, not_false_eq_true]
      · simp only [g', h2, ← h13, hne1, ne_eq, not_false_eq_true]
      · simp only [g', h3, hc2u]
      · simp only [g', h4', h2, ← h13]
  have hv : ¬ G.Adj v (g' 0).1 := fun h => (g' 0).2.2 (Or.inr h)
  have mixed := anchor_mixed G c u v (g' 0).1 hdu hg'_colors.1 cut (hpair _ _ hv) (room (c v))
  by_cases disj : Disjoint (N v) (N (g' 0).1)
  · exact hno (hD V G c u v g' ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi
      hdeg hc13 hind hpair hg'_cycle hg'_inj hg'_filter hg'_rep hg'_low hg'_colors
      hmixed cut room mixed disj)
  · have overlap : ∃ x, x ∈ N v ∩ N (g' 0).1 := by
      by_contra! hempty
      exact disj (Set.disjoint_left.mpr fun x hx hy => hempty x ⟨hx, hy⟩)
    exact hno (hO V G c u v g' ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi
      hdeg hc13 hind hpair hg'_cycle hg'_inj hg'_filter hg'_rep hg'_low hg'_colors
      hmixed cut room mixed overlap)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
