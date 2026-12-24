import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

open scoped Classical
open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-!
Split by the color at positions 1 and 3. In each branch record the stronger
color-class bound and the fractional cut that extends the high-neighborhood
union with the third color. The common neighborhood contributes no internal
edges to the union.
-/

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

private lemma color_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 3))
    (cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (hc : ∀ i, Fintype.card V < 4 * ({x | c x = i} : Set V).ncard)
    (hind : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V)
    (hhi : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (i : Fin 3) : 4 * Fintype.card V < 13 * ({x | c x = i} : Set V).ncard := by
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
  have h8e : (8 : ℚ) * G.edgeSet.ncard ≤ (Fintype.card V : ℚ) ^ 2 := by exact_mod_cast hhi
  have h13q : 4 * (Fintype.card V : ℚ) ^ 3 < 13 * (Fintype.card V : ℚ) ^ 2 * (F i).card := by
    nlinarith [mul_le_mul_of_nonneg_right h8e ha.le]
  have h13 : 4 * (Fintype.card V : ℚ) < 13 * ((F i).card : ℚ) := by
    have hn2 : (0 : ℚ) < (Fintype.card V : ℚ) ^ 2 := by positivity
    nlinarith
  rw [hcard]
  exact_mod_cast h13

private lemma isolated_union_cut {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U I S : Set V)
    (cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (hUS : Disjoint U S) (hS : G.IsIndepSet S)
    (hsmall : 2 * U.ncard < Fintype.card V) (hlarge : Fintype.card V < 2 * (U ∪ S).ncard)
    (hiso : ∀ x ∈ I, ∀ y ∈ U, ¬ G.Adj x y) :
    (Fintype.card V : ℚ) ^ 2 * S.ncard <
      50 * (((G.induce (U \ I)).edgeSet.ncard : ℚ) * S.ncard +
        ((Fintype.card V : ℚ) / 2 - U.ncard) *
          ∑ x ∈ (Set.toFinite U).toFinset, #((Set.toFinite S).toFinset.filter (G.Adj x))) := by
  classical
  have hdisj : Disjoint U.toFinset S.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hUS
  have hsmallQ : (2 : ℚ) * U.ncard < Fintype.card V := by exact_mod_cast hsmall
  rw [Set.ncard_union_eq hUS] at hlarge
  have hlargeQ : (Fintype.card V : ℚ) < 2 * ((U.ncard : ℚ) + S.ncard) := by exact_mod_cast hlarge
  have h := mixed_floor G cut U.toFinset S.toFinset hdisj
    (by simpa only [Set.coe_toFinset] using hS)
    (by rw [← Set.ncard_eq_toFinset_card']; linarith)
    (by rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']; linarith)
  have filter_eq (x : V) (hx : x ∈ U.toFinset) :
      U.toFinset.filter (G.Adj x) = (U \ I).toFinset.filter (G.Adj x) := by
    ext y
    simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_sdiff]
    exact ⟨fun ⟨hy, hxy⟩ =>
      ⟨⟨hy, fun hi => hiso y hi x (Set.mem_toFinset.mp hx) hxy.symm⟩, hxy⟩,
      fun ⟨⟨hy, _⟩, hxy⟩ => ⟨hy, hxy⟩⟩
  have diag : (∑ x ∈ U.toFinset, #(U.toFinset.filter (G.Adj x))) =
      2 * (G.induce (U \ I)).edgeSet.ncard := by
    have hd := two_mul_induce_edgeSet_ncard G (U \ I).toFinset
    rw [Set.coe_toFinset] at hd
    rw [hd]
    calc
        _ = ∑ x ∈ U.toFinset, #((U \ I).toFinset.filter (G.Adj x)) :=
          Finset.sum_congr rfl fun x hx => congrArg Finset.card (filter_eq x hx)
        _ = _ := by
          symm
          apply Finset.sum_subset
          · intro x hx
            exact Set.mem_toFinset.mpr (Set.mem_toFinset.mp hx).1
          · intro x hx hnot
            have hi : x ∈ I := by
              by_contra hn
              exact hnot (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hx, hn⟩)
            apply Finset.card_eq_zero.mpr
            apply Finset.filter_eq_empty_iff.mpr
            intro y hy
            exact hiso x hi y (Set.mem_toFinset.mp hy).1
  rw [diag, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card'] at h
  push_cast at h
  rw [(Set.toFinite U).toFinset_eq_toFinset, (Set.toFinite S).toFinset_eq_toFinset]
  push_cast
  nlinarith only [h]


def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let a j := (g j).1; let b := c ∘ a
  let U := N (a 0) ∪ N (a 2)
  let I := N (a 0) ∩ N (a 2); let S := {x | c x = b 0}
  let F (T : Set V) := (Set.toFinite T).toFinset
  G.CliqueFree 3 → 36 ≤ n → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13*n →
  n^2 < 50*E R → 200*E R < 9*n^2 → 2*n^2 < 125*E (N u ∪ N v) →
  (∀ x, 10*d x < 3*n) →
  (∀ i, 4*n < 13 * ({x | c x = i} : Set V).ncard) →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3*n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ j, G.Adj (a j) (a (j + 1))) → Function.Injective g →
  (∀ x, (univ.filter fun j => G.Adj x (a j)).card ≤ 2) →
  (∀ (x : R) j, G.Adj (a (j - 1)) x.1 → G.Adj (a (j + 1)) x.1 → d x.1 ≤ d (a j)) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n / 2) : ℚ) ≤ ∑ x, w x →
    (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
    ∀ T, Disjoint S T → G.IsIndepSet T →
    S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
    (n^2 / 50 + 1) * T.ncard ≤ T.ncard*E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
  (∀ j, n < 4*d (a j) ↔ j = 0 ∨ j = 2) →
  2 * U.ncard < n →
  (∀ x ∈ U, 4*d x < n) → (∀ x ∈ I, ∀ y ∈ U, ¬ G.Adj x y) →
  b 0 = b 2 → b 0 ≠ c u → b 0 ≠ c v →
  (n : ℚ)^2 * S.ncard < 50 * ((E (U \ I) : ℚ) * S.ncard +
    ((n : ℚ)/2 - U.ncard) * ∑ x ∈ F U, #((F S).filter (G.Adj x))) →
  b 1 = c u ∧ b 3 = c u ∧ b 4 = c v → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let a j := (g j).1; let b := c ∘ a
  let U := N (a 0) ∪ N (a 2)
  let I := N (a 0) ∩ N (a 2); let S := {x | c x = b 0}
  let F (T : Set V) := (Set.toFinite T).toFinset
  G.CliqueFree 3 → 36 ≤ n → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13*n →
  n^2 < 50*E R → 200*E R < 9*n^2 → 2*n^2 < 125*E (N u ∪ N v) →
  (∀ x, 10*d x < 3*n) →
  (∀ i, 4*n < 13 * ({x | c x = i} : Set V).ncard) →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3*n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ j, G.Adj (a j) (a (j + 1))) → Function.Injective g →
  (∀ x, (univ.filter fun j => G.Adj x (a j)).card ≤ 2) →
  (∀ (x : R) j, G.Adj (a (j - 1)) x.1 → G.Adj (a (j + 1)) x.1 → d x.1 ≤ d (a j)) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n / 2) : ℚ) ≤ ∑ x, w x →
    (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
    ∀ T, Disjoint S T → G.IsIndepSet T →
    S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
    (n^2 / 50 + 1) * T.ncard ≤ T.ncard*E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
  (∀ j, n < 4*d (a j) ↔ j = 0 ∨ j = 2) →
  2 * U.ncard < n →
  (∀ x ∈ U, 4*d x < n) → (∀ x ∈ I, ∀ y ∈ U, ¬ G.Adj x y) →
  b 0 = b 2 → b 0 ≠ c u → b 0 ≠ c v →
  (n : ℚ)^2 * S.ncard < 50 * ((E (U \ I) : ℚ) * S.ncard +
    ((n : ℚ)/2 - U.ncard) * ∑ x ∈ F U, #((F S).filter (G.Adj x))) →
  b 1 = c v ∧ b 3 = c v ∧ b 4 = c u → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  intro hu hv V _ G _ c u v g n e N d E R q a b U I
    ht hn huv hdu h41 helo hehi h4 hmax hsum hR hRhi hElo hEhi hEuv hd hc hInd
    hPair hCycle hInj hFilter hReplace hCut hMix hHigh hU hUC hLow hIso h02 h31 hAvoid hUI hthird
  let S : Set V := {x | c x = b 0}
  have hUS : Disjoint U S := Set.disjoint_left.mpr (fun x hx hs => hAvoid x hx hs)
  have hS : G.IsIndepSet S := fun x hx y hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have hcutU := isolated_union_cut G U I S hCut hUS hS hU hUC hIso
  have hfloor : ∀ i, 4 * n < 13 * ({x | c x = i} : Set V).ncard :=
    fun i => color_floor G c hCut hc hInd hehi i
  have h01 : b 0 ≠ b 1 := c.valid (hCycle 0)
  have h34 : b 3 ≠ b 4 := c.valid (hCycle 3)
  have h40 : b 4 ≠ b 0 := c.valid (hCycle 4)
  have palette : (b 1 = c u ∧ b 4 = c v) ∨ (b 1 = c v ∧ b 4 = c u) :=
    (by decide : ∀ s u v p q r : Fin 3, s ≠ u → s ≠ v → u ≠ v →
      s ≠ p → r ≠ q → q ≠ s → r = p →
      (p = u ∧ q = v) ∨ (p = v ∧ q = u))
      _ _ _ _ _ _ hthird.1 hthird.2 (c.valid huv) h01 h34 h40 h31
  rcases palette with ⟨h1, h4'⟩ | ⟨h1, h4'⟩
  · exact hu V G c u v g ht hn huv hdu h41 helo hehi h4 hmax hsum hR hRhi
      hElo hEhi hEuv hd hfloor hInd hPair hCycle hInj hFilter hReplace hCut hMix hHigh
      hU hLow hIso h02 hthird.1 hthird.2 hcutU ⟨h1, h31.trans h1, h4'⟩
  · exact hv V G c u v g ht hn huv hdu h41 helo hehi h4 hmax hsum hR hRhi
      hElo hEhi hEuv hd hfloor hInd hPair hCycle hInj hFilter hReplace hCut hMix hHigh
      hU hLow hIso h02 hthird.1 hthird.2 hcutU ⟨h1, h31.trans h1, h4'⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
