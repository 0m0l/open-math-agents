import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! Summing the cuts on the three color pairs gives a lower bound on the edge count. -/
open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro V _ G _ c n a sizes cut i
  classical
  have cross_comm {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    ∑ x ∈ A, #(B.filter (G.Adj x)) = ∑ x ∈ B, #(A.filter (G.Adj x)) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]

  have cross_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (hA : G.IsIndepSet (A : Set V)) :
    ∑ x ∈ A, #(A.filter (G.Adj x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun y hy hxy => hA hx hy hxy.ne hxy

  have weight_term {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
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

  have weighted_pair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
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

  have mixed_floor {V : Type} [Fintype V] [DecidableEq V]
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

  have arithmetic_floor (n a b c x y z e : ℚ)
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

  have cross_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint A B) :
    ∑ x ∈ A ∪ B, #(C.filter (G.Adj x)) =
      ∑ x ∈ A, #(C.filter (G.Adj x)) + ∑ x ∈ B, #(C.filter (G.Adj x)) :=
    Finset.sum_union h

  have cross_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint B C) :
    ∑ x ∈ A, #((B ∪ C).filter (G.Adj x)) =
      ∑ x ∈ A, #(B.filter (G.Adj x)) + ∑ x ∈ A, #(C.filter (G.Adj x)) := by
    rw [cross_comm G A, cross_union_left G B C A h, cross_comm G B A, cross_comm G C A]

  have partition_edges {V : Type} [Fintype V] [DecidableEq V]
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
    have h := sizes r
    change (Fintype.card V : ℚ) < 4 * (({x | c x = r} : Set V).ncard : ℚ) ∧
      8 * (({x | c x = r} : Set V).ncard : ℚ) < 3 * (Fintype.card V : ℚ) at h
    rw [hcard] at h
    exact h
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
  have ha : (0 : ℚ) < (F i).card := by linarith [(mass i).1]
  have bound := arithmetic_floor (Fintype.card V) (F i).card (F j).card (F k).card
    ((∑ x ∈ F i, #((F j).filter (G.Adj x)) : ℕ) : ℚ)
    ((∑ x ∈ F i, #((F k).filter (G.Adj x)) : ℕ) : ℚ)
    ((∑ x ∈ F j, #((F k).filter (G.Adj x)) : ℕ) : ℚ) G.edgeSet.ncard
    ha (by linarith [(mass j).2]) (by linarith [(mass k).2]) hsum hE hx hy hz (pair hjk)
  change 3 * (Fintype.card V : ℚ)^2 * (({x | c x = i} : Set V).ncard : ℚ) +
    (Fintype.card V : ℚ)^3 < 50 * (G.edgeSet.ncard : ℚ) * (({x | c x = i} : Set V).ncard : ℚ)
  rw [hcard]
  exact bound
