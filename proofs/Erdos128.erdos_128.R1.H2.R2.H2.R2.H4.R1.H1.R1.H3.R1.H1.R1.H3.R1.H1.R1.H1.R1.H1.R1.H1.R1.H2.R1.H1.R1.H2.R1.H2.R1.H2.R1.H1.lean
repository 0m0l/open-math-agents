import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Put full weight on one of the other colors and fill the remaining mass from the second. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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

  intro V _ G _ c i j k n C D hij hik hjk hind cut
  classical
  let F (r : Fin 3) := (C r).toFinite.toFinset
  let T := F i
  let A := F j
  let B := F k
  have hF (r : Fin 3) : (F r : Set V) = C r := Set.Finite.coe_toFinset _
  have hcard (r : Fin 3) : (F r).card = (C r).ncard := by
    rw [← Set.ncard_coe_finset, hF]
  have hm (z : V) (r : Fin 3) : z ∈ F r ↔ c z = r := by
    change z ∈ (F r : Set V) ↔ _
    rw [hF]
    rfl
  have hd {r s : Fin 3} (h : r ≠ s) : Disjoint (F r) (F s) :=
    Finset.disjoint_left.mpr fun z hr hs => h (((hm z r).mp hr).symm.trans ((hm z s).mp hs))
  have hi (r : Fin 3) : G.IsIndepSet (F r : Set V) := by
    rw [hF]
    exact fun _ ha _ hb _ hab => c.valid hab (ha.trans hb.symm)
  have covers : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ r, r = i ∨ r = j ∨ r = k := by
    decide
  have cover : (T ∪ A) ∪ B = univ := by
    ext z
    simpa only [Finset.mem_union, Finset.mem_univ, iff_true, T, A, B, hm, or_assoc] using
      covers i j k hij hik hjk (c z)
  have sizes : T.card + A.card + B.card = n := by
    rw [← Finset.card_union_of_disjoint (show Disjoint T A from hd hij),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd hik, hd hjk⟩),
      cover, Finset.card_univ]
  have small (r : Fin 3) : (8:ℚ) * (F r).card < 3*n := by
    have h := hind (F r) (hi r)
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h
  have sq : (T.card:ℚ) + A.card + B.card = n := by exact_mod_cast sizes
  have ha : (A.card:ℚ) < (n:ℚ)/2 := by
    have h : (0:ℚ) ≤ n := by positivity
    linarith only [small j, h]
  have ht : (T.card:ℚ) < (n:ℚ)/2 := by
    have h : (0:ℚ) ≤ n := by positivity
    linarith only [small i, h]
  have hb : (0:ℚ) < B.card := by linarith only [ha, ht, sq]
  let s : ℚ := ((n:ℚ)/2-A.card)/B.card
  have hs : 0 < s ∧ s ≤ 1 :=
    ⟨div_pos (sub_pos.mpr ha) hb, (div_le_one hb).mpr (by linarith only [sq, ht])⟩
  let w : V → ℚ := fun z => (if z ∈ A then 1 else 0) + (if z ∈ B then s else 0)
  have box (z : V) : 0 ≤ w z ∧ w z ≤ 1 := by
    dsimp [w]
    by_cases hz : z ∈ A
    · have hn : z ∉ B := fun h => Finset.disjoint_left.mp (hd hjk) hz h
      simp [hz, hn]
    · by_cases hn : z ∈ B <;> simp [hz, hn, hs.1.le, hs.2]
  have mass : (∑ z, w z) = (n:ℚ)/2 := by
    have coverMass : (B.card:ℚ) * s = (n:ℚ)/2-A.card := by
      dsimp only [s]
      exact mul_div_cancel₀ _ hb.ne'
    simp [w, Finset.sum_add_distrib, coverMass]
  have floor : ((n/2:ℕ):ℚ) ≤ (n:ℚ)/2 := by
    have hn : (2:ℚ)*((n/2:ℕ):ℚ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    linarith only [hn]
  let L := ∑ z ∈ A, #(B.filter (G.Adj z))
  have hc := cut w box (mass ▸ floor)
  rw [weighted_pair G A B 1 s, cross_zero G A (hi j), cross_zero G B (hi k)] at hc
  have hcross : (n:ℚ)^2 / 50 * ((B.card:ℚ)/((n:ℚ)/2-A.card)) < L := by
    have hs' : 0 < (n:ℚ)/2-A.card := sub_pos.mpr ha
    rw [mul_comm, div_mul_eq_mul_div, div_lt_iff₀ hs']
    change (n:ℚ)^2 < 25*(0*1^2+2*(L:ℚ)*1*s+0*s^2) at hc
    have h := mul_lt_mul_of_pos_right hc hb
    have hsB : s * (B.card:ℚ) = (n:ℚ)/2-A.card := div_mul_cancel₀ _ hb.ne'
    have hr : 25*(0*1^2+2*(L:ℚ)*1*s+0*s^2)*(B.card:ℚ) =
        50*(L:ℚ)*((n:ℚ)/2-A.card) := by
      calc
        _ = 50*(L:ℚ)*(s*(B.card:ℚ)) := by ring
        _ = _ := by rw [hsB]
    rw [hr] at h
    linarith only [h]
  have part := partition_edges G T A B (hd hij) (hd hik) (hd hjk) (hi i) (hi j) (hi k) cover
  have degreeN : (∑ z ∈ T, (G.neighborSet z).ncard) =
      (∑ z ∈ T, #(A.filter (G.Adj z))) + (∑ z ∈ T, #(B.filter (G.Adj z))) := by
    have h : (∑ z ∈ T, (G.neighborSet z).ncard) = ∑ z ∈ T, #(univ.filter (G.Adj z)) :=
      Finset.sum_congr rfl fun z _ => ncard_neighborSet_eq_card_filter G z
    rw [h, ← cover, cross_union_right G _ _ _ (Finset.disjoint_union_left.mpr ⟨hd hik, hd hjk⟩),
      cross_union_right G _ _ _ (hd hij), cross_zero G T (hi i), zero_add]
  have hdegree : D = ((∑ z ∈ T, (G.neighborSet z).ncard : ℕ):ℚ) := by
    dsimp only [D, T, F]
    rw [Nat.cast_sum]
  have hL : (L:ℚ) = (G.edgeSet.ncard:ℚ)-D := by
    rw [hdegree]
    have h : (∑ z ∈ T, (G.neighborSet z).ncard) + L = G.edgeSet.ncard := by
      rw [degreeN, part]
    have hh : ((∑ z ∈ T, (G.neighborSet z).ncard : ℕ):ℚ)+(L:ℚ) = G.edgeSet.ncard := by
      exact_mod_cast h
    linarith only [hh]
  rw [← hcard j, ← hcard k]
  exact hcross.trans_eq hL
