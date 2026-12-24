import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-! Pad a set to half size with a uniform weight on a disjoint independent set. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro V _ G _ S T n hcut hdisj hT hTpos hS hST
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
      (hsmall : (A.card : ℚ) ≤ (Fintype.card V : ℚ) / 2)
      (hBpos : (0 : ℚ) < B.card)
      (hlarge : (Fintype.card V : ℚ) / 2 ≤ (A.card : ℚ) + B.card) :
      (Fintype.card V : ℚ) ^ 2 * B.card <
        25 * ((∑ x ∈ A, #(A.filter (G.Adj x)) : ℕ) : ℚ) * B.card +
        50 * ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * ((Fintype.card V : ℚ) / 2 - A.card) := by
    let t : ℚ := ((Fintype.card V : ℚ) / 2 - A.card) / B.card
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
  have hd : Disjoint S.toFinset T.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hdisj
  have hi : G.IsIndepSet (T.toFinset : Set V) := by
    simpa only [Set.coe_toFinset] using hT
  have hSq : (2 : ℚ)*S.ncard ≤ n := by exact_mod_cast hS
  have hSTq : (n : ℚ) ≤ 2*((S.ncard : ℚ)+T.ncard) := by exact_mod_cast hST
  have hTq : (0 : ℚ) < T.ncard := by exact_mod_cast hTpos
  have hm := mixed_floor G hcut S.toFinset T.toFinset hd hi
    (by rw [← Set.ncard_eq_toFinset_card']; linarith only [hSq])
    (by rwa [← Set.ncard_eq_toFinset_card'])
    (by rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']; linarith only [hSTq])
  have hedge := two_mul_induce_edgeSet_ncard G S.toFinset
  rw [Set.coe_toFinset] at hedge
  have hedgeq : (↑(∑ x ∈ S.toFinset, #(S.toFinset.filter (G.Adj x))) : ℚ) =
      2*((G.induce S).edgeSet.ncard : ℚ) := by
    exact_mod_cast hedge.symm
  rw [hedgeq] at hm
  simp only [← Set.ncard_eq_toFinset_card'] at hm
  dsimp only [n]
  push_cast at hm ⊢
  linarith only [hm]
