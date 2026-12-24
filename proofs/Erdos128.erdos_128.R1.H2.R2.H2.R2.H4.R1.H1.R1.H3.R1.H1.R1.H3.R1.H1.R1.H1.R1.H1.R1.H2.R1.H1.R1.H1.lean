import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 states the same proposition as OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1,
-- solved in proofs/Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean (LTS 2e2d03c). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e2d03cfe087b694c98c3f586a9df276026725e3/proofs/Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)

/-! Derive the edge-count form of the weighted cut with an independent padding set. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro V _ G _ n E cut S T hdis hT hS hST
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
  have hS' : (S.toFinset.card : ℚ) < (n : ℚ)/2 := by
    rw [← Set.ncard_eq_toFinset_card']
    have h : (2 : ℚ)*S.ncard < n := by exact_mod_cast hS
    linarith
  have hST' : (n : ℚ)/2 ≤ (S.toFinset.card : ℚ)+T.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
    have h : (n : ℚ) ≤ 2*((S.ncard : ℚ)+T.ncard) := by exact_mod_cast hST
    linarith
  have hd : Disjoint S.toFinset T.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hdis
  have hT' : G.IsIndepSet (T.toFinset : Set V) := by simpa only [Set.coe_toFinset] using hT
  have hm := mixed_floor G cut S.toFinset T.toFinset hd hT' hS' hST'
  have hSS := two_mul_induce_edgeSet_ncard G S.toFinset
  rw [Set.coe_toFinset] at hSS
  have hU := two_mul_induce_edgeSet_ncard G (S ∪ T).toFinset
  rw [Set.coe_toFinset, Set.toFinset_union, cross_union_left G _ _ _ hd,
    cross_union_right G S.toFinset S.toFinset T.toFinset hd,
    cross_union_right G T.toFinset S.toFinset T.toFinset hd,
    cross_comm G T.toFinset S.toFinset, cross_zero G T.toFinset hT'] at hU
  have hcross : E (S ∪ T) = E S + ∑ x ∈ S.toFinset, #(T.toFinset.filter (G.Adj x)) := by
    change 2*E S = _ at hSS
    change 2*E (S ∪ T) = _ at hU
    omega
  have hSSq : ((∑ x ∈ S.toFinset, #(S.toFinset.filter (G.Adj x)) : ℕ) : ℚ) = 2*(E S : ℚ) := by
    exact_mod_cast hSS.symm
  have hcrossq : ((∑ x ∈ S.toFinset, #(T.toFinset.filter (G.Adj x)) : ℕ) : ℚ) =
      (E (S ∪ T) : ℚ) - E S := by
    have h : (E (S ∪ T) : ℚ) = (E S : ℚ) +
        ((∑ x ∈ S.toFinset, #(T.toFinset.filter (G.Adj x)) : ℕ) : ℚ) := by exact_mod_cast hcross
    linarith
  rw [hSSq, hcrossq, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card'] at hm
  nlinarith only [hm]
