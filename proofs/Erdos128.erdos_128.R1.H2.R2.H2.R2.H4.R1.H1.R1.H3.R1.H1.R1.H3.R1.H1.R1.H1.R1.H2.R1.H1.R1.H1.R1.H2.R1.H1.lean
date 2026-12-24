import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-! Expand the edge sum for a core with two independent sets. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro V _ G _ n E F cut S B P hSB hSP hBP hB hP a b ha0 ha1 hb0 hb1 hmass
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

  let s := S.toFinset
  let t := B.toFinset
  let p := P.toFinset
  let w : V → ℚ := fun x =>
    (if x ∈ s then 1 else 0) + (if x ∈ t then a else 0) + (if x ∈ p then b else 0)
  have hbox (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases hs : x ∈ S
    · have ht : x ∉ B := fun ht => Set.disjoint_left.mp hSB hs ht
      have hp : x ∉ P := fun hp => Set.disjoint_left.mp hSP hs hp
      simp [w, s, t, p, hs, ht, hp]
    · by_cases ht : x ∈ B
      · have hp : x ∉ P := fun hp => Set.disjoint_left.mp hBP ht hp
        simp [w, s, t, p, hs, ht, hp, ha0, ha1]
      · by_cases hp : x ∈ P <;> simp [w, s, t, p, hs, ht, hp, hb0, hb1]
  have mass (Q : Finset V) (r : ℚ) :
      (∑ x : V, if x ∈ Q then r else 0) = r * Q.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hw : (∑ x, w x) = S.ncard+a*B.ncard+b*P.ncard := by
    simp only [w, Finset.sum_add_distrib, mass, one_mul, s, t, p,
      ← Set.ncard_eq_toFinset_card']
  have hf : ((n/2 : ℕ) : ℚ) ≤ (n : ℚ)/2 := by
    have h : 2*(n/2) ≤ n := by omega
    have hq : (2 : ℚ)*((n/2 : ℕ) : ℚ) ≤ n := by exact_mod_cast h
    linarith only [hq]
  have h := cut w hbox (hw ▸ hf.trans hmass)
  have hss := two_mul_induce_edgeSet_ncard G s
  have hssq : ((∑ x ∈ s, #(s.filter (G.Adj x)) : ℕ) : ℚ) = 2*(E S : ℚ) := by
    have hs : (s : Set V) = S := Set.coe_toFinset S
    rw [hs] at hss
    exact_mod_cast hss.symm
  have htt := cross_zero G t (by simpa [t] using hB)
  have hpp := cross_zero G p (by simpa [p] using hP)
  have hF (X Y : Set V) :
      F X Y = ∑ x ∈ X.toFinset, #(Y.toFinset.filter (G.Adj x)) := by
    unfold F
    refine Finset.sum_congr ?_ ?_
    · ext x
      simp only [Set.mem_toFinset]
    · intro x _
      rfl
  have hcost : (∑ x, ∑ y, if G.Adj x y then w x*w y else 0) =
      2*(E S+a*F S B+b*F S P+a*b*F B P) := by
    dsimp only [w]
    simp_rw [add_mul, mul_add, ite_add_zero, Finset.sum_add_distrib, weight_term]
    rw [cross_comm G t s, cross_comm G p s, cross_comm G p t, hssq, htt, hpp]
    rw [hF S B, hF S P, hF B P]
    dsimp only [s, t, p]
    simp only [Nat.cast_zero]
    ring
  rw [hcost] at h
  nlinarith only [h]
