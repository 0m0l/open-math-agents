import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Evaluate a two-block weight with one independent block. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  intro V _ G _ B D s t k L f hi hd hs0 hs1 ht0 ht1 hm cut
  classical
  have hB : G.IsIndepSet (B.toFinset : Set V) := by simpa only [Set.coe_toFinset] using hi
  have hDB : Disjoint D.toFinset B.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hd.symm
  let w (x : V) := (if x∈D.toFinset then s else 0)+(if x∈B.toFinset then t else 0)
  have hbox (x : V) : 0≤w x ∧ w x≤1 := by
    dsimp only [w]
    by_cases hx : x∈D.toFinset
    · have hn : x∉B.toFinset := fun hy => Finset.disjoint_left.mp hDB hx hy
      simpa [hx,hn] using And.intro hs0 hs1
    · by_cases hy : x∈B.toFinset
      · simpa [hx,hy] using And.intro ht0 ht1
      · simp [hx,hy]
  have hmass : (∑ x,w x)=s*D.ncard+t*B.ncard := by
    dsimp only [w]
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card']
    ring
  have hfloor : ((Fintype.card V/2 : ℕ):ℚ)≤k/2 := by
    have hn : 2*(Fintype.card V/2)≤Fintype.card V := by omega
    have hn' : (2:ℚ)*((Fintype.card V/2:ℕ):ℚ)≤k := by
      dsimp only [k]
      exact_mod_cast hn
    linarith only [hn']
  have h := cut w hbox (hfloor.trans (hmass ▸ hm))
  rw [weighted_pair G D.toFinset B.toFinset s t, cross_zero G B.toFinset hB] at h
  have hedge := (two_mul_induce_edgeSet_ncard G D.toFinset).symm
  rw [Set.coe_toFinset] at hedge
  have hedgeq : ((∑ x∈D.toFinset,#(D.toFinset.filter (G.Adj x)) : ℕ):ℚ)=2*L := by
    dsimp only [L]
    exact_mod_cast hedge
  rw [hedgeq] at h
  change k^2<25*(2*L*s^2+2*f*s*t+((0:ℕ):ℚ)*t^2) at h
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  linear_combination h
