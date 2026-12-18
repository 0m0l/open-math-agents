import OMAReductions.R_oeis_a066023_R1_H2_R1_H1_R1
import Mathlib

open scoped BigOperators

namespace OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def witness (n u v : ℤ) (i : Fin 7) : ℤ :=
  ![v,v-u,v+(n-1)*u,(n^2-n+1)*u-v,(n^3-n^2+n-1)*u+v,n^2*v-(n-1)*u,n*v-u] i

private def scaled (n m : ℤ) (i : Fin 7) : ℤ :=
  ![m+1,m-n,m+n^2,n^3-m,n^4+m,n^2*m+1,n*m-1] i

private theorem scaled_eq {n m g u v : ℤ} (hN : n+1=g*u) (hM : m+1=g*v) (i : Fin 7) :
    g*witness n u v i=scaled n m i := by
  fin_cases i <;> norm_num [witness,scaled]
  · linear_combination -hM
  · linear_combination -hM+hN
  · linear_combination -hM-(n-1)*hN
  · linear_combination hM-(n^2-n+1)*hN
  · linear_combination -hM-(n^3-n^2+n-1)*hN
  · linear_combination -(n^2)*hM+(n-1)*hN
  · linear_combination -n*hM+hN

private theorem phi_lo {n : ℤ} (hn : 28 ≤ n) : n^6-n^5<cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem phi_pos {n : ℤ} (hn : 28 ≤ n) : 0<cyclo n := by
  nlinarith only [phi_lo hn,mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ n^5 by positivity)]

private theorem cofactor_lt {C f p b : ℤ} (hf : 0<f) (hEq : p=f*C) (h : p < b*f) : C < b := by
  apply lt_of_mul_lt_mul_right _ hf.le
  nlinarith only [hEq,h]

private theorem lt_cofactor {C f p b : ℤ} (hf : 0<f) (hEq : p=f*C) (h : b*f < p) : b < C := by
  apply lt_of_mul_lt_mul_right _ hf.le
  nlinarith only [hEq,h]

private theorem multiple_in_open_interval {d r : ℤ} (hd : 0<d) (hLow : -d < r) (hHigh : r < d)
    (hDiv : d ∣ r) : r=0 := by
  obtain ⟨k,hk⟩ := hDiv
  by_cases h : k=0
  · simp [hk,h]
  · rcases lt_or_gt_of_ne h with hneg|hpos
    · have hLe := mul_le_mul_of_nonneg_left (show k ≤  -1 by omega) hd.le
      nlinarith only [hLe,hk,hLow]
    · have hLe := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hd.le
      nlinarith only [hLe,hk,hHigh]

private theorem no_value_at_jump {P : ℤ→ℤ} {base L t target : ℤ}
    (hMon : MonotoneOn P (Set.Ici base)) (hL : base ≤ L) (ht : base ≤ t)
    (hLo : P L < target) (hHi : target < P (L+1)) : P t≠target := by
  intro hEq
  by_cases hOrd : t ≤ L
  · exact (not_lt_of_ge (hEq ▸ hMon ht hL hOrd)) hLo
  · have hOrd' : L+1 ≤ t := by omega
    have hLe : base ≤ L+1 := by omega
    exact (not_lt_of_ge (hEq ▸ hMon hLe ht hOrd')) hHi

private theorem residue_five {n m X C : ℤ} (hEq : X*(n^2*m+1)=cyclo n*C) :
    n^2 ∣ X-C*(1-n) := by
  refine ⟨C*(n^4-n^3+n^2-n+1)-X*m, ?_⟩
  unfold cyclo at hEq
  linear_combination hEq

private theorem residue_46 {n m C : ℤ} (hEq : (n^4+m)*(n*m-1)=cyclo n*C) :
    n ∣ (n-1)*C-m := by
  refine ⟨C*(n^5-n^4+n^3-n^2+n)-n^4*m+n^3-m^2,?_⟩
  unfold cyclo at hEq
  linear_combination hEq

private theorem affine_product_monotone {A B C D base : ℤ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ A*base+B) (hD : 0 ≤ C*base+D) :
    MonotoneOn (fun t : ℤ => (A*t+B)*(C*t+D)) (Set.Ici base) := by
  intro s hs t ht hst
  have h1 := mul_le_mul_of_nonneg_left (hs : base  ≤  s) hC
  have h2 := mul_le_mul_of_nonneg_left (ht : base  ≤  t) hA
  have h3 := mul_le_mul_of_nonneg_left hst hA
  have h4 := mul_le_mul_of_nonneg_left hst hC
  apply mul_le_mul
  · linarith only [h3]
  · linarith only [h4]
  · linarith only [h1,hD]
  · linarith only [h2,hB]

private theorem quadratic_monotone {A B C base : ℤ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hBase : 0 ≤ base) :
    MonotoneOn (fun t : ℤ => A*t^2+B*t+C) (Set.Ici base) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hBase.trans (hx : base  ≤  x)
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxy 2) hA
  have h2 := mul_le_mul_of_nonneg_left hxy hB
  linarith only [h1,h2]

private theorem quadratic_at_four_thirds {n m A B C : ℤ}
    (hm0 : 0 ≤ m) (hm : 3*m ≤ 4*n^2) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    9*(A*m^2+B*m+C) ≤ 16*A*n^4+12*B*n^2+9*C := by
  have h1 := pow_le_pow_left₀ (show 0 ≤ 3*m by positivity) hm 2
  have h2 := mul_le_mul_of_nonneg_left h1 hA
  have h3 := mul_le_mul_of_nonneg_left hm hB
  nlinarith only [h2,h3]

private theorem five_modulus_window {n m T : ℤ} (hn : 28 ≤ n) (hm : n < m) (hmTop : 3*m ≤ 4*n^2)
    (hT : n^2 < 3*T) (hTsq : T ≤ n^2+1) (hN : n^2 ∣ m-T) : m=T := by
  have hLow : -(n^2) < m-T := by linarith only [hTsq,hm,hn]
  have hHigh : m-T < n^2 := by linarith only [hmTop,hT]
  exact sub_eq_zero.mp (multiple_in_open_interval (by positivity) hLow hHigh hN)

private theorem affine_product_at_four_thirds {n m A B C D : ℤ}
    (hm : 3*m ≤ 4*n^2) (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 0 ≤ A*m+B) (hy : 0 ≤ C*m+D) :
    9*((A*m+B)*(C*m+D)) ≤ (4*A*n^2+3*B)*(4*C*n^2+3*D) := by
  have h1 : 3*(A*m+B) ≤ 4*A*n^2+3*B := by
    nlinarith only [mul_le_mul_of_nonneg_left hm hA]
  have h2 : 3*(C*m+D) ≤ 4*C*n^2+3*D := by
    nlinarith only [mul_le_mul_of_nonneg_left hm hC]
  have h3 := mul_le_mul h1 h2 (show 0 ≤ 3*(C*m+D) by positivity)
    (show 0 ≤ 4*A*n^2+3*B by linarith only [h1,hx])
  nlinarith only [h3]

private theorem bound_04 {n : ℤ} (hn : 28≤n) :
    (n^4+n^2)*(n^2+1) < 2*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem jump_04_left {n : ℤ} (hn : 28≤n) :
    (n^4+(n^2-n-1))*((n^2-n-1)+1) < cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem jump_04_right {n : ℤ} (hn : 28≤n) :
    cyclo n < (n^4+(n^2-n))*((n^2-n)+1) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_14 {n : ℤ} (hn : 28≤n) :
    (n^4+n^2)*(n^2-n) < cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem lower_24 {n : ℤ} (hn : 28≤n) :
    cyclo n < n^4*n^2 := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_24 {n : ℤ} (hn : 28≤n) :
    (n^4+n^2)*(n^2+n^2) < 3*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem jump_24_left {n : ℤ} (hn : 28≤n) :
    (n^4+(n^2-2*n))*((n^2-2*n)+n^2) < 2*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem jump_24_right {n : ℤ} (hn : 28≤n) :
    2*cyclo n < (n^4+(n^2-2*n+1))*((n^2-2*n+1)+n^2) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_34_top {n : ℤ} (hn : 28≤n) :
    (n^4+n)*(n^3-n) < (n+1)*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_34_bottom {n : ℤ} (hn : 28≤n) :
    (n-1)*cyclo n < (n^4+n^2)*(n^3-n^2) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem jump_34_left {n : ℤ} (hn : 28≤n) :
    n*cyclo n < (n^4+(n^2-1))*(n^3-(n^2-1)) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem jump_34_right {n : ℤ} (hn : 28≤n) :
    (n^4+n^2)*(n^3-n^2) < n*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_26 {n : ℤ} (hn : 28≤n) :
    (n^2+n^2)*(n*n^2-1) < cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_36 {n : ℤ} (hn : 28≤n) :
    (n^3-n^2)*(n*n^2-1) < cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_46_negative {n : ℤ} (hn : 28≤n) :
    n^6+n^5 < n*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_05 {n : ℤ} (hn : 28≤n) :
    (4*n^2+3)*(4*n^4+3) < 18*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem residue_05 {n : ℤ} (hn : 28≤n) :
    ((n^2-n)+1)*(n^2*(n^2-n)+1) < cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_15 {n : ℤ} (hn : 28≤n) :
    (4*n^2-3*n)*(4*n^4+3) < 18*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem residue_15 {n : ℤ} (hn : 28≤n) :
    cyclo n < ((n^2+1)-n)*(n^2*(n^2+1)+1) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_25 {n : ℤ} (hn : 28≤n) :
    (7*n^2)*(4*n^4+3) < 36*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem residue_25_one {n : ℤ} (hn : 28≤n) :
    cyclo n < ((n^2-n+1)+n^2)*(n^2*(n^2-n+1)+1) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem residue_25_two {n : ℤ} (hn : 28≤n) :
    ((n^2-2*n+2)+n^2)*(n^2*(n^2-2*n+2)+1) < 2*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem residue_25_three {n : ℤ} (hn : 28≤n) :
    ((n^2-3*n+3)+n^2)*(n^2*(n^2-3*n+3)+1) < 3*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_35 {n : ℤ} (hn : 28≤n) :
    16*(n^3-n^2)*n^4+12*(n^4-n^3+n^2)*n^2+9*(n^3-n^4) < 9*n^2*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_45 {n : ℤ} (hn : 28≤n) :
    16*n^2*n^4+12*(n^6+1-cyclo n)*n^2+9*n^4 < 18*n*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem jump_45_left {n : ℤ} (hn : 28≤n) :
    (n^4+(n^2-n))*(n^2*(n^2-n)+1)-(n^2-n+n)*cyclo n < 0 := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem jump_45_right {n : ℤ} (hn : 28≤n) :
    0 < (n^4+(n^2-n+1))*(n^2*(n^2-n+1)+1)-(n^2-n+1+n)*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem bound_56 {n : ℤ} (hn : 28≤n) :
    (4*n^4+3)*(4*n^3-3) < 9*(2*n-1)*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem jump_56_left {n : ℤ} (hn : 28≤n) :
    (n^2*(n^2-n)+1)*(n*(n^2-n)-1) < (n-1)*cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem jump_56_right {n : ℤ} (hn : 28≤n) :
    (n-1)*cyclo n < (n^2*(n^2-n+1)+1)*(n*(n^2-n+1)-1) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem five_zero_far {n m C : ℤ} (hn : 28 ≤ n) (hm : n < m) (hC : 0 < C)
    (hEq : (m+1)*(n^2*m+1)=cyclo n*C) : 4*n^2 < 3*m := by
  by_contra! hTop
  have hm0 : 0 < m := by omega
  have hB := affine_product_at_four_thirds (A := 1) (B := 1) (C := n^2) (D := 1)
    hTop (by norm_num) (sq_nonneg n) (by positivity) (by positivity)
  have hLt : (m+1)*(n^2*m+1) < 2*cyclo n := by
    nlinarith only [hB,bound_05 hn]
  have hOne : C=1 := by have := cofactor_lt (phi_pos hn) hEq hLt; omega
  obtain ⟨z,hz⟩ := residue_five hEq
  rw [hOne] at hEq hz
  have hDiv : n^2 ∣ m-(n^2-n) := ⟨z-1,by linear_combination hz⟩
  have hmEq := five_modulus_window hn hm hTop
    (T := n^2-n) (by nlinarith only [mul_pos (show 0 < n by omega) (show 0 < n-2 by omega)])
    (by omega) hDiv
  rw [hmEq,mul_one] at hEq
  exact (ne_of_lt (residue_05 hn)) hEq

private theorem five_one_far {n m C : ℤ} (hn : 28 ≤ n) (hm : n < m) (hC : 0 < C)
    (hEq : (m-n)*(n^2*m+1)=cyclo n*C) : 4*n^2 < 3*m := by
  by_contra! hTop
  have hm0 : 0 < m := by omega
  have hB := affine_product_at_four_thirds (A := 1) (B := -n) (C := n^2) (D := 1)
    hTop (by norm_num) (sq_nonneg n) (by linarith only [hm]) (by positivity)
  have hLt : (m-n)*(n^2*m+1) < 2*cyclo n := by
    nlinarith only [hB,bound_15 hn]
  have hOne : C=1 := by have := cofactor_lt (phi_pos hn) hEq hLt; omega
  obtain ⟨z,hz⟩ := residue_five hEq
  rw [hOne] at hEq hz
  have hDiv : n^2 ∣ m-(n^2+1) := ⟨z-1,by linear_combination hz⟩
  have hmEq := five_modulus_window hn hm hTop (T := n^2+1) (by nlinarith only [sq_nonneg n]) (by omega) hDiv
  rw [hmEq,mul_one] at hEq
  exact (ne_of_gt (residue_15 hn)) hEq

private theorem five_two_far {n m C : ℤ} (hn : 28 ≤ n) (hm : n < m) (hC : 0 < C)
    (hEq : (m+n^2)*(n^2*m+1)=cyclo n*C) : 4*n^2 < 3*m := by
  by_contra! hTop
  have hm0 : 0 < m := by omega
  have hB := affine_product_at_four_thirds (A := 1) (B := n^2) (C := n^2) (D := 1)
    hTop (by norm_num) (sq_nonneg n) (by positivity) (by positivity)
  have hLt : (m+n^2)*(n^2*m+1) < 4*cyclo n := by
    nlinarith only [hB,bound_25 hn]
  have hC4 := cofactor_lt (phi_pos hn) hEq hLt
  have hC3 : C ≤ 3 := by omega
  obtain ⟨z,hz⟩ := residue_five hEq
  have hDiv : n^2 ∣ m-(n^2-C*n+C) := ⟨z-2,by linear_combination hz⟩
  have hL : n^2 < 3*(n^2-C*n+C) := by
    nlinarith only [mul_le_mul_of_nonneg_right hC3 (show 0 ≤ n-1 by omega),
      mul_pos (show 0 < n by omega) (show 0 < n-5 by omega),hn]
  have hH : n^2-C*n+C ≤ n^2+1 := by
    nlinarith only [mul_nonneg hC.le (show 0 ≤ n-1 by omega)]
  rw [five_modulus_window hn hm hTop hL hH hDiv] at hEq
  interval_cases C
  · exact (ne_of_gt (residue_25_one hn)) (by simpa using hEq)
  · exact (ne_of_lt (residue_25_two hn)) (by simpa only [mul_comm (cyclo n) 2] using hEq)
  · exact (ne_of_lt (residue_25_three hn)) (by simpa only [mul_comm (cyclo n) 3] using hEq)

private theorem five_three_far {n m C : ℤ} (hn : 28 ≤ n) (hm : n < m)
    (hEq : (n^3-m)*(n^2*m+1)=cyclo n*C) : 4*n^2 < 3*m := by
  by_contra! hTop
  have hN0 : 0 < n := by omega
  have hM0 : 0 < m := by omega
  let A := n^3-n^2
  let B := n^4-n^3+n^2
  have hA : 0 ≤ A := by dsimp [A]; nlinarith only [mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by omega)]
  have hB : 0 ≤ B := by
    dsimp [B]
    have hF : 0 ≤ n^2-n+1 := by nlinarith only [mul_nonneg hN0.le (show 0 ≤ n-1 by omega)]
    nlinarith only [mul_nonneg hF (sq_nonneg n)]
  have hR : (m-(n-1)*C)*cyclo n=A*m^2+B*m+(n^3-n^4) := by
    dsimp [A,B]
    unfold cyclo at hEq ⊢
    linear_combination (n-1)*hEq
  have hRewrite : A*m^2+B*m+(n^3-n^4) = (m-1)*n^4+n^3+A*m*(m-1) := by
    dsimp [A,B]
    ring
  have hLow : 0 < m-(n-1)*C := by
    apply (mul_pos_iff_of_pos_right (phi_pos hn)).mp
    rw [hR,hRewrite]
    have hM1 : 0 < m-1 := by omega
    positivity
  have hU0 := quadratic_at_four_thirds hM0.le hTop hA hB (C := n^3-n^4)
  have hUpper : m-(n-1)*C < n^2 := by
    apply lt_of_mul_lt_mul_right _ (phi_pos hn).le
    dsimp [A,B] at hU0 hR
    nlinarith only [hR,hU0,bound_35 hn]
  obtain ⟨z,hz⟩ := residue_five hEq
  have hDvd : n^2 ∣ m-(n-1)*C := ⟨n-z,by linear_combination -hz⟩
  have hZero := multiple_in_open_interval (by positivity : 0 < n^2)
    (by linarith only [hLow,show 0 < n^2 by positivity]) hUpper hDvd
  omega

private theorem five_four_far {n m C : ℤ} (hn : 28 ≤ n) (hm : n < m)
    (hEq : (n^4+m)*(n^2*m+1)=cyclo n*C) : 4*n^2 < 3*m := by
  by_contra! hTop
  have hN0 : 0 < n := by omega
  have hM0 : 0 < m := by omega
  let B := n^6+1-cyclo n
  have hB : 0 ≤ B := by
    obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
    unfold B cyclo
    ring_nf
    positivity
  have hR : (C-m)*cyclo n=n^2*m^2+B*m+n^4 := by
    dsimp [B]
    linear_combination -hEq
  have hLow : 0 < C-m := by
    apply (mul_pos_iff_of_pos_right (phi_pos hn)).mp
    rw [hR]
    positivity
  have hU0 := quadratic_at_four_thirds hM0.le hTop (sq_nonneg n) hB (C := n^4)
  have hUpper : C-m < 2*n := by
    apply lt_of_mul_lt_mul_right _ (phi_pos hn).le
    dsimp [B] at hU0
    nlinarith only [hR,hU0,bound_45 hn]
  obtain ⟨z,hz⟩ := residue_five hEq
  have hDvd : n ∣ C-m-n := ⟨n^3+C-n*z-1,by linear_combination -hz⟩
  have hZero := multiple_in_open_interval hN0 (by linarith only [hLow]) (by linarith only [hUpper]) hDvd
  have hCN : C=m+n := by linarith only [hZero]
  have hMon : MonotoneOn (fun t : ℤ => (n^4+t)*(n^2*t+1)-(t+n)*cyclo n) (Set.Ici 0) := by
    convert quadratic_monotone (A := n^2) (B := B) (C := n^4-n*cyclo n)
      (base := 0) (sq_nonneg n) hB (by norm_num) using 1
    funext t
    dsimp [B]
    ring
  have hStart : 0 ≤ n^2-n := by nlinarith only [mul_nonneg hN0.le (show 0 ≤ n-1 by omega)]
  have hFalse := no_value_at_jump hMon hStart hM0.le (jump_45_left hn) (jump_45_right hn)
  apply hFalse
  rw [hEq,hCN]
  ring

private theorem five_six_far {n m C : ℤ} (hn : 28 ≤ n) (hm : n < m) (hC : 0 < C)
    (hEq : (n^2*m+1)*(n*m-1)=cyclo n*C) : 4*n^2 < 3*m := by
  by_contra! hTop
  have hN0 : 0 < n := by omega
  have hM0 : 0 < m := by omega
  have hBase : 0 ≤ n*n-1 := by
    nlinarith only [mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ n+1 by omega)]
  have hPos : 0 ≤ n*m-1 := by nlinarith only [mul_le_mul_of_nonneg_left hm.le hN0.le,hBase]
  have hUB := affine_product_at_four_thirds (A := n^2) (B := 1) (C := n) (D := -1)
    hTop (sq_nonneg n) hN0.le (by positivity) (by linarith only [hPos])
  have hLt : (n^2*m+1)*(n*m-1) < (2*n-1)*cyclo n := by
    nlinarith only [hUB,bound_56 hn]
  have hUpper := cofactor_lt (phi_pos hn) hEq hLt
  have hSwap : (n*m-1)*(n^2*m+1)=cyclo n*C := by rwa [mul_comm]
  obtain ⟨z,hz⟩ := residue_five hSwap
  have hDvd : n ∣ C+1-n := ⟨m+C-n*z-1,by linear_combination -hz⟩
  have hZero := multiple_in_open_interval hN0 (by linarith only [hC]) (by linarith only [hUpper]) hDvd
  have hCn : C=n-1 := by omega
  have hMon : MonotoneOn (fun t : ℤ => (n^2*t+1)*(n*t-1)) (Set.Ici n) := by
    simpa only [sub_eq_add_neg] using affine_product_monotone (A := n^2) (B := 1)
      (C := n) (D := -1) (base := n) (sq_nonneg n) hN0.le (by positivity) (by linarith only [hBase])
  have hStart : n ≤ n^2-n := by
    nlinarith only [mul_nonneg hN0.le (show 0 ≤ n-2 by omega)]
  have hFalse := no_value_at_jump hMon hStart hm.le (jump_56_left hn) (jump_56_right hn)
  apply hFalse
  rw [hEq,hCn,mul_comm]

private theorem four_zero_above_square {n m C : ℤ} (hn : 28 ≤ n) (hm : n < m) (hC : 0 < C)
    (hEq : (n^4+m)*(m+1)=cyclo n*C) : n^2 < m := by
  by_contra! hTop
  have hN0 : 0 < n := by omega
  have hMon : MonotoneOn (fun t : ℤ => (n^4+t)*(t+1)) (Set.Ici 0) := by
    simpa only [one_mul,add_comm] using affine_product_monotone (A := 1) (B := n^4)
      (C := 1) (D := 1) (base := 0) (by norm_num) (by norm_num) (by positivity) (by norm_num)
  have hBound : (n^4+m)*(m+1) < 2*cyclo n :=
    (hMon (by change 0 ≤ m; omega) (by change 0 ≤ n^2; positivity) hTop).trans_lt (bound_04 hn)
  have hOne : C=1 := by have := cofactor_lt (phi_pos hn) hEq hBound; omega
  have hStart : 0 ≤ n^2-n-1 := by
    nlinarith only [mul_nonneg hN0.le (show 0 ≤ n-2 by omega),hn]
  have jump := no_value_at_jump hMon hStart (by omega : 0 ≤ m) (jump_04_left hn)
    (by convert jump_04_right hn using 2 <;> ring)
  exact jump (by simpa [hOne] using hEq)

private theorem four_one_above_square {n m C : ℤ} (hn : 28 ≤ n) (hm : n < m) (hC : 0 < C)
    (hEq : (n^4+m)*(m-n)=cyclo n*C) : n^2 < m := by
  by_contra! hTop
  have hN0 : 0 < n := by omega
  have hMon : MonotoneOn (fun t : ℤ => (n^4+t)*(t-n)) (Set.Ici n) := by
    simpa only [one_mul,add_comm,sub_eq_add_neg] using affine_product_monotone
      (A := 1) (B := n^4) (C := 1) (D := -n) (base := n)
      (by norm_num) (by norm_num) (by positivity) (by simp)
  have hnSq : n ≤ n^2 := by nlinarith only [mul_nonneg hN0.le (show 0 ≤ n-1 by omega)]
  have hBound : (n^4+m)*(m-n) < cyclo n := (hMon hm.le hnSq hTop).trans_lt (bound_14 hn)
  have hLess := cofactor_lt (b := 1) (phi_pos hn) hEq (by simpa using hBound)
  omega

private theorem four_two_above_square {n m C : ℤ} (hn : 28 ≤ n) (hm : n < m)
    (hEq : (n^4+m)*(m+n^2)=cyclo n*C) : n^2 < m := by
  by_contra! hTop
  have hN0 : 0 < n := by omega
  have hM0 : 0 ≤ m := by omega
  have hMon : MonotoneOn (fun t : ℤ => (n^4+t)*(t+n^2)) (Set.Ici 0) := by
    simpa only [one_mul,add_comm] using affine_product_monotone (A := 1) (B := n^4)
      (C := 1) (D := n^2) (base := 0) (by norm_num) (by norm_num) (by positivity) (by positivity)
  have hBound : (n^4+m)*(m+n^2) < 3*cyclo n :=
    (hMon hM0 (by change 0 ≤ n^2; positivity) hTop).trans_lt (bound_24 hn)
  have hLower : cyclo n < (n^4+m)*(m+n^2) :=
    (lower_24 hn).trans_le (by simpa using hMon (by change (0:ℤ) ≤ 0; omega) hM0 hM0)
  have hOne : C=2 := by
    have := cofactor_lt (phi_pos hn) hEq hBound
    have := lt_cofactor (b := 1) (phi_pos hn) hEq (by simpa using hLower)
    omega
  have hStart : 0 ≤ n^2-2*n := by nlinarith only [mul_nonneg hN0.le (show 0 ≤ n-2 by omega)]
  have jump := no_value_at_jump hMon hStart hM0 (jump_24_left hn) (jump_24_right hn)
  exact jump (by simpa only [hOne,mul_comm (cyclo n) 2] using hEq)

private theorem four_three_above_square {n m C : ℤ} (hn : 28 ≤ n) (hm : n < m)
    (hEq : (n^4+m)*(n^3-m)=cyclo n*C) : n^2 < m := by
  by_contra! hTop
  have hN0 : 0 < n := by omega
  have hM0 : 0 ≤ m := by omega
  have hMon : MonotoneOn (fun t : ℤ => -((n^4+t)*(n^3-t))) (Set.Ici 0) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have h43 : 0 ≤ n^4-n^3 := by
      nlinarith only [mul_nonneg (show 0 ≤ n^3 by positivity) (show 0 ≤ n-1 by omega)]
    have hP := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ n^4-n^3+x+y by linarith only [h43,hx0,hy0])
    nlinarith only [hP]
  have hBound : (n^4+m)*(n^3-m) < (n+1)*cyclo n := by
    have hh := hMon (show n∈Set.Ici 0 from hN0.le) hM0 hm.le
    linarith only [hh,bound_34_top hn]
  have hLower : (n-1)*cyclo n < (n^4+m)*(n^3-m) := by
    have hh := hMon hM0 (by change 0 ≤ n^2; positivity) hTop
    linarith only [hh,bound_34_bottom hn]
  have hOne : C=n := by
    have := cofactor_lt (phi_pos hn) hEq hBound
    have := lt_cofactor (phi_pos hn) hEq hLower
    omega
  have hStart : 0 ≤ n^2-1 := by
    nlinarith only [mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ n+1 by omega)]
  have step : -(n*cyclo n) < -((n^4+(n^2-1+1))*(n^3-(n^2-1+1))) := by
    rw [show n^2-1+1=n^2 by ring]
    exact neg_lt_neg (jump_34_right hn)
  have jump := no_value_at_jump hMon hStart hM0
    (target := -(n*cyclo n)) (by linarith only [jump_34_left hn]) step
  apply jump
  rw [hEq,hOne,mul_comm]

private theorem six_initial_above_square {n m C X : ℤ} (hn : 28 ≤ n) (hm : n < m) (hC : 0 < C)
    (hX : X ≤ m+n^2) (hEq : X*(n*m-1)=cyclo n*C) : n^2 < m := by
  by_contra! hTop
  have hN0 : 0 < n := by omega
  have hBase : 0 ≤ n*n-1 := by
    nlinarith only [mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ n+1 by omega)]
  have hPos : 0 ≤ n*m-1 := by nlinarith only [mul_le_mul_of_nonneg_left hm.le hN0.le,hBase]
  have hA : X ≤ n^2+n^2 := by linarith only [hX,hTop]
  have hB : n*m-1 ≤ n*n^2-1 := by nlinarith only [mul_le_mul_of_nonneg_left hTop hN0.le]
  have hBound := mul_le_mul hA hB hPos (show 0 ≤ n^2+n^2 by positivity)
  have hLt := hBound.trans_lt (bound_26 hn)
  have hLess := cofactor_lt (b := 1) (phi_pos hn) hEq (by simpa using hLt)
  omega

private theorem six_three_above_square {n m C : ℤ} (hn : 28 ≤ n) (_hm : n < m) (hC : 0 < C)
    (hEq : (n^3-m)*(n*m-1)=cyclo n*C) : n^2 < m := by
  by_contra! hTop
  have hN0 : 0 < n := by omega
  have hB : 0 ≤ n^4+1-n*(m+n^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hTop hN0.le,
      mul_nonneg (show 0 ≤ n^3 by positivity) (show 0 ≤ n-2 by omega)]
  have hB2 := mul_nonneg (sub_nonneg.mpr hTop) hB
  have hBound : (n^3-m)*(n*m-1) ≤ (n^3-n^2)*(n*n^2-1) := by
    nlinarith only [hB2]
  have hLess := cofactor_lt (b := 1) (phi_pos hn) hEq (by simpa using hBound.trans_lt (bound_36 hn))
  omega

private theorem six_four_above_square {n m C : ℤ} (hn : 28 ≤ n) (hm : n < m)
    (hEq : (n^4+m)*(n*m-1)=cyclo n*C) : n^2 < m := by
  by_contra! hTop
  have hN0 : 0 < n := by omega
  have hM0 : 0 < m := by omega
  let E := (n-1)*C-m
  have hR : E*cyclo n=(n^2-n)*m^2-(n^4-n^3+n^2)*m-n^5+n^4 := by
    dsimp [E]
    unfold cyclo at hEq ⊢
    linear_combination -(n-1)*hEq
  have hA : 0 ≤ n^2-n := by nlinarith only [mul_nonneg hN0.le (show 0 ≤ n-1 by omega)]
  have h46 : 0 ≤ n^5-n^4 := by
    nlinarith only [mul_nonneg (show 0 ≤ n^4 by positivity) (show 0 ≤ n-1 by omega)]
  have hUpper : E < 0 := by
    apply lt_of_mul_lt_mul_right _ (phi_pos hn).le
    rw [zero_mul,hR]
    have hP := mul_nonneg hA (mul_nonneg (sub_nonneg.mpr hTop) hM0.le)
    nlinarith only [hP,h46,show 0 < n^2*m by positivity]
  have hLower : -n < E := by
    apply lt_of_mul_lt_mul_right _ (phi_pos hn).le
    have h43 : n^4-n^3+n^2 ≤ n^4 := by
      nlinarith only [mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by omega)]
    have hB := mul_le_mul_of_nonneg_right h43 hM0.le
    have hC := mul_le_mul_of_nonneg_left hTop (show 0 ≤ n^4 by positivity)
    nlinarith only [hR,hB,hC,mul_nonneg hA (sq_nonneg m),
      show 0 ≤ n^4 by positivity,bound_46_negative hn]
  have hZero : E=0 := multiple_in_open_interval hN0 hLower (by linarith only [hUpper,hN0]) (residue_46 hEq)
  omega

private theorem original_interval {n m g u v : ℤ} (hg : 0 < g)
    (hN : n+1=g*u) (hM : m+1=g*v) (hV : u < v) (hTop : v < (n^2-n+1)*u) :
    n < m ∧ m < n^3 := by
  have hlo := mul_lt_mul_of_pos_left hV hg
  have hhi := mul_lt_mul_of_pos_left hTop hg
  have hEq : g*((n^2-n+1)*u)=n^3+1 := by
    linear_combination -(n^2-n+1)*hN
  exact ⟨by linarith only [hlo,hN,hM], by linarith only [hhi,hEq,hM]⟩

private theorem witness_positive {n m g u v : ℤ} (hn : 28 ≤ n) (hMlo : n < m) (hMhi : m < n^3)
    (hg : 0 < g) (hN : n+1=g*u) (hM : m+1=g*v) (i : Fin 7) : 0 < witness n u v i := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  apply (mul_pos_iff_of_pos_left hg).mp
  rw [scaled_eq hN hM]
  fin_cases i <;> norm_num [scaled]
  · omega
  · omega
  · positivity
  · omega
  · positivity
  · positivity
  · nlinarith only [mul_nonneg (show 0 ≤ n-2 by omega) hm0.le,hm0]

private theorem low_witness_bound {n u v : ℤ} (hn : 28 ≤ n) (hu : 0 < u)
    (hv : u < v) (hvUp : v < (n^2-n+1)*u) (i : Fin 7) (hi : i.val < 4) :
    witness n u v i < n^2*u := by
  fin_cases i <;> norm_num [witness] at *
  · nlinarith only [hvUp,mul_pos hu (show 0 < n-1 by omega)]
  · nlinarith only [hvUp,hu,mul_pos hu (show 0 < n-1 by omega)]
  · linarith only [hvUp]
  · nlinarith only [hv,hu,mul_pos hu (show 0 < n-1 by omega)]

private theorem four_witness_bound {n u v : ℤ} (hvUp : v < (n^2-n+1)*u) :
    witness n u v 4 < n^3*u := by
  change (n^3-n^2+n-1)*u+v < n^3*u
  linarith only [hvUp]

private theorem six_witness_bound {n u v : ℤ} (hn : 28 ≤ n) (hvUp : v < (n^2-n+1)*u) :
    witness n u v 6 < (n^3-n^2+n-1)*u := by
  change n*v-u < (n^3-n^2+n-1)*u
  nlinarith only [mul_lt_mul_of_pos_left hvUp (show 0 < n by omega)]

private theorem other_high_witness_bound {n u v : ℤ} (hn : 28 ≤ n) (hu : 0 < u)
    (hvUp : v < (n^2-n+1)*u) (j : Fin 7) (hj : 4 ≤ j.val) (hj5 : j.val≠5) :
    witness n u v j < n^3*u := by
  have ht : 0 < n^2-n+1 := by
    nlinarith only [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-1 by omega)]
  have hCases : j=4 ∨ j=6 := by
    have hv : j.val < 7 := j.isLt
    rcases (show j.val=4 ∨ j.val=6 by omega) with h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hCases with rfl|rfl
  · exact four_witness_bound hvUp
  · exact (six_witness_bound hn hvUp).trans (by nlinarith only [mul_pos ht hu])

private theorem cofactor_mixed_bound {n m g u v c : ℤ} (hn : 28 ≤ n) (hu : 29 ≤ u)
    (hg : 0 < g) (hv : u < v) (hvUp : v < (n^2-n+1)*u)
    (hN : n+1=g*u) (hM : m+1=g*v) (hc : 0 < c) {i j : Fin 7}
    (hi : i.val < 4) (hj : 4 ≤ j.val) (hj5 : j.val≠5)
    (hProd : witness n u v i*witness n u v j=cyclo n*c) : (n-1)*c < u^2 ∧ g ≤ u := by
  have hu0 : 0 < u := by omega
  obtain ⟨hMlo,hMhi⟩ := original_interval hg hN hM hv hvUp
  have hiB := low_witness_bound hn hu0 hv hvUp i hi
  have hjB := other_high_witness_bound hn hu0 hvUp j hj hj5
  have hLo : 0 < witness n u v j := witness_positive hn hMlo hMhi hg hN hM j
  have hMul1 := mul_lt_mul_of_pos_right hiB hLo
  have hMul2 := mul_lt_mul_of_pos_left hjB (show 0 < n^2*u by positivity)
  have hPhi := mul_lt_mul_of_pos_right (phi_lo hn) hc
  have hBound : (n-1)*c < u^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ n^5 by positivity)
    nlinarith only [hProd,hMul1,hMul2,hPhi]
  refine ⟨hBound,?_⟩
  by_contra! hLarge
  have hLarge1 := mul_le_mul_of_nonneg_right (show u+1 ≤ g by omega) hu0.le
  have hSmall := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (show 0 ≤ n-1 by omega)
  nlinarith only [hN,hLarge1,hSmall,hBound,hu]

private theorem cofactor_four_six {n m g u v c : ℤ} (hn : 28 ≤ n) (hu : 29 ≤ u) (hg : 0 < g)
    (hv : u < v) (hvUp : v < (n^2-n+1)*u) (hN : n+1=g*u) (hM : m+1=g*v)
    (hProd : witness n u v 4*witness n u v 6=cyclo n*c) : c < u^2 := by
  have hu0 : 0 < u := by omega
  obtain ⟨hMlo,hMhi⟩ := original_interval hg hN hM hv hvUp
  have hW6 := witness_positive hn hMlo hMhi hg hN hM 6
  have hp := mul_lt_mul_of_pos_right (four_witness_bound hvUp) hW6
  have hq := mul_lt_mul_of_pos_left (six_witness_bound hn hvUp) (show 0 < n^3*u by positivity)
  have hT : 0 < n^2-n+1 := by
    nlinarith only [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-1 by omega)]
  have hBelow : (n^3*u)*((n^3-n^2+n-1)*u) < cyclo n*u^2 := by
    unfold cyclo
    nlinarith only [mul_pos hT (show 0 < u^2 by positivity)]
  apply lt_of_mul_lt_mul_left _ (phi_pos hn).le
  nlinarith only [hProd,hp,hq,hBelow]

private theorem saturated_factor {A q r W : ℤ} (hq : 0 < q) (hProd : q*r=A)
    (hDiv : q ∣ W) (hOther : IsCoprime r W) : (Int.gcd A W : ℤ)=q := by
  let D : ℤ := Int.gcd A W
  have hDA : D ∣ A := Int.gcd_dvd_left A W
  have hDW : D ∣ W := Int.gcd_dvd_right A W
  have hDQ : D ∣ q := by
    obtain ⟨x,y,hxy⟩ := hOther
    have hOne : q=x*A+(y*q)*W := by linear_combination -q*hxy+x*hProd
    rw [hOne]
    exact dvd_add (dvd_mul_of_dvd_right hDA _) (dvd_mul_of_dvd_right hDW _)
  have hQD : q ∣ D := Int.dvd_coe_gcd ⟨r,hProd.symm⟩ hDiv
  exact Int.dvd_antisymm (by positivity) hq.le hDQ hQD

private theorem six_four_carry {n m C : ℤ} (hn : 28 ≤ n) (hm : n^2 < m) (hCube : m < n^3)
    (hEq : (n^4+m)*(n*m-1)=cyclo n*C) :
    ∃ h : ℤ, 0 < h ∧ h < n-1 ∧ (n-1)*C-m=n*h ∧ n ∣ h+m^2 ∧
      cyclo n < n*m^2 ∧ (n-1)*n^4 < m^2 := by
  have hN0 : 0 < n := by omega
  have hM0 : 0 < m := (by positivity : 0 < n^2).trans hm
  let E := (n-1)*C-m
  let k := m-n^2
  let A := n^2-n
  let B := n^4-n^3-n^2
  have hk : 0 < k := by dsimp [k]; omega
  have hA : 0 ≤ A := by dsimp [A]; nlinarith only [mul_nonneg hN0.le (show 0 ≤ n-1 by omega)]
  have hB : 0 ≤ B := by
    have hPre : 0 ≤ n^2-n-1 := by
      nlinarith only [mul_nonneg hN0.le (show 0 ≤ n-2 by omega),hn]
    dsimp [B]
    nlinarith only [mul_nonneg hPre (sq_nonneg n)]
  have hR : E*cyclo n=A*k^2+B*k-n^5 := by
    dsimp [E,A,B,k]
    unfold cyclo at hEq ⊢
    linear_combination -(n-1)*hEq
  have hMono := quadratic_monotone (A := A) (B := B) (C := -n^5) (base := 0)
    hA hB (by norm_num)
  have hLower : -n < E := by
    apply lt_of_mul_lt_mul_right _ (phi_pos hn).le
    nlinarith only [hR,mul_nonneg hA (sq_nonneg k),mul_nonneg hB hk.le,
      bound_46_negative hn,show 0 ≤ n^6 by positivity]
  have hNoZero : E≠0 := by
    intro hz
    have hAtL : A*n^2+B*n-n^5 < 0 := by
      dsimp [A,B]
      nlinarith only [show 0 < n^3 by positivity]
    have hAtR : 0 < A*(n+1)^2+B*(n+1)-n^5 := by
      dsimp [A,B]
      obtain ⟨z,hz',rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
      ring_nf
      positivity
    apply no_value_at_jump hMono hN0.le hk.le hAtL hAtR
    rw [hz,zero_mul] at hR
    linarith only [hR]
  have hDiv : n ∣ E := residue_46 hEq
  have hEpos : 0 < E := by
    by_contra! hbad
    exact hNoZero (multiple_in_open_interval hN0 hLower (hbad.trans_lt hN0) hDiv)
  obtain ⟨h,hh⟩ := hDiv
  have hhPos : 0 < h := (mul_pos_iff_of_pos_left hN0).mp (hh ▸ hEpos)
  have hField : A*(n^3-n^2)^2+B*(n^3-n^2)-n^5 < n*(n-1)*cyclo n := by
    dsimp [A,B]
    obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
    unfold cyclo
    rw [←sub_pos]
    ring_nf
    positivity
  have hkUpper : k ≤ n^3-n^2 := by dsimp [k]; linarith only [hCube]
  have hQuad := hMono hk.le (hk.le.trans hkUpper) hkUpper
  have hEupper : E < n*(n-1) := by
    apply lt_of_mul_lt_mul_right _ (phi_pos hn).le
    nlinarith only [hR,hQuad,hField]
  have hhTop : h < n-1 := lt_of_mul_lt_mul_left (hh ▸ hEupper) hN0.le
  have hRaw : h*cyclo n=(n-1)*m^2-(n^3-n^2+n)*m-n^4+n^3 := by
    apply mul_left_cancel₀ hN0.ne'
    dsimp [A,B,k] at hR
    rw [hh] at hR
    linear_combination hR
  have hMod : n ∣ h+m^2 := by
    refine ⟨m^2-(n^2-n+1)*m-n^3+n^2-h*(n^5-n^4+n^3-n^2+n-1),?_⟩
    unfold cyclo at hRaw
    linear_combination hRaw
  have hEbound : n ≤ E := by
    rw [hh]
    simpa using (mul_le_mul_of_nonneg_left (show 1 ≤ h by omega) hN0.le)
  have hBC : 0 ≤ n^4-n^3+n^2 := by dsimp [B] at hB; nlinarith only [hB,sq_nonneg n]
  have h54 : 0 ≤ n^5-n^4 := by
    nlinarith only [mul_nonneg (show 0 ≤ n^4 by positivity) (show 0 ≤ n-1 by omega)]
  have hHeight : cyclo n < n*m^2 := by
    apply lt_of_mul_lt_mul_left _ hN0.le
    have h1 := mul_le_mul_of_nonneg_right hEbound (phi_pos hn).le
    dsimp [A,B,k] at hR
    nlinarith only [hR,h1,mul_nonneg hBC hM0.le,h54,show 0 < n*m^2 by positivity]
  have hSquare : (n-1)*n^4 < m^2 := by
    apply lt_of_mul_lt_mul_left _ hN0.le
    nlinarith only [hHeight,phi_lo hn]
  exact ⟨h,hhPos,hhTop,hh,hMod,hHeight,hSquare⟩

private def orientation (i : Fin 7) : ℤ := if i.val=3 ∨ i.val=6 then -1 else 1

private def supportNorm (k : ℕ) (j : ℤ) : ℤ :=
  match k with
  | 1 => 16807*j^6-16807*j^5+7203*j^4-1715*j^3+245*j^2-21*j+1
  | 2 => 2401*j^6-2401*j^5+1029*j^4-245*j^3+49*j^2+7*j+1
  | 3 => 343*j^6-343*j^5+147*j^4+49*j^3+119*j^2+21*j+1
  | 4 => 49*j^6-49*j^5+49*j^4+231*j^3+161*j^2+7*j+1
  | 5 => 7*j^6-7*j^5+63*j^4+245*j^3+175*j^2-21*j+1
  | 6 => j^6-j^5+57*j^4+139*j^3+253*j^2-29*j+1
  | 7 => j^6+245*j^4+2499*j^2+7
  | _ => 1

private def support (q : Fin 7 → ℤ) : Finset (Fin 7) :=
  Finset.univ.filter fun i => q i ≠ 1

private def chart (n m g u v c : ℤ) (q : Fin 7 → ℤ) : Prop :=
  28≤n ∧ 0<g ∧ n+1=g*u ∧ m+1=g*v ∧
  29≤u ∧ u<v ∧ v<(n^2-n+1)*u ∧
  (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ cyclo n → (p:ℤ)^e < 2*n^4) ∧
  IsCoprime u v ∧ IsCoprime u (g*cyclo n) ∧ IsCoprime (7:ℤ) (g*cyclo n) ∧
  (∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p%14=1) ∧
  u∣cyclo m ∧ cyclo n∣v*cyclo m ∧
  (∀ i, 0<q i) ∧ (∀ i, q i∣witness n u v i) ∧ (∏ i, q i)=cyclo n ∧
  (∀ i k, i≠k → IsCoprime (q i) (witness n u v k)) ∧
  0<c ∧ (∏ i ∈ support q, witness n u v i)=cyclo n*c ∧ IsCoprime u c ∧
  ((g*v)^(support q).card ≡ 7*(∏ i ∈ support q, orientation i)*g^(support q).card*c [ZMOD u]) ∧
  u∣supportNorm (support q).card ((∏ i ∈ support q, orientation i)*g^(support q).card*c)

private theorem high_pair_bounds {n m C : ℤ} (hn : 28 ≤ n) (hm : n < m) (hC : 0 < C)
    {i j : Fin 7} (hOrder : i.val < j.val) (hHigh : 4 ≤ j.val)
    (hP : scaled n m i*scaled n m j=cyclo n*C) :
    n^2 < m ∧ ((i.val=5 ∨ j.val=5) → 4*n^2 < 3*m) := by
  have boost (h : 4*n^2 < 3*m) : n^2 < m ∧ 4*n^2 < 3*m :=
    ⟨by nlinarith only [h,sq_nonneg n],h⟩
  have hN2 : 1 ≤ n^2 := one_le_pow₀ (by omega)
  fin_cases i <;> fin_cases j <;> norm_num at hOrder
  all_goals norm_num at hHigh
  all_goals norm_num [scaled] at hP ⊢
  · exact four_zero_above_square hn hm hC (by rwa [mul_comm])
  · exact boost (five_zero_far hn hm hC hP)
  · exact six_initial_above_square hn hm hC (by linarith only [hN2]) hP
  · exact four_one_above_square hn hm hC (by rwa [mul_comm])
  · exact boost (five_one_far hn hm hC hP)
  · exact six_initial_above_square hn hm hC (by linarith only [hN2,hn]) hP
  · exact four_two_above_square hn hm (by rwa [mul_comm])
  · exact boost (five_two_far hn hm hC hP)
  · exact six_initial_above_square hn hm hC (le_refl _) hP
  · exact four_three_above_square hn hm (by rwa [mul_comm])
  · exact boost (five_three_far hn hm hP)
  · exact six_three_above_square hn hm hC hP
  · exact boost (five_four_far hn hm hP)
  · exact six_four_above_square hn hm hP
  · exact boost (five_six_far hn hm hC hP)

private theorem ordered_pair {S : Finset (Fin 7)} (hS : S.card=2) :
    ∃ i j : Fin 7, i.val < j.val ∧ S={i,j} := by
  obtain ⟨a,b,hab,hAB⟩ := Finset.card_eq_two.mp hS
  have hNe : a.val≠b.val := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hNe with h|h
  · exact ⟨a,b,h,hAB⟩
  · refine ⟨b,a,h,?_⟩
    rw [hAB]
    ext i
    simp [or_comm]

private def pairData (n m g u v c : ℤ) (q : Fin 7 → ℤ) (i j : Fin 7) : Prop :=
  chart n m g u v c q ∧ support q={i,j} ∧ i.val < j.val ∧ 4 ≤ j.val ∧
  n^2 < m ∧ m < n^3 ∧ 1 < q i ∧ 1 < q j ∧ q i*q j=cyclo n ∧ IsCoprime (q i) (q j) ∧
  (Int.gcd (cyclo n) (witness n u v i) : ℤ)=q i ∧
  (Int.gcd (cyclo n) (witness n u v j) : ℤ)=q j ∧
  scaled n m i*scaled n m j=cyclo n*(g^2*c) ∧
  (∃ a b : ℤ, 0 < a ∧ 0 < b ∧ witness n u v i=q i*a ∧ witness n u v j=q j*b ∧
    c=a*b ∧ IsCoprime (q i) b ∧ IsCoprime (q j) a)

/-- Any two-label cover using label 5 lies above four thirds of the square,
with the remaining scaled witness determined modulo the square. -/
def H1 : Prop :=
  ∀ (n m g u v c : ℤ) (q : Fin 7 → ℤ) (i j : Fin 7), pairData n m g u v c q i j →
    (i.val=5 ∨ j.val=5) → 4*n^2 < 3*m →
    (∀ k : Fin 7, (k=i ∨ k=j) → k.val≠5 → n^2 ∣ scaled n m k-(g^2*c)*(1-n)) → False

/-- The two-label cover omitting label 5 is either a constrained mixed pair
or the pair 4 and 6 with a positive square-controlled carry. -/
def H2 : Prop :=
  ∀ (n m g u v c : ℤ) (q : Fin 7 → ℤ) (i j : Fin 7), pairData n m g u v c q i j →
    i.val≠5 → j.val≠5 →
    ((i.val < 4 ∧ (n-1)*c < u^2 ∧ g ≤ u) ∨
      (i=4 ∧ j=6 ∧ c < u^2 ∧
        ∃ h : ℤ, 0 < h ∧ h < n-1 ∧ (n-1)*(g^2*c)-m=n*h ∧ n ∣ h+m^2 ∧
          cyclo n < n*m^2 ∧ (n-1)*n^4 < m^2)) → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a066023_R1_H2_R1_H1_R1.H1
  intro n m g u v c q hChart hCard hHigh
  change chart n m g u v c q at hChart
  change (support q).card=2 at hCard
  change (∃ k ∈ support q, (4 : ℕ) ≤ k.val) at hHigh
  have hData := hChart
  rcases hData with ⟨hn,hg,hN,hM,hu,hv,hvUp,_,_,_,_,_,_,_,hqPos,hqDiv,hqProd,hqCop,hc,hWProd,_,_,_⟩
  obtain ⟨i,j,hOrder,hSupport⟩ := ordered_pair hCard
  have hij : i≠j := fun hij => (ne_of_lt hOrder) (congrArg Fin.val hij)
  have hj4 : 4 ≤ j.val := by
    obtain ⟨k,hk,hk4⟩ := hHigh
    rw [hSupport] at hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · omega
    · simpa only [Finset.mem_singleton.mp hk] using hk4
  obtain ⟨hMlo,hMhi⟩ := original_interval hg hN hM hv hvUp
  have hQPair : q i*q j=cyclo n := by
    have hExact : (∏ k ∈ support q, q k)=cyclo n := by
      unfold support
      rw [Finset.prod_filter_ne_one]
      exact hqProd
    rwa [hSupport,Finset.prod_insert (by simpa using hij),Finset.prod_singleton] at hExact
  rw [hSupport,Finset.prod_insert (by simpa using hij),Finset.prod_singleton] at hWProd
  have hQi : 1 < q i := by
    have hi : i∈support q := by simp [hSupport]
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and] at hi
    have := hqPos i
    omega
  have hQj : 1 < q j := by
    have hj : j∈support q := by simp [hSupport]
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and] at hj
    have := hqPos j
    omega
  have hiCop := hqCop i j hij
  have hjCop := hqCop j i hij.symm
  have hQQ := hiCop.of_isCoprime_of_dvd_right (hqDiv j)
  have hiSat := saturated_factor (hqPos i) hQPair (hqDiv i) hjCop
  have hQSwap : q j*q i=cyclo n := by simpa only [mul_comm] using hQPair
  have hjSat := saturated_factor (hqPos j) hQSwap (hqDiv j) hiCop
  have hScale : scaled n m i*scaled n m j=cyclo n*(g^2*c) := by
    rw [←scaled_eq hN hM i,←scaled_eq hN hM j]
    calc
      (g*witness n u v i)*(g*witness n u v j) = g^2*(witness n u v i*witness n u v j) := by ring
      _ = cyclo n*(g^2*c) := by rw [hWProd]; ring
  have hCPos : 0 < g^2*c := by positivity
  obtain ⟨hSquare,hFar⟩ := high_pair_bounds hn hMlo hCPos hOrder hj4 hScale
  obtain ⟨a,ha⟩ := hqDiv i
  obtain ⟨b,hb⟩ := hqDiv j
  have haPos : 0 < a := (mul_pos_iff_of_pos_left (hqPos i)).mp
    (ha ▸ witness_positive hn hMlo hMhi hg hN hM i)
  have hbPos : 0 < b := (mul_pos_iff_of_pos_left (hqPos j)).mp
    (hb ▸ witness_positive hn hMlo hMhi hg hN hM j)
  have hC : c=a*b := by
    apply mul_left_cancel₀ (phi_pos hn).ne'
    calc
      cyclo n*c = witness n u v i*witness n u v j := hWProd.symm
      _ = (q i*q j)*(a*b) := by rw [ha,hb]; ring
      _ = cyclo n*(a*b) := by rw [hQPair]
  have habi : IsCoprime (q i) b := (hb ▸ hiCop).of_mul_right_right
  have habj : IsCoprime (q j) a := (ha ▸ hjCop).of_mul_right_right
  have hPair : pairData n m g u v c q i j :=
    ⟨hChart,hSupport,hOrder,hj4,hSquare,hMhi,hQi,hQj,hQPair,hQQ,hiSat,hjSat,hScale,
      a,b,haPos,hbPos,ha,hb,hC,habi,habj⟩
  by_cases hFive : i.val=5 ∨ j.val=5
  · apply h1 n m g u v c q i j hPair hFive (hFar hFive)
    intro k hk hk5
    rcases hk with rfl|rfl
    · have hJ : j.val=5 := hFive.resolve_left hk5
      have hEq : scaled n m j=n^2*m+1 := (Fin.ext hJ : j=5).symm ▸ rfl
      exact residue_five (hEq ▸ hScale)
    · have hI : i.val=5 := hFive.resolve_right hk5
      have hEq : scaled n m i=n^2*m+1 := (Fin.ext hI : i=5).symm ▸ rfl
      exact residue_five (by rw [mul_comm]; exact hEq ▸ hScale)
  · have hi5 : i.val≠5 := fun hi => hFive (Or.inl hi)
    have hj5 : j.val≠5 := fun hj => hFive (Or.inr hj)
    apply h2 n m g u v c q i j hPair hi5 hj5
    by_cases hi : i.val < 4
    · exact Or.inl ⟨hi,cofactor_mixed_bound hn hu hg hv hvUp hN hM hc hi hj4 hj5 hWProd⟩
    · have hi47 : i.val < 7 := i.isLt
      have hj47 : j.val < 7 := j.isLt
      have hi4 : i=4 := Fin.ext (by omega)
      have hj6 : j=6 := Fin.ext (by omega)
      have hProd46 : witness n u v 4*witness n u v 6=cyclo n*c := by simpa only [hi4,hj6] using hWProd
      have hScale46 : (n^4+m)*(n*m-1)=cyclo n*(g^2*c) := by
        rw [hi4,hj6] at hScale
        exact hScale
      exact Or.inr ⟨hi4,hj6,cofactor_four_six hn hu hg hv hvUp hN hM hProd46,
        six_four_carry hn hSquare hMhi hScale46⟩

end OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1
