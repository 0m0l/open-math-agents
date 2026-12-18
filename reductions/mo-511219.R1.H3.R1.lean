import OMAReductions.R_mo_511219_R1

/-! The fan coefficients are the ballot numbers given by S. Rajendiran in
https://mathoverflow.net/questions/511219 . We prove log-concavity directly
by factoring the linear and binomial coefficients. For the neighboring
triangulations we use the polynomial in the parent reduction, reflect the
ear, remove the zero tail, and bound the first two shells. -/

namespace OMA.R_mo_511219_R1_H3_R1

/-- The finite near-fan coefficient tests after reflection of the ear and removal of the zero tail. -/
def H1 : Prop :=
  let F (v k : ℕ) : ℤ :=
    if v ≤ 2 then (if k = 0 then 1 else 0) else if k ≤ v-3 then
      (((v-2-k) * (v-3+k).choose k / (v-2) : ℕ) : ℤ) else 0

  let shift (a : ℕ → ℤ) (i k : ℕ) := if i ≤ k then a (k-i) else 0

  let P (v j k : ℕ) := ∑ i ∈ Finset.range (k+1), F j i * F (v-j) (k-i)

  let N (v j k : ℕ) := shift (F v) 1 k + F (v-1) k + shift (F (v-1)) 1 k -
      2 * shift (F (v-1)) 2 k - shift (P v j) 1 k + shift (P v j) 2 k
  ∀ n j k : ℕ, n ≤ 24 → 2 ≤ j → 2*j ≤ n → 1 ≤ k → k < n-2 →
  N n j (k-1)*N n j (k+1) ≤ N n j k ^ 2

/-- Large polygons, with the ear in the first half, only at shells beyond the first two. -/
def H2 : Prop :=
  let F (v k : ℕ) : ℤ :=
    if v ≤ 2 then (if k = 0 then 1 else 0) else if k ≤ v-3 then
      (((v-2-k) * (v-3+k).choose k / (v-2) : ℕ) : ℤ) else 0

  let shift (a : ℕ → ℤ) (i k : ℕ) := if i ≤ k then a (k-i) else 0

  let P (v j k : ℕ) := ∑ i ∈ Finset.range (k+1), F j i * F (v-j) (k-i)

  let N (v j k : ℕ) := shift (F v) 1 k + F (v-1) k + shift (F (v-1)) 1 k -
      2 * shift (F (v-1)) 2 k - shift (P v j) 1 k + shift (P v j) 2 k
  ∀ n j k : ℕ, 24 < n → 2 ≤ j → 2*j ≤ n → 3 ≤ k → k < n-2 →
  N n j (k-1)*N n j (k+1) ≤ N n j k ^ 2

theorem main : H1 → H2 → OMA.R_mo_511219_R1.H3 := by
  let F (v k : ℕ) : ℤ :=
    if v ≤ 2 then (if k = 0 then 1 else 0) else if k ≤ v-3 then
      (((v-2-k) * (v-3+k).choose k / (v-2) : ℕ) : ℤ) else 0

  let shift (a : ℕ → ℤ) (i k : ℕ) := if i ≤ k then a (k-i) else 0

  let P (v j k : ℕ) := ∑ i ∈ Finset.range (k+1), F j i * F (v-j) (k-i)

  let N (v j k : ℕ) := shift (F v) 1 k + F (v-1) k + shift (F (v-1)) 1 k -
      2 * shift (F (v-1)) 2 k - shift (P v j) 1 k + shift (P v j) 2 k

  have ballot_dvd (m k : ℕ) : m+1 ∣ (m+1-k) * (m+k).choose k := by
    rw [Nat.sub_mul]
    apply Nat.dvd_sub
    · exact dvd_mul_right _ _
    · cases k with
      | zero => simp
      | succ t =>
        rw [mul_comm, Nat.choose_succ_right_eq, show m+(t+1)-t = m+1 by omega]
        exact dvd_mul_left _ _

  have uncancel (m k : ℕ) (hk : k ≤ m) :
      ((m+1 : ℕ) : ℤ) * F (m+3) k = ((m+1-k : ℕ) : ℤ) * ((m+k).choose k : ℤ) := by
    simp only [F, show ¬ m+3 ≤ 2 by omega, if_false,
      show m+3-3 = m by omega, hk, if_true, show m+3-2 = m+1 by omega]
    exact_mod_cast (mul_comm _ _).trans (Nat.div_mul_cancel (ballot_dvd m k))

  have choose_log (m t : ℕ) :
      (m+t).choose t * (m+(t+2)).choose (t+2) ≤ ((m+(t+1)).choose (t+1))^2 := by
    let a := (m+t).choose t
    let b := (m+(t+1)).choose (t+1)
    let c := (m+(t+2)).choose (t+2)
    change a*c ≤ b^2
    have ab : (m+t+1)*a = b*(t+1) := Nat.add_one_mul_choose_eq (m+t) t
    have bc : (m+t+2)*b = c*(t+2) := Nat.add_one_mul_choose_eq (m+(t+1)) (t+1)
    have h : (t+1)*(m+t+2) ≤ (t+2)*(m+t+1) := by nlinarith
    apply (Nat.le_of_mul_le_mul_left · (show 0 < (t+1)*(t+2) by positivity))
    calc
      (t+1)*(t+2)*(a*c) = (t+1)*a*(c*(t+2)) := by ring
      _ = (t+1)*(m+t+2)*(a*b) := by rw [←bc]; ring
      _ ≤ (t+2)*(m+t+1)*(a*b) := Nat.mul_le_mul_right _ h
      _ = (t+2)*b*((m+t+1)*a) := by ring
      _ = (t+1)*(t+2)*b^2 := by rw [ab]; ring

  have fan_log (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
      F n (k-1) * F n (k+1) ≤ F n k ^ 2 := by
    obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3, by omega⟩
    obtain ⟨t,rfl⟩ : ∃ t, k=t+1 := ⟨k-1, by omega⟩
    simp only [Nat.add_sub_cancel]
    by_cases h : t+2 ≤ m
    · have ua := uncancel m t (by omega)
      have ub := uncancel m (t+1) (by omega)
      have uc := uncancel m (t+2) h
      have hc : ((m+t).choose t : ℤ)*((m+(t+2)).choose (t+2) : ℤ) ≤
          ((m+(t+1)).choose (t+1) : ℤ)^2 := by exact_mod_cast choose_log m t
      have hw : ((m+1-t : ℕ) : ℤ)*((m+1-(t+2) : ℕ) : ℤ) ≤
          ((m+1-(t+1) : ℕ) : ℤ)^2 := by
        rw [Nat.cast_sub (show t ≤ m+1 by omega),
          Nat.cast_sub (show t+2 ≤ m+1 by omega), Nat.cast_sub (show t+1 ≤ m+1 by omega)]
        push_cast
        nlinarith
      apply (le_of_mul_le_mul_left · (show 0 < ((m+1 : ℕ) : ℤ)^2 by positivity))
      calc
        ((m+1 : ℕ) : ℤ)^2 * (F (m+3) t * F (m+3) (t+2)) =
          (((m+1 : ℕ) : ℤ)*F (m+3) t)*(((m+1 : ℕ) : ℤ)*F (m+3) (t+2)) := by ring
        _ = _ := by rw [ua, uc]; exact mul_mul_mul_comm _ _ _ _
        _ ≤ _ := mul_le_mul hw hc (by positivity) (by positivity)
        _ = (((m+1 : ℕ) : ℤ)*F (m+3) (t+1))^2 := by rw [ub, mul_pow]
        _ = _ := mul_pow _ _ _
    · have z : F (m+3) (t+2)=0 := by simp [F, show ¬ m+3≤2 by omega, h]
      rw [show t+1+1=t+2 by omega,z,mul_zero]
      positivity

  have positive_F (n k : ℕ) : 0 ≤ F n k := by
    unfold F
    split_ifs <;> positivity

  have positive_P (n j k : ℕ) : 0 ≤ P n j k :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (positive_F _ _) (positive_F _ _))

  have fan_cap {v k : ℕ} (_h : 2 ≤ v) (hk : v-2 < k) : F v k=0 := by
    unfold F
    split_ifs <;> omega

  have pair_cap {n j k : ℕ} (hj : 2 ≤ j) (hr : j+2 ≤ n) (hk : n-4 < k) :
      P n j k=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases small : i ≤ j-2
    · rw [fan_cap (v := n-j) (by omega) (by omega), mul_zero]
    · rw [fan_cap hj (by omega : j-2 < i), zero_mul]

  have near_cap {n j k : ℕ} (hj : 2 ≤ j) (hr : j+2 ≤ n) (hk : n-2 < k) :
      N n j k=0 := by
    simp only [N, shift, if_pos (show 1 ≤ k by omega), if_pos (show 2 ≤ k by omega)]
    have kill {v u : ℕ} (hv : 3 ≤ v) (hu : v-3 < u) : F v u=0 := by
      simp [F, show ¬v ≤ 2 by omega, show ¬u ≤ v-3 by omega]
    rw [kill (by omega : 3≤n) (by omega), kill (by omega : 3≤n-1) (by omega : n-1-3<k),
      kill (by omega : 3≤n-1) (by omega : n-1-3<k-1),
      kill (by omega : 3≤n-1) (by omega : n-1-3<k-2),
      pair_cap hj hr (by omega : n-4<k-1), pair_cap hj hr (by omega : n-4<k-2)]
    norm_num

  have pair_reflect (n j k : ℕ) (hj : j ≤ n) : P n j k = P n (n-j) k := by
    unfold P
    rw [show n-(n-j)=j by omega, ←Finset.sum_range_reflect (fun i => F j i * F (n-j) (k-i))]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    simp only [Nat.add_sub_cancel, show k-(k-i)=i by omega]
    ring

  have near_reflect (n j k : ℕ) (hj : j ≤ n) : N n j k=N n (n-j) k := by
    unfold N
    rw [show P n j = P n (n-j) from funext (fun k => pair_reflect n j k hj)]

  have F_zero (n : ℕ) : F n 0=1 := by
    by_cases h : n ≤ 2
    · simp [F,h]
    · have hdiv := Nat.div_self (show 0<n-2 by omega)
      simp only [F, h, if_false, Nat.zero_le, if_true, Nat.choose_zero_right, Nat.sub_zero,
        Nat.add_zero, mul_one, hdiv, Nat.cast_one]

  have F_one (n : ℕ) : F n 1=(n-3 : ℕ) := by
    by_cases h : 4 ≤ n
    · simp only [F, show ¬n≤2 by omega, if_false, show 1≤n-3 by omega, if_true,
        Nat.choose_one_right, show n-3+1=n-2 by omega, show n-2-1=n-3 by omega,
        Nat.mul_div_cancel _ (show 0<n-2 by omega)]
    · interval_cases n <;> decide

  have P_zero (n j : ℕ) : P n j 0=1 := by simp [P,F_zero]

  have N_zero {n j : ℕ} : N n j 0=1 := by simp [N, shift, F_zero]

  have N_one {n j : ℕ} (hn : 4 ≤ n) : N n j 1=(n-3 : ℕ) := by
    simp [N, shift, F_zero,F_one,P_zero]
    omega

  have ballot_two (m : ℕ) (hm : 2 ≤ m) :
      2*F (m+3) 2 = ((m:ℤ)-1)*(m+2) := by
    have ua := uncancel m 2 hm
    rw [Nat.cast_sub (show 2 ≤ m+1 by omega)] at ua
    push_cast at ua
    have raw := Nat.choose_succ_right_eq (m+2) 1
    rw [Nat.choose_one_right, show m+2-1=m+1 by omega] at raw
    have comb : ((m+2).choose 2 : ℤ)*2=((m:ℤ)+2)*(m+1) := by exact_mod_cast raw
    apply mul_left_cancel₀ (show (m:ℤ)+1 ≠ 0 by positivity)
    linear_combination 2*ua + ((m:ℤ)-1)*comb

  have ballot_three (m : ℕ) (hm : 3 ≤ m) :
      6*F (m+3) 3 = ((m:ℤ)-2)*(m+2)*(m+3) := by
    have ua := uncancel m 3 hm
    rw [Nat.cast_sub (show 3 ≤ m+1 by omega)] at ua
    push_cast at ua
    have raw := Nat.choose_succ_right_eq (m+3) 1
    rw [Nat.choose_one_right, show m+3-1=m+2 by omega] at raw
    have comb : ((m+3).choose 2 : ℤ)*2=((m:ℤ)+3)*(m+2) := by exact_mod_cast raw
    have raw' := Nat.choose_succ_right_eq (m+3) 2
    rw [show m+3-2=m+1 by omega] at raw'
    have comb' : ((m+3).choose 3 : ℤ)*3=((m+3).choose 2 : ℤ)*(m+1) := by exact_mod_cast raw'
    apply mul_left_cancel₀ (show (m:ℤ)+1 ≠ 0 by positivity)
    linear_combination 6*ua + 2*((m:ℤ)-2)*comb' + ((m:ℤ)-2)*(m+1)*comb

  have pair_one (n j : ℕ) : P n j 1 = (j-3 : ℕ) + ((n-j-3 : ℕ) : ℤ) := by
    simp [P, Finset.sum_range_succ, F_zero, F_one, add_comm]

  have pair_one_bound {m j : ℕ} (hj : 2 ≤ j) (hr : j+2 ≤ m+4) :
      P (m+4) j 1 ≤ (m : ℤ) := by rw [pair_one]; omega

  have near_two {m j : ℕ} (hm : 2 ≤ m) :
      2*N (m+4) j 2 = ((m:ℤ)-1)*(m+2)+4*m-2*P (m+4) j 1 := by
    have h := ballot_two m hm
    simp only [N, shift, if_pos (by decide : 1≤2), if_pos le_rfl, Nat.reduceSub,
      show m+4-1=m+3 by omega, F_one, F_zero, P_zero,
      show m+4-3=m+1 by omega, show m+3-3=m by omega]
    push_cast
    linarith

  have first_shell {m j : ℕ} (hm : 2 ≤ m) :
      N (m+4) j 0*N (m+4) j 2 ≤ N (m+4) j 1 ^ 2 := by
    rw [N_zero, N_one (by omega : 4 ≤ m+4), one_mul, show m+4-3=m+1 by omega]
    push_cast
    nlinarith [near_two (j:=j) hm, positive_P (m+4) j 1, sq_nonneg ((m:ℤ)-1)]

  have second_shell {m j : ℕ} (hm : 12 ≤ m) (hj : 2 ≤ j) (hr : j+2 ≤ m+4) :
      N (m+4) j 1*N (m+4) j 3 ≤ N (m+4) j 2 ^ 2 := by
    have h2 := near_two (j:=j) (show 2 ≤ m by omega)
    have hp := pair_one_bound hj hr
    have base : ((m:ℤ)^2+3*m-2) ≤ 2*N (m+4) j 2 := by nlinarith
    have hm' : (12:ℤ) ≤ m := by exact_mod_cast hm
    have ba : 0 ≤ (m:ℤ)^2+3*m-2 := by nlinarith [sq_nonneg (m:ℤ)]
    have square := mul_self_le_mul_self ba base
    have q := ballot_two (m+1) (by omega)
    have q' := ballot_two m (by omega)
    have c := ballot_three m (by omega)
    have upper : 6*N (m+4) j 3 ≤ ((m:ℤ)-2)*(m+2)*(m+3) +
          3*(m*(m+3 : ℤ))+3*(((m:ℤ)-1)*(m+2))-6*m := by
      simp only [N, shift, if_pos (by decide : 1≤3), if_pos (by decide : 2≤3),
        Nat.reduceSub, show m+4-1=m+3 by omega, F_one, show m+3-3=m by omega]
      push_cast at q
      nlinarith [positive_P (m+4) j 2]
    rw [N_one (by omega : 4 ≤ m+4), show m+4-3=m+1 by omega]
    push_cast
    have upper' := mul_le_mul_of_nonneg_left upper (show 0≤(m:ℤ)+1 by positivity)
    have nonneg : 0 ≤ (m:ℤ)^3*(m-8) := mul_nonneg (by positivity) (by omega)
    nlinarith [sq_nonneg ((m:ℤ)-3), sq_nonneg (m:ℤ)]
  intro small large n hn k hk
  refine ⟨fan_log n k hn hk, ?_⟩
  intro j hj hr
  change N n j (k-1)*N n j (k+1) ≤ N n j k ^ 2
  by_cases he : k < n-2
  · have half (i : ℕ) (hi : 2 ≤ i) (hb : 2*i ≤ n) :
        N n i (k-1)*N n i (k+1) ≤ N n i k ^ 2 := by
      by_cases hsmall : n ≤ 24
      · exact small n i k hsmall hi hb hk he
      · by_cases hlate : 3 ≤ k
        · exact large n i k (by omega) hi hb hlate he
        · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4, by omega⟩
          rcases (by omega : k=1 ∨ k=2) with rfl | rfl
          · exact first_shell (by omega)
          · exact second_shell (by omega) hi (by omega)
    by_cases side : 2*j ≤ n
    · exact half j hj side
    · simpa only [←near_reflect n j _ (by omega)] using half (n-j) (by omega) (by omega)
  · rw [near_cap hj hr (by omega : n-2 < k+1), mul_zero]
    positivity

end OMA.R_mo_511219_R1_H3_R1
