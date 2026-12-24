import OMAReductions.R_Erdos291_erdos_291_parts_i_R2_H2_R2

open Erdos291 Finset

theorem OMA.solution : OMA.R_Erdos291_erdos_291_parts_i_R2_H2_R2.H1 := by
  intro n p hp hpn ha
  let q := p ^ Nat.log p n
  have hq : 0 < q := pow_pos hp.pos _
  have hd (i : ℕ) (hi : i ∈ Icc 1 n) : i ∣ L n :=
    Finset.dvd_lcm (f := id) hi
  have hqL := hd q (mem_Icc.mpr ⟨hq, Nat.pow_log_le_self p (hp.pos.trans_le hpn).ne'⟩)
  let c := L n / q
  have hc : ¬ p ∣ c := by
    intro h
    have h' : p ^ (Nat.log p n + 1) ∣ Nat.lcmUpto n := by
      rw [pow_succ]
      exact (mul_dvd_mul_left q h).trans (dvd_of_eq (Nat.mul_div_cancel' hqL))
    have := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero n)).mp h'
    rw [Nat.factorization_lcmUpto n hp] at this
    omega
  let S := (Icc 1 n).filter (fun i => q ∣ i)
  let b := ∑ i ∈ S, L n / i
  have hb : p ∣ b := by
    unfold a at ha
    rw [← sum_filter_add_sum_filter_not (s := Icc 1 n) (fun i => q ∣ i)] at ha
    refine (Nat.dvd_add_left ?_).mp ha
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    by_contra he
    apply hn
    apply hp.prime.pow_dvd_of_dvd_mul_left _ he
    rwa [Nat.div_mul_cancel (hd i hi)]
  let T := Icc 1 (n / q)
  have hm (j : ℕ) (hj : j ∈ T) : j*q ∈ S := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h1 hq,
      (Nat.le_div_iff_mul_le hq).mp h2⟩, dvd_mul_left _ _⟩
  let r := ∑ j ∈ T, (1 : ℚ) / j
  have eq : (c : ℚ) * r = b := by
    unfold r b
    rw [mul_sum, Nat.cast_sum]
    refine sum_bij (fun j _ => j*q) hm (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hq h) ?_ ?_
    · intro i hi
      obtain ⟨hi, hdi⟩ := mem_filter.mp hi
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      exact ⟨i/q, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hdi) hq,
        Nat.div_le_div_right h2⟩, Nat.div_mul_cancel hdi⟩
    · intro j hj
      have hj0 : j ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hj).1
      rw [← mul_div_assoc, mul_one, div_eq_iff (by exact_mod_cast hj0)]
      norm_cast
      apply Nat.eq_of_mul_eq_mul_right hq
      rw [mul_assoc, Nat.div_mul_cancel (hd _ (mem_filter.mp (hm j hj)).1)]
      exact Nat.div_mul_cancel hqL
  have cross : (c : ℤ) * r.num = (b : ℤ) * r.den := by
    suffices (c : ℚ) * (r.num : ℚ) = (b : ℚ) * r.den by exact_mod_cast this
    rw [← eq, mul_assoc, Rat.mul_den_eq_num]
  have h : (p : ℤ) ∣ (c : ℤ) * r.num := by
    rw [cross]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hb) _
  exact (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h |>.resolve_left (by exact_mod_cast hc)
