import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2_H3_R1

/-!
The progression supplies enough final base-p digits equal to p-1. Each
prime exponent in a shifted term stays below the supplied length because
that same prime power would otherwise divide the corresponding small shift.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R2_H3_R1.H1 := by
  classical
  intro k
  refine ⟨k+2,?_⟩
  intro n hkn hprog p hp hpk
  let B := (2*k+2).factorial
  let v := B.factorization p
  let A := v*(k+2)
  have hB : B ≠ 0 := (Nat.factorial_pos _).ne'
  have vp : 0 < v := hp.factorization_pos_of_dvd hB (hp.dvd_factorial.mpr hpk)
  have plenty : v+1 ≤ A := by
    calc
      v+1 ≤ v*2 := by omega
      _ ≤ A := Nat.mul_le_mul_left v (by omega)
  have hfull : p^A ∣ n+1 := by
    unfold A
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd (Nat.ordProj_dvd B p) (k+2)).trans hprog
  have above : p^(v+1) ∣ n+1 := (pow_dvd_pow p plenty).trans hfull
  have shiftBound {i : ℕ} (hi : i ≤ k) : (n-i).factorization p ≤ v := by
    by_contra! h
    have divTerm : p^(v+1)∣n-i :=
      (hp.pow_dvd_iff_le_factorization (by omega : n-i ≠ 0)).mpr (by omega)
    have he : n-i+(i+1)=n+1 := by omega
    have hd : p^(v+1)∣i+1 := (Nat.dvd_add_right divTerm).mp (he ▸ above)
    have small : i+1∣B := Nat.dvd_factorial (Nat.succ_pos i) (by omega)
    have nope := (hp.pow_dvd_iff_le_factorization hB).mp (hd.trans small)
    change v+1 ≤ v at nope
    omega
  have total : (n.descFactorial (k+1)).factorization p ≤ A := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply]
    · calc
        _ ≤ ∑ j ∈ Finset.range (k+1), v :=
          Finset.sum_le_sum fun j hj => shiftBound (by have := Finset.mem_range.mp hj; omega)
        _ = (k+1)*v := by simp
        _ = v*(k+1) := Nat.mul_comm _ _
        _ ≤ A := Nat.mul_le_mul_left v (by omega)
    · intro j hj
      have := Finset.mem_range.mp hj
      omega
  apply total.trans
  have card : (Finset.Icc 1 A).card = A := by simp
  rw [← card]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj1,hjA⟩ := Finset.mem_Icc.mp hj
  have hd : p^j∣n+1 := (pow_dvd_pow p hjA).trans hfull
  have bound : p^j ≤ n+1 := Nat.le_of_dvd (by omega) hd
  have jBound : j ≤ 2*n := by
    have hjpow : j < 2 ^ j := Nat.lt_two_pow_self
    have hpow := Nat.pow_le_pow_left hp.two_le j
    omega
  have two : 2 ≤ p^j := by
    have hpw := Nat.pow_le_pow_right hp.pos hj1
    have he : p ≤ p^j := by simpa only [pow_one] using hpw
    exact hp.two_le.trans he
  have hmod : (n%p^j+1)%p^j=0 := by
    have h := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1<p^j)] at h
    exact h
  have hrem := Nat.mod_lt n (pow_pos hp.pos j)
  have rem : n%p^j=p^j-1 := by
    by_cases h : n%p^j+1 < p^j
    · rw [Nat.mod_eq_of_lt h] at hmod
      exact (Nat.succ_ne_zero (n%p^j) hmod).elim
    · omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1,jBound⟩,by rw [rem]; omega⟩
