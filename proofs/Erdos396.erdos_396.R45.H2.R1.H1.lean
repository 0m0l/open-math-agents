import OMAReductions.R_Erdos396_erdos_396_R45_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R45_H2_R1.H1 := by
  intro w n p hw hn hp _ hd
  have h2 := hp.two_le
  let L := Nat.log p (2*n)
  let f := fun j : ℕ => n / p^j - (n-w) / p^j
  let g := fun j : ℕ => (2*n) / p^j - 2*(n / p^j)
  have remn (j : ℕ) (hj : j ≤ 2*w) : n % p^j + 1 = p^j := by
    have d := (pow_dvd_pow p hj).trans hd
    have e := Nat.mod_add_div n (p^j)
    have dr : p^j ∣ n % p^j + 1 := by
      have hnonneg := Nat.zero_le (n % p^j)
      rw [show n % p^j + 1 = n+1 - p^j * (n / p^j) by omega]
      exact Nat.dvd_sub d (dvd_mul_right _ _)
    have := Nat.le_of_dvd (Nat.succ_pos _) dr
    have := Nat.mod_lt n (pow_pos hp.pos j)
    omega
  have bound (j : ℕ) : f j ≤ w / p^j := by
    by_cases hj : j ≤ 2*w
    · apply (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).2
      unfold f
      rw [Nat.mul_comm, Nat.mul_sub]
      have := remn j hj
      have := Nat.mod_add_div n (p^j)
      have := Nat.mod_add_div (n-w) (p^j)
      have := Nat.mod_lt (n-w) (pow_pos hp.pos j)
      omega
    · have big : w < p^(2*w) :=
        lt_of_lt_of_le (show w < 2^(2*w) by have : 2*w < 2^(2*w) := Nat.lt_two_pow_self; omega)
          (Nat.pow_le_pow_left h2 _)
      have r := remn (2*w) le_rfl
      rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p (show 2*w ≤ j by omega))] at r
      have := Nat.mod_le (n % p^j) (p^(2*w))
      have := Nat.mod_add_div n (p^j)
      have a : n / p^j ≤ (n-w) / p^j :=
        (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).2 (by rw [Nat.mul_comm]; omega)
      unfold f
      rw [Nat.sub_eq_zero_of_le a]
      exact Nat.zero_le _
  have total (k : ℕ) : (∑ j ∈ Ico 1 (k+1), f j) + w / p^k ≤ w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_Ico_succ_top (by omega : 1 ≤ k+1)]
      have b := bound (k+1)
      have a : 2 * (w / p^(k+1)) ≤ w / p^k := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact (Nat.mul_le_mul_right _ h2).trans (Nat.mul_div_le _ _)
      omega
  have hl : 2*w ≤ L := Nat.le_log_of_pow_le hp.one_lt
    ((Nat.le_of_dvd (by omega) hd).trans (by omega))
  change ∑ j ∈ Ico 1 (L+1), f j ≤ ∑ j ∈ Ico 1 (L+1), g j
  calc
    _ ≤ w := (Nat.le_add_right _ _).trans (total L)
    _ ≤ ∑ _j ∈ Ico 1 (2*w+1), (1 : ℕ) := by simp; omega
    _ ≤ ∑ j ∈ Ico 1 (2*w+1), g j := by
      apply sum_le_sum
      intro j hj
      obtain ⟨lo, hi⟩ := mem_Ico.mp hj
      have r := remn j (by omega)
      have a : 2 ≤ p^j := h2.trans (by simpa using Nat.pow_le_pow_right hp.pos lo)
      have e := Nat.mod_add_div n (p^j)
      have b : 2*(n / p^j)+1 ≤ (2*n) / p^j := by
        apply (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).2
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (n / p^j)]
        omega
      unfold g
      omega
    _ ≤ _ := sum_le_sum_of_subset (by
      intro j hj
      simp only [mem_Ico] at *
      omega)
