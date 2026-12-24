import OMAReductions.R_Erdos396_erdos_396_R7_H2_R2

private lemma sum_Icc_one_succ (L : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 (L + 1), f j = f 1 + ∑ k ∈ Finset.Icc 1 L, f (k + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
    ring

private lemma legendre_digits (p : ℕ) (hp : 1 < p) :
    ∀ m : ℕ, (p - 1) * (∑ j ∈ Finset.Icc 1 (Nat.log p m), m / p ^ j) + (Nat.digits p m).sum = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · by_cases hmp : m < p
      · have hlog : Nat.log p m = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hmp)
        have hdig : Nat.digits p m = [m] := Nat.digits_of_lt p m hm0 hmp
        rw [hlog, hdig]
        simp
      · have hpm : p ≤ m := Nat.le_of_not_lt hmp
        have hdiv_lt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp
        have hlog_pos : 0 < Nat.log p m := Nat.log_pos hp hpm
        have hlog_div : Nat.log p m = Nat.log p (m / p) + 1 := by
          have h := Nat.log_div_base p m
          omega
        have hdig : (Nat.digits p m).sum = m % p + (Nat.digits p (m / p)).sum := by
          rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hm0), List.sum_cons]
        have hsum : ∑ j ∈ Finset.Icc 1 (Nat.log p m), m / p ^ j =
            m / p + ∑ k ∈ Finset.Icc 1 (Nat.log p (m / p)), (m / p) / p ^ k := by
          rw [hlog_div, sum_Icc_one_succ]
          simp only [pow_one]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_succ', Nat.div_div_eq_div_mul]
        have ih_div := ih (m / p) hdiv_lt
        have hmod := Nat.div_add_mod m p
        rw [hsum, hdig]
        zify [show 1 ≤ p by omega] at ih_div ⊢
        nlinarith

private lemma div_two_mul_eq (n d : ℕ) (hd : 0 < d) :
    (2 * n) / d = 2 * (n / d) + (if d ≤ 2 * (n % d) then 1 else 0) := by
  have hdiv := Nat.div_add_mod n d
  have hmod := Nat.mod_lt n hd
  by_cases h : d ≤ 2 * (n % d)
  · rw [if_pos h]
    have hle : (2 * (n / d) + 1) * d ≤ 2 * n := by
      have : (2 * (n / d) + 1) * d = 2 * (d * (n / d)) + d := by ring
      omega
    have hlt : 2 * n < (2 * (n / d) + 1 + 1) * d := by
      have : (2 * (n / d) + 1 + 1) * d = 2 * (d * (n / d)) + 2 * d := by ring
      omega
    have h1 : 2 * (n / d) + 1 ≤ (2 * n) / d := (Nat.le_div_iff_mul_le hd).mpr hle
    have h2 : (2 * n) / d < 2 * (n / d) + 1 + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hlt
    omega
  · rw [if_neg h]
    have hle : 2 * (n / d) * d ≤ 2 * n := by
      have : 2 * (n / d) * d = 2 * (d * (n / d)) := by ring
      omega
    have hlt : 2 * n < (2 * (n / d) + 1) * d := by
      have : (2 * (n / d) + 1) * d = 2 * (d * (n / d)) + d := by ring
      omega
    have h1 : 2 * (n / d) ≤ (2 * n) / d := (Nat.le_div_iff_mul_le hd).mpr hle
    have h2 : (2 * n) / d < 2 * (n / d) + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hlt
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R2.H1 := by
  intro p n hp
  have hp1 : 1 < p := hp.one_lt
  have h2n := legendre_digits p hp1 (2 * n)
  have hn := legendre_digits p hp1 n
  have hlog_le : Nat.log p n ≤ Nat.log p (2 * n) := Nat.log_mono_right (by omega)
  have hsum_ext : ∑ j ∈ Finset.Icc 1 (Nat.log p n), n / p ^ j =
      ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), n / p ^ j := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hlog_le) fun j hj1 hj2 => ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hj1 hj2
    have hlt : Nat.log p n < j := hj2 hj1.1
    exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp1 hlt)
  have hsplit : ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), (2 * n) / p ^ j =
      2 * (∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), n / p ^ j) +
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    have hcongr : ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), (2 * n) / p ^ j =
        ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)),
          (2 * (n / p ^ j) + (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact div_two_mul_eq n (p ^ j) (pow_pos hp.pos j)
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_filter]
  rw [hsum_ext] at hn
  rw [hsplit] at h2n
  linarith
