import OMAStatements.S_oeis_a129364

open Finset OMA.S_oeis_a129364

private lemma divisor_term (n : ℕ) : A066841 (n + 1) =
    ∏ k ∈ Icc 1 n, (if k ∣ n + 1 then ((n + 1) / k) ^ k else 1) := by
  have flip : A066841 (n + 1) = ∏ d ∈ (n + 1).divisors, ((n + 1) / d) ^ d := by
    rw [A066841, ← Nat.prod_div_divisors _ (fun d => d ^ ((n + 1) / d))]
    exact prod_congr rfl fun d hd => by
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)]
  rw [flip, Nat.divisors, Ico_add_one_right_eq_Icc, prod_filter,
    prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
  simp

/-- Regroup the factors by the denominators in the divisor product. -/
private lemma factorial_form (n : ℕ) : a n = ∏ k ∈ Icc 1 n, (n / k).factorial ^ k := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    have h : 1 ≤ n + 1 := by omega
    rw [a, prod_Icc_succ_top h, ← a, ih, divisor_term, prod_Icc_succ_top h]
    simp only [Nat.div_self (by omega : 0 < n + 1), Nat.factorial_one, one_pow, mul_one]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    by_cases hk : k ∣ n + 1
    · simp [hk, Nat.succ_div_of_dvd hk, Nat.factorial_succ, mul_pow, mul_comm]
    · simp [hk, Nat.succ_div_of_not_dvd hk]

private lemma inner (n m : ℕ) (hm : m ≤ n) : ∑ k ∈ Icc 1 n, k * (m / k) ≤ m * m := by
  have h : (Icc 1 n).filter (fun k => k ≤ m) = Icc 1 m := by ext; simp; omega
  calc _ ≤ ∑ k ∈ Icc 1 n, (if k ≤ m then m else 0) := by
          apply sum_le_sum
          intro k _
          split_ifs with hk
          · exact Nat.mul_div_le _ _
          · simp [Nat.div_eq_of_lt (by omega : m < k)]
       _ = _ := by rw [← sum_filter, h]; simp

/-- Legendre counts the contribution of each power of the prime to the factorials. -/
private lemma lhs (n p : ℕ) (hp : p.Prime) :
    (a n).factorization p ≤ ∑ i ∈ Ico 1 (n + 1), (n / p ^ i) * (n / p ^ i) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [factorial_form, Nat.factorization_prod_apply (fun k _ => pow_ne_zero _ (Nat.factorial_ne_zero _))]
  have val (k : ℕ) : ((n / k).factorial ^ k).factorization p =
      ∑ i ∈ Ico 1 (n + 1), k * (n / p ^ i / k) := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_def _ hp,
      padicValNat_factorial (show Nat.log p (n / k) < n + 1 from
        Nat.lt_succ_of_le ((Nat.log_le_self _ _).trans (Nat.div_le_self _ _))), mul_sum]
    exact sum_congr rfl fun i _ => by rw [Nat.div_right_comm]
  simp_rw [val]
  rw [sum_comm]
  exact sum_le_sum fun i _ => inner _ _ (Nat.div_le_self _ _)

private lemma multiples (n q c : ℕ) :
    ∑ k ∈ Icc 1 n, (if q ∣ k then c else 0) = (n / q) * c := by
  rw [show Icc 1 n = Ioc 0 n from Icc_succ_left_eq_Ioc _ _, ← sum_filter, sum_const,
    smul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

/-- Each common prime power contributes one to the valuation of the gcd. -/
private lemma common (p j k b : ℕ) (hp : p.Prime) (hj : 0 < j) :
    ∑ i ∈ Ico 1 b, (if p ^ i ∣ j ∧ p ^ i ∣ k then 1 else 0) ≤ (Nat.gcd j k).factorization p := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  refine le_trans (card_le_card (t := Icc 1 ((Nat.gcd j k).factorization p)) ?_) (by simp)
  intro i hi
  obtain ⟨hi, h₁, h₂⟩ := mem_filter.mp hi
  exact mem_Icc.mpr ⟨(mem_Ico.mp hi).1,
    (hp.pow_dvd_iff_le_factorization (Nat.gcd_pos_of_pos_left k hj).ne').mp (Nat.dvd_gcd h₁ h₂)⟩

private lemma gcd_ne {j n : ℕ} (hj : j ∈ Icc 1 n) (k : ℕ) : Nat.gcd j k ≠ 0 :=
  (Nat.gcd_pos_of_pos_left k (mem_Icc.mp hj).1).ne'

private lemma rhs (n p : ℕ) (hp : p.Prime) :
    ∑ i ∈ Ico 1 (n + 1), (n / p ^ i) * (n / p ^ i) ≤ (A092287 n).factorization p := by
  -- The square counts ordered pairs of multiples of q in the interval.
  have square (q : ℕ) : (n / q) * (n / q) =
      ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n, (if q ∣ j ∧ q ∣ k then 1 else 0) := by
    rw [← multiples n q (n / q)]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : q ∣ j
    · simp only [h, true_and, if_true]
      rw [multiples, mul_one]
    · simp [h]
  simp_rw [square]
  rw [sum_comm, A092287, Nat.factorization_prod_apply (fun j hj => prod_ne_zero_iff.mpr fun k _ => gcd_ne hj k)]
  apply sum_le_sum
  intro j hj
  rw [sum_comm, Nat.factorization_prod_apply (fun k _ => gcd_ne hj k)]
  exact sum_le_sum fun k _ => common p j k _ hp (mem_Icc.mp hj).1

theorem OMA.solution : type_of% @OMA.S_oeis_a129364.main := by
  intro n _
  have ha : a n ≠ 0 := by rw [factorial_form]; positivity
  have hb : A092287 n ≠ 0 := prod_ne_zero_iff.mpr fun j hj =>
    prod_ne_zero_iff.mpr fun k _ => gcd_ne hj k
  rw [← Nat.factorization_le_iff_dvd ha hb]
  intro p
  by_cases hp : p.Prime
  · exact (lhs n p hp).trans (rhs n p hp)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
