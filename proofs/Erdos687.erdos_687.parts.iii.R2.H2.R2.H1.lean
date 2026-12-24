import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R2
import Mathlib

/-!
# Prime reciprocal bounds for Erdős 687, part III

The Mertens interval estimate bounds each sum by a logarithmic term and an error
that tends to zero. The logarithmic terms are `log (3 / 2)` and `log 2`.

The estimate is from @carterleffen's proof of
`Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H2`, which adapts the Mertens
lemmas from `Erdos16.erdos_16.variant.romanoff.R1.H1`.
-/

namespace Erdos687PrimeReciprocalBudgets

open Filter Finset Real

private lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _; simp

private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

private lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

private lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

private lemma log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith

private lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

private noncomputable def primePowerConst : ℝ :=
  ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

private lemma sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)

private lemma primePowerConst_nonneg : 0 ≤ primePowerConst := by
  simpa using sum_log_div_mul_sub_one_le ∅

private lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

private lemma sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := primePowerConst_nonneg; simp; linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

private noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

private lemma mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

private lemma abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

private lemma sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

private lemma recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp; ring
  · simp

private lemma abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

private noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

private lemma mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N
  set b := Real.log ((N + 1 : ℕ) : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast; rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]; ring
    rw [e, hstep]; field_simp; ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]; gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

private lemma abs_mertensG_sub_le_interval {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |mertensG B - mertensG A| ≤ (mertens1Const + 1) * (1 / Real.log A - 1 / Real.log B) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n (hA.trans hn)
    calc |mertensG (n + 1) - mertensG A|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG A)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG A| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring

private lemma sum_inv_sdiff_bound {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |(∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p) -
        (Real.log (Real.log B) - Real.log (Real.log A))| ≤
      (3 * mertens1Const + 1) / Real.log A := by
  have hsub : Nat.primesLE A ⊆ Nat.primesLE B := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hAB, hp.2⟩
  have hsum_eq : (∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p) =
      (∑ p ∈ Nat.primesLE B, (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE A, (1 : ℝ) / p := by
    have := Finset.sum_sdiff hsub (f := fun p : ℕ => (1 : ℝ) / p)
    linarith
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hABr : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hlA : 0 < Real.log A := Real.log_pos (by linarith)
  have hlAB : Real.log A ≤ Real.log B := Real.log_le_log (by linarith) hABr
  have hlB : 0 < Real.log B := lt_of_lt_of_le hlA hlAB
  have hC : 0 ≤ mertens1Const := mertens1Const_nonneg
  have hG := abs_mertensG_sub_le_interval hA hAB
  have hRA := abs_sum_log_div_sub_log_le_nat A
  have hRB := abs_sum_log_div_sub_log_le_nat B
  have hident : (∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p) -
      (Real.log (Real.log B) - Real.log (Real.log A)) =
      (mertensG B - mertensG A) +
      ((∑ p ∈ Nat.primesLE B, Real.log p / p) - Real.log B) / Real.log B -
      ((∑ p ∈ Nat.primesLE A, Real.log p / p) - Real.log A) / Real.log A := by
    rw [hsum_eq]; unfold mertensG; ring
  rw [hident]
  have h1 : |mertensG B - mertensG A| ≤ (mertens1Const + 1) / Real.log A := by
    refine hG.trans ?_
    have h0 : 0 ≤ 1 / Real.log B := by positivity
    have : (mertens1Const + 1) * (1 / Real.log A - 1 / Real.log B) ≤
        (mertens1Const + 1) * (1 / Real.log A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact this.trans_eq (by ring)
  have h2 : |((∑ p ∈ Nat.primesLE B, Real.log p / p) - Real.log B) / Real.log B| ≤
      mertens1Const / Real.log A := by
    rw [abs_div, abs_of_pos hlB]
    exact (div_le_div_of_nonneg_right hRB hlB.le).trans (div_le_div_of_nonneg_left hC hlA hlAB)
  have h3 : |((∑ p ∈ Nat.primesLE A, Real.log p / p) - Real.log A) / Real.log A| ≤
      mertens1Const / Real.log A := by
    rw [abs_div, abs_of_pos hlA]
    exact div_le_div_of_nonneg_right hRA hlA.le
  have htri : |(mertensG B - mertensG A) +
      ((∑ p ∈ Nat.primesLE B, Real.log p / p) - Real.log B) / Real.log B -
      ((∑ p ∈ Nat.primesLE A, Real.log p / p) - Real.log A) / Real.log A| ≤
      |mertensG B - mertensG A| +
      |((∑ p ∈ Nat.primesLE B, Real.log p / p) - Real.log B) / Real.log B| +
      |((∑ p ∈ Nat.primesLE A, Real.log p / p) - Real.log A) / Real.log A| := by
    have e1 := abs_add_le
      ((mertensG B - mertensG A) +
        ((∑ p ∈ Nat.primesLE B, Real.log p / p) - Real.log B) / Real.log B)
      (-(((∑ p ∈ Nat.primesLE A, Real.log p / p) - Real.log A) / Real.log A))
    have e2 := abs_add_le (mertensG B - mertensG A)
      (((∑ p ∈ Nat.primesLE B, Real.log p / p) - Real.log B) / Real.log B)
    rw [← sub_eq_add_neg, abs_neg] at e1
    linarith
  have hcomb : (mertens1Const + 1) / Real.log A + mertens1Const / Real.log A +
      mertens1Const / Real.log A = (3 * mertens1Const + 1) / Real.log A := by ring
  linarith


private lemma reciprocal_upper {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹) ≤
      log (log b) - log (log a) + (3 * mertens1Const + 1) / log a := by
  have hset : (Ioc a b).filter Nat.Prime = Nat.primesLE b \ Nat.primesLE a := by
    ext p
    rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hap, hpb⟩, hp⟩
      exact ⟨⟨hpb, hp⟩, fun h => (not_le_of_gt hap) h.1⟩
    · rintro ⟨⟨hpb, hp⟩, hn⟩
      exact ⟨⟨lt_of_not_ge (fun hpa => hn ⟨hpa, hp⟩), hpb⟩, hp⟩
  rw [hset]
  have h := (le_abs_self _).trans (sum_inv_sdiff_bound ha hab)
  simp only [one_div] at h
  linarith

private lemma log_pow_two (a j : ℕ) :
    log ((2 ^ (a * j) : ℕ) : ℝ) = (a : ℝ) * j * log 2 := by
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  ring

private lemma log_log_gap {a b j : ℕ} (ha : 0 < a) (hb : 0 < b) (hj : 0 < j) :
    log (log ((2 ^ (b * j) : ℕ) : ℝ)) - log (log ((2 ^ (a * j) : ℕ) : ℝ)) =
      log ((b : ℝ) / a) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  rw [log_pow_two, log_pow_two, ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

private lemma power_budget {a b j : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) (hj : 0 < j)
    (herr : 200 * (3 * mertens1Const + 1) ≤ 4 * (j : ℝ) * log 2) :
    (∑ p ∈ (Ioc (2 ^ (a * j)) (2 ^ (b * j))).filter Nat.Prime, (p : ℝ)⁻¹) ≤
      log ((b : ℝ) / a) + 1 / 200 := by
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hmin : (2 : ℕ) ≤ 2 ^ (a * j) := by
    calc
      (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_pos (by omega) hj)
  have hpow : (2 : ℕ) ^ (a * j) ≤ 2 ^ (b * j) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right j hab)
  refine (reciprocal_upper hmin hpow).trans ?_
  rw [log_log_gap (by omega) (by omega) hj, log_pow_two]
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity)]
  have hmono : 4 * (j : ℝ) * log 2 ≤ (a : ℝ) * j * log 2 := by gcongr
  linarith [herr.trans hmono]

private theorem budgets :
    ∀ᶠ j : ℕ in atTop,
      (∑ p ∈ (Ioc (2 ^ (4 * j)) (2 ^ (6 * j))).filter Nat.Prime, (p : ℝ)⁻¹) ≤ 1 / 2 ∧
      ∀ x : ℕ, x ≤ 2 ^ (12 * j) →
        (∑ p ∈ (Ioc (2 ^ (6 * j)) x).filter Nat.Prime, (p : ℝ)⁻¹) ≤ 7 / 10 := by
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge (200 * (3 * mertens1Const + 1) / (4 * log 2))
  rw [div_le_iff₀ (by positivity)] at hN
  have hsmall : log ((6 : ℝ) / 4) < 9 / 20 := by
    apply (log_lt_iff_lt_exp (by norm_num)).2
    refine lt_of_lt_of_le ?_ (quadratic_le_exp_of_nonneg (by norm_num : 0 ≤ (9 : ℝ) / 20))
    norm_num
  filter_upwards [eventually_ge_atTop (max N 1)] with j hj
  have hjpos : 0 < j := (le_max_right N 1).trans hj
  have hNj : (N : ℝ) ≤ j := by exact_mod_cast (le_max_left N 1).trans hj
  have herr : 200 * (3 * mertens1Const + 1) ≤ 4 * (j : ℝ) * log 2 := by
    calc
      _ ≤ (N : ℝ) * (4 * log 2) := hN
      _ ≤ (j : ℝ) * (4 * log 2) := mul_le_mul_of_nonneg_right hNj (by positivity)
      _ = _ := by ring
  constructor
  · have h := power_budget (a := 4) (b := 6) (by decide) (by decide) hjpos herr
    linarith
  · intro x hx
    have h := power_budget (a := 6) (b := 12) (by decide) (by decide) hjpos herr
    have hlog : log ((12 : ℝ) / 6) < 0.6931471808 := by
      have heq : (12 : ℝ) / 6 = 2 := by norm_num
      rw [heq]
      exact Real.log_two_lt_d9
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      (fun p _ _ => by positivity)).trans (h.trans ?_)
    · simp only [mem_filter, mem_Ioc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hx⟩, hp.2⟩
    · linarith

end Erdos687PrimeReciprocalBudgets

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R2.H1 :=
  Erdos687PrimeReciprocalBudgets.budgets
