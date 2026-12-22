import FormalConjectures.ErdosProblems.«858»
import Mathlib

open Real
/-! The Mertens estimates are from @senamakel’s checked proof of Erdős 851.
Multiples of each admissible element with sufficiently rough cofactor form
pairwise disjoint sets. Their densities bound a logarithmically weighted
series, giving the desired limit by dominated convergence. -/

open scoped Classical

namespace M858

open Real Finset

lemma log_factorial_eq_sum (N : ℕ) :
    log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

lemma log_factorial_le (N : ℕ) : log (N.factorial : ℝ) ≤ N * log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← log_pow]
  apply log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

lemma log_factorial_ge (N : ℕ) : N * log N - N ≤ log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := log_le_log (by positivity) h
  rw [log_exp, log_div hNp.ne' hf.ne', log_pow] at h2
  linarith


lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, log p / p ≤ log N + log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, log_zero, zero_add]
    exact log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p - 1) ≤ log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, log p / p ≤ N * (log N + log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def ppc : ℝ := ∑' n : ℕ, log n / ((n : ℝ) * ((n : ℝ) - 1))

lemma sld_le (s : Finset ℕ) :
    ∑ p ∈ s, log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ ppc := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
lemma sum_log_div_ge_nat (N : ℕ) :
    log N - 1 - ppc ≤ ∑ p ∈ Nat.primesLE N, log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sld_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.one_lt.le)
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
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, log p / p +
        ∑ p ∈ Nat.primesLE N, log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sld_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (log N - 1 - ppc) ≤ N * ∑ p ∈ Nat.primesLE N, log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


lemma ppc_nn : 0 ≤ ppc := by
  have := sld_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def m1c : ℝ := log 4 + 1 + ppc

lemma asl_n (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, log p / p - log N| ≤ m1c := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := ppc_nn
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  rw [abs_le]; unfold m1c; constructor <;> linarith

lemma log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    log ⌊x⌋₊ ≤ log x ∧ log x ≤ log ⌊x⌋₊ + log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact log_le_log (by linarith) hle
  · rw [← log_mul (by linarith) (by norm_num)]
    apply log_le_log (by linarith)
    linarith

/-- **Mertens' first theorem.** For real `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ log 4 + log 2 + 1 + ppc`. -/
lemma abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p - log x| ≤ m1c + log 2 := by
  have h := asl_n ⌊x⌋₊
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x hx
  have h3 : 0 ≤ log 2 := log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' first theorem**, existential form. -/
lemma mertens1 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p - log x| ≤ C :=
  ⟨m1c + log 2, fun x hx => abs_sum_log_div_sub_log_le x (by linarith)⟩

lemma sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

lemma recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), log p / p) - ∑ p ∈ Nat.primesLE N, log p / p) /
        log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < log ((N + 1 : ℕ) : ℝ) :=
      log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
lemma abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (log b - log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : log b - log a = log (b / a) := (log_div hb.ne' ha.ne').symm
  have hup := log_le_sub_one_of_pos hq
  have hlo := one_sub_inv_le_log_of_pos hq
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

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - log (log N) -
    ((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N

lemma mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mG (N + 1) - mG N| ≤
      (m1c + 1) * (1 / log N - 1 / log ((N + 1 : ℕ) : ℝ)) := by
  set a := log N with ha_def
  set b := log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := log_pos (by linarith)
  have hab : a ≤ b := log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = log (((N + 1 : ℕ) : ℝ) / N) :=
      (log_div (by positivity) (by positivity)).symm
    have h2 := log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ m1c := asl_n N
  have hdiff : mG (N + 1) - mG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (log b - log a)) := by
    have e : mG (N + 1) - mG N =
        (F1 - F0) - (log b - log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (log b - log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (log b - log a)| := abs_add_le _ _
    _ ≤ m1c * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (m1c + 1) * (1 / a - 1 / b) := by ring

lemma abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mG N - mG 2| ≤ (m1c + 1) * (1 / log 2 - 1 / log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mG (n + 1) - mG 2|
        = |(mG (n + 1) - mG n) + (mG n - mG 2)| := by ring_nf
      _ ≤ |mG (n + 1) - mG n| + |mG n - mG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def m2nc : ℝ :=
  |mG 2| + (2 * m1c + 1) / log 2

lemma mertens1Const_nonneg : 0 ≤ m1c := by
  have := ppc_nn
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  unfold m1c; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ m2nc`. -/
lemma abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - log (log N)| ≤ m2nc := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlN : log 2 ≤ log N := log_le_log (by norm_num) hN2
  have hlN0 : 0 < log N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := asl_n N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - log (log N) =
      mG 2 + (mG N - mG 2) +
        ((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N := by
    rw [show mG 2 + (mG N - mG 2) = mG N by ring]
    unfold mG; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N| ≤
      m1c / log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ m1c / log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ m1c / log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (m1c + 1) * (1 / log 2 - 1 / log N) ≤
      (m1c + 1) / log 2 := by
    have : 0 ≤ 1 / log N := by positivity
    have : (m1c + 1) * (1 / log 2 - 1 / log N) ≤
        (m1c + 1) * (1 / log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (m1c + 1)]
    exact this
  have h3 : m2nc =
      |mG 2| + (m1c + 1) / log 2 + m1c / log 2 := by
    unfold m2nc; ring
  rw [h3]
  calc _ ≤ |mG 2 + (mG N - mG 2)| +
        |((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N| := abs_add_le _ _
    _ ≤ |mG 2| + |mG N - mG 2| +
        |((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

lemma log_log_floor_le (x : ℝ) (hx : 2 ≤ x) :
    log (log ⌊x⌋₊) ≤ log (log x) ∧
      log (log x) ≤ log (log ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : log 2 ≤ log ⌊x⌋₊ := log_le_log (by norm_num) hN2r
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlN0 : 0 < log ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x (by linarith)
  have hlx : 0 < log x := by linarith
  constructor
  · exact log_le_log hlN0 h1
  · have hq := log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [log_div hlx.ne' hlN0.ne'] at hq
    have : log x / log ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

/-- The constant in Mertens' second theorem over the reals. -/
noncomputable def m2c : ℝ := m2nc + 1

/-- **Mertens' second theorem.** For real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x| ≤ m2c`. -/
lemma asi_ll (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - log (log x)| ≤ m2c := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := abs_sum_inv_sub_log_log_le_nat ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := log_log_floor_le x hx
  unfold m2c
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' second theorem**, existential form. -/
lemma mertens2 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - log (log x)| ≤ C :=
  ⟨m2c, asi_ll⟩

lemma losi_b {p : ℕ} (hp : p.Prime) :
    -(1 / (p : ℝ)) - log p / ((p : ℝ) * ((p : ℝ) - 1)) / log 2 ≤
        log (1 - 1 / (p : ℝ)) ∧
      log (1 - 1 / (p : ℝ)) ≤ -(1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  constructor
  · have h := one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 - 1 / (p : ℝ))⁻¹ = -(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [e] at h
    have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hlp : log 2 ≤ log p := log_le_log (by norm_num) hp2
    have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        log p / ((p : ℝ) * ((p : ℝ) - 1)) / log 2 := by
      rw [div_div, div_le_div_iff₀ hden (by positivity)]
      nlinarith
    linarith
  · have h := log_le_sub_one_of_pos hpos
    linarith

/-- **Mertens' third theorem**, explicit form. For real `z ≥ 2`,
`exp (-c) / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ exp (m2c) / log z`
with `c = m2c + ppc / log 2`. -/
lemma prod_one_sub_inv_bounds (z : ℝ) (hz : 2 ≤ z) :
    exp (-(m2c + ppc / log 2)) / log z ≤
        ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ exp m2c / log z := by
  have hlz : 0 < log z := log_pos (by linarith)
  have hne : ∀ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    intro h; linarith
  have hPpos : 0 < ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hlogP := log_prod (s := Nat.primesLE ⌊z⌋₊) (f := fun p => (1 - 1 / (p : ℝ))) hne
  have hup : log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) ≤
      -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p := by
    rw [hlogP, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun p hp => (losi_b (Nat.mem_primesLE.mp hp).2).2
  have hlo : -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p - ppc / log 2 ≤
      log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) := by
    rw [hlogP]
    have hK := sld_le (Nat.primesLE ⌊z⌋₊)
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    have hK' : ∑ p ∈ Nat.primesLE ⌊z⌋₊, log p / ((p : ℝ) * ((p : ℝ) - 1)) / log 2 ≤
        ppc / log 2 := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hK hl2.le
    have hs := Finset.sum_le_sum (s := Nat.primesLE ⌊z⌋₊) fun p hp =>
      (losi_b (Nat.mem_primesLE.mp hp).2).1
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hs
    linarith
  have hM := asi_ll z hz
  rw [abs_le] at hM
  have hexp : ∀ t : ℝ, exp t / log z = exp (t - log (log z)) := by
    intro t
    rw [exp_sub, exp_log hlz]
  rw [hexp, hexp, ← exp_log hPpos]
  constructor
  · apply exp_le_exp.mpr; linarith [hM.1, hM.2]
  · apply exp_le_exp.mpr; linarith [hM.1, hM.2]

/-- **Mertens' third theorem**, existential form: there are constants `0 < c₁` and `c₂` with
`c₁ / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ c₂ / log z` for all real `z ≥ 2`. -/
lemma mertens3 : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℝ, 2 ≤ z →
    c₁ / log z ≤ ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ c₂ / log z :=
  ⟨_, _, exp_pos _, exp_pos _, prod_one_sub_inv_bounds⟩


end M858

namespace E858
open Filter Real Finset Asymptotics
open scoped Classical Topology

def period (a : ℕ) := (max 2 a).factorial

lemma exclusive {A : Set ℕ}
    (hadm : ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a)
    {a b u v : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hap : 0 < a) (hab : a < b)
    (hu : (period a).Coprime u) (hv : (period b).Coprime v) (he : a*u = b*v) : False := by
  have hcop : a.Coprime v := hv.coprime_dvd_left (Nat.dvd_factorial hap (hab.le.trans (le_max_right ..)))
  have hd : a ∣ b := hcop.dvd_of_dvd_mul_right (he ▸ Nat.dvd_mul_right a u)
  obtain ⟨t,ht⟩ := hd
  have ht1 : t ≠ 1 := by intro h; simp [h] at ht; omega
  have htu : t ∣ u := ⟨v, Nat.eq_of_mul_eq_mul_left hap (by simpa [ht,Nat.mul_assoc] using he)⟩
  have hp := Nat.minFac_prime ht1
  have hsmall := hadm a ha b hb t ht.symm
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hu
    (Nat.dvd_factorial hp.pos (hsmall.trans (le_max_right ..))) ((Nat.minFac_dvd _).trans htu))

def box (L m : ℕ) := range L ×ˢ ((range m).filter m.Coprime)
def value (a m : ℕ) (p : ℕ × ℕ) := a*(p.2+p.1*m)

lemma box_inj {a m L : ℕ} (ha : 0 < a) (hm : 0 < m) :
    Set.InjOn (value a m) (box L m) := by
  rintro ⟨i,r⟩ hp ⟨j,t⟩ hq he
  have hr := mem_range.mp (mem_filter.mp (mem_product.mp hp).2).1
  have ht := mem_range.mp (mem_filter.mp (mem_product.mp hq).2).1
  have he' := Nat.eq_of_mul_eq_mul_left ha he
  change r+i*m = t+j*m at he'
  have hrs := congrArg (· % m) he'
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht] at hrs
  subst t
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel he')) rfl

lemma packing {A : Set ℕ} (h0 : 0 ∉ A)
    (hadm : ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a*t=b → t.minFac ≤ a)
    (s : Finset ℕ) (hs : (s : Set ℕ) ⊆ A) :
    ∑ a ∈ s, ((period a).totient : ℝ) / ((a:ℝ)*period a) ≤ 1 := by
  classical
  let M := ∏ a ∈ s, a * period a
  have pos (a) (ha : a ∈ s) : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ hs ha))
  have mp : 0 < M := Finset.prod_pos (fun a ha => Nat.mul_pos (pos a ha) (Nat.factorial_pos _))
  let L (a : ℕ) := M/(a*period a)
  have units (a) (ha : a ∈ s) : L a*(a*period a) = M :=
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ ha)
  let part (a : ℕ) := (box (L a) (period a)).image (value a (period a))
  have sz (a) (ha : a ∈ s) : (part a).card = L a*(period a).totient := by
    dsimp only [part]
    rw [card_image_of_injOn (box_inj (L := L a) (m := period a) (pos a ha) (Nat.factorial_pos _)),box,card_product,card_range]
    rfl
  have sub (a) (ha : a ∈ s) : part a ⊆ range M := by
    rintro x hx
    obtain ⟨⟨i,r⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hr⟩ := mem_product.mp hp
    have hil := mem_range.mp hi
    have hrm := mem_range.mp (mem_filter.mp hr).1
    apply mem_range.mpr
    rw [← units a ha]
    change a*(r+i*period a) < _
    have hh : r+i*period a < L a*period a := calc
      _ < (i+1)*period a := by rw [Nat.add_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hil
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hh (pos a ha)
  have dis (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : Disjoint (part a) (part b) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨i,r⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨j,t⟩,hq,he⟩ := mem_image.mp hy
    have hr := (mem_filter.mp (mem_product.mp hp).2).2
    have ht := (mem_filter.mp (mem_product.mp hq).2).2
    exact exclusive hadm (hs ha) (hs hb) (pos a ha) hab
      ((Nat.coprime_add_mul_right_right _ _ _).mpr hr) ((Nat.coprime_add_mul_right_right _ _ _).mpr ht) he.symm
  have hh : ∑ a ∈ s, L a * (period a).totient ≤ M := by
    calc
      _ = ∑ a ∈ s, (part a).card := sum_congr rfl fun a ha => (sz a ha).symm
      _ = (s.biUnion part).card := (card_biUnion (fun a ha b hb hab =>
        (lt_or_gt_of_ne hab).elim (dis a b ha hb) (fun h => (dis b a hb ha h).symm))).symm
      _ ≤ (range M).card := card_le_card (biUnion_subset.mpr sub)
      _ = M := card_range _
  apply (le_of_mul_le_mul_right (a := (M:ℝ)) ?_ (by exact_mod_cast mp))
  rw [Finset.sum_mul,one_mul]
  calc
    _ = ∑ a ∈ s, (L a:ℝ) * (period a).totient := by
      apply Finset.sum_congr rfl
      intro a ha
      have h := congrArg (fun k : ℕ => (k:ℝ)) (units a ha).symm
      push_cast at h
      rw [h]
      have hden : (a:ℝ)*(period a) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (pos a ha) (Nat.factorial_pos _)).ne'
      rw [mul_comm (L a : ℝ), ← mul_assoc, div_mul_cancel₀ _ hden, mul_comm]
    _ ≤ M := by exact_mod_cast hh

private noncomputable def weight (n : ℕ) : ℝ := (1/(n:ℝ))/log (max 2 n : ℕ)
lemma logpos (n : ℕ) : 0 < log (max 2 n : ℕ) := by
  apply log_pos
  exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (le_max_left 2 n))
lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := div_nonneg (by positivity) (logpos n).le

lemma weights {A : Set ℕ} (h0 : 0 ∉ A)
    (hadm : ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a*t=b → t.minFac ≤ a) :
    Summable (A.indicator weight) := by
  classical
  obtain ⟨c,_,hc,_,h⟩ := M858.mertens3
  apply summable_of_sum_le (c := 1/c)
  · intro n
    by_cases hn : n ∈ A <;> simp [Set.indicator,hn,weight_nonneg]
  · intro s
    change (∑ n ∈ s, if n ∈ A then weight n else 0) ≤ _
    rw [← Finset.sum_filter]
    let T := s.filter (· ∈ A)
    have hT : (T:Set ℕ) ⊆ A := fun _ hx => (mem_filter.mp hx).2
    apply (le_div_iff₀ hc).mpr
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum (g := fun n => ((period n).totient:ℝ) / ((n:ℝ)*period n)) ?_)
      (packing h0 hadm T hT)
    intro n hn
    have hnp : 0 < n := Nat.pos_of_ne_zero (fun he => h0 (he ▸ hT hn))
    let z := max 2 n
    have hmn : 2 ≤ z := le_max_left .. 
    have hb := (h (z:ℝ) (by exact_mod_cast hmn)).1
    rw [Nat.floor_natCast] at hb
    have hpr : (period n).primeFactors = Nat.primesLE z := by
      ext p
      simp only [period,Nat.mem_primeFactors,Nat.mem_primesLE]
      constructor
      · rintro ⟨hp,hd,_⟩
        exact ⟨hp.dvd_factorial.mp hd,hp⟩
      · rintro ⟨hle,hp⟩
        exact ⟨hp,hp.dvd_factorial.mpr hle,Nat.factorial_ne_zero _⟩
    have he := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors (period n))
    push_cast at he
    rw [hpr] at he
    simp only [one_div] at hb
    have hnp' : 0 < (n:ℝ) := by exact_mod_cast hnp
    have hper : 0 < (period n:ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hl : 0 < log (z:ℝ) := logpos n
    rw [he]
    change (1/(n:ℝ)/log (z:ℝ))*c ≤ _
    calc
      _ = (c / log (z:ℝ)) / n := by ring
      _ ≤ _ / (n:ℝ) := div_le_div_of_nonneg_right hb hnp'.le
      _ = _ := by field_simp

end E858

open E858 Real Filter Finset Asymptotics
open scoped Topology Classical

theorem OMA.solution : type_of% @Erdos858.erdos_858.variants.infinite := by
  classical
  intro A _ h0 hadm
  let term (N n : ℕ) : ℝ := if n ∈ (Icc 1 N).filter (· ∈ A) then (1/(n:ℝ))/log N else 0
  have hlog : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have limit := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := term) (g := fun _ => (0:ℝ))
    (weights h0 hadm) (fun n => ?_) ?_
  · apply (isLittleO_iff_tendsto' ?_).mpr
    · apply (show Tendsto (fun N => ∑' n, term N n) atTop (𝓝 0) by simpa using limit).congr'
      apply Eventually.of_forall
      intro N
      change (∑' n, term N n) = (∑ n ∈ (Icc 1 N).filter (· ∈ A), (1:ℝ)/n) / log N
      rw [tsum_eq_sum (f := term N) (s := (Icc 1 N).filter (· ∈ A)) (fun n hn => by simp only [term,if_neg hn]),Finset.sum_div]
      exact sum_congr rfl fun n hn => by simp only [term,if_pos hn]
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
      exact fun he => False.elim ((log_pos (by exact_mod_cast (show 1 < N by omega))).ne' he)
  · by_cases hn : n ∈ A
    · have hp : 1 ≤ n := Nat.pos_of_ne_zero (fun h => h0 (h ▸ hn))
      apply ((tendsto_const_nhds (x := 1/(n:ℝ))).div_atTop hlog).congr'
      filter_upwards [eventually_ge_atTop n] with N hN
      simp [term,hn,hp,hN]
    · simpa [term,hn] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN n
    by_cases h : n ∈ (Icc 1 N).filter (· ∈ A)
    · obtain ⟨hb,ha⟩ := mem_filter.mp h
      have hn := (mem_Icc.mp hb).2
      have hl : log (max 2 n : ℕ) ≤ log N :=
        log_le_log (by positivity) (by exact_mod_cast max_le hN hn)
      have hlN := (logpos n).trans_le hl
      simp only [term,if_pos h,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (by positivity : 0 ≤ 1/(n:ℝ)) hlN.le),
        Set.indicator_of_mem ha,weight]
      exact div_le_div_of_nonneg_left (by positivity) (logpos n) hl
    · simp only [term,if_neg h,norm_zero]
      by_cases hn : n ∈ A <;> simp [Set.indicator,hn,weight_nonneg]
