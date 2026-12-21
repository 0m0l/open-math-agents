import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
-- KNOWN. Mertens I, elementary smooth-number induction and a congruence count.
open scoped Classical
namespace OMALib.Mertens

open Real Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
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

/-- Mertens' first theorem, upper half, over the naturals. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
theorem sum_log_div_le_nat (N : ℕ) :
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
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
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
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a308728.lean#L25-L210 (via LTS Wiki)
theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

end OMALib.Mertens

namespace Smooth396
open Finset Nat OMALib.Mertens

def band (Y : ℕ) := primesLE (Y^2) \ primesLE Y

lemma inBand {Y p : ℕ} (hp : p ∈ band Y) : p.Prime ∧ Y < p ∧ p ≤ Y^2 := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hp
  obtain ⟨c,d⟩ := mem_primesLE.mp a
  exact ⟨d, lt_of_not_ge fun h => b (mem_primesLE.mpr ⟨h,d⟩), c⟩

lemma mass (Y : ℕ) (hy : 2 ≤ Y) (hl : 4*mertens1Const ≤ Real.log Y) :
    (1:ℝ)/4 ≤ ∑ p ∈ band Y, (1:ℝ)/p := by
  have h₁ := (abs_le.mp (abs_sum_log_div_sub_log_le_nat Y)).2
  have h₂ := (abs_le.mp (abs_sum_log_div_sub_log_le_nat (Y^2))).1
  have h₃ := sum_sdiff (f := fun p : ℕ => Real.log p / (p:ℝ))
    (primesLE_mono (show Y ≤ Y^2 by nlinarith))
  have he : Real.log (↑(Y^2 : ℕ) : ℝ) = 2 * Real.log Y := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  rw [he] at h₂
  have h₄ : (∑ p ∈ band Y, Real.log p / (p:ℝ)) ≤
      2 * Real.log Y * ∑ p ∈ band Y, (1:ℝ)/p := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_div_assoc, mul_one, ← he]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (inBand hp).1.pos)
      (by exact_mod_cast (inBand hp).2.2)) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.log Y from
    mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (show 1 < Y by omega))))
  unfold band at *
  linarith

noncomputable def good (M Y Z : ℕ) := (Icc 1 Z).filter fun n =>
  n.Coprime M ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Y^2

lemma small {M Y Z : ℕ} (hm : 0 < M) (hz : Z ≤ Y^2) :
    (1/(M:ℝ)) * Z ≤ (good M Y Z).card := by
  have h : (Z-1)/M+1 ≤ (good M Y Z).card ∨ Z = 0 := by
    by_cases h0 : Z = 0
    · exact Or.inr h0
    left
    rw [← card_range ((Z-1)/M+1)]
    apply card_le_card_of_injOn (fun i => M*i+1)
    · intro i hi
      have hi' := (le_div_iff_mul_le hm).mp (Nat.le_of_lt_succ (mem_range.mp hi))
      rw [mul_comm] at hi'
      change M*i+1 ∈ good M Y Z
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        (coprime_mul_left_add_left ..).mpr (coprime_one_left _),
        fun p _ hd => (le_of_dvd (by omega) hd).trans (by omega)⟩
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.succ.inj e)
  rcases h with h | rfl
  · rw [one_div, inv_mul_le_iff₀ (by positivity : (0:ℝ) < M)]
    exact_mod_cast (show Z ≤ M * (good M Y Z).card from
      le_trans (by have := Nat.lt_mul_div_succ (Z-1) hm; omega) (Nat.mul_le_mul_left M h))
  · simp

lemma multiplicity {Y n k : ℕ} (hy : 2 ≤ Y) (hn : 0 < n) (hk : n ≤ Y^k) :
    ((band Y).filter fun p => p ∣ n).card ≤ k := by
  let B := (band Y).filter fun p => p ∣ n
  have hsub : B ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_primeFactors.mpr ⟨(inBand a).1,b,hn.ne'⟩
  apply (Nat.pow_le_pow_iff_right (show 1 < Y by omega)).mp
  calc
    Y ^ B.card = ∏ _p ∈ B, Y := by simp
    _ ≤ ∏ p ∈ B, p := Finset.prod_le_prod' fun p hp => (inBand (mem_filter.mp hp).1).2.1.le
    _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod_of_subset_of_one_le' hsub
      fun p hp _ => (mem_primeFactors.mp hp).1.pos
    _ ≤ Y^k := (Nat.le_of_dvd hn (prod_primeFactors_dvd n)).trans hk

lemma count {M Y Z k : ℕ} (hm : 0 < M) (hmY : M ≤ Y) (hy : 2 ≤ Y) (hz : Z ≤ Y^k) :
    (∑ p ∈ band Y, ((good M Y (Z/p)).card : ℝ)) ≤
      k * ((good M Y Z).card : ℝ) := by
  calc
    _ ≤ ∑ p ∈ band Y, ∑ n ∈ good M Y Z, (if p ∣ n then (1:ℝ) else 0) := by
      refine sum_le_sum fun p hp => ?_
      rw [sum_boole]
      apply Nat.cast_le.mpr
      obtain ⟨pr,lo,up⟩ := inBand hp
      apply card_le_card_of_injOn (fun n => p*n)
      · intro n h
        obtain ⟨hn,hc,hs⟩ := mem_filter.mp h
        obtain ⟨h1,h2⟩ := mem_Icc.mp hn
        have cp := pr.coprime_iff_not_dvd.mpr (fun hd => by
          have := Nat.le_of_dvd hm hd; omega)
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pr.pos h1,
          by change p*n ≤ Z; rw [mul_comm]; exact (le_div_iff_mul_le pr.pos).mp h2⟩, cp.mul_left hc, ?_⟩,
          dvd_mul_right p n⟩
        intro r hr hd
        rcases hr.dvd_mul.mp hd with a|a
        · exact (Nat.le_of_dvd pr.pos a).trans up
        · exact hs r hr a
      · intro i _ j _ e
        exact Nat.eq_of_mul_eq_mul_left pr.pos e
    _ = ∑ n ∈ good M Y Z, ∑ p ∈ band Y, (if p ∣ n then (1:ℝ) else 0) := sum_comm
    _ ≤ ∑ _n ∈ good M Y Z, (k:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      rw [sum_boole]
      obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp hn).1
      exact Nat.cast_le.mpr (multiplicity hy a (b.trans hz))
    _ = _ := by simp [mul_comm]

lemma half {Z p : ℕ} (hp : 0 < p) (hz : p ≤ Z) :
    (Z:ℝ) / p / 2 ≤ ((Z/p : ℕ) : ℝ) := by
  have h : 1 ≤ Z/p := (le_div_iff_mul_le hp).mpr (by simpa)
  have h' : (1:ℝ) ≤ ((Z/p : ℕ) : ℝ) := by exact_mod_cast h
  linarith [real_div_sub_one_le_nat_div Z p hp]

lemma density (M k : ℕ) (hm : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ Y Z : ℕ, M ≤ Y → 2 ≤ Y → 4*mertens1Const ≤ Real.log Y →
      Z ≤ Y^k → c * Z ≤ (good M Y Z).card := by
  induction k with
  | zero =>
    refine ⟨1/M, by positivity, fun Y Z _ hy _ hz => small hm ?_⟩
    rw [pow_zero] at hz
    nlinarith
  | succ k ih =>
    obtain ⟨c,hc,ih⟩ := ih
    refine ⟨min (1/M) (c/8/(k+1 : ℝ)), by positivity, fun Y Z hmY hy hl hz => ?_⟩
    by_cases le : Z ≤ Y^2
    · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans (small hm le)
    have bound : c * Z / 8 ≤ (k+1 : ℝ) * (good M Y Z).card := by
      calc
        _ = (c * Z / 2) * (1/4) := by ring
        _ ≤ (c * Z / 2) * ∑ p ∈ band Y, (1:ℝ)/p :=
          mul_le_mul_of_nonneg_left (mass Y hy hl) (by positivity)
        _ ≤ ∑ p ∈ band Y, ((good M Y (Z/p)).card : ℝ) := by
          rw [Finset.mul_sum]
          refine sum_le_sum fun p hp => ?_
          obtain ⟨pr,lo,up⟩ := inBand hp
          have hdiv : Z/p ≤ Y^k := by
            apply Nat.le_of_mul_le_mul_right _ pr.pos
            exact (Nat.div_mul_le_self Z p).trans (hz.trans (by
              rw [pow_succ]; exact Nat.mul_le_mul_left _ lo.le))
          calc
            _ = c * ((Z:ℝ)/p/2) := by ring
            _ ≤ c * ((Z/p : ℕ) : ℝ) := mul_le_mul_of_nonneg_left
              (half pr.pos (by omega)) hc.le
            _ ≤ _ := ih Y (Z/p) hmY hy hl hdiv
        _ ≤ _ := by simpa only [Nat.cast_add, Nat.cast_one] using count hm hmY hy hz
    apply (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < k+1)]
    linarith

end Smooth396

open Finset Nat Smooth396 OMALib.Mertens

-- Adapt the modular multiplier argument from our earlier Erdos396 R6.H2.R1.H1.R1.H1.R1.H2.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro M j s hm hs
  obtain ⟨c,hc,hd⟩ := density M (4*s) hm
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp (4*mertens1Const))
  let L := max B (max 2 M)
  refine ⟨c / (4*M), by positivity, max (L^(2*s)) (2*(j+2)), fun T hT q hq hlow hu => ?_⟩
  let Y := nthRoot (2*s) T
  let X := nthRoot s T
  have hL : L ≤ Y := (le_nthRoot_iff (by omega : 2*s ≠ 0)).mpr (by omega)
  unfold L at hL
  have hy : 2 ≤ Y := by omega
  have hmY : M ≤ Y := by omega
  have hyX : Y^2 ≤ X := by
    apply (le_nthRoot_iff (by omega : s ≠ 0)).mpr
    rw [← pow_mul]
    exact pow_nthRoot_le (Or.inl (by omega))
  have hTY : T ≤ Y^(4*s) := by
    have ht : T < (Y+1)^(2*s) := (nthRoot_lt_iff (by omega : 2*s ≠ 0)).mp (lt_succ_self Y)
    rw [show 4*s = 2*(2*s) by ring, pow_mul]
    exact ht.le.trans (Nat.pow_le_pow_left (by nlinarith : Y+1 ≤ Y^2) _)
  have hl : 4*mertens1Const ≤ Real.log Y := by
    apply (Real.le_log_iff_exp_le (by positivity : (0:ℝ) < Y)).mpr
    exact hB.le.trans (by exact_mod_cast (show B ≤ Y by omega))
  change Y < q at hlow
  change q ≤ X at hu
  have h2q : 2*q ≤ T := by
    calc
      _ ≤ q^2 := by nlinarith
      _ ≤ X^2 := Nat.pow_le_pow_left hu _
      _ ≤ X^s := Nat.pow_le_pow_right (by omega) hs
      _ ≤ T := pow_nthRoot_le (Or.inl (by omega))
  let Z := T/(2*q)
  have db := hd Y Z hmY hy hl ((Nat.div_le_self T _).trans hTY)
  let n := fun t : ℕ => M * (t+1) - 1 - (j+1)
  let D := (range T).filter fun t => q ∣ n t ∧ 0 < n t ∧
      ∀ p : ℕ, p.Prime → p ∣ n t / q → p ≤ X
  have cp := hq.coprime_iff_not_dvd.mpr (show ¬q ∣ M from fun h => by
    have := Nat.le_of_dvd hm h; omega)
  have cover : (good M Y Z).card ≤ M * D.card := by
    rw [show M * D.card = ((range M) ×ˢ D).card by simp]
    apply card_le_card_of_surjOn (fun u : ℕ × ℕ => n u.2 / (u.1+1) / q)
    intro v hv
    obtain ⟨hv',cv,sv⟩ := mem_filter.mp hv
    obtain ⟨vpos,vle⟩ := mem_Icc.mp hv'
    have htv : 2*(q*v) ≤ T := by
      rw [← mul_assoc, mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mp vle
    let a := q*v+1+(j+1)
    obtain ⟨r,hr,hrm⟩ := exists_mul_mod_eq_of_coprime (M*a-a) (cp.mul_left cv) hm.ne'
    have hdiv : M ∣ q*v*(r+1)+1+(j+1) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [show q*v*(r+1)+1+(j+1) = q*v*r+a by unfold a; ring,
        Nat.add_mod, hrm, ← Nat.add_mod, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hm),
        Nat.mul_mod_right]
    obtain ⟨w,hw⟩ := hdiv
    have hwT : M*w ≤ M*T := calc
      _ = q*v*(r+1)+1+(j+1) := hw.symm
      _ ≤ M*(q*v) + M*(1+(j+1)) := by
        rw [mul_comm (q*v), add_assoc]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hr) (Nat.le_mul_of_pos_left _ hm)
      _ ≤ M*T := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have := Nat.le_of_mul_le_mul_left hwT hm
    cases w with
    | zero => simp at hw
    | succ t =>
      have he : n t = q*v*(r+1) := by unfold n; omega
      refine ⟨(r,t), mem_product.mpr ⟨mem_range.mpr hr, mem_filter.mpr
        ⟨mem_range.mpr (by omega), ?_⟩⟩, ?_⟩
      · rw [he, mul_assoc]
        refine ⟨dvd_mul_right _ _, Nat.mul_pos hq.pos (Nat.mul_pos vpos (Nat.succ_pos _)), ?_⟩
        rw [Nat.mul_div_cancel_left _ hq.pos]
        intro p hp hpd
        rcases hp.dvd_mul.mp hpd with h|h
        · exact (sv p hp h).trans hyX
        · have := Nat.le_of_dvd (by omega : 0 < r+1) h
          nlinarith
      · change n t / (r+1) / q = v
        rw [he, Nat.mul_div_cancel _ (by omega), Nat.mul_div_cancel_left _ hq.pos]
  have cq : (0:ℝ) < q := by exact_mod_cast hq.pos
  have cm : (0:ℝ) < M := by positivity
  have hhalf := half (by omega : 0 < 2*q) h2q
  rw [Nat.cast_mul, Nat.cast_ofNat] at hhalf
  have hcover : ((good M Y Z).card : ℝ) ≤ M * (D.card : ℝ) := by exact_mod_cast cover
  change c / (4*M) * T / q ≤ (D.card : ℝ)
  apply le_of_mul_le_mul_left _ cm
  calc
    _ = c * ((T:ℝ)/(2*q)/2) := by field_simp; ring
    _ ≤ c * Z := mul_le_mul_of_nonneg_left hhalf hc.le
    _ ≤ _ := db.trans hcover
