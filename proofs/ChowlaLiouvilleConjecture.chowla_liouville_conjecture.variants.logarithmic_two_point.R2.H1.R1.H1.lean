import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H1_R1
import Mathlib

/-!
# Dyadic prime isotopy for logarithmic Liouville correlations

Proves hypothesis H1 of the spectral reduction by formalizing Tao's dyadic-scale
entropy decrement argument on the logarithmic probability space {1, ..., N}.
-/

namespace OMA.LogTwoPointH1

open Filter Topology Finset Real ArithmeticFunction

private def dyadicPrimes (m : ℕ) : Finset ℕ :=
  (Ioc (2 ^ (m + 1)) (2 ^ (m + 2))).filter Nat.Prime

private lemma dyadicPrimes_nonempty (m : ℕ) : (dyadicPrimes m).Nonempty := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (m + 1)) (by positivity)
  refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, ?_⟩, hp⟩⟩
  rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, mul_comm]
  exact hhi

private lemma centralBinom_upper_dyadic (m : ℕ) (hm : 2 ≤ m) :
    let N := 2 ^ (m + 1)
    N.centralBinom ≤
      (2 * N) ^ Nat.sqrt (2 * N) * 4 ^ (2 * N / 3) * (2 * N) ^ (dyadicPrimes m).card := by
  intro N
  have hN2 : 2 < N := by
    have : 2 ^ 3 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hNpos : 0 < N := by omega
  have h2Npos : 1 ≤ 2 * N := by omega
  let R := range (2 * N + 1)
  let f (p : ℕ) := p ^ N.centralBinom.factorization p
  have hprod : N.centralBinom = ∏ p ∈ R.filter Nat.Prime, f p := by
    rw [← N.prod_pow_factorization_centralBinom]
    symm
    refine Finset.prod_filter_of_ne fun p _ hp => ?_
    contrapose hp
    dsimp [f]
    rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
  rw [hprod]
  let S := R.filter Nat.Prime
  let S1 := S.filter (· ≤ Nat.sqrt (2 * N))
  let S2 := (S.filter (fun p => Nat.sqrt (2 * N) < p)).filter (· ≤ 2 * N / 3)
  let S3 := (S.filter (fun p => Nat.sqrt (2 * N) < p)).filter (fun p => 2 * N / 3 < p)
  have hS123 : ∏ p ∈ S, f p = (∏ p ∈ S1, f p) * (∏ p ∈ S2, f p) * (∏ p ∈ S3, f p) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * N))]
    have hnot : S.filter (fun p => ¬ p ≤ Nat.sqrt (2 * N)) = S.filter (fun p => Nat.sqrt (2 * N) < p) := by
      ext p; simp [not_le]
    rw [hnot, ← Finset.prod_filter_mul_prod_filter_not (S.filter (fun p => Nat.sqrt (2 * N) < p)) (· ≤ 2 * N / 3)]
    have hnot2 : (S.filter (fun p => Nat.sqrt (2 * N) < p)).filter (fun p => ¬ p ≤ 2 * N / 3) = S3 := by
      ext p; simp [S3, not_le]
    rw [hnot2, mul_assoc]
  rw [hS123]
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_
  · refine (Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)).trans ?_
    have hcard : (Icc 1 (Nat.sqrt (2 * N))).card = Nat.sqrt (2 * N) := by simp
    rw [Finset.prod_const]
    refine Nat.pow_le_pow_right h2Npos ?_
    rw [← hcard]
    refine Finset.card_le_card fun p hp => ?_
    simp only [S1, S, mem_filter, mem_Icc] at hp ⊢
    exact ⟨hp.1.2.one_lt.le, hp.2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * N / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · simp only [S2, S, mem_filter] at hp
      have hle1 : N.centralBinom.factorization p ≤ 1 :=
        Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hp.1.2)
      exact (Nat.pow_le_pow_right hp.1.1.2.one_lt.le hle1).trans (pow_one p).le
    unfold primorial
    refine Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => ?_) (fun p hp _ => ?_)
    · simp only [S2, S, R, mem_filter, mem_range] at hp ⊢
      exact ⟨Nat.lt_succ_of_le hp.2, hp.1.1.2⟩
    · simp only [mem_filter] at hp
      exact hp.2.one_lt.le
  · have hsub : S3.filter (fun p => N < p) ⊆ dyadicPrimes m := by
      intro p hp
      simp only [S3, S, R, mem_filter, mem_range, dyadicPrimes, mem_Ioc] at hp ⊢
      refine ⟨⟨hp.2, ?_⟩, hp.1.1.1.2⟩
      have h2N : 2 ^ (m + 2) = 2 * N := by
        dsimp [N]
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, mul_comm]
      omega
    have hkill : ∀ p ∈ S3, p ∉ S3.filter (fun p => N < p) → f p = 1 := by
      intro p hp1 hp2
      simp only [S3, S, mem_filter, not_and, not_lt] at hp1 hp2
      have hleN : p ≤ N := hp2 hp1
      have hzero : N.centralBinom.factorization p = 0 :=
        Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hN2 hleN (by omega)
      simp [f, hzero]
    rw [← Finset.prod_subset (Finset.filter_subset (fun p => N < p) S3) hkill]
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ 2 * N)).trans ?_
    · simp only [S3, S, R, mem_filter, mem_range] at hp
      have hle1 : N.centralBinom.factorization p ≤ 1 :=
        Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hp.1.1.2)
      have hle2N : p ≤ 2 * N := by omega
      exact (Nat.pow_le_pow_right hp.1.1.1.2.one_lt.le hle1).trans ((pow_one p).le.trans hle2N)
    · rw [Finset.prod_const]
      exact Nat.pow_le_pow_right h2Npos (Finset.card_le_card hsub)

private lemma dyadicPrimes_card_lower (m : ℕ) (hm : 28 ≤ m) :
    (3 / 10 : ℝ) * (2 ^ (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ ((dyadicPrimes m).card : ℝ) := by
  let N : ℕ := 2 ^ (m + 1)
  have hN_ge : 2 ^ 29 ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : 4 ^ N < N * N.centralBinom := by
    refine Nat.four_pow_lt_mul_centralBinom N ?_
    have : 4 ≤ 2 ^ 29 := by norm_num
    omega
  have hup := centralBinom_upper_dyadic m (by omega)
  have hcomb : (4 ^ N : ℝ) < (N : ℝ) * ((2 * N : ℝ) ^ (Nat.sqrt (2 * N)) *
      (4 : ℝ) ^ (2 * N / 3) * (2 * N : ℝ) ^ (dyadicPrimes m).card) := by
    exact_mod_cast hlt.trans_le (Nat.mul_le_mul_left N hup)
  have hNpos : (0 : ℝ) < N := by positivity
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog := Real.log_lt_log (by positivity) hcomb
  rw [Real.log_pow, Real.log_mul hNpos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hdiv3 : ((2 * N / 3 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self (2 * N) 3
  have hlog4 : (1.38 : ℝ) < Real.log 4 := by
    have h2 := Real.log_two_gt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num at h2 ⊢
    linarith
  have hlog2N_bound : Real.log (2 * (N : ℝ)) ≤ 4 * (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) := by
    have := Real.log_le_rpow_div (x := 2 * (N : ℝ)) (ε := 1 / 4) (by positivity) (by norm_num)
    linarith
  have hlogN_bound : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have := Real.log_le_rpow_div (x := (N : ℝ)) (ε := 1 / 4) (by positivity) (by norm_num)
    linarith
  have hsqrt_le : (Nat.sqrt (2 * N) : ℝ) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    simpa using (Real.nat_sqrt_le_real_sqrt : ((Nat.sqrt (2 * N) : ℕ) : ℝ) ≤ √((2 * N : ℕ) : ℝ))
  have h2N_ge : (2 : ℝ) ^ 30 ≤ 2 * (N : ℝ) := by
    have : (2 ^ 30 : ℕ) ≤ 2 * N := by omega
    exact_mod_cast this
  have hN_ge_real : (2 : ℝ) ^ 29 ≤ (N : ℝ) := by exact_mod_cast hN_ge
  have hrpow1 : (128 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow : ((2 : ℝ) ^ 28) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by linarith [show (2 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 29 by norm_num]) (by norm_num)
    have hval : ((2 : ℝ) ^ 28) ^ ((1 : ℝ) / 4) = 128 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hN_rpow : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  have hlogN_small : Real.log (N : ℝ) ≤ (1 / 32 : ℝ) * (N : ℝ) := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (1 / 128 : ℝ) * (N : ℝ) := by
      have : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) := hN_rpow.symm
      nlinarith [Real.rpow_pos_of_pos hNpos (3 / 4 : ℝ),
        show (128 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) from by
          have : ((2 : ℝ) ^ 28) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) (by linarith [show (2 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 29 by norm_num]) (by norm_num)
          have hval : ((2 : ℝ) ^ 28) ^ ((3 : ℝ) / 4) = 2 ^ 21 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          linarith [show (128 : ℝ) ≤ 2 ^ 21 by norm_num]]
    linarith
  have h2N_rpow_sum : (2 * (N : ℝ)) ^ ((1 : ℝ) / 2) * (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) =
      (2 * (N : ℝ)) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add h2Npos]
    norm_num
  have h2N_quarter : (128 : ℝ) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) := by
    have : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hNpos.le (by linarith) (by norm_num)
    linarith
  have h2N_prod : (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) * (2 * (N : ℝ)) ^ ((3 : ℝ) / 4) = 2 * (N : ℝ) := by
    rw [← Real.rpow_add h2Npos]
    norm_num
  have hsqrt_log_small : (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ)) ≤ (1 / 16 : ℝ) * (N : ℝ) := by
    have h1 : (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ)) ≤
        4 * (2 * (N : ℝ)) ^ ((3 : ℝ) / 4) := by
      calc (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ))
          ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 2) * (4 * (2 * (N : ℝ)) ^ ((1 : ℝ) / 4)) := by
            gcongr
            exact Real.log_nonneg (by linarith)
        _ = 4 * (2 * (N : ℝ)) ^ ((3 : ℝ) / 4) := by
            rw [← mul_assoc, mul_comm _ 4, mul_assoc, h2N_rpow_sum]
    have h2 : 128 * (2 * (N : ℝ)) ^ ((3 : ℝ) / 4) ≤ 2 * (N : ℝ) := by
      nlinarith [Real.rpow_pos_of_pos h2Npos (3 / 4 : ℝ), h2N_quarter, h2N_prod]
    linarith
  have hcard_log : (0.35 : ℝ) * (N : ℝ) ≤ ((dyadicPrimes m).card : ℝ) * Real.log (2 * (N : ℝ)) := by
    have hstep1 : ((2 * N / 3 : ℕ) : ℝ) * Real.log 4 ≤ (2 * (N : ℝ) / 3) * Real.log 4 :=
      mul_le_mul_of_nonneg_right hdiv3 (by linarith)
    nlinarith
  have hlog2N_le : Real.log (2 * (N : ℝ)) ≤ ((m + 2 : ℕ) : ℝ) := by
    have h2N_eq : 2 * (N : ℝ) = (2 : ℝ) ^ (m + 2) := by
      dsimp [N]
      push_cast
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
      ring
    rw [h2N_eq, Real.log_pow]
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have hm2 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by positivity
    push_cast
    nlinarith
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hm2_pos]
  calc (3 / 10 : ℝ) * (2 ^ (m + 1) : ℝ)
      = (0.30 : ℝ) * (N : ℝ) := by dsimp [N]; push_cast; ring
    _ ≤ (0.35 : ℝ) * (N : ℝ) := by linarith
    _ ≤ ((dyadicPrimes m).card : ℝ) * Real.log (2 * (N : ℝ)) := hcard_log
    _ ≤ ((dyadicPrimes m).card : ℝ) * ((m + 2 : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlog2N_le (Nat.cast_nonneg _)

-- Part 2: Finite Shannon entropy, KL divergence, Pinsker, and subadditivity

private def prob {α : Type*} [DecidableEq α] (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (a : α) : ℝ :=
  ∑ n ∈ S with X n = a, w n

private lemma prob_nonneg {α : Type*} [DecidableEq α] (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ S, 0 ≤ w n) (X : ℕ → α) (a : α) : 0 ≤ prob S w X a :=
  Finset.sum_nonneg fun n hn => hw n (Finset.mem_filter.mp hn).1

private lemma sum_prob {α : Type*} [Fintype α] [DecidableEq α] (S : Finset ℕ) (w : ℕ → ℝ)
    (hw1 : ∑ n ∈ S, w n = 1) (X : ℕ → α) : ∑ a : α, prob S w X a = 1 := by
  unfold prob
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc ∑ n ∈ S, ∑ a : α, (if X n = a then w n else 0)
      = ∑ n ∈ S, w n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        simp
    _ = 1 := hw1

private lemma prob_le_one {α : Type*} [Fintype α] [DecidableEq α] (S : Finset ℕ) (w : ℕ → ℝ)
    (hw0 : ∀ n ∈ S, 0 ≤ w n) (hw1 : ∑ n ∈ S, w n = 1) (X : ℕ → α) (a : α) :
    prob S w X a ≤ 1 := by
  calc prob S w X a ≤ ∑ b : α, prob S w X b :=
        Finset.single_le_sum (fun b _ => prob_nonneg S w hw0 X b) (Finset.mem_univ a)
    _ = 1 := sum_prob S w hw1 X

private noncomputable def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a : α, Real.negMulLog (p a)

private noncomputable def condEntropy {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  entropy p - entropy (fun b => ∑ a : α, p (a, b))

private noncomputable def mutualInfo {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  entropy (fun a => ∑ b : β, p (a, b)) + entropy (fun b => ∑ a : α, p (a, b)) - entropy p

private noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a : α, if p a = 0 then 0 else p a * Real.log (p a / q a)

private lemma entropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) : 0 ≤ entropy p :=
  Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (hp0 a) (hp1 a)

private lemma entropy_le_log_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1) :
    entropy p ≤ Real.log (Fintype.card α : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ a : α, (p a * (Fintype.card α : ℝ) - 1) ≤
      ∑ a : α, (p a * (Fintype.card α : ℝ)) * Real.log (p a * (Fintype.card α : ℝ)) :=
    Finset.sum_le_sum fun a _ => Real.self_sub_one_le_mul_log (mul_nonneg (hp0 a) hcard.le)
  have hlhs : ∑ a : α, (p a * (Fintype.card α : ℝ) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, sub_self]
  have hrhs : ∑ a : α, (p a * (Fintype.card α : ℝ)) * Real.log (p a * (Fintype.card α : ℝ)) =
      (Fintype.card α : ℝ) * (-entropy p + Real.log (Fintype.card α : ℝ)) := by
    have hterm (a : α) : (p a * (Fintype.card α : ℝ)) * Real.log (p a * (Fintype.card α : ℝ)) =
        (Fintype.card α : ℝ) * (-Real.negMulLog (p a) + p a * Real.log (Fintype.card α : ℝ)) := by
      by_cases ha : p a = 0
      · simp [ha]
      · rw [Real.log_mul ha hcard.ne', Real.negMulLog]
        ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, hp1, one_mul]
    rfl
  rw [hlhs, hrhs] at hsum
  nlinarith

private lemma entropy_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → ℝ) :
    entropy (fun a => p (e a)) = entropy p :=
  Fintype.sum_equiv e (fun a => Real.negMulLog (p (e a))) (fun b => Real.negMulLog (p b))
    fun _ => rfl

private lemma klDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a : α, p a = 1) (hq1 : ∑ a : α, q a = 1)
    (habs : ∀ a, q a = 0 → p a = 0) : 0 ≤ klDiv p q := by
  have hterm (a : α) : p a - q a ≤ if p a = 0 then 0 else p a * Real.log (p a / q a) := by
    by_cases hp : p a = 0
    · simp only [hp, ↓reduceIte, zero_sub, neg_nonpos]
      exact hq0 a
    · simp only [hp, ↓reduceIte]
      have hqne : q a ≠ 0 := fun h => hp (habs a h)
      have hqpos : 0 < q a := lt_of_le_of_ne (hq0 a) (Ne.symm hqne)
      have hineq := Real.self_sub_one_le_mul_log (div_nonneg (hp0 a) hqpos.le)
      have hmul := mul_le_mul_of_nonneg_right hineq hqpos.le
      have h1 : (p a / q a - 1) * q a = p a - q a := by field_simp
      have h2 : p a / q a * Real.log (p a / q a) * q a = p a * Real.log (p a / q a) := by field_simp
      linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at hsum
  exact hsum

private lemma condEntropy_nonneg {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) : 0 ≤ condEntropy p := by
  let p2 : β → ℝ := fun b => ∑ a : α, p (a, b)
  have hp2_nonneg : ∀ b, 0 ≤ p2 b := fun b => Finset.sum_nonneg fun a _ => hp0 (a, b)
  unfold condEntropy entropy
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun b _ => ?_
  by_cases hb : p2 b = 0
  · have ha0 : ∀ a, p (a, b) = 0 := fun a =>
      le_antisymm (le_trans (Finset.single_le_sum (fun x _ => hp0 (x, b)) (Finset.mem_univ a)) hb.le) (hp0 (a, b))
    simp [ha0]
  · have hbpos : 0 < p2 b := lt_of_le_of_ne (hp2_nonneg b) (Ne.symm hb)
    have hsum_le : 0 ≤ p2 b * ∑ a : α, Real.negMulLog (p (a, b) / p2 b) := by
      refine mul_nonneg hbpos.le (Finset.sum_nonneg fun a _ =>
        Real.negMulLog_nonneg (div_nonneg (hp0 _) hbpos.le) ?_)
      rw [div_le_one hbpos]
      exact Finset.single_le_sum (fun x _ => hp0 (x, b)) (Finset.mem_univ a)
    have heq : p2 b * ∑ a : α, Real.negMulLog (p (a, b) / p2 b) =
        (∑ a : α, Real.negMulLog (p (a, b))) - Real.negMulLog (p2 b) := by
      rw [Finset.mul_sum]
      have hterm (a : α) : p2 b * Real.negMulLog (p (a, b) / p2 b) =
          Real.negMulLog (p (a, b)) + p (a, b) * Real.log (p2 b) := by
        by_cases ha : p (a, b) = 0
        · simp [ha]
        · simp only [Real.negMulLog]
          rw [Real.log_div ha hbpos.ne']
          field_simp
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Real.negMulLog]
      change (∑ a : α, Real.negMulLog (p (a, b))) + p2 b * Real.log (p2 b) =
        (∑ a : α, Real.negMulLog (p (a, b))) - -p2 b * Real.log (p2 b)
      ring
    linarith

private lemma condEntropy_pair_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : (α × γ) × β → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : (α × γ) × β, p x = 1) :
    condEntropy p ≤
      condEntropy (fun (ab : α × β) => ∑ c : γ, p ((ab.1, c), ab.2)) +
      condEntropy (fun (cb : γ × β) => ∑ a : α, p ((a, cb.1), cb.2)) := by
  let p2 : β → ℝ := fun b => ∑ x : α × γ, p (x, b)
  let p12 : α × β → ℝ := fun ab => ∑ c : γ, p ((ab.1, c), ab.2)
  let p32 : γ × β → ℝ := fun cb => ∑ a : α, p ((a, cb.1), cb.2)
  let q : (α × γ) × β → ℝ := fun x =>
    if p2 x.2 = 0 then 0 else p12 (x.1.1, x.2) * p32 (x.1.2, x.2) / p2 x.2
  have hp2_nonneg (b : β) : 0 ≤ p2 b := Finset.sum_nonneg fun x _ => hp0 (x, b)
  have hp12_nonneg (ab : α × β) : 0 ≤ p12 ab := Finset.sum_nonneg fun c _ => hp0 ((ab.1, c), ab.2)
  have hp32_nonneg (cb : γ × β) : 0 ≤ p32 cb := Finset.sum_nonneg fun a _ => hp0 ((a, cb.1), cb.2)
  have hq0 (x : (α × γ) × β) : 0 ≤ q x := by
    dsimp [q]
    split_ifs with h
    · exact le_refl 0
    · exact div_nonneg (mul_nonneg (hp12_nonneg _) (hp32_nonneg _)) (hp2_nonneg _)
  have hq1 : ∑ x : (α × γ) × β, q x = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hrow (b : β) : ∑ x : α × γ, q (x, b) = p2 b := by
      rw [Fintype.sum_prod_type]
      dsimp [q]
      by_cases hb : p2 b = 0
      · simp [hb]
      · simp only [hb, ↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
        have hsumA : ∑ a : α, p12 (a, b) = p2 b := by
          dsimp [p12, p2]
          rw [Fintype.sum_prod_type]
        have hsumC : ∑ c : γ, p32 (c, b) = p2 b := by
          dsimp [p32, p2]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [hsumA, hsumC]
        field_simp
    simp_rw [hrow, p2]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hp1
  have habs (x : (α × γ) × β) (hx : q x = 0) : p x = 0 := by
    dsimp [q] at hx
    by_cases hb : p2 x.2 = 0
    · have hle : p x ≤ p2 x.2 := Finset.single_le_sum (fun y _ => hp0 (y, x.2)) (Finset.mem_univ x.1)
      linarith [hp0 x]
    · simp only [hb, ↓reduceIte, div_eq_zero_iff, mul_eq_zero] at hx
      rcases hx with (h1 | h2) | h3
      · have hle : p x ≤ p12 (x.1.1, x.2) :=
          Finset.single_le_sum (fun c _ => hp0 ((x.1.1, c), x.2)) (Finset.mem_univ x.1.2)
        linarith [hp0 x]
      · have hle : p x ≤ p32 (x.1.2, x.2) :=
          Finset.single_le_sum (fun a _ => hp0 ((a, x.1.2), x.2)) (Finset.mem_univ x.1.1)
        linarith [hp0 x]
      · exact h3.elim
  have hkl : 0 ≤ klDiv p q := klDiv_nonneg hp0 hq0 hp1 hq1 habs
  have hkl_eq : klDiv p q =
      entropy p12 + entropy p32 - entropy p2 - entropy p := by
    unfold klDiv
    have hterm (x : (α × γ) × β) :
        (if p x = 0 then 0 else p x * Real.log (p x / q x)) =
        (if p x = 0 then 0 else p x * Real.log (p x)) +
        (if p x = 0 then 0 else p x * Real.log (p2 x.2)) -
        (if p x = 0 then 0 else p x * Real.log (p12 (x.1.1, x.2))) -
        (if p x = 0 then 0 else p x * Real.log (p32 (x.1.2, x.2))) := by
      by_cases hp : p x = 0
      · simp [hp]
      · have hb : p2 x.2 ≠ 0 := by
          have hle : p x ≤ p2 x.2 := Finset.single_le_sum (fun y _ => hp0 (y, x.2)) (Finset.mem_univ x.1)
          linarith [lt_of_le_of_ne (hp0 x) (Ne.symm hp)]
        have hp12_ne : p12 (x.1.1, x.2) ≠ 0 := by
          have hle : p x ≤ p12 (x.1.1, x.2) :=
            Finset.single_le_sum (fun c _ => hp0 ((x.1.1, c), x.2)) (Finset.mem_univ x.1.2)
          linarith [lt_of_le_of_ne (hp0 x) (Ne.symm hp)]
        have hp32_ne : p32 (x.1.2, x.2) ≠ 0 := by
          have hle : p x ≤ p32 (x.1.2, x.2) :=
            Finset.single_le_sum (fun a _ => hp0 ((a, x.1.2), x.2)) (Finset.mem_univ x.1.1)
          linarith [lt_of_le_of_ne (hp0 x) (Ne.symm hp)]
        have hqval : q x = p12 (x.1.1, x.2) * p32 (x.1.2, x.2) / p2 x.2 := if_neg hb
        simp only [hp, ↓reduceIte, hqval]
        rw [Real.log_div hp (div_ne_zero (mul_ne_zero hp12_ne hp32_ne) hb),
            Real.log_div (mul_ne_zero hp12_ne hp32_ne) hb,
            Real.log_mul hp12_ne hp32_ne]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : (∑ x : (α × γ) × β, if p x = 0 then 0 else p x * Real.log (p x)) = -entropy p := by
      rw [entropy, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hp : p x = 0 <;> simp [hp, Real.negMulLog]
    have s2 : (∑ x : (α × γ) × β, if p x = 0 then 0 else p x * Real.log (p2 x.2)) = -entropy p2 := by
      rw [entropy, ← Finset.sum_neg_distrib, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have heq : (∑ a : α × γ, if p (a, b) = 0 then 0 else p (a, b) * Real.log (p2 b)) =
          ∑ a : α × γ, p (a, b) * Real.log (p2 b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h <;> simp [h]
      rw [heq, ← Finset.sum_mul]
      simp [Real.negMulLog, p2]
    have s3 : (∑ x : (α × γ) × β, if p x = 0 then 0 else p x * Real.log (p12 (x.1.1, x.2))) = -entropy p12 := by
      rw [entropy, ← Finset.sum_neg_distrib, Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have heq : (∑ c : γ, if p ((a, c), b) = 0 then 0 else p ((a, c), b) * Real.log (p12 (a, b))) =
          ∑ c : γ, p ((a, c), b) * Real.log (p12 (a, b)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs with h <;> simp [h]
      rw [heq, ← Finset.sum_mul]
      simp [Real.negMulLog, p12]
    have s4 : (∑ x : (α × γ) × β, if p x = 0 then 0 else p x * Real.log (p32 (x.1.2, x.2))) = -entropy p32 := by
      rw [entropy, ← Finset.sum_neg_distrib, Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have heq : (∑ a : α, if p ((a, c), b) = 0 then 0 else p ((a, c), b) * Real.log (p32 (c, b))) =
          ∑ a : α, p ((a, c), b) * Real.log (p32 (c, b)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h <;> simp [h]
      rw [heq, ← Finset.sum_mul]
      simp [Real.negMulLog, p32]
    rw [s1, s2, s3, s4]
    ring
  have hm1 : (fun b => ∑ a : α, p12 (a, b)) = p2 := by
    ext b; dsimp [p12, p2]; rw [Fintype.sum_prod_type]
  have hm2 : (fun b => ∑ c : γ, p32 (c, b)) = p2 := by
    ext b; dsimp [p32, p2]; rw [Fintype.sum_prod_type, Finset.sum_comm]
  unfold condEntropy
  change entropy p - entropy p2 ≤ (entropy p12 - entropy (fun b => ∑ a, p12 (a, b))) +
    (entropy p32 - entropy (fun b => ∑ c, p32 (c, b)))
  rw [hm1, hm2]
  linarith

private lemma log_sum_ineq {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a) (habs : ∀ a, q a = 0 → p a = 0)
    (S : Finset α) :
    (if (∑ a ∈ S, p a) = 0 then 0 else (∑ a ∈ S, p a) * Real.log ((∑ a ∈ S, p a) / (∑ a ∈ S, q a))) ≤
      ∑ a ∈ S, (if p a = 0 then 0 else p a * Real.log (p a / q a)) := by
  let P := ∑ a ∈ S, p a
  let Q := ∑ a ∈ S, q a
  by_cases hP : P = 0
  · rw [if_pos hP]
    refine Finset.sum_nonneg fun a ha => ?_
    have hpa : p a = 0 :=
      le_antisymm (le_trans (Finset.single_le_sum (fun x _ => hp0 x) ha) hP.le) (hp0 a)
    simp [hpa]
  · rw [if_neg hP]
    have hPpos : 0 < P := lt_of_le_of_ne (Finset.sum_nonneg fun a _ => hp0 a) (Ne.symm hP)
    have hQne : Q ≠ 0 := by
      intro hQ
      apply hP
      refine Finset.sum_eq_zero fun a ha => habs a ?_
      exact le_antisymm (le_trans (Finset.single_le_sum (fun x _ => hq0 x) ha) hQ.le) (hq0 a)
    have hQpos : 0 < Q := lt_of_le_of_ne (Finset.sum_nonneg fun a _ => hq0 a) (Ne.symm hQne)
    have hterm (a : α) (ha : a ∈ S) :
        p a - (P / Q) * q a ≤
          (if p a = 0 then 0 else p a * Real.log (p a / q a)) - p a * Real.log (P / Q) := by
      by_cases hpa : p a = 0
      · simp only [hpa, ↓reduceIte, zero_sub, zero_mul, sub_zero, neg_nonpos]
        exact mul_nonneg (div_nonneg hPpos.le hQpos.le) (hq0 a)
      · have hqa : q a ≠ 0 := fun h => hpa (habs a h)
        have hqapos : 0 < q a := lt_of_le_of_ne (hq0 a) (Ne.symm hqa)
        have hc : 0 < (P / Q) * q a := mul_pos (div_pos hPpos hQpos) hqapos
        have hineq := Real.self_sub_one_le_mul_log (div_nonneg (hp0 a) hc.le)
        have hmul := mul_le_mul_of_nonneg_right hineq hc.le
        have hdiv_eq : p a / ((P / Q) * q a) = (p a / q a) / (P / Q) := by field_simp
        rw [hdiv_eq, Real.log_div (div_ne_zero hpa hqa) (div_ne_zero hPpos.ne' hQpos.ne')] at hmul
        have hl : (p a / q a / (P / Q) - 1) * ((P / Q) * q a) = p a - (P / Q) * q a := by field_simp
        have hr : (p a / q a) / (P / Q) * (Real.log (p a / q a) - Real.log (P / Q)) *
            ((P / Q) * q a) = p a * Real.log (p a / q a) - p a * Real.log (P / Q) := by
          field_simp
        simp only [hpa, ↓reduceIte]
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    change P - P / Q * Q ≤
      (∑ a ∈ S, if p a = 0 then 0 else p a * Real.log (p a / q a)) - P * Real.log (P / Q) at hsum
    have hPQ : P - P / Q * Q = 0 := by field_simp; ring
    linarith

private lemma binary_pinsker {u v : ℝ} (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu1 : u ≤ 1)
    (h0 : v = 0 → u = 0) (h1 : v = 1 → u = 1) :
    2 * (u - v) ^ 2 ≤
      (if u = 0 then 0 else u * Real.log (u / v)) +
      (if 1 - u = 0 then 0 else (1 - u) * Real.log ((1 - u) / (1 - v))) := by
  by_cases huv : u = v
  · subst huv; simp
  have hvlt : v < u := lt_of_le_of_ne hvu (Ne.symm huv)
  by_cases hu0 : u = 0
  · linarith
  have hvpos : 0 < v := lt_of_le_of_ne hv0 (fun h => hu0 (h0 h.symm))
  have hv1 : v < 1 := lt_of_lt_of_le hvlt hu1
  let g : ℝ → ℝ := fun x =>
    u * Real.log (u / x) + (if 1 - u = 0 then 0 else (1 - u) * Real.log ((1 - u) / (1 - x))) -
      2 * (u - x) ^ 2
  have hg_cont : ContinuousOn g (Set.Icc v u) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) (by fun_prop)
    · refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ fun x hx => ?_)
      · exact ContinuousOn.div continuousOn_const continuousOn_id fun x hx =>
          (lt_of_lt_of_le hvpos hx.1).ne'
      · exact div_ne_zero hu0 (lt_of_lt_of_le hvpos hx.1).ne'
    · by_cases hu1eq : 1 - u = 0
      · simp [hu1eq, continuousOn_const]
      · simp only [hu1eq, ↓reduceIte]
        have hu_lt : u < 1 := lt_of_le_of_ne hu1 (fun h => hu1eq (by linarith))
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ fun x hx => ?_)
        · exact ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
            fun x hx => sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hx.2 hu_lt))
        · exact div_ne_zero hu1eq
            (sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hx.2 hu_lt)))
  have hg_deriv : ∀ x ∈ Set.Ioo v u, HasDerivAt g ((u - x) * (4 - (x * (1 - x))⁻¹)) x := by
    intro x hx
    have hx0 : 0 < x := lt_trans hvpos hx.1
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 hu1
    have h1x : 1 - x ≠ 0 := by linarith
    have hu_pos : 0 < u := lt_of_le_of_lt hv0 hvlt
    have hd1 : HasDerivAt (fun t => u * Real.log (u / t)) (-u / x) x := by
      have hsub : HasDerivAt (fun t => u * Real.log u - u * Real.log t) (0 - u * x⁻¹) x :=
        (hasDerivAt_const x (u * Real.log u)).sub ((hasDerivAt_log hx0.ne').const_mul u)
      refine (hsub.congr_of_eventuallyEq ?_).congr_deriv (by ring_nf)
      filter_upwards [eventually_gt_nhds hx0] with t ht
      rw [Real.log_div hu_pos.ne' ht.ne']
      ring
    have hd2 : HasDerivAt (fun t => if 1 - u = 0 then 0 else (1 - u) * Real.log ((1 - u) / (1 - t)))
        ((1 - u) / (1 - x)) x := by
      by_cases hu1eq : 1 - u = 0
      · simp [hu1eq, hasDerivAt_const]
      · simp only [hu1eq, ↓reduceIte]
        have h1u_pos : 0 < 1 - u := lt_of_le_of_ne (by linarith) (Ne.symm hu1eq)
        have h1t : HasDerivAt (fun t => 1 - t) (-1) x := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add 1
        have hlog1t := h1t.log h1x
        have hsub : HasDerivAt (fun t => (1 - u) * Real.log (1 - u) - (1 - u) * Real.log (1 - t))
            (0 - (1 - u) * (-1 / (1 - x))) x :=
          (hasDerivAt_const x ((1 - u) * Real.log (1 - u))).sub (hlog1t.const_mul (1 - u))
        refine (hsub.congr_of_eventuallyEq ?_).congr_deriv (by ring_nf)
        filter_upwards [eventually_lt_nhds (lt_of_lt_of_le hx.2 hu1)] with t ht
        have h1t_pos : 0 < 1 - t := by linarith
        rw [Real.log_div h1u_pos.ne' h1t_pos.ne']
        ring
    have hd3 : HasDerivAt (fun t => 2 * (u - t) ^ 2) (-4 * (u - x)) x := by
      have hsub : HasDerivAt (fun t => u - t) (-1) x := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add u
      refine ((hsub.pow 2).const_mul 2).congr_deriv (by ring)
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    field_simp [hx0.ne', h1x]
    ring
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc v u)) := by
    rw [interior_Icc]
    exact fun x hx => (hg_deriv x hx).differentiableAt.differentiableWithinAt
  have hg_nonpos : ∀ x ∈ interior (Set.Icc v u), deriv g x ≤ 0 := by
    rw [interior_Icc]
    intro x hx
    rw [(hg_deriv x hx).deriv]
    have hx0 : 0 < x := lt_trans hvpos hx.1
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 hu1
    have hprod_pos : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
    have hquad : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * x)]
    have hinv : 4 ≤ (x * (1 - x))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hprod_pos]
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.2]) (by linarith)
  have hanti : AntitoneOn g (Set.Icc v u) :=
    antitoneOn_of_deriv_nonpos (convex_Icc v u) hg_cont hg_diff hg_nonpos
  have hle := hanti (Set.left_mem_Icc.mpr hvlt.le) (Set.right_mem_Icc.mpr hvlt.le) hvlt.le
  have hgu : g u = 0 := by
    dsimp [g]
    rw [div_self hu0, Real.log_one, mul_zero, sub_self, sq, mul_zero, mul_zero, sub_zero, zero_add]
    split_ifs with h
    · rfl
    · rw [div_self h, Real.log_one, mul_zero]
  rw [hgu] at hle
  dsimp [g] at hle
  rw [if_neg hu0]
  linarith

private lemma pinsker_finite {α : Type*} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a : α, p a = 1) (hq1 : ∑ a : α, q a = 1)
    (habs : ∀ a, q a = 0 → p a = 0) :
    ∑ a : α, |p a - q a| ≤ Real.sqrt (2 * klDiv p q) := by
  let A : Finset α := Finset.univ.filter (fun a => q a ≤ p a)
  let u : ℝ := ∑ a ∈ A, p a
  let v : ℝ := ∑ a ∈ A, q a
  have hAc_p : ∑ a ∈ Aᶜ, p a = 1 - u := by
    have := Finset.sum_add_sum_compl A p
    rw [hp1] at this
    linarith
  have hAc_q : ∑ a ∈ Aᶜ, q a = 1 - v := by
    have := Finset.sum_add_sum_compl A q
    rw [hq1] at this
    linarith
  have hvu : v ≤ u := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun a _ => hq0 a
  have hu1 : u ≤ 1 := by
    have : 0 ≤ 1 - u := by rw [← hAc_p]; exact Finset.sum_nonneg fun a _ => hp0 a
    linarith
  have h0 : v = 0 → u = 0 := by
    intro hv
    refine Finset.sum_eq_zero fun a ha => habs a ?_
    exact le_antisymm (le_trans (Finset.single_le_sum (fun x _ => hq0 x) ha) hv.le) (hq0 a)
  have h1 : v = 1 → u = 1 := by
    intro hv
    have hcq : ∑ a ∈ Aᶜ, q a = 0 := by linarith
    have hcp : ∑ a ∈ Aᶜ, p a = 0 := Finset.sum_eq_zero fun a ha => habs a
      (le_antisymm (le_trans (Finset.single_le_sum (fun x _ => hq0 x) ha) hcq.le) (hq0 a))
    linarith
  have htv : ∑ a : α, |p a - q a| = 2 * (u - v) := by
    rw [← Finset.sum_add_sum_compl A (fun a => |p a - q a|)]
    have s1 : ∑ a ∈ A, |p a - q a| = u - v := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp ha).2)
    have s2 : ∑ a ∈ Aᶜ, |p a - q a| = (1 - v) - (1 - u) := by
      rw [← hAc_q, ← hAc_p, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hlt : p a < q a := by
        have := Finset.mem_compl.mp ha
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
        exact this
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    rw [s1, s2]
    ring
  have hkl1 := log_sum_ineq hp0 hq0 habs A
  have hkl2 := log_sum_ineq hp0 hq0 habs Aᶜ
  rw [hAc_p, hAc_q] at hkl2
  have hkl_split : klDiv p q =
      (∑ a ∈ A, if p a = 0 then 0 else p a * Real.log (p a / q a)) +
      (∑ a ∈ Aᶜ, if p a = 0 then 0 else p a * Real.log (p a / q a)) :=
    (Finset.sum_add_sum_compl A _).symm
  have hbin := binary_pinsker hv0 hvu hu1 h0 h1
  have hsq : (∑ a : α, |p a - q a|) ^ 2 ≤ 2 * klDiv p q := by
    rw [htv]
    nlinarith
  calc ∑ a : α, |p a - q a|
      = Real.sqrt ((∑ a : α, |p a - q a|) ^ 2) := (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm
    _ ≤ Real.sqrt (2 * klDiv p q) := Real.sqrt_le_sqrt hsq

private lemma klDiv_cond_eq_mutualInfo {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) :
    let p1 : α → ℝ := fun a => ∑ b : β, p (a, b)
    let p2 : β → ℝ := fun b => ∑ a : α, p (a, b)
    ∑ b : β, p2 b * klDiv (fun a => p (a, b) / p2 b) p1 = mutualInfo p := by
  intro p1 p2
  have hrow (b : β) : p2 b * klDiv (fun a => p (a, b) / p2 b) p1 =
      ∑ a : α, (p (a, b) * Real.log (p (a, b)) - p (a, b) * Real.log (p2 b) - p (a, b) * Real.log (p1 a)) := by
    by_cases hb : p2 b = 0
    · have ha0 : ∀ a, p (a, b) = 0 := fun a =>
        le_antisymm (le_trans (Finset.single_le_sum (fun x _ => hp0 (x, b)) (Finset.mem_univ a)) hb.le) (hp0 (a, b))
      simp [hb, ha0]
    · unfold klDiv
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : p (a, b) = 0
      · simp [ha]
      · have hdiv0 : p (a, b) / p2 b ≠ 0 := div_ne_zero ha hb
        have hp1_pos : p1 a ≠ 0 := by
          have hle : p (a, b) ≤ p1 a := Finset.single_le_sum (fun y _ => hp0 (a, y)) (Finset.mem_univ b)
          have hpos : 0 < p (a, b) := lt_of_le_of_ne (hp0 (a, b)) (Ne.symm ha)
          linarith
        simp only [hdiv0, ↓reduceIte]
        rw [Real.log_div hdiv0 hp1_pos, Real.log_div ha hb]
        field_simp
  simp_rw [hrow, Finset.sum_sub_distrib]
  have h1 : (∑ b : β, ∑ a : α, p (a, b) * Real.log (p (a, b))) = -entropy p := by
    rw [entropy, ← Finset.sum_neg_distrib, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    simp [Real.negMulLog]
  have h2 : (∑ b : β, ∑ a : α, p (a, b) * Real.log (p2 b)) = -entropy p2 := by
    rw [entropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]
    simp [Real.negMulLog, p2]
  have h3 : (∑ b : β, ∑ a : α, p (a, b) * Real.log (p1 a)) = -entropy p1 := by
    rw [entropy, ← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul]
    simp [Real.negMulLog, p1]
  rw [h1, h2, h3]
  unfold mutualInfo
  dsimp [p1, p2]
  ring

-- Part 3: Logarithmic measure, shift invariance, continuity of entropy, and chain subadditivity

private noncomputable def logWeight (N n : ℕ) : ℝ := (n : ℝ)⁻¹ / (harmonic N : ℝ)

private noncomputable def logExp (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, logWeight N n * f n

private lemma harmonic_eq_sum_Icc (N : ℕ) :
    (harmonic N : ℝ) = ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k1 _ k2 _ h; omega
  · intro n hn; simp only [Finset.mem_Icc] at hn; exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; rfl

private lemma harmonic_pos {N : ℕ} (hN : 0 < N) : 0 < (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  refine Finset.sum_pos (fun n hn => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hN⟩⟩
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  positivity

private lemma harmonic_le_nat (N : ℕ) : (harmonic N : ℝ) ≤ (N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  calc ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹
      ≤ ∑ _ ∈ Icc 1 N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => inv_le_one_of_one_le₀ ?_
        exact_mod_cast (Finset.mem_Icc.mp hn).1
    _ = (N : ℝ) := by simp

private lemma logWeight_nonneg {N n : ℕ} (hN : 0 < N) : 0 ≤ logWeight N n := by
  unfold logWeight
  exact div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (harmonic_pos hN).le

private lemma sum_logWeight {N : ℕ} (hN : 0 < N) : ∑ n ∈ Icc 1 N, logWeight N n = 1 := by
  unfold logWeight
  rw [← Finset.sum_div, ← harmonic_eq_sum_Icc]
  exact div_self (harmonic_pos hN).ne'

private lemma sum_inv_Icc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ Icc a b, (n : ℝ)⁻¹ ≤ ((b + 1 - a : ℕ) : ℝ) := by
  calc ∑ n ∈ Icc a b, (n : ℝ)⁻¹
      ≤ ∑ _ ∈ Icc a b, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => inv_le_one_of_one_le₀ ?_
        have : 1 ≤ n := ha.trans (Finset.mem_Icc.mp hn).1
        exact_mod_cast this
    _ = ((b + 1 - a : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]

private lemma logExp_abs_le (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) (B : ℝ)
    (hf : ∀ n, |f n| ≤ B) : |logExp N f| ≤ B := by
  unfold logExp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ n ∈ Icc 1 N, |logWeight N n * f n|
      ≤ ∑ n ∈ Icc 1 N, logWeight N n * B := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_mul, abs_of_nonneg (logWeight_nonneg hN)]
        exact mul_le_mul_of_nonneg_left (hf n) (logWeight_nonneg hN)
    _ = B := by rw [← Finset.sum_mul, sum_logWeight hN, one_mul]

private lemma logExp_shift (N s : ℕ) (hN : 0 < N) (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ n, |f n| ≤ B) :
    |logExp N (fun n => f (n + s)) - logExp N f| ≤ 3 * B * (s : ℝ) / (harmonic N : ℝ) := by
  have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
  by_cases hNs : N < s
  · have h1 := logExp_abs_le N hN (fun n => f (n + s)) B (fun n => hf (n + s))
    have h2 := logExp_abs_le N hN f B hf
    have hHle : (harmonic N : ℝ) ≤ (s : ℝ) := by
      have : (N : ℝ) ≤ (s : ℝ) := by exact_mod_cast hNs.le
      exact (harmonic_le_nat N).trans this
    have hdiv : 1 ≤ (s : ℝ) / (harmonic N : ℝ) := (one_le_div hHpos).mpr hHle
    calc |logExp N (fun n => f (n + s)) - logExp N f|
        ≤ |logExp N (fun n => f (n + s))| + |logExp N f| := abs_sub _ _
      _ ≤ 2 * B := by linarith
      _ ≤ 3 * B * ((s : ℝ) / (harmonic N : ℝ)) := by nlinarith
      _ = 3 * B * (s : ℝ) / (harmonic N : ℝ) := by ring
  · have hsN : s ≤ N := not_lt.mp hNs
    have hreidx : logExp N (fun n => f (n + s)) =
        ∑ m ∈ Icc (1 + s) (N + s), logWeight N (m - s) * f m := by
      unfold logExp
      refine Finset.sum_bij (fun n _ => n + s) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n1 _ n2 _ h; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm; refine ⟨m - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _
        rw [Nat.add_sub_cancel]
    have hsplit1 : Icc (1 + s) (N + s) = Icc (1 + s) N ∪ Icc (N + 1) (N + s) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj1 : Disjoint (Icc (1 + s) N) (Icc (N + 1) (N + s)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsplit2 : Icc 1 N = Icc 1 s ∪ Icc (1 + s) N := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj2 : Disjoint (Icc 1 s) (Icc (1 + s) N) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hreidx, hsplit1, Finset.sum_union hdisj1]
    unfold logExp
    conv_lhs => rhs; rw [hsplit2, Finset.sum_union hdisj2]
    have hsub_sum : ∑ m ∈ Icc (1 + s) N, logWeight N (m - s) * f m -
          ∑ m ∈ Icc (1 + s) N, logWeight N m * f m =
        ∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * f m := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hdiff_eq : (∑ m ∈ Icc (1 + s) N, logWeight N (m - s) * f m +
          ∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * f m) -
        (∑ m ∈ Icc 1 s, logWeight N m * f m + ∑ m ∈ Icc (1 + s) N, logWeight N m * f m) =
        ∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * f m +
        ∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * f m -
        ∑ m ∈ Icc 1 s, logWeight N m * f m := by
      rw [← hsub_sum]
      ring
    rw [hdiff_eq]
    have hb1 : |∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * f m| ≤
        B * (s : ℝ) / (harmonic N : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hnonneg (m : ℕ) (hm : m ∈ Icc (1 + s) N) :
          0 ≤ logWeight N (m - s) - logWeight N m := by
        have hm1 : 1 + s ≤ m := (Finset.mem_Icc.mp hm).1
        unfold logWeight
        rw [← sub_div]
        refine div_nonneg (sub_nonneg.mpr ?_) hHpos.le
        have hpos : (0 : ℝ) < ((m - s : ℕ) : ℝ) := by
          have : 1 ≤ m - s := by omega
          exact_mod_cast this
        refine inv_anti₀ hpos ?_
        exact_mod_cast Nat.sub_le m s
      calc ∑ m ∈ Icc (1 + s) N, |(logWeight N (m - s) - logWeight N m) * f m|
          ≤ ∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * B := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [abs_mul, abs_of_nonneg (hnonneg m hm)]
            exact mul_le_mul_of_nonneg_left (hf m) (hnonneg m hm)
        _ = (∑ m ∈ Icc (1 + s) N, logWeight N (m - s) - ∑ m ∈ Icc (1 + s) N, logWeight N m) * B := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib]
        _ ≤ ((s : ℝ) / (harmonic N : ℝ)) * B := by
            refine mul_le_mul_of_nonneg_right ?_ hB
            have hshift_sum : ∑ m ∈ Icc (1 + s) N, logWeight N (m - s) =
                ∑ k ∈ Icc 1 (N - s), logWeight N k := by
              refine Finset.sum_bij (fun m _ => m - s) ?_ ?_ ?_ ?_
              · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
              · intro m1 hm1 m2 hm2 h
                simp only [Finset.mem_Icc] at hm1 hm2
                omega
              · intro k hk
                simp only [Finset.mem_Icc] at hk
                refine ⟨k + s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro m _; rfl
            rw [hshift_sum]
            have hle_total : ∑ k ∈ Icc 1 (N - s), logWeight N k ≤ ∑ k ∈ Icc 1 N, logWeight N k :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le N s))
                fun k _ _ => logWeight_nonneg hN
            have hpart : ∑ k ∈ Icc 1 N, logWeight N k - ∑ m ∈ Icc (1 + s) N, logWeight N m =
                ∑ m ∈ Icc 1 s, logWeight N m := by
              rw [hsplit2, Finset.sum_union hdisj2]; ring
            have hle_s : ∑ m ∈ Icc 1 s, logWeight N m ≤ (s : ℝ) / (harmonic N : ℝ) := by
              unfold logWeight
              rw [← Finset.sum_div]
              refine div_le_div_of_nonneg_right ?_ hHpos.le
              simpa using sum_inv_Icc_le 1 s (le_refl 1)
            linarith
        _ = B * (s : ℝ) / (harmonic N : ℝ) := by ring
    have hb2 : |∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * f m| ≤
        B * (s : ℝ) / (harmonic N : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m ∈ Icc (N + 1) (N + s), |logWeight N (m - s) * f m|
          ≤ ∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * B := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [abs_mul, abs_of_nonneg (logWeight_nonneg hN)]
            exact mul_le_mul_of_nonneg_left (hf m) (logWeight_nonneg hN)
        _ = (∑ m ∈ Icc (N + 1) (N + s), ((m - s : ℕ) : ℝ)⁻¹) / (harmonic N : ℝ) * B := by
            unfold logWeight
            rw [← Finset.sum_mul, ← Finset.sum_div]
        _ ≤ (s : ℝ) / (harmonic N : ℝ) * B := by
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hHpos.le) hB
            calc ∑ m ∈ Icc (N + 1) (N + s), ((m - s : ℕ) : ℝ)⁻¹
                ≤ ∑ _ ∈ Icc (N + 1) (N + s), (1 : ℝ) := by
                  refine Finset.sum_le_sum fun m hm => inv_le_one_of_one_le₀ ?_
                  have : 1 ≤ m - s := by simp only [Finset.mem_Icc] at hm; omega
                  exact_mod_cast this
              _ = (s : ℝ) := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
                  congr 1; omega
        _ = B * (s : ℝ) / (harmonic N : ℝ) := by ring
    have hb3 : |∑ m ∈ Icc 1 s, logWeight N m * f m| ≤ B * (s : ℝ) / (harmonic N : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m ∈ Icc 1 s, |logWeight N m * f m|
          ≤ ∑ m ∈ Icc 1 s, logWeight N m * B := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [abs_mul, abs_of_nonneg (logWeight_nonneg hN)]
            exact mul_le_mul_of_nonneg_left (hf m) (logWeight_nonneg hN)
        _ = (∑ m ∈ Icc 1 s, (m : ℝ)⁻¹) / (harmonic N : ℝ) * B := by
            unfold logWeight
            rw [← Finset.sum_mul, ← Finset.sum_div]
        _ ≤ (s : ℝ) / (harmonic N : ℝ) * B := by
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hHpos.le) hB
            simpa using sum_inv_Icc_le 1 s (le_refl 1)
        _ = B * (s : ℝ) / (harmonic N : ℝ) := by ring
    have htri1 := abs_sub (∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * f m +
        ∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * f m)
        (∑ m ∈ Icc 1 s, logWeight N m * f m)
    have htri2 := abs_add_le (∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * f m)
        (∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * f m)
    calc |∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * f m +
            ∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * f m -
            ∑ m ∈ Icc 1 s, logWeight N m * f m|
        ≤ 3 * (B * (s : ℝ) / (harmonic N : ℝ)) := by linarith
      _ = 3 * B * (s : ℝ) / (harmonic N : ℝ) := by ring

private lemma prob_eq_logExp {α : Type*} [DecidableEq α] (N : ℕ) (X : ℕ → α) (a : α) :
    prob (Icc 1 N) (logWeight N) X a = logExp N (fun n => if X n = a then 1 else 0) := by
  unfold prob logExp
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : X n = a <;> simp [h]

private lemma prob_shift_close {α : Type*} [DecidableEq α] (N s : ℕ) (hN : 0 < N)
    (X : ℕ → α) (a : α) :
    |prob (Icc 1 N) (logWeight N) (fun n => X (n + s)) a - prob (Icc 1 N) (logWeight N) X a| ≤
      3 * (s : ℝ) / (harmonic N : ℝ) := by
  rw [prob_eq_logExp, prob_eq_logExp]
  have hf : ∀ n, |(if X n = a then (1 : ℝ) else 0)| ≤ 1 := fun n => by split_ifs <;> norm_num
  simpa using logExp_shift N s hN (fun n => if X n = a then (1 : ℝ) else 0) 1 zero_le_one hf

private lemma prob_mod_close (N Q : ℕ) (hN : 0 < N) (hQ : 0 < Q) (r : Fin Q) :
    |prob (Icc 1 N) (logWeight N) (fun n => (⟨n % Q, Nat.mod_lt n hQ⟩ : Fin Q)) r - (Q : ℝ)⁻¹| ≤
      6 * (Q : ℝ) / (harmonic N : ℝ) := by
  let Y : ℕ → Fin Q := fun n => ⟨n % Q, Nat.mod_lt n hQ⟩
  let P : Fin Q → ℝ := prob (Icc 1 N) (logWeight N) Y
  let z0 : Fin Q := ⟨0, hQ⟩
  have hdiff (u : Fin Q) : |P z0 - P u| ≤ 3 * (Q : ℝ) / (harmonic N : ℝ) := by
    let s : ℕ := (Q - u.1) % Q
    have hs_lt : s < Q := Nat.mod_lt _ hQ
    have hshift_eq : prob (Icc 1 N) (logWeight N) (fun n => Y (n + s)) z0 = P u := by
      unfold P prob
      congr 1
      ext n
      simp only [Finset.mem_filter, Y, z0, Fin.ext_iff]
      have hu : u.1 < Q := u.2
      have hadd : (n + s) % Q = (n % Q + (Q - u.1)) % Q := by
        dsimp [s]
        simp [Nat.add_mod]
      constructor
      · rintro ⟨hn, hmod⟩
        refine ⟨hn, ?_⟩
        rw [hadd] at hmod
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hlt1 : 0 < n % Q + (Q - u.1) := by omega
        have hlt2 : n % Q + (Q - u.1) < 2 * Q := by have := Nat.mod_lt n hQ; omega
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk
        omega
      · rintro ⟨hn, hmod⟩
        refine ⟨hn, ?_⟩
        rw [hadd, hmod, Nat.add_sub_cancel' hu.le, Nat.mod_self]
    rw [← hshift_eq, abs_sub_comm]
    have hsh := prob_shift_close N s hN Y z0
    have hs_le : (s : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hs_lt.le
    have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
    calc |prob (Icc 1 N) (logWeight N) (fun n => Y (n + s)) z0 - prob (Icc 1 N) (logWeight N) Y z0|
        ≤ 3 * (s : ℝ) / (harmonic N : ℝ) := hsh
      _ ≤ 3 * (Q : ℝ) / (harmonic N : ℝ) := by gcongr
  have hsumP : ∑ u : Fin Q, P u = 1 :=
    sum_prob (Icc 1 N) (logWeight N) (sum_logWeight hN) Y
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hP0_sum : (Q : ℝ) * P z0 - 1 = ∑ u : Fin Q, (P z0 - P u) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsumP]
  have hP0 : |P z0 - (Q : ℝ)⁻¹| ≤ 3 * (Q : ℝ) / (harmonic N : ℝ) := by
    have h1 : (Q : ℝ) * |P z0 - (Q : ℝ)⁻¹| = |(Q : ℝ) * P z0 - 1| := by
      calc (Q : ℝ) * |P z0 - (Q : ℝ)⁻¹|
          = |(Q : ℝ)| * |P z0 - (Q : ℝ)⁻¹| := by rw [abs_of_pos hQpos]
        _ = |(Q : ℝ) * (P z0 - (Q : ℝ)⁻¹)| := (abs_mul _ _).symm
        _ = |(Q : ℝ) * P z0 - 1| := by rw [mul_sub, mul_inv_cancel₀ hQpos.ne']
    have h2 : |(Q : ℝ) * P z0 - 1| ≤ ∑ u : Fin Q, |P z0 - P u| := by
      rw [hP0_sum]
      exact Finset.abs_sum_le_sum_abs _ _
    have h3 : ∑ u : Fin Q, |P z0 - P u| ≤ (Q : ℝ) * (3 * (Q : ℝ) / (harmonic N : ℝ)) := by
      calc ∑ u : Fin Q, |P z0 - P u|
          ≤ ∑ _ : Fin Q, (3 * (Q : ℝ) / (harmonic N : ℝ)) := Finset.sum_le_sum fun u _ => hdiff u
        _ = (Q : ℝ) * (3 * (Q : ℝ) / (harmonic N : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← h1] at h2
    exact le_of_mul_le_mul_left (h2.trans h3) hQpos
  have htri2 := abs_add_le (P r - P z0) (P z0 - (Q : ℝ)⁻¹)
  have hsum_eq : (P r - P z0) + (P z0 - (Q : ℝ)⁻¹) = P r - (Q : ℝ)⁻¹ := by ring
  rw [hsum_eq] at htri2
  have hcomm : |P r - P z0| = |P z0 - P r| := abs_sub_comm _ _
  calc |prob (Icc 1 N) (logWeight N) (fun n => (⟨n % Q, Nat.mod_lt n hQ⟩ : Fin Q)) r - (Q : ℝ)⁻¹|
      = |P r - (Q : ℝ)⁻¹| := rfl
    _ ≤ |P r - P z0| + |P z0 - (Q : ℝ)⁻¹| := htri2
    _ = |P z0 - P r| + |P z0 - (Q : ℝ)⁻¹| := by rw [hcomm]
    _ ≤ 3 * (Q : ℝ) / (harmonic N : ℝ) + 3 * (Q : ℝ) / (harmonic N : ℝ) := add_le_add (hdiff r) hP0
    _ = 6 * (Q : ℝ) / (harmonic N : ℝ) := by ring

private lemma entropy_uniformContinuous {α : Type*} [Fintype α] :
    ∀ ε > 0, ∃ η > 0, ∀ p q : α → ℝ,
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) → (∀ a, 0 ≤ q a ∧ q a ≤ 1) →
      (∀ a, |p a - q a| ≤ η) → |entropy p - entropy q| ≤ ε := by
  intro ε hε
  have huc : UniformContinuousOn Real.negMulLog (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  let d : ℝ := (Fintype.card α : ℝ) + 1
  have hd : 0 < d := by positivity
  obtain ⟨δ, hδ, hspec⟩ := huc (ε / d) (div_pos hε hd)
  refine ⟨δ / 2, by positivity, fun p q hp hq hpq => ?_⟩
  unfold entropy
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : α, |Real.negMulLog (p a) - Real.negMulLog (q a)|
      ≤ ∑ _ : α, (ε / d) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hdist : dist (p a) (q a) < δ := by
          rw [Real.dist_eq]
          exact (hpq a).trans_lt (half_lt_self hδ)
        exact (hspec (p a) (hp a) (q a) (hq a) hdist).le
    _ = (Fintype.card α : ℝ) * (ε / d) := by simp
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hd]
        nlinarith [show (Fintype.card α : ℝ) < d by dsimp [d]; linarith]

private lemma condEntropy_uniformContinuous {α β : Type*} [Fintype α] [Fintype β] :
    ∀ ε > 0, ∃ η > 0, ∀ p q : α × β → ℝ,
      (∀ x, 0 ≤ p x ∧ p x ≤ 1) → (∀ x, 0 ≤ q x ∧ q x ≤ 1) →
      (∀ b : β, ∑ a : α, p (a, b) ≤ 1) → (∀ b : β, ∑ a : α, q (a, b) ≤ 1) →
      (∀ x, |p x - q x| ≤ η) → |condEntropy p - condEntropy q| ≤ ε := by
  intro ε hε
  obtain ⟨η1, hη1, h1⟩ := entropy_uniformContinuous (α := α × β) (ε / 2) (by linarith)
  obtain ⟨η2, hη2, h2⟩ := entropy_uniformContinuous (α := β) (ε / 2) (by linarith)
  let c : ℝ := (Fintype.card α : ℝ) + 1
  have hc : 0 < c := by positivity
  refine ⟨min η1 (η2 / c), lt_min hη1 (div_pos hη2 hc), fun p q hp hq hp2 hq2 hpq => ?_⟩
  let p2 : β → ℝ := fun b => ∑ a : α, p (a, b)
  let q2 : β → ℝ := fun b => ∑ a : α, q (a, b)
  have hp2_bnd (b : β) : 0 ≤ p2 b ∧ p2 b ≤ 1 :=
    ⟨Finset.sum_nonneg fun a _ => (hp (a, b)).1, hp2 b⟩
  have hq2_bnd (b : β) : 0 ≤ q2 b ∧ q2 b ≤ 1 :=
    ⟨Finset.sum_nonneg fun a _ => (hq (a, b)).1, hq2 b⟩
  have hpq2 (b : β) : |p2 b - q2 b| ≤ η2 := by
    dsimp [p2, q2]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : α, |p (a, b) - q (a, b)|
        ≤ ∑ _ : α, (η2 / c) := Finset.sum_le_sum fun a _ => (hpq (a, b)).trans (min_le_right _ _)
      _ = (Fintype.card α : ℝ) * (η2 / c) := by simp
      _ ≤ η2 := by
          rw [mul_div_assoc', div_le_iff₀ hc]
          nlinarith [show (Fintype.card α : ℝ) < c by dsimp [c]; linarith]
  have he1 := h1 p q hp hq fun x => (hpq x).trans (min_le_left _ _)
  have he2 := h2 p2 q2 hp2_bnd hq2_bnd hpq2
  unfold condEntropy
  have hsub : (entropy p - entropy p2) - (entropy q - entropy q2) =
      (entropy p - entropy q) - (entropy p2 - entropy q2) := by ring
  change |(entropy p - entropy p2) - (entropy q - entropy q2)| ≤ ε
  rw [hsub]
  exact (abs_sub _ _).trans (by linarith)

private lemma condEntropy_equiv_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [DecidableEq α]
    (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (e : β ≃ γ) :
    condEntropy (prob S w (fun n => (X n, e (Y n)))) =
      condEntropy (prob S w (fun n => (X n, Y n))) := by
  let eProd : α × β ≃ α × γ := Equiv.prodCongr (Equiv.refl α) e
  have h1 : entropy (prob S w (fun n => (X n, e (Y n)))) =
      entropy (prob S w (fun n => (X n, Y n))) := by
    rw [← entropy_equiv eProd]
    congr 1
    ext ⟨a, b⟩
    unfold prob
    congr 1
    ext n
    simp [eProd, Prod.ext_iff]
  have h2 : entropy (fun c : γ => ∑ a : α, prob S w (fun n => (X n, e (Y n))) (a, c)) =
      entropy (fun b : β => ∑ a : α, prob S w (fun n => (X n, Y n)) (a, b)) := by
    rw [← entropy_equiv e]
    congr 1
    ext b
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold prob
    congr 1
    ext n
    simp [Prod.ext_iff]
  unfold condEntropy
  rw [h1, h2]

private lemma condEntropy_equiv_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (e : α ≃ γ) :
    condEntropy (prob S w (fun n => (e (X n), Y n))) =
      condEntropy (prob S w (fun n => (X n, Y n))) := by
  let eProd : α × β ≃ γ × β := Equiv.prodCongr e (Equiv.refl β)
  have h1 : entropy (prob S w (fun n => (e (X n), Y n))) =
      entropy (prob S w (fun n => (X n, Y n))) := by
    rw [← entropy_equiv eProd]
    congr 1
    ext ⟨a, b⟩
    unfold prob
    congr 1
    ext n
    simp [eProd, Prod.ext_iff]
  have h2 : (fun b : β => ∑ c : γ, prob S w (fun n => (e (X n), Y n)) (c, b)) =
      (fun b : β => ∑ a : α, prob S w (fun n => (X n, Y n)) (a, b)) := by
    ext b
    refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
    unfold prob
    congr 1
    ext n
    simp [Prod.ext_iff]
  unfold condEntropy
  rw [h1, h2]

private lemma prob_marginal_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (a : α) :
    ∑ b : β, prob S w (fun n => (X n, Y n)) (a, b) = prob S w X a := by
  unfold prob
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hX : X n = a
  · simp [hX]
  · simp [hX]

private lemma prob_marginal_snd {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (b : β) :
    ∑ a : α, prob S w (fun n => (X n, Y n)) (a, b) = prob S w Y b := by
  unfold prob
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hY : Y n = b
  · simp [hY]
  · simp [hY]

private def liouvilleBlock (L n : ℕ) : Fin L → Bool :=
  fun i => decide (liouville (n + i.1 + 1) = 1)

private lemma condEntropy_eq_zero_of_card_eq_one {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hcard : Fintype.card α = 1) : condEntropy p = 0 := by
  have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  obtain ⟨a0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  have h1 : entropy p = ∑ b : β, Real.negMulLog (p (a0, b)) := by
    unfold entropy
    rw [Fintype.sum_prod_type]
    have huniq : Finset.univ = ({a0} : Finset α) := by
      ext a; simp [Subsingleton.elim a a0]
    rw [huniq, Finset.sum_singleton]
  have h2 : entropy (fun b : β => ∑ a : α, p (a, b)) = ∑ b : β, Real.negMulLog (p (a0, b)) := by
    unfold entropy
    refine Finset.sum_congr rfl fun b _ => ?_
    have huniq : Finset.univ = ({a0} : Finset α) := by
      ext a; simp [Subsingleton.elim a a0]
    dsimp only
    rw [huniq, Finset.sum_singleton]
  unfold condEntropy
  rw [h1, h2, sub_self]

private lemma condEntropy_liouvilleBlock_mul_le {β : Type*} [Fintype β] [DecidableEq β]
    (N K L : ℕ) (hN : 0 < N) (Y : ℕ → β) :
    condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (liouvilleBlock (K * L) n, Y n))) ≤
      ∑ j : Fin K, condEntropy (prob (Icc 1 N) (logWeight N)
        (fun n => (liouvilleBlock L (n + j.1 * L), Y n))) := by
  induction K with
  | zero =>
    have hcard : Fintype.card (Fin (0 * L) → Bool) = 1 := by simp
    rw [condEntropy_eq_zero_of_card_eq_one _ hcard]
    simp
  | succ K ih =>
    let e : (Fin ((K + 1) * L) → Bool) ≃ (Fin (K * L) → Bool) × (Fin L → Bool) :=
      { toFun := fun f =>
          (fun i => f ⟨i.1, by have := i.2; rw [Nat.succ_mul]; omega⟩,
           fun j => f ⟨K * L + j.1, by have := j.2; rw [Nat.succ_mul]; omega⟩)
        invFun := fun ⟨f1, f2⟩ i =>
          if h : i.1 < K * L then f1 ⟨i.1, h⟩ else f2 ⟨i.1 - K * L, by
            have hi : i.1 < K * L + L := by simpa [Nat.succ_mul] using i.2
            omega⟩
        left_inv := fun f => by
          ext i
          dsimp
          split_ifs with h
          · rfl
          · congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun ⟨f1, f2⟩ => by
          ext i
          · dsimp; rw [dif_pos i.2]
          · dsimp; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp; omega) }
    have hsplit_eq : (fun n => (e (liouvilleBlock ((K + 1) * L) n), Y n)) =
        fun n => ((liouvilleBlock (K * L) n, liouvilleBlock L (n + K * L)), Y n) := by
      funext n
      refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun j => ?_)) rfl
      · simp [e, Equiv.coe_fn_mk, liouvilleBlock]
      · simp only [e, Equiv.coe_fn_mk, liouvilleBlock]
        have harg : n + (K * L + j.1) + 1 = n + K * L + j.1 + 1 := by omega
        rw [harg]
    have heq1 : condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (liouvilleBlock ((K + 1) * L) n, Y n))) =
        condEntropy (prob (Icc 1 N) (logWeight N)
          (fun n => ((liouvilleBlock (K * L) n, liouvilleBlock L (n + K * L)), Y n))) := by
      rw [← condEntropy_equiv_fst _ _ _ _ e, hsplit_eq]
    rw [heq1]
    let P := prob (Icc 1 N) (logWeight N)
      (fun n => ((liouvilleBlock (K * L) n, liouvilleBlock L (n + K * L)), Y n))
    have hP0 : ∀ x, 0 ≤ P x := fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x
    have hP1 : ∑ x, P x = 1 := sum_prob _ _ (sum_logWeight hN) _
    have hpair := condEntropy_pair_le hP0 hP1
    have hm1 : (fun ab : (Fin (K * L) → Bool) × β => ∑ c : Fin L → Bool, P ((ab.1, c), ab.2)) =
        prob (Icc 1 N) (logWeight N) (fun n => (liouvilleBlock (K * L) n, Y n)) := by
      ext ⟨a, b⟩
      dsimp [P]
      unfold prob
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h1 : liouvilleBlock (K * L) n = a <;> by_cases h2 : Y n = b <;>
        simp [h1, h2, Prod.ext_iff]
    have hm2 : (fun cb : (Fin L → Bool) × β => ∑ a : Fin (K * L) → Bool, P ((a, cb.1), cb.2)) =
        prob (Icc 1 N) (logWeight N) (fun n => (liouvilleBlock L (n + K * L), Y n)) := by
      ext ⟨c, b⟩
      dsimp [P]
      unfold prob
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h1 : liouvilleBlock L (n + K * L) = c <;> by_cases h2 : Y n = b <;>
        simp [h1, h2, Prod.ext_iff]
    rw [hm1, hm2] at hpair
    rw [Fin.sum_univ_castSucc]
    exact hpair.trans (add_le_add ih (le_refl _))

private lemma condEntropy_mod_prod_le {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (hN : 0 < N) (X : ℕ → α)
    (ps : List ℕ) (hcop : ps.Pairwise Nat.Coprime) (hpos : ∀ p ∈ ps, 0 < p) :
    condEntropy (prob (Icc 1 N) (logWeight N)
      (fun n => ((⟨n % ps.prod, Nat.mod_lt n (List.prod_pos hpos)⟩ : Fin ps.prod), X n))) ≤
      (ps.map fun p => if hp : 0 < p then
        condEntropy (prob (Icc 1 N) (logWeight N) (fun n => ((⟨n % p, Nat.mod_lt n hp⟩ : Fin p), X n)))
        else 0).sum := by
  induction ps with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have hce := condEntropy_eq_zero_of_card_eq_one
      (prob (Icc 1 N) (logWeight N)
        (fun n => ((⟨n % ([] : List ℕ).prod, Nat.mod_lt n (List.prod_pos hpos)⟩ : Fin ([] : List ℕ).prod), X n)))
      (by rw [Fintype.card_fin, List.prod_nil])
    exact hce.le
  | cons q qs ih =>
    have hq_pos : 0 < q := hpos q List.mem_cons_self
    have hqs_pos : ∀ p ∈ qs, 0 < p := fun p hp => hpos p (List.mem_cons_of_mem q hp)
    have hqs_prod_pos : 0 < qs.prod := List.prod_pos hqs_pos
    have hq_cop : q.Coprime qs.prod :=
      Nat.coprime_list_prod_right_iff.mpr (List.pairwise_cons.mp hcop).1
    have hih := ih (List.pairwise_cons.mp hcop).2 hqs_pos
    let f : Fin (q * qs.prod) → Fin q × Fin qs.prod :=
      fun r => (⟨r.1 % q, Nat.mod_lt r.1 hq_pos⟩, ⟨r.1 % qs.prod, Nat.mod_lt r.1 hqs_prod_pos⟩)
    have hf_inj : Function.Injective f := by
      intro r1 r2 hr
      simp only [f, Prod.mk.injEq, Fin.ext_iff] at hr
      have hc := Nat.modEq_and_modEq_iff_modEq_mul hq_cop |>.mp ⟨hr.1, hr.2⟩
      change r1.1 % (q * qs.prod) = r2.1 % (q * qs.prod) at hc
      rw [Nat.mod_eq_of_lt r1.2, Nat.mod_eq_of_lt r2.2] at hc
      exact Fin.ext hc
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩
    let e : Fin (q * qs.prod) ≃ Fin q × Fin qs.prod := Equiv.ofBijective f hf_bij
    have he_eq : (fun n => (e ⟨n % (q * qs.prod), Nat.mod_lt n (Nat.mul_pos hq_pos hqs_prod_pos)⟩, X n)) =
        fun n => ((⟨n % q, Nat.mod_lt n hq_pos⟩, ⟨n % qs.prod, Nat.mod_lt n hqs_prod_pos⟩), X n) := by
      funext n
      refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) rfl
      · simp [e, f, Nat.mod_mod_of_dvd _ (dvd_mul_right q qs.prod)]
      · simp [e, f, Nat.mod_mod_of_dvd _ (dvd_mul_left qs.prod q)]
    have hprod_eq : (q :: qs).prod = q * qs.prod := List.prod_cons
    have heq1 : condEntropy (prob (Icc 1 N) (logWeight N)
          (fun n => ((⟨n % (q :: qs).prod, Nat.mod_lt n (List.prod_pos hpos)⟩ : Fin (q :: qs).prod), X n))) =
        condEntropy (prob (Icc 1 N) (logWeight N)
          (fun n => ((⟨n % (q * qs.prod), Nat.mod_lt n (Nat.mul_pos hq_pos hqs_prod_pos)⟩ : Fin (q * qs.prod)), X n))) := by
      let e0 : Fin (q :: qs).prod ≃ Fin (q * qs.prod) := Fin.castOrderIso hprod_eq |>.toEquiv
      rw [← condEntropy_equiv_fst _ _ _ _ e0]
      congr 1
    rw [heq1, ← condEntropy_equiv_fst _ _ _ _ e, he_eq]
    let P := prob (Icc 1 N) (logWeight N)
      (fun n => (((⟨n % q, Nat.mod_lt n hq_pos⟩ : Fin q),
        (⟨n % qs.prod, Nat.mod_lt n hqs_prod_pos⟩ : Fin qs.prod)), X n))
    have hP0 : ∀ x, 0 ≤ P x := fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x
    have hP1 : ∑ x, P x = 1 := sum_prob _ _ (sum_logWeight hN) _
    have hpair := condEntropy_pair_le hP0 hP1
    have hm1 : (fun ab : Fin q × α => ∑ c : Fin qs.prod, P ((ab.1, c), ab.2)) =
        prob (Icc 1 N) (logWeight N) (fun n => ((⟨n % q, Nat.mod_lt n hq_pos⟩ : Fin q), X n)) := by
      ext ⟨a, b⟩
      dsimp [P]
      unfold prob
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h1 : (⟨n % q, Nat.mod_lt n hq_pos⟩ : Fin q) = a <;> by_cases h2 : X n = b <;>
        simp [h1, h2, Prod.ext_iff]
    have hm2 : (fun cb : Fin qs.prod × α => ∑ a : Fin q, P ((a, cb.1), cb.2)) =
        prob (Icc 1 N) (logWeight N) (fun n => ((⟨n % qs.prod, Nat.mod_lt n hqs_prod_pos⟩ : Fin qs.prod), X n)) := by
      ext ⟨c, b⟩
      dsimp [P]
      unfold prob
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h1 : (⟨n % qs.prod, Nat.mod_lt n hqs_prod_pos⟩ : Fin qs.prod) = c <;> by_cases h2 : X n = b <;>
        simp [h1, h2, Prod.ext_iff]
    rw [hm1, hm2] at hpair
    simp only [List.map_cons, List.sum_cons, dif_pos hq_pos]
    exact hpair.trans (add_le_add (le_refl _) hih)

-- Part 4: Liouville correlations, dyadic entropy decrement, and main theorem

private lemma mutualInfo_eq_sub_condEntropy_swap {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) :
    mutualInfo (prob S w (fun n => (X n, Y n))) =
      entropy (prob S w Y) - condEntropy (prob S w (fun n => (Y n, X n))) := by
  let e : α × β ≃ β × α := Equiv.prodComm α β
  have he : entropy (prob S w (fun n => (X n, Y n))) =
      entropy (prob S w (fun n => (Y n, X n))) := by
    rw [← entropy_equiv e]
    congr 1
    ext ⟨a, b⟩
    unfold prob
    congr 1
    ext n
    simp only [e, Prod.ext_iff, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Finset.mem_filter]
    tauto
  have hm1 : (fun a => ∑ b : β, prob S w (fun n => (X n, Y n)) (a, b)) = prob S w X := by
    ext a; exact prob_marginal_fst S w X Y a
  have hm2 : (fun b => ∑ a : α, prob S w (fun n => (X n, Y n)) (a, b)) = prob S w Y := by
    ext b; exact prob_marginal_snd S w X Y b
  have hm3 : (fun a => ∑ b : β, prob S w (fun n => (Y n, X n)) (b, a)) = prob S w X := by
    ext a; exact prob_marginal_snd S w Y X a
  unfold mutualInfo condEntropy
  rw [hm1, hm2, hm3, he]
  ring

private lemma mutualInfo_le_entropy_snd {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (N : ℕ) (hN : 0 < N) (X : ℕ → α) (Y : ℕ → β) :
    mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X n, Y n))) ≤
      entropy (prob (Icc 1 N) (logWeight N) Y) := by
  rw [mutualInfo_eq_sub_condEntropy_swap]
  have hce : 0 ≤ condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (Y n, X n))) :=
    condEntropy_nonneg (fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x)
  linarith

private lemma mutualInfo_nonneg {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (N : ℕ) (hN : 0 < N) (X : ℕ → α) (Y : ℕ → β) :
    0 ≤ mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X n, Y n))) := by
  let P := prob (Icc 1 N) (logWeight N) (fun n => (X n, Y n))
  have hp0 : ∀ x, 0 ≤ P x := fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x
  have hp1 : ∑ x, P x = 1 := sum_prob _ _ (sum_logWeight hN) _
  let p1 : α → ℝ := fun a => ∑ b : β, P (a, b)
  let p2 : β → ℝ := fun b => ∑ a : α, P (a, b)
  rw [← klDiv_cond_eq_mutualInfo hp0]
  refine Finset.sum_nonneg fun b _ => ?_
  by_cases hb : p2 b = 0
  · have ha0 : ∀ a, P (a, b) = 0 := fun a =>
      le_antisymm (le_trans (Finset.single_le_sum (fun x _ => hp0 (x, b)) (Finset.mem_univ a)) hb.le) (hp0 (a, b))
    simp [ha0]
  · have hbpos : 0 < p2 b := lt_of_le_of_ne (Finset.sum_nonneg fun a _ => hp0 (a, b)) (Ne.symm hb)
    refine mul_nonneg hbpos.le (klDiv_nonneg (fun a => div_nonneg (hp0 (a, b)) hbpos.le)
      (fun a => Finset.sum_nonneg fun b' _ => hp0 (a, b'))
      (by rw [← Finset.sum_div]; exact div_self hbpos.ne')
      (by rw [← Fintype.sum_prod_type]; exact hp1)
      (fun a ha => by
        have : P (a, b) ≤ p1 a := Finset.single_le_sum (fun b' _ => hp0 (a, b')) (Finset.mem_univ b)
        have : P (a, b) = 0 := le_antisymm (this.trans ha.le) (hp0 (a, b))
        simp [this]))

private lemma liouville_sq_one {n : ℕ} (hn : n ≠ 0) : (liouville n : ℝ) ^ 2 = 1 := by
  rw [liouville_apply hn]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma liouville_abs_le_one (n : ℕ) : |(liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [liouville_apply hn]
    push_cast
    simp [abs_pow]

private lemma liouville_bool_val {n : ℕ} (hn : n ≠ 0) :
    (if decide (liouville n = 1) then (1 : ℝ) else -1) = (liouville n : ℝ) := by
  rw [liouville_apply hn]
  by_cases he : Even (cardFactors n)
  · simp [he.neg_one_pow]
  · have ho : Odd (cardFactors n) := Nat.not_even_iff_odd.mp he
    simp [ho.neg_one_pow]

private lemma liouville_prime_mul {p : ℕ} (hp : p.Prime) (n : ℕ) :
    liouville (p * n) = -liouville n := by
  rw [liouville_apply_mul, liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
  norm_num

private lemma logExp_liouville_eq (N h : ℕ) :
    logExp N (fun n => (liouville n * liouville (n + h) : ℝ)) =
      (∑ i ∈ range N, (liouville (i + 1) * liouville (i + 1 + h) : ℝ) / (i + 1 : ℝ)) /
        (harmonic N : ℝ) := by
  unfold logExp logWeight
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  refine (Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_).symm
  · intro i hi; simp only [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i1 _ i2 _ heq; omega
  · intro n hn; simp only [Finset.mem_Icc] at hn; exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    push_cast
    ring

private lemma logExp_prime_div_close (N p a : ℕ) (hN : 0 < N) (hp : p.Prime) :
    |logExp N (fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + a * p) : ℝ)) -
      logExp N (fun n => (liouville n * liouville (n + a) : ℝ))| ≤
      (p : ℝ) / (harmonic N : ℝ) := by
  have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
  have hreidx : logExp N (fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + a * p) : ℝ)) =
      ∑ r ∈ Icc 1 (N / p), logWeight N r * (liouville r * liouville (r + a) : ℝ) := by
    unfold logExp
    have hfilt : ∑ n ∈ Icc 1 N, logWeight N n *
        ((if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + a * p) : ℝ)) =
        ∑ n ∈ (Icc 1 N).filter (p ∣ ·), logWeight N n * (p : ℝ) * (liouville n * liouville (n + a * p) : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with h <;> ring
    rw [hfilt]
    refine (Finset.sum_bij (fun r _ => p * r) ?_ ?_ ?_ ?_).symm
    · intro r hr
      simp only [Finset.mem_Icc, Finset.mem_filter] at hr ⊢
      have hpr1 : 1 ≤ p * r := Nat.mul_pos hp.pos hr.1
      have hprN : p * r ≤ N := (Nat.mul_le_mul_left p hr.2).trans (Nat.mul_div_le N p)
      exact ⟨⟨hpr1, hprN⟩, dvd_mul_right p r⟩
    · intro r1 _ r2 _ heq
      exact Nat.eq_of_mul_eq_mul_left hp.pos heq
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨r, rfl⟩ := hn.2
      have hr1 : 1 ≤ r := by
        by_contra h0
        have : r = 0 := by omega
        subst this
        omega
      have hrN : r ≤ N / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact hn.1.2)
      exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrN⟩, rfl⟩
    · intro r _
      have hw : logWeight N (p * r) * (p : ℝ) = logWeight N r := by
        unfold logWeight
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        push_cast
        field_simp [hp0]
      have hl : (liouville (p * r) * liouville (p * r + a * p) : ℝ) =
          (liouville r * liouville (r + a) : ℝ) := by
        rw [show p * r + a * p = p * (r + a) by ring, liouville_prime_mul hp, liouville_prime_mul hp]
        push_cast
        ring
      rw [hw, hl]
  have hsplit : Icc 1 N = Icc 1 (N / p) ∪ Icc (N / p + 1) N := by
    have hdiv_le : N / p ≤ N := Nat.div_le_self N p
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨hr1, hrN⟩
      rcases le_or_gt r (N / p) with h | h
      · exact Or.inl ⟨hr1, h⟩
      · exact Or.inr ⟨h, hrN⟩
    · rintro (⟨hr1, hr2⟩ | ⟨hr1, hr2⟩)
      · exact ⟨hr1, hr2.trans hdiv_le⟩
      · exact ⟨le_trans (Nat.le_add_left 1 (N / p)) hr1, hr2⟩
  have hdisj : Disjoint (Icc 1 (N / p)) (Icc (N / p + 1) N) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hreidx]
  unfold logExp
  rw [hsplit, Finset.sum_union hdisj]
  have hsub_eq : (∑ r ∈ Icc 1 (N / p), logWeight N r * (liouville r * liouville (r + a) : ℝ)) -
      (∑ r ∈ Icc 1 (N / p), logWeight N r * (liouville r * liouville (r + a) : ℝ) +
       ∑ r ∈ Icc (N / p + 1) N, logWeight N r * (liouville r * liouville (r + a) : ℝ)) =
      -(∑ r ∈ Icc (N / p + 1) N, logWeight N r * (liouville r * liouville (r + a) : ℝ)) := by ring
  rw [hsub_eq, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have htail_le : ∑ r ∈ Icc (N / p + 1) N, |logWeight N r * (liouville r * liouville (r + a) : ℝ)| ≤
      ∑ r ∈ Icc (N / p + 1) N, logWeight N r := by
    refine Finset.sum_le_sum fun r _ => ?_
    rw [abs_mul, abs_of_nonneg (logWeight_nonneg hN)]
    have hliou : |(liouville r * liouville (r + a) : ℝ)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (liouville_abs_le_one r) (abs_nonneg _) (liouville_abs_le_one (r + a))
    nlinarith [logWeight_nonneg hN (n := r)]
  refine htail_le.trans ?_
  unfold logWeight
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hHpos.le
  by_cases hNp : N < p
  · have hdiv0 : N / p = 0 := Nat.div_eq_of_lt hNp
    rw [hdiv0]
    calc ∑ r ∈ Icc 1 N, (r : ℝ)⁻¹
        ≤ (N : ℝ) := by simpa using sum_inv_Icc_le 1 N (le_refl 1)
      _ ≤ (p : ℝ) := by exact_mod_cast hNp.le
  · have hcard_le : N - N / p ≤ p * (N / p + 1) := by
      have hlt : N < p * (N / p + 1) := by
        have := Nat.div_add_mod N p
        have hmod : N % p < p := Nat.mod_lt N hp.pos
        nlinarith
      exact (Nat.sub_le N (N / p)).trans hlt.le
    have hinv_le (r : ℕ) (hr : r ∈ Icc (N / p + 1) N) :
        (r : ℝ)⁻¹ ≤ ((N / p + 1 : ℕ) : ℝ)⁻¹ := by
      have hr1 : N / p + 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hpos : (0 : ℝ) < ((N / p + 1 : ℕ) : ℝ) := by positivity
      exact inv_anti₀ hpos (by exact_mod_cast hr1)
    calc ∑ r ∈ Icc (N / p + 1) N, (r : ℝ)⁻¹
        ≤ ∑ _ ∈ Icc (N / p + 1) N, ((N / p + 1 : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum hinv_le
      _ = ((N - N / p : ℕ) : ℝ) * ((N / p + 1 : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.succ_sub_succ]
      _ ≤ ((p * (N / p + 1) : ℕ) : ℝ) * ((N / p + 1 : ℕ) : ℝ)⁻¹ := by
          gcongr
      _ = (p : ℝ) := by
          have hpos : ((N / p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hpos]

private lemma cauchy_schwarz_sqrt_weighted {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hd : ∀ i ∈ s, 0 ≤ d i) :
    ∑ i ∈ s, w i * Real.sqrt (2 * d i) ≤
      Real.sqrt (2 * (∑ i ∈ s, w i) * (∑ i ∈ s, w i * d i)) := by
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, w i * Real.sqrt (2 * d i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.sqrt_nonneg _)
  have hsq : (∑ i ∈ s, w i * Real.sqrt (2 * d i)) ^ 2 ≤
      2 * (∑ i ∈ s, w i) * (∑ i ∈ s, w i * d i) := by
    have heq : ∑ i ∈ s, w i * Real.sqrt (2 * d i) =
        ∑ i ∈ s, Real.sqrt (w i) * Real.sqrt (w i * (2 * d i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Real.sqrt_mul (hw i hi), ← mul_assoc, Real.mul_self_sqrt (hw i hi)]
    rw [heq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i * (2 * d i)))
    have hs1 : ∑ i ∈ s, (Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, w i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
    have hs2 : ∑ i ∈ s, (Real.sqrt (w i * (2 * d i))) ^ 2 = 2 * ∑ i ∈ s, w i * d i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Real.sq_sqrt (mul_nonneg (hw i hi) (by linarith [hd i hi]))]
      ring
    rw [hs1, hs2] at hcs
    linarith
  calc ∑ i ∈ s, w i * Real.sqrt (2 * d i)
      = Real.sqrt ((∑ i ∈ s, w i * Real.sqrt (2 * d i)) ^ 2) := (Real.sqrt_sq hsum_nonneg).symm
    _ ≤ Real.sqrt (2 * (∑ i ∈ s, w i) * (∑ i ∈ s, w i * d i)) := Real.sqrt_le_sqrt hsq

private lemma correlation_diff_le_sqrt_mutualInfo (N p c L : ℕ) (hN : 0 < N) (hp : p.Prime)
    (hc : 0 < c) (hL : (c + 1) * p ≤ L) :
    let X := liouvilleBlock L
    let Y : ℕ → Fin p := fun n => ⟨n % p, Nat.mod_lt n hp.pos⟩
    let P := prob (Icc 1 N) (logWeight N) (fun n => (X n, Y n))
    |logExp N (fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + c * p) : ℝ)) -
      logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))| ≤
      Real.sqrt (2 * mutualInfo P) + 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) +
        3 * (p : ℝ) / (harmonic N : ℝ) := by
  intro X Y P
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
  let F0 : ℕ → ℝ := fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + c * p) : ℝ)
  have hF0_bnd (n : ℕ) : |F0 n| ≤ (p : ℝ) := by
    dsimp [F0]
    by_cases hd : p ∣ n
    · simp only [hd, ↓reduceIte, abs_mul]
      rw [abs_of_pos hp_pos]
      have hli : |(liouville n : ℝ)| * |(liouville (n + c * p) : ℝ)| ≤ 1 :=
        mul_le_one₀ (liouville_abs_le_one _) (abs_nonneg _) (liouville_abs_le_one _)
      calc (p : ℝ) * (|(liouville n : ℝ)| * |(liouville (n + c * p) : ℝ)|)
          ≤ (p : ℝ) * 1 := mul_le_mul_of_nonneg_left hli hp_pos.le
        _ = (p : ℝ) := mul_one _
    · simp [hd, hp_pos.le]
  have hshift_j (j : ℕ) (hj : j ∈ Icc 1 p) :
      |logExp N (fun n => F0 (n + j)) - logExp N F0| ≤ 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) := by
    have hjle : (j : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hsh := logExp_shift N j hN F0 (p : ℝ) hp_pos.le hF0_bnd
    calc |logExp N (fun n => F0 (n + j)) - logExp N F0|
        ≤ 3 * (p : ℝ) * (j : ℝ) / (harmonic N : ℝ) := hsh
      _ ≤ 3 * (p : ℝ) * (p : ℝ) / (harmonic N : ℝ) := by gcongr
      _ = 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) := by ring
  let G : ℕ → ℝ := fun n => ∑ j ∈ Icc 1 p,
    (if p ∣ n + j then (1 : ℝ) else 0) * (liouville (n + j) * liouville (n + j + c * p) : ℝ)
  have havg_j : |logExp N G - logExp N F0| ≤ 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) := by
    have hG_eq : logExp N G = (∑ j ∈ Icc 1 p, logExp N (fun n => F0 (n + j))) / (p : ℝ) := by
      unfold logExp
      simp_rw [G, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [F0]
      rw [show n + j + c * p = n + c * p + j by omega]
      split_ifs with h
      · field_simp [hp_pos.ne']
      · simp
    rw [hG_eq]
    have hdiff_eq : (∑ j ∈ Icc 1 p, logExp N (fun n => F0 (n + j))) / (p : ℝ) - logExp N F0 =
        (∑ j ∈ Icc 1 p, (logExp N (fun n => F0 (n + j)) - logExp N F0)) / (p : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : p + 1 - 1 = p := by omega
      rw [hcard]
      field_simp [hp_pos.ne']
    rw [hdiff_eq, abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Icc 1 p, |logExp N (fun n => F0 (n + j)) - logExp N F0|
        ≤ ∑ _ ∈ Icc 1 p, (3 * (p : ℝ) ^ 2 / (harmonic N : ℝ)) := Finset.sum_le_sum hshift_j
      _ = (p : ℝ) * (3 * (p : ℝ) ^ 2 / (harmonic N : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : p + 1 - 1 = p := by omega
          rw [hcard]
      _ = 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) * (p : ℝ) := by ring
  have hL1 : p ≤ L := le_trans (Nat.le_mul_of_pos_left p (by omega)) hL
  let idx1 (r : Fin p) : Fin L := ⟨p - r.1 - 1, by
    have hr : r.1 < p := r.2
    have hp1 : 1 ≤ p := hp.one_le
    omega⟩
  let idx2 (r : Fin p) : Fin L := ⟨p - r.1 + c * p - 1, by
    have hr : r.1 < p := r.2
    have h1 : p - r.1 ≤ p := Nat.sub_le p r.1
    have h2 : 1 ≤ p - r.1 := by omega
    have h3 : p + c * p = (c + 1) * p := by ring
    omega⟩
  let g (r : Fin p) (x : Fin L → Bool) : ℝ :=
    (if x (idx1 r) then 1 else -1) * (if x (idx2 r) then 1 else -1)
  have hg_abs (r : Fin p) (x : Fin L → Bool) : |g r x| ≤ 1 := by
    dsimp [g]
    rw [abs_mul]
    have h1 : |(if x (idx1 r) then (1 : ℝ) else -1)| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |(if x (idx2 r) then (1 : ℝ) else -1)| ≤ 1 := by split_ifs <;> norm_num
    exact mul_le_one₀ h1 (abs_nonneg _) h2
  have hg_match (n : ℕ) (r : Fin p) :
      g r (X n) = (liouville (n + (p - r.1)) * liouville (n + (p - r.1) + c * p) : ℝ) := by
    have hr : r.1 < p := r.2
    have h1 : n + (p - r.1 - 1) + 1 = n + (p - r.1) := by omega
    have h2 : n + (p - r.1 + c * p - 1) + 1 = n + (p - r.1) + c * p := by omega
    simp only [g, idx1, idx2, X, liouvilleBlock, h1, h2,
      liouville_bool_val (by omega : n + (p - r.1) ≠ 0),
      liouville_bool_val (by omega : n + (p - r.1) + c * p ≠ 0)]
  have hG_eq_g (n : ℕ) : G n = g (Y n) (X n) := by
    dsimp [G]
    let j0 : ℕ := p - (Y n).1
    have hj0_mem : j0 ∈ Icc 1 p := by
      have : (Y n).1 < p := (Y n).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj0_dvd : p ∣ n + j0 := by
      dsimp [j0, Y]
      have hmod : n % p < p := Nat.mod_lt n hp.pos
      have heq : n + (p - n % p) = (n / p + 1) * p := by
        have hdm := Nat.div_add_mod n p
        have hsum : n = p * (n / p) + n % p := hdm.symm
        calc n + (p - n % p) = (p * (n / p) + n % p) + (p - n % p) := by
              conv_lhs => lhs; rw [hsum]
          _ = p * (n / p) + p := by omega
          _ = (n / p + 1) * p := by ring
      rw [heq]
      exact dvd_mul_left p (n / p + 1)
    have huniq (j : ℕ) (hj : j ∈ Icc 1 p) : p ∣ n + j ↔ j = j0 := by
      constructor
      · intro hdvd
        have hj1 : 1 ≤ j ∧ j ≤ p := Finset.mem_Icc.mp hj
        have hj01 : 1 ≤ j0 ∧ j0 ≤ p := Finset.mem_Icc.mp hj0_mem
        rcases le_total j j0 with h | h
        · have hd : p ∣ j0 - j := by
            have := Nat.dvd_sub hj0_dvd hdvd
            rwa [show n + j0 - (n + j) = j0 - j by omega] at this
          have hlt : j0 - j < p := by omega
          have hz := Nat.eq_zero_of_dvd_of_lt hd hlt
          omega
        · have hd : p ∣ j - j0 := by
            have := Nat.dvd_sub hdvd hj0_dvd
            rwa [show n + j - (n + j0) = j - j0 by omega] at this
          have hlt : j - j0 < p := by omega
          have hz := Nat.eq_zero_of_dvd_of_lt hd hlt
          omega
      · rintro rfl; exact hj0_dvd
    have hsum_single : ∑ j ∈ Icc 1 p,
        (if p ∣ n + j then (1 : ℝ) else 0) * (liouville (n + j) * liouville (n + j + c * p) : ℝ) =
        (liouville (n + j0) * liouville (n + j0 + c * p) : ℝ) := by
      rw [← Finset.add_sum_erase (Icc 1 p) _ hj0_mem]
      rw [if_pos hj0_dvd, one_mul]
      have hzero : ∑ j ∈ (Icc 1 p).erase j0,
          (if p ∣ n + j then (1 : ℝ) else 0) * (liouville (n + j) * liouville (n + j + c * p) : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hmem := Finset.mem_of_mem_erase hj
        have hne := Finset.ne_of_mem_erase hj
        rw [if_neg (fun hd => hne ((huniq j hmem).mp hd)), zero_mul]
      rw [hzero, add_zero]
    rw [hsum_single, hg_match n (Y n)]
  have hlogG_sum : logExp N G = ∑ r : Fin p, ∑ x : Fin L → Bool, P (x, r) * g r x := by
    unfold logExp
    simp_rw [hG_eq_g]
    have hpart : ∀ n ∈ Icc 1 N, logWeight N n * g (Y n) (X n) =
        ∑ r : Fin p, ∑ x : Fin L → Bool, if (X n, Y n) = (x, r) then logWeight N n * g r x else 0 := by
      intro n _
      rw [Finset.sum_comm]
      have h1 : ∀ x : Fin L → Bool,
          (∑ r : Fin p, if (X n, Y n) = (x, r) then logWeight N n * g r x else 0) =
          if X n = x then logWeight N n * g (Y n) x else 0 := by
        intro x
        by_cases hx : X n = x
        · simp [hx, Prod.ext_iff]
        · simp [hx, Prod.ext_iff]
      simp_rw [h1]
      simp
    rw [Finset.sum_congr rfl hpart]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [P]
    unfold prob
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  let p1 : (Fin L → Bool) → ℝ := fun x => ∑ r : Fin p, P (x, r)
  let p2 : Fin p → ℝ := fun r => ∑ x : Fin L → Bool, P (x, r)
  have hp0 : ∀ x, 0 ≤ P x := fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x
  have hp1_sum : ∑ x, P x = 1 := sum_prob _ _ (sum_logWeight hN) _
  have hp2_nonneg (r : Fin p) : 0 ≤ p2 r := Finset.sum_nonneg fun x _ => hp0 (x, r)
  have hp2_sum : ∑ r : Fin p, p2 r = 1 := by
    dsimp [p2]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hp1_sum
  have hp1_eq (x : Fin L → Bool) : p1 x = prob (Icc 1 N) (logWeight N) X x :=
    prob_marginal_fst (Icc 1 N) (logWeight N) X Y x
  have hlog_uncond (r : Fin p) :
      |∑ x : Fin L → Bool, p1 x * g r x -
        logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))| ≤
        3 * (p : ℝ) / (harmonic N : ℝ) := by
    have heq_exp : ∑ x : Fin L → Bool, p1 x * g r x =
        logExp N (fun n => (liouville (n + (p - r.1)) * liouville (n + (p - r.1) + c * p) : ℝ)) := by
      have h1 : logExp N (fun n => g r (X n)) = ∑ x : Fin L → Bool, p1 x * g r x := by
        unfold logExp
        have hpart : ∀ n ∈ Icc 1 N, logWeight N n * g r (X n) =
            ∑ x : Fin L → Bool, if X n = x then logWeight N n * g r x else 0 := fun n _ => by simp
        rw [Finset.sum_congr rfl hpart, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hp1_eq x]
        unfold prob
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
      rw [← h1]
      unfold logExp
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only
      rw [hg_match n r]
    rw [heq_exp]
    have hf : ∀ n, |(liouville n * liouville (n + c * p) : ℝ)| ≤ 1 := fun n => by
      rw [abs_mul]
      exact mul_le_one₀ (liouville_abs_le_one _) (abs_nonneg _) (liouville_abs_le_one _)
    have hsh := logExp_shift N (p - r.1) hN (fun n => (liouville n * liouville (n + c * p) : ℝ)) 1
      zero_le_one hf
    have hle_p : ((p - r.1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p r.1
    calc |logExp N (fun n => (liouville (n + (p - r.1)) * liouville (n + (p - r.1) + c * p) : ℝ)) -
            logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))|
        = |logExp N (fun n => (liouville (n + (p - r.1)) * liouville ((n + (p - r.1)) + c * p) : ℝ)) -
            logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))| := by rfl
      _ ≤ 3 * 1 * ((p - r.1 : ℕ) : ℝ) / (harmonic N : ℝ) := hsh
      _ ≤ 3 * (p : ℝ) / (harmonic N : ℝ) := by
          rw [mul_one]
          gcongr
  have havg_uncond :
      |(∑ r : Fin p, p2 r * ∑ x : Fin L → Bool, p1 x * g r x) -
        logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))| ≤
        3 * (p : ℝ) / (harmonic N : ℝ) := by
    have heq : (∑ r : Fin p, p2 r * ∑ x : Fin L → Bool, p1 x * g r x) -
        logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)) =
        ∑ r : Fin p, p2 r * (∑ x : Fin L → Bool, p1 x * g r x -
          logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))) := by
      have hsum2 : ∑ r : Fin p, p2 r * logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)) =
          logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)) := by
        rw [← Finset.sum_mul, hp2_sum, one_mul]
      conv_lhs => rhs; rw [← hsum2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin p, |p2 r * (∑ x : Fin L → Bool, p1 x * g r x -
            logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)))|
        ≤ ∑ r : Fin p, p2 r * (3 * (p : ℝ) / (harmonic N : ℝ)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul, abs_of_nonneg (hp2_nonneg r)]
          exact mul_le_mul_of_nonneg_left (hlog_uncond r) (hp2_nonneg r)
      _ = 3 * (p : ℝ) / (harmonic N : ℝ) := by rw [← Finset.sum_mul, hp2_sum, one_mul]
  let d (r : Fin p) : ℝ := klDiv (fun x => P (x, r) / p2 r) p1
  have hd_nonneg (r : Fin p) : 0 ≤ d r := by
    by_cases hr : p2 r = 0
    · have ha0 : ∀ x, P (x, r) = 0 := fun x =>
        le_antisymm (le_trans (Finset.single_le_sum (fun y _ => hp0 (y, r)) (Finset.mem_univ x)) hr.le)
          (hp0 (x, r))
      simp [d, klDiv, ha0]
    · have hrpos : 0 < p2 r := lt_of_le_of_ne (hp2_nonneg r) (Ne.symm hr)
      refine klDiv_nonneg (fun x => div_nonneg (hp0 (x, r)) hrpos.le)
        (fun x => Finset.sum_nonneg fun r' _ => hp0 (x, r'))
        (by rw [← Finset.sum_div]; exact div_self hrpos.ne')
        (by dsimp [p1]; rw [← Fintype.sum_prod_type]; exact hp1_sum)
        (fun x hx => by
          have : P (x, r) ≤ p1 x := Finset.single_le_sum (fun r' _ => hp0 (x, r')) (Finset.mem_univ r)
          have : P (x, r) = 0 := le_antisymm (this.trans hx.le) (hp0 (x, r))
          simp [this])
  have hpinsker_r (r : Fin p) :
      |(∑ x : Fin L → Bool, P (x, r) * g r x) - p2 r * ∑ x : Fin L → Bool, p1 x * g r x| ≤
        p2 r * Real.sqrt (2 * d r) := by
    by_cases hr : p2 r = 0
    · have ha0 : ∀ x, P (x, r) = 0 := fun x =>
        le_antisymm (le_trans (Finset.single_le_sum (fun y _ => hp0 (y, r)) (Finset.mem_univ x)) hr.le)
          (hp0 (x, r))
      simp [hr, ha0]
    · have hrpos : 0 < p2 r := lt_of_le_of_ne (hp2_nonneg r) (Ne.symm hr)
      have heq : (∑ x : Fin L → Bool, P (x, r) * g r x) - p2 r * ∑ x : Fin L → Bool, p1 x * g r x =
          p2 r * ∑ x : Fin L → Bool, (P (x, r) / p2 r - p1 x) * g r x := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        field_simp [hrpos.ne']
      rw [heq, abs_mul, abs_of_pos hrpos]
      refine mul_le_mul_of_nonneg_left ?_ hrpos.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have htv : ∑ x : Fin L → Bool, |(P (x, r) / p2 r - p1 x) * g r x| ≤
          ∑ x : Fin L → Bool, |P (x, r) / p2 r - p1 x| := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg_abs r x)
      refine htv.trans ?_
      exact pinsker_finite (fun x => div_nonneg (hp0 (x, r)) hrpos.le)
        (fun x => Finset.sum_nonneg fun r' _ => hp0 (x, r'))
        (by rw [← Finset.sum_div]; exact div_self hrpos.ne')
        (by dsimp [p1]; rw [← Fintype.sum_prod_type]; exact hp1_sum)
        (fun x hx => by
          have : P (x, r) ≤ p1 x := Finset.single_le_sum (fun r' _ => hp0 (x, r')) (Finset.mem_univ r)
          have : P (x, r) = 0 := le_antisymm (this.trans hx.le) (hp0 (x, r))
          simp [this])
  have hmi_diff :
      |logExp N G - ∑ r : Fin p, p2 r * ∑ x : Fin L → Bool, p1 x * g r x| ≤
        Real.sqrt (2 * mutualInfo P) := by
    rw [hlogG_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin p, |(∑ x : Fin L → Bool, P (x, r) * g r x) - p2 r * ∑ x : Fin L → Bool, p1 x * g r x|
        ≤ ∑ r : Fin p, p2 r * Real.sqrt (2 * d r) := Finset.sum_le_sum fun r _ => hpinsker_r r
      _ ≤ Real.sqrt (2 * (∑ r : Fin p, p2 r) * (∑ r : Fin p, p2 r * d r)) :=
          cauchy_schwarz_sqrt_weighted Finset.univ p2 d (fun r _ => hp2_nonneg r) (fun r _ => hd_nonneg r)
      _ = Real.sqrt (2 * mutualInfo P) := by
          rw [hp2_sum, mul_one]
          congr 2
          exact klDiv_cond_eq_mutualInfo hp0
  have htri1 := abs_sub_le (logExp N F0) (logExp N G)
    (logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)))
  have htri2 := abs_sub_le (logExp N G) (∑ r : Fin p, p2 r * ∑ x : Fin L → Bool, p1 x * g r x)
    (logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)))
  rw [abs_sub_comm (logExp N F0) (logExp N G)] at htri1
  change |logExp N F0 - logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))| ≤ _
  linarith

private def scaleStep (t : ℕ) : ℕ := 2 * Nat.log 2 (t + 4) + 3

private def scaleSeq (M0 : ℕ) : ℕ → ℕ
  | 0 => M0
  | t + 1 => scaleSeq M0 t + scaleStep t

private lemma scaleSeq_ge (M0 t : ℕ) : M0 ≤ scaleSeq M0 t := by
  induction t with
  | zero => exact le_refl _
  | succ t ih => exact ih.trans (Nat.le_add_right _ _)

private lemma scaleSeq_le (M0 t : ℕ) :
    scaleSeq M0 t ≤ (M0 + 4) * (t + 1) * (Nat.log 2 (t + 4) + 1) := by
  have hbound : ∀ k : ℕ, scaleSeq M0 k ≤ M0 + k * (2 * Nat.log 2 (k + 4) + 3) := by
    intro k
    induction k with
    | zero => simp [scaleSeq]
    | succ k ih =>
      have h2 : Nat.log 2 (k + 4) ≤ Nat.log 2 (k + 1 + 4) := Nat.log_mono_right (by omega)
      calc scaleSeq M0 (k + 1)
          = scaleSeq M0 k + scaleStep k := rfl
        _ ≤ M0 + k * (2 * Nat.log 2 (k + 4) + 3) + (2 * Nat.log 2 (k + 4) + 3) := by
            dsimp [scaleStep]; omega
        _ = M0 + (k + 1) * (2 * Nat.log 2 (k + 4) + 3) := by ring
        _ ≤ M0 + (k + 1) * (2 * Nat.log 2 (k + 1 + 4) + 3) := by gcongr
  have hbound_t := hbound t
  have hlog2 : 2 ≤ Nat.log 2 (t + 4) := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    omega
  have h3 : 2 * Nat.log 2 (t + 4) + 3 ≤ 4 * (Nat.log 2 (t + 4) + 1) := by omega
  have h4 : M0 ≤ M0 * (t + 1) * (Nat.log 2 (t + 4) + 1) := by
    have : 1 ≤ (t + 1) * (Nat.log 2 (t + 4) + 1) := Nat.mul_pos (by omega) (by omega)
    nlinarith
  have h5 : t * (2 * Nat.log 2 (t + 4) + 3) ≤ 4 * (t + 1) * (Nat.log 2 (t + 4) + 1) := by
    calc t * (2 * Nat.log 2 (t + 4) + 3)
        ≤ (t + 1) * (2 * Nat.log 2 (t + 4) + 3) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (t + 1) * (4 * (Nat.log 2 (t + 4) + 1)) := Nat.mul_le_mul_left _ h3
      _ = 4 * (t + 1) * (Nat.log 2 (t + 4) + 1) := by ring
  nlinarith

private lemma sum_inv_two_pow_scaleStep_le (T : ℕ) :
    ∑ t ∈ range T, ((2 ^ scaleStep t : ℕ) : ℝ)⁻¹ ≤ 1 / 6 := by
  have hterm (t : ℕ) : ((2 ^ scaleStep t : ℕ) : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (((t + 3 : ℕ) : ℝ)⁻¹ - ((t + 4 : ℕ) : ℝ)⁻¹) := by
    have hlt : t + 4 < 2 ^ (Nat.log 2 (t + 4) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (t + 4)
    have hpow : 2 * (t + 4) ^ 2 ≤ 2 ^ scaleStep t := by
      have h1 : t + 4 ≤ 2 * 2 ^ Nat.log 2 (t + 4) := by
        rw [pow_succ, mul_comm] at hlt
        omega
      have h2 : (t + 4) ^ 2 ≤ (2 * 2 ^ Nat.log 2 (t + 4)) ^ 2 := Nat.pow_le_pow_left h1 2
      have h3 : (2 * 2 ^ Nat.log 2 (t + 4)) ^ 2 = 4 * 2 ^ (2 * Nat.log 2 (t + 4)) := by ring
      have h4 : 2 * (2 * 2 ^ Nat.log 2 (t + 4)) ^ 2 = 2 ^ (2 * Nat.log 2 (t + 4) + 3) := by
        rw [h3, show 2 * (4 * 2 ^ (2 * Nat.log 2 (t + 4))) = 2 ^ 3 * 2 ^ (2 * Nat.log 2 (t + 4)) by ring,
            ← pow_add, add_comm 3]
      dsimp [scaleStep]
      omega
    have hle1 : ((2 ^ scaleStep t : ℕ) : ℝ)⁻¹ ≤ (2 * ((t + 4 : ℕ) : ℝ) ^ 2)⁻¹ := by
      have hpos : (0 : ℝ) < 2 * ((t + 4 : ℕ) : ℝ) ^ 2 := by positivity
      exact inv_anti₀ hpos (by exact_mod_cast hpow)
    have hle2 : (2 * ((t + 4 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        (1 / 2 : ℝ) * (((t + 3 : ℕ) : ℝ)⁻¹ - ((t + 4 : ℕ) : ℝ)⁻¹) := by
      have h1 : (0 : ℝ) < (t : ℝ) + 3 := by positivity
      have h2 : (0 : ℝ) < (t : ℝ) + 4 := by positivity
      push_cast
      rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div]
      have hid : 1 / 2 * (1 / ((t : ℝ) + 3) - 1 / ((t : ℝ) + 4)) =
          1 / (2 * ((t : ℝ) + 3) * ((t : ℝ) + 4)) := by
        field_simp
        ring
      rw [hid, one_div_le_one_div (by positivity) (by positivity)]
      nlinarith
    exact hle1.trans hle2
  refine (Finset.sum_le_sum fun t _ => hterm t).trans ?_
  rw [← Finset.mul_sum]
  have htel : ∑ t ∈ range T, (((t + 3 : ℕ) : ℝ)⁻¹ - ((t + 4 : ℕ) : ℝ)⁻¹) =
      (3 : ℝ)⁻¹ - ((T + 3 : ℕ) : ℝ)⁻¹ := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [htel]
  have : (0 : ℝ) ≤ ((T + 3 : ℕ) : ℝ)⁻¹ := by positivity
  linarith

private lemma sum_inv_scaleSeq_unbounded (M0 : ℕ) (B : ℝ) :
    ∃ T : ℕ, 0 < T ∧ B ≤ ∑ t ∈ range T, (scaleSeq M0 t : ℝ)⁻¹ := by
  have hharm : Tendsto (fun R : ℕ => (harmonic R : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun n => log_add_one_le_harmonic n)
    exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let C : ℝ := 2 * ((M0 + 4 : ℕ) : ℝ)
  have hC : 0 < C := by positivity
  have htarget : ∃ R : ℕ, 1 ≤ R ∧ B * C + 4 ≤ (harmonic (R + 4) : ℝ) := by
    have hev := (hharm.comp (tendsto_add_atTop_nat 4)).eventually (eventually_ge_atTop (B * C + 4))
    obtain ⟨R, hR⟩ := (hev.and (eventually_ge_atTop 1)).exists
    exact ⟨R, hR.2, hR.1⟩
  obtain ⟨R, hR1, hRharm⟩ := htarget
  refine ⟨2 ^ (R + 1), by positivity, ?_⟩
  have hstep_mono : ∀ t : ℕ, 1 ≤ t → scaleSeq M0 1 ≤ scaleSeq M0 t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0; exact le_refl _
      · exact (ih (by omega)).trans (Nat.le_add_right _ _)
  have hblock (k : ℕ) (hk : 1 ≤ k) :
      (2 * ((M0 + 4 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ))⁻¹ ≤
        ∑ t ∈ Ico (2 ^ k) (2 ^ (k + 1)), (scaleSeq M0 t : ℝ)⁻¹ := by
    have hterm (t : ℕ) (ht : t ∈ Ico (2 ^ k) (2 ^ (k + 1))) :
        (((M0 + 4) * 2 ^ (k + 1) * (k + 4) : ℕ) : ℝ)⁻¹ ≤ (scaleSeq M0 t : ℝ)⁻¹ := by
      have ht_ge : 2 ^ k ≤ t := (Finset.mem_Ico.mp ht).1
      have ht_lt : t < 2 ^ (k + 1) := (Finset.mem_Ico.mp ht).2
      have hpos : 0 < scaleSeq M0 t := by
        have hstep1 : 1 ≤ scaleSeq M0 1 := by
          rw [scaleSeq, scaleStep]
          omega
        have ht1 : 1 ≤ t := by
          have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
          omega
        exact Nat.le_trans hstep1 (hstep_mono t ht1)
      have hlog_le : Nat.log 2 (t + 4) ≤ k + 3 := by
        refine Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) ?_)
        have h1 : (4 : ℕ) < 2 ^ (k + 2) := by
          have : 2 ^ 3 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have h2 : t + 4 < 2 ^ (k + 1) + 2 ^ (k + 2) := by omega
        have h3 : 2 ^ (k + 1) ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 : 2 ^ (k + 2) ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ, mul_comm]
        linarith
      have hle_nat : scaleSeq M0 t ≤ (M0 + 4) * 2 ^ (k + 1) * (k + 4) := by
        have h1 : t + 1 ≤ 2 ^ (k + 1) := by omega
        have h2 : Nat.log 2 (t + 4) + 1 ≤ k + 4 := by omega
        calc scaleSeq M0 t
            ≤ (M0 + 4) * (t + 1) * (Nat.log 2 (t + 4) + 1) := scaleSeq_le M0 t
          _ ≤ (M0 + 4) * 2 ^ (k + 1) * (Nat.log 2 (t + 4) + 1) := by gcongr
          _ ≤ (M0 + 4) * 2 ^ (k + 1) * (k + 4) := by gcongr
      exact inv_anti₀ (by exact_mod_cast hpos) (by exact_mod_cast hle_nat)
    calc (2 * ((M0 + 4 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ))⁻¹
        = (2 ^ k : ℝ) * (((M0 + 4) * 2 ^ (k + 1) * (k + 4) : ℕ) : ℝ)⁻¹ := by
          push_cast
          rw [pow_succ]
          have h1 : (2 : ℝ) ^ k ≠ 0 := by positivity
          have h2 : ((M0 + 4 : ℕ) : ℝ) ≠ 0 := by positivity
          have h3 : ((k + 4 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2, h3]
      _ = ∑ _ ∈ Ico (2 ^ k) (2 ^ (k + 1)), (((M0 + 4) * 2 ^ (k + 1) * (k + 4) : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          congr 1
          have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
          rw [hsub]
          push_cast
          rfl
      _ ≤ ∑ t ∈ Ico (2 ^ k) (2 ^ (k + 1)), (scaleSeq M0 t : ℝ)⁻¹ := Finset.sum_le_sum hterm
  have hsum_blocks : ∑ k ∈ Icc 1 R, ∑ t ∈ Ico (2 ^ k) (2 ^ (k + 1)), (scaleSeq M0 t : ℝ)⁻¹ ≤
      ∑ t ∈ range (2 ^ (R + 1)), (scaleSeq M0 t : ℝ)⁻¹ := by
    have hdisj : (Icc 1 R : Set ℕ).PairwiseDisjoint (fun k => Ico (2 ^ k) (2 ^ (k + 1))) := by
      intro k1 _ k2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_Ico] at ht1 ht2
      rcases lt_or_gt_of_ne hne with h | h
      · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro t ht
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_range] at ht ⊢
    obtain ⟨k, ⟨_, hkR⟩, _, htk⟩ := ht
    exact htk.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hharm_sub : (harmonic (R + 4) : ℝ) - 4 ≤ ∑ k ∈ Icc 1 R, ((k + 4 : ℕ) : ℝ)⁻¹ := by
    have h1 : (harmonic (R + 4) : ℝ) = ∑ j ∈ (Icc 1 (R + 4) : Finset ℕ), (j : ℝ)⁻¹ :=
      harmonic_eq_sum_Icc (R + 4)
    have hsplit : (Icc 1 (R + 4) : Finset ℕ) = (Icc 1 4 : Finset ℕ) ∪ (Icc 5 (R + 4) : Finset ℕ) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Icc 1 4 : Finset ℕ) (Icc 5 (R + 4) : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have h4 : ∑ j ∈ (Icc 1 4 : Finset ℕ), (j : ℝ)⁻¹ ≤ 4 := by
      simpa using sum_inv_Icc_le 1 4 (le_refl 1)
    have hshift : ∑ j ∈ (Icc 5 (R + 4) : Finset ℕ), (j : ℝ)⁻¹ = ∑ k ∈ Icc 1 R, ((k + 4 : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun j _ => j - 4) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Icc] at hj1 hj2; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        exact ⟨k + 4, ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj; congr 2; omega
    rw [h1, hsplit, Finset.sum_union hdisj, hshift] at *
    linarith
  have hcombine : B ≤ ∑ k ∈ Icc 1 R, (2 * ((M0 + 4 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ))⁻¹ := by
    have heq : ∑ k ∈ Icc 1 R, (2 * ((M0 + 4 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ))⁻¹ =
        C⁻¹ * ∑ k ∈ Icc 1 R, ((k + 4 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [C]
      rw [mul_inv]
    rw [heq, ← div_eq_inv_mul, le_div_iff₀ hC]
    linarith
  exact hcombine.trans ((Finset.sum_le_sum fun k hk => hblock k (Finset.mem_Icc.mp hk).1).trans hsum_blocks)

private lemma dyadicPrimes_pairwise_coprime (m : ℕ) :
    (dyadicPrimes m).toList.Pairwise Nat.Coprime := by
  have hnodup : (dyadicPrimes m).toList.Nodup := Finset.nodup_toList _
  refine hnodup.pairwise_of_forall_ne fun p hp q hq hne => ?_
  have hp_prime : p.Prime := (Finset.mem_filter.mp ((Finset.mem_toList).mp hp)).2
  have hq_prime : q.Prime := (Finset.mem_filter.mp ((Finset.mem_toList).mp hq)).2
  exact (Nat.coprime_primes hp_prime hq_prime).mpr hne

private lemma dyadicPrimes_pos {m p : ℕ} (hp : p ∈ dyadicPrimes m) : 0 < p :=
  (Finset.mem_filter.mp hp).2.pos

private lemma entropy_le_block_mul_log2 (N L : ℕ) (hN : 0 < N) :
    entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock L)) ≤ (L : ℝ) * Real.log 2 := by
  have h0 : ∀ x, 0 ≤ prob (Icc 1 N) (logWeight N) (liouvilleBlock L) x :=
    fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x
  have h1 : ∑ x, prob (Icc 1 N) (logWeight N) (liouvilleBlock L) x = 1 :=
    sum_prob _ _ (sum_logWeight hN) _
  have hle := entropy_le_log_card h0 h1
  have hcard : Fintype.card (Fin L → Bool) = 2 ^ L := by simp
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hle
  exact hle

private lemma block_entropy_div_le_log2 (N L : ℕ) (hN : 0 < N) (hL : 0 < L) :
    entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock L)) / (L : ℝ) ≤ Real.log 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [div_le_iff₀ hL_pos, mul_comm (Real.log 2) (L : ℝ)]
  exact entropy_le_block_mul_log2 N L hN

private lemma block_entropy_div_nonneg (N L : ℕ) (hN : 0 < N) :
    0 ≤ entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock L)) / (L : ℝ) :=
  div_nonneg (entropy_nonneg
    (fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x)
    (fun x => prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ x))
    (by positivity)

private lemma sum_range_sub_rev (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (f t - f (t + 1)) = f 0 - f T := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, ih]; ring

private lemma entropy_liouvilleBlock_congr (N L1 L2 : ℕ) (hL : L1 = L2) :
    entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock L1)) =
      entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock L2)) := by
  subst hL
  rfl

private lemma condEntropy_prod_unit {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (hN : 0 < N) (Z : ℕ → α) :
    condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (Z n, ()))) =
    entropy (prob (Icc 1 N) (logWeight N) Z) := by
  unfold condEntropy
  have hm2 : (fun b : Unit => ∑ a : α,
      prob (Icc 1 N) (logWeight N) (fun n => (Z n, ())) (a, b)) = fun _ => 1 := by
    ext b
    rw [prob_marginal_snd]
    unfold prob
    have hfilt : (Icc 1 N).filter (fun _ => () = b) = Icc 1 N := by ext n; simp
    rw [hfilt, sum_logWeight hN]
  have hent0 : entropy (fun _ : Unit => (1 : ℝ)) = 0 := by unfold entropy; simp
  have h1 : entropy (prob (Icc 1 N) (logWeight N) (fun n => (Z n, ()))) =
      entropy (prob (Icc 1 N) (logWeight N) Z) := by
    have heq : prob (Icc 1 N) (logWeight N) Z =
        fun x => prob (Icc 1 N) (logWeight N) (fun n => (Z n, ())) (x, ()) := by
      ext x; unfold prob; congr 1; ext n; simp [Prod.ext_iff]
    rw [heq]
    exact (entropy_equiv (Equiv.prodPUnit α).symm _).symm
  rw [hm2, hent0, sub_zero, h1]

private lemma dyadic_scale_avgMI_le (N m C K : ℕ) (hN : 0 < N) (hm : 28 ≤ m) (hC : 0 < C) (hK : 0 < K)
    (δ : ℝ) (hδ : 0 < δ)
    (huc_cond : ∀ p q : (Fin (C * 2 ^ (m + 2)) → Bool) × Fin ((dyadicPrimes m).toList.prod) → ℝ,
      (∀ x, 0 ≤ p x ∧ p x ≤ 1) → (∀ x, 0 ≤ q x ∧ q x ≤ 1) →
      (∀ b, ∑ a, p (a, b) ≤ 1) → (∀ b, ∑ a, q (a, b) ≤ 1) →
      (∀ x, |p x - q x| ≤ 3 * ((K * (C * 2 ^ (m + 2)) : ℕ) : ℝ) / (harmonic N : ℝ)) →
      |condEntropy p - condEntropy q| ≤ δ / (8 * (K : ℝ)))
    (huc_entQ : ∀ p q : Fin ((dyadicPrimes m).toList.prod) → ℝ,
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) → (∀ a, 0 ≤ q a ∧ q a ≤ 1) →
      (∀ a, |p a - q a| ≤ 6 * ((dyadicPrimes m).toList.prod : ℝ) / (harmonic N : ℝ)) →
      |entropy p - entropy q| ≤ δ / 8)
    (huc_entX : ∀ p q : (Fin (C * 2 ^ (m + 2)) → Bool) → ℝ,
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) → (∀ a, 0 ≤ q a ∧ q a ≤ 1) →
      (∀ a, |p a - q a| ≤ 3 * ((K * (C * 2 ^ (m + 2)) : ℕ) : ℝ) / (harmonic N : ℝ)) →
      |entropy p - entropy q| ≤ δ / 8) :
    (∑ p ∈ dyadicPrimes m, if hp : 0 < p then
      mutualInfo (prob (Icc 1 N) (logWeight N)
        (fun n => (liouvilleBlock (C * 2 ^ (m + 2)) n, (⟨n % p, Nat.mod_lt n hp⟩ : Fin p)))) else 0) /
      ((dyadicPrimes m).card : ℝ) ≤
    ((40 : ℝ) / 3 * (C : ℝ)) * (m : ℝ) *
      (entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m + 2)))) / ((C * 2 ^ (m + 2) : ℕ) : ℝ) -
        entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (K * (C * 2 ^ (m + 2))))) /
          ((K * (C * 2 ^ (m + 2) : ℕ) : ℕ) : ℝ)) +
    ((m + 2 : ℕ) : ℝ) * Real.log 2 / (K : ℝ) + 3 * δ / 8 := by
  let P := dyadicPrimes m
  let L := C * 2 ^ (m + 2)
  let Q := P.toList.prod
  let C' : ℝ := (40 : ℝ) / 3 * (C : ℝ)
  have hL_pos : 0 < L := by positivity
  have hQ_pos : 0 < Q := List.prod_pos fun p hp => dyadicPrimes_pos (Finset.mem_toList.mp hp)
  have hP_ne : P.Nonempty := dyadicPrimes_nonempty m
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hP_ne)
  have hP_ge1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hP_ne
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
  let X_L := liouvilleBlock L
  let X_KL := liouvilleBlock (K * L)
  let Y_Q : ℕ → Fin Q := fun n => ⟨n % Q, Nat.mod_lt n hQ_pos⟩
  let ps := P.toList
  have hps_pos : ∀ p ∈ ps, 0 < p := fun p hp => dyadicPrimes_pos (Finset.mem_toList.mp hp)
  have hps_cop : ps.Pairwise Nat.Coprime := dyadicPrimes_pairwise_coprime m
  have hlogQ_eq : Real.log (Q : ℝ) = ∑ p ∈ P, Real.log (p : ℝ) := by
    have hQprod : (Q : ℝ) = ∏ p ∈ P, (p : ℝ) := by
      dsimp [Q]
      rw [← Finset.prod_map_toList P (fun p => (p : ℝ))]
      simp only [Nat.cast_list_prod]
    rw [hQprod, Real.log_prod]
    intro p hp
    exact_mod_cast (dyadicPrimes_pos hp).ne'
  have hmi_p_le (p : ℕ) (hp_mem : p ∈ P) :
      (if hp : 0 < p then
        mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, (⟨n % p, Nat.mod_lt n hp⟩ : Fin p)))) else 0) ≤
      Real.log (p : ℝ) -
        if hp : 0 < p then
          condEntropy (prob (Icc 1 N) (logWeight N) (fun n => ((⟨n % p, Nat.mod_lt n hp⟩ : Fin p), X_L n))) else 0 := by
    have hp_pos : 0 < p := dyadicPrimes_pos hp_mem
    rw [dif_pos hp_pos, dif_pos hp_pos, mutualInfo_eq_sub_condEntropy_swap]
    have : Nonempty (Fin p) := ⟨⟨0, hp_pos⟩⟩
    have hent := entropy_le_log_card
      (fun r => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN)
        (fun n => (⟨n % p, Nat.mod_lt n hp_pos⟩ : Fin p)) r)
      (sum_prob _ _ (sum_logWeight hN) _)
    rw [Fintype.card_fin] at hent
    linarith
  have hsub_Q := condEntropy_mod_prod_le N hN X_L ps hps_cop hps_pos
  have hsum_mi_le :
      (∑ p ∈ P, if hp : 0 < p then
        mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, (⟨n % p, Nat.mod_lt n hp⟩ : Fin p)))) else 0) ≤
      (Real.log (Q : ℝ) - entropy (prob (Icc 1 N) (logWeight N) Y_Q)) +
        mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) := by
    have h1 : (∑ p ∈ P, if hp : 0 < p then
          mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, (⟨n % p, Nat.mod_lt n hp⟩ : Fin p)))) else 0) ≤
        ∑ p ∈ P, (Real.log (p : ℝ) -
          if hp : 0 < p then
            condEntropy (prob (Icc 1 N) (logWeight N) (fun n => ((⟨n % p, Nat.mod_lt n hp⟩ : Fin p), X_L n))) else 0) :=
      Finset.sum_le_sum fun p hp => hmi_p_le p hp
    rw [Finset.sum_sub_distrib, ← hlogQ_eq] at h1
    have hsub_Q' : condEntropy (prob (Icc 1 N) (logWeight N)
        (fun n => ((⟨n % ps.prod, Nat.mod_lt n (List.prod_pos hps_pos)⟩ : Fin ps.prod), X_L n))) ≤
        ∑ p ∈ P, if hp : 0 < p then
          condEntropy (prob (Icc 1 N) (logWeight N) (fun n => ((⟨n % p, Nat.mod_lt n hp⟩ : Fin p), X_L n))) else 0 := by
      rw [← Finset.sum_map_toList P]
      exact hsub_Q
    have hmiQ_eq :
        mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) =
        entropy (prob (Icc 1 N) (logWeight N) Y_Q) -
        condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (Y_Q n, X_L n))) :=
      mutualInfo_eq_sub_condEntropy_swap _ _ X_L Y_Q
    have hYQ_eq : condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (Y_Q n, X_L n))) =
        condEntropy (prob (Icc 1 N) (logWeight N)
          (fun n => ((⟨n % ps.prod, Nat.mod_lt n (List.prod_pos hps_pos)⟩ : Fin ps.prod), X_L n))) := rfl
    linarith
  have hQ_ent_close : |entropy (prob (Icc 1 N) (logWeight N) Y_Q) - Real.log (Q : ℝ)| ≤ δ / 8 := by
    have hlogQ_ent : Real.log (Q : ℝ) = entropy (fun _ : Fin Q => (Q : ℝ)⁻¹) := by
      unfold entropy
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
      have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
      field_simp [hQne]
    rw [hlogQ_ent]
    refine huc_entQ (prob (Icc 1 N) (logWeight N) Y_Q) (fun _ : Fin Q => (Q : ℝ)⁻¹)
      (fun r => ⟨prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ r,
        prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ r⟩)
      (fun _ => ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hQ_pos)⟩)
      (fun r => prob_mod_close N Q hN hQ_pos r)
  have hKL_sub := condEntropy_liouvilleBlock_mul_le N K L hN Y_Q
  have hKL_shift (j : Fin K) :
      condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (liouvilleBlock L (n + j.1 * L), Y_Q n))) ≤
      condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) + δ / (8 * (K : ℝ)) := by
    let s := j.1 * L
    let e_s : Fin Q ≃ Fin Q :=
      { toFun := fun r => ⟨(r.1 + s) % Q, Nat.mod_lt _ hQ_pos⟩
        invFun := fun r => ⟨(r.1 + (Q - s % Q)) % Q, Nat.mod_lt _ hQ_pos⟩
        left_inv := fun r => by
          ext
          dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          have hdiv := Nat.div_add_mod s Q
          have hlt : s % Q < Q := Nat.mod_lt s hQ_pos
          have heq : s + (Q - s % Q) = (s / Q + 1) * Q := by
            calc s + (Q - s % Q) = (Q * (s / Q) + s % Q) + (Q - s % Q) := by
                  conv_lhs => lhs; rw [← hdiv]
              _ = Q * (s / Q) + Q := by omega
              _ = (s / Q + 1) * Q := by ring
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
        right_inv := fun r => by
          ext
          dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          have hdiv := Nat.div_add_mod s Q
          have hlt : s % Q < Q := Nat.mod_lt s hQ_pos
          have heq : (Q - s % Q) + s = (s / Q + 1) * Q := by
            calc (Q - s % Q) + s = (Q - s % Q) + (Q * (s / Q) + s % Q) := by
                  conv_lhs => rhs; rw [← hdiv]
              _ = Q * (s / Q) + Q := by omega
              _ = (s / Q + 1) * Q := by ring
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2] }
    have heq_s : (fun n => (X_L (n + s), e_s (Y_Q n))) = fun n => (X_L (n + s), Y_Q (n + s)) := by
      funext n
      refine Prod.ext rfl (Fin.ext ?_)
      dsimp [e_s, Y_Q]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hce_eq : condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L (n + s), Y_Q n))) =
        condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L (n + s), Y_Q (n + s)))) := by
      rw [← condEntropy_equiv_snd _ _ _ _ e_s, heq_s]
    rw [hce_eq]
    have hs_le : (s : ℝ) ≤ ((K * L : ℕ) : ℝ) := by
      dsimp [s]
      exact_mod_cast Nat.mul_le_mul_right L j.2.le
    have hclose := huc_cond
      (prob (Icc 1 N) (logWeight N) (fun n => (X_L (n + s), Y_Q (n + s))))
      (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n)))
      (fun x => ⟨prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x,
        prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ x⟩)
      (fun x => ⟨prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x,
        prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ x⟩)
      (fun r => by
        rw [prob_marginal_snd]
        exact prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ r)
      (fun r => by
        rw [prob_marginal_snd]
        exact prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ r)
      (fun xr => by
        have hsh := prob_shift_close N s hN (fun n => (X_L n, Y_Q n)) xr
        have h1 : 3 * (s : ℝ) / (harmonic N : ℝ) ≤ 3 * ((K * L : ℕ) : ℝ) / (harmonic N : ℝ) := by gcongr
        exact hsh.trans h1)
    linarith [le_of_abs_le hclose]
  have hmi_KL := mutualInfo_le_entropy_snd N hN X_KL Y_Q
  have hYQ_bnd : entropy (prob (Icc 1 N) (logWeight N) Y_Q) ≤ Real.log (Q : ℝ) := by
    have : Nonempty (Fin Q) := ⟨⟨0, hQ_pos⟩⟩
    have h := entropy_le_log_card
      (fun r => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) Y_Q r)
      (sum_prob _ _ (sum_logWeight hN) Y_Q)
    rwa [Fintype.card_fin] at h
  have hmi_KL_unfold :
      entropy (prob (Icc 1 N) (logWeight N) X_KL) -
      condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_KL n, Y_Q n))) ≤ Real.log (Q : ℝ) := by
    have hm1 : (fun a => ∑ b, prob (Icc 1 N) (logWeight N) (fun n => (X_KL n, Y_Q n)) (a, b)) =
        prob (Icc 1 N) (logWeight N) X_KL := by
      ext a; exact prob_marginal_fst _ _ _ _ a
    unfold mutualInfo at hmi_KL
    unfold condEntropy
    rw [hm1] at hmi_KL
    linarith
  have hsum_KL_bnd :
      condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_KL n, Y_Q n))) ≤
      (K : ℝ) * condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) + δ / 8 := by
    refine hKL_sub.trans ?_
    calc ∑ j : Fin K, condEntropy (prob (Icc 1 N) (logWeight N)
          (fun n => (liouvilleBlock L (n + j.1 * L), Y_Q n)))
        ≤ ∑ _ : Fin K, (condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) +
            δ / (8 * (K : ℝ))) := Finset.sum_le_sum fun j _ => hKL_shift j
      _ = (K : ℝ) * condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) +
            (K : ℝ) * (δ / (8 * (K : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = (K : ℝ) * condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) + δ / 8 := by
          field_simp [hK_pos_r.ne']
  let diff_h := entropy (prob (Icc 1 N) (logWeight N) X_L) / (L : ℝ) -
    entropy (prob (Icc 1 N) (logWeight N) X_KL) / ((K * L : ℕ) : ℝ)
  have hmiQ_le :
      mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) ≤
      (L : ℝ) * diff_h + Real.log (Q : ℝ) / (K : ℝ) + δ / (8 * (K : ℝ)) := by
    have hm1 : (fun a => ∑ b, prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n)) (a, b)) =
        prob (Icc 1 N) (logWeight N) X_L := by
      ext a; exact prob_marginal_fst _ _ _ _ a
    have hmi_eq : mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) =
        entropy (prob (Icc 1 N) (logWeight N) X_L) -
        condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) := by
      unfold mutualInfo condEntropy; rw [hm1]; ring
    have hdiv_K : entropy (prob (Icc 1 N) (logWeight N) X_KL) / (K : ℝ) -
        Real.log (Q : ℝ) / (K : ℝ) - δ / (8 * (K : ℝ)) ≤
        condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) := by
      have h1 : (entropy (prob (Icc 1 N) (logWeight N) X_KL) - Real.log (Q : ℝ) - δ / 8) / (K : ℝ) ≤
          condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) := by
        rw [div_le_iff₀ hK_pos_r]
        linarith
      have heq : (entropy (prob (Icc 1 N) (logWeight N) X_KL) - Real.log (Q : ℝ) - δ / 8) / (K : ℝ) =
          entropy (prob (Icc 1 N) (logWeight N) X_KL) / (K : ℝ) -
            Real.log (Q : ℝ) / (K : ℝ) - δ / (8 * (K : ℝ)) := by
        field_simp [hK_pos_r.ne']
      linarith
    have hmul_eq : (L : ℝ) * diff_h = entropy (prob (Icc 1 N) (logWeight N) X_L) -
        entropy (prob (Icc 1 N) (logWeight N) X_KL) / (K : ℝ) := by
      dsimp [diff_h]
      push_cast
      field_simp [hL_pos_r.ne', hK_pos_r.ne']
    rw [hmi_eq, hmul_eq]
    linarith
  have hKL_sub_unit := condEntropy_liouvilleBlock_mul_le N K L hN (fun _ => ())
  have hunit_eq (Z : ℕ → Fin L → Bool) :
      condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (Z n, ()))) =
      entropy (prob (Icc 1 N) (logWeight N) Z) :=
    condEntropy_prod_unit N hN Z
  have hKL_unit_eq :
      condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_KL n, ()))) =
      entropy (prob (Icc 1 N) (logWeight N) X_KL) :=
    condEntropy_prod_unit N hN X_KL
  have hX_shift (j : Fin K) :
      entropy (prob (Icc 1 N) (logWeight N) (fun n => liouvilleBlock L (n + j.1 * L))) ≤
      entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8 := by
    let s := j.1 * L
    have hs_le : (s : ℝ) ≤ ((K * L : ℕ) : ℝ) := by
      dsimp [s]; exact_mod_cast Nat.mul_le_mul_right L j.2.le
    have hclose := huc_entX
      (prob (Icc 1 N) (logWeight N) (fun n => X_L (n + s)))
      (prob (Icc 1 N) (logWeight N) X_L)
      (fun x => ⟨prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x,
        prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ x⟩)
      (fun x => ⟨prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x,
        prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ x⟩)
      (fun x => by
        have hsh := prob_shift_close N s hN X_L x
        have h1 : 3 * (s : ℝ) / (harmonic N : ℝ) ≤ 3 * ((K * L : ℕ) : ℝ) / (harmonic N : ℝ) := by gcongr
        exact hsh.trans h1)
    linarith [le_of_abs_le hclose]
  have hKL_sub_uncond :
      entropy (prob (Icc 1 N) (logWeight N) X_KL) ≤
      (K : ℝ) * (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) := by
    rw [← hKL_unit_eq]
    refine hKL_sub_unit.trans ?_
    calc ∑ j : Fin K, condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (liouvilleBlock L (n + j.1 * L), ())))
        = ∑ j : Fin K, entropy (prob (Icc 1 N) (logWeight N) (fun n => liouvilleBlock L (n + j.1 * L))) := by
          refine Finset.sum_congr rfl fun j _ => hunit_eq _
      _ ≤ ∑ _ : Fin K, (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) :=
          Finset.sum_le_sum fun j _ => hX_shift j
      _ = (K : ℝ) * (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiff_lower : -(δ / (8 * (L : ℝ))) ≤ diff_h := by
    have hdiv : entropy (prob (Icc 1 N) (logWeight N) X_KL) / ((K * L : ℕ) : ℝ) ≤
        (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) / (L : ℝ) := by
      push_cast
      rw [div_le_iff₀ (mul_pos hK_pos_r hL_pos_r)]
      calc entropy (prob (Icc 1 N) (logWeight N) X_KL)
          ≤ (K : ℝ) * (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) := hKL_sub_uncond
        _ = (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) / (L : ℝ) * ((K : ℝ) * (L : ℝ)) := by
            field_simp [hL_pos_r.ne']
    dsimp [diff_h]
    have hsplit : (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) / (L : ℝ) =
        entropy (prob (Icc 1 N) (logWeight N) X_L) / (L : ℝ) + δ / (8 * (L : ℝ)) := by ring
    linarith
  have hL_ratio : (L : ℝ) / (P.card : ℝ) ≤ C' * (m : ℝ) := by
    have hcheb := dyadicPrimes_card_lower m hm
    have hm2_le : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) * (m : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ 2 * m)
    have hcard_ge : (3 / 20 : ℝ) * (2 ^ (m + 1) : ℝ) / (m : ℝ) ≤ (P.card : ℝ) := by
      have h1 : (3 / 10 : ℝ) * (2 ^ (m + 1) : ℝ) / ((2 : ℝ) * (m : ℝ)) ≤
          (3 / 10 : ℝ) * (2 ^ (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ) := by gcongr
      calc (3 / 20 : ℝ) * (2 ^ (m + 1) : ℝ) / (m : ℝ)
          = (3 / 10 : ℝ) * (2 ^ (m + 1) : ℝ) / ((2 : ℝ) * (m : ℝ)) := by ring
        _ ≤ (P.card : ℝ) := h1.trans hcheb
    have hL_eq : (L : ℝ) = (C : ℝ) * 2 * (2 ^ (m + 1) : ℝ) := by
      dsimp [L]
      push_cast
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
      ring
    rw [div_le_iff₀ hP_pos, hL_eq]
    calc (C : ℝ) * 2 * (2 ^ (m + 1) : ℝ)
        = C' * (m : ℝ) * ((3 / 20 : ℝ) * (2 ^ (m + 1) : ℝ) / (m : ℝ)) := by
          dsimp [C']
          field_simp [hm_pos.ne']
          ring
      _ ≤ C' * (m : ℝ) * (P.card : ℝ) := by gcongr
  have hlogQ_div_P : Real.log (Q : ℝ) / (P.card : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * Real.log 2 := by
    rw [div_le_iff₀ hP_pos, hlogQ_eq]
    calc ∑ p ∈ P, Real.log (p : ℝ)
        ≤ ∑ _ ∈ P, ((m + 2 : ℕ) : ℝ) * Real.log 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
            exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast dyadicPrimes_pos hp
          calc Real.log (p : ℝ)
              ≤ Real.log ((2 : ℝ) ^ (m + 2)) := Real.log_le_log hp_pos hp_le
            _ = ((m + 2 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ = ((m + 2 : ℕ) : ℝ) * Real.log 2 * (P.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hscale_mul : ((L : ℝ) / (P.card : ℝ)) * diff_h ≤ C' * (m : ℝ) * diff_h + δ / 8 := by
    by_cases hd0 : 0 ≤ diff_h
    · exact (mul_le_mul_of_nonneg_right hL_ratio hd0).trans (le_add_of_nonneg_right (by positivity))
    · push Not at hd0
      have h1 : ((L : ℝ) / (P.card : ℝ)) * diff_h ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hL_pos_r.le hP_pos.le) hd0.le
      have hCm_le_L : C' * (m : ℝ) ≤ (L : ℝ) := by
        have hlin (k : ℕ) (hk : 22 ≤ k) : k + 6 ≤ 2 ^ k := by
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk22 : 22 ≤ k
            · have := ih hk22; rw [pow_succ]; omega
            · have : k = 21 := by omega
              subst this; norm_num
        have hm_sub : m ≤ 2 ^ (m - 6) := by
          have := hlin (m - 6) (by omega)
          omega
        have hm_split : 2 ^ m = 2 ^ 6 * 2 ^ (m - 6) := by
          rw [← pow_add, show 6 + (m - 6) = m by omega]
        have h14 : 14 * m ≤ 2 ^ m := by
          calc 14 * m ≤ 64 * m := by omega
            _ ≤ 2 ^ 6 * 2 ^ (m - 6) := Nat.mul_le_mul (by norm_num) hm_sub
            _ = 2 ^ m := hm_split.symm
        have h14_r : (14 : ℝ) * (m : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast h14
        dsimp [C', L]
        push_cast
        rw [pow_add]
        nlinarith [show (0 : ℝ) < (C : ℝ) by exact_mod_cast hC]
      have h2 : -(δ / 8) ≤ C' * (m : ℝ) * diff_h := by
        calc -(δ / 8) = (L : ℝ) * -(δ / (8 * (L : ℝ))) := by field_simp [hL_pos_r.ne']
          _ ≤ (L : ℝ) * diff_h := mul_le_mul_of_nonneg_left hdiff_lower hL_pos_r.le
          _ ≤ C' * (m : ℝ) * diff_h := by nlinarith [hd0]
      linarith
  have htot : (∑ p ∈ P, if hp : 0 < p then
        mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, (⟨n % p, Nat.mod_lt n hp⟩ : Fin p)))) else 0) ≤
      (L : ℝ) * diff_h + Real.log (Q : ℝ) / (K : ℝ) + (δ / 8 + δ / (8 * (K : ℝ))) := by
    have hQ_sub : Real.log (Q : ℝ) - entropy (prob (Icc 1 N) (logWeight N) Y_Q) ≤ δ / 8 := by
      rw [abs_sub_comm] at hQ_ent_close
      exact le_of_abs_le hQ_ent_close
    linarith [hsum_mi_le, hmiQ_le, hQ_sub]
  have hdiv_P := div_le_div_of_nonneg_right htot hP_pos.le
  have herr_le : (δ / 8 + δ / (8 * (K : ℝ))) / (P.card : ℝ) ≤ δ / 4 := by
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h1 : δ / (8 * (K : ℝ)) ≤ δ / 8 :=
      div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
    have h2 : δ / 8 + δ / (8 * (K : ℝ)) ≤ δ / 4 := by linarith
    calc (δ / 8 + δ / (8 * (K : ℝ))) / (P.card : ℝ)
        ≤ (δ / 4) / (P.card : ℝ) := div_le_div_of_nonneg_right h2 hP_pos.le
      _ ≤ δ / 4 := div_le_self (by positivity) hP_ge1
  have hQ_le : Real.log (Q : ℝ) / (K : ℝ) / (P.card : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * Real.log 2 / (K : ℝ) := by
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right hlogQ_div_P (by positivity)
  have hL_split : ((L : ℝ) * diff_h + Real.log (Q : ℝ) / (K : ℝ) +
      (δ / 8 + δ / (8 * (K : ℝ)))) / (P.card : ℝ) =
    ((L : ℝ) / (P.card : ℝ)) * diff_h + Real.log (Q : ℝ) / (K : ℝ) / (P.card : ℝ) +
      (δ / 8 + δ / (8 * (K : ℝ))) / (P.card : ℝ) := by ring
  rw [hL_split] at hdiv_P
  change (∑ p ∈ P, if hp : 0 < p then
      mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, (⟨n % p, Nat.mod_lt n hp⟩ : Fin p)))) else 0) /
      (P.card : ℝ) ≤ C' * (m : ℝ) * diff_h + ((m + 2 : ℕ) : ℝ) * Real.log 2 / (K : ℝ) + 3 * δ / 8
  linarith

private lemma shift_avg_bound (N m c C : ℕ) (hN : 0 < N) (hc : 0 < c) (hcC : c + 1 ≤ C)
    (F : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (havgMI : (∑ p ∈ dyadicPrimes m, if hp : 0 < p then
      mutualInfo (prob (Icc 1 N) (logWeight N)
        (fun n => (liouvilleBlock (C * 2 ^ (m + 2)) n, (⟨n % p, Nat.mod_lt n hp⟩ : Fin p)))) else 0) /
      ((dyadicPrimes m).card : ℝ) ≤ ε ^ 2 / 8)
    (hFc : |logExp N (fun n => (liouville n * liouville (n + c) : ℝ)) - F c| ≤ ε / 8)
    (hFcp : ∀ p ∈ dyadicPrimes m,
      |logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)) - F (c * p)| ≤ ε / 8)
    (hp_H1 : (2 ^ (m + 2) : ℝ) / (harmonic N : ℝ) ≤ ε / 8)
    (hp_H2 : 3 * ((2 ^ (m + 2) : ℝ) ^ 2 + (2 ^ (m + 2) : ℝ)) / (harmonic N : ℝ) ≤ ε / 16) :
    |((∑ p ∈ dyadicPrimes m, F (c * p)) / ((dyadicPrimes m).card : ℝ)) - F c| ≤ ε := by
  let P := dyadicPrimes m
  let L := C * 2 ^ (m + 2)
  have hP_ne : P.Nonempty := dyadicPrimes_nonempty m
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hP_ne)
  have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
  have havg_eq : (∑ p ∈ P, F (c * p)) / (P.card : ℝ) - F c =
      (∑ p ∈ P, (F (c * p) - F c)) / (P.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hP_pos.ne']
  rw [havg_eq, abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let fMI : ℕ → ℝ := fun p => if hp : 0 < p then
    mutualInfo (prob (Icc 1 N) (logWeight N)
      (fun n => (liouvilleBlock L n, (⟨n % p, Nat.mod_lt n hp⟩ : Fin p)))) else 0
  have hp_bound (p : ℕ) (hp_mem : p ∈ P) :
      |F (c * p) - F c| ≤ Real.sqrt (2 * fMI p) + ε / 2 := by
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hp_pos : 0 < p := hp_prime.pos
    have hp_le_nat : p ≤ 2 ^ (m + 2) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).2
    have hp_le : (p : ℝ) ≤ (2 ^ (m + 2) : ℝ) := by exact_mod_cast hp_le_nat
    have hL_fit : (c + 1) * p ≤ L := Nat.mul_le_mul hcC hp_le_nat
    have hcorr := correlation_diff_le_sqrt_mutualInfo N p c L hN hp_prime hc hL_fit
    have hdiv := logExp_prime_div_close N p c hN hp_prime
    have hFcp_p := hFcp p hp_mem
    have h1 : (p : ℝ) / (harmonic N : ℝ) ≤ ε / 8 :=
      (div_le_div_of_nonneg_right hp_le hHpos.le).trans hp_H1
    have h2 : 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) + 3 * (p : ℝ) / (harmonic N : ℝ) ≤ ε / 8 := by
      have hnum : 3 * (p : ℝ) ^ 2 + 3 * (p : ℝ) ≤ 3 * ((2 ^ (m + 2) : ℝ) ^ 2 + (2 ^ (m + 2) : ℝ)) := by
        nlinarith [hp_le]
      calc 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) + 3 * (p : ℝ) / (harmonic N : ℝ)
          = (3 * (p : ℝ) ^ 2 + 3 * (p : ℝ)) / (harmonic N : ℝ) := by ring
        _ ≤ 3 * ((2 ^ (m + 2) : ℝ) ^ 2 + (2 ^ (m + 2) : ℝ)) / (harmonic N : ℝ) :=
            div_le_div_of_nonneg_right hnum hHpos.le
        _ ≤ ε / 16 := hp_H2
        _ ≤ ε / 8 := by linarith
    have hfMI_eq : fMI p = mutualInfo (prob (Icc 1 N) (logWeight N)
        (fun n => (liouvilleBlock L n, (⟨n % p, Nat.mod_lt n hp_pos⟩ : Fin p)))) := by
      dsimp [fMI]; rw [dif_pos hp_pos]
    rw [hfMI_eq]
    have htri1 := abs_sub_le (F (c * p)) (logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))) (F c)
    have htri2 := abs_sub_le (logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)))
      (logExp N (fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + c * p) : ℝ))) (F c)
    have htri3 := abs_sub_le
      (logExp N (fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + c * p) : ℝ)))
      (logExp N (fun n => (liouville n * liouville (n + c) : ℝ))) (F c)
    rw [abs_sub_comm (logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))) (F (c * p))] at hFcp_p
    rw [abs_sub_comm (logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)))
      (logExp N (fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + c * p) : ℝ)))] at htri2
    linarith
  refine (Finset.sum_le_sum fun p hp => hp_bound p hp).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcs := cauchy_schwarz_sqrt_weighted P (fun _ => (1 : ℝ)) fMI
    (fun _ _ => zero_le_one)
    (fun p _ => by
      dsimp [fMI]
      by_cases hp : 0 < p
      · rw [dif_pos hp]; exact mutualInfo_nonneg N hN _ _
      · simp [hp])
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum_le : ∑ p ∈ P, fMI p ≤ (ε ^ 2 / 8) * (P.card : ℝ) := by
    rw [← div_le_iff₀ hP_pos]
    exact havgMI
  have hsqrt_le : Real.sqrt (2 * (P.card : ℝ) * ∑ p ∈ P, fMI p) ≤ (P.card : ℝ) * (ε / 2) := by
    have h1 : 2 * (P.card : ℝ) * ∑ p ∈ P, fMI p ≤ ((P.card : ℝ) * (ε / 2)) ^ 2 := by
      calc 2 * (P.card : ℝ) * ∑ p ∈ P, fMI p
          ≤ 2 * (P.card : ℝ) * ((ε ^ 2 / 8) * (P.card : ℝ)) := by gcongr
        _ = ((P.card : ℝ) * (ε / 2)) ^ 2 := by ring
    calc Real.sqrt (2 * (P.card : ℝ) * ∑ p ∈ P, fMI p)
        ≤ Real.sqrt (((P.card : ℝ) * (ε / 2)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (P.card : ℝ) * (ε / 2) := Real.sqrt_sq (by positivity)
  calc (∑ p ∈ P, Real.sqrt (2 * fMI p)) + (P.card : ℝ) * (ε / 2)
      ≤ Real.sqrt (2 * (P.card : ℝ) * ∑ p ∈ P, fMI p) + (P.card : ℝ) * (ε / 2) := by linarith [hcs]
    _ ≤ (P.card : ℝ) * (ε / 2) + (P.card : ℝ) * (ε / 2) := by linarith
    _ = ε * (P.card : ℝ) := by ring

private lemma finset_forall_pos_eta (P : ℕ → ℝ → Prop)
    (hanti : ∀ t η η', η ≤ η' → P t η' → P t η)
    (S : Finset ℕ) (hS : ∀ t ∈ S, ∃ η > 0, P t η) :
    ∃ η > 0, ∀ t ∈ S, P t η := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, one_pos, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert t S hnot ih =>
    obtain ⟨η1, hη1, hP1⟩ := hS t (Finset.mem_insert_self t S)
    obtain ⟨η2, hη2, hP2⟩ := ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))
    refine ⟨min η1 η2, lt_min hη1 hη2, fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hanti s (min η1 η2) η1 (min_le_left _ _) hP1
    · exact hanti s (min η1 η2) η2 (min_le_right _ _) (hP2 s hs')

end OMA.LogTwoPointH1

section MainTheorem

open Filter Topology Finset Real ArithmeticFunction OMA.LogTwoPointH1

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H1_R1.H1 := by
  intro u F hu hF a b ha hb ε hε M
  let δ : ℝ := ε ^ 2 / 8
  have hδ : 0 < δ := by positivity
  let C : ℕ := max a b + 1
  have hC_pos : 0 < C := by omega
  let M0 : ℕ := max M 28
  let C' : ℝ := (40 : ℝ) / 3 * (C : ℝ)
  let B : ℝ := (C' * Real.log 2 + 2) / (5 * δ / 8)
  obtain ⟨T, hT_pos, hT_sum⟩ := sum_inv_scaleSeq_unbounded M0 B
  let m_t (t : ℕ) : ℕ := scaleSeq M0 t
  let K_t (t : ℕ) : ℕ := 2 ^ scaleStep t
  have hK_pos (t : ℕ) : 0 < K_t t := by positivity
  have hm_ge28 (t : ℕ) : 28 ≤ m_t t := (le_max_right M 28).trans (scaleSeq_ge M0 t)
  have hm_geM (t : ℕ) : M ≤ m_t t := (le_max_left M 28).trans (scaleSeq_ge M0 t)
  have hm_step (t : ℕ) : m_t (t + 1) = m_t t + scaleStep t := rfl
  have hL_step (t : ℕ) : C * 2 ^ (m_t (t + 1) + 2) = K_t t * (C * 2 ^ (m_t t + 2)) := by
    rw [hm_step]
    dsimp [K_t]
    rw [show m_t t + scaleStep t + 2 = scaleStep t + (m_t t + 2) by omega, pow_add]
    ring
  let P_uc (t : ℕ) (η : ℝ) : Prop :=
    (∀ p q : (Fin (C * 2 ^ (m_t t + 2)) → Bool) × Fin ((dyadicPrimes (m_t t)).toList.prod) → ℝ,
      (∀ x, 0 ≤ p x ∧ p x ≤ 1) → (∀ x, 0 ≤ q x ∧ q x ≤ 1) →
      (∀ b, ∑ a, p (a, b) ≤ 1) → (∀ b, ∑ a, q (a, b) ≤ 1) →
      (∀ x, |p x - q x| ≤ η) → |condEntropy p - condEntropy q| ≤ δ / (8 * (K_t t : ℝ))) ∧
    (∀ p q : Fin ((dyadicPrimes (m_t t)).toList.prod) → ℝ,
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) → (∀ a, 0 ≤ q a ∧ q a ≤ 1) →
      (∀ a, |p a - q a| ≤ η) → |entropy p - entropy q| ≤ δ / 8) ∧
    (∀ p q : (Fin (C * 2 ^ (m_t t + 2)) → Bool) → ℝ,
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) → (∀ a, 0 ≤ q a ∧ q a ≤ 1) →
      (∀ a, |p a - q a| ≤ η) → |entropy p - entropy q| ≤ δ / 8)
  have huc_anti : ∀ t η η', η ≤ η' → P_uc t η' → P_uc t η := fun t η η' hle ⟨h1, h2, h3⟩ =>
    ⟨fun p q hp hq hp2 hq2 hpq => h1 p q hp hq hp2 hq2 fun x => (hpq x).trans hle,
     fun p q hp hq hpq => h2 p q hp hq fun a => (hpq a).trans hle,
     fun p q hp hq hpq => h3 p q hp hq fun a => (hpq a).trans hle⟩
  have huc_each : ∀ t ∈ range T, ∃ η > 0, P_uc t η := by
    intro t _
    obtain ⟨η1, hη1, h1⟩ := condEntropy_uniformContinuous
      (α := Fin (C * 2 ^ (m_t t + 2)) → Bool) (β := Fin ((dyadicPrimes (m_t t)).toList.prod))
      (δ / (8 * (K_t t : ℝ))) (by positivity)
    obtain ⟨η2, hη2, h2⟩ := entropy_uniformContinuous
      (α := Fin ((dyadicPrimes (m_t t)).toList.prod)) (δ / 8) (by positivity)
    obtain ⟨η3, hη3, h3⟩ := entropy_uniformContinuous
      (α := Fin (C * 2 ^ (m_t t + 2)) → Bool) (δ / 8) (by positivity)
    exact ⟨min η1 (min η2 η3), lt_min hη1 (lt_min hη2 hη3),
      fun p q hp hq hp2 hq2 hpq => h1 p q hp hq hp2 hq2 fun x => (hpq x).trans (min_le_left _ _),
      fun p q hp hq hpq => h2 p q hp hq fun a => (hpq a).trans ((min_le_right _ _).trans (min_le_left _ _)),
      fun p q hp hq hpq => h3 p q hp hq fun a => (hpq a).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨η_min, hη_min_pos, hη_min_spec⟩ := finset_forall_pos_eta P_uc huc_anti (range T) huc_each
  let L_max : ℕ := ∑ t ∈ range T, C * 2 ^ (m_t (t + 1) + 2)
  let Q_max : ℕ := ∑ t ∈ range T, (dyadicPrimes (m_t t)).toList.prod
  let p_max : ℕ := ∑ t ∈ range T, 2 ^ (m_t t + 2)
  let shifts : Finset ℕ :=
    {a, b} ∪ ((range T).biUnion fun t =>
      (dyadicPrimes (m_t t)).image (fun p => a * p) ∪ (dyadicPrimes (m_t t)).image (fun p => b * p))
  have hshifts_pos : ∀ h ∈ shifts, 0 < h := by
    intro h hh
    simp only [shifts, mem_union, mem_insert, mem_singleton, mem_biUnion, mem_range, mem_image] at hh
    rcases hh with (rfl | rfl) | ⟨t, _, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)⟩
    · exact ha
    · exact hb
    · exact Nat.mul_pos ha (dyadicPrimes_pos hp)
    · exact Nat.mul_pos hb (dyadicPrimes_pos hp)
  have hharm_top : Tendsto (fun k : ℕ => (harmonic (u k) : ℝ)) atTop atTop :=
    (tendsto_atTop_mono (fun n => log_add_one_le_harmonic n)
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).comp hu
  let M_err : ℝ := max (3 * (L_max : ℝ) / η_min)
    (max (6 * (Q_max : ℝ) / η_min)
      (max (8 * (p_max : ℝ) / ε) (48 * ((p_max : ℝ) ^ 2 + (p_max : ℝ)) / ε)))
  have hev_u : ∀ᶠ k in atTop, 0 < u k ∧ M_err + 1 ≤ (harmonic (u k) : ℝ) :=
    (hu.eventually (eventually_gt_atTop 0)).and (hharm_top.eventually (eventually_ge_atTop (M_err + 1)))
  have hev_F : ∀ᶠ k in atTop, ∀ h ∈ shifts,
      |logExp (u k) (fun n => (liouville n * liouville (n + h) : ℝ)) - F h| ≤ ε / 8 := by
    rw [Finset.eventually_all]
    intro h hh
    have hlim := hF h (hshifts_pos h hh)
    have hev := hlim.eventually (Metric.closedBall_mem_nhds (F h) (by linarith : 0 < ε / 8))
    filter_upwards [hev] with k hk
    rw [logExp_liouville_eq (u k) h]
    simpa [Real.dist_eq] using hk
  obtain ⟨k0, ⟨hk0_pos, hk0_harm⟩, hk0_F⟩ := (hev_u.and hev_F).exists
  let N := u k0
  have hN : 0 < N := hk0_pos
  have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
  have hH_gt : M_err < (harmonic N : ℝ) := by linarith
  let avgMI (t : ℕ) : ℝ :=
    (∑ p ∈ dyadicPrimes (m_t t), if hp : 0 < p then
      mutualInfo (prob (Icc 1 N) (logWeight N)
        (fun n => (liouvilleBlock (C * 2 ^ (m_t t + 2)) n, (⟨n % p, Nat.mod_lt n hp⟩ : Fin p)))) else 0) /
      ((dyadicPrimes (m_t t)).card : ℝ)
  have hexists_t : ∃ t ∈ range T, avgMI t ≤ δ := by
    by_contra hnone
    push Not at hnone
    have hbound_t (t : ℕ) (ht : t ∈ range T) :
        (5 * δ / 8) / (m_t t : ℝ) <
          C' * (entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t t + 2)))) /
              ((C * 2 ^ (m_t t + 2) : ℕ) : ℝ) -
            entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t (t + 1) + 2)))) /
              ((C * 2 ^ (m_t (t + 1) + 2) : ℕ) : ℝ)) +
          2 * Real.log 2 / (K_t t : ℝ) := by
      have hm_pos : (0 : ℝ) < (m_t t : ℝ) := by have := hm_ge28 t; exact_mod_cast (by omega : 0 < m_t t)
      have hKL_le : 3 * ((K_t t * (C * 2 ^ (m_t t + 2)) : ℕ) : ℝ) / (harmonic N : ℝ) ≤ η_min := by
        have hLle : ((K_t t * (C * 2 ^ (m_t t + 2)) : ℕ) : ℝ) ≤ (L_max : ℝ) := by
          rw [← hL_step t]
          exact_mod_cast Finset.single_le_sum (f := fun s => C * 2 ^ (m_t (s + 1) + 2))
            (fun _ _ => Nat.zero_le _) ht
        have h1 : 3 * (L_max : ℝ) / η_min < (harmonic N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hH_gt
        have h2 : 3 * (L_max : ℝ) / (harmonic N : ℝ) ≤ η_min := by
          rw [div_le_iff₀ hHpos]; have := (div_lt_iff₀ hη_min_pos).mp h1; linarith
        exact (div_le_div_of_nonneg_right (by gcongr) hHpos.le).trans h2
      have hQ_le : 6 * ((dyadicPrimes (m_t t)).toList.prod : ℝ) / (harmonic N : ℝ) ≤ η_min := by
        have hQle : ((dyadicPrimes (m_t t)).toList.prod : ℝ) ≤ (Q_max : ℝ) := by
          exact_mod_cast Finset.single_le_sum (f := fun s => (dyadicPrimes (m_t s)).toList.prod)
            (fun _ _ => Nat.zero_le _) ht
        have h1 : 6 * (Q_max : ℝ) / η_min < (harmonic N : ℝ) :=
          lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hH_gt
        have h2 : 6 * (Q_max : ℝ) / (harmonic N : ℝ) ≤ η_min := by
          rw [div_le_iff₀ hHpos]; have := (div_lt_iff₀ hη_min_pos).mp h1; linarith
        exact (div_le_div_of_nonneg_right (by gcongr) hHpos.le).trans h2
      have hscale := dyadic_scale_avgMI_le N (m_t t) C (K_t t) hN (hm_ge28 t) hC_pos (hK_pos t) δ hδ
        (fun p q hp hq hp2 hq2 hpq => (hη_min_spec t ht).1 p q hp hq hp2 hq2 fun x => (hpq x).trans hKL_le)
        (fun p q hp hq hpq => (hη_min_spec t ht).2.1 p q hp hq fun a => (hpq a).trans hQ_le)
        (fun p q hp hq hpq => (hη_min_spec t ht).2.2 p q hp hq fun a => (hpq a).trans hKL_le)
      have hKL_ent_eq :
          entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (K_t t * (C * 2 ^ (m_t t + 2))))) /
            ((K_t t * (C * 2 ^ (m_t t + 2)) : ℕ) : ℝ) =
          entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t (t + 1) + 2)))) /
            ((C * 2 ^ (m_t (t + 1) + 2) : ℕ) : ℝ) := by
        rw [entropy_liouvilleBlock_congr N _ _ (hL_step t), hL_step t]
      rw [hKL_ent_eq] at hscale
      have hdelta : δ < avgMI t := hnone t ht
      have havg_lt : (5 * δ / 8) < C' * (m_t t : ℝ) *
          (entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t t + 2)))) /
              ((C * 2 ^ (m_t t + 2) : ℕ) : ℝ) -
            entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t (t + 1) + 2)))) /
              ((C * 2 ^ (m_t (t + 1) + 2) : ℕ) : ℝ)) +
          ((m_t t + 2 : ℕ) : ℝ) * Real.log 2 / (K_t t : ℝ) := by
        change avgMI t ≤ _ at hscale
        dsimp [C'] at hscale ⊢
        linarith
      have hdiv := div_lt_div_of_pos_right havg_lt hm_pos
      have hm2_div : ((m_t t + 2 : ℕ) : ℝ) * Real.log 2 / (K_t t : ℝ) / (m_t t : ℝ) ≤
          2 * Real.log 2 / (K_t t : ℝ) := by
        have hm2_le : ((m_t t + 2 : ℕ) : ℝ) ≤ 2 * (m_t t : ℝ) := by
          have := hm_ge28 t; exact_mod_cast (by omega : m_t t + 2 ≤ 2 * m_t t)
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hK_pos_r : (0 : ℝ) < (K_t t : ℝ) := by exact_mod_cast hK_pos t
        rw [div_right_comm]
        refine div_le_div_of_nonneg_right ?_ hK_pos_r.le
        calc ((m_t t + 2 : ℕ) : ℝ) * Real.log 2 / (m_t t : ℝ)
            ≤ (2 * (m_t t : ℝ)) * Real.log 2 / (m_t t : ℝ) := by gcongr
          _ = 2 * Real.log 2 := by field_simp [hm_pos.ne']
      have hsplit_div : (C' * (m_t t : ℝ) *
            (entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t t + 2)))) /
                ((C * 2 ^ (m_t t + 2) : ℕ) : ℝ) -
              entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t (t + 1) + 2)))) /
                ((C * 2 ^ (m_t (t + 1) + 2) : ℕ) : ℝ)) +
            ((m_t t + 2 : ℕ) : ℝ) * Real.log 2 / (K_t t : ℝ)) / (m_t t : ℝ) =
          C' * (entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t t + 2)))) /
                ((C * 2 ^ (m_t t + 2) : ℕ) : ℝ) -
              entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t (t + 1) + 2)))) /
                ((C * 2 ^ (m_t (t + 1) + 2) : ℕ) : ℝ)) +
            ((m_t t + 2 : ℕ) : ℝ) * Real.log 2 / (K_t t : ℝ) / (m_t t : ℝ) := by
        field_simp [hm_pos.ne']
      rw [hsplit_div] at hdiv
      linarith
    have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hT_pos.ne') hbound_t
    have hlhs : ∑ t ∈ range T, (5 * δ / 8) / (m_t t : ℝ) = (5 * δ / 8) * ∑ t ∈ range T, (m_t t : ℝ)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => div_eq_mul_inv _ _
    have htel := sum_range_sub_rev (fun t =>
      entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t t + 2)))) /
        ((C * 2 ^ (m_t t + 2) : ℕ) : ℝ)) T
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [hlhs, htel] at hsum
    have hsum_k : ∑ t ∈ range T, 2 * Real.log 2 / (K_t t : ℝ) = 2 * Real.log 2 * ∑ t ∈ range T, (K_t t : ℝ)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => div_eq_mul_inv _ _
    rw [hsum_k] at hsum
    have hT_ent0 : entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t 0 + 2)))) /
        ((C * 2 ^ (m_t 0 + 2) : ℕ) : ℝ) ≤ Real.log 2 :=
      block_entropy_div_le_log2 N (C * 2 ^ (m_t 0 + 2)) hN (Nat.mul_pos hC_pos (pow_pos (by norm_num) _))
    have hT_entT : 0 ≤ entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t T + 2)))) /
        ((C * 2 ^ (m_t T + 2) : ℕ) : ℝ) :=
      block_entropy_div_nonneg N (C * 2 ^ (m_t T + 2)) hN
    have hK_sum : ∑ t ∈ range T, (K_t t : ℝ)⁻¹ ≤ 1 / 6 := sum_inv_two_pow_scaleStep_le T
    have hlog2_le : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hC'_nn : 0 ≤ C' := by positivity
    have hcontr1 : (5 * δ / 8) * ∑ t ∈ range T, (m_t t : ℝ)⁻¹ < C' * Real.log 2 + 1 / 3 := by
      have h1 : C' * (entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t 0 + 2)))) /
            ((C * 2 ^ (m_t 0 + 2) : ℕ) : ℝ) -
          entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t T + 2)))) /
            ((C * 2 ^ (m_t T + 2) : ℕ) : ℝ)) ≤ C' * Real.log 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hC'_nn
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hK_sum_nn : 0 ≤ ∑ t ∈ range T, (K_t t : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
      have h2 : 2 * Real.log 2 * ∑ t ∈ range T, (K_t t : ℝ)⁻¹ ≤ 1 / 3 := by nlinarith
      linarith
    have hcontr2 : C' * Real.log 2 + 2 ≤ (5 * δ / 8) * ∑ t ∈ range T, (m_t t : ℝ)⁻¹ := by
      have := mul_le_mul_of_nonneg_left hT_sum (by positivity : 0 ≤ 5 * δ / 8)
      have hB_eq : (5 * δ / 8) * B = C' * Real.log 2 + 2 := by dsimp [B]; field_simp [hδ.ne']
      linarith
    linarith
  obtain ⟨t, ht_mem, ht_mi⟩ := hexists_t
  refine ⟨m_t t, hm_geM t, ?_⟩
  have hp_le_pmax : ((2 ^ (m_t t + 2) : ℕ) : ℝ) ≤ (p_max : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := fun s => 2 ^ (m_t s + 2))
      (fun _ _ => Nat.zero_le _) ht_mem
  have hp_H1 : (2 ^ (m_t t + 2) : ℝ) / (harmonic N : ℝ) ≤ ε / 8 := by
    have h1 : 8 * (p_max : ℝ) / ε < (harmonic N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hH_gt
    have h2 : (p_max : ℝ) / (harmonic N : ℝ) ≤ ε / 8 := by
      rw [div_le_iff₀ hHpos]; have := (div_lt_iff₀ hε).mp h1; linarith
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hp_le_pmax) hHpos.le).trans h2
  have hp_H2 : 3 * ((2 ^ (m_t t + 2) : ℝ) ^ 2 + (2 ^ (m_t t + 2) : ℝ)) / (harmonic N : ℝ) ≤ ε / 16 := by
    have h1 : 48 * ((p_max : ℝ) ^ 2 + (p_max : ℝ)) / ε < (harmonic N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hH_gt
    have h2 : 3 * ((p_max : ℝ) ^ 2 + (p_max : ℝ)) / (harmonic N : ℝ) ≤ ε / 16 := by
      rw [div_le_iff₀ hHpos]; have := (div_lt_iff₀ hε).mp h1; linarith
    have hp_le_pmax' : (2 : ℝ) ^ (m_t t + 2) ≤ (p_max : ℝ) := by simpa using hp_le_pmax
    calc 3 * ((2 ^ (m_t t + 2) : ℝ) ^ 2 + (2 ^ (m_t t + 2) : ℝ)) / (harmonic N : ℝ)
        ≤ 3 * ((p_max : ℝ) ^ 2 + (p_max : ℝ)) / (harmonic N : ℝ) := by gcongr
      _ ≤ ε / 16 := h2
  refine ⟨shift_avg_bound N (m_t t) a C hN ha (by dsimp [C]; omega) F ε hε ht_mi ?_ ?_ hp_H1 hp_H2,
          shift_avg_bound N (m_t t) b C hN hb (by dsimp [C]; omega) F ε hε ht_mi ?_ ?_ hp_H1 hp_H2⟩
  · exact hk0_F a (by simp [shifts])
  · intro p hp
    apply hk0_F
    simp only [shifts, mem_union, mem_biUnion, mem_range, mem_image]
    right; exact ⟨t, mem_range.mp ht_mem, Or.inl ⟨p, hp, rfl⟩⟩
  · exact hk0_F b (by simp [shifts])
  · intro p hp
    apply hk0_F
    simp only [shifts, mem_union, mem_biUnion, mem_range, mem_image]
    right; exact ⟨t, mem_range.mp ht_mem, Or.inr ⟨p, hp, rfl⟩⟩

end MainTheorem
