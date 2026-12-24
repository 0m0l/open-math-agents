-- Credit: @MBimrose
import OMAReductions.R_oeis_a174989_R1

namespace OMA.R_oeis_a174989_R1_H1_R2

open Finset OMA.S_oeis_a174989 OMA.R_oeis_a174989_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    (5 * (((2 ^ k) ^ 3 : ℕ) : ℝ)) / (16 * (k : ℝ)) ≤ ∑ d ∈ ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p)).divisors.filter (fun d => d < ((2 ^ k) ^ 6)), (ArithmeticFunction.moebius d : ℝ) * ((((2 ^ k) ^ 3 : ℕ) : ℝ) / (d : ℝ))

def H2 : Prop :=
  ∃ A : ℕ, 2 ≤ A ∧ ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
    |∑ d ∈ ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p)).divisors.filter (fun d => d < ((2 ^ k) ^ 6)), (ArithmeticFunction.moebius d : ℝ) * ((((Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)).filter fun n => d ∣ a174989 n).card : ℝ) - (((2 ^ k) ^ 3 : ℕ) : ℝ) / (d : ℝ))| ≤
    C * (((2 ^ k) ^ 3 : ℕ) : ℝ) / (k : ℝ) ^ A

lemma card_block (k : ℕ) : ((Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3))).card = (((2 ^ k) ^ 3 : ℕ)) := by
  rw [Nat.card_Ico]
  omega

lemma Pk_ne_zero (k : ℕ) : ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Finset.mem_filter.mp hp).2.ne_zero

lemma Pk_primeFactors (k : ℕ) :
    (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)).primeFactors = (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime := by
  exact Nat.primeFactors_prod fun p hp => (Finset.mem_filter.mp hp).2

lemma prime_dvd_Pk_iff (k : ℕ) {p : ℕ} (hp : p.Prime) :
    p ∣ ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ) ↔ p < (2 ^ k) ^ 2 := by
  constructor
  · intro h
    have hmem : p ∈ (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, h, Pk_ne_zero k⟩
    rw [Pk_primeFactors] at hmem
    exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  · intro h
    have hmem : p ∈ (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)).primeFactors := by
      rw [Pk_primeFactors]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hp⟩
    exact Nat.dvd_of_mem_primeFactors hmem

lemma a174989_ge_two {k n : ℕ} (hk : 1 ≤ k) (hn : n ∈ (Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3))) :
    2 ≤ a174989 n := by
  have ht : 2 ≤ (2 ^ k) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have ht3 : 8 ≤ (2 ^ k) ^ 3 := by
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left ht 3
  have hn_ge : (2 ^ k) ^ 3 ≤ n := (Finset.mem_Ico.mp hn).1
  have hn8 : 8 ≤ n := le_trans ht3 hn_ge
  have hpos : 0 < n := by omega
  have hlow := (envelopes n hpos).1
  have h12 : 12 ≤ 6 * a174989 n := by nlinarith
  omega

/-- The rough predicate `t² ≤ minFac (a n)` is equivalent to coprimality of
`a n` with the primorial `P_k = ∏_{p < t²} p`. -/
lemma minFac_rough_iff_coprime {k n : ℕ} (hk : 1 ≤ k) (hn : n ∈ (Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3))) :
    (2 ^ k) ^ 2 ≤ (a174989 n).minFac ↔ Nat.Coprime (a174989 n) (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)) := by
  set a := a174989 n
  have ha2 : 2 ≤ a := a174989_ge_two hk hn
  have hane1 : a ≠ 1 := by omega
  constructor
  · intro hbound
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have hp_dvd_a : p ∣ a := hpd.trans (Nat.gcd_dvd_left a (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)))
    have hp_dvd_P : p ∣ ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ) := hpd.trans (Nat.gcd_dvd_right a (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)))
    have hplt : p < (2 ^ k) ^ 2 := (prime_dvd_Pk_iff k hp).mp hp_dvd_P
    have hle : a.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hp_dvd_a
    omega
  · intro hcop
    by_contra hlt
    push Not at hlt
    have hp : a.minFac.Prime := Nat.minFac_prime hane1
    have hpdvd_a : a.minFac ∣ a := Nat.minFac_dvd a
    have hpdvd_P : a.minFac ∣ ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ) := (prime_dvd_Pk_iff k hp).mpr hlt
    have hdvd_gcd : a.minFac ∣ Nat.gcd a (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)) := Nat.dvd_gcd hpdvd_a hpdvd_P
    have hgcd1 : Nat.gcd a (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)) = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [hgcd1] at hdvd_gcd
    have h1 : a.minFac = 1 := Nat.dvd_one.mp hdvd_gcd
    have := hp.two_le
    omega

/-- `A_d(k)` written as a sum of indicator functions. -/
lemma Ad_eq_sum (k d : ℕ) :
    (((Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)).filter fun n => d ∣ a174989 n).card : ℝ) = ∑ n ∈ (Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)), if d ∣ a174989 n then (1 : ℝ) else 0 := by
  rw [Finset.card_filter]
  push_cast
  rfl

/-- Swapping the weighted modulus sum with the sum over (Finset.Ico ((2 ^ elements) ^ 3) (2 * (2 ^ elements) ^ 3)). -/
lemma weighted_sum_eq (k : ℕ) (w : ℕ → ℝ) :
    ∑ d ∈ (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)).divisors.filter (fun d => d < (((2 ^ k) ^ 6 : ℕ))), w d * (((Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)).filter fun n => d ∣ a174989 n).card : ℝ)
      = ∑ n ∈ (Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)), ∑ d ∈ (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)).divisors.filter (fun d => d < (((2 ^ k) ^ 6 : ℕ))),
          if d ∣ a174989 n then w d else 0 := by
  simp_rw [Ad_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> ring

/-- If `w` is a sieve minorant on the block, then the weighted modulus sum is
at most the count of rough values. -/
lemma roughCount_ge_weighted_sum {k : ℕ} (hk : 1 ≤ k) (w : ℕ → ℝ)
    (hminor : ∀ n ∈ (Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)),
      ∑ d ∈ (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)).divisors.filter (fun d => d < (((2 ^ k) ^ 6 : ℕ))),
          (if d ∣ a174989 n then w d else 0) ≤
        if Nat.Coprime (a174989 n) (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)) then (1 : ℝ) else 0) :
    ∑ d ∈ (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)).divisors.filter (fun d => d < (((2 ^ k) ^ 6 : ℕ))), w d * (((Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)).filter fun n => d ∣ a174989 n).card : ℝ)
      ≤ ((((Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)).filter fun n => (2 ^ k) ^ 2 ≤ (a174989 n).minFac).card) : ℝ) := by
  rw [weighted_sum_eq]
  calc ∑ n ∈ (Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)), ∑ d ∈ (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)).divisors.filter (fun d => d < (((2 ^ k) ^ 6 : ℕ))),
          (if d ∣ a174989 n then w d else 0)
        ≤ ∑ n ∈ (Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)), if Nat.Coprime (a174989 n) (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)) then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hminor
    _ = ((((Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)).filter fun n => (2 ^ k) ^ 2 ≤ (a174989 n).minFac).card) : ℝ) := by
          rw [Finset.card_filter]
          push_cast
          apply Finset.sum_congr rfl
          intro n hn
          have hiff := minFac_rough_iff_coprime hk hn
          by_cases hC : Nat.Coprime (a174989 n) (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ))
          · have hR : (2 ^ k) ^ 2 ≤ (a174989 n).minFac := hiff.mpr hC
            simp [hC, hR]
          · have hR : ¬ (2 ^ k) ^ 2 ≤ (a174989 n).minFac := fun h => hC (hiff.mp h)
            simp [hC, hR]

/-- Splitting the weighted modulus sum into main term plus signed remainder. -/
lemma weighted_split (k : ℕ) (w : ℕ → ℝ) :
    ∑ d ∈ (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)).divisors.filter (fun d => d < (((2 ^ k) ^ 6 : ℕ))), w d * (((Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)).filter fun n => d ∣ a174989 n).card : ℝ)
      = (∑ d ∈ (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)).divisors.filter (fun d => d < (((2 ^ k) ^ 6 : ℕ))),
            w d * (((((2 ^ k) ^ 3 : ℕ)) : ℝ) / (d : ℝ)))
        + ∑ d ∈ (((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ)).divisors.filter (fun d => d < (((2 ^ k) ^ 6 : ℕ))),
            w d * ((((Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)).filter fun n => d ∣ a174989 n).card : ℝ) - ((((2 ^ k) ^ 3 : ℕ)) : ℝ) / (d : ℝ)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  ring

/-- Conditional bridge: PaperLib-compatible sieve main/minorant input plus the
open signed distribution estimate `WDist` at level `D = t⁶` implies `R1.H1`. -/
theorem H1_of_sieve_and_WDist {w : ℕ → ℕ → ℝ}
    (hmain0 : (∃ K : ℕ, ∀ k ≥ K, (5 * (((2 ^ k) ^ 3 : ℕ) : ℝ)) / (16 * (k : ℝ)) ≤ ∑ d ∈ ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p)).divisors.filter (fun d => d < ((2 ^ k) ^ 6)), w k d * ((((2 ^ k) ^ 3 : ℕ) : ℝ) / (d : ℝ)))) (hminor0 : (∃ K : ℕ, ∀ k ≥ K, 1 ≤ k → ∀ n ∈ (Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)), ∑ d ∈ ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p)).divisors.filter (fun d => d < ((2 ^ k) ^ 6)), (if d ∣ a174989 n then w k d else 0) ≤ if Nat.Coprime (a174989 n) (∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) then (1 : ℝ) else 0)) (hbound0 : ∃ A : ℕ, 2 ≤ A ∧ ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K, |∑ d ∈ ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p)).divisors.filter (fun d => d < ((2 ^ k) ^ 6)), w k d * ((((Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)).filter fun n => d ∣ a174989 n).card : ℝ) - (((2 ^ k) ^ 3 : ℕ) : ℝ) / (d : ℝ))| ≤ C * (((2 ^ k) ^ 3 : ℕ) : ℝ) / (k : ℝ) ^ A) :
    OMA.R_oeis_a174989_R1.H1 := by
  obtain ⟨K1, hmain⟩ := hmain0
  obtain ⟨K2, hminor⟩ := hminor0
  obtain ⟨A, hA, C, hC, K3, hbound⟩ := hbound0
  intro B
  -- choose k large enough for all thresholds and for `16 * C ≤ k`
  let M : ℕ := max (B + 1) (max K1 (max K2 (max K3 (Nat.ceil (16 * C) + 1))))
  refine ⟨M, by omega, ?_⟩
  have hM1 : B < M := by omega
  have hK1 : K1 ≤ M := by omega
  have hK2 : K2 ≤ M := by omega
  have hK3 : K3 ≤ M := by omega
  have hMpos : 1 ≤ M := by omega
  have hCk : 16 * C ≤ (M : ℝ) := by
    have hceil : (16 * C) ≤ (Nat.ceil (16 * C) : ℝ) := Nat.le_ceil _
    have : (Nat.ceil (16 * C) : ℝ) + 1 ≤ (M : ℝ) := by
      have hle : Nat.ceil (16 * C) + 1 ≤ M := by omega
      exact_mod_cast hle
    linarith
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  -- minorant ⇒ roughCount ≥ weighted modulus sum
  have hrough := roughCount_ge_weighted_sum (k := M) hMpos (w M) (hminor M hK2 hMpos)
  -- split the weighted modulus sum
  set mainSum : ℝ := ∑ d ∈ (((∏ p ∈ (Finset.range ((2 ^ M) ^ 2)).filter Nat.Prime, p) : ℕ)).divisors.filter (fun d => d < (((2 ^ M) ^ 6 : ℕ))),
    w M d * (((((2 ^ M) ^ 3 : ℕ)) : ℝ) / (d : ℝ))
  set remSum : ℝ := ∑ d ∈ (((∏ p ∈ (Finset.range ((2 ^ M) ^ 2)).filter Nat.Prime, p) : ℕ)).divisors.filter (fun d => d < (((2 ^ M) ^ 6 : ℕ))),
    w M d * ((((Finset.Ico ((2 ^ M) ^ 3) (2 * (2 ^ M) ^ 3)).filter fun n => d ∣ a174989 n).card : ℝ) - ((((2 ^ M) ^ 3 : ℕ)) : ℝ) / (d : ℝ))
  have hsplit : ∑ d ∈ (((∏ p ∈ (Finset.range ((2 ^ M) ^ 2)).filter Nat.Prime, p) : ℕ)).divisors.filter (fun d => d < (((2 ^ M) ^ 6 : ℕ))), w M d * (((Finset.Ico ((2 ^ M) ^ 3) (2 * (2 ^ M) ^ 3)).filter fun n => d ∣ a174989 n).card : ℝ)
      = mainSum + remSum := weighted_split M (w M)
  have hmainM : (5 * ((((2 ^ M) ^ 3 : ℕ)) : ℝ)) / (16 * (M : ℝ)) ≤ mainSum := hmain M hK1
  have hremM : |remSum| ≤ C * ((((2 ^ M) ^ 3 : ℕ)) : ℝ) / (M : ℝ) ^ A := hbound M hK3
  -- bound the remainder by `N_k / (16 k)`
  have hNk_nonneg : (0 : ℝ) ≤ ((((2 ^ M) ^ 3 : ℕ)) : ℝ) := Nat.cast_nonneg _
  have hMge1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
  have hpow_ge : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ A := by
    simpa using pow_le_pow_right₀ hMge1R hA
  have hrem_le : |remSum| ≤ ((((2 ^ M) ^ 3 : ℕ)) : ℝ) / (16 * (M : ℝ)) := by
    have h1 : C * ((((2 ^ M) ^ 3 : ℕ)) : ℝ) / (M : ℝ) ^ A ≤ C * ((((2 ^ M) ^ 3 : ℕ)) : ℝ) / (M : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (mul_nonneg hC.le hNk_nonneg)
        (pow_pos hMposR 2) hpow_ge
    have h2 : C * ((((2 ^ M) ^ 3 : ℕ)) : ℝ) / (M : ℝ) ^ 2 ≤ ((((2 ^ M) ^ 3 : ℕ)) : ℝ) / (16 * (M : ℝ)) := by
      rw [div_le_div_iff₀ (pow_pos hMposR 2) (mul_pos (by norm_num) hMposR)]
      have hstep : (16 * C) * (((((2 ^ M) ^ 3 : ℕ)) : ℝ) * (M : ℝ)) ≤
          (M : ℝ) * (((((2 ^ M) ^ 3 : ℕ)) : ℝ) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hCk (mul_nonneg hNk_nonneg (le_of_lt hMposR))
      nlinarith [hstep, sq_nonneg (M : ℝ)]
    exact hremM.trans (h1.trans h2)
  -- assemble
  have hAd_ge : ((((2 ^ M) ^ 3 : ℕ)) : ℝ) / (4 * (M : ℝ)) ≤ ((((Finset.Ico ((2 ^ M) ^ 3) (2 * (2 ^ M) ^ 3)).filter fun n => (2 ^ M) ^ 2 ≤ (a174989 n).minFac).card) : ℝ) := by
    have hrough' : mainSum + remSum ≤ ((((Finset.Ico ((2 ^ M) ^ 3) (2 * (2 ^ M) ^ 3)).filter fun n => (2 ^ M) ^ 2 ≤ (a174989 n).minFac).card) : ℝ) := by
      rw [← hsplit]; exact hrough
    have hrem_lower : -(((((2 ^ M) ^ 3 : ℕ)) : ℝ) / (16 * (M : ℝ))) ≤ remSum := by
      have := (abs_le.mp hrem_le).1
      linarith
    have hmain' : (5 * ((((2 ^ M) ^ 3 : ℕ)) : ℝ)) / (16 * (M : ℝ)) ≤ mainSum := hmainM
    have hmul : (5 * ((((2 ^ M) ^ 3 : ℕ)) : ℝ)) / (16 * (M : ℝ)) - ((((2 ^ M) ^ 3 : ℕ)) : ℝ) / (16 * (M : ℝ))
        = ((((2 ^ M) ^ 3 : ℕ)) : ℝ) / (4 * (M : ℝ)) := by
      field_simp
      ring
    linarith
  have hnat : (((2 ^ M) ^ 3 : ℕ)) ≤ 4 * M * (((Finset.Ico ((2 ^ M) ^ 3) (2 * (2 ^ M) ^ 3)).filter fun n => (2 ^ M) ^ 2 ≤ (a174989 n).minFac).card) := by
    have hreal : ((((2 ^ M) ^ 3 : ℕ)) : ℝ) ≤ 4 * (M : ℝ) * ((((Finset.Ico ((2 ^ M) ^ 3) (2 * (2 ^ M) ^ 3)).filter fun n => (2 ^ M) ^ 2 ≤ (a174989 n).minFac).card) : ℝ) := by
      have := hAd_ge
      have hpos4 : (0 : ℝ) < 4 * (M : ℝ) := mul_pos (by norm_num) hMposR
      have htmp : ((((2 ^ M) ^ 3 : ℕ)) : ℝ) ≤ (4 * (M : ℝ)) * (((((Finset.Ico ((2 ^ M) ^ 3) (2 * (2 ^ M) ^ 3)).filter fun n => (2 ^ M) ^ 2 ≤ (a174989 n).minFac).card) : ℝ)) := by
        rw [div_le_iff₀ hpos4] at this
        linarith
      nlinarith
    exact_mod_cast hreal
  change (((2 ^ M) ^ 3 : ℕ)) ≤ 4 * M * (((Finset.Ico ((2 ^ M) ^ 3) (2 * (2 ^ M) ^ 3)).filter fun n => (2 ^ M) ^ 2 ≤ (a174989 n).minFac).card)
  exact hnat




lemma sum_moebius_divisors_gcd (g : ℕ) :
    ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) =
      if g = 1 then (1 : ℝ) else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f g)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have hZ : (∑ d ∈ g.divisors, ArithmeticFunction.moebius d) =
      if g = 1 then (1 : ℤ) else 0 := by
    simpa using h
  rw [← Int.cast_sum, hZ]
  split <;> simp

lemma a_lt_Dk {k n : ℕ} (hk : 1 ≤ k) (hn : n ∈ (Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3))) :
    a174989 n < (2 ^ k) ^ 6 := by
  have hpos : 0 < n := by
    rw [Finset.mem_Ico] at hn
    have h3 : 0 < (2 ^ k) ^ 3 := by positivity
    omega
  obtain ⟨hlo, hhi⟩ := envelopes n hpos
  rw [Finset.mem_Ico] at hn
  have ht : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have ht3 : 8 ≤ (2 ^ k) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left ht 3
  nlinarith

lemma mu_minor {k : ℕ} (hk : 1 ≤ k) :
    ∀ n ∈ (Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)),
      ∑ d ∈ ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ).divisors.filter
          (fun d => d < (2 ^ k) ^ 6),
        (if d ∣ a174989 n then (ArithmeticFunction.moebius d : ℝ) else 0) ≤
      if Nat.Coprime (a174989 n)
          ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ) then (1 : ℝ) else 0 := by
  intro n hn
  set P : ℕ := ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ) with hP
  set g : ℕ := Nat.gcd (a174989 n) P with hgdef
  have haD : a174989 n < (2 ^ k) ^ 6 := a_lt_Dk hk hn
  have hposn : 0 < n := by rw [Finset.mem_Ico] at hn; omega
  have hposa : 0 < a174989 n := by
    have h1 := (envelopes n hposn).1
    nlinarith
  have hposP : 0 < P := by
    apply Finset.prod_pos
    intro p hp
    exact (Finset.mem_filter.mp hp).2.pos
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hposa
  have hsum : ∑ d ∈ P.divisors.filter (fun d => d < (2 ^ k) ^ 6),
        (if d ∣ a174989 n then (ArithmeticFunction.moebius d : ℝ) else 0)
      = ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) := by
    have h1 : ∑ d ∈ P.divisors.filter (fun d => d < (2 ^ k) ^ 6),
          (if d ∣ a174989 n then (ArithmeticFunction.moebius d : ℝ) else 0)
        = ∑ d ∈ P.divisors, (if d ∣ a174989 n then (ArithmeticFunction.moebius d : ℝ) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hdn : d ∣ a174989 n
      · have hdlt : d < (2 ^ k) ^ 6 := lt_of_le_of_lt (Nat.le_of_dvd hposa hdn) haD
        simp [hdn, hdlt]
      · simp [hdn]
    have h2 : ∑ d ∈ P.divisors, (if d ∣ a174989 n then (ArithmeticFunction.moebius d : ℝ) else 0)
        = ∑ d ∈ P.divisors.filter (fun d => d ∣ a174989 n), (ArithmeticFunction.moebius d : ℝ) := by
      rw [Finset.sum_filter]
    rw [h1, h2]
    congr 1
    ext d
    constructor
    · intro hd
      obtain ⟨hdP, hdn⟩ := Finset.mem_filter.mp hd
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hdn (Nat.dvd_of_mem_divisors hdP), hgpos.ne'⟩
    · intro hdg
      have hdg' := Nat.dvd_of_mem_divisors hdg
      exact Finset.mem_filter.mpr ⟨
        Nat.mem_divisors.mpr ⟨dvd_trans hdg' (Nat.gcd_dvd_right _ _), hposP.ne'⟩,
        dvd_trans hdg' (Nat.gcd_dvd_left _ _)⟩
  rw [hsum, sum_moebius_divisors_gcd g]

theorem main : H1 → H2 → OMA.R_oeis_a174989_R1.H1 := by
  intro h1 h2
  obtain ⟨K1, hm⟩ := h1
  obtain ⟨A, hA, C, hC, K2, hb⟩ := h2
  have hmain0 : ∃ K : ℕ, ∀ k ≥ K,
      (5 * (((2 ^ k) ^ 3 : ℕ) : ℝ)) / (16 * (k : ℝ)) ≤
        ∑ d ∈ ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ).divisors.filter
            (fun d => d < (2 ^ k) ^ 6),
          (ArithmeticFunction.moebius d : ℝ) * ((((2 ^ k) ^ 3 : ℕ) : ℝ) / (d : ℝ)) :=
    ⟨K1, hm⟩
  have hminor0 : ∃ K : ℕ, ∀ k ≥ K, 1 ≤ k →
      ∀ n ∈ (Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)),
        ∑ d ∈ ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ).divisors.filter
            (fun d => d < (2 ^ k) ^ 6),
          (if d ∣ a174989 n then (ArithmeticFunction.moebius d : ℝ) else 0) ≤
        if Nat.Coprime (a174989 n)
            ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ) then (1 : ℝ) else 0 :=
    ⟨1, fun k _ hk => mu_minor hk⟩
  have hbound0 : ∃ A : ℕ, 2 ≤ A ∧ ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      |∑ d ∈ ((∏ p ∈ (Finset.range ((2 ^ k) ^ 2)).filter Nat.Prime, p) : ℕ).divisors.filter
            (fun d => d < (2 ^ k) ^ 6),
          (ArithmeticFunction.moebius d : ℝ) *
            ((((Finset.Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)).filter fun n => d ∣ a174989 n).card : ℝ) -
              (((2 ^ k) ^ 3 : ℕ) : ℝ) / (d : ℝ))| ≤
        C * (((2 ^ k) ^ 3 : ℕ) : ℝ) / (k : ℝ) ^ A :=
    ⟨A, hA, C, hC, K2, hb⟩
  exact H1_of_sieve_and_WDist (w := fun _k d => (ArithmeticFunction.moebius d : ℝ)) hmain0 hminor0 hbound0

end OMA.R_oeis_a174989_R1_H1_R2
