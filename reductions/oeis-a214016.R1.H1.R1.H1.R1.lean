import OMAReductions.R_oeis_a214016_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

-- Reduction oeis-a214016.R1.H1.R1.H1.R1 of step oeis-a214016.R1.H1.R1.H1
-- Credit: @Pampasgras

open Finset
open scoped BigOperators

namespace OMA.R_oeis_a214016_R1_H1_R1_H1_R1

/-- A lower linear-sieve weight at level 2^(9k) and sifting cutoff 2^(4k+1).
The main term uses the local density 1/φ(d) at each odd modulus. -/
def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  let moduli := (range (2 ^ (9*k))).filter Odd
  ∃ w : ℕ → ℝ,
    (∀ d ∈ moduli, |w d| ≤ 1) ∧
    (∀ n : ℕ, 1 < n → Odd n →
      (∑ d ∈ moduli, if d ∣ n then w d else 0) ≤
        if 2 ^ (4*k+1) ≤ n.minFac then 1 else 0) ∧
    1 ≤ (k : ℝ)^2 * ∑ d ∈ moduli, w d / (d.totient : ℝ)

/-- The mean absolute discrepancy for the reduced congruence 2p ≡ 1 modulo d. -/
def H2 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  let primes := (range (2 ^ (20*k))).filter Nat.Prime
  let moduli := (range (2 ^ (9*k))).filter Odd
  2 * (k : ℝ)^2 * (∑ d ∈ moduli,
    |((primes.filter fun p => d ∣ 2*p-1).card : ℝ) -
      (primes.card : ℝ) / (d.totient : ℝ)|) ≤ (primes.card : ℝ)

lemma exp_growth (k : ℕ) (hk : 1 ≤ k) :
    100 * k^4 ≤ (2 : ℕ) ^ (20*k) := by
  have ha : k ^ 4 ≤ ((2 : ℕ)^k)^4 :=
    Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le _
  have hb : 100 ≤ (2 : ℕ) ^ (16*k) :=
    (show 100 ≤ (2 : ℕ)^16 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  convert Nat.mul_le_mul hb ha using 1
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

lemma prime_count_growth (k : ℕ) (hk : 1 ≤ k) :
    ((2 ^ (20*k) : ℕ) : ℝ) ≤
      40 * (k : ℝ) * (((range (2 ^ (20*k))).filter Nat.Prime).card : ℝ) := by
  let X : ℕ := 2 ^ (20*k)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (100 : ℝ) * (k : ℝ)^4 ≤ X := by exact_mod_cast exp_growth k hk
  have hk4 : (k : ℝ) ≤ (k : ℝ)^4 := by
    calc
      (k : ℝ) = (k : ℝ)^1 := by ring
      _ ≤ (k : ℝ)^4 := pow_le_pow_right₀ hkR (by decide)
  have hx1 : (1 : ℝ) ≤ X := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (X : ℝ) = 20 * (k : ℝ) * Real.log 2 := by
    dsimp [X]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hlogAdd : Real.log ((X : ℝ) + 1) ≤ (20 * (k : ℝ) + 1) * Real.log 2 := by
    calc
      Real.log ((X : ℝ) + 1) ≤ Real.log (2 * X) :=
        (Real.log_le_log_iff (by positivity) (by positivity)).2 (by linarith)
      _ = _ := by
        rw [Real.log_mul (by norm_num) (by positivity), hlog]
        ring
  have hhalf : ((X : ℝ) / 2) * Real.log 2 ≤
      (X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1) := by
    have hh : 20 * (k : ℝ) + 1 ≤ (X : ℝ) / 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right hh hlog2.le]
  have hπ := (div_le_iff₀ (show 0 < Real.log (X : ℝ) by rw [hlog]; positivity)).1
    (Chebyshev.pi_ge X)
  have hmul := hhalf.trans hπ
  rw [hlog, ← mul_assoc] at hmul
  have hn := (mul_le_mul_iff_left₀ hlog2).mp hmul
  have hnot : ¬ X.Prime :=
    Nat.Prime.not_prime_pow (by omega : 2 ≤ 20*k)
  have hcount : X.primeCounting = ((range X).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
      range_add_one, filter_insert, if_neg hnot]
  change (X : ℝ) ≤ 40 * (k : ℝ) * (((range X).filter Nat.Prime).card : ℝ)
  rw [hcount] at hn
  linarith

lemma shift_sift (k p : ℕ) (hp : p < 2 ^ (20*k))
    (hmin : 2 ^ (4*k+1) ≤ (2*p-1).minFac) :
    2*p-1 < (2*p-1).minFac ^ 5 := by
  calc
    2*p-1 < 2 * 2 ^ (20*k) := by omega
    _ ≤ ((2 : ℕ) ^ (4*k+1)) ^ 5 := by
      rw [← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hmin 5

lemma divisor_sum (s moduli : Finset ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ s, ∑ d ∈ moduli, if d ∣ 2*p-1 then w d else 0) =
      ∑ d ∈ moduli, w d * ((s.filter fun p => d ∣ 2*p-1).card : ℝ) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter]
  simp [mul_comm]

theorem main : H1 → H2 → OMA.R_oeis_a214016_R1_H1_R1.H1 := by
  rintro ⟨K, hweight⟩ ⟨L, hdist⟩ B
  let k := max (B+1) (max K L)
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hBk : B < k := by dsimp [k]; omega
  have hkK : K ≤ k := by dsimp [k]; omega
  have hkL : L ≤ k := by dsimp [k]; omega
  let X : ℕ := 2 ^ (20*k)
  let primes := (range X).filter Nat.Prime
  let good := primes.filter fun p => 2*p-1 < (2*p-1).minFac ^ 5
  let moduli := (range (2 ^ (9*k))).filter Odd
  obtain ⟨w, hw, hpoint, hmass⟩ := hweight k hkK
  let error : ℕ → ℝ := fun d =>
    ((primes.filter fun p => d ∣ 2*p-1).card : ℝ) -
      (primes.card : ℝ) / (d.totient : ℝ)
  have he : 2 * (k : ℝ)^2 * (∑ d ∈ moduli, |error d|) ≤ primes.card :=
    hdist k hkL
  have hmain : (primes.card : ℝ) ≤
      (k : ℝ)^2 * ((primes.card : ℝ) * ∑ d ∈ moduli, w d / (d.totient : ℝ)) := by
    change 1 ≤ (k : ℝ)^2 * ∑ d ∈ moduli, w d / (d.totient : ℝ) at hmass
    calc
      (primes.card : ℝ) = (primes.card : ℝ) * 1 := by ring
      _ ≤ (primes.card : ℝ) * ((k : ℝ)^2 * ∑ d ∈ moduli, w d / (d.totient : ℝ)) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = _ := by ring
  have hbound : (∑ d ∈ moduli, -|error d|) ≤ ∑ d ∈ moduli, w d * error d := by
    apply sum_le_sum
    intro d hd
    have habs : |w d * error d| ≤ |error d| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw d hd)
    exact (neg_le_neg habs).trans (neg_abs_le _)
  have hsum : (primes.card : ℝ) * (∑ d ∈ moduli, w d / (d.totient : ℝ)) +
       (∑ d ∈ moduli, w d * error d) =
      ∑ d ∈ moduli, w d * ((primes.filter fun p => d ∣ 2*p-1).card : ℝ) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    dsimp [error]
    ring
  have hgood :
      (∑ d ∈ moduli, w d * ((primes.filter fun p => d ∣ 2*p-1).card : ℝ)) ≤ good.card := by
    rw [← divisor_sum]
    calc
      _ ≤ ∑ p ∈ primes, if 2*p-1 < (2*p-1).minFac ^ 5 then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpX, hprime⟩ := mem_filter.mp hp
        have htwo := hprime.two_le
        have hodd : Odd (2*p-1) := ⟨p-1, by omega⟩
        refine (hpoint (2*p-1) (by omega) hodd).trans ?_
        by_cases hmin : 2^(4*k+1) ≤ (2*p-1).minFac
        · simp [hmin, shift_sift k p (mem_range.mp hpX) hmin]
        · simp only [if_neg hmin]
          split <;> norm_num
      _ = (good.card : ℝ) := by rw [← sum_filter]; simp [good]
  rw [sum_neg_distrib] at hbound
  have hscaled := mul_le_mul_of_nonneg_left hbound (sq_nonneg (k : ℝ))
  have hg := mul_le_mul_of_nonneg_left hgood (sq_nonneg (k : ℝ))
  have hs := congrArg (fun t : ℝ => (k : ℝ)^2 * t) hsum
  have hcard : (primes.card : ℝ) ≤ 2 * (k : ℝ)^2 * good.card := by
    nlinarith only [he, hmain, hscaled, hg, hs]
  have hgrowth : (X : ℝ) ≤ 40 * (k : ℝ) * primes.card := prime_count_growth k hk
  have hx : (100 : ℝ) * (k : ℝ)^4 ≤ X := by exact_mod_cast exp_growth k hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hscaledCount := mul_le_mul_of_nonneg_left hcard (show 0 ≤ 40 * (k : ℝ) by positivity)
  have hscaledK : 80 * (k : ℝ)^3 * (k : ℝ) ≤ 80 * (k : ℝ)^3 * good.card := by
    nlinarith only [hgrowth, hx, hscaledCount, show 0 ≤ (k : ℝ)^4 by positivity]
  have hc : k ≤ good.card := by
    have hcR : (k : ℝ) ≤ (good.card : ℝ) :=
      (mul_le_mul_iff_right₀ (show 0 < 80 * (k : ℝ)^3 by positivity)).mp hscaledK
    exact_mod_cast hcR
  refine ⟨X, ?_⟩
  have hsub : good ⊆ (range X).filter
      (fun p => p.Prime ∧ 2*p-1 < (2*p-1).minFac ^ 5) := by
    intro p hp
    obtain ⟨hp, hsift⟩ := mem_filter.mp hp
    obtain ⟨hp, hpprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, hpprime, hsift⟩
  exact hBk.trans_le (hc.trans (card_le_card hsub))

end OMA.R_oeis_a214016_R1_H1_R1_H1_R1
