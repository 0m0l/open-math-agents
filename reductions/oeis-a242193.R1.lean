import OMAStatements.S_oeis_a242193
import Mathlib

-- Credit: @i-qedaudit
-- A242193 asks whether each Bernoulli numerator after the fourth has a new prime.
-- At the cutoff 2n+1, a larger prime sees every earlier even index in its first
-- period modulo p-1. Small repeated primes and large repeated primes therefore
-- pose different valuation problems. The bounds below are sufficient estimates.
namespace OMA.R_oeis_a242193_R1
open Finset OMA.S_oeis_a242193

/-- Small repeated primes, with their full powers in the current numerator,
account for less than its square root. -/
def H1 : Prop := ∀ n : ℕ, 4 < n →
  let a := (bernoulli (2*n)).num.natAbs
  let old := ∏ k ∈ Ico 1 n, (bernoulli (2*k)).num.natAbs
  let repeated := a.primeFactors.filter (fun p => p ∣ old)
  (∏ p ∈ repeated with p ≤ 2*n+1, p ^ a.factorization p)^2 < a

/-- The product of the full powers of the large repeated primes is less
than the square root of the current numerator. -/
def H2 : Prop := ∀ n : ℕ, 4 < n →
  let a := (bernoulli (2*n)).num.natAbs
  let old := ∏ k ∈ Ico 1 n, (bernoulli (2*k)).num.natAbs
  let repeated := a.primeFactors.filter (fun p => p ∣ old)
  (∏ p ∈ repeated with 2*n+1 < p, p ^ a.factorization p)^2 < a

lemma find_new_prime {a old cutoff : ℕ}
    (small : (∏ p ∈ a.primeFactors.filter (fun p => p ∣ old) with p ≤ cutoff,
      p ^ a.factorization p)^2 < a)
    (large : (∏ p ∈ a.primeFactors.filter (fun p => p ∣ old) with cutoff < p,
      p ^ a.factorization p)^2 < a) : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬p ∣ old := by
  by_contra! no
  have all : a.primeFactors.filter (fun p => p ∣ old) = a.primeFactors := by
    apply filter_eq_self.mpr
    intro p hp
    exact no p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
  rw [all] at small large
  let s := ∏ p ∈ a.primeFactors with p ≤ cutoff, p ^ a.factorization p
  let l := ∏ p ∈ a.primeFactors with cutoff < p, p ^ a.factorization p
  have split : s*l = a := by
    dsimp only [s,l]
    have h := prod_filter_mul_prod_filter_not a.primeFactors (fun p => p ≤ cutoff)
      (fun p => p^a.factorization p)
    exact (by simpa only [not_le] using h.trans (Nat.prod_primeFactors_pow_factorization (show a≠0 by omega)).symm)
  have below : s*l < a := by
    rcases le_total s l with h | h
    · exact (Nat.mul_le_mul_right l h).trans_lt (by simpa only [l,pow_two] using large)
    · exact (Nat.mul_le_mul_left s h).trans_lt (by simpa only [s,pow_two] using small)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242193.main := by
  intro small large n hn
  obtain ⟨p,hp,current,fresh⟩ := find_new_prime (small n hn) (large n hn)
  have bridge (z : ℤ) : (p:ℤ) ∣ z ↔ p ∣ z.natAbs := by
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs (a := (p:ℤ)) (b := z)).symm
  refine ⟨p,hp,(bridge _).mpr current,?_⟩
  intro k hk lt dv
  apply fresh
  exact ((bridge _).mp dv).trans (dvd_prod_of_mem (fun j => (bernoulli (2*j)).num.natAbs)
    (mem_Ico.mpr ⟨hk,lt⟩))

end OMA.R_oeis_a242193_R1

/-! A divisor of the denominator correction cannot divide a Bernoulli numerator. -/
open Finset
namespace BernoulliFresh

theorem exclude_denominator_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (period : p - 1 ∣ 2*n) : ¬ p ∣ (bernoulli (2*n)).num.natAbs := by
  let s := (range (2*n+2)).filter fun q => q.Prime ∧ q-1 ∣ 2*n
  have mem : p ∈ s := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by have := Nat.le_of_dvd (by omega : 0<2*n) period; omega),hp,period⟩
  let t := ∑ q ∈ s.erase p, (1:ℚ)/q
  have cop : t.den.Coprime p := by
    refine Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _) (Nat.Coprime.prod_left ?_)
    intro q hq
    obtain ⟨diff, hqs⟩ := mem_erase.mp hq
    have prime := (mem_filter.mp hqs).2.1
    rw [show ((1:ℚ)/q).den = q by simp [prime.ne_zero]]
    exact (Nat.coprime_primes prime hp).mpr diff
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen n
  change (z:ℚ) = bernoulli (2*n) + ∑ q ∈ s, (1:ℚ)/q at hz
  rw [←add_sum_erase s _ mem] at hz
  have cut : (1:ℚ)/p = (z:ℚ)-(bernoulli (2*n)+t) := by dsimp only [t]; linarith
  intro bad
  have bd : (bernoulli (2*n)).den.Coprime p := by
    exact ((bernoulli (2*n)).reduced.of_dvd_left bad).symm
  have cd := (bd.mul_left cop).of_dvd_left (Rat.add_den_dvd (bernoulli (2*n)) t)
  have zd : ((z:ℚ).den).Coprime p := by simp
  have total := (zd.mul_left cd).of_dvd_left (Rat.sub_den_dvd (z:ℚ) (bernoulli (2*n)+t))
  rw [←cut,show ((1:ℚ)/p).den = p by simp [hp.ne_zero]] at total
  exact (hp.coprime_iff_not_dvd.mp total) dvd_rfl

end BernoulliFresh

/-! Euler's formula supplies a lower bound for even Bernoulli numbers. -/
open Filter Real
open scoped Topology
namespace BernoulliFresh

theorem zeta_bound {n : ℕ} (hn : 0<n) :
    1 ≤ ((2*π)^(2*n)/(2*n).factorial:ℝ)*|(bernoulli (2*n):ℝ)| := by
  have hs := hasSum_zeta_nat hn.ne'
  have hs1 := hs.summable.le_tsum 1 (fun m _ => by positivity)
  rw [hs.tsum_eq] at hs1
  simp only [Nat.cast_one,one_pow,div_one] at hs1
  have hab := hs1.trans (le_abs_self _)
  simp only [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg pi_pos.le,
    abs_of_nonneg (show (0:ℝ)≤((2*n).factorial:ℝ) by positivity)] at hab
  have pt : (2:ℝ)^(2*n-1) ≤ 2^(2*n) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [mul_pow]
  calc
    1 ≤ _ := hab
    _ ≤ (2:ℝ)^(2*n)*π^(2*n)*|(bernoulli (2*n):ℝ)|/(2*n).factorial := by gcongr
    _ = _ := by ring

theorem nonzero {n : ℕ} (hn : 0<n) : bernoulli (2*n)≠0 := by
  intro h
  have b := zeta_bound hn
  norm_num [h] at b

theorem real_abs_le_numerator (b : ℚ) : |(b:ℝ)| ≤ b.num.natAbs := by
  rw [Rat.cast_def,abs_div,abs_of_nonneg (show (0:ℝ)≤(b.den:ℝ) by positivity),Nat.cast_natAbs,Int.cast_abs]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast Nat.succ_le_of_lt b.den_pos)

theorem eventually_large_num : ∀ᶠ n : ℕ in atTop, 1 < (bernoulli (2*n)).num.natAbs := by
  have small := (FloorSemiring.tendsto_pow_div_factorial_atTop (2*π)).eventually_lt_const zero_lt_one
  obtain ⟨N,hN⟩ := eventually_atTop.1 small
  apply eventually_atTop.2
  refine ⟨N+1,fun n hn => ?_⟩
  have h := zeta_bound (n:=n) (by omega)
  have hs := hN (2*n) (by omega)
  have ha : 1 < |(bernoulli (2*n):ℝ)| := by
    by_contra! le
    have bound := mul_le_mul_of_nonneg_left le
      (by positivity : 0≤((2*π)^(2*n)/(2*n).factorial:ℝ))
    linarith
  exact_mod_cast ha.trans_le (real_abs_le_numerator _)

end BernoulliFresh

/-! A numerical threshold for the growth of the Bernoulli numerator. -/
open Real
namespace BernoulliFresh

theorem pow_eight_lt_factorial {m : ℕ} (hm : 20 ≤ m) : 8^m < m.factorial := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [pow_succ,Nat.factorial_succ]
    calc
      8^m*8 < m.factorial*8 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ (m+1)*m.factorial := by
        rw [Nat.mul_comm m.factorial]
        exact Nat.mul_le_mul_right _ (by omega)

theorem large_num_of_ten {n : ℕ} (hn : 10 ≤ n) : 1 < (bernoulli (2*n)).num.natAbs := by
  have hp : (2*π)^(2*n) ≤ (8:ℝ)^(2*n) := by
    gcongr
    linarith [pi_lt_four]
  have fac : (8:ℝ)^(2*n) < ((2*n).factorial:ℝ) := by
    exact_mod_cast pow_eight_lt_factorial (m:=2*n) (by omega)
  have small := (div_lt_one (by positivity : (0:ℝ)<((2*n).factorial:ℝ))).mpr (hp.trans_lt fac)
  have h := zeta_bound (n:=n) (by omega)
  have ha : 1 < |(bernoulli (2*n):ℝ)| := by
    by_contra! le
    have bound := mul_le_mul_of_nonneg_left le (by positivity : 0≤((2*π)^(2*n)/(2*n).factorial:ℝ))
    linarith
  exact_mod_cast ha.trans_le (real_abs_le_numerator _)

end BernoulliFresh

/-! Arbitrarily late first appearances of arbitrarily large Bernoulli numerator primes. -/
namespace BernoulliFresh
open Finset Filter


theorem A_pos {n : ℕ} (hn : 0 < n) : 0 < (bernoulli (2*n)).num.natAbs := by
  apply Nat.pos_of_ne_zero
  intro h
  have z := Int.natAbs_eq_zero.mp h
  exact nonzero hn (Rat.num_eq_zero.mp z)

theorem large_on_factorial_multiples {m d p : ℕ} (hm : 0 < m) (multiplier : d.factorial ∣ m)
    (hp : p.Prime) (divides : p ∣ (bernoulli (2*m)).num.natAbs) : d+1 < p := by
  by_contra! le
  have pd : p-1 ∣ d.factorial := Nat.dvd_factorial (by have := hp.two_le; omega) (by omega)
  exact exclude_denominator_prime hm hp (pd.trans (multiplier.trans (dvd_mul_left m 2))) divides

theorem escape_initial_segment (N B n : ℕ) (hn : 10 ≤ n)
    (mult : (B + ∑ k ∈ range (N+1), (bernoulli (2*k)).num.natAbs).factorial ∣ n) :
    ∃ p > B, p.Prime ∧ p ∣ (bernoulli (2*n)).num.natAbs ∧ ∀ k : ℕ, 0<k → k≤N → ¬p ∣ (bernoulli (2*k)).num.natAbs := by
  let D := B + ∑ k ∈ range (N+1), (bernoulli (2*k)).num.natAbs
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (ne_of_gt (large_num_of_ten hn))
  have above := large_on_factorial_multiples (by omega : 0 < n) mult hp dp
  have B_le : B ≤ D := Nat.le_add_right _ _
  refine ⟨p,by omega,hp,dp,?_⟩
  intro k hk hN bad
  have single : (bernoulli (2*k)).num.natAbs ≤ ∑ j ∈ range (N+1), (bernoulli (2*j)).num.natAbs :=
    single_le_sum (fun j _ => Nat.zero_le ((bernoulli (2*j)).num.natAbs)) (mem_range.mpr (by omega))
  have larger := Nat.le_of_dvd (A_pos hk) bad
  omega

theorem unbounded_fresh (N B : ℕ) :
    ∃ n > N, ∃ p > B, p.Prime ∧ p ∣ (bernoulli (2*n)).num.natAbs ∧
      ∀ k : ℕ, 0<k → k<n → ¬p ∣ (bernoulli (2*k)).num.natAbs := by
  classical
  let d := (B + ∑ k ∈ range (N+1), (bernoulli (2*k)).num.natAbs).factorial
  have hd : 0 < d := Nat.factorial_pos _
  let m := d*10
  have bound : 10 ≤ m := by dsimp only [m]; omega
  obtain ⟨p,large,hp,dp,noOld⟩ := escape_initial_segment N B m bound (dvd_mul_right d _)
  have anyIndex : ∃ k : ℕ, 0<k ∧ p ∣ (bernoulli (2*k)).num.natAbs := ⟨m,by omega,dp⟩
  let n := Nat.find anyIndex
  have hit : 0 < n ∧ p ∣ (bernoulli (2*n)).num.natAbs := Nat.find_spec anyIndex
  have late : N<n := by
    by_contra! early
    exact noOld n hit.1 early hit.2
  exact ⟨n,late,p,large,hp,hit.2,fun k hk hk' old => Nat.find_min anyIndex hk' ⟨hk,old⟩⟩

end BernoulliFresh

