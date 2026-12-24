import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Third small-prime size test, at cutoff 2000001, for consecutive Fibonacci totients above
n = 3030, with a split at n = 4500 and at n = 31504.
An equality of the totients of F n and F (n + 1) forces both ordered pairs (n, n + 1) and
(n + 1, n) to pass the 2000001-cutoff size inequality (2000001 = 4 * 500000 + 1, so primes
above 2000001 that divide F v are spaced by 4 for odd v and by 2 for even v).
Index 3031 passes the 99989 test but fails the 2000001 test. A float probe shows that
every index in 3030 < n <= 31504 fails the two-sided 99989 test or the two-sided 2000001
test (only 115 indices there pass the 99989 test; the smallest 2000001 margin is about
9.5e-5 in log scale, at n = 3031), and 31505 is the first index that passes both.
H1 is the window 3030 < n <= 4500, H2 is the window 4500 < n <= 31504, and H3 is the
tail 31504 < n with all earlier tests and the new two-sided 2000001 test.
-/

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace Size2000001

open Finset

private def factorRatio (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

private def tailPrimes (a : ℕ) : Finset ℕ := a.primeFactors.filter (fun p => ¬ p ≤ 2000001)

private def smallTotient (a : ℕ) : ℚ :=
  (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 2000001), factorRatio p

private def primeSpacing (v : ℕ) : ℕ := if v % 2 = 1 then 4 else 2

private def sizeCompatible (u v : ℕ) : Prop :=
  let d := primeSpacing v
  let b := Nat.fib v
  (2000001 : ℚ) * smallTotient b ^ d ≤
    (2000001 + (d : ℚ) * ((tailPrimes b).card : ℚ)) * smallTotient (Nat.fib u) ^ d

theorem factorRatio_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ factorRatio p := by
  unfold factorRatio
  have h : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := lt_of_lt_of_le (by norm_num) h
  apply sub_nonneg.mpr
  simpa using (inv_le_inv₀ hp0 (by norm_num : (0 : ℚ) < 1)).mpr h

theorem one_factor_bound {q p d : ℕ} (hd : 0 < d) (hqp : q + d ≤ p) :
    (q : ℚ) ≤ ((q : ℚ) + d) * factorRatio p ^ d := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hc : (0 : ℚ) < (q : ℚ) + d := by positivity
  have hp : (q : ℚ) + d ≤ (p : ℚ) := by exact_mod_cast hqp
  have hp' : (0 : ℚ) < (p : ℚ) := hc.trans_le hp
  have hratio : 0 ≤ factorRatio p := factorRatio_nonneg (by omega)
  have hbern := one_add_mul_sub_le_pow (a := factorRatio p) (by linarith) d
  have hinv := (inv_le_inv₀ hp' hc).mpr hp
  have hscaled := mul_le_mul_of_nonneg_left hinv hdq.le
  have hcompare : 1 - (d : ℚ) * ((q : ℚ) + d)⁻¹ ≤ 1 + (d : ℚ) * (factorRatio p - 1) := by
    unfold factorRatio
    linarith
  calc
    (q : ℚ) = ((q : ℚ) + d) * (1 - (d : ℚ) * ((q : ℚ) + d)⁻¹) := by
      field_simp
      ring
    _ ≤ ((q : ℚ) + d) * factorRatio p ^ d :=
      mul_le_mul_of_nonneg_left (hcompare.trans hbern) hc.le

theorem congruent_gap {d a b : ℕ} (hab : a < b) (hmod : a ≡ b [MOD d]) :
    a + d ≤ b := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hmod.dvd'
  omega

-- Multiply Bernoulli bounds along the ordered prime factors.
theorem tail_bound (s : Finset ℕ) (q d : ℕ) (hd : 0 < d)
    (hs : ∀ p ∈ s, q < p ∧ q ≡ p [MOD d]) :
    (q : ℚ) ≤ ((q : ℚ) + (d : ℚ) * (s.card : ℚ)) * (∏ p ∈ s, factorRatio p) ^ d := by
  induction s using Finset.induction_on_min generalizing q with
  | empty => simp
  | insert a s hmin ih =>
    have ha : a ∉ s := fun h => (lt_irrefl a) (hmin a h)
    obtain ⟨haq, hamod⟩ := hs a (mem_insert_self _ _)
    have hagap := congruent_gap haq hamod
    have hnext : q + d ≡ q [MOD d] := by simp [Nat.ModEq]
    have htail : ∀ p ∈ s, q + d < p ∧ q + d ≡ p [MOD d] := by
      intro p hp
      exact ⟨lt_of_le_of_lt hagap (hmin p hp), hnext.trans (hs p (mem_insert_of_mem hp)).2⟩
    have hrecur := ih (q + d) htail
    have hpow : 0 ≤ factorRatio a ^ d :=
      pow_nonneg (factorRatio_nonneg (by omega)) _
    push_cast at hrecur
    rw [prod_insert ha, card_insert_of_notMem ha]
    push_cast
    calc
      (q : ℚ) ≤ ((q : ℚ) + d) * factorRatio a ^ d := one_factor_bound hd hagap
      _ ≤ (((q : ℚ) + d + (d : ℚ) * (s.card : ℚ)) * (∏ p ∈ s, factorRatio p) ^ d) *
          factorRatio a ^ d := mul_le_mul_of_nonneg_right hrecur hpow
      _ = _ := by rw [mul_pow]; ring

theorem totient_eq_small_mul_tail (a : ℕ) :
    (a.totient : ℚ) = smallTotient a * ∏ p ∈ tailPrimes a, factorRatio p := by
  rw [Nat.totient_eq_mul_prod_factors]
  unfold smallTotient tailPrimes factorRatio
  rw [mul_assoc, prod_filter_mul_prod_filter_not]

theorem totient_le_small (a : ℕ) : (a.totient : ℚ) ≤ smallTotient a := by
  have hnonneg : 0 ≤ smallTotient a := by
    unfold smallTotient
    apply mul_nonneg (by positivity) (prod_nonneg _)
    intro p hp
    exact factorRatio_nonneg
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt.le
  have htail : (∏ p ∈ tailPrimes a, factorRatio p) ≤ 1 := by
    apply prod_le_one
    · intro p hp
      exact factorRatio_nonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt.le
    · intro p hp
      unfold factorRatio
      exact sub_le_self _ (by positivity)
  rw [totient_eq_small_mul_tail]
  exact mul_le_of_le_one_right hnonneg htail

theorem fib_odd_prime_mod_four {m p : ℕ} (hm : m % 2 = 1)
    (hp : p ∈ (Nat.fib m).primeFactors) (hp2 : p ≠ 2) :
    p % 4 = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨hprime⟩
  have hodd := Nat.odd_iff.mp (hprime.odd_of_ne_two hp2)
  have hfib : Nat.fib m = Nat.fib (m / 2 + 1) ^ 2 + Nat.fib (m / 2) ^ 2 := by
    conv_lhs => rw [show m = 2 * (m / 2) + 1 by omega, Nat.fib_two_mul_add_one]
  have hs := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime hfib
    (Nat.fib_coprime_fib_succ (m / 2)).symm
  have hnot := ZMod.exists_sq_eq_neg_one_iff.mp
    (ZMod.isSquare_neg_one_of_dvd (Nat.dvd_of_mem_primeFactors hp) hs)
  omega

theorem fib_tail_spacing (m p : ℕ) (hp : p ∈ tailPrimes (Nat.fib m)) :
    2000001 < p ∧ 2000001 ≡ p [MOD primeSpacing m] := by
  obtain ⟨hmem, hlarge⟩ := mem_filter.mp hp
  have hgt : 2000001 < p := by omega
  have hp2 : p ≠ 2 := by omega
  refine ⟨hgt, ?_⟩
  by_cases hm : m % 2 = 1
  · simpa [primeSpacing, hm, Nat.ModEq] using (fib_odd_prime_mod_four hm hmem hp2).symm
  · have hodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hp2)
    simpa [primeSpacing, hm, Nat.ModEq] using hodd.symm

theorem fib_totient_lower (m : ℕ) :
    let a := Nat.fib m
    let d := primeSpacing m
    (2000001 : ℚ) * smallTotient a ^ d ≤
      (2000001 + (d : ℚ) * ((tailPrimes a).card : ℚ)) * (a.totient : ℚ) ^ d := by
  dsimp only
  have hd : 0 < primeSpacing m := by unfold primeSpacing; split <;> decide
  have h := tail_bound (tailPrimes (Nat.fib m)) 2000001 (primeSpacing m) hd (fib_tail_spacing m)
  rw [totient_eq_small_mul_tail]
  have hs : 0 ≤ smallTotient (Nat.fib m) := by
    apply (Nat.cast_nonneg _ : 0 ≤ (Nat.totient (Nat.fib m) : ℚ)).trans
    exact totient_le_small _
  calc
    _ ≤ ((2000001 : ℚ) + (primeSpacing m : ℚ) * ((tailPrimes (Nat.fib m)).card : ℚ)) *
        (∏ p ∈ tailPrimes (Nat.fib m), factorRatio p) ^ primeSpacing m *
        smallTotient (Nat.fib m) ^ primeSpacing m :=
      mul_le_mul_of_nonneg_right (by simpa using h) (pow_nonneg hs _)
    _ = _ := by rw [mul_pow]; ring

theorem size_compatible_of_eq {u v : ℕ} (heq : (Nat.fib u).totient = (Nat.fib v).totient) :
    sizeCompatible u v := by
  unfold sizeCompatible
  dsimp only
  calc
    _ ≤ (2000001 + (primeSpacing v : ℚ) * ((tailPrimes (Nat.fib v)).card : ℚ)) *
        ((Nat.fib v).totient : ℚ) ^ primeSpacing v := fib_totient_lower v
    _ = (2000001 + (primeSpacing v : ℚ) * ((tailPrimes (Nat.fib v)).card : ℚ)) *
        ((Nat.fib u).totient : ℚ) ^ primeSpacing v := by rw [heq]
    _ ≤ _ := by
      have h := totient_le_small (Nat.fib u)
      gcongr

end Size2000001

/-- The window `3030 < n ≤ 4500` under two-sided `99989`- and `2000001`-size compatibility. -/
def H1 : Prop :=
  let smallTotient99989 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 99989), (1 - (p : ℚ)⁻¹)
  let sizeCompatible99989 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 99989)).card
    (99989 : ℚ) * smallTotient99989 b ^ d ≤ (99989 + (d : ℚ) * t) * smallTotient99989 (Nat.fib u) ^ d
  let smallTotient2000001 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 2000001), (1 - (p : ℚ)⁻¹)
  let sizeCompatible2000001 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 2000001)).card
    (2000001 : ℚ) * smallTotient2000001 b ^ d ≤ (2000001 + (d : ℚ) * t) * smallTotient2000001 (Nat.fib u) ^ d
  ∀ n : ℕ, 3030 < n → n ≤ 4500 →
    sizeCompatible99989 n (n + 1) → sizeCompatible99989 (n + 1) n →
    sizeCompatible2000001 n (n + 1) → sizeCompatible2000001 (n + 1) n →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

/-- The window `4500 < n ≤ 31504` under two-sided `99989`- and `2000001`-size compatibility. -/
def H2 : Prop :=
  let smallTotient99989 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 99989), (1 - (p : ℚ)⁻¹)
  let sizeCompatible99989 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 99989)).card
    (99989 : ℚ) * smallTotient99989 b ^ d ≤ (99989 + (d : ℚ) * t) * smallTotient99989 (Nat.fib u) ^ d
  let smallTotient2000001 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 2000001), (1 - (p : ℚ)⁻¹)
  let sizeCompatible2000001 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 2000001)).card
    (2000001 : ℚ) * smallTotient2000001 b ^ d ≤ (2000001 + (d : ℚ) * t) * smallTotient2000001 (Nat.fib u) ^ d
  ∀ n : ℕ, 4500 < n → n ≤ 31504 →
    sizeCompatible99989 n (n + 1) → sizeCompatible99989 (n + 1) n →
    sizeCompatible2000001 n (n + 1) → sizeCompatible2000001 (n + 1) n →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

/-- The tail `31504 < n` under all two-sided size tests and valuation compatibility. -/
def H3 : Prop :=
  let smallTotient9973 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 9973), (1 - (p : ℚ)⁻¹)
  let sizeCompatible9973 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 9973)).card
    (9973 : ℚ) * smallTotient9973 b ^ d ≤ (9973 + (d : ℚ) * t) * smallTotient9973 (Nat.fib u) ^ d
  let smallTotient99989 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 99989), (1 - (p : ℚ)⁻¹)
  let sizeCompatible99989 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 99989)).card
    (99989 : ℚ) * smallTotient99989 b ^ d ≤ (99989 + (d : ℚ) * t) * smallTotient99989 (Nat.fib u) ^ d
  let smallTotient2000001 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 2000001), (1 - (p : ℚ)⁻¹)
  let sizeCompatible2000001 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 2000001)).card
    (2000001 : ℚ) * smallTotient2000001 b ^ d ≤ (2000001 + (d : ℚ) * t) * smallTotient2000001 (Nat.fib u) ^ d
  let exponent (a p : ℕ) : ℕ :=
    a.factorization p - (if p ∈ a.primeFactors then 1 else 0) +
      ∑ q ∈ a.primeFactors, (q - 1).factorization p
  let valuationCompatible (n m : ℕ) : Prop :=
    ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), exponent (Nat.fib n) p = exponent (Nat.fib m) p
  ∀ n : ℕ, 31504 < n → (Nat.fib (n + 1)).totient < Nat.fib n →
    sizeCompatible9973 n (n + 1) → sizeCompatible9973 (n + 1) n →
    sizeCompatible99989 n (n + 1) → sizeCompatible99989 (n + 1) n →
    sizeCompatible2000001 n (n + 1) → sizeCompatible2000001 (n + 1) n →
    valuationCompatible n (n + 1) →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

theorem main : H1 → H2 → H3 → OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  dsimp only [H1, H2, H3, OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2] at h1 h2 h3 ⊢
  intro n hn hb hs1 hs2 ht1 ht2 hv heq
  have hu1 := Size2000001.size_compatible_of_eq heq
  have hu2 := Size2000001.size_compatible_of_eq heq.symm
  by_cases hle : n ≤ 4500
  · exact h1 n hn hle ht1 ht2 hu1 hu2 heq
  by_cases hle2 : n ≤ 31504
  · exact h2 n (by omega) hle2 ht1 ht2 hu1 hu2 heq
  · exact h3 n (by omega) hb hs1 hs2 ht1 ht2 hu1 hu2 hv heq

end OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
