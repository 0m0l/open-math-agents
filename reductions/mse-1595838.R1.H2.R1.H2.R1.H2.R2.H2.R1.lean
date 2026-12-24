import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Offsets `2 ≤ k < n` of Fibonacci totients, `φ(F n) ≠ φ(F (n + k))` for `8 < n`.
Split at `n + k = 300` and `n + k = 396`: `H1` and `H2` are finite windows (all
factorizations of `F 9` through `F 396` are known and the totients there are pairwise
distinct). `H3` is the tail `396 < n + k`, which also keeps the prime-factor condition of
the parent and three necessary conditions of an equality proved here: `φ(F (n + k)) < F n`,
a size bound from the small prime factors, and equal exponents of `2, 3, 5, 7` in both
totients.
-/

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H2_R1

namespace Size

open Finset

private def factorRatio (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

private def tailPrimes (a : ℕ) : Finset ℕ := a.primeFactors.filter (fun p => ¬ p ≤ 29)

private def smallTotient (a : ℕ) : ℚ :=
  (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 29), factorRatio p

private def primeSpacing (m : ℕ) : ℕ := if m % 2 = 1 then 4 else 2

private def sizeCompatible (n m : ℕ) : Prop :=
  let d := primeSpacing m
  let b := Nat.fib m
  (29 : ℚ) * smallTotient b ^ d ≤
    (29 + (d : ℚ) * ((tailPrimes b).card : ℚ)) * smallTotient (Nat.fib n) ^ d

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
    29 < p ∧ 29 ≡ p [MOD primeSpacing m] := by
  obtain ⟨hmem, hlarge⟩ := mem_filter.mp hp
  have hgt : 29 < p := by omega
  have hp2 : p ≠ 2 := by omega
  refine ⟨hgt, ?_⟩
  by_cases hm : m % 2 = 1
  · simpa [primeSpacing, hm, Nat.ModEq] using (fib_odd_prime_mod_four hm hmem hp2).symm
  · have hodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hp2)
    simpa [primeSpacing, hm, Nat.ModEq] using hodd.symm

theorem fib_totient_lower (m : ℕ) :
    let a := Nat.fib m
    let d := primeSpacing m
    (29 : ℚ) * smallTotient a ^ d ≤
      (29 + (d : ℚ) * ((tailPrimes a).card : ℚ)) * (a.totient : ℚ) ^ d := by
  dsimp only
  have hd : 0 < primeSpacing m := by unfold primeSpacing; split <;> decide
  have h := tail_bound (tailPrimes (Nat.fib m)) 29 (primeSpacing m) hd (fib_tail_spacing m)
  rw [totient_eq_small_mul_tail]
  have hs : 0 ≤ smallTotient (Nat.fib m) := by
    apply (Nat.cast_nonneg _ : 0 ≤ (Nat.totient (Nat.fib m) : ℚ)).trans
    exact totient_le_small _
  calc
    _ ≤ ((29 : ℚ) + (primeSpacing m : ℚ) * ((tailPrimes (Nat.fib m)).card : ℚ)) *
        (∏ p ∈ tailPrimes (Nat.fib m), factorRatio p) ^ primeSpacing m *
        smallTotient (Nat.fib m) ^ primeSpacing m :=
      mul_le_mul_of_nonneg_right (by simpa using h) (pow_nonneg hs _)
    _ = _ := by rw [mul_pow]; ring

theorem size_compatible_of_eq {n m : ℕ} (heq : (Nat.fib n).totient = (Nat.fib m).totient) :
    sizeCompatible n m := by
  unfold sizeCompatible
  dsimp only
  calc
    _ ≤ (29 + (primeSpacing m : ℚ) * ((tailPrimes (Nat.fib m)).card : ℚ)) *
        ((Nat.fib m).totient : ℚ) ^ primeSpacing m := fib_totient_lower m
    _ = (29 + (primeSpacing m : ℚ) * ((tailPrimes (Nat.fib m)).card : ℚ)) *
        ((Nat.fib n).totient : ℚ) ^ primeSpacing m := by rw [heq]
    _ ≤ _ := by
      have h := totient_le_small (Nat.fib n)
      gcongr


end Size

namespace Val

open Finset

private def totientPrimeExponent (a p : ℕ) : ℕ :=
  a.factorization p - (if p ∈ a.primeFactors then 1 else 0) +
    ∑ q ∈ a.primeFactors, (q - 1).factorization p

private def valuationCompatible (n m : ℕ) : Prop :=
  ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ),
    totientPrimeExponent (Nat.fib n) p = totientPrimeExponent (Nat.fib m) p

theorem factorization_radical (a p : ℕ) :
    (∏ q ∈ a.primeFactors, q).factorization p =
      (if p ∈ a.primeFactors then 1 else 0) := by
  rw [Nat.factorization_prod_apply (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  have h (q : ℕ) (hq : q ∈ a.primeFactors) :
      q.factorization p = if q = p then 1 else 0 := by
    rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]
  rw [sum_congr rfl h, sum_ite_eq']

theorem totient_prime_factorization {a p : ℕ} (ha : 0 < a) :
    a.totient.factorization p = totientPrimeExponent a p := by
  rw [totientPrimeExponent, Nat.totient_eq_div_primeFactors_mul,
    Nat.factorization_mul, Nat.factorization_div (Nat.prod_primeFactors_dvd _),
    Finsupp.add_apply, Finsupp.tsub_apply, factorization_radical,
    Nat.factorization_prod_apply]
  · intro q hq
    exact (Nat.sub_pos_iff_lt.mpr (Nat.prime_of_mem_primeFactors hq).one_lt).ne'
  · exact (Nat.div_pos (Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd _))
      (prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)).ne'
  · exact (prod_pos fun q hq =>
      Nat.sub_pos_iff_lt.mpr (Nat.prime_of_mem_primeFactors hq).one_lt).ne'

theorem valuation_compatible_of_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (heq : (Nat.fib n).totient = (Nat.fib m).totient) :
    valuationCompatible n m := by
  intro p _
  rw [← totient_prime_factorization (Nat.fib_pos.mpr hn),
    ← totient_prime_factorization (Nat.fib_pos.mpr hm), heq]

end Val


/-- The window `n + k ≤ 300`. -/
def H1 : Prop := ∀ n k : ℕ, 8 < n → 2 ≤ k → k < n → n + k ≤ 300 →
  (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

/-- The window `300 < n + k ≤ 396`. -/
def H2 : Prop := ∀ n k : ℕ, 8 < n → 2 ≤ k → k < n → 300 < n + k → n + k ≤ 396 →
  (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

/-- The tail `396 < n + k`, with the necessary conditions of an equality. -/
def H3 : Prop :=
  let smallTotient (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 29), (1 - (p : ℚ)⁻¹)
  let sizeCompatible (n m : ℕ) : Prop :=
    let d : ℕ := if m % 2 = 1 then 4 else 2
    let b := Nat.fib m
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 29)).card
    (29 : ℚ) * smallTotient b ^ d ≤ (29 + (d : ℚ) * t) * smallTotient (Nat.fib n) ^ d
  let exponent (a p : ℕ) : ℕ :=
    a.factorization p - (if p ∈ a.primeFactors then 1 else 0) +
      ∑ q ∈ a.primeFactors, (q - 1).factorization p
  let valuationCompatible (n m : ℕ) : Prop :=
    ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), exponent (Nat.fib n) p = exponent (Nat.fib m) p
  ∀ n k : ℕ, 8 < n → 2 ≤ k → k < n → 396 < n + k →
    2 ^ (k / 2) < (Nat.fib (n + k)).primeFactors.card + 1 →
    (Nat.fib (n + k)).totient < Nat.fib n →
    sizeCompatible n (n + k) → valuationCompatible n (n + k) →
    (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

theorem main : H1 → H2 → H3 → OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3
  dsimp only [H3] at h3
  intro n k hn hk hkn hgap
  by_cases hA : n + k ≤ 300
  · exact h1 n k hn hk hkn hA
  by_cases hB : n + k ≤ 396
  · exact h2 n k hn hk hkn (by omega) hB
  by_cases hb : (Nat.fib (n + k)).totient < Nat.fib n
  · intro heq
    have hs := Size.size_compatible_of_eq heq
    have hv := Val.valuation_compatible_of_eq (by omega) (by omega) heq
    exact h3 n k hn hk hkn (by omega) hgap hb hs hv heq
  have hlarge : 1 < Nat.fib n :=
    (by decide : 1 < Nat.fib 3).trans_le (Nat.fib_mono (by omega))
  have hlt := Nat.totient_lt _ hlarge
  omega

end OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H2_R1
