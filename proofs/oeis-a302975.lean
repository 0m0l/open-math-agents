import OMAStatements.S_oeis_a302975
import Mathlib

/- OEIS A302975, Jaroslav Krizek (2018). Statement and first proof by
   @Sai-yr (#6817, #6987), shorter proof by @AlfredMelson (#146091).
   This proof by @green87945 keeps the rational denominator calculation
   but replaces the divisor-count estimates by pairing and Legendre's formula. -/

open OMA.S_oeis_a302975

/-- Any square of a divisor of n! works, provided n is even or D is odd. -/
theorem OMA.factorialDen (n m D : ℕ) (hn : 0 < n) (hD : D ∣ n.factorial)
    (par : Even n ∨ ¬ 2 ∣ D) :
    ∃ k : ℕ, ((m : ℚ) ^ n / (D : ℚ) ^ 2).den = k ^ 2 := by
  by_cases hm : m = 0
  · exact ⟨1, by simp [hm, hn.ne']⟩
  have hd : D ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero n) hD
  let r := (m : ℚ) ^ n / (D : ℚ) ^ 2
  have hr : r.den = D ^ 2 / (D ^ 2).gcd (m ^ n) := by
    unfold r
    rw [← Nat.cast_pow, ← Nat.cast_pow, Rat.natCast_div_eq_divInt, Rat.divInt_ofNat, Rat.den_mkRat]
    simp [hd]
  have he (p : ℕ) (hp : p.Prime) : Even (r.den.factorization p) := by
    rw [hr, Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd (pow_ne_zero _ hd) (pow_ne_zero _ hm)]
    simp only [Nat.factorization_pow, Finsupp.tsub_apply, Finsupp.inf_apply,
      Finsupp.smul_apply, smul_eq_mul, Nat.even_iff]
    rcases par with h | h
    · have := Nat.even_iff.mp (h.mul_right (m.factorization p))
      omega
    by_cases h2 : p = 2
    · subst p
      simp [Nat.factorization_eq_zero_of_not_dvd h]
    by_cases hz : m.factorization p = 0
    · simp [hz]
    -- For an odd prime p dividing m, all copies of p in D² cancel:
    -- 2 vₚ(D) ≤ (p - 1) vₚ(n!) ≤ n ≤ n vₚ(m).
    have a := (Nat.factorization_le_iff_dvd hd (Nat.factorial_ne_zero n)).mpr hD p
    have b : 2 ≤ p - 1 := by have := hp.two_le; omega
    have c := Nat.mul_le_mul b a
    rw [Nat.sub_one_mul_factorization_factorial hp] at c
    have := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hz)
    omega
  change ∃ k : ℕ, r.den = k ^ 2
  rw [Nat.prod_primeFactors_pow_factorization (Rat.den_ne_zero r)]
  exact (Finset.isSquare_prod _ fun p h =>
    (he p (Nat.prime_of_mem_primeFactors h)).isSquare_pow p).exists_sq

/-- Pair each divisor d with n/d. The resulting square works for every m. -/
theorem OMA.divisorDen (n m : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, ((m : ℚ) ^ n / (n : ℚ) ^ tau n).den = k ^ 2 := by
  let D := ∏ d ∈ n.divisors, d
  have pair : D ^ 2 = n ^ tau n := by
    rw [pow_two]
    unfold D
    nth_rw 2 [← Nat.prod_div_divisors n (fun d => d)]
    rw [← Finset.prod_mul_distrib, tau, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun d h => Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h)
  have hD : D ∣ n.factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    apply Finset.prod_dvd_prod_of_subset
    intro d h
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors h,
      Nat.lt_succ_of_le (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors h))⟩
  have par : Even n ∨ ¬ 2 ∣ D := by
    by_cases h : 2 ∣ D
    · left
      apply even_iff_two_dvd.mpr
      exact Nat.prime_two.dvd_of_dvd_pow (pair ▸ dvd_pow h (by decide : 2 ≠ 0))
    · exact Or.inr h
  rw [← Nat.cast_pow (α := ℚ) n, ← pair, Nat.cast_pow]
  exact OMA.factorialDen n m D hn hD par

theorem OMA.solution : type_of% @OMA.S_oeis_a302975.main :=
  fun n hn => OMA.divisorDen n (tau n) hn
