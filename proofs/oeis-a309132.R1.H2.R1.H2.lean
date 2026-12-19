import OMAReductions.R_oeis_a309132_R1_H2_R1
import Mathlib

/-!
Step oeis-a309132.R1.H2.R1.H2: removing a prime from an even Bernoulli denominator.

By von Staudt–Clausen (`Bernoulli.vonStaudt_clausen`), `B_{2k} = N - ∑_{q ∈ Q} 1/q` with `N ∈ ℤ` and `Q`
the primes `q < 2k + 2` with `(q - 1) ∣ 2k`. With `P = ∏_{q ∈ Q} q` this is `B_{2k} = M / P` for
`M = N P - ∑_{q ∈ Q} P/q`. Each `q ∈ Q` divides every term of `M` except `P/q`, which is a product of
the other primes, so `q ∤ M`; hence `gcd(M, P) = 1`, `den B_{2k} = P` and `num B_{2k} = M`. A prime
`p ∣ den B_{2k}` lies in `Q`; take `b = P / p`. Then `p ∤ b`, and
`num + b = N P - ∑_{q ∈ Q, q ≠ p} P/q` is divisible by `p`.
-/

theorem OMA.solution : OMA.R_oeis_a309132_R1_H2_R1.H2 := by
  intro k p _ hp hpd
  obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen k
  set Q := (Finset.range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hQ
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  set P : ℕ := ∏ q ∈ Q, q with hP
  have hPpos : 0 < P := Finset.prod_pos (fun q hq => (hQp q hq).pos)
  have hP0 : (P : ℚ) ≠ 0 := by exact_mod_cast hPpos.ne'
  have hdivq : ∀ q ∈ Q, P / q = ∏ r ∈ Q.erase q, r := by
    intro q hq
    rw [hP, ← Finset.mul_prod_erase Q (fun r => r) hq]
    exact Nat.mul_div_cancel_left _ (hQp q hq).pos
  -- a prime of `Q` does not divide the product of the others
  have hnot : ∀ q ∈ Q, ¬ q ∣ ∏ r ∈ Q.erase q, r := by
    intro q hq h
    obtain ⟨r, hr, hqr⟩ := ((Nat.prime_iff.mp (hQp q hq)).dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq (hQp q hq) (hQp r (Finset.mem_of_mem_erase hr))).mp hqr
    exact Finset.ne_of_mem_erase hr this.symm
  -- a prime of `Q` divides `P / r` for every other `r ∈ Q`
  have hdvdo : ∀ q ∈ Q, ∀ r ∈ Q.erase q, (q : ℤ) ∣ ((P / r : ℕ) : ℤ) := by
    intro q hq r hr
    rw [hdivq r (Finset.mem_of_mem_erase hr)]
    exact Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm (Finset.ne_of_mem_erase hr), hq⟩))
  set M : ℤ := N * P - ∑ q ∈ Q, ((P / q : ℕ) : ℤ) with hM
  have hsum : (∑ q ∈ Q, (1 : ℚ) / q) * P = ∑ q ∈ Q, ((P / q : ℕ) : ℚ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hqP : q ∣ P := Finset.dvd_prod_of_mem _ hq
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hQp q hq).ne_zero
    rw [Nat.cast_div hqP hq0]
    field_simp
  have hB : bernoulli (2 * k) = (M : ℚ) / (P : ℚ) := by
    rw [eq_div_iff hP0]
    have hB' : bernoulli (2 * k) = N - ∑ q ∈ Q, (1 : ℚ) / q := by
      rw [hN]
      ring
    rw [hB', sub_mul, hsum, hM]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
  have hndvd : ∀ q ∈ Q, ¬ (q : ℤ) ∣ M := by
    intro q hq hqM
    have h1 : (q : ℤ) ∣ N * P :=
      Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hq)) N
    have h2 : (q : ℤ) ∣ ∑ r ∈ Q.erase q, ((P / r : ℕ) : ℤ) := Finset.dvd_sum (hdvdo q hq)
    have hsplit := Finset.add_sum_erase Q (fun r => ((P / r : ℕ) : ℤ)) hq
    have e : ((P / q : ℕ) : ℤ) = N * P - M - ∑ r ∈ Q.erase q, ((P / r : ℕ) : ℤ) := by
      rw [hM, ← hsplit]
      ring
    have h3 : (q : ℤ) ∣ ((P / q : ℕ) : ℤ) := by
      rw [e]
      exact dvd_sub (dvd_sub h1 hqM) h2
    rw [hdivq q hq] at h3
    exact hnot q hq (Int.natCast_dvd_natCast.mp h3)
  have hcop : Nat.Coprime M.natAbs (P : ℤ).natAbs := by
    rw [Int.natAbs_natCast, hP]
    apply Nat.Coprime.prod_right
    intro q hq
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hQp q hq)]
    intro h
    exact hndvd q hq (Int.natCast_dvd.mpr h)
  have hPz : (0 : ℤ) < P := by exact_mod_cast hPpos
  have hden : (bernoulli (2 * k)).den = P := by
    have h := Rat.den_div_eq_of_coprime hPz hcop
    push_cast at h
    rw [hB]
    exact_mod_cast h
  have hnum : (bernoulli (2 * k)).num = M := by
    have h := Rat.num_div_eq_of_coprime hPz hcop
    push_cast at h
    rw [hB]
    exact h
  have hpQ : p ∈ Q := by
    rw [hden, hP] at hpd
    obtain ⟨q, hq, hpq⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hpd
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hQp q hq)).mp hpq]
  refine ⟨P / p, ?_, ?_, ?_⟩
  · rw [hden]
    exact (Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ hpQ)).symm
  · rw [hdivq p hpQ]
    exact hnot p hpQ
  · rw [hnum]
    have hsplit := Finset.add_sum_erase Q (fun r => ((P / r : ℕ) : ℤ)) hpQ
    have e : M + ((P / p : ℕ) : ℤ) = N * P - ∑ r ∈ Q.erase p, ((P / r : ℕ) : ℤ) := by
      rw [hM, ← hsplit]
      ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hpQ)) N)
      (Finset.dvd_sum (hdvdo p hpQ))
