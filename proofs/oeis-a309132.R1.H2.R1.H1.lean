import OMAReductions.R_oeis_a309132_R1_H2_R1
import Mathlib

/-!
Step oeis-a309132.R1.H2.R1.H1: the prime support of `den(B_{2k})`.

By von Staudt–Clausen (`Bernoulli.vonStaudt_clausen` in Mathlib), `B_{2k} = N - ∑_{q ∈ Q} 1/q` for an
integer `N`, where `Q` is the set of primes `q < 2k + 2` with `(q - 1) ∣ 2k`. With `P = ∏_{q ∈ Q} q`,
`B_{2k} · P` is an integer, so `den(B_{2k}) ∣ P`. A prime `p ∣ den(B_{2k})` therefore divides some
prime `q ∈ Q`, so `p = q` and `(p - 1) ∣ 2k`.
-/

theorem OMA.solution : OMA.R_oeis_a309132_R1_H2_R1.H1 := by
  intro k p _ hp hpd
  obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen k
  set Q := (Finset.range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hQ
  set P : ℕ := ∏ q ∈ Q, q with hP
  have hPpos : 0 < P := Finset.prod_pos (fun q hq => (Finset.mem_filter.mp hq).2.1.pos)
  have hsum : (∑ q ∈ Q, (1 : ℚ) / q) * P = ∑ q ∈ Q, ((P / q : ℕ) : ℚ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hqP : q ∣ P := Finset.dvd_prod_of_mem _ hq
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.ne_zero
    rw [Nat.cast_div hqP hq0]
    field_simp
  have hB : bernoulli (2 * k) = N - ∑ q ∈ Q, (1 : ℚ) / q := by
    rw [hN]
    ring
  have hint : bernoulli (2 * k) * (P : ℚ) = ((N * P - ∑ q ∈ Q, ((P / q : ℕ) : ℤ) : ℤ) : ℚ) := by
    rw [hB, sub_mul, hsum]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
  have hP0 : (P : ℚ) ≠ 0 := by exact_mod_cast hPpos.ne'
  have hden : (bernoulli (2 * k)).den ∣ P := by
    have h1 : bernoulli (2 * k) =
        Rat.divInt (N * P - ∑ q ∈ Q, ((P / q : ℕ) : ℤ)) (P : ℤ) := by
      rw [Rat.divInt_eq_div, ← hint]
      push_cast
      field_simp
    have h2 := Rat.den_dvd (N * P - ∑ q ∈ Q, ((P / q : ℕ) : ℤ)) (P : ℤ)
    rw [← h1] at h2
    exact_mod_cast h2
  have hpP : p ∣ P := hpd.trans hden
  obtain ⟨q, hq, hpq⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hpP
  have hq' := (Finset.mem_filter.mp hq).2
  rw [(Nat.prime_dvd_prime_iff_eq hp hq'.1).mp hpq]
  exact hq'.2
