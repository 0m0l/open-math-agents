import OMAReductions.R_oeis_a376338_R1_H2_R1_H1_R1
import Mathlib

-- Step: hypothesis H1 of the reduction. Let p be a prime with p % 4 = 3 and p^2 a term.
-- Then p^2 + 1 = 2m with m odd, phi(p^2) = p(p - 1) and phi(p^2 + 1) = phi(m), so the term
-- condition reads p(p - 1) = 2 phi(m) + 2. If m is prime, phi(m) = m - 1 gives
-- p(p - 1) = p^2 + 1, impossible. Otherwise let q = minFac m and m = q n. By induction on n,
-- phi(q n) <= (q - 1) n, so 2 phi(m) <= 2m - 2n and hence 2n <= p + 3. Also q^2 <= m gives
-- q <= n and n^2 >= m, so 2(p^2 + 1) = 4m <= (p + 3)^2, i.e. p <= 7. With p % 4 = 3 this
-- leaves p = 3 (then m = 5 is prime, excluded) and p = 7, where p^2 = 49.

theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a376338_R1_H2_R1_H1_R1.H1
  intro p hp hp4 ht
  have tb : ∀ q : ℕ, q.Prime → ∀ n : ℕ, Nat.totient (q * n) ≤ (q - 1) * n := by
    intro q hq n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hd : q ∣ n
      · obtain ⟨n', rfl⟩ := hd
        rcases Nat.eq_zero_or_pos n' with h0 | hpos
        · subst h0
          simp
        · have hq2 := hq.two_le
          have hlt : n' < q * n' := by nlinarith
          have h' := ih n' hlt
          rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q n')]
          calc q * Nat.totient (q * n') ≤ q * ((q - 1) * n') := Nat.mul_le_mul (le_refl _) h'
            _ = (q - 1) * (q * n') := by ring
      · rw [Nat.totient_mul_of_prime_of_not_dvd hq hd]
        exact Nat.mul_le_mul (le_refl _) (Nat.totient_le n)
  obtain ⟨_, heq⟩ := ht
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hsq4 : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, hp4]
    all_goals norm_num
  have hp9 : 9 ≤ p ^ 2 := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m, p ^ 2 + 1 = 2 * m := ⟨(p ^ 2 + 1) / 2, by omega⟩
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h1 : Nat.totient (p ^ 2) = p * (p - 1) := by
    rw [Nat.totient_prime_pow (n := 2) hp (by norm_num)]
    all_goals simp
  have e1 : p * (p - 1) + p = p ^ 2 := by
    have hp1 : p - 1 + 1 = p := by omega
    calc p * (p - 1) + p = p * (p - 1 + 1) := by ring
      _ = p ^ 2 := by rw [hp1, sq]
  rw [h1, hm, Nat.totient_two_mul_of_odd hmodd] at heq
  generalize hA : p * (p - 1) = A at heq e1
  have hq' : (A : ℚ) = 2 * (Nat.totient m : ℚ) + 2 := by linarith
  have key : A = 2 * Nat.totient m + 2 := by exact_mod_cast hq'
  by_cases hmp : m.Prime
  · have := Nat.totient_prime hmp
    omega
  · have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    obtain ⟨n, hn⟩ := Nat.minFac_dvd m
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hmp
    have hphi : Nat.totient m ≤ (m.minFac - 1) * n := by
      have := tb m.minFac hq n
      rw [← hn] at this
      exact this
    have e2 : (m.minFac - 1) * n + n = m.minFac * n := by
      have hq1 := hq.two_le
      have hq1' : m.minFac - 1 + 1 = m.minFac := by omega
      calc (m.minFac - 1) * n + n = (m.minFac - 1 + 1) * n := by ring
        _ = m.minFac * n := by rw [hq1']
    have h2n : 2 * n ≤ p + 3 := by omega
    have hqn : m.minFac ≤ n := by
      have h' : m.minFac * m.minFac ≤ m.minFac * n := by
        rw [← hn, ← sq]
        exact hsq
      exact Nat.le_of_mul_le_mul_left h' hq.pos
    have hnn : m ≤ n * n := by
      calc m = m.minFac * n := hn
        _ ≤ n * n := Nat.mul_le_mul hqn (le_refl n)
    have h4 := Nat.mul_le_mul h2n h2n
    have hp7 : p ≤ 7 := by nlinarith
    have hcase : p = 3 ∨ p = 7 := by omega
    rcases hcase with h3 | h7
    · subst h3
      have hm5 : m = 5 := by
        norm_num at hm
        omega
      exfalso
      apply hmp
      rw [hm5]
      norm_num
    · subst h7
      norm_num
