import OMAReductions.R_oeis_a387421_R1_H1_R1

-- Credit: @manolosake
-- uses note #1362210
-- The product argument follows @pankajarm and the prime-power
-- decomposition in @perturbedmuffin's reduction of A387421.

open ArithmeticFunction

private lemma at_most_one (q : ℕ) (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ¬ q ^ 2 ∣ ∏ p ∈ s, f p) :
    (s.filter fun p => q ∣ f p).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨his, hqi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjs, hqj⟩ := Finset.mem_filter.mp hj
  by_contra hij
  have hrest : q ∣ ∏ p ∈ s.erase i, f p :=
    hqj.trans (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨Ne.symm hij, hjs⟩))
  apply h
  rw [pow_two, ← s.mul_prod_erase f his]
  exact mul_dvd_mul hqi hrest

theorem OMA.solution : OMA.R_oeis_a387421_R1_H1_R1.H1 := by
  intro q m hq hmod hcop _ hperf
  have hpos : 0 < q * m ^ 2 := hperf.2
  have hm0 : m ≠ 0 := by
    intro hz
    simp [hz] at hpos
  apply at_most_one q m.primeFactors (fun p => sigma 1 (p ^ (2 * m.factorization p)))
  intro hsq
  have hsquare : q ^ 2 ∣ sigma 1 (m ^ 2) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hm0),
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m (by decide : 2 ≠ 0)]
    simpa only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using hsq
  have hs : sigma 1 (q * m ^ 2) = 2 * (q * m ^ 2) := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hd : q ^ 2 ∣ sigma 1 (q * m ^ 2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right 2)]
    exact dvd_mul_of_dvd_right hsquare _
  rw [hs, pow_two q, mul_left_comm] at hd
  have hqdiv : q ∣ 2 * m ^ 2 := Nat.dvd_of_mul_dvd_mul_left hq.pos hd
  rcases hq.dvd_mul.mp hqdiv with h2 | hm
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2
    have := hq.two_le
    omega
  · exact hq.coprime_iff_not_dvd.mp hcop (hq.dvd_of_dvd_pow hm)
