import OMAReductions.R_oeis_a279756_R1

-- Reduction oeis-a279756.R1.H2.R1 of step oeis-a279756.R1.H2
-- Credit: @GiuCen2004
namespace OMA.R_oeis_a279756_R1_H2_R1

/-- Lower sieve estimate. Keep only integers whose least prime factor
is at least the cube root of the upper endpoint. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 20000 < q →
    4 * q < 5 * Nat.log 2 q *
      ((Finset.Ico q (q^2)).filter fun n =>
        n ≡ 2 [MOD q] ∧ q^2 ≤ n.minFac ^ 3).card

open scoped Classical in
/-- Upper estimate for products of two primes in the same progression.
The factors are ordered to count each product once. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 20000 < q →
    5 * Nat.log 2 q *
      ((Finset.Ico q (q^2)).filter fun n =>
        n ≡ 2 [MOD q] ∧ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧
          r ≤ s ∧ q^2 ≤ r^3 ∧ n = r*s).card ≤ 4 * q

/-- A third prime factor would force n ≥ q². -/
lemma two_factors {n q : ℕ} (hn : 1 < n) (hlt : n < q^2)
    (hrough : q^2 ≤ n.minFac ^ 3) (hc : ¬ n.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ q^2 ≤ r^3 ∧ n = r*s := by
  obtain ⟨s, hs⟩ := Nat.minFac_dvd n
  have hr := Nat.minFac_prime hn.ne'
  have hrs : n.minFac ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ hr.pos
    rw [← hs, ← pow_two]
    exact Nat.minFac_sq_le_self (by omega) hc
  have hs2 := hr.two_le.trans hrs
  refine ⟨n.minFac, s, hr, ?_, hrs, hrough, hs⟩
  by_contra h
  have hdiv : s.minFac ∣ n := (Nat.minFac_dvd s).trans (by exact ⟨n.minFac, hs.trans (Nat.mul_comm _ _)⟩)
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le hdiv
  have hsq : n.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) h)
  have hbad : n.minFac ^ 3 ≤ n := by
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ hsq).trans_eq hs.symm
  exact (not_lt_of_ge (hrough.trans hbad)) hlt

theorem main : H1 → H2 → OMA.R_oeis_a279756_R1.H2 := by
  classical
  intro lower upper q hq hq'
  by_contra h
  apply (not_lt_of_ge (upper q hq hq'))
  refine lt_of_lt_of_le (lower q hq hq') (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro n hn
  obtain ⟨hi, hmod, hr⟩ := Finset.mem_filter.mp hn
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
  have hc : ¬ n.Prime := fun hp => h ⟨n, hp, hl, hmod, hu⟩
  exact Finset.mem_filter.mpr ⟨hi, hmod, two_factors (by omega) hu hr hc⟩

end OMA.R_oeis_a279756_R1_H2_R1
