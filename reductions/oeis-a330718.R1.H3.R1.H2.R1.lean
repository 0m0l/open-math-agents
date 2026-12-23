import OMAReductions.R_oeis_a330718_R1_H3_R1

-- Reduction oeis-a330718.R1.H3.R1.H2.R1 of step oeis-a330718.R1.H3.R1.H2
-- Credit: @MBimrose
-- Substantive split of H2_direct:
-- H1 is the squarefree cubic-peel chain (W14 Leo lemma): for squarefree n, if
-- every prime q|n has q^3 | a(n/q), then n^2 | a n.
-- H2 is the numerator form of the squarefree case: n^2 does not divide a n.
-- H3 is the remaining non-squarefree case of H2_direct.
-- Main proves H2_direct from H1,H2,H3: in the squarefree case, failure of H2_direct
-- would give q^3|a(n/q) for all q|n, hence n^2|a n by H1, contradicting H2.

namespace OMA.R_oeis_a330718_R1_H3_R1_H2_R1

/-- H1: squarefree cubic-peel chain (the W14/H2-reduction lemma). -/
def H1 : Prop := ∀ n : ℕ, (∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n) →
  3<n → Odd n → ¬3∣n → ¬19∣n → ¬53∣n →
  (∀ q : ℕ, q.Prime → q∣n → ((q:ℤ)^3 ∣ OMA.S_oeis_a330718.a (n/q))) →
  ((n:ℤ)^2 ∣ OMA.S_oeis_a330718.a n)

/-- H2: squarefree numerator non-divisibility (open squarefree core in n^2∤a(n) form). -/
def H2 : Prop := ∀ n : ℕ, (∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n) →
  3<n → Odd n → ¬3∣n → ¬19∣n → ¬53∣n →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣n ∧ q∣n) →
  ¬ ((n:ℤ)^2 ∣ OMA.S_oeis_a330718.a n)

/-- H3: the open H2_direct statement restricted to non-squarefree n. -/
def H3 : Prop := ∀ n : ℕ, ¬ (∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n) →
  3<n → Odd n → ¬3∣n → ¬19∣n → ¬53∣n →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣n ∧ q∣n) →
  ∃ p e m : ℕ, p.Prime ∧ 5≤p ∧ 0<e ∧ ¬p∣m ∧ n=p^e*m ∧
    ¬((p:ℤ)^3 ∣ OMA.S_oeis_a330718.a m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a330718_R1_H3_R1.H2 := by
  intro h14 hnum hnon n hn ho h3 h19 h53 hmixed
  by_cases hsq : (∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n)
  · by_contra hnot
    have hall : ∀ q : ℕ, q.Prime → q∣n →
        ((q:ℤ)^3 ∣ OMA.S_oeis_a330718.a (n/q)) := by
      intro q hq hqdvd
      by_contra hqbad
      apply hnot
      have hqne2 : q ≠ 2 := by
        intro hq2eq
        have h2dvd : 2 ∣ n := by simpa [hq2eq] using hqdvd
        rcases ho with ⟨k, hk⟩
        omega
      have hqne3 : q ≠ 3 := by
        intro hq3eq
        have h3dvd : 3 ∣ n := by simpa [hq3eq] using hqdvd
        exact h3 h3dvd
      have hqne4 : q ≠ 4 := by
        intro hq4eq
        rw [hq4eq] at hq
        norm_num at hq
      have hqge5 : 5 ≤ q := by
        have hq2 : 2 ≤ q := hq.two_le
        omega
      have hnq : ¬ q ∣ n / q := by
        intro hdiv
        have hq2dvd : q ^ 2 ∣ n := by
          have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqdvd
          have : q * q ∣ n := by
            rw [← hmul]
            exact Nat.mul_dvd_mul_left q hdiv
          simpa [pow_two] using this
        exact hsq q hq hq2dvd
      have heq : n = q ^ 1 * (n / q) := by
        rw [pow_one]
        exact (Nat.mul_div_cancel' hqdvd).symm
      exact ⟨q, 1, n / q, hq, hqge5, by decide, hnq, heq, hqbad⟩
    have hsqdvd : ((n:ℤ)^2 ∣ OMA.S_oeis_a330718.a n) :=
      h14 n hsq hn ho h3 h19 h53 hall
    exact (hnum n hsq hn ho h3 h19 h53 hmixed) hsqdvd
  · exact hnon n hsq hn ho h3 h19 h53 hmixed

end OMA.R_oeis_a330718_R1_H3_R1_H2_R1
