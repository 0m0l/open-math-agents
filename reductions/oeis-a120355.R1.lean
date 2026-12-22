import OMAStatements.S_oeis_a120355

-- Reduction oeis-a120355.R1 of A120355
-- Credit: @TheBeems
-- LTS desk notes #666276 (@i-kacba) and #2482734 (@wzwzwz9394)
-- identify factorial divisibility and exceptional prime multiplicities.

namespace OMA.R_oeis_a120355_R1

open Nat
open OMA.S_oeis_a120355 (a eCF gpf)

-- The reduced denominator characterizes all possible positive denominators.
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → ∃ d : ℕ, 0 < d ∧ eCF.dens n = (d : ℝ) ∧
    ∀ t : ℕ, 0 < t →
      ((∃ m : ℤ, eCF.convs n = (m : ℝ) / (t : ℝ)) ↔ d ∣ t)

-- Only test exponents not already covered by the first term of Legendre's sum.
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → ∀ d : ℕ, 0 < d → eCF.dens n = (d : ℝ) →
    ∀ p : ℕ, p.Prime → p ∣ d → gpf d / p < d.factorization p →
      (p - 1) * d.factorization p + (p.digits (gpf d)).sum ≤ gpf d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120355.main := by
  intro h1 h2 n hn
  unfold H1 at h1
  unfold H2 at h2
  obtain ⟨d, hd, hdens, hdenom⟩ := h1 n hn
  refine ⟨d, hdens, ?_⟩
  let P := gpf d
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hPpos : 0 < P :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (d.primeFactors.sup id))
  have hdiv : d ∣ P.factorial := by
    refine (Nat.factorization_prime_le_iff_dvd hd0 (Nat.factorial_ne_zero P)).mp ?_
    intro p hp
    by_cases hpd : p ∣ d
    · by_cases hlow : d.factorization p ≤ P / p
      · have hfloor : p * (P / p) ≤ P := by
          rw [Nat.mul_comm]
          exact Nat.div_mul_le_self P p
        have hmono :
            (p * (P / p)).factorial.factorization ≤ P.factorial.factorization :=
          (Nat.factorization_le_iff_dvd
            (Nat.factorial_ne_zero (p * (P / p)))
            (Nat.factorial_ne_zero P)).mpr (Nat.factorial_dvd_factorial hfloor)
        have hfirst : d.factorization p ≤ (p * (P / p)).factorial.factorization p := by
          rw [Nat.factorization_factorial_mul (n := P / p) hp]
          exact hlow.trans (Nat.le_add_left _ _)
        exact hfirst.trans (hmono p)
      · have hdigits :
            (p - 1) * d.factorization p + (p.digits P).sum ≤ P :=
          h2 n hn d hd hdens p hp hpd (lt_of_not_ge hlow)
        have hleg := Nat.sub_one_mul_factorization_factorial (n := P) hp
        have hpositive : 0 < p - 1 := by
          have hp2 := hp.two_le
          omega
        refine Nat.le_of_mul_le_mul_left ?_ hpositive
        omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact Nat.zero_le _
  let S : Set ℕ := {k : ℕ | 0 < k ∧
    ∃ m : ℤ, eCF.convs n = (m : ℝ) / (k.factorial : ℝ)}
  have hPS : P ∈ S :=
    ⟨hPpos, (hdenom P.factorial (Nat.factorial_pos P)).mpr hdiv⟩
  have hmin : ∀ k ∈ S, P ≤ k := by
    intro k hk
    change 0 < k ∧ (∃ m : ℤ, eCF.convs n = (m : ℝ) / (k.factorial : ℝ)) at hk
    have hdk : d ∣ k.factorial :=
      (hdenom k.factorial (Nat.factorial_pos k)).mp hk.2
    change max 1 (d.primeFactors.sup id) ≤ k
    refine max_le (Nat.succ_le_of_lt hk.1) (Finset.sup_le ?_)
    intro p hp
    exact (Nat.Prime.dvd_factorial (Nat.prime_of_mem_primeFactors hp)).mp
      ((Nat.dvd_of_mem_primeFactors hp).trans hdk)
  change sInf S = P
  exact le_antisymm (Nat.sInf_le hPS) (hmin _ (Nat.sInf_mem ⟨P, hPS⟩))

end OMA.R_oeis_a120355_R1
