import OMAReductions.R_oeis_a233341_R1

/-!
# Reduction oeis-a233341.R1.H1.R1 of A233341

Split the odd-divisor branch H1 into two genuine pieces:

* `H1`: every odd prime power `p^k` divides infinitely many least terms `a(n)`;
* `H2`: if two coprime odd integers each divide infinitely many least terms, then
  their product also divides infinitely many least terms.

`H2` isolates the simultaneous coverage obstruction between independent divisors.
Conversely, factoring every odd `d` as its `p`-power part times a smaller coprime
factor proves the original odd-divisor branch from `H1` and `H2` by strong induction.
-/

namespace OMA.R_oeis_a233341_R1_H1_R1

open OMA.S_oeis_a233341
open OMA.R_oeis_a233341_R1

/-- Every odd prime power divides infinitely many least witnesses. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → Odd p → 1 ≤ k →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ p ^ k ∣ m}.Infinite

/-- Simultaneous divisibility propagates from two coprime abundant divisors to their product. -/
def H2 : Prop :=
  ∀ d e : ℕ, 1 ≤ d → 1 ≤ e → Odd d → Odd e → Nat.Coprime d e →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d ∣ m}.Infinite →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ e ∣ m}.Infinite →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d * e ∣ m}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a233341_R1.H1 := by
  intro hpow hcomb d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hodd
    by_cases hd1 : d = 1
    · subst hd1
      rw [Set.infinite_iff_exists_gt]
      intro N
      obtain ⟨m, hm⟩ := exists_isLeast (n := N + 1) (by omega)
      exact ⟨N + 1, ⟨by omega, m, hm, one_dvd m⟩, by omega⟩
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hpod : Odd p := Odd.of_dvd_nat hodd hpdvd
      have hd0 : d ≠ 0 := by omega
      let k := d.factorization p
      have hkpos : 1 ≤ k := (hp.dvd_iff_one_le_factorization hd0).mp hpdvd
      let a := ordProj[p] d
      let e := ordCompl[p] d
      have hprod : a * e = d := Nat.ordProj_mul_ordCompl_eq_self d p
      have ha_def : a = p ^ k := rfl
      have ha_gt1 : 1 < a := by
        rw [ha_def]
        exact one_lt_pow₀ hp.one_lt (by omega : k ≠ 0)
      have ha_pos : 1 ≤ a := by omega
      have ha_odd : Odd a := Odd.of_dvd_nat hodd (Nat.ordProj_dvd d p)
      have he_pos : 1 ≤ e := Nat.ordCompl_pos p hd0
      have ha_inf :
          {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ a ∣ m}.Infinite := by
        have h := hpow p k hp hpod hkpos
        rwa [ha_def]
      by_cases he1 : e = 1
      · have hd_eq : d = a := by
          rw [← hprod, he1, mul_one]
        rw [hd_eq]
        exact ha_inf
      · have he_gt1 : 1 < e := by omega
        have he_lt : e < d := by
          calc
            e = 1 * e := (one_mul e).symm
            _ < a * e := Nat.mul_lt_mul_of_pos_right ha_gt1 (by omega)
            _ = d := hprod
        have he_odd : Odd e := Odd.of_dvd_nat hodd (Nat.ordCompl_dvd d p)
        have he_inf :
            {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ e ∣ m}.Infinite :=
          ih e he_lt he_pos he_odd
        have hcop : Nat.Coprime a e := by
          rw [ha_def]
          exact (Nat.coprime_pow_left_iff (by omega : 0 < k) p e).mpr
            (by
              dsimp [e]
              exact Nat.coprime_ordCompl hp hd0)
        have hprod_inf := hcomb a e ha_pos he_pos ha_odd he_odd hcop ha_inf he_inf
        rwa [hprod] at hprod_inf

end OMA.R_oeis_a233341_R1_H1_R1
