import OMAStatements.S_oeis_a376084

-- Reduction oeis-a376084.R1 of A376084: Number of cryptarithmically unique primes with n decimal digits.
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a376084_R1

open Filter OMA.S_oeis_a376084

/-- A Chebyshev-type lower bound for the number of primes with `n` decimal digits. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (10 : ℝ) ^ n ≤ (A006879 n : ℝ)

/-- The cryptarithmic input: non-unique primes have density zero among all `n`-digit integers. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => ((A006879 n - a n : ℕ) : ℝ) / (10 : ℝ) ^ n)
    atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a376084.main := by
  rintro ⟨c, hc, hlower⟩ hmissing
  have hsub (n : ℕ) : a n ≤ A006879 n := by
    apply Set.ncard_le_ncard
    · intro p hp
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    · exact (Set.finite_Ico (10 ^ (n - 1)) (10 ^ n)).subset (fun _ hp => hp.2)
  have hpow (n : ℕ) : 0 < (10 : ℝ) ^ n := pow_pos (by norm_num) n
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (A006879 n : ℝ) :=
    hlower.mono fun n hn => (mul_pos hc (hpow n)).trans_le hn
  have hnonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((A006879 n - a n : ℕ) : ℝ) / (A006879 n : ℝ) :=
    hpos.mono fun n hn => div_nonneg (Nat.cast_nonneg _) hn.le
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((A006879 n - a n : ℕ) : ℝ) / (A006879 n : ℝ) ≤
        c⁻¹ * (((A006879 n - a n : ℕ) : ℝ) / (10 : ℝ) ^ n) := by
    filter_upwards [hlower] with n hn
    have hbase : 0 < c * (10 : ℝ) ^ n := mul_pos hc (hpow n)
    calc
      ((A006879 n - a n : ℕ) : ℝ) / (A006879 n : ℝ) ≤
          ((A006879 n - a n : ℕ) : ℝ) / (c * (10 : ℝ) ^ n) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hbase hn
      _ = c⁻¹ * (((A006879 n - a n : ℕ) : ℝ) / (10 : ℝ) ^ n) := by
        field_simp [ne_of_gt hc, ne_of_gt (hpow n)]
        <;> ring
  have hscaled : Tendsto
      (fun n : ℕ => c⁻¹ * (((A006879 n - a n : ℕ) : ℝ) / (10 : ℝ) ^ n))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hmissing)
  have herror : Tendsto
      (fun n : ℕ => ((A006879 n - a n : ℕ) : ℝ) / (A006879 n : ℝ))
      atTop (nhds 0) :=
    squeeze_zero' hnonneg hupper hscaled
  have hone : Tendsto
      (fun n : ℕ => 1 - ((A006879 n - a n : ℕ) : ℝ) / (A006879 n : ℝ))
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.sub herror)
  apply hone.congr'
  filter_upwards [hpos] with n hn
  rw [Nat.cast_sub (hsub n), sub_div, div_self (ne_of_gt hn)]
  ring

end OMA.R_oeis_a376084_R1
