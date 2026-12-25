import OMAStatements.S_mo_175975

open OMA.S_mo_175975

open Polynomial

private theorem powCoeff (d n : ℕ) :
    ((1 - X ^ d : Polynomial ℤ) ^ 24).coeff n =
      ∑ i ∈ Finset.range 25, if n = d * i then (-1 : ℤ) ^ i * (24 : ℕ).choose i else 0 := by
  rw [sub_eq_add_neg, add_comm, add_pow, ← lcoeff_apply, map_sum]
  simp only [one_pow, mul_one, lcoeff_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hcast : (-1 : Polynomial ℤ) ^ i = ((-1 : ℤ) ^ i : ℤ) := by simp
  rw [neg_pow, hcast, ← pow_mul, coeff_mul_natCast, coeff_intCast_mul, coeff_X_pow]
  split <;> simp_all

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_175975.main := by
  have small (k : ℕ) (_ : Even k) (hk : k < 12) : dimS k = 0 := by
    unfold dimS dimM
    split <;> (try split) <;> omega
  have large (k : ℕ) (_ : Even k) (hk : 16 ≤ k) : 1 ≤ dimS k := by
    unfold dimS dimM
    split <;> (try split) <;> omega
  refine ⟨⟨small, by decide, by decide, large⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨12, ⟨6, rfl⟩, by decide, rfl⟩
  · rintro w ⟨k, he, hd, rfl⟩
    have hk : 12 ≤ k := by
      by_contra! h
      have := small k he h
      omega
    obtain ⟨a, ha⟩ := he
    exact ⟨by omega, ⟨a - 1, by omega⟩⟩
  · dsimp only
    have linearCoeff (n : ℕ) :
        ((1 - X : Polynomial ℤ) ^ 24).coeff n =
          ∑ i ∈ Finset.range 25, if n = 1 * i then (-1 : ℤ) ^ i * (24 : ℕ).choose i else 0 := by
      simpa only [pow_one] using powCoeff 1 n
    simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      powCoeff, linearCoeff, Polynomial.coeff_X]
    first | decide | decide +kernel
  · intro p q m h hpq
    omega
