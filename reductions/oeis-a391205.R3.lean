import OMAStatements.S_oeis_a391205

namespace OMA.R_oeis_a391205_R3

open OMA.S_oeis_a391205

/- The normalization by powers of ten follows the earlier reductions. -/
private theorem shift_digits (j m : ℕ) (hm : 0 < m) :
    7 ∈ Nat.digits 10 (10 ^ j * m) ↔ 7 ∈ Nat.digits 10 m := by
  rw [Nat.digits_base_pow_mul (by decide) hm]
  simp [List.mem_append, List.mem_replicate]

private theorem shifted_power (j m k : ℕ) (hm : 0 < m) :
    7 ∈ Nat.digits 10 ((10 ^ j * m) ^ k) ↔ 7 ∈ Nat.digits 10 (m ^ k) := by
  rw [mul_pow, ← pow_mul, shift_digits _ _ (pow_pos hm _)]

private theorem one_value (j : ℕ) : a (10 ^ j) = -1 := by
  unfold a
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    rw [← mul_one (10 ^ j), shifted_power _ _ _ Nat.zero_lt_one, one_pow] at hk
    exact ((by decide : 7 ∉ Nat.digits 10 1) hk).elim
  · rfl

private theorem two_value (j : ℕ) : a (2 * 10 ^ j) = 15 := by
  have hit {k : ℕ} : 7 ∈ Nat.digits 10 ((2 * 10 ^ j) ^ k) ↔ 7 ∈ Nat.digits 10 (2 ^ k) := by
    rw [mul_comm 2, shifted_power _ _ _ (by decide)]
  have at15 : 7 ∈ Nat.digits 10 ((2 * 10 ^ j) ^ 15) := hit.mpr (by decide)
  have before (k : ℕ) (hk : k < 15) : 7 ∉ Nat.digits 10 (2 ^ k) := by
    interval_cases k <;> decide
  unfold a
  split_ifs with exists_hit
  · have upper := Nat.find_min' exists_hit at15
    have lower : 15 ≤ Nat.find exists_hit := by
      by_contra! h
      exact before _ h (hit.mp (Nat.find_spec exists_hit))
    have eq : Nat.find exists_hit = 15 := by omega
    rw [eq]
    rfl
  · exact (exists_hit ⟨15, at15⟩).elim

private theorem hit_bounds {n k : ℕ} (hit : 7 ∈ Nat.digits 10 (n ^ k)) :
    0 ≤ a n ∧ a n ≤ k := by
  unfold a
  split_ifs with exists_hit
  · exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.find_min' exists_hit hit)⟩
  · exact (exists_hit ⟨k, hit⟩).elim

/-- Every normalized base from 3 through (10^8-1) has a digit 7
in a power of exponent at most fourteen. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → m < 10 ^ 8 → m % 10 ≠ 0 →
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

/-- The remaining normalized bases. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 ^ 8 ≤ m → m % 10 ≠ 0 →
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391205.main := by
  intro finite large n hn
  obtain ⟨j, m, hm, rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) 10 (by decide)
  have hpos : 0 < m := by
    by_contra! h
    have eq : m = 0 := by omega
    exact hm (by rw [eq]; exact dvd_zero _)
  have nonzero : m % 10 ≠ 0 := fun h => hm (Nat.dvd_of_mod_eq_zero h)
  by_cases one : m = 1
  · subst m
    simp only [mul_one]
    have hv := one_value j
    refine ⟨by omega, ⟨fun _ => ⟨j, rfl⟩, fun _ => hv⟩, ⟨by omega, ?_⟩⟩
    rintro ⟨i, eq⟩
    have := (congrArg a eq).trans (two_value i)
    omega
  by_cases two : m = 2
  · subst m
    have hv : a (10 ^ j * 2) = 15 := by rw [mul_comm]; exact two_value j
    refine ⟨by omega, ⟨by omega, ?_⟩, ⟨fun _ => ⟨j, mul_comm _ _⟩, fun _ => hv⟩⟩
    rintro ⟨i, eq⟩
    have := (congrArg a eq).trans (one_value i)
    omega
  have basic : ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k) := by
    by_cases h : m < 10 ^ 8
    · exact finite m (by omega) h nonzero
    · exact large m (by omega) nonzero
  obtain ⟨k, hk, hit⟩ := basic
  have ⟨lb, ub⟩ := hit_bounds ((shifted_power j m k hpos).mpr hit)
  refine ⟨by omega, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  · rintro ⟨i, eq⟩
    have := (congrArg a eq).trans (one_value i)
    omega
  · rintro ⟨i, eq⟩
    have := (congrArg a eq).trans (two_value i)
    omega

end OMA.R_oeis_a391205_R3
