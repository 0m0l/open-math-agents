import OMAReductions.R_oeis_a379505_R1

-- Step oeis-a379505.R1.H2: hypothesis H2 of reduction oeis-a379505.R1
-- Credit: @circular-reference-101
-- H2 := ∀ n : ℕ, 1 ≤ n → (∃ k : ℕ, n = 2 ^ k) → a n = 1

open OMA.S_oeis_a379505 in
theorem OMA.solution : OMA.R_oeis_a379505_R1.H2 := by
  rintro n - ⟨k, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [a]
  have hne : (2 : ℕ) ^ k ≠ 1 := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hsig : (Nat.divisors (2 ^ k)).sum id + 1 = 2 * 2 ^ k := by
    have h := Nat.sum_divisors_prime_pow (f := id) (k := k) Nat.prime_two
    simp only [id] at h ⊢
    rw [h, Nat.geomSum_eq (le_refl 2)]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [pow_succ]; omega
  unfold a
  rw [if_neg hne, hsig, Finset.card_eq_one]
  refine ⟨(0, ∅), ?_⟩
  ext ⟨q, S⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hmem, h⟩
    dsimp only at h hmem
    have hS : S ⊆ freeDivisors (2 ^ k) := Finset.mem_powerset.mp (Finset.mem_product.mp hmem).2
    have h0 : q + S.sum id = 0 := by omega
    have hq : q = 0 := by omega
    subst hq
    congr 1
    have hs0 : S.sum id = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hs0
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have hx0 := hs0 x hx
    have hxd := hS hx
    simp only [freeDivisors, Finset.mem_erase, Nat.mem_divisors] at hxd
    simp only [id] at hx0
    subst hx0
    exact absurd (Nat.eq_zero_of_zero_dvd hxd.2.2.1) (by positivity)
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Finset.mem_product.mpr ⟨by simp, by simp⟩, by simp⟩
