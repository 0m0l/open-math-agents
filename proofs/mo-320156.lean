import OMAStatements.S_mo_320156

open OMA.S_mo_320156

theorem OMA.solution : type_of% @OMA.S_mo_320156.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    let r := a 1 % 2
    have hr : r = 0 ∨ r = 1 := by unfold r; omega
    let z := fun n : ℕ => (a (n+1) - r) / 2
    have hz (n : ℕ) : a (n+1) - r = 2 * z n := by
      unfold z r
      induction n with
      | zero =>
        change a 1 - a 1 % 2 = 2 * ((a 1 - a 1 % 2) / 2)
        have := Int.emod_add_mul_ediv (a 1) 2
        omega
      | succ n ih =>
        obtain ⟨q, hq⟩ := ha (n+1)
        rw [pow_succ, mul_comm _ (2 : ℤ), mul_assoc] at hq
        omega
    refine ⟨r, hr, z, ?_, ?_⟩
    · intro n
      obtain ⟨q, hq⟩ := ha (n+1)
      rw [pow_succ, mul_comm _ (2 : ℤ), mul_assoc] at hq
      refine ⟨q, ?_⟩
      have := hz n
      have := hz (n+1)
      omega
    · intro n
      rw [← hz n, sub_sub_sub_cancel_right]
      obtain ⟨q, hq⟩ := ha n
      refine ⟨-q, ?_⟩
      rw [mul_neg]
      omega
  · intro a b z h
    obtain ⟨q, hq⟩ := h.2 1
    change b - a - 2 * z 1 = 2 ^ 1 * q at hq
    rw [pow_one] at hq
    let k := z 1 + q
    have hk : b = a + 2*k := by unfold k; omega
    refine ⟨k, ⟨hk, ?_⟩, ?_⟩
    · intro n
      obtain ⟨t, ht⟩ := h.2 (n+1)
      change b - a - 2 * z (n+1) = 2 ^ (n+1) * t at ht
      rw [pow_succ, mul_comm _ (2 : ℤ), mul_assoc] at ht
      obtain ⟨s, hs⟩ := h.1 n
      refine ⟨-t - s, ?_⟩
      rw [mul_sub, mul_neg]
      omega
    · intro l hl
      have := hl.1
      omega
  · intro a b k hk
    constructor
    · intro n
      simp
    · intro n
      simp [hk]
