import OMAReductions.R_oeis_a292349_R1

private theorem shifts (p i : ℕ) :
    ((p ^^^ 2^i : ℕ) : ℤ) = p + (-2)^i ∨
    ((p ^^^ 2^i : ℕ) : ℤ) = p - (-2)^i := by
  induction i generalizing p with
  | zero =>
    rw [pow_zero]
    rcases Nat.even_or_odd p with ev|od
    · left
      rw [Nat.xor_one_of_even ev]
      simp
    · right
      rw [Nat.xor_one_of_odd od]
      have := od.pos
      simp only [pow_zero]
      omega
  | succ i ih =>
    cases p using Nat.bitCasesOn with
    | bit b n =>
      rw [show (2:ℕ)^(i+1) = Nat.bit false (2^i) by simp [Nat.bit_val,pow_succ,mul_comm],
          Nat.xor_bit, Nat.bit_val, Nat.bit_val, pow_succ]
      have h := ih n
      cases b <;> norm_num <;> omega

private theorem nonzero (p : ℕ) (hp : p.Prime) (large : 7 < p) :
    (p:ℤ)%3 ≠ 0 := by
  have hn : ¬ 3 ∣ p := fun h =>
    (by omega : (3:ℕ) ≠ p) ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h)
  omega

theorem OMA.solution : OMA.R_oeis_a292349_R1.H1 := by
  intro p hp large
  have hn := nonzero p hp large
  have power (i : ℕ) : (-2:ℤ)^i % 3 = 1 := by
    have h := (show (-2:ℤ) ≡ 1 [ZMOD 3] by decide).pow i
    rw [one_pow] at h
    exact h
  by_cases first : (p:ℤ)%3 = 1
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro i hi hbig
    rw [one_mul]
    have hnv := nonzero _ hi hbig
    have := power i
    rcases shifts p i with h|h
    · exact h
    · omega
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro i hi hbig
    rw [neg_one_mul, ← sub_eq_add_neg]
    have hnv := nonzero _ hi hbig
    have := power i
    rcases shifts p i with h|h
    · omega
    · exact h
