import OMAStatements.S_oeis_a062397

/-!
Marco Ripà's observation on OEIS A062397. First Lean proof in PR #23019,
with earlier shortenings in #42473, #68721 and #120512.
For an odd prime exponent, the geometric factor is odd, so the entire
factor 2ⁿ in 10ⁿ divides x − 1.
Then even the fourth power of x is already too large.
-/

open Finset in
private lemma notPrimePower (n x q : ℕ) (hq : q.Prime) :
    10 ^ n + 1 ≠ x ^ q := by
  intro h
  by_cases small : q = 2 ∨ q = 3
  · have hz := congrArg (Nat.cast : ℕ → ZMod 9) h
    push_cast at hz
    rw [show (10 : ZMod 9) = 1 from rfl, one_pow] at hz
    generalize (x : ZMod 9) = z at hz
    revert z hz
    rcases small with rfl | rfl <;> decide
  have hq5 := hq.five_le_of_ne_two_of_ne_three (by omega) (by omega)
  have hx : 2 ≤ x := by
    rcases x with _ | _ | x <;> simp [hq.ne_zero] at h ⊢
  obtain ⟨b, rfl⟩ : ∃ b, x = b + 1 := ⟨x - 1, by omega⟩
  have hd : 2 ^ n ∣ b := by
    cases n with
    | zero => simp
    | succ n =>
      have he : Even (10 ^ (n + 1)) := (Nat.even_pow' (by omega)).mpr (by decide)
      have ho : Odd (b + 1) := (Nat.odd_pow_iff hq.ne_zero).mp (h ▸ he.add_one)
      have hs : Odd (∑ i ∈ range q, (b + 1) ^ i) := by
        simpa [odd_sum_iff_odd_card_odd, ho.pow] using hq.odd_of_ne_two (by omega)
      have prod := geom_sum_mul_add b q
      have eq : (∑ i ∈ range q, (b + 1) ^ i) * b = 10 ^ (n + 1) := by omega
      apply (Nat.coprime_two_left.mpr hs |>.pow_left _).dvd_of_dvd_mul_left
      rw [eq]
      exact pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _
  have hl : 2 ^ n ≤ b := Nat.le_of_dvd (by omega) hd
  have h₁ : 10 ^ n ≤ 16 ^ n := Nat.pow_le_pow_left (by decide) n
  have h₂ : 16 ^ n < (b + 1) ^ 4 := by
    rw [show 16 ^ n = (2 ^ n) ^ 4 by rw [← pow_mul, mul_comm n 4, pow_mul]; rfl]
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  have h₃ : (b + 1) ^ 4 < (b + 1) ^ q := Nat.pow_lt_pow_right hx (by omega)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a062397.main := by
  rintro n ⟨m, k, hk, h⟩
  obtain ⟨q, hq, ⟨t, rfl⟩⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  rw [OMA.S_oeis_a062397.a, mul_comm, pow_mul] at h
  exact notPrimePower n (m ^ t) q hq h
