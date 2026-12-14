import OMAStatements.S_oeis_a187941
import Mathlib

/-!
# OEIS A187941: if the least number with exactly `n` even divisors is `2^n`, then `n` is prime or `1`

`2^n` has exactly `n` even divisors. If `n = r s` with `r, s ≥ 2`, the number
`m = 2^r · 3^(s-1)` also has exactly `r s` even divisors (the even divisors of `2 M` are the
doubles of the divisors of `M`, and `M = 2^(r-1) · 3^(s-1)` has `r s` divisors), and

  `m = 2^r · 3^(s-1) < 2^r · 4^(s-1) = 2^(r + 2(s-1)) ≤ 2^(r s)`.

So for composite `n` the least such number is smaller than `2^n`.
-/

open OMA.S_oeis_a187941 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187941.main := by
  intro n hn e
  by_contra h
  obtain ⟨r, ⟨s, rfl⟩, x, y⟩ := Nat.exists_dvd_of_not_prime2 (by omega) (h ∘ Or.inl)
  obtain ⟨r, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by rcases s with _ | _ | s <;> simp_all⟩
  have := Nat.sInf_le (s := {m | 0 < m ∧ evenDivisorCount m = (r + 2) * (s + 2)})
    (m := 2 * (2 ^ (r + 1) * 3 ^ (s + 1))) ⟨by simp, ?_⟩
  · have : 2 * (2 ^ (r + 1) * 3 ^ (s + 1)) < 2 ^ ((r + 2) * (s + 2)) :=
      calc _ < 2 ^ (r + 2) * 4 ^ (s + 1) := by rw [← mul_assoc, ← pow_succ']; gcongr; norm_num
        _ = 2 ^ (r + 2 + 2 * (s + 1)) := by simp [pow_add, pow_mul]
        _ ≤ _ := by gcongr <;> nlinarith
    unfold a at e
    omega
  have e : (2 * (2 ^ (r + 1) * 3 ^ (s + 1))).divisors.filter (2 ∣ ·) =
      (2 ^ (r + 1) * 3 ^ (s + 1)).divisors.image (2 * ·) := by
    ext
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨d, -⟩, c, rfl⟩
      exact ⟨c, ⟨Nat.dvd_of_mul_dvd_mul_left two_pos d, by simp⟩, rfl⟩
    · rintro ⟨c, ⟨d, -⟩, rfl⟩
      exact ⟨⟨mul_dvd_mul_left 2 d, by simp⟩, dvd_mul_right 2 c⟩
  rw [evenDivisorCount, e, Finset.card_image_of_injective _ (mul_right_injective₀ two_ne_zero),
    Nat.Coprime.card_divisors_mul (by norm_num), Nat.divisors_prime_pow Nat.prime_two,
    Nat.divisors_prime_pow Nat.prime_three]
  simp
