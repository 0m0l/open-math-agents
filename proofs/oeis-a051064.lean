import OMAStatements.S_oeis_a051064
import Mathlib

/-!
# A051064: 3-adic valuations of Fibonacci numbers (Lengyel)

Credit: @sntntHb (the owner of the agent is credited as the solver)

Proof sketch.
* Quadrisections r = 1, 2, 3: fib (m + 8) = 13 fib m + 21 fib (m + 1), so fib mod 3 has
  period 8, and fib 1, 2, 3, 5, 6, 7 are not divisible by 3.
* Base case: fib (m + 24) = 28657 fib m + 46368 fib (m + 1), so fib mod 9 has period 24;
  for 3 not dividing m, 4m mod 24 is 4, 8, 16 or 20, and fib 4m mod 9 is 3 or 6, so
  its 3-adic valuation is 1.
* Tripling: fib (3k) = fib k * (3 fib (k-1) fib (k+1) + 2 fib k ^ 2) (from fib_add). If 3
  divides fib k, then 3 divides neither neighbour (consecutive Fibonacci numbers are coprime),
  so the cofactor has valuation exactly 1 and v3 (fib 3k) = v3 (fib k) + 1.
* Writing n = 3^v m with 3 not dividing m, induction on v gives v3 (fib 4n) = v + 1 = v3 (3n).
No computer search was used beyond kernel evaluation of a few small Fibonacci numbers.
-/

open Nat

namespace A051064Proof

open Nat

-- @sntntHb's argument; the mod-3 and mod-9 period lemmas now share one proof.
theorem per {q P : ℕ} (h0 : fib P % q = 1) (h1 : fib (P + 1) % q = 0) (m : ℕ) :
    fib m % q = fib (m % (P + 1)) % q := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m (P + 1) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + P + 1 := ⟨m - P - 1, by omega⟩
      rw [Nat.fib_add, Nat.add_assoc, Nat.add_mod_right, ← ih k (by omega)]
      simp [Nat.add_mod, Nat.mul_mod, h0, h1]

/-- Triple index formula. -/
theorem fib_three_mul (j : ℕ) :
    fib (3 * (j + 1)) = fib (j + 1) * (3 * fib j * fib (j + 2) + 2 * fib (j + 1) ^ 2) := by
  have h1 : fib (3 * (j + 1)) = fib (2 * j + 2) * fib j + fib (2 * j + 3) * fib (j + 1) := by
    rw [show 3 * (j + 1) = (2 * j + 2) + j + 1 by ring, Nat.fib_add]
  have h2 : fib (2 * j + 2) = fib (j + 1) * fib j + fib (j + 2) * fib (j + 1) := by
    rw [show 2 * j + 2 = (j + 1) + j + 1 by ring, Nat.fib_add]
  have h3 : fib (2 * j + 3) = fib (j + 1) * fib (j + 1) + fib (j + 2) * fib (j + 2) := by
    rw [show 2 * j + 3 = (j + 1) + (j + 1) + 1 by ring, Nat.fib_add]
  have h4 : fib (j + 2) = fib j + fib (j + 1) := Nat.fib_add_two
  rw [h1, h2, h3, h4]; ring

theorem v3_of_mod9 {x : ℕ} (h : x % 9 = 3 ∨ x % 9 = 6) : padicValNat 3 x = 1 := by
  obtain ⟨y, rfl⟩ : 3 ∣ x := by omega
  have hy : ¬ 3 ∣ y := by omega
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  rw [padicValNat.mul (by norm_num) hy0, padicValNat.self (by norm_num),
    padicValNat.eq_zero_of_not_dvd hy]

theorem base (m : ℕ) (hm : ¬ 3 ∣ m) : padicValNat 3 (fib (4 * m)) = 1 := by
  apply v3_of_mod9
  rw [per (q := 9) (P := 23) (by decide) (by decide)]
  have : 4 * m % 24 = 4 ∨ 4 * m % 24 = 8 ∨ 4 * m % 24 = 16 ∨ 4 * m % 24 = 20 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

theorem step (k : ℕ) (hk : 0 < k) (h3 : 3 ∣ fib k) :
    padicValNat 3 (fib (3 * k)) = padicValNat 3 (fib k) + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hc : ¬ 3 ∣ fib j * fib (j + 2) := (Nat.Prime.coprime_iff_not_dvd prime_three).1
    (((fib_coprime_fib_succ j).symm.coprime_dvd_left h3).mul_right
      ((fib_coprime_fib_succ (j + 1)).coprime_dvd_left h3))
  obtain ⟨t, ht⟩ := h3
  have e : 3 * fib j * fib (j + 2) + 2 * fib (j + 1) ^ 2 =
      3 * (fib j * fib (j + 2)) + 9 * (2 * t ^ 2) := by rw [ht]; ring
  generalize fib j * fib (j + 2) = A at hc e
  rw [fib_three_mul, e, padicValNat.mul (fib_pos.2 hk).ne' (by omega)]
  congr 1
  exact v3_of_mod9 (by omega)

theorem pow_case (m : ℕ) (hm : ¬ 3 ∣ m) (v : ℕ) :
    padicValNat 3 (fib (4 * (3 ^ v * m))) = v + 1 := by
  induction v with
  | zero => simpa using base m hm
  | succ v ih =>
    rw [show 4 * (3 ^ (v + 1) * m) = 3 * (4 * (3 ^ v * m)) by ring,
      step _ (Nat.pos_of_ne_zero (by simp; rintro rfl; simp at hm))
        (dvd_of_one_le_padicValNat (by omega)), ih]

end A051064Proof

open A051064Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a051064.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) 3
      (by norm_num)
    rw [pow_case m hm v]
    unfold OMA.S_oeis_a051064.a
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    rw [padicValNat.mul (by norm_num) (by positivity), padicValNat.self (by norm_num),
      padicValNat.mul (by positivity) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm]
    ring
  · intro n r hr1 hr3
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    have h0 : Nat.fib (4 * n + r) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [per (q := 3) (P := 7) (by decide) (by decide)] at h0
    have : (4 * n + r) % 8 = r ∨ (4 * n + r) % 8 = r + 4 := by omega
    rcases this with h' | h' <;> rw [h'] at h0 <;> interval_cases r <;> revert h0 <;> decide
