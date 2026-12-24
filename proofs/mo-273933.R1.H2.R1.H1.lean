import OMAReductions.R_mo_273933_R1_H2_R1

-- Step mo-273933.R1.H2.R1.H1: hypothesis H1 of reduction mo-273933.R1.H2.R1
-- Credit: @zepedroc

namespace Mo273933H1

/-- Fibonacci numbers are periodic modulo 16 with period 24 (shift by one period). -/
lemma fib_add_period (k : ℕ) :
    Nat.fib (k + 24) % 16 = Nat.fib k % 16 ∧ Nat.fib (k + 25) % 16 = Nat.fib (k + 1) % 16 := by
  induction k with
  | zero => constructor <;> decide
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : Nat.fib (k + 1 + 25) = Nat.fib (k + 24) + Nat.fib (k + 25) := by
      rw [show k + 1 + 25 = (k + 24) + 2 by ring, Nat.fib_add_two]
    have e2 : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := by
      rw [Nat.fib_add_two]
    have e3 : Nat.fib (k + 1 + 24) = Nat.fib (k + 25) := by
      rw [show k + 1 + 24 = k + 25 by ring]
    refine ⟨?_, ?_⟩
    · rw [e3]; exact h2
    · rw [e1, e2]; omega

lemma fib_mod_aux (q r : ℕ) : Nat.fib (24 * q + r) % 16 = Nat.fib r % 16 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 24 * (q + 1) + r = (24 * q + r) + 24 by ring, (fib_add_period _).1, ih]

/-- The residue of `fib n` modulo 16 depends only on `n` modulo 24. -/
lemma fib_mod (n : ℕ) : Nat.fib n % 16 = Nat.fib (n % 24) % 16 := by
  have h := fib_mod_aux (n / 24) (n % 24)
  rwa [Nat.div_add_mod] at h

/-- `fib n` is 2 modulo 16 when `n` is 3 modulo 6. -/
lemma fib_mod_of_three (n : ℕ) (h : n % 6 = 3) : Nat.fib n % 16 = 2 := by
  rw [fib_mod]
  have h24 : n % 24 = 3 ∨ n % 24 = 9 ∨ n % 24 = 15 ∨ n % 24 = 21 := by omega
  rcases h24 with h | h | h | h <;> rw [h] <;> decide

/-- `fib n` is 8 modulo 16 when `n` is 6 modulo 12. -/
lemma fib_mod_of_six (n : ℕ) (h : n % 12 = 6) : Nat.fib n % 16 = 8 := by
  rw [fib_mod]
  have h24 : n % 24 = 6 ∨ n % 24 = 18 := by omega
  rcases h24 with h | h <;> rw [h] <;> decide

/-- When `6 ∣ m`: `8 ∣ fib m` and `fib (m + 1)` is odd. -/
lemma fib_mod_of_zero (m : ℕ) (h : m % 6 = 0) :
    Nat.fib m % 8 = 0 ∧ Nat.fib (m + 1) % 2 = 1 := by
  have a := fib_mod m
  have b := fib_mod (m + 1)
  have h24 : m % 24 = 0 ∨ m % 24 = 6 ∨ m % 24 = 12 ∨ m % 24 = 18 := by omega
  rcases h24 with h | h | h | h
  · have h' : (m + 1) % 24 = 1 := by omega
    rw [h] at a; rw [h'] at b
    have c : Nat.fib 0 % 16 = 0 := by decide
    have d : Nat.fib 1 % 16 = 1 := by decide
    omega
  · have h' : (m + 1) % 24 = 7 := by omega
    rw [h] at a; rw [h'] at b
    have c : Nat.fib 6 % 16 = 8 := by decide
    have d : Nat.fib 7 % 16 = 13 := by decide
    omega
  · have h' : (m + 1) % 24 = 13 := by omega
    rw [h] at a; rw [h'] at b
    have c : Nat.fib 12 % 16 = 0 := by decide
    have d : Nat.fib 13 % 16 = 9 := by decide
    omega
  · have h' : (m + 1) % 24 = 19 := by omega
    rw [h] at a; rw [h'] at b
    have c : Nat.fib 18 % 16 = 8 := by decide
    have d : Nat.fib 19 % 16 = 5 := by decide
    omega

/-- The 2-adic obstruction: for `36 ≤ n` with `3 ∣ n`, four times the lcm of the Fibonacci
numbers at the proper divisors of `n` does not divide `fib n`. -/
theorem main : ∀ n : ℕ, 36 ≤ n → 3 ∣ n →
    ¬ (n.properDivisors.lcm Nat.fib) * 4 ∣ Nat.fib n := by
  intro n hn h3 hdvd
  have hL : ∀ d : ℕ, d ∣ n → d < n → Nat.fib d * 4 ∣ Nat.fib n := by
    intro d hd hlt
    have hfd : Nat.fib d ∣ n.properDivisors.lcm Nat.fib :=
      Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
    exact dvd_trans (Nat.mul_dvd_mul_right hfd 4) hdvd
  have hcases : n % 6 = 3 ∨ n % 12 = 6 ∨ n % 12 = 0 := by omega
  rcases hcases with h | h | h
  · -- n odd: fib 3 = 2 divides the lcm, so 8 ∣ fib n, but fib n is 2 mod 16
    have h8 := hL 3 h3 (by omega)
    have f3 : Nat.fib 3 = 2 := by decide
    rw [f3] at h8
    have hm := fib_mod_of_three n h
    omega
  · -- n = 6 mod 12: fib 6 = 8 divides the lcm, so 32 ∣ fib n, but fib n is 8 mod 16
    have h32 := hL 6 (by omega) (by omega)
    have f6 : Nat.fib 6 = 8 := by decide
    rw [f6] at h32
    have hm := fib_mod_of_six n h
    omega
  · -- n = 2 * m with 6 ∣ m: fib (2 * m) = fib m * (2 * fib (m + 1) - fib m), second factor is 2 mod 4
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hd := hL m (Dvd.intro_left 2 rfl) (by omega)
    rw [Nat.fib_two_mul] at hd
    have hpos : 0 < Nat.fib m := Nat.fib_pos.mpr (by omega)
    have h4 : 4 ∣ 2 * Nat.fib (m + 1) - Nat.fib m := Nat.dvd_of_mul_dvd_mul_left hpos hd
    obtain ⟨a, b⟩ := fib_mod_of_zero m (by omega)
    have hle : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_le_fib_succ
    omega

end Mo273933H1

theorem OMA.solution : OMA.R_mo_273933_R1_H2_R1.H1 := by
  exact Mo273933H1.main
