import OMAReductions.R_mo_273933_R1

/-!
# Divisibility filter and prime-parity split for squarefree Fibonacci primitive parts

Reduction of `OMA.R_mo_273933_R1.H2`:
1. Proves unconditionally that `p = 2` is impossible whenever `¬ 3 ∣ n` (since `2 ∣ Nat.fib n ↔ 3 ∣ n`).
2. Proves unconditionally that any prime `p` failing the condition must satisfy `p ∣ Nat.fib n`.
3. Splits the remaining cases (`36 ≤ n`, `p.Prime`, `p ∣ Nat.fib n`) into:
   - `H1`: `p = 2` with `3 ∣ n`;
   - `H2`: `Odd p` with `p ∣ Nat.fib n`.
-/

namespace OMA.R_mo_273933_R1_H2_R1

private lemma two_dvd_fib_iff (n : ℕ) : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
  have h := Nat.fib_dvd 3 n
  have h3 : Nat.fib 3 = 2 := by decide
  constructor
  · intro hd
    have hmod : Nat.fib n % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hper : ∀ m : ℕ, Nat.fib m % 2 = 0 ↔ m % 3 = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        match m with
        | 0 => simp
        | 1 => decide
        | 2 => decide
        | m + 3 =>
          have hstep : Nat.fib (m + 3) = Nat.fib (m + 2) + Nat.fib (m + 1) := by
            rw [Nat.fib_add_two]; ring
          have hstep2 : Nat.fib (m + 2) = Nat.fib (m + 1) + Nat.fib m := by
            rw [Nat.fib_add_two]; ring
          have hcong : Nat.fib (m + 3) % 2 = Nat.fib m % 2 := by omega
          rw [hcong, ih m (by omega)]
          omega
    exact Nat.dvd_of_mod_eq_zero ((hper n).mp hmod)
  · intro hd
    rw [← h3]
    exact Nat.fib_dvd 3 n hd

/-- Remaining even-prime case `p = 2` (necessarily with `3 ∣ n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 36 ≤ n → 3 ∣ n →
    ¬ (n.properDivisors.lcm Nat.fib) * 4 ∣ Nat.fib n

/-- Remaining odd-prime case (with `p ∣ Nat.fib n`). -/
def H2 : Prop :=
  ∀ n : ℕ, 36 ≤ n → ∀ p : ℕ, Nat.Prime p → Odd p → p ∣ Nat.fib n →
    ¬ (n.properDivisors.lcm Nat.fib) * (p * p) ∣ Nat.fib n

theorem main : H1 → H2 → OMA.R_mo_273933_R1.H2 := by
  intro h1 h2 n hn p hp hdvd
  have hp_fib : p ∣ Nat.fib n := by
    have h1 : p ∣ (n.properDivisors.lcm Nat.fib) * (p * p) :=
      dvd_mul_of_dvd_right (dvd_mul_right p p) _
    exact dvd_trans h1 hdvd
  rcases hp.eq_two_or_odd with rfl | hodd
  · have h3 : 3 ∣ n := (two_dvd_fib_iff n).mp hp_fib
    exact h1 n hn h3 (by simpa using hdvd)
  · exact h2 n hn p hp (Nat.odd_iff.mpr hodd) hp_fib hdvd

end OMA.R_mo_273933_R1_H2_R1
