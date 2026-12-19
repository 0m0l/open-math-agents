import OMAReductions.R_mo_75480_R1
import Mathlib

/-!
# mo-75480, R1.H1: the prime bases `2, 3, 5, 7, 11` are least witnesses

Each prime `m ≤ 11` is the least witness of an explicit odd composite:
`W(9) = 2`, `W(2047) = 3`, `W(1373653) = 5`, `W(25326001) = 7`, `W(3215031751) = 11`.
For each `n` we write `n - 1 = 2^s d` with `d` odd, translate the strong test in `ZMod n`
into statements about `b ^ e % n` in `ℕ`, and evaluate these by a verified binary modular exponentiation `pm`, run in the kernel.
-/

namespace D28mo75480R1H1

open OMA.S_mo_75480

theorem factorization_two_eq {N s d : ℕ} (h : N = 2 ^ s * d) (hd : ¬ 2 ∣ d) :
    N.factorization 2 = s := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (dvd_zero 2)
  rw [h, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hd0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hd, add_zero]

theorem strongPass_iff (n s d b : ℕ) (hn : 1 ≤ n) (h : n - 1 = 2 ^ s * d) (hd : ¬ 2 ∣ d) :
    StrongPass n b ↔
      (b ^ d % n = 1 % n ∨ ∃ r < s, b ^ (2 ^ r * d) % n = (n - 1) % n) := by
  have hf : (n - 1).factorization 2 = s := factorization_two_eq h hd
  have hq : (n - 1) / 2 ^ (n - 1).factorization 2 = d := by
    rw [hf, h, Nat.mul_div_cancel_left d (by positivity)]
  have hm1 : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hn, ZMod.natCast_self, zero_sub, Nat.cast_one]
  have h1 : (1 : ZMod n) = ((1 : ℕ) : ZMod n) := Nat.cast_one.symm
  have key : ∀ e c : ℕ, ((b : ZMod n) ^ e = (c : ZMod n)) ↔ b ^ e % n = c % n := by
    intro e c
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
  unfold StrongPass
  dsimp only
  rw [hq, hf, hm1, h1]
  simp only [key]

/-- Binary modular exponentiation with fuel `k`: `pm b n k e = b ^ e % n` when `e < 2 ^ k`. -/
def pm (b n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | k + 1, e =>
    if e = 0 then 1 % n else
      if e % 2 = 0 then (pm b n k (e / 2)) ^ 2 % n else (pm b n k (e / 2)) ^ 2 % n * b % n

theorem pm_eq (b n : ℕ) : ∀ k e, e < 2 ^ k → pm b n k e = b ^ e % n := by
  intro k
  induction k with
  | zero =>
    intro e he
    have h0 : e = 0 := by rw [pow_zero] at he; omega
    subst h0
    simp [pm]
  | succ k ih =>
    intro e he
    have hk : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    simp only [pm]
    rw [ih (e / 2) hk]
    split_ifs with h0 h2
    · subst h0
      simp
    · rw [← Nat.pow_mod, ← pow_mul]
      congr 2
      omega
    · rw [← Nat.pow_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_mul, ← pow_succ]
      congr 2
      omega

theorem strongPass_iff' (n s d b : ℕ) (hn : 1 ≤ n) (h : n - 1 = 2 ^ s * d) (hd : ¬ 2 ∣ d)
    (hbig : n < 2 ^ 32) :
    StrongPass n b ↔
      (pm b n 32 d = 1 % n ∨ ∃ r < s, pm b n 32 (2 ^ r * d) = (n - 1) % n) := by
  have hds : d ≤ 2 ^ s * d := Nat.le_mul_of_pos_left d (by positivity)
  have hd' : d < 2 ^ 32 := by omega
  have hr : ∀ r < s, 2 ^ r * d < 2 ^ 32 := by
    intro r hr
    have : 2 ^ r * d ≤ 2 ^ s * d :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hr.le) le_rfl
    omega
  rw [strongPass_iff n s d b hn h hd, pm_eq b n 32 d hd']
  refine or_congr Iff.rfl (exists_congr fun r => and_congr_right fun hr' => ?_)
  rw [pm_eq b n 32 _ (hr r hr')]

theorem least_witness (n s d m : ℕ) (hn : 1 ≤ n) (h : n - 1 = 2 ^ s * d) (hd : ¬ 2 ∣ d)
    (hbig : n < 2 ^ 32)
    (hfail : ¬ (pm m n 32 d = 1 % n ∨ ∃ r < s, pm m n 32 (2 ^ r * d) = (n - 1) % n))
    (hpass : ∀ b < m, 1 ≤ b →
      (pm b n 32 d = 1 % n ∨ ∃ r < s, pm b n 32 (2 ^ r * d) = (n - 1) % n)) :
    IsLeastWitness n m := by
  refine ⟨?_, ?_⟩
  · rw [strongPass_iff' n s d m hn h hd hbig]
    exact hfail
  · intro b hb1 hb
    rw [strongPass_iff' n s d b hn h hd hbig]
    exact hpass b hb hb1

end D28mo75480R1H1

theorem OMA.solution : OMA.R_mo_75480_R1.H1 := by
  intro m hm hle
  have hcases : m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 11 := by
    interval_cases m <;> first | omega | (exfalso; norm_num at hm)
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨9, by decide, by norm_num, by norm_num,
      D28mo75480R1H1.least_witness 9 3 1 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨2047, by decide, by norm_num, by norm_num,
      D28mo75480R1H1.least_witness 2047 1 1023 3 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨1373653, by decide, by norm_num, by norm_num,
      D28mo75480R1H1.least_witness 1373653 2 343413 5 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨25326001, by decide, by norm_num, by norm_num,
      D28mo75480R1H1.least_witness 25326001 4 1582875 7 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3215031751, by decide, by norm_num, by norm_num,
      D28mo75480R1H1.least_witness 3215031751 1 1607515875 11 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)⟩
