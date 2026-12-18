import OMAReductions.R_oeis_a114784_R1_H1_R1
import Mathlib

/-! `prime 11 = 31`, and twenty-six digits `2` followed by `31` give the prime
`p = 2222222222222222222222222231`. Its primality is certified by a chain of Lucas tests
(`lucas_primality`): `p - 1 = 2 * 5 * 86413 * q1`, `q1 - 1 = 2 * 3 * 5 * 13 * 5309 * q2`,
`q2 - 1 = 2 * 3 * 17 * q3`, `q3 - 1 = 2 * 344171 * 17689951`, with the modular powers computed
by binary exponentiation (`powMod`, proved equal to `b ^ e % m`) and checked by the kernel. -/

namespace OMA.P_oeis_a114784_R1_H1_R1_H1

/-- `powMod m f b e = b ^ e % m` when `e < 2 ^ f` (binary exponentiation with fuel `f`). -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then powMod m f (b * b % m) (e / 2) * b % m
    else powMod m f (b * b % m) (e / 2)

theorem powMod_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → powMod m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [powMod]
  | succ f ih =>
    intro b e he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have hr := ih (b * b % m) (e / 2) he2
    have key : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← sq, ← pow_mul, ← pow_add, Nat.div_add_mod]
    simp only [powMod]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [hr, ← Nat.pow_mod, Nat.mod_mul_mod, key, h1, pow_one]
    · rw [hr, ← Nat.pow_mod, key, show e % 2 = 0 by omega, pow_zero, mul_one]

theorem cast_eq_one {p : ℕ} (hp : 1 < p) (x : ℕ) : ((x : ZMod p) = 1 ↔ x % p = 1) := by
  have := Fact.mk hp
  constructor
  · intro h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_one] at this
  · intro h
    rw [← ZMod.natCast_mod, h, Nat.cast_one]

theorem mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ S : List ℕ, (∀ s ∈ S, s.Prime) → q ∣ S.prod → q ∈ S := by
  intro S
  induction S with
  | nil => intro _ h; simp at h; exact absurd h hq.one_lt.ne'
  | cons s S ih =>
    intro hS h
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hq (hS s (by simp))).mp h1
      simp [this]
    · exact List.mem_cons_of_mem _ (ih (fun t ht => hS t (by simp [ht])) h1)

theorem lucas_cert (p a : ℕ) (S : List ℕ) (hp : 1 < p) (hsz : p < 2 ^ 100)
    (hprod : S.prod = p - 1) (hSp : ∀ s ∈ S, s.Prime)
    (h1 : powMod p 100 a (p - 1) = 1)
    (h2 : ∀ q ∈ S, powMod p 100 a ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, cast_eq_one hp, ← powMod_eq p 100 a (p - 1) (by omega)]
    exact h1
  · intro q hq hqd
    have hqS : q ∈ S := mem_of_prime_dvd_prod hq S hSp (hprod ▸ hqd)
    rw [← Nat.cast_pow, Ne, cast_eq_one hp,
      ← powMod_eq p 100 a ((p - 1) / q) (by have := Nat.div_le_self (p - 1) q; omega)]
    exact h2 q hqS

theorem prime_P3 : Nat.Prime 12176736251243 := by
  apply lucas_cert 12176736251243 2 [2, 344171, 17689951] (by norm_num) (by norm_num) (by norm_num)
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

theorem prime_P2 : Nat.Prime 1242027097626787 := by
  apply lucas_cert 1242027097626787 2 [2, 3, 17, 12176736251243] (by norm_num) (by norm_num) (by norm_num)
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_P3
  · decide +kernel
  · decide +kernel

theorem prime_P1 : Nat.Prime 2571629525907238751371 := by
  apply lucas_cert 2571629525907238751371 2 [2, 3, 5, 13, 5309, 1242027097626787] (by norm_num) (by norm_num) (by norm_num)
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_P2
  · decide +kernel
  · decide +kernel

theorem prime_P0 : Nat.Prime 2222222222222222222222222231 := by
  apply lucas_cert 2222222222222222222222222231 11 [2, 5, 86413, 2571629525907238751371] (by norm_num) (by norm_num) (by norm_num)
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_P1
  · decide +kernel
  · decide +kernel

open OMA.S_oeis_a114784 in
theorem prime_11 : prime 11 = 31 := by
  have hc : Nat.count Nat.Prime 31 = 10 := by decide +kernel
  show Nat.nth Nat.Prime 10 = 31
  rw [← hc]
  exact Nat.nth_count (by norm_num)

open OMA.S_oeis_a114784 in
theorem prefixed_eq : prefixed 26 31 = 2222222222222222222222222231 := by
  have hd : Nat.digits 10 31 = [1, 3] := by norm_num
  unfold prefixed
  rw [hd]
  norm_num

end OMA.P_oeis_a114784_R1_H1_R1_H1

open OMA.S_oeis_a114784 OMA.P_oeis_a114784_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a114784_R1_H1_R1.H1 :=
  ⟨26, by norm_num, by rw [prime_11, prefixed_eq]; exact prime_P0⟩
