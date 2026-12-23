import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R16.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R16.H2.R1.H3

/-!
# Fermat Elimination, r = 4 Graham Closure, and r = 2, 3 Sieves at Core 3^7 (4 | a)

For Erdos1052.erdos_1052.R2.H2.R16.H2.R1.H3 (4 | a, 8 <= a, coprime to 30 at core 3^7):
1. Writing a = 2^r * u with 2 <= r and Odd u:
   - sum_{q in P} v_3(q + 1) = 5.
   - All layers r in [5, 19] union {21, 23, 32, 36, 38, 39} are unconditionally eliminated by
     Fermat prime factor closures (forb/sq/collision/v3).
   - r = 4 is unconditionally eliminated by peeling {65537, 331, 83, 11, 7} from P and applying
     Core2187Finite.master_gen and mersenne_bound.
2. Splitting the remaining cases:
   - H1 (r = 2): strips 17 into P' with sum v_3 = 3, mass < 459/256, and eliminates 16 odd primes
     so odd prime p | a / 4 satisfies 37 <= p and p notin {41, 59, 67, 71, 79, 97}.
   - H2 (r = 3): separates a = 8 into the finite singleton and for 24 <= a strips {257, 43, 11}
     with sum v_3 = 3, mass < 6939/4096, and eliminates 15 odd primes including d = 53 via mod-3.
   - H3 (20 <= r): retains the excluded Fermat set {21, 23, 32, 36, 38, 39}, mod 2^(r+1) = 1
     congruence, and sum v_3 = 5.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H3_R1

open Finset
open scoped BigOperators

/-- Branch r = 2 (a % 8 = 4): 17 stripped from P leaving sum v_3 = 3 and mass < 459 / 256,
with 16 small odd prime divisors of a / 4 eliminated. -/
def H1 : Prop :=
  {a : ℕ | 12 ≤ a ∧ a % 8 = 4 ∧ 17 ∣ 2 ^ a + 1 ∧ Nat.Coprime (2 ^ a + 1) 30 ∧
    Squarefree (2 ^ a + 1) ∧
    (∀ p : ℕ, p.Prime → p ∣ a / 4 →
      37 ≤ p ∧ p ∉ ({41, 59, 67, 71, 79, 97} : Finset ℕ)) ∧
    ∃ P' : Finset ℕ, 1 ≤ P'.card ∧ P'.card ≤ a - 8 ∧
      (∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 17 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) ∧
      ((2 ^ a + 1) / 17) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 27 * (∏ q ∈ P', q) ∧
      27 ∣ (∏ q ∈ P', ordCompl[2] (q + 1)) ∧
      (2 ^ a + 1) / 17 ∣ (∏ q ∈ P', q) ∧
      ∑ q ∈ P', (q + 1).factorization 2 = a - 8 ∧
      ∑ q ∈ P', (q + 1).factorization 3 = 3 ∧
      (∏ q ∈ P', (1 + 1 / (q : ℚ))) < (459 / 256 : ℚ)}.Finite

/-- Branch r = 3 (a % 16 = 8, 24 <= a): {257, 43, 11} stripped from P leaving sum v_3 = 3 and
mass < 6939 / 4096, with 15 small odd prime divisors of a / 8 eliminated. -/
def H2 : Prop :=
  {a : ℕ | 24 ≤ a ∧ a % 16 = 8 ∧ 257 ∣ 2 ^ a + 1 ∧ Nat.Coprime (2 ^ a + 1) 30 ∧
    Squarefree (2 ^ a + 1) ∧
    (∀ p : ℕ, p.Prime → p ∣ a / 8 →
      p = 13 ∨ (23 ≤ p ∧ p ∉ ({29, 31, 37, 43, 47, 53, 67, 89, 97} : Finset ℕ))) ∧
    ∃ P' : Finset ℕ, 1 ≤ P'.card ∧ P'.card ≤ a - 12 ∧
      (∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({11, 23, 43, 137, 257, 547} : Finset ℕ)) ∧
      ((2 ^ a + 1) / 257) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 27 * (∏ q ∈ P', q) ∧
      27 ∣ (∏ q ∈ P', ordCompl[2] (q + 1)) ∧
      (2 ^ a + 1) / 257 ∣ (∏ q ∈ P', q) ∧
      ∑ q ∈ P', (q + 1).factorization 2 = a - 12 ∧
      ∑ q ∈ P', (q + 1).factorization 3 = 3 ∧
      (∏ q ∈ P', (1 + 1 / (q : ℚ))) < (6939 / 4096 : ℚ)}.Finite

/-- Branch 20 <= r (a = 2 ^ r * u, Odd u): r notin {21, 23, 32, 36, 38, 39}, every prime divisor
of 2 ^ a + 1 is 1 mod 2 ^ (r + 1), and sum v_3 = 5. -/
def H3 : Prop :=
  {a : ℕ | 8 ≤ a ∧ Nat.Coprime (2 ^ a + 1) 30 ∧ Squarefree (2 ^ a + 1) ∧
    (∃ r u : ℕ, 20 ≤ r ∧ r ∉ ({21, 23, 32, 36, 38, 39} : Finset ℕ) ∧ Odd u ∧ a = 2 ^ r * u ∧
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 2 ^ (r + 1) = 1) ∧
    ∃ P : Finset ℕ, 1 ≤ P.card ∧ P.card ≤ a - 7 ∧
      (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) ∧
      (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q) ∧
      243 ∣ (∏ q ∈ P, ordCompl[2] (q + 1)) ∧
      2 ^ a + 1 ∣ (∏ q ∈ P, q) ∧
      ∑ q ∈ P, (q + 1).factorization 2 = a - 7 ∧
      ∑ q ∈ P, (q + 1).factorization 3 = 5 ∧
      (∏ q ∈ P, (1 + 1 / (q : ℚ))) < (243 / 128 : ℚ)}.Finite

section PrimalityAndModular

private def modPow (p a n : ℕ) : ℕ :=
  n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1

private lemma modPow_cast (p a n : ℕ) : ((modPow p a n : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  unfold modPow
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma prime_of_lucas (p a : ℕ) (factors : List ℕ) (hp_lt : 1 < p)
    (hf : factors.prod = p - 1) (hp : ∀ q ∈ factors, q.Prime)
    (h1 : modPow p a (p - 1) = 1)
    (h2 : factors.all (fun q => decide (modPow p a ((p - 1) / q) ≠ 1 ∧ modPow p a ((p - 1) / q) < p)) = true) :
    p.Prime := by
  have : Fact (1 < p) := ⟨hp_lt⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← modPow_cast, h1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hqprop := of_decide_eq_true (List.all_eq_true.mp h2 q hmem)
    intro heq
    rw [← modPow_cast] at heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hqprop.2, ZMod.val_one] at hval
    exact hqprop.1 hval

private def sqMod (p a : ℕ) : ℕ → ℕ
  | 0 => a % p
  | r + 1 => let x := sqMod p a r; (x * x) % p

private lemma sqMod_cast (p a r : ℕ) : ((sqMod p a r : ℕ) : ZMod p) = (a : ZMod p) ^ (2 ^ r) := by
  induction r with
  | zero => simp [sqMod]
  | succ r ih =>
    simp only [sqMod, ZMod.natCast_mod, Nat.cast_mul, ih]
    rw [← pow_add, ← two_mul, ← pow_succ']

private lemma modPow_dvd_two_pow_add_one {p m : ℕ} (hp : 1 < p) (hm : modPow p 2 m = p - 1) :
    p ∣ 2 ^ m + 1 := by
  have hcast : ((2 ^ m + 1 : ℕ) : ZMod p) = 0 := by
    have h2 := modPow_cast p 2 m
    rw [hm] at h2
    have h1 : (p - 1 : ℕ) + 1 = p := by omega
    rw [Nat.cast_add, Nat.cast_pow, ← h2, ← Nat.cast_add, h1, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ p).mp hcast

private lemma sqMod_dvd_two_pow_add_one {p r : ℕ} (hp : 1 < p) (hr : sqMod p 2 r = p - 1) :
    p ∣ 2 ^ (2 ^ r) + 1 := by
  have hcast : ((2 ^ (2 ^ r) + 1 : ℕ) : ZMod p) = 0 := by
    have h2 := sqMod_cast p 2 r
    rw [hr] at h2
    have h1 : (p - 1 : ℕ) + 1 = p := by omega
    rw [Nat.cast_add, Nat.cast_pow, ← h2, ← Nat.cast_add, h1, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ p).mp hcast
private lemma p_2 : Nat.Prime 2 := by norm_num
private lemma p_3 : Nat.Prime 3 := by norm_num
private lemma p_5 : Nat.Prime 5 := by norm_num
private lemma p_7 : Nat.Prime 7 := by norm_num
private lemma p_11 : Nat.Prime 11 := by norm_num
private lemma p_13 : Nat.Prime 13 := by norm_num
private lemma p_17 : Nat.Prime 17 := by norm_num
private lemma p_19 : Nat.Prime 19 := by norm_num
private lemma p_23 : Nat.Prime 23 := by norm_num
private lemma p_29 : Nat.Prime 29 := by norm_num
private lemma p_31 : Nat.Prime 31 := by norm_num
private lemma p_37 : Nat.Prime 37 := by norm_num
private lemma p_41 : Nat.Prime 41 := by norm_num
private lemma p_43 : Nat.Prime 43 := by norm_num
private lemma p_47 : Nat.Prime 47 := by norm_num
private lemma p_53 : Nat.Prime 53 := by norm_num
private lemma p_59 : Nat.Prime 59 := by norm_num
private lemma p_61 : Nat.Prime 61 := by norm_num
private lemma p_67 : Nat.Prime 67 := by norm_num
private lemma p_71 : Nat.Prime 71 := by norm_num
private lemma p_73 : Nat.Prime 73 := by norm_num
private lemma p_79 : Nat.Prime 79 := by norm_num
private lemma p_83 : Nat.Prime 83 := by norm_num
private lemma p_89 : Nat.Prime 89 := by norm_num
private lemma p_97 : Nat.Prime 97 := by norm_num
private lemma p_101 : Nat.Prime 101 := by norm_num
private lemma p_103 : Nat.Prime 103 := by norm_num
private lemma p_107 : Nat.Prime 107 := by norm_num
private lemma p_113 : Nat.Prime 113 := by norm_num
private lemma p_127 : Nat.Prime 127 := by norm_num
private lemma p_137 : Nat.Prime 137 := by norm_num
private lemma p_139 : Nat.Prime 139 := by norm_num
private lemma p_149 : Nat.Prime 149 := by norm_num
private lemma p_151 : Nat.Prime 151 := by norm_num
private lemma p_157 : Nat.Prime 157 := by norm_num
private lemma p_163 : Nat.Prime 163 := by norm_num
private lemma p_167 : Nat.Prime 167 := by norm_num
private lemma p_173 : Nat.Prime 173 := by norm_num
private lemma p_179 : Nat.Prime 179 := by norm_num
private lemma p_181 : Nat.Prime 181 := by norm_num
private lemma p_193 : Nat.Prime 193 := by norm_num
private lemma p_197 : Nat.Prime 197 := by norm_num
private lemma p_239 : Nat.Prime 239 := by norm_num
private lemma p_241 : Nat.Prime 241 := by norm_num
private lemma p_251 : Nat.Prime 251 := by norm_num
private lemma p_257 : Nat.Prime 257 := by norm_num
private lemma p_263 : Nat.Prime 263 := by norm_num
private lemma p_277 : Nat.Prime 277 := by norm_num
private lemma p_281 : Nat.Prime 281 := by norm_num
private lemma p_283 : Nat.Prime 283 := by norm_num
private lemma p_293 : Nat.Prime 293 := by norm_num
private lemma p_313 : Nat.Prime 313 := by norm_num
private lemma p_331 : Nat.Prime 331 := by norm_num
private lemma p_337 : Nat.Prime 337 := by norm_num
private lemma p_353 : Nat.Prime 353 := by norm_num
private lemma p_359 : Nat.Prime 359 := by norm_num
private lemma p_367 : Nat.Prime 367 := by norm_num
private lemma p_379 : Nat.Prime 379 := by norm_num
private lemma p_397 : Nat.Prime 397 := by norm_num
private lemma p_401 : Nat.Prime 401 := by norm_num
private lemma p_419 : Nat.Prime 419 := by norm_num
private lemma p_433 : Nat.Prime 433 := by norm_num
private lemma p_449 : Nat.Prime 449 := by norm_num
set_option maxRecDepth 100000 in
private lemma p_503 : Nat.Prime 503 :=
  prime_of_lucas 503 5 [2, 251] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl <;> first | exact p_2 | exact p_251) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_521 : Nat.Prime 521 :=
  prime_of_lucas 521 3 [2, 2, 2, 5, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_13) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_547 : Nat.Prime 547 :=
  prime_of_lucas 547 2 [2, 3, 7, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_13) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_563 : Nat.Prime 563 :=
  prime_of_lucas 563 2 [2, 281] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl <;> first | exact p_2 | exact p_281) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_569 : Nat.Prime 569 :=
  prime_of_lucas 569 3 [2, 2, 2, 71] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_71) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_577 : Nat.Prime 577 :=
  prime_of_lucas 577 5 [2, 2, 2, 2, 2, 2, 3, 3] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_601 : Nat.Prime 601 :=
  prime_of_lucas 601 7 [2, 2, 2, 3, 5, 5] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_683 : Nat.Prime 683 :=
  prime_of_lucas 683 5 [2, 11, 31] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_11 | exact p_31) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_719 : Nat.Prime 719 :=
  prime_of_lucas 719 11 [2, 359] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl <;> first | exact p_2 | exact p_359) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_727 : Nat.Prime 727 :=
  prime_of_lucas 727 5 [2, 3, 11, 11] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_11) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_733 : Nat.Prime 733 :=
  prime_of_lucas 733 6 [2, 2, 3, 61] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_61) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_823 : Nat.Prime 823 :=
  prime_of_lucas 823 3 [2, 3, 137] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_137) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_859 : Nat.Prime 859 :=
  prime_of_lucas 859 2 [2, 3, 11, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_11 | exact p_13) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_941 : Nat.Prime 941 :=
  prime_of_lucas 941 2 [2, 2, 5, 47] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_47) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_967 : Nat.Prime 967 :=
  prime_of_lucas 967 5 [2, 3, 7, 23] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_23) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_971 : Nat.Prime 971 :=
  prime_of_lucas 971 6 [2, 5, 97] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_97) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1013 : Nat.Prime 1013 :=
  prime_of_lucas 1013 3 [2, 2, 11, 23] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_11 | exact p_23) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1063 : Nat.Prime 1063 :=
  prime_of_lucas 1063 3 [2, 3, 3, 59] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_59) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1103 : Nat.Prime 1103 :=
  prime_of_lucas 1103 5 [2, 19, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_19 | exact p_29) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1201 : Nat.Prime 1201 :=
  prime_of_lucas 1201 11 [2, 2, 2, 2, 3, 5, 5] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1217 : Nat.Prime 1217 :=
  prime_of_lucas 1217 3 [2, 2, 2, 2, 2, 2, 19] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_19) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1259 : Nat.Prime 1259 :=
  prime_of_lucas 1259 2 [2, 17, 37] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_17 | exact p_37) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1439 : Nat.Prime 1439 :=
  prime_of_lucas 1439 7 [2, 719] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl <;> first | exact p_2 | exact p_719) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1451 : Nat.Prime 1451 :=
  prime_of_lucas 1451 2 [2, 5, 5, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_29) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1567 : Nat.Prime 1567 :=
  prime_of_lucas 1567 3 [2, 3, 3, 3, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_29) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1571 : Nat.Prime 1571 :=
  prime_of_lucas 1571 2 [2, 5, 157] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_157) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1697 : Nat.Prime 1697 :=
  prime_of_lucas 1697 3 [2, 2, 2, 2, 2, 53] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_53) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1733 : Nat.Prime 1733 :=
  prime_of_lucas 1733 2 [2, 2, 433] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_433) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1861 : Nat.Prime 1861 :=
  prime_of_lucas 1861 2 [2, 2, 3, 5, 31] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_31) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1889 : Nat.Prime 1889 :=
  prime_of_lucas 1889 3 [2, 2, 2, 2, 2, 59] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_59) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1913 : Nat.Prime 1913 :=
  prime_of_lucas 1913 3 [2, 2, 2, 239] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_239) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2089 : Nat.Prime 2089 :=
  prime_of_lucas 2089 7 [2, 2, 2, 3, 3, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_29) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2113 : Nat.Prime 2113 :=
  prime_of_lucas 2113 5 [2, 2, 2, 2, 2, 2, 3, 11] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_11) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2203 : Nat.Prime 2203 :=
  prime_of_lucas 2203 5 [2, 3, 367] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_367) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2273 : Nat.Prime 2273 :=
  prime_of_lucas 2273 3 [2, 2, 2, 2, 2, 71] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_71) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2309 : Nat.Prime 2309 :=
  prime_of_lucas 2309 2 [2, 2, 577] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_577) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2339 : Nat.Prime 2339 :=
  prime_of_lucas 2339 2 [2, 7, 167] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_167) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2393 : Nat.Prime 2393 :=
  prime_of_lucas 2393 3 [2, 2, 2, 13, 23] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_13 | exact p_23) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2791 : Nat.Prime 2791 :=
  prime_of_lucas 2791 6 [2, 3, 3, 5, 31] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_31) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2833 : Nat.Prime 2833 :=
  prime_of_lucas 2833 5 [2, 2, 2, 2, 3, 59] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_59) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_3463 : Nat.Prime 3463 :=
  prime_of_lucas 3463 3 [2, 3, 577] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_577) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_3467 : Nat.Prime 3467 :=
  prime_of_lucas 3467 2 [2, 1733] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl <;> first | exact p_2 | exact p_1733) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_3697 : Nat.Prime 3697 :=
  prime_of_lucas 3697 5 [2, 2, 2, 2, 3, 7, 11] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_11) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_3823 : Nat.Prime 3823 :=
  prime_of_lucas 3823 3 [2, 3, 7, 7, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_13) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_4129 : Nat.Prime 4129 :=
  prime_of_lucas 4129 13 [2, 2, 2, 2, 2, 3, 43] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_43) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_4177 : Nat.Prime 4177 :=
  prime_of_lucas 4177 5 [2, 2, 2, 2, 3, 3, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_29) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_4217 : Nat.Prime 4217 :=
  prime_of_lucas 4217 3 [2, 2, 2, 17, 31] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_17 | exact p_31) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_4289 : Nat.Prime 4289 :=
  prime_of_lucas 4289 3 [2, 2, 2, 2, 2, 2, 67] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_67) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_5153 : Nat.Prime 5153 :=
  prime_of_lucas 5153 5 [2, 2, 2, 2, 2, 7, 23] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_23) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_5227 : Nat.Prime 5227 :=
  prime_of_lucas 5227 2 [2, 3, 13, 67] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_13 | exact p_67) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_5801 : Nat.Prime 5801 :=
  prime_of_lucas 5801 3 [2, 2, 2, 5, 5, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_29) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_6269 : Nat.Prime 6269 :=
  prime_of_lucas 6269 2 [2, 2, 1567] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_1567) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_6841 : Nat.Prime 6841 :=
  prime_of_lucas 6841 22 [2, 2, 2, 3, 3, 5, 19] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_19) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_7541 : Nat.Prime 7541 :=
  prime_of_lucas 7541 2 [2, 2, 5, 13, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_13 | exact p_29) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_8353 : Nat.Prime 8353 :=
  prime_of_lucas 8353 5 [2, 2, 2, 2, 2, 3, 3, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_29) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_8707 : Nat.Prime 8707 :=
  prime_of_lucas 8707 5 [2, 3, 1451] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_1451) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_8929 : Nat.Prime 8929 :=
  prime_of_lucas 8929 11 [2, 2, 2, 2, 2, 3, 3, 31] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_31) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_10243 : Nat.Prime 10243 :=
  prime_of_lucas 10243 7 [2, 3, 3, 569] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_569) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_10487 : Nat.Prime 10487 :=
  prime_of_lucas 10487 5 [2, 7, 7, 107] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_107) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_11131 : Nat.Prime 11131 :=
  prime_of_lucas 11131 2 [2, 3, 5, 7, 53] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_7 | exact p_53) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_11173 : Nat.Prime 11173 :=
  prime_of_lucas 11173 5 [2, 2, 3, 7, 7, 19] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_19) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_11621 : Nat.Prime 11621 :=
  prime_of_lucas 11621 2 [2, 2, 5, 7, 83] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_7 | exact p_83) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_13121 : Nat.Prime 13121 :=
  prime_of_lucas 13121 7 [2, 2, 2, 2, 2, 2, 5, 41] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_41) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_13151 : Nat.Prime 13151 :=
  prime_of_lucas 13151 13 [2, 5, 5, 263] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_263) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_13681 : Nat.Prime 13681 :=
  prime_of_lucas 13681 22 [2, 2, 2, 2, 3, 3, 5, 19] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_19) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_13709 : Nat.Prime 13709 :=
  prime_of_lucas 13709 2 [2, 2, 23, 149] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_23 | exact p_149) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_16747 : Nat.Prime 16747 :=
  prime_of_lucas 16747 2 [2, 3, 2791] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_2791) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_16829 : Nat.Prime 16829 :=
  prime_of_lucas 16829 2 [2, 2, 7, 601] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_601) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_16937 : Nat.Prime 16937 :=
  prime_of_lucas 16937 3 [2, 2, 2, 29, 73] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_29 | exact p_73) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_16943 : Nat.Prime 16943 :=
  prime_of_lucas 16943 5 [2, 43, 197] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_43 | exact p_197) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_17449 : Nat.Prime 17449 :=
  prime_of_lucas 17449 14 [2, 2, 2, 3, 727] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_727) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_18713 : Nat.Prime 18713 :=
  prime_of_lucas 18713 3 [2, 2, 2, 2339] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_2339) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_18773 : Nat.Prime 18773 :=
  prime_of_lucas 18773 2 [2, 2, 13, 19, 19] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_13 | exact p_19) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_27361 : Nat.Prime 27361 :=
  prime_of_lucas 27361 7 [2, 2, 2, 2, 2, 3, 3, 5, 19] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_19) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_27919 : Nat.Prime 27919 :=
  prime_of_lucas 27919 3 [2, 3, 3, 3, 11, 47] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_11 | exact p_47) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_30841 : Nat.Prime 30841 :=
  prime_of_lucas 30841 7 [2, 2, 2, 3, 5, 257] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_257) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_33629 : Nat.Prime 33629 :=
  prime_of_lucas 33629 2 [2, 2, 7, 1201] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_1201) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_33967 : Nat.Prime 33967 :=
  prime_of_lucas 33967 3 [2, 3, 3, 3, 17, 37] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_17 | exact p_37) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_50153 : Nat.Prime 50153 :=
  prime_of_lucas 50153 3 [2, 2, 2, 6269] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_6269) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_52673 : Nat.Prime 52673 :=
  prime_of_lucas 52673 3 [2, 2, 2, 2, 2, 2, 823] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_823) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_55837 : Nat.Prime 55837 :=
  prime_of_lucas 55837 5 [2, 2, 3, 3, 3, 11, 47] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_11 | exact p_47) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_59393 : Nat.Prime 59393 :=
  prime_of_lucas 59393 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_29) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_61681 : Nat.Prime 61681 :=
  prime_of_lucas 61681 29 [2, 2, 2, 2, 3, 5, 257] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_257) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_65537 : Nat.Prime 65537 :=
  prime_of_lucas 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_75041 : Nat.Prime 75041 :=
  prime_of_lucas 75041 3 [2, 2, 2, 2, 2, 5, 7, 67] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_7 | exact p_67) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_75403 : Nat.Prime 75403 :=
  prime_of_lucas 75403 3 [2, 3, 3, 59, 71] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_59 | exact p_71) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_75641 : Nat.Prime 75641 :=
  prime_of_lucas 75641 3 [2, 2, 2, 5, 31, 61] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_31 | exact p_61) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_78781 : Nat.Prime 78781 :=
  prime_of_lucas 78781 10 [2, 2, 3, 5, 13, 101] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_13 | exact p_101) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_80513 : Nat.Prime 80513 :=
  prime_of_lucas 80513 3 [2, 2, 2, 2, 2, 2, 2, 17, 37] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_17 | exact p_37) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_85607 : Nat.Prime 85607 :=
  prime_of_lucas 85607 5 [2, 23, 1861] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_23 | exact p_1861) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_114577 : Nat.Prime 114577 :=
  prime_of_lucas 114577 15 [2, 2, 2, 2, 3, 7, 11, 31] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_11 | exact p_31) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_114689 : Nat.Prime 114689 :=
  prime_of_lucas 114689 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_137089 : Nat.Prime 137089 :=
  prime_of_lucas 137089 11 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_17) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_170063 : Nat.Prime 170063 :=
  prime_of_lucas 170063 5 [2, 23, 3697] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_23 | exact p_3697) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_188107 : Nat.Prime 188107 :=
  prime_of_lucas 188107 3 [2, 3, 107, 293] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_107 | exact p_293) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_229153 : Nat.Prime 229153 :=
  prime_of_lucas 229153 15 [2, 2, 2, 2, 2, 3, 7, 11, 31] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_11 | exact p_31) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_252169 : Nat.Prime 252169 :=
  prime_of_lucas 252169 23 [2, 2, 2, 3, 7, 19, 79] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_19 | exact p_79) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_274177 : Nat.Prime 274177 :=
  prime_of_lucas 274177 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_17) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_290497 : Nat.Prime 290497 :=
  prime_of_lucas 290497 5 [2, 2, 2, 2, 2, 2, 3, 17, 89] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_17 | exact p_89) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_290657 : Nat.Prime 290657 :=
  prime_of_lucas 290657 3 [2, 2, 2, 2, 2, 31, 293] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_31 | exact p_293) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_291271 : Nat.Prime 291271 :=
  prime_of_lucas 291271 15 [2, 3, 5, 7, 19, 73] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_7 | exact p_19 | exact p_73) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_335021 : Nat.Prime 335021 :=
  prime_of_lucas 335021 2 [2, 2, 5, 7, 2393] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_7 | exact p_2393) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_354689 : Nat.Prime 354689 :=
  prime_of_lucas 354689 3 [2, 2, 2, 2, 2, 2, 2, 17, 163] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_17 | exact p_163) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_383521 : Nat.Prime 383521 :=
  prime_of_lucas 383521 11 [2, 2, 2, 2, 2, 3, 5, 17, 47] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_17 | exact p_47) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_504337 : Nat.Prime 504337 :=
  prime_of_lucas 504337 5 [2, 2, 2, 2, 3, 7, 19, 79] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_19 | exact p_79) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_518411 : Nat.Prime 518411 :=
  prime_of_lucas 518411 2 [2, 5, 47, 1103] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_47 | exact p_1103) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_553309 : Nat.Prime 553309 :=
  prime_of_lucas 553309 6 [2, 2, 3, 7, 7, 941] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_941) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_684857 : Nat.Prime 684857 :=
  prime_of_lucas 684857 3 [2, 2, 2, 85607] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_85607) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_752107 : Nat.Prime 752107 :=
  prime_of_lucas 752107 2 [2, 3, 103, 1217] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_103 | exact p_1217) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_782209 : Nat.Prime 782209 :=
  prime_of_lucas 782209 17 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 97] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_97) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_845309 : Nat.Prime 845309 :=
  prime_of_lucas 845309 2 [2, 2, 17, 31, 401] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_17 | exact p_31 | exact p_401) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_858001 : Nat.Prime 858001 :=
  prime_of_lucas 858001 17 [2, 2, 2, 2, 3, 5, 5, 5, 11, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_11 | exact p_13) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_974849 : Nat.Prime 974849 :=
  prime_of_lucas 974849 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 17] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_17) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1016581 : Nat.Prime 1016581 :=
  prime_of_lucas 1016581 2 [2, 2, 3, 5, 16943] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_16943) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1020379 : Nat.Prime 1020379 :=
  prime_of_lucas 1020379 3 [2, 3, 170063] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_170063) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1715533 : Nat.Prime 1715533 :=
  prime_of_lucas 1715533 11 [2, 2, 3, 7, 13, 1571] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_13 | exact p_1571) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1896229 : Nat.Prime 1896229 :=
  prime_of_lucas 1896229 2 [2, 2, 3, 3, 52673] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_52673) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2424833 : Nat.Prime 2424833 :=
  prime_of_lucas 2424833 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 37] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_37) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2732099 : Nat.Prime 2732099 :=
  prime_of_lucas 2732099 2 [2, 73, 18713] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_73 | exact p_18713) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2821517 : Nat.Prime 2821517 :=
  prime_of_lucas 2821517 2 [2, 2, 449, 1571] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_449 | exact p_1571) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_3308801 : Nat.Prime 3308801 :=
  prime_of_lucas 3308801 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 11, 47] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_11 | exact p_47) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_3350209 : Nat.Prime 3350209 :=
  prime_of_lucas 3350209 13 [2, 2, 2, 2, 2, 2, 3, 17449] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_17449) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_3495253 : Nat.Prime 3495253 :=
  prime_of_lucas 3495253 2 [2, 2, 3, 291271] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_291271) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_3653777 : Nat.Prime 3653777 :=
  prime_of_lucas 3653777 3 [2, 2, 2, 2, 7, 17, 19, 101] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_17 | exact p_19 | exact p_101) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_5613799 : Nat.Prime 5613799 :=
  prime_of_lucas 5613799 15 [2, 3, 179, 5227] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_179 | exact p_5227) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_6700417 : Nat.Prime 6700417 :=
  prime_of_lucas 6700417 5 [2, 2, 2, 2, 2, 2, 2, 3, 17449] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_17449) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_9959563 : Nat.Prime 9959563 :=
  prime_of_lucas 9959563 2 [2, 3, 3, 553309] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_553309) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_10589741 : Nat.Prime 10589741 :=
  prime_of_lucas 10589741 2 [2, 2, 5, 7, 75641] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_7 | exact p_75641) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_13631489 : Nat.Prime 13631489 :=
  prime_of_lucas 13631489 15 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_13) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_13981013 : Nat.Prime 13981013 :=
  prime_of_lucas 13981013 2 [2, 2, 3495253] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_3495253) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_15790321 : Nat.Prime 15790321 :=
  prime_of_lucas 15790321 19 [2, 2, 2, 2, 3, 3, 5, 7, 13, 241] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_7 | exact p_13 | exact p_241) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_25507121 : Nat.Prime 25507121 :=
  prime_of_lucas 25507121 3 [2, 2, 2, 2, 5, 19, 97, 173] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_19 | exact p_97 | exact p_173) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_27962027 : Nat.Prime 27962027 :=
  prime_of_lucas 27962027 2 [2, 13981013] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl <;> first | exact p_2 | exact p_13981013) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_45592577 : Nat.Prime 45592577 :=
  prime_of_lucas 45592577 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11131] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_11131) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_48795889 : Nat.Prime 48795889 :=
  prime_of_lucas 48795889 17 [2, 2, 2, 2, 3, 1016581] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_1016581) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_97591777 : Nat.Prime 97591777 :=
  prime_of_lucas 97591777 7 [2, 2, 2, 2, 2, 3, 1016581] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_1016581) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_167772161 : Nat.Prime 167772161 :=
  prime_of_lucas 167772161 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_603867617 : Nat.Prime 603867617 :=
  prime_of_lucas 603867617 3 [2, 2, 2, 2, 2, 11, 1715533] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_11 | exact p_1715533) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_611065913 : Nat.Prime 611065913 :=
  prime_of_lucas 611065913 3 [2, 2, 2, 1013, 75403] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_1013 | exact p_75403) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_825753601 : Nat.Prime 825753601 :=
  prime_of_lucas 825753601 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_7) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1214251009 : Nat.Prime 1214251009 :=
  prime_of_lucas 1214251009 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 193] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_193) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2139127681 : Nat.Prime 2139127681 :=
  prime_of_lucas 2139127681 14 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_17 | exact p_65537) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2931542417 : Nat.Prime 2931542417 :=
  prime_of_lucas 2931542417 3 [2, 2, 2, 2, 11, 1913, 8707] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_11 | exact p_1913 | exact p_8707) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2937316727 : Nat.Prime 2937316727 :=
  prime_of_lucas 2937316727 5 [2, 2833, 518411] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_2833 | exact p_518411) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_3853149761 : Nat.Prime 3853149761 :=
  prime_of_lucas 3853149761 6 [2, 2, 2, 2, 2, 2, 5, 719, 16747] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_719 | exact p_16747) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_4278255361 : Nat.Prime 4278255361 :=
  prime_of_lucas 4278255361 23 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_17 | exact p_65537) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_7658063953 : Nat.Prime 7658063953 :=
  prime_of_lucas 7658063953 10 [2, 2, 2, 2, 3, 7, 11, 61, 33967] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_11 | exact p_61 | exact p_33967) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_9661881871 : Nat.Prime 9661881871 :=
  prime_of_lucas 9661881871 11 [2, 3, 3, 5, 127, 845309] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_127 | exact p_845309) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_18533742247 : Nat.Prime 18533742247 :=
  prime_of_lucas 18533742247 6 [2, 3, 3, 3, 181, 1896229] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_181 | exact p_1896229) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_19676576999 : Nat.Prime 19676576999 :=
  prime_of_lucas 19676576999 7 [2, 13, 277, 2732099] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_13 | exact p_277 | exact p_2732099) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_70525124609 : Nat.Prime 70525124609 :=
  prime_of_lucas 70525124609 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 33629] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_33629) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_231828638827 : Nat.Prime 231828638827 :=
  prime_of_lucas 231828638827 3 [2, 3, 29, 139, 2273, 4217] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_29 | exact p_139 | exact p_2273 | exact p_4217) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2710954639361 : Nat.Prime 2710954639361 :=
  prime_of_lucas 2710954639361 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 752107] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_11 | exact p_752107) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2748779069441 : Nat.Prime 2748779069441 :=
  prime_of_lucas 2748779069441 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_4485296422913 : Nat.Prime 4485296422913 :=
  prime_of_lucas 4485296422913 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 503, 1063] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_503 | exact p_1063) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_6597069766657 : Nat.Prime 6597069766657 :=
  prime_of_lucas 6597069766657 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_12704513261569 : Nat.Prime 12704513261569 :=
  prime_of_lucas 12704513261569 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_17 | exact p_29) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_24517014940753 : Nat.Prime 24517014940753 :=
  prime_of_lucas 24517014940753 15 [2, 2, 2, 2, 3, 17, 19, 2309, 684857] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_17 | exact p_19 | exact p_2309 | exact p_684857) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_25409026523137 : Nat.Prime 25409026523137 :=
  prime_of_lucas 25409026523137 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_17 | exact p_29) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_31065037602817 : Nat.Prime 31065037602817 :=
  prime_of_lucas 31065037602817 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 2821517] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_2821517) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_46179488366593 : Nat.Prime 46179488366593 :=
  prime_of_lucas 46179488366593 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_116503103764643 : Nat.Prime 116503103764643 :=
  prime_of_lucas 116503103764643 2 [2, 7, 449, 18533742247] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_449 | exact p_18533742247) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_206487726925483 : Nat.Prime 206487726925483 :=
  prime_of_lucas 206487726925483 2 [2, 3, 3, 18773, 611065913] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_18773 | exact p_611065913) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_643620696810643 : Nat.Prime 643620696810643 :=
  prime_of_lucas 643620696810643 2 [2, 3, 3, 127, 50153, 5613799] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_127 | exact p_50153 | exact p_5613799) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1238926361552897 : Nat.Prime 1238926361552897 :=
  prime_of_lucas 1238926361552897 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 157, 3853149761] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_157 | exact p_3853149761) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_59649589127497217 : Nat.Prime 59649589127497217 :=
  prime_of_lucas 59649589127497217 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 116503103764643] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_116503103764643) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_761145015334071629 : Nat.Prime 761145015334071629 :=
  prime_of_lucas 761145015334071629 2 [2, 2, 13, 1439, 3463, 2937316727] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_13 | exact p_1439 | exact p_3463 | exact p_2937316727) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_8717008205877092841673 : Nat.Prime 8717008205877092841673 :=
  prime_of_lucas 8717008205877092841673 10 [2, 2, 2, 3, 3, 188107, 643620696810643] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_188107 | exact p_643620696810643) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_291280009243618888211558641 : Nat.Prime 291280009243618888211558641 :=
  prime_of_lucas 291280009243618888211558641 17 [2, 2, 2, 2, 3, 5, 23, 89, 353, 397, 683, 2113, 2931542417] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_23 | exact p_89 | exact p_353 | exact p_397 | exact p_683 | exact p_2113 | exact p_2931542417) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 :=
  prime_of_lucas 116928085873074369829035993834596371340386703423373313 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 9959563, 761145015334071629, 8717008205877092841673] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_9959563 | exact p_761145015334071629 | exact p_8717008205877092841673) rfl rfl

private lemma sqMod_w_65537_4 : 65537 ∣ 2 ^ (2 ^ 4) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_17_2 : 17 ∣ 2 ^ (2 ^ 2) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_257_3 : 257 ∣ 2 ^ (2 ^ 3) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_6700417_5 : 6700417 ∣ 2 ^ (2 ^ 5) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_274177_6 : 274177 ∣ 2 ^ (2 ^ 6) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_59649589127497217_7 : 59649589127497217 ∣ 2 ^ (2 ^ 7) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_1238926361552897_8 : 1238926361552897 ∣ 2 ^ (2 ^ 8) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_2424833_9 : 2424833 ∣ 2 ^ (2 ^ 9) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_45592577_10 : 45592577 ∣ 2 ^ (2 ^ 10) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_974849_11 : 974849 ∣ 2 ^ (2 ^ 11) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_114689_12 : 114689 ∣ 2 ^ (2 ^ 12) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_2710954639361_13 : 2710954639361 ∣ 2 ^ (2 ^ 13) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_116928085873074369829035993834596371340386703423373313_14 : 116928085873074369829035993834596371340386703423373313 ∣ 2 ^ (2 ^ 14) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_1214251009_15 : 1214251009 ∣ 2 ^ (2 ^ 15) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_825753601_16 : 825753601 ∣ 2 ^ (2 ^ 16) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_31065037602817_17 : 31065037602817 ∣ 2 ^ (2 ^ 17) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_13631489_18 : 13631489 ∣ 2 ^ (2 ^ 18) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_70525124609_19 : 70525124609 ∣ 2 ^ (2 ^ 19) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_4485296422913_21 : 4485296422913 ∣ 2 ^ (2 ^ 21) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_167772161_23 : 167772161 ∣ 2 ^ (2 ^ 23) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_25409026523137_32 : 25409026523137 ∣ 2 ^ (2 ^ 32) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_2748779069441_36 : 2748779069441 ∣ 2 ^ (2 ^ 36) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_6597069766657_38 : 6597069766657 ∣ 2 ^ (2 ^ 38) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl
private lemma sqMod_w_46179488366593_39 : 46179488366593 ∣ 2 ^ (2 ^ 39) + 1 :=
  sqMod_dvd_two_pow_add_one (by decide) rfl

private lemma dvd_w_257_8_1 : 257 ∣ 2 ^ (8 * 1) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_17_4_1 : 17 ∣ 2 ^ (4 * 1) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_1697_8_53 : 1697 ∣ 2 ^ (8 * 53) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_257_8_53 : 257 ∣ 2 ^ (8 * 53) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_241_4_3 : 241 ∣ 2 ^ (4 * 3) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_61681_4_5 : 61681 ∣ 2 ^ (4 * 5) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_15790321_4_7 : 15790321 ∣ 2 ^ (4 * 7) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_2931542417_4_11 : 2931542417 ∣ 2 ^ (4 * 11) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_858001_4_13 : 858001 ∣ 2 ^ (4 * 13) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_354689_4_17 : 354689 ∣ 2 ^ (4 * 17) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_24517014940753_4_19 : 24517014940753 ∣ 2 ^ (4 * 19) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_291280009243618888211558641_4_23 : 291280009243618888211558641 ∣ 2 ^ (4 * 23) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_59393_4_29 : 59393 ∣ 2 ^ (4 * 29) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_290657_4_31 : 290657 ∣ 2 ^ (4 * 31) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_13121_4_41 : 13121 ∣ 2 ^ (4 * 41) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_1889_4_59 : 1889 ∣ 2 ^ (4 * 59) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_75041_4_67 : 75041 ∣ 2 ^ (4 * 67) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_2273_4_71 : 2273 ∣ 2 ^ (4 * 71) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_504337_4_79 : 504337 ∣ 2 ^ (4 * 79) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_25507121_4_97 : 25507121 ∣ 2 ^ (4 * 97) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_97_8_3 : 97 ∣ 2 ^ (8 * 3) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_4278255361_8_5 : 4278255361 ∣ 2 ^ (8 * 5) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_5153_8_7 : 5153 ∣ 2 ^ (8 * 7) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_229153_8_11 : 229153 ∣ 2 ^ (8 * 11) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_383521_8_17 : 383521 ∣ 2 ^ (8 * 17) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_27361_8_19 : 27361 ∣ 2 ^ (8 * 19) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_8353_8_29 : 8353 ∣ 2 ^ (8 * 29) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_8929_8_31 : 8929 ∣ 2 ^ (8 * 31) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_80513_8_37 : 80513 ∣ 2 ^ (8 * 37) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_4129_8_43 : 4129 ∣ 2 ^ (8 * 43) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_3308801_8_47 : 3308801 ∣ 2 ^ (8 * 47) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_4289_8_67 : 4289 ∣ 2 ^ (8 * 67) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_290497_8_89 : 290497 ∣ 2 ^ (8 * 89) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_782209_8_97 : 782209 ∣ 2 ^ (8 * 97) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl

end PrimalityAndModular

section StructuralLemmas

private lemma two_pow_add_one_dvd_of_odd_mul {m k : ℕ} (hk : Odd k) :
    2 ^ m + 1 ∣ 2 ^ (m * k) + 1 := by
  have hcast : ((2 ^ (m * k) + 1 : ℕ) : ZMod (2 ^ m + 1)) = 0 := by
    have hneg : ((2 ^ m : ℕ) : ZMod (2 ^ m + 1)) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      have h0 : (((2 ^ m + 1 : ℕ) : ZMod (2 ^ m + 1))) = 0 := ZMod.natCast_self (2 ^ m + 1)
      rw [Nat.cast_add, Nat.cast_one] at h0
      exact h0
    calc ((2 ^ (m * k) + 1 : ℕ) : ZMod (2 ^ m + 1))
        = (((2 ^ m : ℕ) : ZMod (2 ^ m + 1)) ^ k + 1) := by
            rw [pow_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      _ = (-1 : ZMod (2 ^ m + 1)) ^ k + 1 := by rw [hneg]
      _ = -1 + 1 := by rw [hk.neg_one_pow]
      _ = 0 := neg_add_cancel 1
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

private lemma mem_P_of_dvd_two_pow_add_one {a m k q : ℕ} {P : Finset ℕ}
    (ha : a = m * k) (hk : Odd k)
    (hP : ∀ p ∈ P, p.Prime)
    (hseed : 2 ^ a + 1 ∣ ∏ p ∈ P, p)
    (hq : q.Prime) (hqm : q ∣ 2 ^ m + 1) :
    q ∈ P := by
  have hpow_dvd : 2 ^ m + 1 ∣ 2 ^ a + 1 := by
    rw [ha]
    exact two_pow_add_one_dvd_of_odd_mul hk
  have hq_prod : q ∣ ∏ p ∈ P, p := dvd_trans (dvd_trans hqm hpow_dvd) hseed
  obtain ⟨p, hp_mem, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hq_prod
  exact ((Nat.prime_dvd_prime_iff_eq hq (hP p hp_mem)).mp hqp).symm ▸ hp_mem

private lemma mem_P_of_dvd_add_one {a q r : ℕ} {P : Finset ℕ}
    (hbal : (2 ^ a + 1) * (∏ p ∈ P, ordCompl[2] (p + 1)) = 243 * (∏ p ∈ P, p))
    (hP : ∀ p ∈ P, p.Prime)
    (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hrd : r ∣ q + 1) :
    r ∈ P := by
  have hcop2 : Nat.Coprime r (2 ^ ((q + 1).factorization 2)) :=
    (hr.coprime_iff_not_dvd.mpr fun hdiv =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdiv)).pow_right _
  have hsplit : 2 ^ ((q + 1).factorization 2) * ordCompl[2] (q + 1) = q + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
  have hr_ord : r ∣ ordCompl[2] (q + 1) := by
    rw [← hsplit] at hrd
    exact hcop2.dvd_of_dvd_mul_left hrd
  have hr_lhs : r ∣ (2 ^ a + 1) * ∏ p ∈ P, ordCompl[2] (p + 1) :=
    dvd_mul_of_dvd_right (dvd_trans hr_ord (Finset.dvd_prod_of_mem (fun p => ordCompl[2] (p + 1)) hq)) _
  have hr_rhs : r ∣ 243 * ∏ p ∈ P, p := hbal ▸ hr_lhs
  have hcop243 : Nat.Coprime r 243 := by
    have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
    rw [h243]
    exact (hr.coprime_iff_not_dvd.mpr fun hdiv =>
      hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hdiv)).pow_right 5
  have hr_prod : r ∣ ∏ p ∈ P, p := hcop243.dvd_of_dvd_mul_left hr_rhs
  obtain ⟨p, hp_mem, hrp⟩ := (hr.prime.dvd_finsetProd_iff _).mp hr_prod
  exact ((Nat.prime_dvd_prime_iff_eq hr (hP p hp_mem)).mp hrp).symm ▸ hp_mem

private lemma contra_of_forb_mem {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    {f : ℕ} (hf_mem : f ∈ P) (hf_forb : f ∈ ({23, 137, 547} : Finset ℕ)) : False :=
  (hP f hf_mem).2.2.2 hf_forb

private lemma contra_of_sq_dvd_add_one {a q r : ℕ} {P : Finset ℕ}
    (hbal : (2 ^ a + 1) * (∏ p ∈ P, ordCompl[2] (p + 1)) = 243 * (∏ p ∈ P, p))
    (hP : ∀ p ∈ P, p.Prime)
    (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hrsq : r ^ 2 ∣ q + 1) :
    False := by
  have hcop2 : Nat.Coprime (r ^ 2) (2 ^ ((q + 1).factorization 2)) :=
    ((hr.coprime_iff_not_dvd.mpr fun hdiv =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdiv)).pow_right _).pow_left 2
  have hsplit : 2 ^ ((q + 1).factorization 2) * ordCompl[2] (q + 1) = q + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
  have hr_ord : r ^ 2 ∣ ordCompl[2] (q + 1) := by
    rw [← hsplit] at hrsq
    exact hcop2.dvd_of_dvd_mul_left hrsq
  have hr_lhs : r ^ 2 ∣ (2 ^ a + 1) * ∏ p ∈ P, ordCompl[2] (p + 1) :=
    dvd_mul_of_dvd_right (dvd_trans hr_ord (Finset.dvd_prod_of_mem (fun p => ordCompl[2] (p + 1)) hq)) _
  have hr_rhs : r ^ 2 ∣ 243 * ∏ p ∈ P, p := hbal ▸ hr_lhs
  have hcop243 : Nat.Coprime (r ^ 2) 243 := by
    have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
    rw [h243]
    exact ((hr.coprime_iff_not_dvd.mpr fun hdiv =>
      hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hdiv)).pow_right 5).pow_left 2
  have hr_prod : r * r ∣ ∏ p ∈ P, p := by
    simpa [sq] using hcop243.dvd_of_dvd_mul_left hr_rhs
  have hsq : Squarefree (∏ p ∈ P, p) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.squarefree_prod_primes P hP
  exact hr.ne_one (Nat.isUnit_iff.mp (hsq r hr_prod))

private lemma contra_of_collision {a q1 q2 r : ℕ} {P : Finset ℕ}
    (hbal : (2 ^ a + 1) * (∏ p ∈ P, ordCompl[2] (p + 1)) = 243 * (∏ p ∈ P, p))
    (hP : ∀ p ∈ P, p.Prime)
    (hq1 : q1 ∈ P) (hq2 : q2 ∈ P) (hne : q1 ≠ q2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (h1 : r ∣ q1 + 1) (h2 : r ∣ q2 + 1) :
    False := by
  have hcop2 : ∀ q : ℕ, Nat.Coprime r (2 ^ ((q + 1).factorization 2)) := fun q =>
    (hr.coprime_iff_not_dvd.mpr fun hdiv =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdiv)).pow_right _
  have hr_o1 : r ∣ ordCompl[2] (q1 + 1) := by
    have hsp := Nat.ordProj_mul_ordCompl_eq_self (q1 + 1) 2
    rw [← hsp] at h1
    exact (hcop2 q1).dvd_of_dvd_mul_left h1
  have hr_o2 : r ∣ ordCompl[2] (q2 + 1) := by
    have hsp := Nat.ordProj_mul_ordCompl_eq_self (q2 + 1) 2
    rw [← hsp] at h2
    exact (hcop2 q2).dvd_of_dvd_mul_left h2
  have hq2_er : q2 ∈ P.erase q1 := Finset.mem_erase.mpr ⟨hne.symm, hq2⟩
  have hprod_split : ∏ p ∈ P, ordCompl[2] (p + 1) =
      ordCompl[2] (q1 + 1) * ordCompl[2] (q2 + 1) * ∏ p ∈ (P.erase q1).erase q2, ordCompl[2] (p + 1) := by
    rw [← Finset.mul_prod_erase P (fun p => ordCompl[2] (p + 1)) hq1,
      ← Finset.mul_prod_erase (P.erase q1) (fun p => ordCompl[2] (p + 1)) hq2_er, mul_assoc]
  have hr_p : r * r ∣ ∏ p ∈ P, ordCompl[2] (p + 1) := by
    rw [hprod_split]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hr_o1 hr_o2) _
  have hr_rhs : r * r ∣ 243 * ∏ p ∈ P, p := hbal ▸ dvd_mul_of_dvd_right hr_p _
  have hcop243 : Nat.Coprime (r * r) 243 := by
    have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
    rw [h243]
    have h3 := (hr.coprime_iff_not_dvd.mpr fun hdiv =>
      hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hdiv)).pow_right 5
    exact h3.mul_left h3
  have hr_prod : r * r ∣ ∏ p ∈ P, p := hcop243.dvd_of_dvd_mul_left hr_rhs
  have hsq : Squarefree (∏ p ∈ P, p) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.squarefree_prod_primes P hP
  exact hr.ne_one (Nat.isUnit_iff.mp (hsq r hr_prod))

private lemma sum_v3_eq_five {a : ℕ} {P : Finset ℕ}
    (ha8 : 8 ≤ a) (hev : Even a)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 3)
    (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) :
    ∑ q ∈ P, (q + 1).factorization 3 = 5 := by
  have hmod3 := OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.two_pow_mod_three_of_even hev
  have hnot3_pow : ¬ 3 ∣ 2 ^ a + 1 := fun h => by
    have hm : (2 ^ a + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    omega
  have hpow_ne : 2 ^ a + 1 ≠ 0 := by omega
  have hsplit : (∏ q ∈ P, 2 ^ ((q + 1).factorization 2)) * (∏ q ∈ P, ordCompl[2] (q + 1)) =
      ∏ q ∈ P, (q + 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
  have heq_mul : (2 ^ a + 1) * (∏ q ∈ P, (q + 1)) =
      (243 * (∏ q ∈ P, q)) * (∏ q ∈ P, 2 ^ ((q + 1).factorization 2)) := by
    calc (2 ^ a + 1) * (∏ q ∈ P, (q + 1))
        = (2 ^ a + 1) * ((∏ q ∈ P, ordCompl[2] (q + 1)) * (∏ q ∈ P, 2 ^ ((q + 1).factorization 2))) := by
            rw [mul_comm (∏ q ∈ P, ordCompl[2] (q + 1)), hsplit]
      _ = ((2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1))) * (∏ q ∈ P, 2 ^ ((q + 1).factorization 2)) := by ring
      _ = (243 * (∏ q ∈ P, q)) * (∏ q ∈ P, 2 ^ ((q + 1).factorization 2)) := by rw [hbal]
  have hP1_ne : ∏ q ∈ P, (q + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hP_ne : ∏ q ∈ P, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hP q hq).1.ne_zero
  have hpow2_ne : ∏ q ∈ P, 2 ^ ((q + 1).factorization 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by decide)
  have h243P_ne : 243 * (∏ q ∈ P, q) ≠ 0 := mul_ne_zero (by decide) hP_ne
  have hfac := congrArg (fun n : ℕ => n.factorization 3) heq_mul
  rw [Nat.factorization_mul hpow_ne hP1_ne, Nat.factorization_mul h243P_ne hpow2_ne,
    Nat.factorization_mul (by decide : 243 ≠ 0) hP_ne, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot3_pow, zero_add] at hfac
  have h243_fac : (243 : ℕ).factorization 3 = 5 := by
    have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
    rw [h243, Nat.prime_three.factorization_pow, Finsupp.single_eq_same]
  have hP_fac : (∏ q ∈ P, q).factorization 3 = 0 := by
    rw [Nat.factorization_prod (fun q hq => (hP q hq).1.ne_zero), Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun q hq => Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
    exact (hP q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp hd).symm
  have hpow2_fac : (∏ q ∈ P, 2 ^ ((q + 1).factorization 2)).factorization 3 = 0 := by
    rw [Nat.factorization_prod (fun _ _ => pow_ne_zero _ (by decide)), Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun q _ => Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  rw [h243_fac, hP_fac, hpow2_fac, add_zero, add_zero] at hfac
  rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply] at hfac
  exact hfac

private lemma not_dvd_two_pow_even_add_one_of_mod4_three {m q : ℕ}
    (hm : Even m) (hq : q.Prime) (hq4 : q % 4 = 3) : ¬ q ∣ 2 ^ m + 1 := by
  intro hd
  obtain ⟨k, hk⟩ := hm
  have : Fact q.Prime := ⟨hq⟩
  have h0 : ((2 ^ m + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at h0
  have hsq : ((2 : ZMod q) ^ k) ^ 2 = -1 := by
    have h2 : (2 : ZMod q) ^ m = ((2 : ZMod q) ^ k) ^ 2 := by
      rw [hk, ← two_mul, mul_comm, pow_mul]
    rw [← h2]
    exact eq_neg_of_add_eq_zero_left h0
  have hex : IsSquare (-1 : ZMod q) := ⟨(2 : ZMod q) ^ k, by rw [← sq, hsq]⟩
  have hmod1 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hex
  exact hmod1 hq4

private lemma prime_dvd_two_pow_even_add_one_mod {r u q : ℕ} (hr1 : 1 ≤ r) (hu : Odd u)
    (hq : q.Prime) (hdvd : q ∣ 2 ^ (2 ^ r * u) + 1) :
    q % 2 ^ (r + 1) = 1 := by
  have hq2 : q ≠ 2 := by
    intro h
    subst h
    have hpos : 1 ≤ 2 ^ r * u := Nat.mul_pos Nat.one_le_two_pow hu.pos
    have hmod : (2 ^ (2 ^ r * u) + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [show 2 ^ r * u = (2 ^ r * u - 1) + 1 by omega, pow_succ] at hmod
    omega
  have : Fact q.Prime := ⟨hq⟩
  have h2nz : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hq_2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    exact hq2 ((Nat.dvd_prime Nat.prime_two).mp hq_2 |>.resolve_left hq.ne_one)
  let x : ZMod q := (2 : ZMod q) ^ u
  have hx_pow : x ^ (2 ^ r) = -1 := by
    have h0 : ((2 ^ (2 ^ r * u) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at h0
    dsimp [x]
    rw [← pow_mul, mul_comm u (2 ^ r)]
    exact eq_neg_of_add_eq_zero_left h0
  have hx_not1 : x ^ (2 ^ r) ≠ 1 := by
    rw [hx_pow]
    intro hbad
    apply h2nz
    have htwo : (2 : ZMod q) = 0 := by linear_combination -hbad
    exact htwo
  have hx_lim : x ^ (2 ^ (r + 1)) = 1 := by
    rw [pow_succ 2 r, pow_mul, hx_pow]
    norm_num
  have hord := orderOf_eq_prime_pow (x := x) (p := 2) (n := r) hx_not1 hx_lim
  have hxnz : x ≠ 0 := pow_ne_zero u h2nz
  have hdvd_card := ZMod.orderOf_dvd_card_sub_one hxnz
  rw [hord] at hdvd_card
  obtain ⟨t, ht⟩ := hdvd_card
  have hq1 : 1 ≤ q := hq.pos
  have hpow4 : 4 ≤ 2 ^ (r + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (r + 1) := pow_le_pow_right₀ (by decide) (by omega)
  have hq_eq : q = 2 ^ (r + 1) * t + 1 := by omega
  rw [hq_eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

private lemma prod_mod_three_eq_one (L : List ℕ) (hL : ∀ p ∈ L, p % 3 = 1) : L.prod % 3 = 1 := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    have hp := hL p (by simp)
    have hps := ih (fun q hq => hL q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hps]

private lemma exists_prime_dvd_mod3_eq_two {n : ℕ} (hn : n % 3 = 2) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra hnone
  push Not at hnone
  have hn0 : n ≠ 0 := by omega
  have hnot3 : ¬ 3 ∣ n := by omega
  have hL : ∀ p ∈ n.primeFactorsList, p % 3 = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactorsList hp
    have hp3 : p ≠ 3 := fun h => hnot3 (h ▸ hpn)
    have hp_mod0 : p % 3 ≠ 0 := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have hp_mod2 : p % 3 ≠ 2 := hnone p hpp hpn
    omega
  have hmod1 : n.primeFactorsList.prod % 3 = 1 := prod_mod_three_eq_one _ hL
  rw [Nat.prod_primeFactorsList hn0] at hmod1
  omega

private lemma ordCompl_two_odd (a : ℕ) (ha : a ≠ 0) : Odd (ordCompl[2] a) :=
  Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two ha))

private lemma exists_two_pow_odd_of_four_dvd {a : ℕ} (ha8 : 8 ≤ a) (h4 : 4 ∣ a) :
    ∃ r u : ℕ, 2 ≤ r ∧ Odd u ∧ a = 2 ^ r * u := by
  refine ⟨a.factorization 2, ordCompl[2] a, ?_, ordCompl_two_odd a (by omega), (Nat.ordProj_mul_ordCompl_eq_self a 2).symm⟩
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h4)

end StructuralLemmas
section FermatKills
private lemma kill_fermat_5 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 5 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 6700417 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_6700417 sqMod_w_6700417_5
  have h_c1_0 : 6700417 ∈ P := hinit
  have h_c2_0 : 6700417 ∈ P := hinit
  have h_c1_1 : 3350209 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_0 p_3350209 (by decide) (by decide) (by norm_num)
  have h_c2_1 : 3350209 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_3350209 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 335021 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_335021 (by decide) (by decide) (by norm_num)
  have h_c2_3 : 55837 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_2 p_55837 (by decide) (by decide) (by norm_num)
  have h_c2_4 : 27919 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_3 p_27919 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_1 h_c2_4 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_fermat_6 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 6 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 274177 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_274177 sqMod_w_274177_6
  have h_c1_0 : 274177 ∈ P := hinit
  have h_c2_0 : 274177 ∈ P := hinit
  have h_c1_1 : 137089 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_0 p_137089 (by decide) (by decide) (by norm_num)
  have h_c2_1 : 137089 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_137089 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 13709 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_13709 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_1 h_c2_2 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_fermat_7 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 7 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 59649589127497217 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_59649589127497217 sqMod_w_59649589127497217_7
  have h_59649589127497217_0 : 59649589127497217 ∈ P := hinit
  have h_59649589127497217_1 : 733 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_59649589127497217_0 p_733 (by decide) (by decide) (by norm_num)
  have h_59649589127497217_2 : 367 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_59649589127497217_1 p_367 (by decide) (by decide) (by norm_num)
  have h_59649589127497217_3 : 23 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_59649589127497217_2 p_23 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP h_59649589127497217_3 (by simp)

private lemma kill_fermat_8 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 8 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 1238926361552897 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_1238926361552897 sqMod_w_1238926361552897_8
  have h_1238926361552897_0 : 1238926361552897 ∈ P := hinit
  have h_1238926361552897_1 : 206487726925483 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_1238926361552897_0 p_206487726925483 (by decide) (by decide) (by norm_num)
  have h_1238926361552897_2 : 11621 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_1238926361552897_1 p_11621 (by decide) (by decide) (by norm_num)
  have h_1238926361552897_3 : 149 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_1238926361552897_2 p_149 (by decide) (by decide) (by norm_num)
  exact contra_of_sq_dvd_add_one hbal hP_pr h_1238926361552897_3 p_5 (by decide) (by decide) (by norm_num)

private lemma kill_fermat_9 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 9 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 2424833 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_2424833 sqMod_w_2424833_9
  have hv3 : ∑ q ∈ P, (q + 1).factorization 3 = 5 := sum_v3_eq_five ha8 hev (fun q hq => ⟨(hP q hq).1, (hP q hq).2.2.1⟩) hbal
  have h_v0_0 : 2424833 ∈ P := hinit
  have hv_le_2424833 : 2 ≤ (2424833 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v1_0 : 2424833 ∈ P := hinit
  have h_v1_1 : 107 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v1_0 p_107 (by decide) (by decide) (by norm_num)
  have hv_le_107 : 3 ≤ (107 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v2_0 : 2424833 ∈ P := hinit
  have h_v2_1 : 1259 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v2_0 p_1259 (by decide) (by decide) (by norm_num)
  have hv_le_1259 : 2 ≤ (1259 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hsub : ({2424833, 107, 1259} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h_v0_0
    · exact h_v1_1
    · exact h_v2_1
  have hle : ∑ q ∈ ({2424833, 107, 1259} : Finset ℕ), (q + 1).factorization 3 ≤ ∑ q ∈ P, (q + 1).factorization 3 := Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  omega

private lemma kill_fermat_10 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 10 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 45592577 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_45592577 sqMod_w_45592577_10
  have h_45592577_0 : 45592577 ∈ P := hinit
  have h_45592577_1 : 23 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_45592577_0 p_23 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP h_45592577_1 (by simp)

private lemma kill_fermat_11 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 11 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 974849 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_974849 sqMod_w_974849_11
  have h_974849_0 : 974849 ∈ P := hinit
  exact contra_of_sq_dvd_add_one hbal hP_pr h_974849_0 p_5 (by decide) (by decide) (by norm_num)

private lemma kill_fermat_12 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 12 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 114689 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_114689 sqMod_w_114689_12
  have h_c1_0 : 114689 ∈ P := hinit
  have h_c2_0 : 114689 ∈ P := hinit
  have h_c2_1 : 3823 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_3823 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 239 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_239 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_2 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_fermat_13 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 13 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 2710954639361 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_2710954639361 sqMod_w_2710954639361_13
  have h_c1_0 : 2710954639361 ∈ P := hinit
  have h_c2_0 : 2710954639361 ∈ P := hinit
  have h_c1_1 : 59 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_0 p_59 (by decide) (by decide) (by norm_num)
  have h_c2_1 : 7658063953 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_7658063953 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 313 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_313 (by decide) (by decide) (by norm_num)
  have h_c2_3 : 157 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_2 p_157 (by decide) (by decide) (by norm_num)
  have h_c2_4 : 79 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_3 p_79 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_1 h_c2_4 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_fermat_14 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 14 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 116928085873074369829035993834596371340386703423373313 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_116928085873074369829035993834596371340386703423373313 sqMod_w_116928085873074369829035993834596371340386703423373313_14
  have h_116928085873074369829035993834596371340386703423373313_0 : 116928085873074369829035993834596371340386703423373313 ∈ P := hinit
  have h_116928085873074369829035993834596371340386703423373313_1 : 9661881871 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_116928085873074369829035993834596371340386703423373313_0 p_9661881871 (by decide) (by decide) (by norm_num)
  have h_116928085873074369829035993834596371340386703423373313_2 : 603867617 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_116928085873074369829035993834596371340386703423373313_1 p_603867617 (by decide) (by decide) (by norm_num)
  have h_116928085873074369829035993834596371340386703423373313_3 : 13151 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_116928085873074369829035993834596371340386703423373313_2 p_13151 (by decide) (by decide) (by norm_num)
  have h_116928085873074369829035993834596371340386703423373313_4 : 137 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_116928085873074369829035993834596371340386703423373313_3 p_137 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP h_116928085873074369829035993834596371340386703423373313_4 (by simp)

private lemma kill_fermat_15 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 15 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 1214251009 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_1214251009 sqMod_w_1214251009_15
  have h_c1_0 : 1214251009 ∈ P := hinit
  have h_c2_0 : 1214251009 ∈ P := hinit
  have h_c2_1 : 1020379 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_1020379 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_1 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_fermat_16 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 16 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 825753601 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_825753601 sqMod_w_825753601_16
  have h_825753601_0 : 825753601 ∈ P := hinit
  have h_825753601_1 : 3653777 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_825753601_0 p_3653777 (by decide) (by decide) (by norm_num)
  have h_825753601_2 : 149 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_825753601_1 p_149 (by decide) (by decide) (by norm_num)
  exact contra_of_sq_dvd_add_one hbal hP_pr h_825753601_2 p_5 (by decide) (by decide) (by norm_num)

private lemma kill_fermat_17 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 17 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 31065037602817 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_31065037602817 sqMod_w_31065037602817_17
  have h_31065037602817_0 : 31065037602817 ∈ P := hinit
  have h_31065037602817_1 : 231828638827 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_31065037602817_0 p_231828638827 (by decide) (by decide) (by norm_num)
  have h_31065037602817_2 : 23 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_31065037602817_1 p_23 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP h_31065037602817_2 (by simp)

private lemma kill_fermat_18 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 18 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 13631489 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_13631489 sqMod_w_13631489_18
  have h_c1_0 : 13631489 ∈ P := hinit
  have h_c2_0 : 13631489 ∈ P := hinit
  have h_c2_1 : 16829 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_16829 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_1 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_fermat_19 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 19 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 70525124609 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_70525124609 sqMod_w_70525124609_19
  have h_70525124609_0 : 70525124609 ∈ P := hinit
  have h_70525124609_1 : 3467 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_70525124609_0 p_3467 (by decide) (by decide) (by norm_num)
  exact contra_of_sq_dvd_add_one hbal hP_pr h_70525124609_1 p_17 (by decide) (by decide) (by norm_num)

private lemma kill_fermat_21 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 21 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 4485296422913 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_4485296422913 sqMod_w_4485296422913_21
  have h_4485296422913_0 : 4485296422913 ∈ P := hinit
  have h_4485296422913_1 : 10487 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_4485296422913_0 p_10487 (by decide) (by decide) (by norm_num)
  have h_4485296422913_2 : 23 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_4485296422913_1 p_23 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP h_4485296422913_2 (by simp)

private lemma kill_fermat_23 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 23 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 167772161 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_167772161 sqMod_w_167772161_23
  have h_c1_0 : 167772161 ∈ P := hinit
  have h_c2_0 : 167772161 ∈ P := hinit
  have h_c1_1 : 27962027 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_0 p_27962027 (by decide) (by decide) (by norm_num)
  have h_c1_2 : 103 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_1 p_103 (by decide) (by decide) (by norm_num)
  have h_c1_3 : 13 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_2 p_13 (by decide) (by decide) (by norm_num)
  have h_c2_1 : 27962027 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_27962027 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 7541 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_7541 (by decide) (by decide) (by norm_num)
  have h_c2_3 : 419 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_2 p_419 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_3 h_c2_3 (by decide) p_7 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_fermat_32 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 32 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 25409026523137 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_25409026523137 sqMod_w_25409026523137_32
  have h_c1_0 : 25409026523137 ∈ P := hinit
  have h_c2_0 : 25409026523137 ∈ P := hinit
  have h_c1_1 : 12704513261569 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_0 p_12704513261569 (by decide) (by decide) (by norm_num)
  have h_c1_2 : 13 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_1 p_13 (by decide) (by decide) (by norm_num)
  have h_c2_1 : 12704513261569 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_12704513261569 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 167 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_167 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_2 h_c2_2 (by decide) p_7 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_fermat_36 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 36 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 2748779069441 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_2748779069441 sqMod_w_2748779069441_36
  have h_2748779069441_0 : 2748779069441 ∈ P := hinit
  have h_2748779069441_1 : 23 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_2748779069441_0 p_23 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP h_2748779069441_1 (by simp)

private lemma kill_fermat_38 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 38 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 6597069766657 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_6597069766657 sqMod_w_6597069766657_38
  have h_c1_0 : 6597069766657 ∈ P := hinit
  have h_c2_0 : 6597069766657 ∈ P := hinit
  have h_c2_1 : 10243 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_10243 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 13 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_13 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_2 (by decide) p_7 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_fermat_39 {a u : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (hu : Odd u) (haru : a = 2 ^ 39 * u) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hinit : 46179488366593 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_46179488366593 sqMod_w_46179488366593_39
  have h_c1_0 : 46179488366593 ∈ P := hinit
  have h_c2_0 : 46179488366593 ∈ P := hinit
  have h_c2_1 : 263 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_263 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_1 (by decide) p_11 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r4 {a u : ℕ} {P : Finset ℕ}
    (ha8 : 8 ≤ a) (hu : Odd u) (haru : a = 2 ^ 4 * u)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q))
    (h243 : 243 ∣ ∏ q ∈ P, ordCompl[2] (q + 1))
    (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q)
    (hled : ∑ q ∈ P, (q + 1).factorization 2 = a - 7) : False := by
  have hev : Even a := ⟨2 ^ 3 * u, by rw [haru]; ring⟩
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hP_odd : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  have h65537_mem : 65537 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_65537 sqMod_w_65537_4
  have h331_mem : 331 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h65537_mem p_331 (by decide) (by decide) (by norm_num)
  have h11_mem : 11 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h65537_mem p_11 (by decide) (by decide) (by norm_num)
  have h83_mem : 83 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h331_mem p_83 (by decide) (by decide) (by norm_num)
  have h7_mem : 7 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h83_mem p_7 (by decide) (by decide) (by norm_num)
  set P1 := P.erase 65537
  set P2 := P1.erase 331
  set P3 := P2.erase 83
  set P4 := P3.erase 11
  set P'' := P4.erase 7
  have h331_e : 331 ∈ P1 := Finset.mem_erase.mpr ⟨by decide, h331_mem⟩
  have h83_e : 83 ∈ P2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h83_mem⟩⟩
  have h11_e : 11 ∈ P3 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h11_mem⟩⟩⟩
  have h7_e : 7 ∈ P4 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h7_mem⟩⟩⟩⟩
  have hP''_sub : P'' ⊆ P := by
    intro q hq
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))))
  have hP''_odd : ∀ q ∈ P'', q.Prime ∧ q ≠ 2 := fun q hq => hP_odd q (hP''_sub hq)
  have hP''_ne3 : ∀ q ∈ P'', q ≠ 3 := fun q hq => (hP q (hP''_sub hq)).2.2.1
  have hP''_ne7 : 7 ∉ P'' := Finset.notMem_erase 7 P4
  have hP''_ne65537 : 65537 ∉ P'' := fun h =>
    Finset.notMem_erase 65537 P (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
  -- Convert hbal to full product equation E_P
  have hprod_split : (∏ q ∈ P, 2 ^ ((q + 1).factorization 2)) * (∏ q ∈ P, ordCompl[2] (q + 1)) =
      ∏ q ∈ P, (q + 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
  have hpow2_P : ∏ q ∈ P, 2 ^ ((q + 1).factorization 2) = 2 ^ (a - 7) := by
    rw [Finset.prod_pow_eq_pow_sum, hled]
  have hE_P : (2 ^ a + 1) * 2 ^ 8 * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 243 * ∏ q ∈ P, q := by
    calc (2 ^ a + 1) * 2 ^ 8 * ∏ q ∈ P, (q + 1)
        = 2 ^ 8 * (∏ q ∈ P, 2 ^ ((q + 1).factorization 2)) * ((2 ^ a + 1) * ∏ q ∈ P, ordCompl[2] (q + 1)) := by
            rw [← hprod_split]; ring
      _ = 2 ^ 8 * 2 ^ (a - 7) * (243 * ∏ q ∈ P, q) := by rw [hpow2_P, hbal]
      _ = 2 ^ (8 + (a - 7)) * 243 * ∏ q ∈ P, q := by rw [← pow_add]; ring
      _ = 2 ^ (a + 1) * 243 * ∏ q ∈ P, q := by rw [show 8 + (a - 7) = a + 1 by omega]
  have hprod_p1 : ∏ q ∈ P, (q + 1) = 268435456 * 0 + (65538 * 332 * 84 * 12 * 8) * ∏ q ∈ P'', (q + 1) := by
    rw [mul_zero, zero_add, ← Finset.mul_prod_erase P (fun q => q + 1) h65537_mem,
      ← Finset.mul_prod_erase P1 (fun q => q + 1) h331_e,
      ← Finset.mul_prod_erase P2 (fun q => q + 1) h83_e,
      ← Finset.mul_prod_erase P3 (fun q => q + 1) h11_e,
      ← Finset.mul_prod_erase P4 (fun q => q + 1) h7_e]
    norm_num
    ring
  have hprod_p : ∏ q ∈ P, q = 65537 * (331 * 83 * 11 * 7) * ∏ q ∈ P'', q := by
    rw [← Finset.mul_prod_erase P (fun q => q) h65537_mem,
      ← Finset.mul_prod_erase P1 (fun q => q) h331_e,
      ← Finset.mul_prod_erase P2 (fun q => q) h83_e,
      ← Finset.mul_prod_erase P3 (fun q => q) h11_e,
      ← Finset.mul_prod_erase P4 (fun q => q) h7_e]
    ring
  have hE'' : (2 ^ a + 1) * 262144 * ∏ q ∈ P'', (q + 1) = 2 ^ (a + 1) * 196611 * ∏ q ∈ P'', q := by
    have hconst_l : (65538 * 332 * 84 * 12 * 8 : ℕ) * 2 ^ 8 = 262144 * (81 * (331 * 83 * 11 * 7)) := by norm_num
    have hconst_r : 243 * (65537 * (331 * 83 * 11 * 7)) = 196611 * (81 * (331 * 83 * 11 * 7)) := by norm_num
    have hmul := hE_P
    rw [hprod_p1, mul_zero, zero_add, hprod_p] at hmul
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 81 * (331 * 83 * 11 * 7))
    calc (2 ^ a + 1) * 262144 * (∏ q ∈ P'', (q + 1)) * (81 * (331 * 83 * 11 * 7))
        = (2 ^ a + 1) * ((65538 * 332 * 84 * 12 * 8) * 2 ^ 8) * ∏ q ∈ P'', (q + 1) := by rw [hconst_l]; ring
      _ = (2 ^ a + 1) * 2 ^ 8 * ((65538 * 332 * 84 * 12 * 8) * ∏ q ∈ P'', (q + 1)) := by ring
      _ = 2 ^ (a + 1) * (243 * (65537 * (331 * 83 * 11 * 7))) * ∏ q ∈ P'', q := by rw [hmul]; ring
      _ = 2 ^ (a + 1) * 196611 * (∏ q ∈ P'', q) * (81 * (331 * 83 * 11 * 7)) := by rw [hconst_r]; ring
  -- 65537 cannot divide q + 1 for any q in P''
  have hnot65537 : ∀ q ∈ P'', ¬ 65537 ∣ q + 1 := by
    intro q hq hdq
    have hqP : q ∈ P := hP''_sub hq
    have h65537_dvd_a : 65537 ∣ 2 ^ a + 1 := by
      rw [haru]
      exact dvd_trans sqMod_w_65537_4 (two_pow_add_one_dvd_of_odd_mul hu)
    have hcop2 : Nat.Coprime 65537 (2 ^ ((q + 1).factorization 2)) :=
      (p_65537.coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq p_65537 Nat.prime_two).mp h; omega).pow_right _
    have h65537_ord : 65537 ∣ ordCompl[2] (q + 1) := by
      have hsp := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
      rw [← hsp] at hdq
      exact hcop2.dvd_of_dvd_mul_left hdq
    have h65537_sq : 65537 * 65537 ∣ 243 * ∏ p ∈ P, p := by
      rw [← hbal]
      exact mul_dvd_mul h65537_dvd_a (dvd_trans h65537_ord (Finset.dvd_prod_of_mem (fun p => ordCompl[2] (p + 1)) hqP))
    have hcop243 : Nat.Coprime (65537 * 65537) 243 := by decide
    have hsq_prod : Squarefree (∏ p ∈ P, p) :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.squarefree_prod_primes P hP_pr
    exact p_65537.ne_one (Nat.isUnit_iff.mp (hsq_prod 65537 (hcop243.dvd_of_dvd_mul_left h65537_sq)))
  -- Sum of v3 on P'' is 1
  have hv3_P : ∑ q ∈ P, (q + 1).factorization 3 = 5 :=
    sum_v3_eq_five ha8 hev (fun q hq => ⟨(hP q hq).1, (hP q hq).2.2.1⟩) hbal
  have hv3_P'' : ∑ q ∈ P'', (q + 1).factorization 3 = 1 := by
    have hs1 := Finset.add_sum_erase P (fun q => (q + 1).factorization 3) h65537_mem
    have hs2 := Finset.add_sum_erase P1 (fun q => (q + 1).factorization 3) h331_e
    have hs3 := Finset.add_sum_erase P2 (fun q => (q + 1).factorization 3) h83_e
    have hs4 := Finset.add_sum_erase P3 (fun q => (q + 1).factorization 3) h11_e
    have hs5 := Finset.add_sum_erase P4 (fun q => (q + 1).factorization 3) h7_e
    change (65537 + 1).factorization 3 + ∑ q ∈ P1, (q + 1).factorization 3 = ∑ q ∈ P, (q + 1).factorization 3 at hs1
    change (331 + 1).factorization 3 + ∑ q ∈ P2, (q + 1).factorization 3 = ∑ q ∈ P1, (q + 1).factorization 3 at hs2
    change (83 + 1).factorization 3 + ∑ q ∈ P3, (q + 1).factorization 3 = ∑ q ∈ P2, (q + 1).factorization 3 at hs3
    change (11 + 1).factorization 3 + ∑ q ∈ P4, (q + 1).factorization 3 = ∑ q ∈ P3, (q + 1).factorization 3 at hs4
    change (7 + 1).factorization 3 + ∑ q ∈ P'', (q + 1).factorization 3 = ∑ q ∈ P4, (q + 1).factorization 3 at hs5
    have h65537_v3 : (65537 + 1 : ℕ).factorization 3 = 2 := by
      have hm : (65537 + 1 : ℕ) = 3 ^ 2 * 7282 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have h331_v3 : (331 + 1 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have h83_v3 : (83 + 1 : ℕ).factorization 3 = 1 := by
      have hm : (83 + 1 : ℕ) = 3 * 28 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have h11_v3 : (11 + 1 : ℕ).factorization 3 = 1 := by
      have hm : (11 + 1 : ℕ) = 3 * 4 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have h7_v3 : (7 + 1 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [h65537_v3, hv3_P] at hs1
    rw [h331_v3] at hs2
    rw [h83_v3] at hs3
    rw [h11_v3] at hs4
    rw [h7_v3] at hs5
    omega
  -- Sum of v2 on P'' = a - 17 and 1 <= P''.card gives 18 <= a
  have h18 : 18 ≤ a := by
    have hv2_65537 : (65537 + 1 : ℕ).factorization 2 = 1 := by
      have hm : (65537 + 1 : ℕ) = 2 * 32769 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hv2_331 : (331 + 1 : ℕ).factorization 2 = 2 := by
      have hm : (331 + 1 : ℕ) = 2 ^ 2 * 83 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hv2_83 : (83 + 1 : ℕ).factorization 2 = 2 := by
      have hm : (83 + 1 : ℕ) = 2 ^ 2 * 21 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hv2_11 : (11 + 1 : ℕ).factorization 2 = 2 := by
      have hm : (11 + 1 : ℕ) = 2 ^ 2 * 3 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hv2_7 : (7 + 1 : ℕ).factorization 2 = 3 := by
      have hm : (7 + 1 : ℕ) = 2 ^ 3 := by norm_num
      rw [hm, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    have hs1 := Finset.add_sum_erase P (fun q => (q + 1).factorization 2) h65537_mem
    have hs2 := Finset.add_sum_erase P1 (fun q => (q + 1).factorization 2) h331_e
    have hs3 := Finset.add_sum_erase P2 (fun q => (q + 1).factorization 2) h83_e
    have hs4 := Finset.add_sum_erase P3 (fun q => (q + 1).factorization 2) h11_e
    have hs5 := Finset.add_sum_erase P4 (fun q => (q + 1).factorization 2) h7_e
    change (65537 + 1).factorization 2 + ∑ q ∈ P1, (q + 1).factorization 2 = ∑ q ∈ P, (q + 1).factorization 2 at hs1
    change (331 + 1).factorization 2 + ∑ q ∈ P2, (q + 1).factorization 2 = ∑ q ∈ P1, (q + 1).factorization 2 at hs2
    change (83 + 1).factorization 2 + ∑ q ∈ P3, (q + 1).factorization 2 = ∑ q ∈ P2, (q + 1).factorization 2 at hs3
    change (11 + 1).factorization 2 + ∑ q ∈ P4, (q + 1).factorization 2 = ∑ q ∈ P3, (q + 1).factorization 2 at hs4
    change (7 + 1).factorization 2 + ∑ q ∈ P'', (q + 1).factorization 2 = ∑ q ∈ P4, (q + 1).factorization 2 at hs5
    rw [hv2_65537, hled] at hs1
    rw [hv2_331] at hs2
    rw [hv2_83] at hs3
    rw [hv2_11] at hs4
    rw [hv2_7] at hs5
    have hP''_ne : P''.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hv3_P''
      omega
    obtain ⟨q0, hq0⟩ := hP''_ne
    have hpos_v2 : 1 ≤ (q0 + 1).factorization 2 := by
      have hqp := (hP''_odd q0 hq0).1
      have hq2 := (hP''_odd q0 hq0).2
      obtain ⟨t, ht⟩ := hqp.odd_of_ne_two hq2
      exact Nat.prime_two.factorization_pos_of_dvd (by omega) ⟨t + 1, by omega⟩
    have hle_sum := Finset.single_le_sum (f := fun q => (q + 1).factorization 2) (fun _ _ => Nat.zero_le _) hq0
    omega
  -- Apply Core2187Finite.master_gen with β and N = {3, 65537}
  let β : ℕ → ℚ := fun q => if q = 3 ∨ q = 7 then 1 else if q = 5 then (4 / 3 : ℚ) else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 196611 → c ∈ ({3, 65537} : Finset ℕ) := by
    intro c hc hd
    rw [show (196611 : ℕ) = 3 * 65537 by norm_num] at hd
    rcases hc.dvd_mul.mp hd with h3 | h6
    · simp [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp h3]
    · simp [(Nat.prime_dvd_prime_iff_eq hc p_65537).mp h6]
  have hB : ∀ p ∈ P'', 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hpp := (hP''_odd p hp).1
    have hp2 := (hP''_odd p hp).2
    have hp3 := hP''_ne3 p hp
    have hp7 : p ≠ 7 := fun h => hP''_ne7 (h ▸ hp)
    dsimp [β]
    rw [if_neg (by tauto)]
    split_ifs with hp5
    · subst hp5; constructor <;> norm_num
    · have hp_ge5 : 5 ≤ p := by
          have := hpp.two_le
          have h4 : p ≠ 4 := fun h => by subst h; norm_num at hpp
          omega
      have hpq : (5 : ℚ) ≤ p := by exact_mod_cast hp_ge5
      constructor
      · have e : 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by field_simp
        rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · exact le_rfl
  have h4step : ∀ p ∈ P'', ∀ c ∈ P'', c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 65537} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd _ hne
    have hcp := (hP''_odd c hc).1
    have hc3 := hP''_ne3 c hc
    have hc7 : c ≠ 7 := fun h => hP''_ne7 (h ▸ hc)
    have hpp := (hP''_odd p hp).1
    have hp2 := (hP''_odd p hp).2
    have hp3 := hP''_ne3 p hp
    have hp7 : p ≠ 7 := fun h => hP''_ne7 (h ▸ hp)
    have hc5 : c = 5 := by
      by_contra hnc5
      apply hne
      dsimp [β]
      rw [if_neg (by tauto), if_neg hnc5]
    subst hc5
    have hpc5 : p ≠ 5 := fun h => by subst h; exact absurd hd (by decide)
    have h2p : 2 ∣ p + 1 := by obtain ⟨t, ht⟩ := hpp.odd_of_ne_two hp2; omega
    have h10 : 10 ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2p hd
    have hp19 : 19 ≤ p := by
      rcases (by omega : p < 19 ∨ 19 ≤ p) with hlt | hge
      · have h9 : p = 9 := by obtain ⟨t, ht⟩ := h10; omega
        exact absurd (h9 ▸ hpp) (by decide)
      · exact hge
    have hβp : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      dsimp [β]; rw [if_neg (by tauto), if_neg hpc5]
    have hβ5 : β 5 = (4 / 3 : ℚ) := by dsimp only [β] <;> norm_num
    rw [hβp, hβ5]
    have hpq : (19 : ℚ) ≤ p := by exact_mod_cast hp19
    have h15 : (1 + 1 / ((5 : ℕ) : ℚ)) = (6 / 5 : ℚ) := by norm_num
    rw [h15, mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨L, hLP, hleaf, hbound⟩ := Core2187Finite.master_gen hP''_odd hK (by decide) hE'' β hB h4step
  have hleaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    rcases Finset.mem_insert.mp (hleaf q hq c hc hc2 hcd) with rfl | h6
    · rfl
    · rw [Finset.mem_singleton] at h6
      exact absurd hcd (h6 ▸ hnot65537 q (hLP hq))
  let L3 := L.filter (fun q => 3 ∣ q + 1)
  let LM := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hL_part : (∏ q ∈ L3, β q) * (∏ q ∈ LM, β q) = ∏ q ∈ L, β q := by
    rw [Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β]
  have hLM_prod : ∏ q ∈ LM, β q ≤ (32 / 30) * (128 / 126) * (2048 / 2047) := by
    have hLM_p : ∀ q ∈ LM, q.Prime := fun q hq => (hP''_odd q (hLP (Finset.mem_filter.mp hq).1)).1
    have hLM_m : ∀ q ∈ LM, ∃ k, q + 1 = 2 ^ k := fun q hq => by
      have hf := Finset.mem_filter.mp hq
      apply Core2187Finite.two_pow_of_no_odd_prime
      intro c hc hc2 hcd
      exact hf.2 ((hleaf3 q hf.1 c hc hc2 hcd) ▸ hcd)
    have hLM_β : ∀ q ∈ LM, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
      have hqP'' := hLP (Finset.mem_filter.mp hq).1
      have hB_q := hB q hqP''
      have hqp := (hP''_odd q hqP'').1
      have hq2 := (hP''_odd q hqP'').2
      have hq_pos : (0 : ℚ) < 1 + 1 / (q : ℚ) := by positivity
      exact ⟨lt_of_lt_of_le hq_pos hB_q.1, hB_q.2⟩
    have h1_β : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
      dsimp [β]; repeat' constructor <;> norm_num
    have hmb := Core2187Finite.mersenne_bound β LM hLM_p hLM_m hLM_β h1_β
    have h31 : β 31 = 32 / 30 := by dsimp only [β] <;> norm_num
    have h127 : β 127 = 128 / 126 := by dsimp only [β] <;> norm_num
    have h3 : β 3 = 1 := by dsimp only [β] <;> norm_num
    have h7 : β 7 = 1 := by dsimp only [β] <;> norm_num
    rw [h3, h7, h31, h127, one_mul, one_mul] at hmb
    exact hmb
  have hL3_card : L3.card ≤ 1 := by
    have hsum1 : ∑ _q ∈ L3, 1 ≤ ∑ q ∈ L3, (q + 1).factorization 3 := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hf := Finset.mem_filter.mp hq
      have hq0 : q + 1 ≠ 0 := by omega
      exact Nat.prime_three.factorization_pos_of_dvd hq0 hf.2
    have hsum2 : ∑ q ∈ L3, (q + 1).factorization 3 ≤ ∑ q ∈ P'', (q + 1).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.Subset.trans (Finset.filter_subset _ _) hLP)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum1
    omega
  have hL3_prod : ∏ q ∈ L3, β q ≤ (4 / 3 : ℚ) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL3_card with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]; norm_num
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
      rw [hq, Finset.prod_singleton]
      have hqP'' : q ∈ P'' := hLP (Finset.mem_filter.mp (hq ▸ Finset.mem_singleton_self q)).1
      have hqp := (hP''_odd q hqP'').1
      have hq2 := (hP''_odd q hqP'').2
      have hq3 := hP''_ne3 q hqP''
      have hq7 : q ≠ 7 := fun h => hP''_ne7 (h ▸ hqP'')
      dsimp [β]
      rw [if_neg (by tauto)]
      split_ifs with hq5
      · exact le_rfl
      · have hq11 : 11 ≤ q := by
          have := hqp.two_le
          by_contra hlt
          push Not at hlt
          interval_cases q <;> first | omega | norm_num at hqp
        have hqq : (11 : ℚ) ≤ q := by exact_mod_cast hq11
        rw [div_le_iff₀ (by linarith)]
        linarith
  have hL_prod : ∏ q ∈ L, β q ≤ (4 / 3 : ℚ) * ((32 / 30) * (128 / 126) * (2048 / 2047)) := by
    rw [← hL_part]
    have hLM_nn : 0 ≤ ∏ q ∈ LM, β q := Finset.prod_nonneg fun q hq => by
      have hqP'' := hLP (Finset.mem_filter.mp hq).1
      have hqp := (hP''_odd q hqP'').1
      have hq_pos : (0 : ℚ) < 1 + 1 / (q : ℚ) := by exact_mod_cast (by positivity : (0 : ℚ) < 1 + 1 / (q : ℚ))
      linarith [(hB q hqP'').1]
    exact mul_le_mul hL3_prod hLM_prod hLM_nn (by norm_num)
  have h2a_ge : (262144 : ℚ) ≤ (2 : ℚ) ^ a := by
    have hnat : 2 ^ 18 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) h18
    exact_mod_cast hnat
  have hleft_ub : (1 + 1 / (2 : ℚ) ^ a) * (262144 / 196611 : ℚ) ≤ (262145 / 196611 : ℚ) := by
    have hdiv : 1 / (2 : ℚ) ^ a ≤ 1 / 262144 := one_div_le_one_div_of_le (by norm_num) h2a_ge
    linarith
  have hprod_nn : 0 ≤ ∏ q ∈ L, β q := Finset.prod_nonneg fun q hq => by
    have hqP'' := hLP hq
    have hqp := (hP''_odd q hqP'').1
    have hq_pos : (0 : ℚ) < 1 + 1 / (q : ℚ) := by positivity
    linarith [(hB q hqP'').1]
  have hfin_lt : (262145 / 196611 : ℚ) * ((4 / 3 : ℚ) * ((32 / 30) * (128 / 126) * (2048 / 2047))) < 2 := by
    norm_num
  have hcomb : (1 + 1 / (2 : ℚ) ^ a) * ((262144 : ℚ) / 196611) * ∏ q ∈ L, β q ≤
      (262145 / 196611 : ℚ) * ((4 / 3 : ℚ) * ((32 / 30) * (128 / 126) * (2048 / 2047))) :=
    mul_le_mul hleft_ub hL_prod hprod_nn (by norm_num)
  have hbound' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) * ((262144 : ℚ) / 196611) * ∏ q ∈ L, β q := by
    simpa using hbound
  linarith

end FermatKills
section R2Sieves
private lemma kill_r2_3 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 3 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 3) * k := by omega
  have hinit : 241 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_241 dvd_w_241_4_3
  have h_241_0 : 241 ∈ P := hinit
  exact contra_of_sq_dvd_add_one hbal hP_pr h_241_0 p_11 (by decide) (by decide) (by norm_num)

private lemma kill_r2_5 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 5 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 5) * k := by omega
  have hinit : 61681 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_61681 dvd_w_61681_4_5
  have h_c1_0 : 61681 ∈ P := hinit
  have h_c2_0 : 61681 ∈ P := hinit
  have h_c1_1 : 30841 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_0 p_30841 (by decide) (by decide) (by norm_num)
  have h_c1_2 : 2203 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_1 p_2203 (by decide) (by decide) (by norm_num)
  have h_c1_3 : 19 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_2 p_19 (by decide) (by decide) (by norm_num)
  have h_c2_1 : 30841 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_30841 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 2203 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_2203 (by decide) (by decide) (by norm_num)
  have h_c2_3 : 29 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_2 p_29 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_3 h_c2_3 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r2_7 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 7 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 7) * k := by omega
  have hinit : 15790321 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_15790321 dvd_w_15790321_4_7
  have h_15790321_0 : 15790321 ∈ P := hinit
  have h_15790321_1 : 5801 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_15790321_0 p_5801 (by decide) (by decide) (by norm_num)
  have h_15790321_2 : 967 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_15790321_1 p_967 (by decide) (by decide) (by norm_num)
  exact contra_of_sq_dvd_add_one hbal hP_pr h_15790321_2 p_11 (by decide) (by decide) (by norm_num)

private lemma kill_r2_11 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 11 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 11) * k := by omega
  have hinit : 2931542417 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_2931542417 dvd_w_2931542417_4_11
  have h_2931542417_0 : 2931542417 ∈ P := hinit
  have h_2931542417_1 : 23 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_2931542417_0 p_23 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP h_2931542417_1 (by simp)

private lemma kill_r2_13 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 13 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 13) * k := by omega
  have hinit : 858001 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_858001 dvd_w_858001_4_13
  have h_858001_0 : 858001 ∈ P := hinit
  have h_858001_1 : 337 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_858001_0 p_337 (by decide) (by decide) (by norm_num)
  exact contra_of_sq_dvd_add_one hbal hP_pr h_858001_1 p_13 (by decide) (by decide) (by norm_num)

private lemma kill_r2_17 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 17 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 17) * k := by omega
  have hinit : 354689 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_354689 dvd_w_354689_4_17
  have hv3 : ∑ q ∈ P, (q + 1).factorization 3 = 5 := sum_v3_eq_five ha8 hev (fun q hq => ⟨(hP q hq).1, (hP q hq).2.2.1⟩) hbal
  have h_v0_0 : 17 ∈ P := h17
  have hv_le_17 : 2 ≤ (17 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v1_0 : 354689 ∈ P := hinit
  have hv_le_354689 : 2 ≤ (354689 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v2_0 : 354689 ∈ P := hinit
  have h_v2_1 : 5 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v2_0 p_5 (by decide) (by decide) (by norm_num)
  have hv_le_5 : 1 ≤ (5 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v3_0 : 354689 ∈ P := hinit
  have h_v3_1 : 563 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v3_0 p_563 (by decide) (by decide) (by norm_num)
  have hv_le_563 : 1 ≤ (563 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hsub : ({17, 354689, 5, 563} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h_v0_0
    · exact h_v1_0
    · exact h_v2_1
    · exact h_v3_1
  have hle : ∑ q ∈ ({17, 354689, 5, 563} : Finset ℕ), (q + 1).factorization 3 ≤ ∑ q ∈ P, (q + 1).factorization 3 := Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  omega

private lemma kill_r2_19 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 19 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 19) * k := by omega
  have hinit : 24517014940753 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_24517014940753 dvd_w_24517014940753_4_19
  have h_24517014940753_0 : 24517014940753 ∈ P := hinit
  have h_24517014940753_1 : 19676576999 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_24517014940753_0 p_19676576999 (by decide) (by decide) (by norm_num)
  exact contra_of_sq_dvd_add_one hbal hP_pr h_24517014940753_1 p_5 (by decide) (by decide) (by norm_num)

private lemma kill_r2_23 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 23 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 23) * k := by omega
  have hinit : 291280009243618888211558641 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_291280009243618888211558641 dvd_w_291280009243618888211558641_4_23
  have h_c1_0 : 291280009243618888211558641 ∈ P := hinit
  have h_c2_0 : 291280009243618888211558641 ∈ P := hinit
  have h_c2_1 : 97591777 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_97591777 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 48795889 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_48795889 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_2 (by decide) p_11 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r2_29 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 29 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 29) * k := by omega
  have hinit : 59393 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_59393 dvd_w_59393_4_29
  have h_c1_0 : 59393 ∈ P := hinit
  have h_c2_0 : 59393 ∈ P := hinit
  have h_c1_1 : 19 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_0 p_19 (by decide) (by decide) (by norm_num)
  have h_c2_1 : 521 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_521 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 29 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_29 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_1 h_c2_2 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r2_31 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 31 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 31) * k := by omega
  have hinit : 290657 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_290657 dvd_w_290657_4_31
  have h_290657_0 : 290657 ∈ P := hinit
  have h_290657_1 : 193 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_290657_0 p_193 (by decide) (by decide) (by norm_num)
  have h_290657_2 : 97 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_290657_1 p_97 (by decide) (by decide) (by norm_num)
  exact contra_of_sq_dvd_add_one hbal hP_pr h_290657_2 p_7 (by decide) (by decide) (by norm_num)

private lemma kill_r2_41 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 41 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 41) * k := by omega
  have hinit : 13121 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_13121 dvd_w_13121_4_41
  have hv3 : ∑ q ∈ P, (q + 1).factorization 3 = 5 := sum_v3_eq_five ha8 hev (fun q hq => ⟨(hP q hq).1, (hP q hq).2.2.1⟩) hbal
  have h_v0_0 : 13121 ∈ P := hinit
  have hv_le_13121 : 8 ≤ (13121 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hsub : ({13121} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl
    · exact h_v0_0
  have hle : ∑ q ∈ ({13121} : Finset ℕ), (q + 1).factorization 3 ≤ ∑ q ∈ P, (q + 1).factorization 3 := Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_singleton] at hle
  omega

private lemma kill_r2_59 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 59 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 59) * k := by omega
  have hinit : 1889 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_1889 dvd_w_1889_4_59
  have hv3 : ∑ q ∈ P, (q + 1).factorization 3 = 5 := sum_v3_eq_five ha8 hev (fun q hq => ⟨(hP q hq).1, (hP q hq).2.2.1⟩) hbal
  have h_v0_0 : 1889 ∈ P := hinit
  have hv_le_1889 : 3 ≤ (1889 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v1_0 : 17 ∈ P := h17
  have hv_le_17 : 2 ≤ (17 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v2_0 : 1889 ∈ P := hinit
  have h_v2_1 : 5 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v2_0 p_5 (by decide) (by decide) (by norm_num)
  have hv_le_5 : 1 ≤ (5 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hsub : ({1889, 17, 5} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h_v0_0
    · exact h_v1_0
    · exact h_v2_1
  have hle : ∑ q ∈ ({1889, 17, 5} : Finset ℕ), (q + 1).factorization 3 ≤ ∑ q ∈ P, (q + 1).factorization 3 := Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  omega

private lemma kill_r2_67 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 67 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 67) * k := by omega
  have hinit : 75041 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_75041 dvd_w_75041_4_67
  have h_c1_0 : 75041 ∈ P := hinit
  have h_c2_0 : 75041 ∈ P := hinit
  have h_c1_1 : 379 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_0 p_379 (by decide) (by decide) (by norm_num)
  have h_c2_1 : 379 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_379 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 19 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_19 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_1 h_c2_2 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r2_71 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 71 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 71) * k := by omega
  have hinit : 2273 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_2273 dvd_w_2273_4_71
  have h_c1_0 : 2273 ∈ P := hinit
  have h_c2_0 : 2273 ∈ P := hinit
  have h_c1_1 : 379 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_0 p_379 (by decide) (by decide) (by norm_num)
  have h_c2_1 : 379 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_379 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 19 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_19 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_1 h_c2_2 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r2_79 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 79 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 79) * k := by omega
  have hinit : 504337 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_504337 dvd_w_504337_4_79
  have h_c1_0 : 504337 ∈ P := hinit
  have h_c2_0 : 504337 ∈ P := hinit
  have h_c1_1 : 252169 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_0 p_252169 (by decide) (by decide) (by norm_num)
  have h_c2_1 : 252169 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_252169 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 151 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_151 (by decide) (by decide) (by norm_num)
  have h_c2_3 : 19 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_2 p_19 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_1 h_c2_3 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r2_97 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P) (hd : 97 ∣ a / 4) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (4 * 97) * k := by omega
  have hinit : 25507121 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_25507121 dvd_w_25507121_4_97
  have hv3 : ∑ q ∈ P, (q + 1).factorization 3 = 5 := sum_v3_eq_five ha8 hev (fun q hq => ⟨(hP q hq).1, (hP q hq).2.2.1⟩) hbal
  have h_v0_0 : 17 ∈ P := h17
  have hv_le_17 : 2 ≤ (17 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v1_0 : 25507121 ∈ P := hinit
  have hv_le_25507121 : 1 ≤ (25507121 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v2_0 : 25507121 ∈ P := hinit
  have h_v2_1 : 251 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v2_0 p_251 (by decide) (by decide) (by norm_num)
  have hv_le_251 : 2 ≤ (251 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v3_0 : 25507121 ∈ P := hinit
  have h_v3_1 : 16937 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v3_0 p_16937 (by decide) (by decide) (by norm_num)
  have hv_le_16937 : 2 ≤ (16937 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hsub : ({17, 25507121, 251, 16937} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h_v0_0
    · exact h_v1_0
    · exact h_v2_1
    · exact h_v3_1
  have hle : ∑ q ∈ ({17, 25507121, 251, 16937} : Finset ℕ), (q + 1).factorization 3 ≤ ∑ q ∈ P, (q + 1).factorization 3 := Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  omega


private lemma r2_prime_survives {a p : ℕ} {P : Finset ℕ}
    (ha8 : 8 ≤ a) (hev : Even a) (h4 : a % 8 = 4)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q))
    (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h17 : 17 ∈ P)
    (hp : p.Prime) (hd : p ∣ a / 4) :
    37 ≤ p ∧ p ∉ ({41, 59, 67, 71, 79, 97} : Finset ℕ) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hd
    omega
  constructor
  · by_contra hlt
    have hlt' : p < 37 := by omega
    have h2le := hp.two_le
    interval_cases p <;> first
      | (norm_num at hp; done)
      | exact absurd rfl hp2
      | exact kill_r2_3 ha8 hev h4 hP hbal hseed h17 hd
      | exact kill_r2_5 ha8 hev h4 hP hbal hseed h17 hd
      | exact kill_r2_7 ha8 hev h4 hP hbal hseed h17 hd
      | exact kill_r2_11 ha8 hev h4 hP hbal hseed h17 hd
      | exact kill_r2_13 ha8 hev h4 hP hbal hseed h17 hd
      | exact kill_r2_17 ha8 hev h4 hP hbal hseed h17 hd
      | exact kill_r2_19 ha8 hev h4 hP hbal hseed h17 hd
      | exact kill_r2_23 ha8 hev h4 hP hbal hseed h17 hd
      | exact kill_r2_29 ha8 hev h4 hP hbal hseed h17 hd
      | exact kill_r2_31 ha8 hev h4 hP hbal hseed h17 hd
  · intro hbad
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbad
    rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_r2_41 ha8 hev h4 hP hbal hseed h17 hd
    · exact kill_r2_59 ha8 hev h4 hP hbal hseed h17 hd
    · exact kill_r2_67 ha8 hev h4 hP hbal hseed h17 hd
    · exact kill_r2_71 ha8 hev h4 hP hbal hseed h17 hd
    · exact kill_r2_79 ha8 hev h4 hP hbal hseed h17 hd
    · exact kill_r2_97 ha8 hev h4 hP hbal hseed h17 hd

end R2Sieves
section R3Sieves
private lemma kill_r3_3 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 3 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 3) * k := by omega
  have hinit : 97 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_97 dvd_w_97_8_3
  have h_97_0 : 97 ∈ P := hinit
  exact contra_of_sq_dvd_add_one hbal hP_pr h_97_0 p_7 (by decide) (by decide) (by norm_num)

private lemma kill_r3_5 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 5 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 5) * k := by omega
  have hinit : 4278255361 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_4278255361 dvd_w_4278255361_8_5
  have h_c1_0 : 4278255361 ∈ P := hinit
  have h_c2_0 : 4278255361 ∈ P := hinit
  have h_c1_1 : 2139127681 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_0 p_2139127681 (by decide) (by decide) (by norm_num)
  have h_c1_2 : 101 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_1 p_101 (by decide) (by decide) (by norm_num)
  have h_c2_1 : 2139127681 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_2139127681 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 10589741 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_10589741 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_2 h_c2_2 (by decide) p_17 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r3_7 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 7 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 7) * k := by omega
  have hinit : 5153 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_5153 dvd_w_5153_8_7
  have h_c1_0 : 257 ∈ P := h257
  have h_c2_0 : 5153 ∈ P := hinit
  have h_c2_1 : 859 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_859 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_1 (by decide) p_43 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r3_11 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 11 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 11) * k := by omega
  have hinit : 229153 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_229153 dvd_w_229153_8_11
  have hv3 : ∑ q ∈ P, (q + 1).factorization 3 = 5 := sum_v3_eq_five ha8 hev (fun q hq => ⟨(hP q hq).1, (hP q hq).2.2.1⟩) hbal
  have h43 : 43 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h257 p_43 (by decide) (by decide) (by norm_num)
  have h11 : 11 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h43 p_11 (by decide) (by decide) (by norm_num)
  have h_v0_0 : 11 ∈ P := h11
  have hv_le_11 : 1 ≤ (11 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v1_0 : 257 ∈ P := h257
  have hv_le_257 : 1 ≤ (257 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v2_0 : 229153 ∈ P := hinit
  have h_v2_1 : 114577 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v2_0 p_114577 (by decide) (by decide) (by norm_num)
  have h_v2_2 : 971 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v2_1 p_971 (by decide) (by decide) (by norm_num)
  have hv_le_971 : 5 ≤ (971 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hsub : ({11, 257, 971} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h_v0_0
    · exact h_v1_0
    · exact h_v2_2
  have hle : ∑ q ∈ ({11, 257, 971} : Finset ℕ), (q + 1).factorization 3 ≤ ∑ q ∈ P, (q + 1).factorization 3 := Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  omega

private lemma kill_r3_17 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 17 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 17) * k := by omega
  have hinit : 383521 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_383521 dvd_w_383521_8_17
  have hv3 : ∑ q ∈ P, (q + 1).factorization 3 = 5 := sum_v3_eq_five ha8 hev (fun q hq => ⟨(hP q hq).1, (hP q hq).2.2.1⟩) hbal
  have h43 : 43 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h257 p_43 (by decide) (by decide) (by norm_num)
  have h11 : 11 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h43 p_11 (by decide) (by decide) (by norm_num)
  have h_v0_0 : 11 ∈ P := h11
  have hv_le_11 : 1 ≤ (11 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v1_0 : 257 ∈ P := h257
  have hv_le_257 : 1 ≤ (257 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v2_0 : 383521 ∈ P := hinit
  have h_v2_1 : 113 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v2_0 p_113 (by decide) (by decide) (by norm_num)
  have hv_le_113 : 1 ≤ (113 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v3_0 : 383521 ∈ P := hinit
  have h_v3_1 : 1697 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v3_0 p_1697 (by decide) (by decide) (by norm_num)
  have hv_le_1697 : 1 ≤ (1697 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v4_0 : 383521 ∈ P := hinit
  have h_v4_1 : 1697 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v4_0 p_1697 (by decide) (by decide) (by norm_num)
  have h_v4_2 : 283 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v4_1 p_283 (by decide) (by decide) (by norm_num)
  have h_v4_3 : 71 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_v4_2 p_71 (by decide) (by decide) (by norm_num)
  have hv_le_71 : 2 ≤ (71 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hsub : ({11, 257, 113, 1697, 71} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h_v0_0
    · exact h_v1_0
    · exact h_v2_1
    · exact h_v3_1
    · exact h_v4_3
  have hle : ∑ q ∈ ({11, 257, 113, 1697, 71} : Finset ℕ), (q + 1).factorization 3 ≤ ∑ q ∈ P, (q + 1).factorization 3 := Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  omega

private lemma kill_r3_19 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 19 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 19) * k := by omega
  have hinit : 27361 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_27361 dvd_w_27361_8_19
  have h43 : 43 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h257 p_43 (by decide) (by decide) (by norm_num)
  have h_c1_0 : 43 ∈ P := h43
  have h_c2_0 : 27361 ∈ P := hinit
  have h_c2_1 : 13681 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_13681 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 6841 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_6841 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_2 (by decide) p_11 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r3_29 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 29 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 29) * k := by omega
  have hinit : 8353 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_8353 dvd_w_8353_8_29
  have h43 : 43 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h257 p_43 (by decide) (by decide) (by norm_num)
  have h_c1_0 : 43 ∈ P := h43
  have h_c2_0 : 8353 ∈ P := hinit
  have h_c2_1 : 4177 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_4177 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 2089 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_2089 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_2 (by decide) p_11 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r3_31 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 31 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 31) * k := by omega
  have hinit : 8929 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_8929 dvd_w_8929_8_31
  have h_c1_0 : 8929 ∈ P := hinit
  have h_c2_0 : 8929 ∈ P := hinit
  have h_c2_1 : 19 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_19 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_1 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r3_37 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 37 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 37) * k := by omega
  have hinit : 80513 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_80513 dvd_w_80513_8_37
  have hv3 : ∑ q ∈ P, (q + 1).factorization 3 = 5 := sum_v3_eq_five ha8 hev (fun q hq => ⟨(hP q hq).1, (hP q hq).2.2.1⟩) hbal
  have h43 : 43 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h257 p_43 (by decide) (by decide) (by norm_num)
  have h11 : 11 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h43 p_11 (by decide) (by decide) (by norm_num)
  have h_v0_0 : 80513 ∈ P := hinit
  have hv_le_80513 : 4 ≤ (80513 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v1_0 : 11 ∈ P := h11
  have hv_le_11 : 1 ≤ (11 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h_v2_0 : 257 ∈ P := h257
  have hv_le_257 : 1 ≤ (257 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hsub : ({80513, 11, 257} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h_v0_0
    · exact h_v1_0
    · exact h_v2_0
  have hle : ∑ q ∈ ({80513, 11, 257} : Finset ℕ), (q + 1).factorization 3 ≤ ∑ q ∈ P, (q + 1).factorization 3 := Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  omega

private lemma kill_r3_43 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 43 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 43) * k := by omega
  have hinit : 4129 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_4129 dvd_w_4129_8_43
  have h_c1_0 : 4129 ∈ P := hinit
  have h_c2_0 : 4129 ∈ P := hinit
  have h_c2_1 : 59 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_59 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_1 (by decide) p_5 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r3_47 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 47 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 47) * k := by omega
  have hinit : 3308801 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_3308801 dvd_w_3308801_8_47
  have h43 : 43 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h257 p_43 (by decide) (by decide) (by norm_num)
  have h_c1_0 : 43 ∈ P := h43
  have h_c2_0 : 3308801 ∈ P := hinit
  have h_c2_1 : 78781 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_78781 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_1 (by decide) p_11 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r3_67 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 67 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 67) * k := by omega
  have hinit : 4289 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_4289 dvd_w_4289_8_67
  have h43 : 43 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h257 p_43 (by decide) (by decide) (by norm_num)
  have h_c1_0 : 43 ∈ P := h43
  have h_c2_0 : 4289 ∈ P := hinit
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_0 (by decide) p_11 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r3_89 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 89 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 89) * k := by omega
  have hinit : 290497 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_290497 dvd_w_290497_8_89
  have h_c1_0 : 290497 ∈ P := hinit
  have h_c2_0 : 290497 ∈ P := hinit
  have h_c1_1 : 11173 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_0 p_11173 (by decide) (by decide) (by norm_num)
  have h_c1_2 : 37 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c1_1 p_37 (by decide) (by decide) (by norm_num)
  have h_c2_1 : 11173 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_0 p_11173 (by decide) (by decide) (by norm_num)
  have h_c2_2 : 151 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h_c2_1 p_151 (by decide) (by decide) (by norm_num)
  exact contra_of_collision hbal hP_pr h_c1_2 h_c2_2 (by decide) p_19 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r3_97 {a : ℕ} {P : Finset ℕ} (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q)) (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 97 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 97) * k := by omega
  have hinit : 782209 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_782209 dvd_w_782209_8_97
  have h43 : 43 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h257 p_43 (by decide) (by decide) (by norm_num)
  have h_c1_0 : 43 ∈ P := h43
  have h_c2_0 : 782209 ∈ P := hinit
  exact contra_of_collision hbal hP_pr h_c1_0 h_c2_0 (by decide) p_11 (by decide) (by decide) (by norm_num) (by norm_num)

private lemma kill_r3_53 {a : ℕ} {P : Finset ℕ}
    (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hsq : Squarefree (2 ^ a + 1))
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q))
    (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P) (hd : 53 ∣ a / 8) : False := by
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨k, hk⟩ := hd
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  have ha_eq : a = (8 * 53) * k := by omega
  have hpow_dvd : 2 ^ (8 * 53) + 1 ∣ 2 ^ a + 1 := by
    rw [ha_eq]
    exact two_pow_add_one_dvd_of_odd_mul hk_odd
  have h1697 : 1697 ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed p_1697 dvd_w_1697_8_53
  have h43 : 43 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h257 p_43 (by decide) (by decide) (by norm_num)
  have h11 : 11 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h43 p_11 (by decide) (by decide) (by norm_num)
  have h283 : 283 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h1697 p_283 (by decide) (by decide) (by norm_num)
  have h71 : 71 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h283 p_71 (by decide) (by decide) (by norm_num)
  have hprod_dvd : 257 * 1697 ∣ 2 ^ (8 * 53) + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) dvd_w_257_8_53 dvd_w_1697_8_53
  set Q : ℕ := (2 ^ (8 * 53) + 1) / (257 * 1697)
  have hQ_mul : (257 * 1697) * Q = 2 ^ (8 * 53) + 1 := Nat.mul_div_cancel' hprod_dvd
  have hmod3_424 := OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.two_pow_mod_three_of_even (⟨212, by norm_num⟩ : Even (8 * 53))
  have hQ_mod3 : Q % 3 = 2 := by
    have hmul_mod := congrArg (fun n : ℕ => n % 3) hQ_mul
    rw [Nat.mul_mod] at hmul_mod
    norm_num at hmul_mod
    omega
  obtain ⟨r, hr_pr, hr_Q, hr_mod3⟩ := exists_prime_dvd_mod3_eq_two hQ_mod3
  have hr_424 : r ∣ 2 ^ (8 * 53) + 1 := dvd_trans hr_Q ⟨257 * 1697, by rw [← hQ_mul]; ring⟩
  have hr_mem : r ∈ P := mem_P_of_dvd_two_pow_add_one ha_eq hk_odd hP_pr hseed hr_pr hr_424
  have hr257 : r ≠ 257 := by
    rintro rfl
    have hsq257 : 257 * 257 ∣ 2 ^ a + 1 := by
      obtain ⟨t, ht⟩ := hr_Q
      exact dvd_trans ⟨1697 * t, by rw [← hQ_mul, ht]; ring⟩ hpow_dvd
    exact (by decide : (257 : ℕ) ≠ 1) (Nat.isUnit_iff.mp (hsq 257 hsq257))
  have hr1697 : r ≠ 1697 := by
    rintro rfl
    have hsq1697 : 1697 * 1697 ∣ 2 ^ a + 1 := by
      obtain ⟨t, ht⟩ := hr_Q
      exact dvd_trans ⟨257 * t, by rw [← hQ_mul, ht]; ring⟩ hpow_dvd
    exact (by decide : (1697 : ℕ) ≠ 1) (Nat.isUnit_iff.mp (hsq 1697 hsq1697))
  have hev424 : Even (8 * 53) := ⟨212, by norm_num⟩
  have hr11 : r ≠ 11 := by
    rintro rfl
    exact not_dvd_two_pow_even_add_one_of_mod4_three hev424 p_11 (by decide) hr_424
  have hr71 : r ≠ 71 := by
    rintro rfl
    exact not_dvd_two_pow_even_add_one_of_mod4_three hev424 p_71 (by decide) hr_424
  have hv3 : ∑ q ∈ P, (q + 1).factorization 3 = 5 :=
    sum_v3_eq_five ha8 hev (fun q hq => ⟨(hP q hq).1, (hP q hq).2.2.1⟩) hbal
  have hvr : 1 ≤ (r + 1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by rw [pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega))
  have hv257 : 1 ≤ (257 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hv1697 : 1 ≤ (1697 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hv11 : 1 ≤ (11 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hv71 : 2 ≤ (71 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hr_not : r ∉ ({257, 1697, 11, 71} : Finset ℕ) := by simp [hr257, hr1697, hr11, hr71]
  have hsub : ({r, 257, 1697, 11, 71} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hle : ∑ q ∈ ({r, 257, 1697, 11, 71} : Finset ℕ), (q + 1).factorization 3 ≤
      ∑ q ∈ P, (q + 1).factorization 3 :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hr_not, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  omega


private lemma r3_prime_survives {a p : ℕ} {P : Finset ℕ}
    (ha8 : 8 ≤ a) (hev : Even a) (h8 : a % 16 = 8) (hsq : Squarefree (2 ^ a + 1))
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q))
    (hseed : 2 ^ a + 1 ∣ ∏ q ∈ P, q) (h257 : 257 ∈ P)
    (hp : p.Prime) (hd : p ∣ a / 8) :
    p = 13 ∨ (23 ≤ p ∧ p ∉ ({29, 31, 37, 43, 47, 53, 67, 89, 97} : Finset ℕ)) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hd
    omega
  by_cases hp13 : p = 13
  · exact Or.inl hp13
  right
  constructor
  · by_contra hlt
    have hlt' : p < 23 := by omega
    have h2le := hp.two_le
    interval_cases p <;> first
      | (norm_num at hp; done)
      | exact absurd rfl hp2
      | exact absurd rfl hp13
      | exact kill_r3_3 ha8 hev h8 hP hbal hseed h257 hd
      | exact kill_r3_5 ha8 hev h8 hP hbal hseed h257 hd
      | exact kill_r3_7 ha8 hev h8 hP hbal hseed h257 hd
      | exact kill_r3_11 ha8 hev h8 hP hbal hseed h257 hd
      | exact kill_r3_17 ha8 hev h8 hP hbal hseed h257 hd
      | exact kill_r3_19 ha8 hev h8 hP hbal hseed h257 hd
  · intro hbad
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbad
    rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_r3_29 ha8 hev h8 hP hbal hseed h257 hd
    · exact kill_r3_31 ha8 hev h8 hP hbal hseed h257 hd
    · exact kill_r3_37 ha8 hev h8 hP hbal hseed h257 hd
    · exact kill_r3_43 ha8 hev h8 hP hbal hseed h257 hd
    · exact kill_r3_47 ha8 hev h8 hP hbal hseed h257 hd
    · exact kill_r3_53 ha8 hev h8 hsq hP hbal hseed h257 hd
    · exact kill_r3_67 ha8 hev h8 hP hbal hseed h257 hd
    · exact kill_r3_89 ha8 hev h8 hP hbal hseed h257 hd
    · exact kill_r3_97 ha8 hev h8 hP hbal hseed h257 hd

end R3Sieves
section PeelingAndAssembly

private lemma main_peel_and_assemble {a : ℕ}
    (ha8 : 8 ≤ a) (h4a : 4 ∣ a) (hcop30 : Nat.Coprime (2 ^ a + 1) 30) (hsq : Squarefree (2 ^ a + 1))
    (P : Finset ℕ) (hP1 : 1 ≤ P.card) (hPle : P.card ≤ a - 7)
    (hPprop : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q))
    (h243 : 243 ∣ (∏ q ∈ P, ordCompl[2] (q + 1)))
    (hseed : 2 ^ a + 1 ∣ (∏ q ∈ P, q))
    (hled : ∑ q ∈ P, (q + 1).factorization 2 = a - 7)
    (hmass : (∏ q ∈ P, (1 + 1 / (q : ℚ))) < 2 / (256 / 243 : ℚ)) :
    False ∨
    (12 ≤ a ∧ a % 8 = 4 ∧ 17 ∣ 2 ^ a + 1 ∧ Nat.Coprime (2 ^ a + 1) 30 ∧ Squarefree (2 ^ a + 1) ∧
      (∀ p : ℕ, p.Prime → p ∣ a / 4 → 37 ≤ p ∧ p ∉ ({41, 59, 67, 71, 79, 97} : Finset ℕ)) ∧
      ∃ P' : Finset ℕ, 1 ≤ P'.card ∧ P'.card ≤ a - 8 ∧
        (∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 17 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) ∧
        ((2 ^ a + 1) / 17) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 27 * (∏ q ∈ P', q) ∧
        27 ∣ (∏ q ∈ P', ordCompl[2] (q + 1)) ∧ (2 ^ a + 1) / 17 ∣ (∏ q ∈ P', q) ∧
        ∑ q ∈ P', (q + 1).factorization 2 = a - 8 ∧ ∑ q ∈ P', (q + 1).factorization 3 = 3 ∧
        (∏ q ∈ P', (1 + 1 / (q : ℚ))) < (459 / 256 : ℚ)) ∨
    (a = 8 ∨ (24 ≤ a ∧ a % 16 = 8 ∧ 257 ∣ 2 ^ a + 1 ∧ Nat.Coprime (2 ^ a + 1) 30 ∧ Squarefree (2 ^ a + 1) ∧
      (∀ p : ℕ, p.Prime → p ∣ a / 8 → p = 13 ∨ (23 ≤ p ∧ p ∉ ({29, 31, 37, 43, 47, 53, 67, 89, 97} : Finset ℕ))) ∧
      ∃ P' : Finset ℕ, 1 ≤ P'.card ∧ P'.card ≤ a - 12 ∧
        (∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({11, 23, 43, 137, 257, 547} : Finset ℕ)) ∧
        ((2 ^ a + 1) / 257) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 27 * (∏ q ∈ P', q) ∧
        27 ∣ (∏ q ∈ P', ordCompl[2] (q + 1)) ∧ (2 ^ a + 1) / 257 ∣ (∏ q ∈ P', q) ∧
        ∑ q ∈ P', (q + 1).factorization 2 = a - 12 ∧ ∑ q ∈ P', (q + 1).factorization 3 = 3 ∧
        (∏ q ∈ P', (1 + 1 / (q : ℚ))) < (6939 / 4096 : ℚ))) ∨
    (8 ≤ a ∧ Nat.Coprime (2 ^ a + 1) 30 ∧ Squarefree (2 ^ a + 1) ∧
      (∃ r u : ℕ, 20 ≤ r ∧ r ∉ ({21, 23, 32, 36, 38, 39} : Finset ℕ) ∧ Odd u ∧ a = 2 ^ r * u ∧
        ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 2 ^ (r + 1) = 1) ∧
      ∃ P1 : Finset ℕ, 1 ≤ P1.card ∧ P1.card ≤ a - 7 ∧
        (∀ q ∈ P1, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) ∧
        (2 ^ a + 1) * (∏ q ∈ P1, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P1, q) ∧
        243 ∣ (∏ q ∈ P1, ordCompl[2] (q + 1)) ∧ 2 ^ a + 1 ∣ (∏ q ∈ P1, q) ∧
        ∑ q ∈ P1, (q + 1).factorization 2 = a - 7 ∧ ∑ q ∈ P1, (q + 1).factorization 3 = 5 ∧
        (∏ q ∈ P1, (1 + 1 / (q : ℚ))) < (243 / 128 : ℚ)) := by
  have hev : Even a := by obtain ⟨t, ht⟩ := h4a; exact ⟨2 * t, by omega⟩
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hPprop p hp).1
  have hv3 : ∑ q ∈ P, (q + 1).factorization 3 = 5 :=
    sum_v3_eq_five ha8 hev (fun q hq => ⟨(hPprop q hq).1, (hPprop q hq).2.2.1⟩) hbal
  obtain ⟨r, u, hr2, hu, haru⟩ := exists_two_pow_odd_of_four_dvd ha8 h4a
  have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 ∨ (5 ≤ r ∧ r ≤ 19) ∨ r ∈ ({21, 23, 32, 36, 38, 39} : Finset ℕ) ∨
      (20 ≤ r ∧ r ∉ ({21, 23, 32, 36, 38, 39} : Finset ℕ)) := by
    by_cases h20 : 20 ≤ r
    · by_cases hbad : r ∈ ({21, 23, 32, 36, 38, 39} : Finset ℕ)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbad))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h20, hbad⟩))))
    · have : r = 2 ∨ r = 3 ∨ r = 4 ∨ (5 ≤ r ∧ r ≤ 19) := by omega
      rcases this with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  rcases hr_cases with rfl | rfl | rfl | ⟨hr5, hr19⟩ | hrbad | ⟨hr20, hrnot⟩
  · -- r = 2
    right; left
    have h4mod : a % 8 = 4 := by obtain ⟨t, rfl⟩ := hu; omega
    have h17_dvd : 17 ∣ 2 ^ a + 1 := dvd_trans sqMod_w_17_2 (by rw [haru]; exact two_pow_add_one_dvd_of_odd_mul hu)
    have h17_mem : 17 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_17 sqMod_w_17_2
    have hsurv : ∀ p : ℕ, p.Prime → p ∣ a / 4 → 37 ≤ p ∧ p ∉ ({41, 59, 67, 71, 79, 97} : Finset ℕ) :=
      fun p hp hd => r2_prime_survives ha8 hev h4mod hPprop hbal hseed h17_mem hp hd
    set P' := P.erase 17
    have hP'_prop : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 17 ∧ q ∉ ({23, 137, 547} : Finset ℕ) := by
      intro q hq
      have hq17 : q ≠ 17 := (Finset.mem_erase.mp hq).1
      obtain ⟨h1, h2, h3, h4⟩ := hPprop q (Finset.mem_erase.mp hq).2
      exact ⟨h1, h2, h3, hq17, h4⟩
    have hv2_18 : (17 + 1 : ℕ).factorization 2 = 1 := by
      have hm : (17 + 1 : ℕ) = 2 * 9 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hv3_18 : (17 + 1 : ℕ).factorization 3 = 2 := by
      have hm : (17 + 1 : ℕ) = 3 ^ 2 * 2 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hord18 : ordCompl[2] (17 + 1) = 9 := by rw [hv2_18]; norm_num
    have h17_mul : 17 * ((2 ^ a + 1) / 17) = 2 ^ a + 1 := Nat.mul_div_cancel' h17_dvd
    have hbal' : ((2 ^ a + 1) / 17) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 27 * (∏ q ∈ P', q) := by
      have h1' := hbal
      rw [← Finset.mul_prod_erase P (fun q => ordCompl[2] (q + 1)) h17_mem,
        ← Finset.mul_prod_erase P (fun q => q) h17_mem, ← h17_mul, hord18] at h1'
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 153)
      calc 153 * (((2 ^ a + 1) / 17) * ∏ q ∈ P', ordCompl[2] (q + 1))
          = (17 * ((2 ^ a + 1) / 17)) * (9 * ∏ q ∈ P', ordCompl[2] (q + 1)) := by ring
        _ = 243 * (17 * ∏ q ∈ P', q) := h1'
        _ = 153 * (27 * ∏ q ∈ P', q) := by ring
    have h27' : 27 ∣ ∏ q ∈ P', ordCompl[2] (q + 1) := by
      have hprod : ∏ q ∈ P, ordCompl[2] (q + 1) = 9 * ∏ q ∈ P', ordCompl[2] (q + 1) := by
        rw [← Finset.mul_prod_erase P (fun q => ordCompl[2] (q + 1)) h17_mem, hord18]
      rw [hprod] at h243
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9) h243
    have hnot17_div : ¬ 17 ∣ (2 ^ a + 1) / 17 := fun ⟨t, ht⟩ =>
      (by decide : (17 : ℕ) ≠ 1) (Nat.isUnit_iff.mp (hsq 17 ⟨t, by rw [← h17_mul, ht]; ring⟩))
    have hcop17 : Nat.Coprime ((2 ^ a + 1) / 17) 17 := (p_17.coprime_iff_not_dvd.mpr hnot17_div).symm
    have hseed' : (2 ^ a + 1) / 17 ∣ ∏ q ∈ P', q := by
      have h1' := hseed
      rw [← h17_mul, ← Finset.mul_prod_erase P (fun q => q) h17_mem] at h1'
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 17) h1'
    have hP'1 : 1 ≤ P'.card := by
      by_contra h0
      have he : P' = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [he, Finset.prod_empty] at h27'
      exact absurd h27' (by decide)
    have hled' : ∑ q ∈ P', (q + 1).factorization 2 = a - 8 := by
      have hs := Finset.add_sum_erase P (fun q => (q + 1).factorization 2) h17_mem
      change (17 + 1).factorization 2 + ∑ q ∈ P', (q + 1).factorization 2 = ∑ q ∈ P, (q + 1).factorization 2 at hs
      rw [hv2_18, hled] at hs
      omega
    have hP'le : P'.card ≤ a - 8 := by
      have hs : ∑ _q ∈ P', 1 ≤ ∑ q ∈ P', (q + 1).factorization 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqp := (hP'_prop q hq).1
        have hq2 := (hP'_prop q hq).2.1
        obtain ⟨t, ht⟩ := hqp.odd_of_ne_two hq2
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) ⟨t + 1, by omega⟩
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hs
      omega
    have ha12 : 12 ≤ a := by omega
    have hv3' : ∑ q ∈ P', (q + 1).factorization 3 = 3 := by
      have hs := Finset.add_sum_erase P (fun q => (q + 1).factorization 3) h17_mem
      change (17 + 1).factorization 3 + ∑ q ∈ P', (q + 1).factorization 3 = ∑ q ∈ P, (q + 1).factorization 3 at hs
      rw [hv3_18, hv3] at hs
      omega
    have hmass' : (∏ q ∈ P', (1 + 1 / (q : ℚ))) < (459 / 256 : ℚ) := by
      have h1' := hmass
      rw [← Finset.mul_prod_erase P (fun q : ℕ => (1 + 1 / (q : ℚ))) h17_mem] at h1'
      change (1 + 1 / ((17 : ℕ) : ℚ)) * (∏ q ∈ P', (1 + 1 / (q : ℚ))) < 2 / (256 / 243 : ℚ) at h1'
      have h17q : (1 + 1 / ((17 : ℕ) : ℚ)) = 18 / 17 := by norm_num
      have h2q : (2 / (256 / 243 : ℚ)) = 243 / 128 := by norm_num
      rw [h17q, h2q] at h1'
      linarith
    exact ⟨ha12, h4mod, h17_dvd, hcop30, hsq, hsurv, P', hP'1, hP'le, hP'_prop,
      hbal', h27', hseed', hled', hv3', hmass'⟩
  · -- r = 3
    right; right; left
    by_cases ha_eq8 : a = 8
    · exact Or.inl ha_eq8
    right
    have ha24 : 24 ≤ a := by obtain ⟨t, rfl⟩ := hu; omega
    have h8mod : a % 16 = 8 := by obtain ⟨t, rfl⟩ := hu; omega
    have h257_dvd : 257 ∣ 2 ^ a + 1 := dvd_trans sqMod_w_257_3 (by rw [haru]; exact two_pow_add_one_dvd_of_odd_mul hu)
    have h257_mem : 257 ∈ P := mem_P_of_dvd_two_pow_add_one haru hu hP_pr hseed p_257 sqMod_w_257_3
    have hsurv : ∀ p : ℕ, p.Prime → p ∣ a / 8 →
        p = 13 ∨ (23 ≤ p ∧ p ∉ ({29, 31, 37, 43, 47, 53, 67, 89, 97} : Finset ℕ)) :=
      fun p hp hd => r3_prime_survives ha8 hev h8mod hsq hPprop hbal hseed h257_mem hp hd
    have h43_mem : 43 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h257_mem p_43 (by decide) (by decide) (by norm_num)
    have h11_mem : 11 ∈ P := mem_P_of_dvd_add_one hbal hP_pr h43_mem p_11 (by decide) (by decide) (by norm_num)
    set P1 := P.erase 257
    set P2 := P1.erase 43
    set P' := P2.erase 11
    have h43_e : 43 ∈ P1 := Finset.mem_erase.mpr ⟨by decide, h43_mem⟩
    have h11_e : 11 ∈ P2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h11_mem⟩⟩
    have hP'_prop : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({11, 23, 43, 137, 257, 547} : Finset ℕ) := by
      intro q hq
      have hq11 : q ≠ 11 := (Finset.mem_erase.mp hq).1
      have hq2 : q ∈ P2 := (Finset.mem_erase.mp hq).2
      have hq43 : q ≠ 43 := (Finset.mem_erase.mp hq2).1
      have hq1 : q ∈ P1 := (Finset.mem_erase.mp hq2).2
      have hq257 : q ≠ 257 := (Finset.mem_erase.mp hq1).1
      obtain ⟨h1, h2, h3, hforb⟩ := hPprop q (Finset.mem_erase.mp hq1).2
      refine ⟨h1, h2, h3, ?_⟩
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq11 rfl
      · exact hforb (by simp)
      · exact hq43 rfl
      · exact hforb (by simp)
      · exact hq257 rfl
      · exact hforb (by simp)
    have hv2_258 : (257 + 1 : ℕ).factorization 2 = 1 := by
      have hm : (257 + 1 : ℕ) = 2 * 129 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hv2_44 : (43 + 1 : ℕ).factorization 2 = 2 := by
      have hm : (43 + 1 : ℕ) = 2 ^ 2 * 11 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hv2_12 : (11 + 1 : ℕ).factorization 2 = 2 := by
      have hm : (11 + 1 : ℕ) = 2 ^ 2 * 3 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hord258 : ordCompl[2] (257 + 1) = 129 := by rw [hv2_258]; norm_num
    have hord44 : ordCompl[2] (43 + 1) = 11 := by rw [hv2_44]; norm_num
    have hord12 : ordCompl[2] (11 + 1) = 3 := by rw [hv2_12]; norm_num
    have h257_mul : 257 * ((2 ^ a + 1) / 257) = 2 ^ a + 1 := Nat.mul_div_cancel' h257_dvd
    have hprod_ord : ∏ q ∈ P, ordCompl[2] (q + 1) = 9 * 43 * 11 * ∏ q ∈ P', ordCompl[2] (q + 1) := by
      rw [← Finset.mul_prod_erase P (fun q => ordCompl[2] (q + 1)) h257_mem,
        ← Finset.mul_prod_erase P1 (fun q => ordCompl[2] (q + 1)) h43_e,
        ← Finset.mul_prod_erase P2 (fun q => ordCompl[2] (q + 1)) h11_e,
        hord258, hord44, hord12]
      ring
    have hprod_q : ∏ q ∈ P, q = 257 * 43 * 11 * ∏ q ∈ P', q := by
      rw [← Finset.mul_prod_erase P (fun q => q) h257_mem,
        ← Finset.mul_prod_erase P1 (fun q => q) h43_e,
        ← Finset.mul_prod_erase P2 (fun q => q) h11_e]
      ring
    have hbal' : ((2 ^ a + 1) / 257) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 27 * (∏ q ∈ P', q) := by
      have h1' := hbal
      rw [← h257_mul, hprod_ord, hprod_q] at h1'
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9 * 257 * 43 * 11)
      calc 9 * 257 * 43 * 11 * (((2 ^ a + 1) / 257) * ∏ q ∈ P', ordCompl[2] (q + 1))
          = (257 * ((2 ^ a + 1) / 257)) * (9 * 43 * 11 * ∏ q ∈ P', ordCompl[2] (q + 1)) := by ring
        _ = 243 * (257 * 43 * 11 * ∏ q ∈ P', q) := h1'
        _ = 9 * 257 * 43 * 11 * (27 * ∏ q ∈ P', q) := by ring
    have h27' : 27 ∣ ∏ q ∈ P', ordCompl[2] (q + 1) := by
      rw [hprod_ord] at h243
      have h27d : 27 ∣ (43 * 11) * ∏ q ∈ P', ordCompl[2] (q + 1) := by
        obtain ⟨t, ht⟩ := h243
        refine ⟨t, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) ?_⟩
        calc 9 * ((43 * 11) * ∏ q ∈ P', ordCompl[2] (q + 1))
            = 9 * 43 * 11 * ∏ q ∈ P', ordCompl[2] (q + 1) := by ring
          _ = 243 * t := ht
          _ = 9 * (27 * t) := by ring
      exact (by decide : Nat.Coprime 27 (43 * 11)).dvd_of_dvd_mul_left h27d
    have hnot257 : ¬ 257 ∣ (2 ^ a + 1) / 257 := fun ⟨t, ht⟩ =>
      (by decide : (257 : ℕ) ≠ 1) (Nat.isUnit_iff.mp (hsq 257 ⟨t, by rw [← h257_mul, ht]; ring⟩))
    have hnot43 : ¬ 43 ∣ (2 ^ a + 1) / 257 := fun ⟨t, ht⟩ =>
      not_dvd_two_pow_even_add_one_of_mod4_three hev p_43 (by decide) ⟨257 * t, by rw [← h257_mul, ht]; ring⟩
    have hnot11 : ¬ 11 ∣ (2 ^ a + 1) / 257 := fun ⟨t, ht⟩ =>
      not_dvd_two_pow_even_add_one_of_mod4_three hev p_11 (by decide) ⟨257 * t, by rw [← h257_mul, ht]; ring⟩
    have hcop_rem : Nat.Coprime ((2 ^ a + 1) / 257) (43 * 11) :=
      ((p_43.coprime_iff_not_dvd.mpr hnot43).symm).mul_right ((p_11.coprime_iff_not_dvd.mpr hnot11).symm)
    have hseed' : (2 ^ a + 1) / 257 ∣ ∏ q ∈ P', q := by
      have h1' := hseed
      rw [← h257_mul, hprod_q] at h1'
      have h43_11 : (2 ^ a + 1) / 257 ∣ (43 * 11) * ∏ q ∈ P', q := by
        obtain ⟨m, hm⟩ := h1'
        refine ⟨m, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 257) ?_⟩
        calc 257 * ((43 * 11) * ∏ q ∈ P', q) = 257 * 43 * 11 * ∏ q ∈ P', q := by ring
          _ = 257 * ((2 ^ a + 1) / 257) * m := hm
          _ = 257 * (((2 ^ a + 1) / 257) * m) := by ring
      exact hcop_rem.dvd_of_dvd_mul_left h43_11
    have hP'1 : 1 ≤ P'.card := by
      by_contra h0
      have he : P' = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [he, Finset.prod_empty] at h27'
      exact absurd h27' (by decide)
    have hled' : ∑ q ∈ P', (q + 1).factorization 2 = a - 12 := by
      have hs1 := Finset.add_sum_erase P (fun q => (q + 1).factorization 2) h257_mem
      have hs2 := Finset.add_sum_erase P1 (fun q => (q + 1).factorization 2) h43_e
      have hs3 := Finset.add_sum_erase P2 (fun q => (q + 1).factorization 2) h11_e
      change (257 + 1).factorization 2 + ∑ q ∈ P1, (q + 1).factorization 2 = ∑ q ∈ P, (q + 1).factorization 2 at hs1
      change (43 + 1).factorization 2 + ∑ q ∈ P2, (q + 1).factorization 2 = ∑ q ∈ P1, (q + 1).factorization 2 at hs2
      change (11 + 1).factorization 2 + ∑ q ∈ P', (q + 1).factorization 2 = ∑ q ∈ P2, (q + 1).factorization 2 at hs3
      rw [hv2_258, hled] at hs1
      rw [hv2_44] at hs2
      rw [hv2_12] at hs3
      omega
    have hP'le : P'.card ≤ a - 12 := by
      have hs : ∑ _q ∈ P', 1 ≤ ∑ q ∈ P', (q + 1).factorization 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqp := (hP'_prop q hq).1
        have hq2 := (hP'_prop q hq).2.1
        obtain ⟨t, ht⟩ := hqp.odd_of_ne_two hq2
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) ⟨t + 1, by omega⟩
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hs
      omega
    have hv3_258 : (257 + 1 : ℕ).factorization 3 = 1 := by
      have hm : (257 + 1 : ℕ) = 3 * 86 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hv3_44 : (43 + 1 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have hv3_12 : (11 + 1 : ℕ).factorization 3 = 1 := by
      have hm : (11 + 1 : ℕ) = 3 * 4 := by norm_num
      rw [hm, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hv3' : ∑ q ∈ P', (q + 1).factorization 3 = 3 := by
      have hs1 := Finset.add_sum_erase P (fun q => (q + 1).factorization 3) h257_mem
      have hs2 := Finset.add_sum_erase P1 (fun q => (q + 1).factorization 3) h43_e
      have hs3 := Finset.add_sum_erase P2 (fun q => (q + 1).factorization 3) h11_e
      change (257 + 1).factorization 3 + ∑ q ∈ P1, (q + 1).factorization 3 = ∑ q ∈ P, (q + 1).factorization 3 at hs1
      change (43 + 1).factorization 3 + ∑ q ∈ P2, (q + 1).factorization 3 = ∑ q ∈ P1, (q + 1).factorization 3 at hs2
      change (11 + 1).factorization 3 + ∑ q ∈ P', (q + 1).factorization 3 = ∑ q ∈ P2, (q + 1).factorization 3 at hs3
      rw [hv3_258, hv3] at hs1
      rw [hv3_44] at hs2
      rw [hv3_12] at hs3
      omega
    have hmass' : (∏ q ∈ P', (1 + 1 / (q : ℚ))) < (6939 / 4096 : ℚ) := by
      have h1' := hmass
      rw [← Finset.mul_prod_erase P (fun q : ℕ => (1 + 1 / (q : ℚ))) h257_mem,
        ← Finset.mul_prod_erase P1 (fun q : ℕ => (1 + 1 / (q : ℚ))) h43_e,
        ← Finset.mul_prod_erase P2 (fun q : ℕ => (1 + 1 / (q : ℚ))) h11_e] at h1'
      change (1 + 1 / ((257 : ℕ) : ℚ)) * ((1 + 1 / ((43 : ℕ) : ℚ)) *
        ((1 + 1 / ((11 : ℕ) : ℚ)) * ∏ q ∈ P', (1 + 1 / (q : ℚ)))) < 2 / (256 / 243 : ℚ) at h1'
      have hcoef : (1 + 1 / ((257 : ℕ) : ℚ)) * ((1 + 1 / ((43 : ℕ) : ℚ)) * (1 + 1 / ((11 : ℕ) : ℚ))) =
          (288 / 257 : ℚ) := by norm_num
      have h2q : (2 / (256 / 243 : ℚ)) = 243 / 128 := by norm_num
      rw [h2q] at h1'
      have hlin : (288 / 257 : ℚ) * (∏ q ∈ P', (1 + 1 / (q : ℚ))) < 243 / 128 := by
        calc (288 / 257 : ℚ) * (∏ q ∈ P', (1 + 1 / (q : ℚ)))
            = (1 + 1 / ((257 : ℕ) : ℚ)) * ((1 + 1 / ((43 : ℕ) : ℚ)) *
              ((1 + 1 / ((11 : ℕ) : ℚ)) * ∏ q ∈ P', (1 + 1 / (q : ℚ)))) := by rw [← hcoef]; ring
          _ < 243 / 128 := h1'
      linarith
    exact ⟨ha24, h8mod, h257_dvd, hcop30, hsq, hsurv, P', hP'1, hP'le, hP'_prop,
      hbal', h27', hseed', hled', hv3', hmass'⟩
  · -- r = 4
    left
    exact kill_r4 ha8 hu haru hPprop hbal h243 hseed hled
  · -- 5 <= r <= 19
    left
    interval_cases r
    · exact kill_fermat_5 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_6 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_7 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_8 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_9 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_10 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_11 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_12 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_13 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_14 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_15 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_16 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_17 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_18 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_19 ha8 hev hu haru hPprop hbal hseed
  · -- r in {21, 23, 32, 36, 38, 39}
    left
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrbad
    rcases hrbad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_fermat_21 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_23 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_32 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_36 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_38 ha8 hev hu haru hPprop hbal hseed
    · exact kill_fermat_39 ha8 hev hu haru hPprop hbal hseed
  · -- 20 <= r
    right; right; right
    have hmod_all : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 2 ^ (r + 1) = 1 := fun q hq hd =>
      prime_dvd_two_pow_even_add_one_mod (by omega) hu hq (haru ▸ hd)
    have h2q : (2 / (256 / 243 : ℚ)) = 243 / 128 := by norm_num
    rw [h2q] at hmass
    exact ⟨ha8, hcop30, hsq, ⟨r, u, hr20, hrnot, hu, haru, hmod_all⟩,
      P, hP1, hPle, hPprop, hbal, h243, hseed, hled, hv3, hmass⟩

end PeelingAndAssembly

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.H3 := by
  intro hH1 hH2 hH3
  refine ((Set.finite_singleton 8).union (hH1.union (hH2.union hH3))).subset ?_
  intro a ha
  obtain ⟨ha8, h4a, hcop30, hsq, P, hP1, hPle, hPprop, hbal, h243, hseed, hled, hmass⟩ := ha
  rcases main_peel_and_assemble ha8 h4a hcop30 hsq P hP1 hPle hPprop hbal h243 hseed hled hmass with
    h | h | h | h
  · exact h.elim
  · exact Or.inr (Or.inl h)
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H3_R1
