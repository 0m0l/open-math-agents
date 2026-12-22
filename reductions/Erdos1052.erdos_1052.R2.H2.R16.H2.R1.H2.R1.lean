import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R16.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R16.H2.R1.H2

/-!
# Divisor Elimination and 3-Adic Dichotomy for Core 3^7 at a % 4 = 2

For Erdos1052.erdos_1052.R2.H2.R16.H2.R1.H2 (a % 4 = 2 at exact core 3^7), writing u = a / 2 (odd):
1. The exact 3-adic valuation equation yields sum_{q in P'} v_3(q + 1) = 4.
2. Closure under ordCompl[2](q + 1), forbidden-prime collisions {5, 23, 137, 547}, square
   collisions, and Aurifeuillean L_79 / M_181 3-adic budget bounds eliminate d = 9 and every
   prime p < 131 except 3, plus {137, 139, 149, 163, 181, 191, 193, 197, 199}.
3. Splitting on 3 | u:
   - If 3 | u (H1): a % 12 = 6 forces 65 | 2^a + 1, putting {7, 13} subset P' and not (9 | u);
     peeling {7, 13} leaves P'' on 2^a + 1 | 65 * ... with mass bound 5265 / 4096 and sum v_3 = 4.
   - If not (3 | u) (H2): retains P' with the 3-adic budget sum v_3 = 4 and surviving prime bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1

open Finset
open scoped BigOperators

/-- Branch 3 | a / 2: a % 12 = 6, not (9 | a / 2), surviving odd primes >= 131 outside the
9 excluded primes, and {7, 13} peeled from P' leaving mass < 5265 / 4096 and sum v_3 = 4. -/
def H1 : Prop :=
  {a : ℕ | 10 ≤ a ∧ a % 12 = 6 ∧ 65 ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
    ¬ 9 ∣ a / 2 ∧
    (∀ p : ℕ, p.Prime → p ∣ a / 2 → p ≠ 3 →
      131 ≤ p ∧ p ∉ ({137, 139, 149, 163, 181, 191, 193, 197, 199} : Finset ℕ)) ∧
    ∃ P'' : Finset ℕ, 1 ≤ P''.card ∧ P''.card ≤ a - 12 ∧
      (∀ q ∈ P'', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 13 ∧
        q ∉ ({23, 137, 547} : Finset ℕ)) ∧
      ((2 ^ a + 1) / 65) * (∏ q ∈ P'', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P'', q) ∧
      81 ∣ (∏ q ∈ P'', ordCompl[2] (q + 1)) ∧
      (2 ^ a + 1) / 65 ∣ (∏ q ∈ P'', q) ∧
      ∑ q ∈ P'', (q + 1).factorization 2 = a - 12 ∧
      ∑ q ∈ P'', (q + 1).factorization 3 = 4 ∧
      (∏ q ∈ P'', (1 + 1 / (q : ℚ))) < (5265 / 4096 : ℚ)}.Finite

/-- Branch not (3 | a / 2): a % 4 = 2 with surviving odd primes >= 131 outside the 9 excluded
primes, retaining sum_{q in P'} (q + 1).factorization 3 = 4 and mass < 405 / 256. -/
def H2 : Prop :=
  {a : ℕ | 10 ≤ a ∧ a % 4 = 2 ∧ ¬ 3 ∣ a / 2 ∧ 5 ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
    (∀ p : ℕ, p.Prime → p ∣ a / 2 →
      131 ≤ p ∧ p ∉ ({137, 139, 149, 163, 181, 191, 193, 197, 199} : Finset ℕ)) ∧
    ∃ P' : Finset ℕ, 1 ≤ P'.card ∧ P'.card ≤ a - 8 ∧
      (∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) ∧
      ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q) ∧
      81 ∣ (∏ q ∈ P', ordCompl[2] (q + 1)) ∧
      (2 ^ a + 1) / 5 ∣ (∏ q ∈ P', q) ∧
      ∑ q ∈ P', (q + 1).factorization 2 = a - 8 ∧
      ∑ q ∈ P', (q + 1).factorization 3 = 4 ∧
      (∏ q ∈ P', (1 + 1 / (q : ℚ))) < (405 / 256 : ℚ)}.Finite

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

private lemma modPow_dvd_two_pow_add_one {p m : ℕ} (hp : 1 < p) (hm : modPow p 2 m = p - 1) :
    p ∣ 2 ^ m + 1 := by
  have hcast : ((2 ^ m + 1 : ℕ) : ZMod p) = 0 := by
    have h2 := modPow_cast p 2 m
    rw [hm] at h2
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
private lemma p_41 : Nat.Prime 41 := by norm_num
private lemma p_43 : Nat.Prime 43 := by norm_num
private lemma p_47 : Nat.Prime 47 := by norm_num
private lemma p_53 : Nat.Prime 53 := by norm_num
private lemma p_59 : Nat.Prime 59 := by norm_num
private lemma p_61 : Nat.Prime 61 := by norm_num
private lemma p_71 : Nat.Prime 71 := by norm_num
private lemma p_73 : Nat.Prime 73 := by norm_num
private lemma p_79 : Nat.Prime 79 := by norm_num
private lemma p_83 : Nat.Prime 83 := by norm_num
private lemma p_89 : Nat.Prime 89 := by norm_num
private lemma p_101 : Nat.Prime 101 := by norm_num
private lemma p_103 : Nat.Prime 103 := by norm_num
private lemma p_107 : Nat.Prime 107 := by norm_num
private lemma p_109 : Nat.Prime 109 := by norm_num
private lemma p_113 : Nat.Prime 113 := by norm_num
private lemma p_127 : Nat.Prime 127 := by norm_num
private lemma p_131 : Nat.Prime 131 := by norm_num
private lemma p_137 : Nat.Prime 137 := by norm_num
private lemma p_139 : Nat.Prime 139 := by norm_num
private lemma p_149 : Nat.Prime 149 := by norm_num
private lemma p_157 : Nat.Prime 157 := by norm_num
private lemma p_163 : Nat.Prime 163 := by norm_num
private lemma p_181 : Nat.Prime 181 := by norm_num
private lemma p_191 : Nat.Prime 191 := by norm_num
private lemma p_193 : Nat.Prime 193 := by norm_num
private lemma p_197 : Nat.Prime 197 := by norm_num
private lemma p_199 : Nat.Prime 199 := by norm_num
private lemma p_211 : Nat.Prime 211 := by norm_num
private lemma p_229 : Nat.Prime 229 := by norm_num
private lemma p_251 : Nat.Prime 251 := by norm_num
private lemma p_269 : Nat.Prime 269 := by norm_num
private lemma p_317 : Nat.Prime 317 := by norm_num
private lemma p_349 : Nat.Prime 349 := by norm_num
private lemma p_389 : Nat.Prime 389 := by norm_num
private lemma p_397 : Nat.Prime 397 := by norm_num
private lemma p_499 : Nat.Prime 499 := by norm_num
private lemma p_503 : Nat.Prime 503 :=
  prime_of_lucas 503 5 [2, 251] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl <;> first | exact p_2 | exact p_251) rfl rfl
private lemma p_509 : Nat.Prime 509 :=
  prime_of_lucas 509 2 [2, 2, 127] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_127) rfl rfl
private lemma p_523 : Nat.Prime 523 :=
  prime_of_lucas 523 2 [2, 3, 3, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_29) rfl rfl
private lemma p_547 : Nat.Prime 547 :=
  prime_of_lucas 547 2 [2, 3, 7, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_13) rfl rfl
private lemma p_569 : Nat.Prime 569 :=
  prime_of_lucas 569 3 [2, 2, 2, 71] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_71) rfl rfl
private lemma p_797 : Nat.Prime 797 :=
  prime_of_lucas 797 2 [2, 2, 199] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_199) rfl rfl
private lemma p_809 : Nat.Prime 809 :=
  prime_of_lucas 809 3 [2, 2, 2, 101] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_101) rfl rfl
private lemma p_997 : Nat.Prime 997 :=
  prime_of_lucas 997 7 [2, 2, 3, 83] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_83) rfl rfl
private lemma p_1069 : Nat.Prime 1069 :=
  prime_of_lucas 1069 6 [2, 2, 3, 89] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_89) rfl rfl
private lemma p_1709 : Nat.Prime 1709 :=
  prime_of_lucas 1709 3 [2, 2, 7, 61] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_61) rfl rfl
private lemma p_1789 : Nat.Prime 1789 :=
  prime_of_lucas 1789 6 [2, 2, 3, 149] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_149) rfl rfl
private lemma p_2791 : Nat.Prime 2791 :=
  prime_of_lucas 2791 6 [2, 3, 3, 5, 31] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_31) rfl rfl
private lemma p_3089 : Nat.Prime 3089 :=
  prime_of_lucas 3089 3 [2, 2, 2, 2, 193] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_193) rfl rfl
private lemma p_3541 : Nat.Prime 3541 :=
  prime_of_lucas 3541 7 [2, 2, 3, 5, 59] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_59) rfl rfl
private lemma p_3761 : Nat.Prime 3761 :=
  prime_of_lucas 3761 3 [2, 2, 2, 2, 5, 47] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_47) rfl rfl
private lemma p_3821 : Nat.Prime 3821 :=
  prime_of_lucas 3821 3 [2, 2, 5, 191] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_191) rfl rfl
private lemma p_4729 : Nat.Prime 4729 :=
  prime_of_lucas 4729 17 [2, 2, 2, 3, 197] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_197) rfl rfl
private lemma p_5581 : Nat.Prime 5581 :=
  prime_of_lucas 5581 6 [2, 2, 3, 3, 5, 31] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_31) rfl rfl
private lemma p_5669 : Nat.Prime 5669 :=
  prime_of_lucas 5669 3 [2, 2, 13, 109] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_13 | exact p_109) rfl rfl
private lemma p_5987 : Nat.Prime 5987 :=
  prime_of_lucas 5987 2 [2, 41, 73] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_41 | exact p_73) rfl rfl
private lemma p_6037 : Nat.Prime 6037 :=
  prime_of_lucas 6037 5 [2, 2, 3, 503] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_503) rfl rfl
private lemma p_8191 : Nat.Prime 8191 :=
  prime_of_lucas 8191 17 [2, 3, 3, 5, 7, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_7 | exact p_13) rfl rfl
private lemma p_9413 : Nat.Prime 9413 :=
  prime_of_lucas 9413 3 [2, 2, 13, 181] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_13 | exact p_181) rfl rfl
private lemma p_9929 : Nat.Prime 9929 :=
  prime_of_lucas 9929 3 [2, 2, 2, 17, 73] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_17 | exact p_73) rfl rfl
private lemma p_10169 : Nat.Prime 10169 :=
  prime_of_lucas 10169 3 [2, 2, 2, 31, 41] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_31 | exact p_41) rfl rfl
private lemma p_23633 : Nat.Prime 23633 :=
  prime_of_lucas 23633 5 [2, 2, 2, 2, 7, 211] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_211) rfl rfl
private lemma p_30269 : Nat.Prime 30269 :=
  prime_of_lucas 30269 3 [2, 2, 7, 23, 47] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_23 | exact p_47) rfl rfl
private lemma p_41201 : Nat.Prime 41201 :=
  prime_of_lucas 41201 3 [2, 2, 2, 2, 5, 5, 103] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_103) rfl rfl
private lemma p_58309 : Nat.Prime 58309 :=
  prime_of_lucas 58309 6 [2, 2, 3, 43, 113] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_43 | exact p_113) rfl rfl
private lemma p_94531 : Nat.Prime 94531 :=
  prime_of_lucas 94531 10 [2, 3, 5, 23, 137] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_23 | exact p_137) rfl rfl
private lemma p_101653 : Nat.Prime 101653 :=
  prime_of_lucas 101653 5 [2, 2, 3, 43, 197] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_43 | exact p_197) rfl rfl
private lemma p_189061 : Nat.Prime 189061 :=
  prime_of_lucas 189061 10 [2, 2, 3, 5, 23, 137] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_23 | exact p_137) rfl rfl
private lemma p_843589 : Nat.Prime 843589 :=
  prime_of_lucas 843589 6 [2, 2, 3, 3, 3, 73, 107] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_73 | exact p_107) rfl rfl
private lemma p_1408349 : Nat.Prime 1408349 :=
  prime_of_lucas 1408349 3 [2, 2, 17, 139, 149] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_17 | exact p_139 | exact p_149) rfl rfl
private lemma p_7807049 : Nat.Prime 7807049 :=
  prime_of_lucas 7807049 3 [2, 2, 2, 163, 5987] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_163 | exact p_5987) rfl rfl
private lemma p_15358129 : Nat.Prime 15358129 :=
  prime_of_lucas 15358129 7 [2, 2, 2, 2, 3, 53, 6037] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_53 | exact p_6037) rfl rfl
private lemma p_107367629 : Nat.Prime 107367629 :=
  prime_of_lucas 107367629 3 [2, 2, 29, 113, 8191] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_29 | exact p_113 | exact p_8191) rfl rfl

private lemma dvd_w_137_17 : 137 ∣ 2 ^ (2 * 17) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_29_7 : 29 ∣ 2 ^ (2 * 7) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_109_9 : 109 ∣ 2 ^ (2 * 9) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_229_19 : 229 ∣ 2 ^ (2 * 19) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_30269_23 : 30269 ∣ 2 ^ (2 * 23) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_107367629_29 : 107367629 ∣ 2 ^ (2 * 29) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_149_37 : 149 ∣ 2 ^ (2 * 37) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_10169_41 : 10169 ∣ 2 ^ (2 * 41) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_101653_43 : 101653 ∣ 2 ^ (2 * 43) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_15358129_53 : 15358129 ∣ 2 ^ (2 * 53) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_3541_59 : 3541 ∣ 2 ^ (2 * 59) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_1709_61 : 1709 ∣ 2 ^ (2 * 61) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_269_67 : 269 ∣ 2 ^ (2 * 67) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_569_71 : 569 ∣ 2 ^ (2 * 71) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_9929_73 : 9929 ∣ 2 ^ (2 * 73) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_1069_89 : 1069 ∣ 2 ^ (2 * 89) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_389_97 : 389 ∣ 2 ^ (2 * 97) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_809_101 : 809 ∣ 2 ^ (2 * 101) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_843589_107 : 843589 ∣ 2 ^ (2 * 107) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_5669_109 : 5669 ∣ 2 ^ (2 * 109) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_58309_113 : 58309 ∣ 2 ^ (2 * 113) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_509_127 : 509 ∣ 2 ^ (2 * 127) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_1408349_139 : 1408349 ∣ 2 ^ (2 * 139) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_1789_149 : 1789 ∣ 2 ^ (2 * 149) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_7807049_163 : 7807049 ∣ 2 ^ (2 * 163) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_3089_193 : 3089 ∣ 2 ^ (2 * 193) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_4729_197 : 4729 ∣ 2 ^ (2 * 197) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_397_11 : 397 ∣ 2 ^ (2 * 11) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_157_13 : 157 ∣ 2 ^ (2 * 13) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_3761_47 : 3761 ∣ 2 ^ (2 * 47) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_997_83 : 997 ∣ 2 ^ (2 * 83) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_41201_103 : 41201 ∣ 2 ^ (2 * 103) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_797_199 : 797 ∣ 2 ^ (2 * 199) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_5581_31 : 5581 ∣ 2 ^ (2 * 31) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_3821_191 : 3821 ∣ 2 ^ (2 * 191) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_189061_137 : 189061 ∣ 2 ^ (2 * 137) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_317_79 : 317 ∣ 2 ^ (2 * 79) + 1 :=
  modPow_dvd_two_pow_add_one (by decide) rfl
private lemma dvd_w_9413_181 : 9413 ∣ 2 ^ (2 * 181) + 1 :=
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

private lemma mem_P'_of_dvd_two_pow_add_one {a d q : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hd : d ∣ a / 2)
    (hP' : ∀ p ∈ P', p.Prime)
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ p ∈ P', p)
    (hq : q.Prime) (hq5 : q ≠ 5) (hqd : q ∣ 2 ^ (2 * d) + 1) :
    q ∈ P' := by
  obtain ⟨k, hk⟩ := hd
  have hodd_half : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
  have hdk_odd : Odd (d * k) := hk ▸ hodd_half
  have hk_odd : Odd k := (Nat.odd_mul.mp hdk_odd).2
  have ha_eq : 2 * d * k = a := by rw [mul_assoc, ← hk]; omega
  have hpow_dvd : 2 ^ (2 * d) + 1 ∣ 2 ^ a + 1 := by
    simpa [ha_eq] using two_pow_add_one_dvd_of_odd_mul (m := 2 * d) hk_odd
  have hq_2a : q ∣ 2 ^ a + 1 := dvd_trans hqd hpow_dvd
  have h5dvd : 5 ∣ 2 ^ a + 1 :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.five_dvd_two_pow_add_one_of_mod4_two ha4
  have h5mul : 5 * ((2 ^ a + 1) / 5) = 2 ^ a + 1 := Nat.mul_div_cancel' h5dvd
  have h5P : Nat.Prime 5 := by decide
  have hcop : Nat.Coprime q 5 := hq.coprime_iff_not_dvd.mpr fun hdiv =>
    hq5 ((Nat.prime_dvd_prime_iff_eq hq h5P).mp hdiv)
  have hq_div5 : q ∣ (2 ^ a + 1) / 5 :=
    hcop.dvd_of_dvd_mul_left (show q ∣ 5 * ((2 ^ a + 1) / 5) by rwa [h5mul])
  have hq_prod : q ∣ ∏ p ∈ P', p := dvd_trans hq_div5 hseed
  obtain ⟨p, hp_mem, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hq_prod
  exact ((Nat.prime_dvd_prime_iff_eq hq (hP' p hp_mem)).mp hqp).symm ▸ hp_mem

private lemma mem_P'_of_dvd_add_one {a q r : ℕ} {P' : Finset ℕ}
    (hbal : ((2 ^ a + 1) / 5) * (∏ p ∈ P', ordCompl[2] (p + 1)) = 81 * (∏ p ∈ P', p))
    (hP' : ∀ p ∈ P', p.Prime)
    (hq : q ∈ P') (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hrd : r ∣ q + 1) :
    r ∈ P' := by
  have hcop2 : Nat.Coprime r (2 ^ ((q + 1).factorization 2)) :=
    (hr.coprime_iff_not_dvd.mpr fun hdiv =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdiv)).pow_right _
  have hsplit : 2 ^ ((q + 1).factorization 2) * ordCompl[2] (q + 1) = q + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
  have hr_ord : r ∣ ordCompl[2] (q + 1) := by
    rw [← hsplit] at hrd
    exact hcop2.dvd_of_dvd_mul_left hrd
  have hr_lhs : r ∣ ((2 ^ a + 1) / 5) * ∏ p ∈ P', ordCompl[2] (p + 1) :=
    dvd_mul_of_dvd_right (dvd_trans hr_ord (Finset.dvd_prod_of_mem (fun p => ordCompl[2] (p + 1)) hq)) _
  have hr_rhs : r ∣ 81 * ∏ p ∈ P', p := hbal ▸ hr_lhs
  have hcop81 : Nat.Coprime r 81 := by
    have h81 : (81 : ℕ) = 3 ^ 4 := by norm_num
    rw [h81]
    exact (hr.coprime_iff_not_dvd.mpr fun hdiv =>
      hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hdiv)).pow_right 4
  have hr_prod : r ∣ ∏ p ∈ P', p := hcop81.dvd_of_dvd_mul_left hr_rhs
  obtain ⟨p, hp_mem, hrp⟩ := (hr.prime.dvd_finsetProd_iff _).mp hr_prod
  exact ((Nat.prime_dvd_prime_iff_eq hr (hP' p hp_mem)).mp hrp).symm ▸ hp_mem

private lemma contra_of_forb_mem {P' : Finset ℕ}
    (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    {f : ℕ} (hf_mem : f ∈ P') (hf_forb : f ∈ ({5, 23, 137, 547} : Finset ℕ)) : False := by
  have hq := hP' f hf_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf_forb
  rcases hf_forb with rfl | rfl | rfl | rfl
  · exact hq.2.2.2.1 rfl
  · exact hq.2.2.2.2 (by simp)
  · exact hq.2.2.2.2 (by simp)
  · exact hq.2.2.2.2 (by simp)

private lemma contra_of_sq_dvd_add_one {a q r : ℕ} {P' : Finset ℕ}
    (hbal : ((2 ^ a + 1) / 5) * (∏ p ∈ P', ordCompl[2] (p + 1)) = 81 * (∏ p ∈ P', p))
    (hP' : ∀ p ∈ P', p.Prime)
    (hq : q ∈ P') (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hrsq : r ^ 2 ∣ q + 1) :
    False := by
  have hcop2 : Nat.Coprime (r ^ 2) (2 ^ ((q + 1).factorization 2)) :=
    ((hr.coprime_iff_not_dvd.mpr fun hdiv =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdiv)).pow_right _).pow_left 2
  have hsplit : 2 ^ ((q + 1).factorization 2) * ordCompl[2] (q + 1) = q + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
  have hr_ord : r ^ 2 ∣ ordCompl[2] (q + 1) := by
    rw [← hsplit] at hrsq
    exact hcop2.dvd_of_dvd_mul_left hrsq
  have hr_lhs : r ^ 2 ∣ ((2 ^ a + 1) / 5) * ∏ p ∈ P', ordCompl[2] (p + 1) :=
    dvd_mul_of_dvd_right (dvd_trans hr_ord (Finset.dvd_prod_of_mem (fun p => ordCompl[2] (p + 1)) hq)) _
  have hr_rhs : r ^ 2 ∣ 81 * ∏ p ∈ P', p := hbal ▸ hr_lhs
  have hcop81 : Nat.Coprime (r ^ 2) 81 := by
    have h81 : (81 : ℕ) = 3 ^ 4 := by norm_num
    rw [h81]
    exact ((hr.coprime_iff_not_dvd.mpr fun hdiv =>
      hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hdiv)).pow_right 4).pow_left 2
  have hr_prod : r * r ∣ ∏ p ∈ P', p := by
    simpa [sq] using hcop81.dvd_of_dvd_mul_left hr_rhs
  have hsq : Squarefree (∏ p ∈ P', p) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.squarefree_prod_primes P' hP'
  exact hr.ne_one (Nat.isUnit_iff.mp (hsq r hr_prod))

private lemma sum_v3_eq_four {a : ℕ} {P' : Finset ℕ}
    (ha10 : 10 ≤ a) (ha4 : a % 4 = 2) (h5dvd : 5 ∣ 2 ^ a + 1)
    (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 3)
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q)) :
    ∑ q ∈ P', (q + 1).factorization 3 = 4 := by
  have hev : Even a := ⟨a / 2, by omega⟩
  have hmod3 := OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.two_pow_mod_three_of_even hev
  have h5mul : 5 * ((2 ^ a + 1) / 5) = 2 ^ a + 1 := Nat.mul_div_cancel' h5dvd
  have hnot3_pow : ¬ 3 ∣ 2 ^ a + 1 := fun h => by
    have hm : (2 ^ a + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    omega
  have hnot3_div5 : ¬ 3 ∣ (2 ^ a + 1) / 5 := fun ⟨k, hk⟩ =>
    hnot3_pow ⟨5 * k, by rw [← h5mul, hk]; ring⟩
  have hdiv5_ne : (2 ^ a + 1) / 5 ≠ 0 := by
    have hpow : 2 ^ 10 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha10
    have hge5 : 5 ≤ 2 ^ a + 1 := by omega
    exact (Nat.div_pos hge5 (by decide)).ne'
  have hsplit : (∏ q ∈ P', 2 ^ ((q + 1).factorization 2)) * (∏ q ∈ P', ordCompl[2] (q + 1)) =
      ∏ q ∈ P', (q + 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
  have heq_mul : ((2 ^ a + 1) / 5) * (∏ q ∈ P', (q + 1)) =
      (81 * (∏ q ∈ P', q)) * (∏ q ∈ P', 2 ^ ((q + 1).factorization 2)) := by
    calc ((2 ^ a + 1) / 5) * (∏ q ∈ P', (q + 1))
        = ((2 ^ a + 1) / 5) * ((∏ q ∈ P', ordCompl[2] (q + 1)) * (∏ q ∈ P', 2 ^ ((q + 1).factorization 2))) := by
            rw [mul_comm (∏ q ∈ P', ordCompl[2] (q + 1)), hsplit]
      _ = (((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1))) * (∏ q ∈ P', 2 ^ ((q + 1).factorization 2)) := by ring
      _ = (81 * (∏ q ∈ P', q)) * (∏ q ∈ P', 2 ^ ((q + 1).factorization 2)) := by rw [hbal]
  have hP1_ne : ∏ q ∈ P', (q + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hP_ne : ∏ q ∈ P', q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hP' q hq).1.ne_zero
  have hpow2_ne : ∏ q ∈ P', 2 ^ ((q + 1).factorization 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by decide)
  have h81P_ne : 81 * (∏ q ∈ P', q) ≠ 0 := mul_ne_zero (by decide) hP_ne
  have hfac := congrArg (fun n : ℕ => n.factorization 3) heq_mul
  rw [Nat.factorization_mul hdiv5_ne hP1_ne, Nat.factorization_mul h81P_ne hpow2_ne,
    Nat.factorization_mul (by decide : 81 ≠ 0) hP_ne, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot3_div5, zero_add] at hfac
  have h81_fac : (81 : ℕ).factorization 3 = 4 := by
    have h81 : (81 : ℕ) = 3 ^ 4 := by norm_num
    rw [h81, Nat.prime_three.factorization_pow, Finsupp.single_eq_same]
  have hP_fac : (∏ q ∈ P', q).factorization 3 = 0 := by
    rw [Nat.factorization_prod (fun q hq => (hP' q hq).1.ne_zero), Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun q hq => Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
    exact (hP' q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP' q hq).1).mp hd).symm
  have hpow2_fac : (∏ q ∈ P', 2 ^ ((q + 1).factorization 2)).factorization 3 = 0 := by
    rw [Nat.factorization_prod (fun _ _ => pow_ne_zero _ (by decide)), Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun q _ => Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  rw [h81_fac, hP_fac, hpow2_fac, add_zero, add_zero] at hfac
  rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply] at hfac
  exact hfac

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

private def checkSmall131 (x : ℕ) : Bool :=
  (x < 4) || (x % 2 == 0) || (x % 3 == 0) || (x % 5 == 0) || (x % 7 == 0) || (x % 11 == 0) ||
  ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
    83, 89, 97, 101, 103, 107, 109, 113, 127] : List ℕ).contains x

private lemma checkSmall131_all : (List.range 131).all checkSmall131 = true := by decide

private lemma prime_lt_131_mem (p : ℕ) (hp : p.Prime) (hp_lt : p < 131) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    p ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
      83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) := by
  by_contra hnot
  have hp5 : p ≠ 5 := fun h => hnot (by subst h; simp)
  have hp7 : p ≠ 7 := fun h => hnot (by subst h; simp)
  have hp11 : p ≠ 11 := fun h => hnot (by subst h; simp)
  have hn2 : ¬ 2 ∣ p := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  have hn3 : ¬ 3 ∣ p := fun hd => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hn5 : ¬ 5 ∣ p := fun hd => hp5 ((Nat.prime_dvd_prime_iff_eq p_5 hp).mp hd).symm
  have hn7 : ¬ 7 ∣ p := fun hd => hp7 ((Nat.prime_dvd_prime_iff_eq p_7 hp).mp hd).symm
  have hn11 : ¬ 11 ∣ p := fun hd => hp11 ((Nat.prime_dvd_prime_iff_eq p_11 hp).mp hd).symm
  have hp4 : 4 ≤ p := by have := hp.two_le; omega
  have hc : checkSmall131 p = true := List.all_eq_true.mp checkSmall131_all p (List.mem_range.mpr hp_lt)
  dsimp [checkSmall131] at hc
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ((((((h | h) | h) | h) | h) | h) | h)
  · omega
  · exact hn2 (Nat.dvd_of_mod_eq_zero h)
  · exact hn3 (Nat.dvd_of_mod_eq_zero h)
  · exact hn5 (Nat.dvd_of_mod_eq_zero h)
  · exact hn7 (Nat.dvd_of_mod_eq_zero h)
  · exact hn11 (Nat.dvd_of_mod_eq_zero h)
  · exact hnot (by simpa using h)

private lemma aurifeuillean_L_dvd (k : ℕ) :
    (2 ^ (2 * k + 1) - 2 ^ (k + 1) + 1) ∣ 2 ^ (2 * (2 * k + 1)) + 1 := by
  refine ⟨2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1, ?_⟩
  set A := 2 ^ (2 * k + 1)
  set B := 2 ^ (k + 1)
  have hAB : B ≤ A := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hAA : A * A = 2 ^ (2 * (2 * k + 1)) := by
    dsimp [A]
    rw [← pow_add, show (2 * k + 1) + (2 * k + 1) = 2 * (2 * k + 1) by ring]
  have hBB : B * B = 2 * A := by
    dsimp [A, B]
    rw [← pow_add, show (k + 1) + (k + 1) = 1 + (2 * k + 1) by ring, pow_add, pow_one]
  symm
  zify [hAB]
  have hAAz : (A : ℤ) * (A : ℤ) = (2 ^ (2 * (2 * k + 1)) : ℤ) := by exact_mod_cast hAA
  have hBBz : (B : ℤ) * (B : ℤ) = 2 * (A : ℤ) := by exact_mod_cast hBB
  calc ((A : ℤ) - (B : ℤ) + 1) * ((A : ℤ) + (B : ℤ) + 1)
      = (A : ℤ) * (A : ℤ) + 2 * (A : ℤ) + 1 - (B : ℤ) * (B : ℤ) := by ring
    _ = (2 ^ (2 * (2 * k + 1)) : ℤ) + 1 := by rw [hAAz, hBBz]; ring

private lemma aurifeuillean_M_dvd (k m n : ℕ) (hm : m = 2 * k + 1) (hn : n = k + 1) :
    (2 ^ m + 2 ^ n + 1) ∣ 2 ^ (2 * m) + 1 := by
  subst hm hn
  refine ⟨2 ^ (2 * k + 1) - 2 ^ (k + 1) + 1, ?_⟩
  set A := 2 ^ (2 * k + 1)
  set B := 2 ^ (k + 1)
  have hAB : B ≤ A := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hAA : A * A = 2 ^ (2 * (2 * k + 1)) := by
    dsimp [A]
    rw [← pow_add, show (2 * k + 1) + (2 * k + 1) = 2 * (2 * k + 1) by ring]
  have hBB : B * B = 2 * A := by
    dsimp [A, B]
    rw [← pow_add, show (k + 1) + (k + 1) = 1 + (2 * k + 1) by ring, pow_add, pow_one]
  symm
  zify [hAB]
  have hAAz : (A : ℤ) * (A : ℤ) = (2 ^ (2 * (2 * k + 1)) : ℤ) := by exact_mod_cast hAA
  have hBBz : (B : ℤ) * (B : ℤ) = 2 * (A : ℤ) := by exact_mod_cast hBB
  calc ((A : ℤ) + (B : ℤ) + 1) * ((A : ℤ) - (B : ℤ) + 1)
      = (A : ℤ) * (A : ℤ) + 2 * (A : ℤ) + 1 - (B : ℤ) * (B : ℤ) := by ring
    _ = (2 ^ (2 * (2 * k + 1)) : ℤ) + 1 := by rw [hAAz, hBBz]; ring

end StructuralLemmas

section DivisorKills

private lemma kill_5 {a : ℕ} (ha4 : a % 4 = 2) (hsq : Squarefree (2 ^ a + 1))
    (hd : 5 ∣ a / 2) : False := by
  obtain ⟨k, hk⟩ := hd
  have hodd_half : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
  rw [hk] at hodd_half
  have hk_odd : Odd k := (Nat.odd_mul.mp hodd_half).2
  have ha_eq : 10 * k = a := by omega
  have h1025 : 2 ^ 10 + 1 ∣ 2 ^ a + 1 := by
    simpa [ha_eq] using two_pow_add_one_dvd_of_odd_mul (m := 10) hk_odd
  have h25 : 5 * 5 ∣ 2 ^ a + 1 := dvd_trans (by norm_num : 5 * 5 ∣ 2 ^ 10 + 1) h1025
  exact (by decide : (5 : ℕ) ≠ 1) (Nat.isUnit_iff.mp (hsq 5 h25))

private lemma kill_17 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 17 ∣ a / 2) : False := by
  have hmem : 137 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_137 (by decide) dvd_w_137_17
  exact contra_of_forb_mem hP' hmem (by simp)

private lemma kill_7 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 7 ∣ a / 2) : False := by
  have hq : 29 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_29 (by decide) dvd_w_29_7
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_9 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 9 ∣ a / 2) : False := by
  have hq : 109 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_109 (by decide) dvd_w_109_9
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_19 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 19 ∣ a / 2) : False := by
  have hq : 229 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_229 (by decide) dvd_w_229_19
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_23 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 23 ∣ a / 2) : False := by
  have hq : 30269 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_30269 (by decide) dvd_w_30269_23
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_29 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 29 ∣ a / 2) : False := by
  have hq : 107367629 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_107367629 (by decide) dvd_w_107367629_29
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_37 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 37 ∣ a / 2) : False := by
  have hq : 149 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_149 (by decide) dvd_w_149_37
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_41 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 41 ∣ a / 2) : False := by
  have hq : 10169 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_10169 (by decide) dvd_w_10169_41
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_43 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 43 ∣ a / 2) : False := by
  have hq : 101653 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_101653 (by decide) dvd_w_101653_43
  have hf : 137 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_137 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_53 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 53 ∣ a / 2) : False := by
  have hq : 15358129 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_15358129 (by decide) dvd_w_15358129_53
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_59 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 59 ∣ a / 2) : False := by
  have hq : 3541 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_3541 (by decide) dvd_w_3541_59
  have hf : 23 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_23 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_61 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 61 ∣ a / 2) : False := by
  have hq : 1709 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_1709 (by decide) dvd_w_1709_61
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_67 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 67 ∣ a / 2) : False := by
  have hq : 269 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_269 (by decide) dvd_w_269_67
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_71 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 71 ∣ a / 2) : False := by
  have hq : 569 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_569 (by decide) dvd_w_569_71
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_73 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 73 ∣ a / 2) : False := by
  have hq : 9929 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_9929 (by decide) dvd_w_9929_73
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_89 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 89 ∣ a / 2) : False := by
  have hq : 1069 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_1069 (by decide) dvd_w_1069_89
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_97 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 97 ∣ a / 2) : False := by
  have hq : 389 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_389 (by decide) dvd_w_389_97
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_101 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 101 ∣ a / 2) : False := by
  have hq : 809 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_809 (by decide) dvd_w_809_101
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_107 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 107 ∣ a / 2) : False := by
  have hq : 843589 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_843589 (by decide) dvd_w_843589_107
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_109 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 109 ∣ a / 2) : False := by
  have hq : 5669 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_5669 (by decide) dvd_w_5669_109
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_113 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 113 ∣ a / 2) : False := by
  have hq : 58309 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_58309 (by decide) dvd_w_58309_113
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_127 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 127 ∣ a / 2) : False := by
  have hq : 509 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_509 (by decide) dvd_w_509_127
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_139 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 139 ∣ a / 2) : False := by
  have hq : 1408349 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_1408349 (by decide) dvd_w_1408349_139
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_149 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 149 ∣ a / 2) : False := by
  have hq : 1789 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_1789 (by decide) dvd_w_1789_149
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_163 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 163 ∣ a / 2) : False := by
  have hq : 7807049 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_7807049 (by decide) dvd_w_7807049_163
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_193 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 193 ∣ a / 2) : False := by
  have hq : 3089 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_3089 (by decide) dvd_w_3089_193
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_197 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 197 ∣ a / 2) : False := by
  have hq : 4729 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_4729 (by decide) dvd_w_4729_197
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) hq
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_11 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 11 ∣ a / 2) : False := by
  have h1 : 397 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_397 (by decide) dvd_w_397_11
  have h2 : 199 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h1
    p_199 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h2
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_13 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 13 ∣ a / 2) : False := by
  have h1 : 157 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_157 (by decide) dvd_w_157_13
  have h2 : 79 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h1
    p_79 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h2
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_47 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 47 ∣ a / 2) : False := by
  have h1 : 3761 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_3761 (by decide) dvd_w_3761_47
  have h2 : 19 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h1
    p_19 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h2
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_83 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 83 ∣ a / 2) : False := by
  have h1 : 997 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_997 (by decide) dvd_w_997_83
  have h2 : 499 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h1
    p_499 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h2
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_103 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 103 ∣ a / 2) : False := by
  have h1 : 41201 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_41201 (by decide) dvd_w_41201_103
  have h2 : 109 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h1
    p_109 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h2
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_199 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 199 ∣ a / 2) : False := by
  have h1 : 797 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_797 (by decide) dvd_w_797_199
  have h2 : 19 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h1
    p_19 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h2
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_31 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 31 ∣ a / 2) : False := by
  have h1 : 5581 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_5581 (by decide) dvd_w_5581_31
  have h2 : 2791 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h1
    p_2791 (by decide) (by decide) (by norm_num)
  have h3 : 349 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h2
    p_349 (by decide) (by decide) (by norm_num)
  have hf : 5 ∈ P' := mem_P'_of_dvd_add_one hbal (fun p hp => (hP' p hp).1) h3
    p_5 (by decide) (by decide) (by norm_num)
  exact contra_of_forb_mem hP' hf (by simp)

private lemma kill_191 {a : ℕ} {P' : Finset ℕ}
    (ha4 : a % 4 = 2) (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 191 ∣ a / 2) : False := by
  have h1 : 3821 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd (fun p hp => (hP' p hp).1)
    hseed p_3821 (by decide) dvd_w_3821_191
  exact contra_of_sq_dvd_add_one hbal (fun p hp => (hP' p hp).1) h1
    p_7 (by decide) (by decide) (by norm_num)

private lemma kill_137 {a : ℕ} {P' : Finset ℕ}
    (ha10 : 10 ≤ a) (ha4 : a % 4 = 2) (h5dvd : 5 ∣ 2 ^ a + 1)
    (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 137 ∣ a / 2) : False := by
  have hP'_pr : ∀ p ∈ P', p.Prime := fun p hp => (hP' p hp).1
  have h1 : 189061 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd hP'_pr hseed p_189061 (by decide) dvd_w_189061_137
  have h2 : 94531 ∈ P' := mem_P'_of_dvd_add_one hbal hP'_pr h1 p_94531 (by decide) (by decide) (by norm_num)
  have h3 : 23633 ∈ P' := mem_P'_of_dvd_add_one hbal hP'_pr h2 p_23633 (by decide) (by decide) (by norm_num)
  have h4 : 101 ∈ P' := mem_P'_of_dvd_add_one hbal hP'_pr h3 p_101 (by decide) (by decide) (by norm_num)
  have h5 : 17 ∈ P' := mem_P'_of_dvd_add_one hbal hP'_pr h4 p_17 (by decide) (by decide) (by norm_num)
  have hv3 : ∑ q ∈ P', (q + 1).factorization 3 = 4 :=
    sum_v3_eq_four ha10 ha4 h5dvd (fun q hq => ⟨(hP' q hq).1, (hP' q hq).2.2.1⟩) hbal
  have hv23633 : 2 ≤ (23633 + 1 : ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hv101 : 1 ≤ (101 + 1 : ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hv17 : 2 ≤ (17 + 1 : ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hsub : ({23633, 101, 17} : Finset ℕ) ⊆ P' := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hle : ∑ q ∈ ({23633, 101, 17} : Finset ℕ), (q + 1).factorization 3 ≤
      ∑ q ∈ P', (q + 1).factorization 3 :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  omega

private lemma not_dvd_L79_of_modPow {p : ℕ} (hp : 1 < p)
    (hne : (modPow p 2 79 + 1) % p ≠ modPow p 2 40 % p) :
    ¬ p ∣ (2 ^ 79 - 2 ^ 40 + 1) := by
  intro hd
  have : Fact (1 < p) := ⟨hp⟩
  have hle40 : 2 ^ 40 ≤ 2 ^ 79 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hadd : (2 ^ 79 - 2 ^ 40 + 1) + 2 ^ 40 = 2 ^ 79 + 1 := by omega
  have h0 : ((2 ^ 79 - 2 ^ 40 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have h1 := congrArg (fun n : ℕ => (n : ZMod p)) hadd
  rw [Nat.cast_add, h0, zero_add, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_pow,
    ← modPow_cast p 2 79, ← modPow_cast p 2 40, ← Nat.cast_one, ← Nat.cast_add] at h1
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  exact hne hv.symm

private lemma L79_mod_three : (2 ^ 79 - 2 ^ 40 + 1) % 3 = 2 := by
  have hle40 : 2 ^ 40 ≤ 2 ^ 79 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 40 ≤ 79)
  have hadd : (2 ^ 79 - 2 ^ 40 + 1) + 2 ^ 40 = 2 ^ 79 + 1 := by omega
  have h1 := congrArg (fun n : ℕ => (n : ZMod 3)) hadd
  rw [Nat.cast_add (2 ^ 79 - 2 ^ 40 + 1) (2 ^ 40), Nat.cast_add (2 ^ 79) 1, Nat.cast_one] at h1
  rw [Nat.cast_pow, Nat.cast_pow, ← modPow_cast 3 2 79, ← modPow_cast 3 2 40] at h1
  have hm79 : modPow 3 2 79 = 2 := rfl
  have hm40 : modPow 3 2 40 = 1 := rfl
  rw [hm79, hm40] at h1
  have hz : ((2 ^ 79 - 2 ^ 40 + 1 : ℕ) : ZMod 3) = (2 : ZMod 3) := add_right_cancel h1
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast] at hv
  have hv2 : ((2 : ZMod 3)).val = 2 := rfl
  omega

private lemma kill_79 {a : ℕ} {P' : Finset ℕ}
    (ha10 : 10 ≤ a) (ha4 : a % 4 = 2) (h5dvd : 5 ∣ 2 ^ a + 1)
    (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 79 ∣ a / 2) : False := by
  have hP'_pr : ∀ p ∈ P', p.Prime := fun p hp => (hP' p hp).1
  have h317 : 317 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd hP'_pr hseed p_317 (by decide) dvd_w_317_79
  have h53 : 53 ∈ P' := mem_P'_of_dvd_add_one hbal hP'_pr h317 p_53 (by decide) (by decide) (by norm_num)
  let L79 : ℕ := 2 ^ 79 - 2 ^ 40 + 1
  have hL79_mod3 : L79 % 3 = 2 := L79_mod_three
  have hL79_dvd : L79 ∣ 2 ^ (2 * 79) + 1 := aurifeuillean_L_dvd 39
  obtain ⟨r, hr_pr, hr_L79, hr_mod3⟩ := exists_prime_dvd_mod3_eq_two hL79_mod3
  have hr5 : r ≠ 5 := by
    rintro rfl
    exact not_dvd_L79_of_modPow (by decide) (by decide) hr_L79
  have hr317 : r ≠ 317 := by
    rintro rfl
    exact not_dvd_L79_of_modPow (by decide) (by decide) hr_L79
  have hr53 : r ≠ 53 := by
    rintro rfl
    exact not_dvd_L79_of_modPow (by decide) (by decide) hr_L79
  have hr_mem : r ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd hP'_pr hseed hr_pr hr5 (dvd_trans hr_L79 hL79_dvd)
  have hv3 : ∑ q ∈ P', (q + 1).factorization 3 = 4 :=
    sum_v3_eq_four ha10 ha4 h5dvd (fun q hq => ⟨(hP' q hq).1, (hP' q hq).2.2.1⟩) hbal
  have hvr : 1 ≤ (r + 1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by rw [pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega))
  have hv53 : 3 ≤ (53 + 1 : ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hv317 : 1 ≤ (317 + 1 : ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hr_not : r ∉ ({53, 317} : Finset ℕ) := by simp [hr53, hr317]
  have hsub : ({r, 53, 317} : Finset ℕ) ⊆ P' := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hle : ∑ q ∈ ({r, 53, 317} : Finset ℕ), (q + 1).factorization 3 ≤
      ∑ q ∈ P', (q + 1).factorization 3 :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hr_not, Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  omega

private lemma not_dvd_M181_of_modPow {p : ℕ} (hp : 1 < p)
    (hne : (modPow p 2 181 + modPow p 2 91 + 1) % p ≠ 0) :
    ¬ p ∣ (2 ^ 181 + 2 ^ 91 + 1) := by
  intro hd
  have : Fact (1 < p) := ⟨hp⟩
  have h0 : ((2 ^ 181 + 2 ^ 91 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_pow,
    ← modPow_cast p 2 181, ← modPow_cast p 2 91, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add] at h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast, ZMod.val_zero] at hv
  exact hne hv

private lemma M181_mod_three : (2 ^ 181 + 2 ^ 91 + 1) % 3 = 2 := by
  have h1 : ((2 ^ 181 + 2 ^ 91 + 1 : ℕ) : ZMod 3) =
      ((modPow 3 2 181 + modPow 3 2 91 + 1 : ℕ) : ZMod 3) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_pow,
      ← modPow_cast 3 2 181, ← modPow_cast 3 2 91, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have hm : modPow 3 2 181 + modPow 3 2 91 + 1 = 5 := rfl
  rw [hm] at h1
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_natCast] at hv
  have hv5 : ((5 : ℕ) : ZMod 3).val = 2 := rfl
  omega

private lemma kill_181 {a : ℕ} {P' : Finset ℕ}
    (ha10 : 10 ≤ a) (ha4 : a % 4 = 2) (h5dvd : 5 ∣ 2 ^ a + 1)
    (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q) (hd : 181 ∣ a / 2) : False := by
  have hP'_pr : ∀ p ∈ P', p.Prime := fun p hp => (hP' p hp).1
  have h9413 : 9413 ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd hP'_pr hseed p_9413 (by decide) dvd_w_9413_181
  have h523 : 523 ∈ P' := mem_P'_of_dvd_add_one hbal hP'_pr h9413 p_523 (by decide) (by decide) (by norm_num)
  have h131 : 131 ∈ P' := mem_P'_of_dvd_add_one hbal hP'_pr h523 p_131 (by decide) (by decide) (by norm_num)
  have h11 : 11 ∈ P' := mem_P'_of_dvd_add_one hbal hP'_pr h131 p_11 (by decide) (by decide) (by norm_num)
  let M181 : ℕ := 2 ^ 181 + 2 ^ 91 + 1
  have hM181_mod3 : M181 % 3 = 2 := M181_mod_three
  have hM181_dvd : M181 ∣ 2 ^ (2 * 181) + 1 := aurifeuillean_M_dvd 90 181 91 rfl rfl
  obtain ⟨r, hr_pr, hr_M181, hr_mod3⟩ := exists_prime_dvd_mod3_eq_two hM181_mod3
  have hr5 : r ≠ 5 := by
    rintro rfl
    exact not_dvd_M181_of_modPow (by decide) (by decide) hr_M181
  have hr9413 : r ≠ 9413 := by
    rintro rfl
    exact not_dvd_M181_of_modPow (by decide) (by decide) hr_M181
  have hr131 : r ≠ 131 := by
    rintro rfl
    exact not_dvd_M181_of_modPow (by decide) (by decide) hr_M181
  have hr11 : r ≠ 11 := by
    rintro rfl
    exact not_dvd_M181_of_modPow (by decide) (by decide) hr_M181
  have hr_mem : r ∈ P' := mem_P'_of_dvd_two_pow_add_one ha4 hd hP'_pr hseed hr_pr hr5 (dvd_trans hr_M181 hM181_dvd)
  have hv3 : ∑ q ∈ P', (q + 1).factorization 3 = 4 :=
    sum_v3_eq_four ha10 ha4 h5dvd (fun q hq => ⟨(hP' q hq).1, (hP' q hq).2.2.1⟩) hbal
  have hvr : 1 ≤ (r + 1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by rw [pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega))
  have hv9413 : 2 ≤ (9413 + 1 : ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hv131 : 1 ≤ (131 + 1 : ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hv11 : 1 ≤ (11 + 1 : ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have hr_not : r ∉ ({9413, 131, 11} : Finset ℕ) := by simp [hr9413, hr131, hr11]
  have hsub : ({r, 9413, 131, 11} : Finset ℕ) ⊆ P' := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hle : ∑ q ∈ ({r, 9413, 131, 11} : Finset ℕ), (q + 1).factorization 3 ≤
      ∑ q ∈ P', (q + 1).factorization 3 :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hr_not, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  omega

private lemma prime_survives {a p : ℕ} {P' : Finset ℕ}
    (ha10 : 10 ≤ a) (ha4 : a % 4 = 2) (h5dvd : 5 ∣ 2 ^ a + 1) (hsq : Squarefree (2 ^ a + 1))
    (hP' : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ))
    (hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q))
    (hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q)
    (hp : p.Prime) (hd : p ∣ a / 2) (hp3 : p ≠ 3) :
    131 ≤ p ∧ p ∉ ({137, 139, 149, 163, 181, 191, 193, 197, 199} : Finset ℕ) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hd
    omega
  constructor
  · by_contra hlt
    have hlt' : p < 131 := by omega
    have hmem := prime_lt_131_mem p hp hlt' hp2 hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_5 ha4 hsq hd
    · exact kill_7 ha4 hP' hbal hseed hd
    · exact kill_11 ha4 hP' hbal hseed hd
    · exact kill_13 ha4 hP' hbal hseed hd
    · exact kill_17 ha4 hP' hseed hd
    · exact kill_19 ha4 hP' hbal hseed hd
    · exact kill_23 ha4 hP' hbal hseed hd
    · exact kill_29 ha4 hP' hbal hseed hd
    · exact kill_31 ha4 hP' hbal hseed hd
    · exact kill_37 ha4 hP' hbal hseed hd
    · exact kill_41 ha4 hP' hbal hseed hd
    · exact kill_43 ha4 hP' hbal hseed hd
    · exact kill_47 ha4 hP' hbal hseed hd
    · exact kill_53 ha4 hP' hbal hseed hd
    · exact kill_59 ha4 hP' hbal hseed hd
    · exact kill_61 ha4 hP' hbal hseed hd
    · exact kill_67 ha4 hP' hbal hseed hd
    · exact kill_71 ha4 hP' hbal hseed hd
    · exact kill_73 ha4 hP' hbal hseed hd
    · exact kill_79 ha10 ha4 h5dvd hP' hbal hseed hd
    · exact kill_83 ha4 hP' hbal hseed hd
    · exact kill_89 ha4 hP' hbal hseed hd
    · exact kill_97 ha4 hP' hbal hseed hd
    · exact kill_101 ha4 hP' hbal hseed hd
    · exact kill_103 ha4 hP' hbal hseed hd
    · exact kill_107 ha4 hP' hbal hseed hd
    · exact kill_109 ha4 hP' hbal hseed hd
    · exact kill_113 ha4 hP' hbal hseed hd
    · exact kill_127 ha4 hP' hbal hseed hd
  · intro hbad
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbad
    rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_137 ha10 ha4 h5dvd hP' hbal hseed hd
    · exact kill_139 ha4 hP' hbal hseed hd
    · exact kill_149 ha4 hP' hbal hseed hd
    · exact kill_163 ha4 hP' hbal hseed hd
    · exact kill_181 ha10 ha4 h5dvd hP' hbal hseed hd
    · exact kill_191 ha4 hP' hbal hseed hd
    · exact kill_193 ha4 hP' hbal hseed hd
    · exact kill_197 ha4 hP' hbal hseed hd
    · exact kill_199 ha4 hP' hbal hseed hd

end DivisorKills

section PeelingAndAssembly

private lemma two_pow_three_pow_mod_seven (k : ℕ) : (2 ^ 3) ^ k % 7 = 1 := by
  induction k with
  | zero => simp
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num

private lemma not_seven_dvd_two_pow_add_one (n : ℕ) : ¬ 7 ∣ 2 ^ n + 1 := by
  have hn : n = 3 * (n / 3) + n % 3 := by omega
  have hmod : 2 ^ n % 7 = (2 ^ (n % 3)) % 7 := by
    conv_lhs => rw [hn]
    rw [pow_add, pow_mul, Nat.mul_mod, two_pow_three_pow_mod_seven, one_mul, Nat.mod_mod]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;>
    · rw [h] at hmod; norm_num at hmod; omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.H2 := by
  intro hH1 hH2
  refine (hH1.union hH2).subset ?_
  rintro a ⟨ha10, ha4, h5dvd, hsq, P', hP'1, hP'le, hP'prop, hbal, h81, hseed, hled, hmass⟩
  have hv3 : ∑ q ∈ P', (q + 1).factorization 3 = 4 :=
    sum_v3_eq_four ha10 ha4 h5dvd (fun q hq => ⟨(hP'prop q hq).1, (hP'prop q hq).2.2.1⟩) hbal
  have hsurv : ∀ p : ℕ, p.Prime → p ∣ a / 2 → p ≠ 3 →
      131 ≤ p ∧ p ∉ ({137, 139, 149, 163, 181, 191, 193, 197, 199} : Finset ℕ) :=
    fun p hp hd hp3 => prime_survives ha10 ha4 h5dvd hsq hP'prop hbal hseed hp hd hp3
  by_cases h3u : 3 ∣ a / 2
  · left
    have hnot9 : ¬ 9 ∣ a / 2 := fun hd9 => kill_9 ha4 hP'prop hbal hseed hd9
    obtain ⟨k, hk⟩ := h3u
    have hodd_half : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
    rw [hk] at hodd_half
    have hk_odd : Odd k := (Nat.odd_mul.mp hodd_half).2
    have ha_mod12 : a % 12 = 6 := by
      obtain ⟨t, rfl⟩ := hk_odd
      have ha_eq2 : a = 2 * (a / 2) := by omega
      omega
    have ha_eq6 : 6 * k = a := by omega
    have h65dvd : 65 ∣ 2 ^ a + 1 := by
      simpa [ha_eq6] using two_pow_add_one_dvd_of_odd_mul (m := 6) hk_odd
    have hP'_pr : ∀ p ∈ P', p.Prime := fun p hp => (hP'prop p hp).1
    have h13_mem : 13 ∈ P' := by
      refine mem_P'_of_dvd_two_pow_add_one ha4 ⟨k, hk⟩ hP'_pr hseed p_13 (by decide) ?_
      norm_num
    have h7_mem : 7 ∈ P' :=
      mem_P'_of_dvd_add_one hbal hP'_pr h13_mem p_7 (by decide) (by decide) (by norm_num)
    have h7_erase : 7 ∈ P'.erase 13 := Finset.mem_erase.mpr ⟨by decide, h7_mem⟩
    set P1 := P'.erase 13
    set P'' := P1.erase 7
    have hP''prop : ∀ q ∈ P'', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 13 ∧
        q ∉ ({23, 137, 547} : Finset ℕ) := by
      intro q hq
      have hq7 : q ≠ 7 := (Finset.mem_erase.mp hq).1
      have hq1 : q ∈ P1 := (Finset.mem_erase.mp hq).2
      have hq13 : q ≠ 13 := (Finset.mem_erase.mp hq1).1
      obtain ⟨hp1, hp2, hp3, hp5, hpforb⟩ := hP'prop q (Finset.mem_erase.mp hq1).2
      exact ⟨hp1, hp2, hp3, hp5, hq7, hq13, hpforb⟩
    have hv2_14 : (13 + 1 : ℕ).factorization 2 = 1 := by
      have h14 : (13 + 1 : ℕ) = 2 * 7 := by norm_num
      rw [h14, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hv2_8 : (7 + 1 : ℕ).factorization 2 = 3 := by
      have h8 : (7 + 1 : ℕ) = 2 ^ 3 := by norm_num
      rw [h8, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    have hord14 : ordCompl[2] (13 + 1) = 7 := by rw [hv2_14]; norm_num
    have hord8 : ordCompl[2] (7 + 1) = 1 := by rw [hv2_8]; norm_num
    have h65_eq : 5 * (13 * ((2 ^ a + 1) / 65)) = 2 ^ a + 1 := by
      have h := Nat.mul_div_cancel' h65dvd
      linarith
    have hdiv5_eq : (2 ^ a + 1) / 5 = 13 * ((2 ^ a + 1) / 65) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
      rw [Nat.mul_div_cancel' h5dvd, h65_eq]
    have hprod_ord : ∏ q ∈ P', ordCompl[2] (q + 1) = 7 * ∏ q ∈ P'', ordCompl[2] (q + 1) := by
      rw [← Finset.mul_prod_erase P' (fun q => ordCompl[2] (q + 1)) h13_mem,
        ← Finset.mul_prod_erase P1 (fun q => ordCompl[2] (q + 1)) h7_erase,
        hord14, hord8, one_mul]
    have hprod_q : ∏ q ∈ P', q = 13 * 7 * ∏ q ∈ P'', q := by
      rw [← Finset.mul_prod_erase P' (fun q => q) h13_mem,
        ← Finset.mul_prod_erase P1 (fun q => q) h7_erase]
      ring
    have hbal'' : ((2 ^ a + 1) / 65) * (∏ q ∈ P'', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P'', q) := by
      have h1' := hbal
      rw [hdiv5_eq, hprod_ord, hprod_q] at h1'
      have h91 : 91 * (((2 ^ a + 1) / 65) * ∏ q ∈ P'', ordCompl[2] (q + 1)) =
          91 * (81 * ∏ q ∈ P'', q) := by
        calc 91 * (((2 ^ a + 1) / 65) * ∏ q ∈ P'', ordCompl[2] (q + 1))
            = (13 * ((2 ^ a + 1) / 65)) * (7 * ∏ q ∈ P'', ordCompl[2] (q + 1)) := by ring
          _ = 81 * (13 * 7 * ∏ q ∈ P'', q) := h1'
          _ = 91 * (81 * ∏ q ∈ P'', q) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 91) h91
    have h81'' : 81 ∣ ∏ q ∈ P'', ordCompl[2] (q + 1) := by
      rw [hprod_ord] at h81
      exact (by decide : Nat.Coprime 81 7).dvd_of_dvd_mul_left h81
    have hnot7_div65 : ¬ 7 ∣ (2 ^ a + 1) / 65 := fun ⟨t, ht⟩ =>
      not_seven_dvd_two_pow_add_one a ⟨65 * t, by rw [← Nat.mul_div_cancel' h65dvd, ht]; ring⟩
    have hcop7 : Nat.Coprime ((2 ^ a + 1) / 65) 7 :=
      (p_7.coprime_iff_not_dvd.mpr hnot7_div65).symm
    have hseed'' : (2 ^ a + 1) / 65 ∣ ∏ q ∈ P'', q := by
      have h1' := hseed
      rw [hdiv5_eq, hprod_q] at h1'
      have h7d : (2 ^ a + 1) / 65 ∣ 7 * ∏ q ∈ P'', q := by
        obtain ⟨m, hm⟩ := h1'
        refine ⟨m, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13) ?_⟩
        calc 13 * (7 * ∏ q ∈ P'', q) = 13 * 7 * ∏ q ∈ P'', q := by ring
          _ = 13 * ((2 ^ a + 1) / 65) * m := hm
          _ = 13 * ((2 ^ a + 1) / 65 * m) := by ring
      exact hcop7.dvd_of_dvd_mul_left h7d
    have hP''1 : 1 ≤ P''.card := by
      by_contra h0
      have he : P'' = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [he, Finset.prod_empty] at h81''
      exact absurd h81'' (by decide)
    have hled'' : ∑ q ∈ P'', (q + 1).factorization 2 = a - 12 := by
      have hs1 := Finset.add_sum_erase P' (fun q => (q + 1).factorization 2) h13_mem
      have hs2 := Finset.add_sum_erase P1 (fun q => (q + 1).factorization 2) h7_erase
      change (13 + 1).factorization 2 + ∑ q ∈ P1, (q + 1).factorization 2 =
        ∑ q ∈ P', (q + 1).factorization 2 at hs1
      change (7 + 1).factorization 2 + ∑ q ∈ P'', (q + 1).factorization 2 =
        ∑ q ∈ P1, (q + 1).factorization 2 at hs2
      rw [hv2_14, hled] at hs1
      rw [hv2_8] at hs2
      omega
    have hP''le : P''.card ≤ a - 12 := by
      have h1s : ∑ _q ∈ P'', 1 ≤ ∑ q ∈ P'', (q + 1).factorization 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqp := (hP''prop q hq).1
        have hq2 := (hP''prop q hq).2.1
        obtain ⟨t, ht⟩ := hqp.odd_of_ne_two hq2
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) ⟨t + 1, by omega⟩
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1s
      omega
    have hv3'' : ∑ q ∈ P'', (q + 1).factorization 3 = 4 := by
      have hs1 := Finset.add_sum_erase P' (fun q => (q + 1).factorization 3) h13_mem
      have hs2 := Finset.add_sum_erase P1 (fun q => (q + 1).factorization 3) h7_erase
      change (13 + 1).factorization 3 + ∑ q ∈ P1, (q + 1).factorization 3 =
        ∑ q ∈ P', (q + 1).factorization 3 at hs1
      change (7 + 1).factorization 3 + ∑ q ∈ P'', (q + 1).factorization 3 =
        ∑ q ∈ P1, (q + 1).factorization 3 at hs2
      have h14v3 : (13 + 1 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      have h8v3 : (7 + 1 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      rw [h14v3, hv3] at hs1
      rw [h8v3] at hs2
      omega
    have hmass'' : (∏ q ∈ P'', (1 + 1 / (q : ℚ))) < (5265 / 4096 : ℚ) := by
      have h1' := hmass
      rw [← Finset.mul_prod_erase P' (fun q : ℕ => (1 + 1 / (q : ℚ))) h13_mem,
        ← Finset.mul_prod_erase P1 (fun q : ℕ => (1 + 1 / (q : ℚ))) h7_erase] at h1'
      change (1 + 1 / ((13 : ℕ) : ℚ)) * ((1 + 1 / ((7 : ℕ) : ℚ)) * (∏ q ∈ P'', (1 + 1 / (q : ℚ)))) <
        (405 / 256 : ℚ) at h1'
      have hcoef : (1 + 1 / ((13 : ℕ) : ℚ)) * (1 + 1 / ((7 : ℕ) : ℚ)) = (16 / 13 : ℚ) := by norm_num
      linarith
    exact ⟨ha10, ha_mod12, h65dvd, hsq, hnot9, hsurv, P'', hP''1, hP''le, hP''prop,
      hbal'', h81'', hseed'', hled'', hv3'', hmass''⟩
  · right
    have hsurv2 : ∀ p : ℕ, p.Prime → p ∣ a / 2 →
        131 ≤ p ∧ p ∉ ({137, 139, 149, 163, 181, 191, 193, 197, 199} : Finset ℕ) :=
      fun p hp hd => hsurv p hp hd (fun h3 => h3u (h3 ▸ hd))
    exact ⟨ha10, ha4, h3u, h5dvd, hsq, hsurv2, P', hP'1, hP'le, hP'prop,
      hbal, h81, hseed, hled, hv3, hmass⟩

end PeelingAndAssembly

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1

