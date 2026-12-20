import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R16.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R16.H2.R1.H2.R1.H2

/-!
# Extending the odd-divisor sieve for core 3^7 at a % 4 = 2, 3 not dividing a / 2

For a in the parent set every prime p dividing u = a / 2 satisfies 131 <= p. If p also divides u
then 2^(2p) + 1 divides 2^a + 1, so every prime factor q of 2^(2p) + 1 other than 5 lies in P'.
Each odd prime r other than 3 dividing q + 1 then lies in P' as well (it divides the odd part of
q + 1, hence 81 times the product of P'). A forced prime in the excluded set (5, 23, 137, 547), a
square r^2 dividing q + 1, or one prime r dividing q1 + 1 and q2 + 1 for two forced primes q1, q2
contradicts the squarefree product of P'. Explicit certificates (Lucas primality and modular
powers) do this for 157 primes p in [131, 1500).

Remaining cases:
- H1: u has a prime factor in the explicit list of survivors below 1500.
- H2: every prime factor of u is at least 1500.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1_H2_R1

/-- Some prime factor of a / 2 lies in the explicit list of uneliminated primes below 1500. -/
def H1 : Prop :=
  {a : ℕ | 10 ≤ a ∧ a % 4 = 2 ∧ ¬ 3 ∣ a / 2 ∧ 5 ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
    (∃ p ∈ ({131, 151, 157, 173, 239, 283, 317, 353, 367, 373, 443, 557, 593, 607, 643, 653, 661, 677, 683, 701, 757, 769, 797, 821, 829, 857, 887, 907, 953, 977, 983, 1031, 1193, 1213, 1279, 1291, 1373, 1429, 1433, 1447, 1459, 1499} : Finset ℕ), p ∣ a / 2) ∧
    ∃ P' : Finset ℕ, 1 ≤ P'.card ∧ P'.card ≤ a - 8 ∧
      (∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) ∧
      ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q) ∧
      81 ∣ (∏ q ∈ P', ordCompl[2] (q + 1)) ∧
      (2 ^ a + 1) / 5 ∣ (∏ q ∈ P', q) ∧
      ∑ q ∈ P', (q + 1).factorization 2 = a - 8 ∧
      ∑ q ∈ P', (q + 1).factorization 3 = 4 ∧
      (∏ q ∈ P', (1 + 1 / (q : ℚ))) < (405 / 256 : ℚ)}.Finite

/-- Every prime factor of a / 2 is at least 1500. -/
def H2 : Prop :=
  {a : ℕ | 10 ≤ a ∧ a % 4 = 2 ∧ ¬ 3 ∣ a / 2 ∧ 5 ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
    (∀ p : ℕ, p.Prime → p ∣ a / 2 → 1500 ≤ p) ∧
    ∃ P' : Finset ℕ, 1 ≤ P'.card ∧ P'.card ≤ a - 8 ∧
      (∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) ∧
      ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q) ∧
      81 ∣ (∏ q ∈ P', ordCompl[2] (q + 1)) ∧
      (2 ^ a + 1) / 5 ∣ (∏ q ∈ P', q) ∧
      ∑ q ∈ P', (q + 1).factorization 2 = a - 8 ∧
      ∑ q ∈ P', (q + 1).factorization 3 = 4 ∧
      (∏ q ∈ P', (1 + 1 / (q : ℚ))) < (405 / 256 : ℚ)}.Finite

section Certificates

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
private lemma p_37 : Nat.Prime 37 := by norm_num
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
private lemma p_97 : Nat.Prime 97 := by norm_num
private lemma p_103 : Nat.Prime 103 := by norm_num
private lemma p_107 : Nat.Prime 107 := by norm_num
private lemma p_109 : Nat.Prime 109 := by norm_num
private lemma p_113 : Nat.Prime 113 := by norm_num
private lemma p_127 : Nat.Prime 127 := by norm_num
private lemma p_137 : Nat.Prime 137 := by norm_num
private lemma p_139 : Nat.Prime 139 := by norm_num
private lemma p_149 : Nat.Prime 149 := by norm_num
private lemma p_151 : Nat.Prime 151 := by norm_num
private lemma p_167 : Nat.Prime 167 := by norm_num
private lemma p_179 : Nat.Prime 179 := by norm_num
private lemma p_181 : Nat.Prime 181 := by norm_num
private lemma p_191 : Nat.Prime 191 := by norm_num
private lemma p_193 : Nat.Prime 193 := by norm_num
private lemma p_197 : Nat.Prime 197 := by norm_num
private lemma p_199 : Nat.Prime 199 := by norm_num
private lemma p_211 : Nat.Prime 211 := by norm_num
private lemma p_229 : Nat.Prime 229 := by norm_num
private lemma p_239 : Nat.Prime 239 := by norm_num
private lemma p_241 : Nat.Prime 241 := by norm_num
private lemma p_251 : Nat.Prime 251 := by norm_num
private lemma p_257 : Nat.Prime 257 := by norm_num
private lemma p_293 : Nat.Prime 293 := by norm_num
private lemma p_307 : Nat.Prime 307 := by norm_num
private lemma p_331 : Nat.Prime 331 := by norm_num
private lemma p_347 : Nat.Prime 347 := by norm_num
private lemma p_353 : Nat.Prime 353 := by norm_num
private lemma p_359 : Nat.Prime 359 := by norm_num
private lemma p_367 : Nat.Prime 367 := by norm_num
private lemma p_373 : Nat.Prime 373 := by norm_num
private lemma p_389 : Nat.Prime 389 := by norm_num
private lemma p_397 : Nat.Prime 397 := by norm_num
private lemma p_421 : Nat.Prime 421 := by norm_num
private lemma p_439 : Nat.Prime 439 := by norm_num
private lemma p_449 : Nat.Prime 449 := by norm_num
private lemma p_457 : Nat.Prime 457 := by norm_num
private lemma p_463 : Nat.Prime 463 := by norm_num
private lemma p_467 : Nat.Prime 467 := by norm_num
private lemma p_479 : Nat.Prime 479 := by norm_num
private lemma p_541 : Nat.Prime 541 := by norm_num
private lemma p_547 : Nat.Prime 547 := by norm_num
private lemma p_569 : Nat.Prime 569 := by norm_num
private lemma p_571 : Nat.Prime 571 := by norm_num
private lemma p_599 : Nat.Prime 599 := by norm_num
private lemma p_613 : Nat.Prime 613 := by norm_num
private lemma p_617 : Nat.Prime 617 := by norm_num
private lemma p_641 : Nat.Prime 641 := by norm_num
private lemma p_647 : Nat.Prime 647 := by norm_num
private lemma p_673 : Nat.Prime 673 := by norm_num
private lemma p_709 : Nat.Prime 709 := by norm_num
private lemma p_743 : Nat.Prime 743 := by norm_num
private lemma p_787 : Nat.Prime 787 := by norm_num
private lemma p_811 : Nat.Prime 811 := by norm_num
private lemma p_829 : Nat.Prime 829 := by norm_num
private lemma p_839 : Nat.Prime 839 := by norm_num
private lemma p_877 : Nat.Prime 877 := by norm_num
private lemma p_887 : Nat.Prime 887 := by norm_num
private lemma p_919 : Nat.Prime 919 := by norm_num
private lemma p_941 : Nat.Prime 941 := by norm_num
private lemma p_947 : Nat.Prime 947 := by norm_num
private lemma p_967 : Nat.Prime 967 := by norm_num
private lemma p_1013 : Nat.Prime 1013 := by norm_num
private lemma p_1021 : Nat.Prime 1021 := by norm_num
private lemma p_1039 : Nat.Prime 1039 := by norm_num
private lemma p_1049 : Nat.Prime 1049 := by norm_num
private lemma p_1061 : Nat.Prime 1061 := by norm_num
private lemma p_1093 : Nat.Prime 1093 := by norm_num
private lemma p_1103 : Nat.Prime 1103 := by norm_num
private lemma p_1109 : Nat.Prime 1109 := by norm_num
private lemma p_1123 : Nat.Prime 1123 := by norm_num
private lemma p_1129 : Nat.Prime 1129 := by norm_num
private lemma p_1163 : Nat.Prime 1163 := by norm_num
private lemma p_1171 : Nat.Prime 1171 := by norm_num
private lemma p_1181 : Nat.Prime 1181 := by norm_num
private lemma p_1201 : Nat.Prime 1201 := by norm_num
private lemma p_1229 : Nat.Prime 1229 := by norm_num
private lemma p_1231 : Nat.Prime 1231 := by norm_num
private lemma p_1237 : Nat.Prime 1237 := by norm_num
private lemma p_1259 : Nat.Prime 1259 := by norm_num
private lemma p_1279 : Nat.Prime 1279 := by norm_num
private lemma p_1283 : Nat.Prime 1283 := by norm_num
private lemma p_1289 : Nat.Prime 1289 := by norm_num
private lemma p_1321 : Nat.Prime 1321 := by norm_num
private lemma p_1381 : Nat.Prime 1381 := by norm_num
private lemma p_1399 : Nat.Prime 1399 := by norm_num
private lemma p_1439 : Nat.Prime 1439 := by norm_num
private lemma p_1481 : Nat.Prime 1481 := by norm_num
private lemma p_1483 : Nat.Prime 1483 := by norm_num
private lemma p_1487 : Nat.Prime 1487 := by norm_num
private lemma p_1549 : Nat.Prime 1549 := by norm_num
private lemma p_1559 : Nat.Prime 1559 := by norm_num
private lemma p_1601 : Nat.Prime 1601 := by norm_num
private lemma p_1637 : Nat.Prime 1637 := by norm_num
private lemma p_1709 : Nat.Prime 1709 := by norm_num
private lemma p_1733 : Nat.Prime 1733 := by norm_num
private lemma p_1879 : Nat.Prime 1879 := by norm_num
private lemma p_1933 : Nat.Prime 1933 := by norm_num
private lemma p_1949 : Nat.Prime 1949 := by norm_num
private lemma p_1997 : Nat.Prime 1997 := by norm_num
private lemma p_2069 : Nat.Prime 2069 := by norm_num
private lemma p_2153 : Nat.Prime 2153 := by norm_num
private lemma p_2309 : Nat.Prime 2309 := by norm_num
private lemma p_2459 : Nat.Prime 2459 := by norm_num
private lemma p_2467 : Nat.Prime 2467 := by norm_num
private lemma p_2477 : Nat.Prime 2477 := by norm_num
private lemma p_2557 : Nat.Prime 2557 := by norm_num
private lemma p_2687 : Nat.Prime 2687 := by norm_num
private lemma p_2693 : Nat.Prime 2693 := by norm_num
private lemma p_2749 : Nat.Prime 2749 := by norm_num
private lemma p_2777 : Nat.Prime 2777 := by norm_num
private lemma p_2837 : Nat.Prime 2837 := by norm_num
private lemma p_2909 : Nat.Prime 2909 := by norm_num
private lemma p_2957 : Nat.Prime 2957 := by norm_num
private lemma p_3019 : Nat.Prime 3019 := by norm_num
private lemma p_3049 : Nat.Prime 3049 := by norm_num
private lemma p_3119 : Nat.Prime 3119 := by norm_num
private lemma p_3209 : Nat.Prime 3209 := by norm_num
private lemma p_3373 : Nat.Prime 3373 := by norm_num
private lemma p_3413 : Nat.Prime 3413 := by norm_num
private lemma p_3533 : Nat.Prime 3533 := by norm_num
private lemma p_3547 : Nat.Prime 3547 := by norm_num
private lemma p_3593 : Nat.Prime 3593 := by norm_num
private lemma p_3923 : Nat.Prime 3923 := by norm_num
private lemma p_3929 : Nat.Prime 3929 := by norm_num
private lemma p_3989 : Nat.Prime 3989 := by norm_num
private lemma p_4073 : Nat.Prime 4073 := by norm_num
private lemma p_4253 : Nat.Prime 4253 := by norm_num
private lemma p_4349 : Nat.Prime 4349 := by norm_num
private lemma p_4507 : Nat.Prime 4507 := by norm_num
private lemma p_4549 : Nat.Prime 4549 := by norm_num
private lemma p_4597 : Nat.Prime 4597 := by norm_num
private lemma p_4639 : Nat.Prime 4639 := by norm_num
private lemma p_4799 : Nat.Prime 4799 := by norm_num
private lemma p_5113 : Nat.Prime 5113 := by norm_num
private lemma p_5189 : Nat.Prime 5189 := by norm_num
private lemma p_5273 : Nat.Prime 5273 := by norm_num
private lemma p_5309 : Nat.Prime 5309 := by norm_num
private lemma p_5393 : Nat.Prime 5393 := by norm_num
private lemma p_5449 : Nat.Prime 5449 := by norm_num
private lemma p_5693 : Nat.Prime 5693 := by norm_num
private lemma p_5813 : Nat.Prime 5813 := by norm_num
private lemma p_5827 : Nat.Prime 5827 := by norm_num
private lemma p_6037 : Nat.Prime 6037 := by norm_num
private lemma p_6079 : Nat.Prime 6079 := by norm_num
private lemma p_6473 : Nat.Prime 6473 := by norm_num
private lemma p_6547 : Nat.Prime 6547 := by norm_num
private lemma p_6977 : Nat.Prime 6977 := by norm_num
private lemma p_7433 : Nat.Prime 7433 := by norm_num
private lemma p_7963 : Nat.Prime 7963 := by norm_num
private lemma p_8369 : Nat.Prime 8369 := by norm_num
private lemma p_8377 : Nat.Prime 8377 := by norm_num
private lemma p_8539 : Nat.Prime 8539 := by norm_num
private lemma p_8629 : Nat.Prime 8629 := by norm_num
private lemma p_8887 : Nat.Prime 8887 := by norm_num
private lemma p_9013 : Nat.Prime 9013 := by norm_num
private lemma p_9277 : Nat.Prime 9277 := by norm_num
private lemma p_9397 : Nat.Prime 9397 := by norm_num
private lemma p_9833 : Nat.Prime 9833 := by norm_num
private lemma p_10253 : Nat.Prime 10253 := by norm_num
private lemma p_11057 : Nat.Prime 11057 := by norm_num
private lemma p_11117 : Nat.Prime 11117 := by norm_num
private lemma p_11273 : Nat.Prime 11273 := by norm_num
private lemma p_11597 : Nat.Prime 11597 := by norm_num
private lemma p_12109 : Nat.Prime 12109 := by norm_num
private lemma p_12157 : Nat.Prime 12157 := by norm_num
private lemma p_12413 : Nat.Prime 12413 := by norm_num
private lemma p_12829 : Nat.Prime 12829 := by norm_num
private lemma p_12893 : Nat.Prime 12893 := by norm_num
private lemma p_13093 : Nat.Prime 13093 := by norm_num
private lemma p_13309 : Nat.Prime 13309 := by norm_num
private lemma p_14753 : Nat.Prime 14753 := by norm_num
private lemma p_16673 : Nat.Prime 16673 := by norm_num
private lemma p_17077 : Nat.Prime 17077 := by norm_num
private lemma p_18229 : Nat.Prime 18229 := by norm_num
private lemma p_18493 : Nat.Prime 18493 := by norm_num
private lemma p_19421 : Nat.Prime 19421 := by norm_num
private lemma p_19753 : Nat.Prime 19753 := by norm_num
private lemma p_20107 : Nat.Prime 20107 := by norm_num
private lemma p_21149 : Nat.Prime 21149 := by norm_num
private lemma p_23537 : Nat.Prime 23537 := by norm_num
private lemma p_23899 : Nat.Prime 23899 := by norm_num
private lemma p_24391 : Nat.Prime 24391 := by norm_num
private lemma p_25367 : Nat.Prime 25367 := by norm_num
private lemma p_25657 : Nat.Prime 25657 := by norm_num
private lemma p_27749 : Nat.Prime 27749 := by norm_num
private lemma p_29153 : Nat.Prime 29153 := by norm_num
private lemma p_29209 : Nat.Prime 29209 := by norm_num
private lemma p_30649 : Nat.Prime 30649 := by norm_num
private lemma p_30757 : Nat.Prime 30757 := by norm_num
private lemma p_31069 : Nat.Prime 31069 := by norm_num
private lemma p_31657 : Nat.Prime 31657 := by norm_num
private lemma p_34469 : Nat.Prime 34469 := by norm_num
private lemma p_34537 : Nat.Prime 34537 := by norm_num
private lemma p_35221 : Nat.Prime 35221 := by norm_num
private lemma p_36389 : Nat.Prime 36389 := by norm_num
private lemma p_36833 : Nat.Prime 36833 := by norm_num
private lemma p_40213 : Nat.Prime 40213 := by norm_num
private lemma p_40429 : Nat.Prime 40429 := by norm_num
private lemma p_41011 : Nat.Prime 41011 := by norm_num
private lemma p_41233 : Nat.Prime 41233 := by norm_num
private lemma p_42569 : Nat.Prime 42569 := by norm_num
private lemma p_44029 : Nat.Prime 44029 := by norm_num
private lemma p_47221 : Nat.Prime 47221 := by norm_num
private lemma p_47777 : Nat.Prime 47777 := by norm_num
private lemma p_47797 : Nat.Prime 47797 := by norm_num
private lemma p_48781 : Nat.Prime 48781 := by norm_num
private lemma p_51349 : Nat.Prime 51349 := by norm_num
private lemma p_51797 : Nat.Prime 51797 := by norm_num
private lemma p_52807 : Nat.Prime 52807 := by norm_num
private lemma p_58417 : Nat.Prime 58417 := by norm_num
private lemma p_59561 : Nat.Prime 59561 := by norm_num
private lemma p_61141 : Nat.Prime 61141 := by norm_num
private lemma p_61297 : Nat.Prime 61297 := by norm_num
private lemma p_62137 : Nat.Prime 62137 := by norm_num
private lemma p_63689 : Nat.Prime 63689 := by norm_num
private lemma p_67757 : Nat.Prime 67757 := by norm_num
private lemma p_71293 : Nat.Prime 71293 := by norm_num
private lemma p_76099 : Nat.Prime 76099 := by norm_num
private lemma p_78509 : Nat.Prime 78509 := by norm_num
private lemma p_82021 : Nat.Prime 82021 := by norm_num
private lemma p_82189 : Nat.Prime 82189 := by norm_num
private lemma p_86257 : Nat.Prime 86257 := by norm_num
private lemma p_86381 : Nat.Prime 86381 := by norm_num
private lemma p_91373 : Nat.Prime 91373 := by norm_num
private lemma p_92489 : Nat.Prime 92489 := by norm_num
private lemma p_97561 : Nat.Prime 97561 := by norm_num
private lemma p_98179 : Nat.Prime 98179 := by norm_num
private lemma p_109789 : Nat.Prime 109789 := by norm_num
private lemma p_114089 : Nat.Prime 114089 := by norm_num
private lemma p_116833 : Nat.Prime 116833 := by norm_num
private lemma p_119929 : Nat.Prime 119929 := by norm_num
private lemma p_132361 : Nat.Prime 132361 := by norm_num
private lemma p_133493 : Nat.Prime 133493 := by norm_num
private lemma p_136813 : Nat.Prime 136813 := by norm_num
private lemma p_151937 : Nat.Prime 151937 := by norm_num
private lemma p_152197 : Nat.Prime 152197 := by norm_num
private lemma p_152249 : Nat.Prime 152249 := by norm_num
private lemma p_157877 : Nat.Prime 157877 := by norm_num
private lemma p_269393 : Nat.Prime 269393 := by norm_num
private lemma p_292493 : Nat.Prime 292493 := by norm_num
private lemma p_328121 : Nat.Prime 328121 := by norm_num
private lemma p_328781 : Nat.Prime 328781 := by norm_num
private lemma p_529577 : Nat.Prime 529577 := by norm_num
private lemma p_585889 : Nat.Prime 585889 := by norm_num
private lemma p_587101 : Nat.Prime 587101 := by norm_num
private lemma p_589181 : Nat.Prime 589181 := by norm_num
private lemma p_617791 : Nat.Prime 617791 := by norm_num
private lemma p_627449 : Nat.Prime 627449 := by norm_num
private lemma p_685141 : Nat.Prime 685141 := by norm_num
private lemma p_695377 : Nat.Prime 695377 := by norm_num
private lemma p_713501 : Nat.Prime 713501 := by norm_num
private lemma p_802073 : Nat.Prime 802073 := by norm_num
private lemma p_947129 : Nat.Prime 947129 := by norm_num
private lemma p_956311 : Nat.Prime 956311 := by norm_num
set_option maxRecDepth 100000 in
private lemma p_1163969 : Nat.Prime 1163969 :=
  prime_of_lucas 1163969 3 [2, 2, 2, 2, 2, 2, 13, 1399] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_13, p_1399, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1177609 : Nat.Prime 1177609 :=
  prime_of_lucas 1177609 7 [2, 2, 2, 3, 139, 353] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_139, p_353, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1281089 : Nat.Prime 1281089 :=
  prime_of_lucas 1281089 3 [2, 2, 2, 2, 2, 2, 37, 541] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_37, p_541, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1320199 : Nat.Prime 1320199 :=
  prime_of_lucas 1320199 6 [2, 3, 11, 83, 241] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_11, p_83, p_241, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1369961 : Nat.Prime 1369961 :=
  prime_of_lucas 1369961 3 [2, 2, 2, 5, 29, 1181] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_5, p_29, p_1181, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1372981 : Nat.Prime 1372981 :=
  prime_of_lucas 1372981 26 [2, 2, 3, 5, 7, 7, 467] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_5, p_7, p_7, p_467, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1616359 : Nat.Prime 1616359 :=
  prime_of_lucas 1616359 3 [2, 3, 269393] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_269393, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1912621 : Nat.Prime 1912621 :=
  prime_of_lucas 1912621 6 [2, 2, 3, 5, 127, 251] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_5, p_127, p_251, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2119783 : Nat.Prime 2119783 :=
  prime_of_lucas 2119783 5 [2, 3, 7, 41, 1231] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_7, p_41, p_1231, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2206769 : Nat.Prime 2206769 :=
  prime_of_lucas 2206769 3 [2, 2, 2, 2, 107, 1289] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_107, p_1289, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2384497 : Nat.Prime 2384497 :=
  prime_of_lucas 2384497 5 [2, 2, 2, 2, 3, 3, 29, 571] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_3, p_29, p_571, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2640397 : Nat.Prime 2640397 :=
  prime_of_lucas 2640397 13 [2, 2, 3, 11, 83, 241] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_11, p_83, p_241, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2786321 : Nat.Prime 2786321 :=
  prime_of_lucas 2786321 3 [2, 2, 2, 2, 5, 29, 1201] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_5, p_29, p_1201, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_3265681 : Nat.Prime 3265681 :=
  prime_of_lucas 3265681 31 [2, 2, 2, 2, 3, 5, 11, 1237] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_5, p_11, p_1237, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_3383837 : Nat.Prime 3383837 :=
  prime_of_lucas 3383837 3 [2, 2, 29, 31, 941] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_29, p_31, p_941, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_3424073 : Nat.Prime 3424073 :=
  prime_of_lucas 3424073 3 [2, 2, 2, 17, 17, 1481] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_17, p_17, p_1481, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_4640777 : Nat.Prime 4640777 :=
  prime_of_lucas 4640777 3 [2, 2, 2, 7, 79, 1049] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_7, p_79, p_1049, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_5336381 : Nat.Prime 5336381 :=
  prime_of_lucas 5336381 3 [2, 2, 5, 7, 47, 811] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_5, p_7, p_47, p_811, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_5564249 : Nat.Prime 5564249 :=
  prime_of_lucas 5564249 3 [2, 2, 2, 829, 839] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_829, p_839, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_6307241 : Nat.Prime 6307241 :=
  prime_of_lucas 6307241 3 [2, 2, 2, 5, 19, 43, 193] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_5, p_19, p_43, p_193, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_6380281 : Nat.Prime 6380281 :=
  prime_of_lucas 6380281 7 [2, 2, 2, 3, 3, 5, 37, 479] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_5, p_37, p_479, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_6522937 : Nat.Prime 6522937 :=
  prime_of_lucas 6522937 15 [2, 2, 2, 3, 7, 41, 947] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_7, p_41, p_947, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_8518009 : Nat.Prime 8518009 :=
  prime_of_lucas 8518009 7 [2, 2, 2, 3, 257, 1381] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_257, p_1381, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_10527961 : Nat.Prime 10527961 :=
  prime_of_lucas 10527961 17 [2, 2, 2, 3, 5, 59, 1487] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_5, p_59, p_1487, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_13035571 : Nat.Prime 13035571 :=
  prime_of_lucas 13035571 3 [2, 3, 5, 293, 1483] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_293, p_1483, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_13152673 : Nat.Prime 13152673 :=
  prime_of_lucas 13152673 5 [2, 2, 2, 2, 2, 3, 3, 3, 13, 1171] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_3, p_3, p_3, p_13, p_1171, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_13155349 : Nat.Prime 13155349 :=
  prime_of_lucas 13155349 6 [2, 2, 3, 17, 59, 1093] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_17, p_59, p_1093, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_15174529 : Nat.Prime 15174529 :=
  prime_of_lucas 15174529 7 [2, 2, 2, 2, 2, 2, 2, 3, 43, 919] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_2, p_3, p_43, p_919, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_17036017 : Nat.Prime 17036017 :=
  prime_of_lucas 17036017 5 [2, 2, 2, 2, 3, 257, 1381] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_257, p_1381, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_17458241 : Nat.Prime 17458241 :=
  prime_of_lucas 17458241 3 [2, 2, 2, 2, 2, 2, 5, 89, 613] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_5, p_89, p_613, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_23237971 : Nat.Prime 23237971 :=
  prime_of_lucas 23237971 10 [2, 3, 5, 7, 239, 463] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_3, p_5, p_7, p_239, p_463, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_26071141 : Nat.Prime 26071141 :=
  prime_of_lucas 26071141 7 [2, 2, 3, 5, 293, 1483] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_5, p_293, p_1483, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_28277141 : Nat.Prime 28277141 :=
  prime_of_lucas 28277141 10 [2, 2, 5, 1123, 1259] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_5, p_1123, p_1259, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_28564009 : Nat.Prime 28564009 :=
  prime_of_lucas 28564009 7 [2, 2, 2, 3, 11, 257, 421] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_11, p_257, p_421, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_31142213 : Nat.Prime 31142213 :=
  prime_of_lucas 31142213 3 [2, 2, 421, 18493] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_421, p_18493, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_31815461 : Nat.Prime 31815461 :=
  prime_of_lucas 31815461 7 [2, 2, 5, 179, 8887] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_5, p_179, p_8887, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_33449261 : Nat.Prime 33449261 :=
  prime_of_lucas 33449261 3 [2, 2, 5, 13, 127, 1013] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_5, p_13, p_127, p_1013, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_35564761 : Nat.Prime 35564761 :=
  prime_of_lucas 35564761 19 [2, 2, 2, 3, 3, 5, 7, 11, 1283] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_5, p_7, p_11, p_1283, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_37453253 : Nat.Prime 37453253 :=
  prime_of_lucas 37453253 3 [2, 2, 83, 97, 1163] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_83, p_97, p_1163, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_46475941 : Nat.Prime 46475941 :=
  prime_of_lucas 46475941 6 [2, 2, 3, 5, 7, 239, 463] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_5, p_7, p_239, p_463, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_46635227 : Nat.Prime 46635227 :=
  prime_of_lucas 46635227 2 [2, 11, 2119783] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_11, p_2119783, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_47577889 : Nat.Prime 47577889 :=
  prime_of_lucas 47577889 11 [2, 2, 2, 2, 2, 3, 3, 3, 53, 1039] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_3, p_3, p_3, p_53, p_1039, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_49459577 : Nat.Prime 49459577 :=
  prime_of_lucas 49459577 3 [2, 2, 2, 1061, 5827] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_1061, p_5827, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_62248793 : Nat.Prime 62248793 :=
  prime_of_lucas 62248793 3 [2, 2, 2, 61, 199, 641] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_61, p_199, p_641, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_67887077 : Nat.Prime 67887077 :=
  prime_of_lucas 67887077 3 [2, 2, 19, 23, 71, 547] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_19, p_23, p_71, p_547, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_75005713 : Nat.Prime 75005713 :=
  prime_of_lucas 75005713 5 [2, 2, 2, 2, 3, 3, 167, 3119] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_3, p_167, p_3119, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_88557457 : Nat.Prime 88557457 :=
  prime_of_lucas 88557457 5 [2, 2, 2, 2, 3, 13, 139, 1021] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_13, p_139, p_1021, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_95110361 : Nat.Prime 95110361 :=
  prime_of_lucas 95110361 3 [2, 2, 2, 5, 59, 191, 211] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_5, p_59, p_191, p_211, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_144563093 : Nat.Prime 144563093 :=
  prime_of_lucas 144563093 3 [2, 2, 83, 647, 673] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_83, p_647, p_673, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_260683037 : Nat.Prime 260683037 :=
  prime_of_lucas 260683037 3 [2, 2, 239, 367, 743] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_239, p_367, p_743, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_279811361 : Nat.Prime 279811361 :=
  prime_of_lucas 279811361 13 [2, 2, 2, 2, 2, 5, 1129, 1549] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_5, p_1129, p_1549, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_592880653 : Nat.Prime 592880653 :=
  prime_of_lucas 592880653 6 [2, 2, 3, 3, 7, 13, 137, 1321] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_3, p_7, p_13, p_137, p_1321, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl

end Certificates

section Closure

private structure Ctx (a : ℕ) (P : Finset ℕ) : Prop where
  ha : a % 4 = 2
  h5 : 5 ∣ 2 ^ a + 1
  hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ)
  hbal : ((2 ^ a + 1) / 5) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P, q)
  hseed : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P, q

private lemma mem_of_dvd_prod {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {r : ℕ} (hr : r.Prime)
    (h : r ∣ ∏ q ∈ P, q) : r ∈ P := by
  obtain ⟨x, hx, hrx⟩ := (Prime.dvd_finset_prod_iff hr.prime _).mp h
  have := (Nat.prime_dvd_prime_iff_eq hr (c.hP x hx).1).mp hrx
  exact this ▸ hx

private lemma fermat_dvd {a d : ℕ} (ha : a % 4 = 2) (hd : d ∣ a / 2) :
    2 ^ (2 * d) + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hodd : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
  rw [hk] at hodd
  have hkodd : Odd k := (Nat.odd_mul.mp hodd).2
  have ha' : a = 2 * d * k := by
    have : a = 2 * (d * k) := by omega
    rw [this, mul_assoc]
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * d)) 1 hkodd
  rw [one_pow, ← pow_mul] at h
  rw [ha']
  exact h

private lemma memP_of_fermat {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {d q : ℕ} (hd : d ∣ a / 2)
    (hq : q.Prime) (hq5 : q ≠ 5) (hqd : q ∣ 2 ^ (2 * d) + 1) : q ∈ P := by
  have hqa : q ∣ 2 ^ a + 1 := hqd.trans (fermat_dvd c.ha hd)
  have h5N : 5 * ((2 ^ a + 1) / 5) = 2 ^ a + 1 := Nat.mul_div_cancel' c.h5
  rw [← h5N] at hqa
  have hcop : Nat.Coprime q 5 := (Nat.coprime_primes hq (by norm_num)).mpr hq5
  exact mem_of_dvd_prod c hq ((hcop.dvd_of_dvd_mul_left hqa).trans c.hseed)

private lemma dvd_oc {n m : ℕ} (hm : Nat.Coprime m 2) (h : m ∣ n) : m ∣ ordCompl[2] n := by
  have hsp := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [← hsp] at h
  exact (Nat.Coprime.pow_right _ hm).dvd_of_dvd_mul_left h

private lemma dvd_rhs {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {m : ℕ}
    (h : m ∣ ∏ q ∈ P, ordCompl[2] (q + 1)) : m ∣ 81 * ∏ q ∈ P, q := by
  rw [← c.hbal]
  exact dvd_mul_of_dvd_right h _

private lemma coprime_two_of_prime {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : Nat.Coprime r 2 :=
  (Nat.coprime_primes hr Nat.prime_two).mpr hr2

private lemma memP_of_succ {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {q r : ℕ} (hq : q ∈ P)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ q + 1) : r ∈ P := by
  have h1 : r ∣ ordCompl[2] (q + 1) := dvd_oc (coprime_two_of_prime hr hr2) hd
  have h2 := dvd_rhs c (h1.trans (Finset.dvd_prod_of_mem (fun x => ordCompl[2] (x + 1)) hq))
  have hcop : Nat.Coprime r 81 := by
    have : Nat.Coprime r 3 := (Nat.coprime_primes hr Nat.prime_three).mpr hr3
    simpa using this.pow_right 4
  exact mem_of_dvd_prod c hr (hcop.dvd_of_dvd_mul_left h2)

private lemma sq_false {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {r : ℕ} (hr : r.Prime) (hr3 : r ≠ 3)
    (h : r * r ∣ 81 * ∏ q ∈ P, q) : False := by
  have hcop : Nat.Coprime (r * r) 81 := by
    have : Nat.Coprime r 3 := (Nat.coprime_primes hr Nat.prime_three).mpr hr3
    have h81 : Nat.Coprime r 81 := by simpa using this.pow_right 4
    exact Nat.Coprime.mul h81 h81
  have hsf : Squarefree (∏ q ∈ P, q) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.squarefree_prod_primes P fun q hq => (c.hP q hq).1
  exact hr.ne_one (Nat.isUnit_iff.mp (hsf r (hcop.dvd_of_dvd_mul_left h)))

private lemma kill_forb {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {r : ℕ} (hr : r ∈ P)
    (h : r = 5 ∨ r = 23 ∨ r = 137 ∨ r = 547) : False := by
  obtain ⟨_, _, _, h5, hF⟩ := c.hP r hr
  rcases h with rfl | rfl | rfl | rfl
  · exact h5 rfl
  all_goals exact hF (by decide)

private lemma kill_sq {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {q r : ℕ} (hq : q ∈ P)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r * r ∣ q + 1) : False := by
  have hc2 : Nat.Coprime (r * r) 2 :=
    Nat.Coprime.mul (coprime_two_of_prime hr hr2) (coprime_two_of_prime hr hr2)
  have h1 := dvd_oc hc2 hd
  exact sq_false c hr hr3
    (dvd_rhs c (h1.trans (Finset.dvd_prod_of_mem (fun x => ordCompl[2] (x + 1)) hq)))

private lemma kill_coll {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {q₁ q₂ r : ℕ} (h₁ : q₁ ∈ P)
    (h₂ : q₂ ∈ P) (hne : q₁ ≠ q₂) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd₁ : r ∣ q₁ + 1) (hd₂ : r ∣ q₂ + 1) : False := by
  have hc := coprime_two_of_prime hr hr2
  have e1 := dvd_oc hc hd₁
  have e2 := dvd_oc hc hd₂
  have h₂' : q₂ ∈ P.erase q₁ := Finset.mem_erase.mpr ⟨fun h => hne h.symm, h₂⟩
  have hprod : ∏ x ∈ P, ordCompl[2] (x + 1) =
      ordCompl[2] (q₁ + 1) * (ordCompl[2] (q₂ + 1) *
        ∏ x ∈ (P.erase q₁).erase q₂, ordCompl[2] (x + 1)) := by
    rw [Finset.mul_prod_erase (P.erase q₁) (fun x => ordCompl[2] (x + 1)) h₂',
      Finset.mul_prod_erase P (fun x => ordCompl[2] (x + 1)) h₁]
  have hrr : r * r ∣ ∏ x ∈ P, ordCompl[2] (x + 1) := by
    rw [hprod, ← mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul e1 e2) _
  exact sq_false c hr hr3 (dvd_rhs c hrr)

end Closure

section Kills


private lemma kill_167 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 167 ∣ a / 2) : False := by
  have h0 : 75005713 ∈ P := memP_of_fermat c hd p_75005713 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 23 ∈ P := memP_of_succ c h0 p_23 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_179 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 179 ∣ a / 2) : False := by
  have h0 : 31815461 ∈ P := memP_of_fermat c hd p_31815461 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_211 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 211 ∣ a / 2) : False := by
  have h0 : 95110361 ∈ P := memP_of_fermat c hd p_95110361 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 587101 ∈ P := memP_of_succ c h0 p_587101 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 373 ∈ P := memP_of_succ c h1 p_373 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 787 ∈ P := memP_of_succ c h1 p_787 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 197 ∈ P := memP_of_succ c h3 p_197 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h2 h4 (by norm_num) p_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_223 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 223 ∣ a / 2) : False := by
  have h0 : 11597 ∈ P := memP_of_fermat c hd p_11597 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1933 ∈ P := memP_of_succ c h0 p_1933 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 967 ∈ P := memP_of_succ c h1 p_967 (by norm_num) (by norm_num) (by norm_num)
  exact kill_sq c h2 p_11 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_227 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 227 ∣ a / 2) : False := by
  have h0 : 5449 ∈ P := memP_of_fermat c hd p_5449 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_229 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 229 ∣ a / 2) : False := by
  have h0 : 2749 ∈ P := memP_of_fermat c hd p_2749 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_233 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 233 ∣ a / 2) : False := by
  have h0 : 30757 ∈ P := memP_of_fermat c hd p_30757 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_13 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_241 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 241 ∣ a / 2) : False := by
  have h0 : 2640397 ∈ P := memP_of_fermat c hd p_2640397 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1320199 ∈ P := memP_of_succ c h0 p_1320199 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_251 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 251 ∣ a / 2) : False := by
  have h0 : 1912621 ∈ P := memP_of_fermat c hd p_1912621 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 956311 ∈ P := memP_of_succ c h0 p_956311 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 17077 ∈ P := memP_of_succ c h1 p_17077 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 8539 ∈ P := memP_of_succ c h2 p_8539 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 5 ∈ P := memP_of_succ c h3 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_257 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 257 ∣ a / 2) : False := by
  have h0 : 28564009 ∈ P := memP_of_fermat c hd p_28564009 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_263 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 263 ∣ a / 2) : False := by
  have h0 : 119929 ∈ P := memP_of_fermat c hd p_119929 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_269 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 269 ∣ a / 2) : False := by
  have h0 : 2153 ∈ P := memP_of_fermat c hd p_2153 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 359 ∈ P := memP_of_succ c h0 p_359 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_271 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 271 ∣ a / 2) : False := by
  have h0 : 97561 ∈ P := memP_of_fermat c hd p_97561 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 48781 ∈ P := memP_of_succ c h0 p_48781 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 24391 ∈ P := memP_of_succ c h1 p_24391 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 3049 ∈ P := memP_of_succ c h2 p_3049 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 5 ∈ P := memP_of_succ c h3 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_277 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 277 ∣ a / 2) : False := by
  have h0 : 1109 ∈ P := memP_of_fermat c hd p_1109 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_281 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 281 ∣ a / 2) : False := by
  have h0 : 3373 ∈ P := memP_of_fermat c hd p_3373 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 241 ∈ P := memP_of_succ c h0 p_241 (by norm_num) (by norm_num) (by norm_num)
  exact kill_sq c h1 p_11 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_293 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 293 ∣ a / 2) : False := by
  have h0 : 12893 ∈ P := memP_of_fermat c hd p_12893 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 307 ∈ P := memP_of_succ c h0 p_307 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h0 h1 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_307 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 307 ∣ a / 2) : False := by
  have h0 : 1229 ∈ P := memP_of_fermat c hd p_1229 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_311 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 311 ∣ a / 2) : False := by
  have h0 : 21149 ∈ P := memP_of_fermat c hd p_21149 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_313 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 313 ∣ a / 2) : False := by
  have h0 : 42569 ∈ P := memP_of_fermat c hd p_42569 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_331 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 331 ∣ a / 2) : False := by
  have h0 : 589181 ∈ P := memP_of_fermat c hd p_589181 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 79 ∈ P := memP_of_succ c h0 p_79 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_337 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 337 ∣ a / 2) : False := by
  have h0 : 5393 ∈ P := memP_of_fermat c hd p_5393 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 29 ∈ P := memP_of_succ c h0 p_29 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_347 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 347 ∣ a / 2) : False := by
  have h0 : 2777 ∈ P := memP_of_fermat c hd p_2777 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 463 ∈ P := memP_of_succ c h0 p_463 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 29 ∈ P := memP_of_succ c h1 p_29 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_349 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 349 ∣ a / 2) : False := by
  have h0 : 8377 ∈ P := memP_of_fermat c hd p_8377 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 59 ∈ P := memP_of_succ c h0 p_59 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_359 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 359 ∣ a / 2) : False := by
  have h0 : 585889 ∈ P := memP_of_fermat c hd p_585889 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_379 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 379 ∣ a / 2) : False := by
  have h0 : 4549 ∈ P := memP_of_fermat c hd p_4549 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_383 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 383 ∣ a / 2) : False := by
  have h0 : 4597 ∈ P := memP_of_fermat c hd p_4597 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_11 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_389 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 389 ∣ a / 2) : False := by
  have h0 : 51349 ∈ P := memP_of_fermat c hd p_51349 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_397 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 397 ∣ a / 2) : False := by
  have h0 : 11117 ∈ P := memP_of_fermat c hd p_11117 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 109 ∈ P := memP_of_succ c h0 p_109 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_401 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 401 ∣ a / 2) : False := by
  have h0 : 3209 ∈ P := memP_of_fermat c hd p_3209 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_409 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 409 ∣ a / 2) : False := by
  have h0 : 1637 ∈ P := memP_of_fermat c hd p_1637 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h0 h1 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_419 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 419 ∣ a / 2) : False := by
  have h0 : 63689 ∈ P := memP_of_fermat c hd p_63689 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_421 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 421 ∣ a / 2) : False := by
  have h0 : 31142213 ∈ P := memP_of_fermat c hd p_31142213 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 829 ∈ P := memP_of_succ c h0 p_829 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_431 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 431 ∣ a / 2) : False := by
  have h0 : 91373 ∈ P := memP_of_fermat c hd p_91373 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 97 ∈ P := memP_of_succ c h0 p_97 (by norm_num) (by norm_num) (by norm_num)
  exact kill_sq c h1 p_7 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_433 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 433 ∣ a / 2) : False := by
  have h0 : 1733 ∈ P := memP_of_fermat c hd p_1733 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_17 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_439 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 439 ∣ a / 2) : False := by
  have h0 : 695377 ∈ P := memP_of_fermat c hd p_695377 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 9397 ∈ P := memP_of_succ c h0 p_9397 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h0 h1 (by norm_num) p_37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_449 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 449 ∣ a / 2) : False := by
  have h0 : 3593 ∈ P := memP_of_fermat c hd p_3593 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 599 ∈ P := memP_of_succ c h0 p_599 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_457 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 457 ∣ a / 2) : False := by
  have h0 : 71293 ∈ P := memP_of_fermat c hd p_71293 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 829 ∈ P := memP_of_succ c h0 p_829 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_461 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 461 ∣ a / 2) : False := by
  have h0 : 14753 ∈ P := memP_of_fermat c hd p_14753 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 2459 ∈ P := memP_of_succ c h0 p_2459 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_463 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 463 ∣ a / 2) : False := by
  have h0 : 46475941 ∈ P := memP_of_fermat c hd p_46475941 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 23237971 ∈ P := memP_of_succ c h0 p_23237971 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 193 ∈ P := memP_of_succ c h1 p_193 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 97 ∈ P := memP_of_succ c h2 p_97 (by norm_num) (by norm_num) (by norm_num)
  exact kill_sq c h3 p_7 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_467 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 467 ∣ a / 2) : False := by
  have h0 : 1372981 ∈ P := memP_of_fermat c hd p_1372981 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 52807 ∈ P := memP_of_succ c h0 p_52807 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h1 h2 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_479 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 479 ∣ a / 2) : False := by
  have h0 : 6380281 ∈ P := memP_of_fermat c hd p_6380281 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 12413 ∈ P := memP_of_succ c h0 p_12413 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 2069 ∈ P := memP_of_succ c h1 p_2069 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_487 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 487 ∣ a / 2) : False := by
  have h0 : 1949 ∈ P := memP_of_fermat c hd p_1949 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_491 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 491 ∣ a / 2) : False := by
  have h0 : 3929 ∈ P := memP_of_fermat c hd p_3929 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_499 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 499 ∣ a / 2) : False := by
  have h0 : 1997 ∈ P := memP_of_fermat c hd p_1997 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 37 ∈ P := memP_of_succ c h0 p_37 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 19 ∈ P := memP_of_succ c h1 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_503 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 503 ∣ a / 2) : False := by
  have h0 : 6037 ∈ P := memP_of_fermat c hd p_6037 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 3019 ∈ P := memP_of_succ c h0 p_3019 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_509 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 509 ∣ a / 2) : False := by
  have h0 : 4073 ∈ P := memP_of_fermat c hd p_4073 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 97 ∈ P := memP_of_succ c h0 p_97 (by norm_num) (by norm_num) (by norm_num)
  exact kill_sq c h1 p_7 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_521 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 521 ∣ a / 2) : False := by
  have h0 : 16673 ∈ P := memP_of_fermat c hd p_16673 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 397 ∈ P := memP_of_succ c h0 p_397 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 199 ∈ P := memP_of_succ c h1 p_199 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_523 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 523 ∣ a / 2) : False := by
  have h0 : 8369 ∈ P := memP_of_fermat c hd p_8369 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_541 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 541 ∣ a / 2) : False := by
  have h0 : 1281089 ∈ P := memP_of_fermat c hd p_1281089 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_547 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 547 ∣ a / 2) : False := by
  have h0 : 67887077 ∈ P := memP_of_fermat c hd p_67887077 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1616359 ∈ P := memP_of_succ c h0 p_1616359 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_563 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 563 ∣ a / 2) : False := by
  have h0 : 51797 ∈ P := memP_of_fermat c hd p_51797 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 89 ∈ P := memP_of_succ c h0 p_89 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_569 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 569 ∣ a / 2) : False := by
  have h0 : 47797 ∈ P := memP_of_fermat c hd p_47797 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 23899 ∈ P := memP_of_succ c h0 p_23899 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_571 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 571 ∣ a / 2) : False := by
  have h0 : 2384497 ∈ P := memP_of_fermat c hd p_2384497 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 25367 ∈ P := memP_of_succ c h0 p_25367 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 151 ∈ P := memP_of_succ c h1 p_151 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 19 ∈ P := memP_of_succ c h2 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 5 ∈ P := memP_of_succ c h3 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_577 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 577 ∣ a / 2) : False := by
  have h0 : 2309 ∈ P := memP_of_fermat c hd p_2309 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_587 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 587 ∣ a / 2) : False := by
  have h0 : 35221 ∈ P := memP_of_fermat c hd p_35221 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1601 ∈ P := memP_of_succ c h0 p_1601 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 89 ∈ P := memP_of_succ c h1 p_89 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_599 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 599 ∣ a / 2) : False := by
  have h0 : 86257 ∈ P := memP_of_fermat c hd p_86257 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 59 ∈ P := memP_of_succ c h0 p_59 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_601 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 601 ∣ a / 2) : False := by
  have h0 : 685141 ∈ P := memP_of_fermat c hd p_685141 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5113 ∈ P := memP_of_succ c h0 p_5113 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 2557 ∈ P := memP_of_succ c h1 p_2557 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 1279 ∈ P := memP_of_succ c h2 p_1279 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 5 ∈ P := memP_of_succ c h3 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_613 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 613 ∣ a / 2) : False := by
  have h0 : 17458241 ∈ P := memP_of_fermat c hd p_17458241 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 23 ∈ P := memP_of_succ c h0 p_23 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_617 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 617 ∣ a / 2) : False := by
  have h0 : 86381 ∈ P := memP_of_fermat c hd p_86381 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 4799 ∈ P := memP_of_succ c h0 p_4799 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_619 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 619 ∣ a / 2) : False := by
  have h0 : 2477 ∈ P := memP_of_fermat c hd p_2477 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 59 ∈ P := memP_of_succ c h0 p_59 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_631 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 631 ∣ a / 2) : False := by
  have h0 : 328121 ∈ P := memP_of_fermat c hd p_328121 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 18229 ∈ P := memP_of_succ c h0 p_18229 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_641 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 641 ∣ a / 2) : False := by
  have h0 : 62248793 ∈ P := memP_of_fermat c hd p_62248793 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 6977 ∈ P := memP_of_succ c h0 p_6977 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 1163 ∈ P := memP_of_succ c h1 p_1163 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 97 ∈ P := memP_of_succ c h2 p_97 (by norm_num) (by norm_num) (by norm_num)
  exact kill_sq c h3 p_7 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_647 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 647 ∣ a / 2) : False := by
  have h0 : 144563093 ∈ P := memP_of_fermat c hd p_144563093 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 617791 ∈ P := memP_of_succ c h0 p_617791 (by norm_num) (by norm_num) (by norm_num)
  exact kill_sq c h1 p_7 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_659 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 659 ∣ a / 2) : False := by
  have h0 : 5273 ∈ P := memP_of_fermat c hd p_5273 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 293 ∈ P := memP_of_succ c h0 p_293 (by norm_num) (by norm_num) (by norm_num)
  exact kill_sq c h1 p_7 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_673 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 673 ∣ a / 2) : False := by
  have h0 : 2693 ∈ P := memP_of_fermat c hd p_2693 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 449 ∈ P := memP_of_succ c h0 p_449 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_691 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 691 ∣ a / 2) : False := by
  have h0 : 11057 ∈ P := memP_of_fermat c hd p_11057 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_709 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 709 ∣ a / 2) : False := by
  have h0 : 2837 ∈ P := memP_of_fermat c hd p_2837 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 43 ∈ P := memP_of_succ c h0 p_43 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h0 h1 (by norm_num) p_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_719 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 719 ∣ a / 2) : False := by
  have h0 : 8629 ∈ P := memP_of_fermat c hd p_8629 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_727 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 727 ∣ a / 2) : False := by
  have h0 : 2909 ∈ P := memP_of_fermat c hd p_2909 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_733 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 733 ∣ a / 2) : False := by
  have h0 : 627449 ∈ P := memP_of_fermat c hd p_627449 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_739 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 739 ∣ a / 2) : False := by
  have h0 : 2957 ∈ P := memP_of_fermat c hd p_2957 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 29 ∈ P := memP_of_succ c h0 p_29 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_743 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 743 ∣ a / 2) : False := by
  have h0 : 260683037 ∈ P := memP_of_fermat c hd p_260683037 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_7 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_751 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 751 ∣ a / 2) : False := by
  have h0 : 9013 ∈ P := memP_of_fermat c hd p_9013 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 4507 ∈ P := memP_of_succ c h0 p_4507 (by norm_num) (by norm_num) (by norm_num)
  exact kill_sq c h1 p_7 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_761 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 761 ∣ a / 2) : False := by
  have h0 : 82189 ∈ P := memP_of_fermat c hd p_82189 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_773 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 773 ∣ a / 2) : False := by
  have h0 : 9277 ∈ P := memP_of_fermat c hd p_9277 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 4639 ∈ P := memP_of_succ c h0 p_4639 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_787 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 787 ∣ a / 2) : False := by
  have h0 : 47221 ∈ P := memP_of_fermat c hd p_47221 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 3373 ∈ P := memP_of_succ c h0 p_3373 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h0 h1 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_809 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 809 ∣ a / 2) : False := by
  have h0 : 6473 ∈ P := memP_of_fermat c hd p_6473 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 83 ∈ P := memP_of_succ c h0 p_83 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h1 h2 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_811 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 811 ∣ a / 2) : False := by
  have h0 : 5336381 ∈ P := memP_of_fermat c hd p_5336381 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 2687 ∈ P := memP_of_succ c h0 p_2687 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 331 ∈ P := memP_of_succ c h0 p_331 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 83 ∈ P := memP_of_succ c h2 p_83 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h1 h3 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_823 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 823 ∣ a / 2) : False := by
  have h0 : 19753 ∈ P := memP_of_fermat c hd p_19753 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 83 ∈ P := memP_of_succ c h0 p_83 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h0 h1 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_827 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 827 ∣ a / 2) : False := by
  have h0 : 36389 ∈ P := memP_of_fermat c hd p_36389 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_839 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 839 ∣ a / 2) : False := by
  have h0 : 5564249 ∈ P := memP_of_fermat c hd p_5564249 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_853 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 853 ∣ a / 2) : False := by
  have h0 : 3413 ∈ P := memP_of_fermat c hd p_3413 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 569 ∈ P := memP_of_succ c h0 p_569 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_859 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 859 ∣ a / 2) : False := by
  have h0 : 41233 ∈ P := memP_of_fermat c hd p_41233 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 389 ∈ P := memP_of_succ c h0 p_389 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_863 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 863 ∣ a / 2) : False := by
  have h0 : 62137 ∈ P := memP_of_fermat c hd p_62137 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 31069 ∈ P := memP_of_succ c h0 p_31069 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_877 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 877 ∣ a / 2) : False := by
  have h0 : 136813 ∈ P := memP_of_fermat c hd p_136813 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1021 ∈ P := memP_of_succ c h0 p_1021 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 73 ∈ P := memP_of_succ c h1 p_73 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 37 ∈ P := memP_of_succ c h2 p_37 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 19 ∈ P := memP_of_succ c h3 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h5 : 5 ∈ P := memP_of_succ c h4 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h5 (by norm_num)

private lemma kill_881 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 881 ∣ a / 2) : False := by
  have h0 : 292493 ∈ P := memP_of_fermat c hd p_292493 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_41 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_883 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 883 ∣ a / 2) : False := by
  have h0 : 3533 ∈ P := memP_of_fermat c hd p_3533 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_911 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 911 ∣ a / 2) : False := by
  have h0 : 29153 ∈ P := memP_of_fermat c hd p_29153 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 113 ∈ P := memP_of_succ c h0 p_113 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 19 ∈ P := memP_of_succ c h1 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_919 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 919 ∣ a / 2) : False := by
  have h0 : 15174529 ∈ P := memP_of_fermat c hd p_15174529 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_929 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 929 ∣ a / 2) : False := by
  have h0 : 7433 ∈ P := memP_of_fermat c hd p_7433 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 59 ∈ P := memP_of_succ c h0 p_59 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_937 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 937 ∣ a / 2) : False := by
  have h0 : 802073 ∈ P := memP_of_fermat c hd p_802073 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_13 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_941 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 941 ∣ a / 2) : False := by
  have h0 : 3383837 ∈ P := memP_of_fermat c hd p_3383837 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 3547 ∈ P := memP_of_succ c h0 p_3547 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 887 ∈ P := memP_of_succ c h1 p_887 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 37 ∈ P := memP_of_succ c h2 p_37 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 19 ∈ P := memP_of_succ c h3 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h5 : 5 ∈ P := memP_of_succ c h4 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h5 (by norm_num)

private lemma kill_947 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 947 ∣ a / 2) : False := by
  have h0 : 6522937 ∈ P := memP_of_fermat c hd p_6522937 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 23 ∈ P := memP_of_succ c h0 p_23 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_967 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 967 ∣ a / 2) : False := by
  have h0 : 328781 ∈ P := memP_of_fermat c hd p_328781 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 37 ∈ P := memP_of_succ c h0 p_37 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 1481 ∈ P := memP_of_succ c h0 p_1481 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h1 h2 (by norm_num) p_19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_971 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 971 ∣ a / 2) : False := by
  have h0 : 19421 ∈ P := memP_of_fermat c hd p_19421 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 83 ∈ P := memP_of_succ c h0 p_83 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h1 h2 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_991 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 991 ∣ a / 2) : False := by
  have h0 : 27749 ∈ P := memP_of_fermat c hd p_27749 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_997 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 997 ∣ a / 2) : False := by
  have h0 : 3989 ∈ P := memP_of_fermat c hd p_3989 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1009 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1009 ∣ a / 2) : False := by
  have h0 : 12109 ∈ P := memP_of_fermat c hd p_12109 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1013 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1013 ∣ a / 2) : False := by
  have h0 : 33449261 ∈ P := memP_of_fermat c hd p_33449261 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_7 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_1019 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1019 ∣ a / 2) : False := by
  have h0 : 61141 ∈ P := memP_of_fermat c hd p_61141 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1021 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1021 ∣ a / 2) : False := by
  have h0 : 88557457 ∈ P := memP_of_fermat c hd p_88557457 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 98179 ∈ P := memP_of_succ c h0 p_98179 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1033 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1033 ∣ a / 2) : False := by
  have h0 : 78509 ∈ P := memP_of_fermat c hd p_78509 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1039 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1039 ∣ a / 2) : False := by
  have h0 : 47577889 ∈ P := memP_of_fermat c hd p_47577889 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1049 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1049 ∣ a / 2) : False := by
  have h0 : 4640777 ∈ P := memP_of_fermat c hd p_4640777 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 347 ∈ P := memP_of_succ c h0 p_347 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 29 ∈ P := memP_of_succ c h1 p_29 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1051 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1051 ∣ a / 2) : False := by
  have h0 : 92489 ∈ P := memP_of_fermat c hd p_92489 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1061 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1061 ∣ a / 2) : False := by
  have h0 : 49459577 ∈ P := memP_of_fermat c hd p_49459577 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1177609 ∈ P := memP_of_succ c h0 p_1177609 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1063 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1063 ∣ a / 2) : False := by
  have h0 : 4253 ∈ P := memP_of_fermat c hd p_4253 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 709 ∈ P := memP_of_succ c h0 p_709 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1069 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1069 ∣ a / 2) : False := by
  have h0 : 25657 ∈ P := memP_of_fermat c hd p_25657 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 12829 ∈ P := memP_of_succ c h0 p_12829 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1087 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1087 ∣ a / 2) : False := by
  have h0 : 4349 ∈ P := memP_of_fermat c hd p_4349 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1091 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1091 ∣ a / 2) : False := by
  have h0 : 13093 ∈ P := memP_of_fermat c hd p_13093 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 6547 ∈ P := memP_of_succ c h0 p_6547 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 1637 ∈ P := memP_of_succ c h1 p_1637 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 13 ∈ P := memP_of_succ c h2 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h2 h3 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_1093 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1093 ∣ a / 2) : False := by
  have h0 : 13155349 ∈ P := memP_of_fermat c hd p_13155349 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1097 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1097 ∣ a / 2) : False := by
  have h0 : 114089 ∈ P := memP_of_fermat c hd p_114089 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1103 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1103 ∣ a / 2) : False := by
  have h0 : 132361 ∈ P := memP_of_fermat c hd p_132361 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_17 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_1109 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1109 ∣ a / 2) : False := by
  have h0 : 13309 ∈ P := memP_of_fermat c hd p_13309 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1117 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1117 ∣ a / 2) : False := by
  have h0 : 40213 ∈ P := memP_of_fermat c hd p_40213 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 20107 ∈ P := memP_of_succ c h0 p_20107 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 457 ∈ P := memP_of_succ c h1 p_457 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 229 ∈ P := memP_of_succ c h2 p_229 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 5 ∈ P := memP_of_succ c h3 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_1123 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1123 ∣ a / 2) : False := by
  have h0 : 40429 ∈ P := memP_of_fermat c hd p_40429 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1129 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1129 ∣ a / 2) : False := by
  have h0 : 279811361 ∈ P := memP_of_fermat c hd p_279811361 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 46635227 ∈ P := memP_of_succ c h0 p_46635227 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 179 ∈ P := memP_of_succ c h1 p_179 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1151 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1151 ∣ a / 2) : False := by
  have h0 : 36833 ∈ P := memP_of_fermat c hd p_36833 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 877 ∈ P := memP_of_succ c h0 p_877 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 439 ∈ P := memP_of_succ c h1 p_439 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1153 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1153 ∣ a / 2) : False := by
  have h0 : 152197 ∈ P := memP_of_fermat c hd p_152197 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 76099 ∈ P := memP_of_succ c h0 p_76099 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1163 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1163 ∣ a / 2) : False := by
  have h0 : 37453253 ∈ P := memP_of_fermat c hd p_37453253 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 152249 ∈ P := memP_of_succ c h0 p_152249 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1171 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1171 ∣ a / 2) : False := by
  have h0 : 13152673 ∈ P := memP_of_fermat c hd p_13152673 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_19 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_1181 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1181 ∣ a / 2) : False := by
  have h0 : 1369961 ∈ P := memP_of_fermat c hd p_1369961 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_11 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_1187 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1187 ∣ a / 2) : False := by
  have h0 : 151937 ∈ P := memP_of_fermat c hd p_151937 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 23 ∈ P := memP_of_succ c h0 p_23 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1201 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1201 ∣ a / 2) : False := by
  have h0 : 2786321 ∈ P := memP_of_fermat c hd p_2786321 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 37 ∈ P := memP_of_succ c h0 p_37 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 19 ∈ P := memP_of_succ c h1 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1217 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1217 ∣ a / 2) : False := by
  have h0 : 116833 ∈ P := memP_of_fermat c hd p_116833 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 58417 ∈ P := memP_of_succ c h0 p_58417 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 29209 ∈ P := memP_of_succ c h1 p_29209 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1223 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1223 ∣ a / 2) : False := by
  have h0 : 44029 ∈ P := memP_of_fermat c hd p_44029 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1229 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1229 ∣ a / 2) : False := by
  have h0 : 9833 ∈ P := memP_of_fermat c hd p_9833 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 149 ∈ P := memP_of_succ c h0 p_149 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1231 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1231 ∣ a / 2) : False := by
  have h0 : 34469 ∈ P := memP_of_fermat c hd p_34469 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1237 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1237 ∣ a / 2) : False := by
  have h0 : 3265681 ∈ P := memP_of_fermat c hd p_3265681 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1249 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1249 ∣ a / 2) : False := by
  have h0 : 529577 ∈ P := memP_of_fermat c hd p_529577 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 467 ∈ P := memP_of_succ c h0 p_467 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 13 ∈ P := memP_of_succ c h1 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h0 h2 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_1259 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1259 ∣ a / 2) : False := by
  have h0 : 28277141 ∈ P := memP_of_fermat c hd p_28277141 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1559 ∈ P := memP_of_succ c h0 p_1559 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1277 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1277 ∣ a / 2) : False := by
  have h0 : 61297 ∈ P := memP_of_fermat c hd p_61297 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 30649 ∈ P := memP_of_succ c h0 p_30649 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1283 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1283 ∣ a / 2) : False := by
  have h0 : 35564761 ∈ P := memP_of_fermat c hd p_35564761 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 23 ∈ P := memP_of_succ c h0 p_23 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1289 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1289 ∣ a / 2) : False := by
  have h0 : 2206769 ∈ P := memP_of_fermat c hd p_2206769 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1297 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1297 ∣ a / 2) : False := by
  have h0 : 5189 ∈ P := memP_of_fermat c hd p_5189 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1301 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1301 ∣ a / 2) : False := by
  have h0 : 947129 ∈ P := memP_of_fermat c hd p_947129 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1303 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1303 ∣ a / 2) : False := by
  have h0 : 67757 ∈ P := memP_of_fermat c hd p_67757 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 23 ∈ P := memP_of_succ c h0 p_23 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1307 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1307 ∣ a / 2) : False := by
  have h0 : 109789 ∈ P := memP_of_fermat c hd p_109789 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1319 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1319 ∣ a / 2) : False := by
  have h0 : 31657 ∈ P := memP_of_fermat c hd p_31657 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1439 ∈ P := memP_of_succ c h0 p_1439 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1321 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1321 ∣ a / 2) : False := by
  have h0 : 592880653 ∈ P := memP_of_fermat c hd p_592880653 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 6307241 ∈ P := memP_of_succ c h0 p_6307241 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 37 ∈ P := memP_of_succ c h1 p_37 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 19 ∈ P := memP_of_succ c h2 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 5 ∈ P := memP_of_succ c h3 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_1327 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1327 ∣ a / 2) : False := by
  have h0 : 5309 ∈ P := memP_of_fermat c hd p_5309 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1361 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1361 ∣ a / 2) : False := by
  have h0 : 157877 ∈ P := memP_of_fermat c hd p_157877 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_7 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_1367 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1367 ∣ a / 2) : False := by
  have h0 : 82021 ∈ P := memP_of_fermat c hd p_82021 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 41011 ∈ P := memP_of_succ c h0 p_41011 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 10253 ∈ P := memP_of_succ c h1 p_10253 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 1709 ∈ P := memP_of_succ c h2 p_1709 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 5 ∈ P := memP_of_succ c h3 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_1381 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1381 ∣ a / 2) : False := by
  have h0 : 17036017 ∈ P := memP_of_fermat c hd p_17036017 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 8518009 ∈ P := memP_of_succ c h0 p_8518009 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1399 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1399 ∣ a / 2) : False := by
  have h0 : 1163969 ∈ P := memP_of_fermat c hd p_1163969 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1409 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1409 ∣ a / 2) : False := by
  have h0 : 11273 ∈ P := memP_of_fermat c hd p_11273 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1879 ∈ P := memP_of_succ c h0 p_1879 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1423 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1423 ∣ a / 2) : False := by
  have h0 : 5693 ∈ P := memP_of_fermat c hd p_5693 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 73 ∈ P := memP_of_succ c h0 p_73 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 37 ∈ P := memP_of_succ c h1 p_37 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 19 ∈ P := memP_of_succ c h2 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 5 ∈ P := memP_of_succ c h3 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_1427 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1427 ∣ a / 2) : False := by
  have h0 : 713501 ∈ P := memP_of_fermat c hd p_713501 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 181 ∈ P := memP_of_succ c h0 p_181 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 13 ∈ P := memP_of_succ c h1 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h1 h2 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_1439 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1439 ∣ a / 2) : False := by
  have h0 : 34537 ∈ P := memP_of_fermat c hd p_34537 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 2467 ∈ P := memP_of_succ c h0 p_2467 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 617 ∈ P := memP_of_succ c h1 p_617 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 103 ∈ P := memP_of_succ c h2 p_103 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 13 ∈ P := memP_of_succ c h3 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h0 h4 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_1451 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1451 ∣ a / 2) : False := by
  have h0 : 133493 ∈ P := memP_of_fermat c hd p_133493 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1453 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1453 ∣ a / 2) : False := by
  have h0 : 5813 ∈ P := memP_of_fermat c hd p_5813 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1471 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1471 ∣ a / 2) : False := by
  have h0 : 23537 ∈ P := memP_of_fermat c hd p_23537 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 3923 ∈ P := memP_of_succ c h0 p_3923 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 109 ∈ P := memP_of_succ c h1 p_109 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1481 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1481 ∣ a / 2) : False := by
  have h0 : 3424073 ∈ P := memP_of_fermat c hd p_3424073 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 449 ∈ P := memP_of_succ c h0 p_449 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1483 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1483 ∣ a / 2) : False := by
  have h0 : 26071141 ∈ P := memP_of_fermat c hd p_26071141 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13035571 ∈ P := memP_of_succ c h0 p_13035571 (by norm_num) (by norm_num) (by norm_num)
  exact kill_sq c h1 p_11 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_1487 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1487 ∣ a / 2) : False := by
  have h0 : 10527961 ∈ P := memP_of_fermat c hd p_10527961 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 12157 ∈ P := memP_of_succ c h0 p_12157 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 6079 ∈ P := memP_of_succ c h1 p_6079 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1489 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1489 ∣ a / 2) : False := by
  have h0 : 59561 ∈ P := memP_of_fermat c hd p_59561 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1103 ∈ P := memP_of_succ c h0 p_1103 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 23 ∈ P := memP_of_succ c h1 p_23 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1493 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1493 ∣ a / 2) : False := by
  have h0 : 47777 ∈ P := memP_of_fermat c hd p_47777 (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7963 ∈ P := memP_of_succ c h0 p_7963 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 181 ∈ P := memP_of_succ c h1 p_181 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 13 ∈ P := memP_of_succ c h2 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h2 h3 (by norm_num) p_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def oldL : List ℕ := [137, 139, 149, 163, 181, 191, 193, 197, 199]
private def killL : List ℕ := [167, 179, 211, 223, 227, 229, 233, 241, 251, 257, 263, 269, 271, 277, 281, 293, 307, 311, 313, 331, 337, 347, 349, 359, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 563, 569, 571, 577, 587, 599, 601, 613, 617, 619, 631, 641, 647, 659, 673, 691, 709, 719, 727, 733, 739, 743, 751, 761, 773, 787, 809, 811, 823, 827, 839, 853, 859, 863, 877, 881, 883, 911, 919, 929, 937, 941, 947, 967, 971, 991, 997, 1009, 1013, 1019, 1021, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1283, 1289, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1381, 1399, 1409, 1423, 1427, 1439, 1451, 1453, 1471, 1481, 1483, 1487, 1489, 1493]
private def survL : List ℕ := [131, 151, 157, 173, 239, 283, 317, 353, 367, 373, 443, 557, 593, 607, 643, 653, 661, 677, 683, 701, 757, 769, 797, 821, 829, 857, 887, 907, 953, 977, 983, 1031, 1193, 1213, 1279, 1291, 1373, 1429, 1433, 1447, 1459, 1499]

set_option maxRecDepth 100000 in
private lemma kill_all {a : ℕ} {P : Finset ℕ} (c : Ctx a P) :
    ∀ p ∈ killL, p ∣ a / 2 → False := by
  simp only [killL, List.forall_mem_cons]
  exact ⟨kill_167 c, kill_179 c, kill_211 c, kill_223 c, kill_227 c, kill_229 c, kill_233 c, kill_241 c, kill_251 c, kill_257 c, kill_263 c, kill_269 c, kill_271 c, kill_277 c, kill_281 c, kill_293 c, kill_307 c, kill_311 c, kill_313 c, kill_331 c, kill_337 c, kill_347 c, kill_349 c, kill_359 c, kill_379 c, kill_383 c, kill_389 c, kill_397 c, kill_401 c, kill_409 c, kill_419 c, kill_421 c, kill_431 c, kill_433 c, kill_439 c, kill_449 c, kill_457 c, kill_461 c, kill_463 c, kill_467 c, kill_479 c, kill_487 c, kill_491 c, kill_499 c, kill_503 c, kill_509 c, kill_521 c, kill_523 c, kill_541 c, kill_547 c, kill_563 c, kill_569 c, kill_571 c, kill_577 c, kill_587 c, kill_599 c, kill_601 c, kill_613 c, kill_617 c, kill_619 c, kill_631 c, kill_641 c, kill_647 c, kill_659 c, kill_673 c, kill_691 c, kill_709 c, kill_719 c, kill_727 c, kill_733 c, kill_739 c, kill_743 c, kill_751 c, kill_761 c, kill_773 c, kill_787 c, kill_809 c, kill_811 c, kill_823 c, kill_827 c, kill_839 c, kill_853 c, kill_859 c, kill_863 c, kill_877 c, kill_881 c, kill_883 c, kill_911 c, kill_919 c, kill_929 c, kill_937 c, kill_941 c, kill_947 c, kill_967 c, kill_971 c, kill_991 c, kill_997 c, kill_1009 c, kill_1013 c, kill_1019 c, kill_1021 c, kill_1033 c, kill_1039 c, kill_1049 c, kill_1051 c, kill_1061 c, kill_1063 c, kill_1069 c, kill_1087 c, kill_1091 c, kill_1093 c, kill_1097 c, kill_1103 c, kill_1109 c, kill_1117 c, kill_1123 c, kill_1129 c, kill_1151 c, kill_1153 c, kill_1163 c, kill_1171 c, kill_1181 c, kill_1187 c, kill_1201 c, kill_1217 c, kill_1223 c, kill_1229 c, kill_1231 c, kill_1237 c, kill_1249 c, kill_1259 c, kill_1277 c, kill_1283 c, kill_1289 c, kill_1297 c, kill_1301 c, kill_1303 c, kill_1307 c, kill_1319 c, kill_1321 c, kill_1327 c, kill_1361 c, kill_1367 c, kill_1381 c, kill_1399 c, kill_1409 c, kill_1423 c, kill_1427 c, kill_1439 c, kill_1451 c, kill_1453 c, kill_1471 c, kill_1481 c, kill_1483 c, kill_1487 c, kill_1489 c, kill_1493 c, fun _ h => absurd h List.not_mem_nil⟩

private def cover (x : ℕ) : Bool :=
  decide (x < 131) || oldL.contains x || killL.contains x || survL.contains x ||
  (List.range' 2 37).any (fun m => x % m == 0 && m < x)

private lemma cover_all : (List.range 1500).all cover = true := by decide +kernel

end Kills

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1.H2 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  intro a ha
  obtain ⟨ha10, ha4, h3, h5, hsq, hsurv, P', hc1, hc2, hP, hbal, h81, hseed, hv2, hv3, hmass⟩ := ha
  have c : Ctx a P' := ⟨ha4, h5, hP, hbal, hseed⟩
  by_cases hS : ∃ p ∈ ({131, 151, 157, 173, 239, 283, 317, 353, 367, 373, 443, 557, 593, 607, 643, 653, 661, 677, 683, 701, 757, 769, 797, 821, 829, 857, 887, 907, 953, 977, 983, 1031, 1193, 1213, 1279, 1291, 1373, 1429, 1433, 1447, 1459, 1499} : Finset ℕ), p ∣ a / 2
  · exact Or.inl ⟨ha10, ha4, h3, h5, hsq, hS, P', hc1, hc2, hP, hbal, h81, hseed, hv2, hv3, hmass⟩
  · refine Or.inr ⟨ha10, ha4, h3, h5, hsq, ?_, P', hc1, hc2, hP, hbal, h81, hseed, hv2, hv3, hmass⟩
    intro p hp hd
    by_contra hlt
    push Not at hlt
    obtain ⟨h131, hold⟩ := hsurv p hp hd
    have hcov : cover p = true := List.all_eq_true.mp cover_all p (List.mem_range.mpr hlt)
    unfold cover at hcov
    simp only [Bool.or_eq_true] at hcov
    rcases hcov with (((h | h) | h) | h) | h
    · exact absurd (of_decide_eq_true h) (by omega)
    · have hm := List.mem_of_elem_eq_true h
      simp only [oldL, List.mem_cons, List.not_mem_nil, or_false] at hm
      exact hold (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hm)
    · exact kill_all c p (List.mem_of_elem_eq_true h) hd
    · have hm := List.mem_of_elem_eq_true h
      simp only [survL, List.mem_cons, List.not_mem_nil, or_false] at hm
      exact hS ⟨p, by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hm, hd⟩
    · obtain ⟨m, hmr, hmb⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmb
      have hm2 : 2 ≤ m := (List.mem_range'_1.mp hmr).1
      have hmd : m ∣ p := Nat.dvd_of_mod_eq_zero hmb.1
      rcases hp.eq_one_or_self_of_dvd m hmd with h1 | h1 <;> omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1_H2_R1
