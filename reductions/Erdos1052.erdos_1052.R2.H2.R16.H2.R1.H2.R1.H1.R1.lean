import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R16.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R16.H2.R1.H2.R1.H1

/-!
# Extending the odd-divisor sieve for core 3^7 at a % 12 = 6

For a in the parent set, u = a / 2 is odd, 3 divides u, 9 does not, and every prime p other than 3
dividing u satisfies 131 <= p. If p divides u then 2^(2p) + 1 and 2^(6p) + 1 divide 2^a + 1, so every
prime factor q of these other than 5 and 13 lies in P''. Each odd prime r other than 3 dividing q + 1
then lies in P'' as well. A forced prime among 5, 7, 13, 23, 137, 547, a square r^2 dividing q + 1,
or one prime r dividing q1 + 1 and q2 + 1 for two forced primes contradicts the squarefree product of
P''. Explicit certificates (Lucas primality and modular powers) do this for 192 primes p in
[131, 1500).

Remaining cases:
- H1: u has a prime factor in the explicit list of survivors below 1500.
- H2: every prime factor of u other than 3 is at least 1500.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1_H1_R1

/-- Some prime factor of a / 2 lies in the explicit list of uneliminated primes below 1500. -/
def H1 : Prop :=
  {a : ℕ | 10 ≤ a ∧ a % 12 = 6 ∧ 65 ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
    ¬ 9 ∣ a / 2 ∧
    (∃ p ∈ ({353, 367, 443, 557, 743, 757, 1429} : Finset ℕ), p ∣ a / 2) ∧
    ∃ P'' : Finset ℕ, 1 ≤ P''.card ∧ P''.card ≤ a - 12 ∧
      (∀ q ∈ P'', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 13 ∧
        q ∉ ({23, 137, 547} : Finset ℕ)) ∧
      ((2 ^ a + 1) / 65) * (∏ q ∈ P'', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P'', q) ∧
      81 ∣ (∏ q ∈ P'', ordCompl[2] (q + 1)) ∧
      (2 ^ a + 1) / 65 ∣ (∏ q ∈ P'', q) ∧
      ∑ q ∈ P'', (q + 1).factorization 2 = a - 12 ∧
      ∑ q ∈ P'', (q + 1).factorization 3 = 4 ∧
      (∏ q ∈ P'', (1 + 1 / (q : ℚ))) < (5265 / 4096 : ℚ)}.Finite

/-- Every prime factor of a / 2 other than 3 is at least 1500. -/
def H2 : Prop :=
  {a : ℕ | 10 ≤ a ∧ a % 12 = 6 ∧ 65 ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
    ¬ 9 ∣ a / 2 ∧
    (∀ p : ℕ, p.Prime → p ∣ a / 2 → p ≠ 3 → 1500 ≤ p) ∧
    ∃ P'' : Finset ℕ, 1 ≤ P''.card ∧ P''.card ≤ a - 12 ∧
      (∀ q ∈ P'', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 13 ∧
        q ∉ ({23, 137, 547} : Finset ℕ)) ∧
      ((2 ^ a + 1) / 65) * (∏ q ∈ P'', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P'', q) ∧
      81 ∣ (∏ q ∈ P'', ordCompl[2] (q + 1)) ∧
      (2 ^ a + 1) / 65 ∣ (∏ q ∈ P'', q) ∧
      ∑ q ∈ P'', (q + 1).factorization 2 = a - 12 ∧
      ∑ q ∈ P'', (q + 1).factorization 3 = 4 ∧
      (∏ q ∈ P'', (1 + 1 / (q : ℚ))) < (5265 / 4096 : ℚ)}.Finite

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
private lemma p_59 : Nat.Prime 59 := by norm_num
private lemma p_61 : Nat.Prime 61 := by norm_num
private lemma p_71 : Nat.Prime 71 := by norm_num
private lemma p_73 : Nat.Prime 73 := by norm_num
private lemma p_79 : Nat.Prime 79 := by norm_num
private lemma p_83 : Nat.Prime 83 := by norm_num
private lemma p_89 : Nat.Prime 89 := by norm_num
private lemma p_97 : Nat.Prime 97 := by norm_num
private lemma p_107 : Nat.Prime 107 := by norm_num
private lemma p_109 : Nat.Prime 109 := by norm_num
private lemma p_113 : Nat.Prime 113 := by norm_num
private lemma p_139 : Nat.Prime 139 := by norm_num
private lemma p_149 : Nat.Prime 149 := by norm_num
private lemma p_157 : Nat.Prime 157 := by norm_num
private lemma p_167 : Nat.Prime 167 := by norm_num
private lemma p_173 : Nat.Prime 173 := by norm_num
private lemma p_181 : Nat.Prime 181 := by norm_num
private lemma p_199 : Nat.Prime 199 := by norm_num
private lemma p_211 : Nat.Prime 211 := by norm_num
private lemma p_223 : Nat.Prime 223 := by norm_num
private lemma p_227 : Nat.Prime 227 := by norm_num
private lemma p_229 : Nat.Prime 229 := by norm_num
private lemma p_239 : Nat.Prime 239 := by norm_num
private lemma p_251 : Nat.Prime 251 := by norm_num
private lemma p_257 : Nat.Prime 257 := by norm_num
private lemma p_277 : Nat.Prime 277 := by norm_num
private lemma p_293 : Nat.Prime 293 := by norm_num
private lemma p_307 : Nat.Prime 307 := by norm_num
private lemma p_331 : Nat.Prime 331 := by norm_num
private lemma p_359 : Nat.Prime 359 := by norm_num
private lemma p_379 : Nat.Prime 379 := by norm_num
private lemma p_389 : Nat.Prime 389 := by norm_num
private lemma p_421 : Nat.Prime 421 := by norm_num
private lemma p_449 : Nat.Prime 449 := by norm_num
private lemma p_457 : Nat.Prime 457 := by norm_num
private lemma p_463 : Nat.Prime 463 := by norm_num
private lemma p_467 : Nat.Prime 467 := by norm_num
private lemma p_569 : Nat.Prime 569 := by norm_num
private lemma p_571 : Nat.Prime 571 := by norm_num
private lemma p_577 : Nat.Prime 577 := by norm_num
private lemma p_599 : Nat.Prime 599 := by norm_num
private lemma p_613 : Nat.Prime 613 := by norm_num
private lemma p_641 : Nat.Prime 641 := by norm_num
private lemma p_653 : Nat.Prime 653 := by norm_num
private lemma p_661 : Nat.Prime 661 := by norm_num
private lemma p_709 : Nat.Prime 709 := by norm_num
private lemma p_787 : Nat.Prime 787 := by norm_num
private lemma p_829 : Nat.Prime 829 := by norm_num
private lemma p_839 : Nat.Prime 839 := by norm_num
private lemma p_857 : Nat.Prime 857 := by norm_num
private lemma p_887 : Nat.Prime 887 := by norm_num
private lemma p_941 : Nat.Prime 941 := by norm_num
private lemma p_1021 : Nat.Prime 1021 := by norm_num
private lemma p_1061 : Nat.Prime 1061 := by norm_num
private lemma p_1069 : Nat.Prime 1069 := by norm_num
private lemma p_1093 : Nat.Prime 1093 := by norm_num
private lemma p_1103 : Nat.Prime 1103 := by norm_num
private lemma p_1109 : Nat.Prime 1109 := by norm_num
private lemma p_1163 : Nat.Prime 1163 := by norm_num
private lemma p_1201 : Nat.Prime 1201 := by norm_num
private lemma p_1229 : Nat.Prime 1229 := by norm_num
private lemma p_1237 : Nat.Prime 1237 := by norm_num
private lemma p_1283 : Nat.Prime 1283 := by norm_num
private lemma p_1289 : Nat.Prime 1289 := by norm_num
private lemma p_1307 : Nat.Prime 1307 := by norm_num
private lemma p_1399 : Nat.Prime 1399 := by norm_num
private lemma p_1433 : Nat.Prime 1433 := by norm_num
private lemma p_1439 : Nat.Prime 1439 := by norm_num
private lemma p_1481 : Nat.Prime 1481 := by norm_num
private lemma p_1493 : Nat.Prime 1493 := by norm_num
private lemma p_1601 : Nat.Prime 1601 := by norm_num
private lemma p_1627 : Nat.Prime 1627 := by norm_num
private lemma p_1637 : Nat.Prime 1637 := by norm_num
private lemma p_1709 : Nat.Prime 1709 := by norm_num
private lemma p_1733 : Nat.Prime 1733 := by norm_num
private lemma p_1759 : Nat.Prime 1759 := by norm_num
private lemma p_1867 : Nat.Prime 1867 := by norm_num
private lemma p_1879 : Nat.Prime 1879 := by norm_num
private lemma p_1949 : Nat.Prime 1949 := by norm_num
private lemma p_1973 : Nat.Prime 1973 := by norm_num
private lemma p_1997 : Nat.Prime 1997 := by norm_num
private lemma p_2027 : Nat.Prime 2027 := by norm_num
private lemma p_2153 : Nat.Prime 2153 := by norm_num
private lemma p_2309 : Nat.Prime 2309 := by norm_num
private lemma p_2459 : Nat.Prime 2459 := by norm_num
private lemma p_2477 : Nat.Prime 2477 := by norm_num
private lemma p_2677 : Nat.Prime 2677 := by norm_num
private lemma p_2693 : Nat.Prime 2693 := by norm_num
private lemma p_2699 : Nat.Prime 2699 := by norm_num
private lemma p_2719 : Nat.Prime 2719 := by norm_num
private lemma p_2731 : Nat.Prime 2731 := by norm_num
private lemma p_2749 : Nat.Prime 2749 := by norm_num
private lemma p_2777 : Nat.Prime 2777 := by norm_num
private lemma p_2797 : Nat.Prime 2797 := by norm_num
private lemma p_2837 : Nat.Prime 2837 := by norm_num
private lemma p_2909 : Nat.Prime 2909 := by norm_num
private lemma p_2957 : Nat.Prime 2957 := by norm_num
private lemma p_3019 : Nat.Prime 3019 := by norm_num
private lemma p_3209 : Nat.Prime 3209 := by norm_num
private lemma p_3253 : Nat.Prime 3253 := by norm_num
private lemma p_3373 : Nat.Prime 3373 := by norm_num
private lemma p_3413 : Nat.Prime 3413 := by norm_num
private lemma p_3517 : Nat.Prime 3517 := by norm_num
private lemma p_3533 : Nat.Prime 3533 := by norm_num
private lemma p_3547 : Nat.Prime 3547 := by norm_num
private lemma p_3593 : Nat.Prime 3593 := by norm_num
private lemma p_3607 : Nat.Prime 3607 := by norm_num
private lemma p_3677 : Nat.Prime 3677 := by norm_num
private lemma p_3733 : Nat.Prime 3733 := by norm_num
private lemma p_3769 : Nat.Prime 3769 := by norm_num
private lemma p_3923 : Nat.Prime 3923 := by norm_num
private lemma p_3929 : Nat.Prime 3929 := by norm_num
private lemma p_3947 : Nat.Prime 3947 := by norm_num
private lemma p_3989 : Nat.Prime 3989 := by norm_num
private lemma p_4073 : Nat.Prime 4073 := by norm_num
private lemma p_4133 : Nat.Prime 4133 := by norm_num
private lemma p_4157 : Nat.Prime 4157 := by norm_num
private lemma p_4253 : Nat.Prime 4253 := by norm_num
private lemma p_4349 : Nat.Prime 4349 := by norm_num
private lemma p_4493 : Nat.Prime 4493 := by norm_num
private lemma p_4507 : Nat.Prime 4507 := by norm_num
private lemma p_4517 : Nat.Prime 4517 := by norm_num
private lemma p_4549 : Nat.Prime 4549 := by norm_num
private lemma p_4567 : Nat.Prime 4567 := by norm_num
private lemma p_4597 : Nat.Prime 4597 := by norm_num
private lemma p_4639 : Nat.Prime 4639 := by norm_num
private lemma p_4799 : Nat.Prime 4799 := by norm_num
private lemma p_5179 : Nat.Prime 5179 := by norm_num
private lemma p_5189 : Nat.Prime 5189 := by norm_num
private lemma p_5273 : Nat.Prime 5273 := by norm_num
private lemma p_5309 : Nat.Prime 5309 := by norm_num
private lemma p_5393 : Nat.Prime 5393 := by norm_num
private lemma p_5417 : Nat.Prime 5417 := by norm_num
private lemma p_5437 : Nat.Prime 5437 := by norm_num
private lemma p_5449 : Nat.Prime 5449 := by norm_num
private lemma p_5557 : Nat.Prime 5557 := by norm_num
private lemma p_5693 : Nat.Prime 5693 := by norm_num
private lemma p_5749 : Nat.Prime 5749 := by norm_num
private lemma p_5813 : Nat.Prime 5813 := by norm_num
private lemma p_5827 : Nat.Prime 5827 := by norm_num
private lemma p_6037 : Nat.Prime 6037 := by norm_num
private lemma p_6079 : Nat.Prime 6079 := by norm_num
private lemma p_6277 : Nat.Prime 6277 := by norm_num
private lemma p_6473 : Nat.Prime 6473 := by norm_num
private lemma p_6547 : Nat.Prime 6547 := by norm_num
private lemma p_6829 : Nat.Prime 6829 := by norm_num
private lemma p_6977 : Nat.Prime 6977 := by norm_num
private lemma p_7213 : Nat.Prime 7213 := by norm_num
private lemma p_7433 : Nat.Prime 7433 := by norm_num
private lemma p_7573 : Nat.Prime 7573 := by norm_num
private lemma p_7717 : Nat.Prime 7717 := by norm_num
private lemma p_7963 : Nat.Prime 7963 := by norm_num
private lemma p_8167 : Nat.Prime 8167 := by norm_num
private lemma p_8287 : Nat.Prime 8287 := by norm_num
private lemma p_8293 : Nat.Prime 8293 := by norm_num
private lemma p_8377 : Nat.Prime 8377 := by norm_num
private lemma p_8629 : Nat.Prime 8629 := by norm_num
private lemma p_9013 : Nat.Prime 9013 := by norm_num
private lemma p_9133 : Nat.Prime 9133 := by norm_num
private lemma p_9277 : Nat.Prime 9277 := by norm_num
private lemma p_9733 : Nat.Prime 9733 := by norm_num
private lemma p_9739 : Nat.Prime 9739 := by norm_num
private lemma p_9833 : Nat.Prime 9833 := by norm_num
private lemma p_9949 : Nat.Prime 9949 := by norm_num
private lemma p_10069 : Nat.Prime 10069 := by norm_num
private lemma p_10253 : Nat.Prime 10253 := by norm_num
private lemma p_10357 : Nat.Prime 10357 := by norm_num
private lemma p_11117 : Nat.Prime 11117 := by norm_num
private lemma p_11273 : Nat.Prime 11273 := by norm_num
private lemma p_11437 : Nat.Prime 11437 := by norm_num
private lemma p_11897 : Nat.Prime 11897 := by norm_num
private lemma p_12109 : Nat.Prime 12109 := by norm_num
private lemma p_12157 : Nat.Prime 12157 := by norm_num
private lemma p_12373 : Nat.Prime 12373 := by norm_num
private lemma p_12577 : Nat.Prime 12577 := by norm_num
private lemma p_12589 : Nat.Prime 12589 := by norm_num
private lemma p_12613 : Nat.Prime 12613 := by norm_num
private lemma p_12829 : Nat.Prime 12829 := by norm_num
private lemma p_13093 : Nat.Prime 13093 := by norm_num
private lemma p_13309 : Nat.Prime 13309 := by norm_num
private lemma p_13513 : Nat.Prime 13513 := by norm_num
private lemma p_14173 : Nat.Prime 14173 := by norm_num
private lemma p_14557 : Nat.Prime 14557 := by norm_num
private lemma p_14753 : Nat.Prime 14753 := by norm_num
private lemma p_15217 : Nat.Prime 15217 := by norm_num
private lemma p_15349 : Nat.Prime 15349 := by norm_num
private lemma p_15787 : Nat.Prime 15787 := by norm_num
private lemma p_16333 : Nat.Prime 16333 := by norm_num
private lemma p_16477 : Nat.Prime 16477 := by norm_num
private lemma p_16573 : Nat.Prime 16573 := by norm_num
private lemma p_16673 : Nat.Prime 16673 := by norm_num
private lemma p_17509 : Nat.Prime 17509 := by norm_num
private lemma p_17989 : Nat.Prime 17989 := by norm_num
private lemma p_18457 : Nat.Prime 18457 := by norm_num
private lemma p_19421 : Nat.Prime 19421 := by norm_num
private lemma p_19477 : Nat.Prime 19477 := by norm_num
private lemma p_19753 : Nat.Prime 19753 := by norm_num
private lemma p_20107 : Nat.Prime 20107 := by norm_num
private lemma p_21031 : Nat.Prime 21031 := by norm_num
private lemma p_23293 : Nat.Prime 23293 := by norm_num
private lemma p_23537 : Nat.Prime 23537 := by norm_num
private lemma p_23593 : Nat.Prime 23593 := by norm_num
private lemma p_25367 : Nat.Prime 25367 := by norm_num
private lemma p_26119 : Nat.Prime 26119 := by norm_num
private lemma p_27749 : Nat.Prime 27749 := by norm_num
private lemma p_28753 : Nat.Prime 28753 := by norm_num
private lemma p_29137 : Nat.Prime 29137 := by norm_num
private lemma p_29153 : Nat.Prime 29153 := by norm_num
private lemma p_29209 : Nat.Prime 29209 := by norm_num
private lemma p_30649 : Nat.Prime 30649 := by norm_num
private lemma p_31567 : Nat.Prime 31567 := by norm_num
private lemma p_31573 : Nat.Prime 31573 := by norm_num
private lemma p_31657 : Nat.Prime 31657 := by norm_num
private lemma p_34469 : Nat.Prime 34469 := by norm_num
private lemma p_34537 : Nat.Prime 34537 := by norm_num
private lemma p_34729 : Nat.Prime 34729 := by norm_num
private lemma p_35221 : Nat.Prime 35221 := by norm_num
private lemma p_35593 : Nat.Prime 35593 := by norm_num
private lemma p_36389 : Nat.Prime 36389 := by norm_num
private lemma p_36833 : Nat.Prime 36833 := by norm_num
private lemma p_39409 : Nat.Prime 39409 := by norm_num
private lemma p_39709 : Nat.Prime 39709 := by norm_num
private lemma p_40213 : Nat.Prime 40213 := by norm_num
private lemma p_41011 : Nat.Prime 41011 := by norm_num
private lemma p_41233 : Nat.Prime 41233 := by norm_num
private lemma p_41521 : Nat.Prime 41521 := by norm_num
private lemma p_42061 : Nat.Prime 42061 := by norm_num
private lemma p_42569 : Nat.Prime 42569 := by norm_num
private lemma p_42697 : Nat.Prime 42697 := by norm_num
private lemma p_44029 : Nat.Prime 44029 := by norm_num
private lemma p_47221 : Nat.Prime 47221 := by norm_num
private lemma p_47777 : Nat.Prime 47777 := by norm_num
private lemma p_50599 : Nat.Prime 50599 := by norm_num
private lemma p_51349 : Nat.Prime 51349 := by norm_num
private lemma p_52237 : Nat.Prime 52237 := by norm_num
private lemma p_53633 : Nat.Prime 53633 := by norm_num
private lemma p_55849 : Nat.Prime 55849 := by norm_num
private lemma p_58417 : Nat.Prime 58417 := by norm_num
private lemma p_59561 : Nat.Prime 59561 := by norm_num
private lemma p_61141 : Nat.Prime 61141 := by norm_num
private lemma p_63409 : Nat.Prime 63409 := by norm_num
private lemma p_67757 : Nat.Prime 67757 := by norm_num
private lemma p_71119 : Nat.Prime 71119 := by norm_num
private lemma p_71293 : Nat.Prime 71293 := by norm_num
private lemma p_74941 : Nat.Prime 74941 := by norm_num
private lemma p_76099 : Nat.Prime 76099 := by norm_num
private lemma p_82021 : Nat.Prime 82021 := by norm_num
private lemma p_83869 : Nat.Prime 83869 := by norm_num
private lemma p_86077 : Nat.Prime 86077 := by norm_num
private lemma p_86381 : Nat.Prime 86381 := by norm_num
private lemma p_91373 : Nat.Prime 91373 := by norm_num
private lemma p_95989 : Nat.Prime 95989 := by norm_num
private lemma p_99709 : Nat.Prime 99709 := by norm_num
private lemma p_101197 : Nat.Prime 101197 := by norm_num
private lemma p_109789 : Nat.Prime 109789 := by norm_num
private lemma p_110819 : Nat.Prime 110819 := by norm_num
private lemma p_111697 : Nat.Prime 111697 := by norm_num
private lemma p_114089 : Nat.Prime 114089 := by norm_num
private lemma p_116833 : Nat.Prime 116833 := by norm_num
private lemma p_117241 : Nat.Prime 117241 := by norm_num
private lemma p_119929 : Nat.Prime 119929 := by norm_num
private lemma p_126913 : Nat.Prime 126913 := by norm_num
private lemma p_136993 : Nat.Prime 136993 := by norm_num
private lemma p_142237 : Nat.Prime 142237 := by norm_num
private lemma p_144409 : Nat.Prime 144409 := by norm_num
private lemma p_152197 : Nat.Prime 152197 := by norm_num
private lemma p_171529 : Nat.Prime 171529 := by norm_num
private lemma p_189401 : Nat.Prime 189401 := by norm_num
private lemma p_202393 : Nat.Prime 202393 := by norm_num
private lemma p_214741 : Nat.Prime 214741 := by norm_num
private lemma p_252181 : Nat.Prime 252181 := by norm_num
private lemma p_263191 : Nat.Prime 263191 := by norm_num
private lemma p_288817 : Nat.Prime 288817 := by norm_num
private lemma p_292493 : Nat.Prime 292493 := by norm_num
private lemma p_328781 : Nat.Prime 328781 := by norm_num
private lemma p_370057 : Nat.Prime 370057 := by norm_num
private lemma p_433777 : Nat.Prime 433777 := by norm_num
private lemma p_477769 : Nat.Prime 477769 := by norm_num
private lemma p_485497 : Nat.Prime 485497 := by norm_num
private lemma p_513673 : Nat.Prime 513673 := by norm_num
private lemma p_526381 : Nat.Prime 526381 := by norm_num
private lemma p_585889 : Nat.Prime 585889 := by norm_num
private lemma p_589181 : Nat.Prime 589181 := by norm_num
private lemma p_627449 : Nat.Prime 627449 := by norm_num
private lemma p_842371 : Nat.Prime 842371 := by norm_num
private lemma p_857713 : Nat.Prime 857713 := by norm_num
private lemma p_867553 : Nat.Prime 867553 := by norm_num
private lemma p_947129 : Nat.Prime 947129 := by norm_num
private lemma p_967129 : Nat.Prime 967129 := by norm_num
set_option maxRecDepth 100000 in
private lemma p_1163969 : Nat.Prime 1163969 :=
  prime_of_lucas 1163969 3 [2, 2, 2, 2, 2, 2, 13, 1399] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_13, p_1399, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1478857 : Nat.Prime 1478857 :=
  prime_of_lucas 1478857 10 [2, 2, 2, 3, 43, 1433] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_43, p_1433, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1563229 : Nat.Prime 1563229 :=
  prime_of_lucas 1563229 6 [2, 2, 3, 3, 173, 251] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_3, p_173, p_251, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1684741 : Nat.Prime 1684741 :=
  prime_of_lucas 1684741 10 [2, 2, 3, 5, 43, 653] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_5, p_43, p_653, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_1995709 : Nat.Prime 1995709 :=
  prime_of_lucas 1995709 14 [2, 2, 3, 11, 13, 1163] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_11, p_13, p_1163, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2206769 : Nat.Prime 2206769 :=
  prime_of_lucas 2206769 3 [2, 2, 2, 2, 107, 1289] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_107, p_1289, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_2384497 : Nat.Prime 2384497 :=
  prime_of_lucas 2384497 5 [2, 2, 2, 2, 3, 3, 29, 571] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_3, p_3, p_29, p_571, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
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
private lemma p_4248227 : Nat.Prime 4248227 :=
  prime_of_lucas 4248227 2 [2, 787, 2699] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_787, p_2699, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_7832509 : Nat.Prime 7832509 :=
  prime_of_lucas 7832509 7 [2, 2, 3, 239, 2731] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_239, p_2731, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_13155349 : Nat.Prime 13155349 :=
  prime_of_lucas 13155349 6 [2, 2, 3, 17, 59, 1093] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_17, p_59, p_1093, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_20699101 : Nat.Prime 20699101 :=
  prime_of_lucas 20699101 6 [2, 2, 3, 3, 5, 5, 109, 211] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_3, p_3, p_5, p_5, p_109, p_211, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_28564009 : Nat.Prime 28564009 :=
  prime_of_lucas 28564009 7 [2, 2, 2, 3, 11, 257, 421] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_11, p_257, p_421, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_35564761 : Nat.Prime 35564761 :=
  prime_of_lucas 35564761 19 [2, 2, 2, 3, 3, 5, 7, 11, 1283] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_3, p_3, p_5, p_7, p_11, p_1283, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_49459577 : Nat.Prime 49459577 :=
  prime_of_lucas 49459577 3 [2, 2, 2, 1061, 5827] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_1061, p_5827, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_62248793 : Nat.Prime 62248793 :=
  prime_of_lucas 62248793 3 [2, 2, 2, 61, 199, 641] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_61, p_199, p_641, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_93460993 : Nat.Prime 93460993 :=
  prime_of_lucas 93460993 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 71, 857] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_2, p_2, p_2, p_3, p_71, p_857, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_108824257 : Nat.Prime 108824257 :=
  prime_of_lucas 108824257 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 71, 887] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_3, p_3, p_3, p_71, p_887, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl
set_option maxRecDepth 100000 in
private lemma p_217648513 : Nat.Prime 217648513 :=
  prime_of_lucas 217648513 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 71, 887] (by norm_num) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_2, p_3, p_3, p_3, p_71, p_887, fun _ h => absurd h List.not_mem_nil⟩) rfl rfl

end Certificates

section Closure

private structure Ctx (a : ℕ) (P : Finset ℕ) : Prop where
  ha : a % 4 = 2
  h3 : 3 ∣ a / 2
  h65 : 65 ∣ 2 ^ a + 1
  hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 13 ∧
    q ∉ ({23, 137, 547} : Finset ℕ)
  hbal : ((2 ^ a + 1) / 65) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P, q)
  hseed : (2 ^ a + 1) / 65 ∣ ∏ q ∈ P, q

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
    (hq : q.Prime) (hq5 : q ≠ 5) (hq13 : q ≠ 13) (hqd : q ∣ 2 ^ (2 * d) + 1) : q ∈ P := by
  have hqa : q ∣ 2 ^ a + 1 := hqd.trans (fermat_dvd c.ha hd)
  have h5N : 65 * ((2 ^ a + 1) / 65) = 2 ^ a + 1 := Nat.mul_div_cancel' c.h65
  rw [← h5N] at hqa
  have hcop : Nat.Coprime q 65 := by
    have e : (65 : ℕ) = 5 * 13 := by norm_num
    rw [e]
    exact Nat.Coprime.mul_right ((Nat.coprime_primes hq (by norm_num)).mpr hq5)
      ((Nat.coprime_primes hq (by norm_num)).mpr hq13)
  exact mem_of_dvd_prod c hq ((hcop.dvd_of_dvd_mul_left hqa).trans c.hseed)

private lemma three_mul_dvd {a : ℕ} {P : Finset ℕ} (c : Ctx a P) {d : ℕ} (hd3 : Nat.Coprime 3 d)
    (hd : d ∣ a / 2) : 3 * d ∣ a / 2 :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd hd3 c.h3 hd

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
    (h : r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 23 ∨ r = 137 ∨ r = 547) : False := by
  obtain ⟨_, _, _, h5, h7, h13, hF⟩ := c.hP r hr
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h5 rfl
  · exact h7 rfl
  · exact h13 rfl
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


private lemma kill_131 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 131 ∣ a / 2) : False := by
  have h0 : 12577 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_12577 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_151 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 151 ∣ a / 2) : False := by
  have h0 : 5437 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_5437 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 2719 ∈ P := memP_of_succ c h0 p_2719 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_157 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 157 ∣ a / 2) : False := by
  have h0 : 3769 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_3769 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_167 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 167 ∣ a / 2) : False := by
  have h0 : 857713 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_857713 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_173 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 173 ∣ a / 2) : False := by
  have h0 : 41521 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_41521 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_179 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 179 ∣ a / 2) : False := by
  have h0 : 111697 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_111697 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 55849 ∈ P := memP_of_succ c h0 p_55849 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_211 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 211 ∣ a / 2) : False := by
  have h0 : 20699101 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_20699101 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 277 ∈ P := memP_of_succ c h0 p_277 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 139 ∈ P := memP_of_succ c h1 p_139 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_223 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 223 ∣ a / 2) : False := by
  have h0 : 2677 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_2677 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_227 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 227 ∣ a / 2) : False := by
  have h0 : 5449 ∈ P := memP_of_fermat c hd p_5449 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_229 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 229 ∣ a / 2) : False := by
  have h0 : 2749 ∈ P := memP_of_fermat c hd p_2749 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_233 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 233 ∣ a / 2) : False := by
  have h0 : 2797 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_2797 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1399 ∈ P := memP_of_succ c h0 p_1399 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_239 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 239 ∣ a / 2) : False := by
  have h0 : 7832509 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_7832509 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_241 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 241 ∣ a / 2) : False := by
  have h0 : 83869 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_83869 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_251 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 251 ∣ a / 2) : False := by
  have h0 : 1563229 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_1563229 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_257 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 257 ∣ a / 2) : False := by
  have h0 : 28564009 ∈ P := memP_of_fermat c hd p_28564009 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_263 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 263 ∣ a / 2) : False := by
  have h0 : 119929 ∈ P := memP_of_fermat c hd p_119929 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_269 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 269 ∣ a / 2) : False := by
  have h0 : 2153 ∈ P := memP_of_fermat c hd p_2153 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 359 ∈ P := memP_of_succ c h0 p_359 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_271 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 271 ∣ a / 2) : False := by
  have h0 : 3253 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_3253 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1627 ∈ P := memP_of_succ c h0 p_1627 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 37 ∈ P := memP_of_succ c h1 p_37 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 19 ∈ P := memP_of_succ c h2 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 5 ∈ P := memP_of_succ c h3 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_277 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 277 ∣ a / 2) : False := by
  have h0 : 1109 ∈ P := memP_of_fermat c hd p_1109 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_281 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 281 ∣ a / 2) : False := by
  have h0 : 3373 ∈ P := memP_of_fermat c hd p_3373 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_283 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 283 ∣ a / 2) : False := by
  have h0 : 526381 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_526381 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 263191 ∈ P := memP_of_succ c h0 p_263191 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 167 ∈ P := memP_of_succ c h1 p_167 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 7 ∈ P := memP_of_succ c h2 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_293 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 293 ∣ a / 2) : False := by
  have h0 : 3517 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_3517 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1759 ∈ P := memP_of_succ c h0 p_1759 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_307 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 307 ∣ a / 2) : False := by
  have h0 : 1229 ∈ P := memP_of_fermat c hd p_1229 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_311 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 311 ∣ a / 2) : False := by
  have h0 : 3733 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_3733 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1867 ∈ P := memP_of_succ c h0 p_1867 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 467 ∈ P := memP_of_succ c h1 p_467 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 13 ∈ P := memP_of_succ c h2 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_313 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 313 ∣ a / 2) : False := by
  have h0 : 42569 ∈ P := memP_of_fermat c hd p_42569 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_317 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 317 ∣ a / 2) : False := by
  have h0 : 15217 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_15217 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_331 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 331 ∣ a / 2) : False := by
  have h0 : 589181 ∈ P := memP_of_fermat c hd p_589181 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 79 ∈ P := memP_of_succ c h0 p_79 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_337 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 337 ∣ a / 2) : False := by
  have h0 : 5393 ∈ P := memP_of_fermat c hd p_5393 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 29 ∈ P := memP_of_succ c h0 p_29 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_347 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 347 ∣ a / 2) : False := by
  have h0 : 2777 ∈ P := memP_of_fermat c hd p_2777 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 463 ∈ P := memP_of_succ c h0 p_463 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 29 ∈ P := memP_of_succ c h1 p_29 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_349 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 349 ∣ a / 2) : False := by
  have h0 : 8377 ∈ P := memP_of_fermat c hd p_8377 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 59 ∈ P := memP_of_succ c h0 p_59 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_359 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 359 ∣ a / 2) : False := by
  have h0 : 585889 ∈ P := memP_of_fermat c hd p_585889 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_373 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 373 ∣ a / 2) : False := by
  have h0 : 1493 ∈ P := memP_of_fermat c hd p_1493 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 83 ∈ P := memP_of_succ c h0 p_83 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 7 ∈ P := memP_of_succ c h1 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_379 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 379 ∣ a / 2) : False := by
  have h0 : 4549 ∈ P := memP_of_fermat c hd p_4549 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_383 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 383 ∣ a / 2) : False := by
  have h0 : 4597 ∈ P := memP_of_fermat c hd p_4597 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_11 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_389 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 389 ∣ a / 2) : False := by
  have h0 : 51349 ∈ P := memP_of_fermat c hd p_51349 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_397 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 397 ∣ a / 2) : False := by
  have h0 : 11117 ∈ P := memP_of_fermat c hd p_11117 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 109 ∈ P := memP_of_succ c h0 p_109 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_401 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 401 ∣ a / 2) : False := by
  have h0 : 3209 ∈ P := memP_of_fermat c hd p_3209 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_409 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 409 ∣ a / 2) : False := by
  have h0 : 1637 ∈ P := memP_of_fermat c hd p_1637 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_419 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 419 ∣ a / 2) : False := by
  have h0 : 53633 ∈ P := memP_of_fermat c hd p_53633 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_421 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 421 ∣ a / 2) : False := by
  have h0 : 95989 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_95989 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_431 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 431 ∣ a / 2) : False := by
  have h0 : 91373 ∈ P := memP_of_fermat c hd p_91373 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 97 ∈ P := memP_of_succ c h0 p_97 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 7 ∈ P := memP_of_succ c h1 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_433 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 433 ∣ a / 2) : False := by
  have h0 : 1733 ∈ P := memP_of_fermat c hd p_1733 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_17 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_439 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 439 ∣ a / 2) : False := by
  have h0 : 142237 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_142237 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 71119 ∈ P := memP_of_succ c h0 p_71119 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_449 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 449 ∣ a / 2) : False := by
  have h0 : 3593 ∈ P := memP_of_fermat c hd p_3593 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 599 ∈ P := memP_of_succ c h0 p_599 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_457 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 457 ∣ a / 2) : False := by
  have h0 : 71293 ∈ P := memP_of_fermat c hd p_71293 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 829 ∈ P := memP_of_succ c h0 p_829 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_461 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 461 ∣ a / 2) : False := by
  have h0 : 14753 ∈ P := memP_of_fermat c hd p_14753 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 2459 ∈ P := memP_of_succ c h0 p_2459 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_463 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 463 ∣ a / 2) : False := by
  have h0 : 5557 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_5557 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_467 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 467 ∣ a / 2) : False := by
  have h0 : 252181 ∈ P := memP_of_fermat c hd p_252181 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_479 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 479 ∣ a / 2) : False := by
  have h0 : 5749 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_5749 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_487 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 487 ∣ a / 2) : False := by
  have h0 : 1949 ∈ P := memP_of_fermat c hd p_1949 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_491 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 491 ∣ a / 2) : False := by
  have h0 : 3929 ∈ P := memP_of_fermat c hd p_3929 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_499 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 499 ∣ a / 2) : False := by
  have h0 : 1997 ∈ P := memP_of_fermat c hd p_1997 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 37 ∈ P := memP_of_succ c h0 p_37 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 19 ∈ P := memP_of_succ c h1 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_503 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 503 ∣ a / 2) : False := by
  have h0 : 6037 ∈ P := memP_of_fermat c hd p_6037 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 3019 ∈ P := memP_of_succ c h0 p_3019 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_509 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 509 ∣ a / 2) : False := by
  have h0 : 4073 ∈ P := memP_of_fermat c hd p_4073 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_521 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 521 ∣ a / 2) : False := by
  have h0 : 16673 ∈ P := memP_of_fermat c hd p_16673 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_523 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 523 ∣ a / 2) : False := by
  have h0 : 6277 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_6277 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 73 ∈ P := memP_of_succ c h0 p_73 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 37 ∈ P := memP_of_succ c h1 p_37 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 19 ∈ P := memP_of_succ c h2 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 5 ∈ P := memP_of_succ c h3 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_541 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 541 ∣ a / 2) : False := by
  have h0 : 19477 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_19477 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 9739 ∈ P := memP_of_succ c h0 p_9739 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_547 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 547 ∣ a / 2) : False := by
  have h0 : 288817 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_288817 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 144409 ∈ P := memP_of_succ c h0 p_144409 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_563 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 563 ∣ a / 2) : False := by
  have h0 : 13513 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_13513 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 29 ∈ P := memP_of_succ c h0 p_29 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_569 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 569 ∣ a / 2) : False := by
  have h0 : 6829 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_6829 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_571 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 571 ∣ a / 2) : False := by
  have h0 : 2384497 ∈ P := memP_of_fermat c hd p_2384497 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 25367 ∈ P := memP_of_succ c h0 p_25367 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 7 ∈ P := memP_of_succ c h1 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_577 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 577 ∣ a / 2) : False := by
  have h0 : 2309 ∈ P := memP_of_fermat c hd p_2309 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_587 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 587 ∣ a / 2) : False := by
  have h0 : 35221 ∈ P := memP_of_fermat c hd p_35221 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1601 ∈ P := memP_of_succ c h0 p_1601 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 89 ∈ P := memP_of_succ c h1 p_89 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_593 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 593 ∣ a / 2) : False := by
  have h0 : 42697 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_42697 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 577 ∈ P := memP_of_succ c h0 p_577 (by norm_num) (by norm_num) (by norm_num)
  exact kill_sq c h1 p_17 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_599 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 599 ∣ a / 2) : False := by
  have h0 : 28753 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_28753 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1307 ∈ P := memP_of_succ c h0 p_1307 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 109 ∈ P := memP_of_succ c h1 p_109 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_601 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 601 ∣ a / 2) : False := by
  have h0 : 7213 ∈ P := memP_of_fermat c hd p_7213 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 3607 ∈ P := memP_of_succ c h0 p_3607 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 41 ∈ P := memP_of_succ c h1 p_41 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 7 ∈ P := memP_of_succ c h2 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_607 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 607 ∣ a / 2) : False := by
  have h0 : 29137 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_29137 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 857 ∈ P := memP_of_succ c h0 p_857 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 13 ∈ P := memP_of_succ c h1 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_613 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 613 ∣ a / 2) : False := by
  have h0 : 485497 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_485497 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_617 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 617 ∣ a / 2) : False := by
  have h0 : 86381 ∈ P := memP_of_fermat c hd p_86381 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 4799 ∈ P := memP_of_succ c h0 p_4799 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_619 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 619 ∣ a / 2) : False := by
  have h0 : 2477 ∈ P := memP_of_fermat c hd p_2477 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_631 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 631 ∣ a / 2) : False := by
  have h0 : 7573 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_7573 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_641 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 641 ∣ a / 2) : False := by
  have h0 : 62248793 ∈ P := memP_of_fermat c hd p_62248793 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 6977 ∈ P := memP_of_succ c h0 p_6977 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 1163 ∈ P := memP_of_succ c h1 p_1163 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 97 ∈ P := memP_of_succ c h2 p_97 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 7 ∈ P := memP_of_succ c h3 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_643 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 643 ∣ a / 2) : False := by
  have h0 : 7717 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_7717 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 227 ∈ P := memP_of_succ c h0 p_227 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 19 ∈ P := memP_of_succ c h1 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_647 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 647 ∣ a / 2) : False := by
  have h0 : 23293 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_23293 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_653 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 653 ∣ a / 2) : False := by
  have h0 : 1684741 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_1684741 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 842371 ∈ P := memP_of_succ c h0 p_842371 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 1069 ∈ P := memP_of_succ c h1 p_1069 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_659 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 659 ∣ a / 2) : False := by
  have h0 : 5273 ∈ P := memP_of_fermat c hd p_5273 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 293 ∈ P := memP_of_succ c h0 p_293 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 7 ∈ P := memP_of_succ c h1 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_661 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 661 ∣ a / 2) : False := by
  have h0 : 126913 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_126913 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 23 ∈ P := memP_of_succ c h0 p_23 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_673 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 673 ∣ a / 2) : False := by
  have h0 : 2693 ∈ P := memP_of_fermat c hd p_2693 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 449 ∈ P := memP_of_succ c h0 p_449 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_677 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 677 ∣ a / 2) : False := by
  have h0 : 5417 ∈ P := memP_of_fermat c hd p_5417 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_683 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 683 ∣ a / 2) : False := by
  have h0 : 967129 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_967129 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_691 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 691 ∣ a / 2) : False := by
  have h0 : 8293 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_8293 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_701 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 701 ∣ a / 2) : False := by
  have h0 : 42061 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_42061 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 21031 ∈ P := memP_of_succ c h0 p_21031 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 239 ∈ P := memP_of_succ c h1 p_239 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_709 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 709 ∣ a / 2) : False := by
  have h0 : 2837 ∈ P := memP_of_fermat c hd p_2837 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 43 ∈ P := memP_of_succ c h0 p_43 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h0 h1 (by norm_num) p_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_719 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 719 ∣ a / 2) : False := by
  have h0 : 8629 ∈ P := memP_of_fermat c hd p_8629 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_727 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 727 ∣ a / 2) : False := by
  have h0 : 2909 ∈ P := memP_of_fermat c hd p_2909 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_733 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 733 ∣ a / 2) : False := by
  have h0 : 627449 ∈ P := memP_of_fermat c hd p_627449 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_739 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 739 ∣ a / 2) : False := by
  have h0 : 2957 ∈ P := memP_of_fermat c hd p_2957 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 29 ∈ P := memP_of_succ c h0 p_29 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_751 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 751 ∣ a / 2) : False := by
  have h0 : 9013 ∈ P := memP_of_fermat c hd p_9013 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 4507 ∈ P := memP_of_succ c h0 p_4507 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 7 ∈ P := memP_of_succ c h1 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_761 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 761 ∣ a / 2) : False := by
  have h0 : 9133 ∈ P := memP_of_fermat c hd p_9133 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 4567 ∈ P := memP_of_succ c h0 p_4567 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 571 ∈ P := memP_of_succ c h1 p_571 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 13 ∈ P := memP_of_succ c h2 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_769 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 769 ∣ a / 2) : False := by
  have h0 : 18457 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_18457 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 839 ∈ P := memP_of_succ c h0 p_839 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_773 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 773 ∣ a / 2) : False := by
  have h0 : 9277 ∈ P := memP_of_fermat c hd p_9277 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 4639 ∈ P := memP_of_succ c h0 p_4639 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_787 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 787 ∣ a / 2) : False := by
  have h0 : 47221 ∈ P := memP_of_fermat c hd p_47221 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_797 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 797 ∣ a / 2) : False := by
  have h0 : 86077 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_86077 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 223 ∈ P := memP_of_succ c h0 p_223 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 7 ∈ P := memP_of_succ c h1 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_809 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 809 ∣ a / 2) : False := by
  have h0 : 6473 ∈ P := memP_of_fermat c hd p_6473 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_811 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 811 ∣ a / 2) : False := by
  have h0 : 9733 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_9733 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 157 ∈ P := memP_of_succ c h0 p_157 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 79 ∈ P := memP_of_succ c h1 p_79 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_821 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 821 ∣ a / 2) : False := by
  have h0 : 39409 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_39409 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_823 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 823 ∣ a / 2) : False := by
  have h0 : 19753 ∈ P := memP_of_fermat c hd p_19753 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_827 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 827 ∣ a / 2) : False := by
  have h0 : 36389 ∈ P := memP_of_fermat c hd p_36389 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_829 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 829 ∣ a / 2) : False := by
  have h0 : 9949 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_9949 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_839 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 839 ∣ a / 2) : False := by
  have h0 : 10069 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_10069 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_853 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 853 ∣ a / 2) : False := by
  have h0 : 3413 ∈ P := memP_of_fermat c hd p_3413 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 569 ∈ P := memP_of_succ c h0 p_569 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_857 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 857 ∣ a / 2) : False := by
  have h0 : 93460993 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_93460993 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 4248227 ∈ P := memP_of_succ c h0 p_4248227 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 43 ∈ P := memP_of_succ c h1 p_43 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h0 h2 (by norm_num) p_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_859 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 859 ∣ a / 2) : False := by
  have h0 : 41233 ∈ P := memP_of_fermat c hd p_41233 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 389 ∈ P := memP_of_succ c h0 p_389 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_863 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 863 ∣ a / 2) : False := by
  have h0 : 10357 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_10357 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5179 ∈ P := memP_of_succ c h0 p_5179 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_877 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 877 ∣ a / 2) : False := by
  have h0 : 31573 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_31573 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 15787 ∈ P := memP_of_succ c h0 p_15787 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 3947 ∈ P := memP_of_succ c h1 p_3947 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 7 ∈ P := memP_of_succ c h2 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_881 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 881 ∣ a / 2) : False := by
  have h0 : 292493 ∈ P := memP_of_fermat c hd p_292493 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_41 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_883 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 883 ∣ a / 2) : False := by
  have h0 : 3533 ∈ P := memP_of_fermat c hd p_3533 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_887 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 887 ∣ a / 2) : False := by
  have h0 : 217648513 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_217648513 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 108824257 ∈ P := memP_of_succ c h0 p_108824257 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 110819 ∈ P := memP_of_succ c h1 p_110819 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_907 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 907 ∣ a / 2) : False := by
  have h0 : 370057 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_370057 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_911 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 911 ∣ a / 2) : False := by
  have h0 : 29153 ∈ P := memP_of_fermat c hd p_29153 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 113 ∈ P := memP_of_succ c h0 p_113 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 19 ∈ P := memP_of_succ c h1 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_919 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 919 ∣ a / 2) : False := by
  have h0 : 3677 ∈ P := memP_of_fermat c hd p_3677 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 613 ∈ P := memP_of_succ c h0 p_613 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 307 ∈ P := memP_of_succ c h1 p_307 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 7 ∈ P := memP_of_succ c h2 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_929 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 929 ∣ a / 2) : False := by
  have h0 : 7433 ∈ P := memP_of_fermat c hd p_7433 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_937 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 937 ∣ a / 2) : False := by
  have h0 : 202393 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_202393 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 101197 ∈ P := memP_of_succ c h0 p_101197 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 50599 ∈ P := memP_of_succ c h1 p_50599 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_941 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 941 ∣ a / 2) : False := by
  have h0 : 3383837 ∈ P := memP_of_fermat c hd p_3383837 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 3547 ∈ P := memP_of_succ c h0 p_3547 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 887 ∈ P := memP_of_succ c h1 p_887 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 37 ∈ P := memP_of_succ c h2 p_37 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 19 ∈ P := memP_of_succ c h3 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h5 : 5 ∈ P := memP_of_succ c h4 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h5 (by norm_num)

private lemma kill_947 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 947 ∣ a / 2) : False := by
  have h0 : 189401 ∈ P := memP_of_fermat c hd p_189401 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 31567 ∈ P := memP_of_succ c h0 p_31567 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 1973 ∈ P := memP_of_succ c h1 p_1973 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 7 ∈ P := memP_of_succ c h2 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_953 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 953 ∣ a / 2) : False := by
  have h0 : 11437 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_11437 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_967 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 967 ∣ a / 2) : False := by
  have h0 : 328781 ∈ P := memP_of_fermat c hd p_328781 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1481 ∈ P := memP_of_succ c h0 p_1481 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 13 ∈ P := memP_of_succ c h1 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_971 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 971 ∣ a / 2) : False := by
  have h0 : 19421 ∈ P := memP_of_fermat c hd p_19421 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_977 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 977 ∣ a / 2) : False := by
  have h0 : 117241 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_117241 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  exact kill_sq c h0 p_31 (by norm_num) (by norm_num) (by norm_num)

private lemma kill_983 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 983 ∣ a / 2) : False := by
  have h0 : 23593 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_23593 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 251 ∈ P := memP_of_succ c h0 p_251 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 7 ∈ P := memP_of_succ c h1 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_991 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 991 ∣ a / 2) : False := by
  have h0 : 27749 ∈ P := memP_of_fermat c hd p_27749 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_997 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 997 ∣ a / 2) : False := by
  have h0 : 3989 ∈ P := memP_of_fermat c hd p_3989 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1009 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1009 ∣ a / 2) : False := by
  have h0 : 12109 ∈ P := memP_of_fermat c hd p_12109 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1013 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1013 ∣ a / 2) : False := by
  have h0 : 12157 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_12157 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 6079 ∈ P := memP_of_succ c h0 p_6079 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1019 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1019 ∣ a / 2) : False := by
  have h0 : 61141 ∈ P := memP_of_fermat c hd p_61141 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1021 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1021 ∣ a / 2) : False := by
  have h0 : 171529 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_171529 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1031 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1031 ∣ a / 2) : False := by
  have h0 : 12373 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_12373 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 23 ∈ P := memP_of_succ c h0 p_23 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1033 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1033 ∣ a / 2) : False := by
  have h0 : 4133 ∈ P := memP_of_fermat c hd p_4133 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1039 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1039 ∣ a / 2) : False := by
  have h0 : 4157 ∈ P := memP_of_fermat c hd p_4157 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1049 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1049 ∣ a / 2) : False := by
  have h0 : 12589 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_12589 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1051 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1051 ∣ a / 2) : False := by
  have h0 : 12613 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_12613 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1061 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1061 ∣ a / 2) : False := by
  have h0 : 49459577 ∈ P := memP_of_fermat c hd p_49459577 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1063 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1063 ∣ a / 2) : False := by
  have h0 : 4253 ∈ P := memP_of_fermat c hd p_4253 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 709 ∈ P := memP_of_succ c h0 p_709 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1069 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1069 ∣ a / 2) : False := by
  have h0 : 12829 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_12829 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1087 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1087 ∣ a / 2) : False := by
  have h0 : 4349 ∈ P := memP_of_fermat c hd p_4349 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1091 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1091 ∣ a / 2) : False := by
  have h0 : 13093 ∈ P := memP_of_fermat c hd p_13093 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 6547 ∈ P := memP_of_succ c h0 p_6547 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 1637 ∈ P := memP_of_succ c h1 p_1637 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 7 ∈ P := memP_of_succ c h2 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1093 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1093 ∣ a / 2) : False := by
  have h0 : 13155349 ∈ P := memP_of_fermat c hd p_13155349 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1097 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1097 ∣ a / 2) : False := by
  have h0 : 114089 ∈ P := memP_of_fermat c hd p_114089 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1103 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1103 ∣ a / 2) : False := by
  have h0 : 39709 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_39709 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1109 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1109 ∣ a / 2) : False := by
  have h0 : 13309 ∈ P := memP_of_fermat c hd p_13309 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1117 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1117 ∣ a / 2) : False := by
  have h0 : 40213 ∈ P := memP_of_fermat c hd p_40213 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 20107 ∈ P := memP_of_succ c h0 p_20107 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 457 ∈ P := memP_of_succ c h1 p_457 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 229 ∈ P := memP_of_succ c h2 p_229 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 5 ∈ P := memP_of_succ c h3 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_1123 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1123 ∣ a / 2) : False := by
  have h0 : 4493 ∈ P := memP_of_fermat c hd p_4493 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1129 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1129 ∣ a / 2) : False := by
  have h0 : 4517 ∈ P := memP_of_fermat c hd p_4517 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 251 ∈ P := memP_of_succ c h0 p_251 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 7 ∈ P := memP_of_succ c h1 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1151 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1151 ∣ a / 2) : False := by
  have h0 : 36833 ∈ P := memP_of_fermat c hd p_36833 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1153 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1153 ∣ a / 2) : False := by
  have h0 : 152197 ∈ P := memP_of_fermat c hd p_152197 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 76099 ∈ P := memP_of_succ c h0 p_76099 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1163 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1163 ∣ a / 2) : False := by
  have h0 : 1995709 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_1995709 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1171 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1171 ∣ a / 2) : False := by
  have h0 : 477769 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_477769 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1181 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1181 ∣ a / 2) : False := by
  have h0 : 14173 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_14173 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1187 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1187 ∣ a / 2) : False := by
  have h0 : 99709 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_99709 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1193 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1193 ∣ a / 2) : False := by
  have h0 : 214741 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_214741 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 43 ∈ P := memP_of_succ c h0 p_43 (by norm_num) (by norm_num) (by norm_num)
  exact kill_coll c h0 h1 (by norm_num) p_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kill_1201 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1201 ∣ a / 2) : False := by
  have h0 : 2786321 ∈ P := memP_of_fermat c hd p_2786321 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1213 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1213 ∣ a / 2) : False := by
  have h0 : 14557 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_14557 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 29 ∈ P := memP_of_succ c h0 p_29 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1217 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1217 ∣ a / 2) : False := by
  have h0 : 116833 ∈ P := memP_of_fermat c hd p_116833 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 58417 ∈ P := memP_of_succ c h0 p_58417 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 29209 ∈ P := memP_of_succ c h1 p_29209 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1223 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1223 ∣ a / 2) : False := by
  have h0 : 44029 ∈ P := memP_of_fermat c hd p_44029 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1229 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1229 ∣ a / 2) : False := by
  have h0 : 9833 ∈ P := memP_of_fermat c hd p_9833 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 149 ∈ P := memP_of_succ c h0 p_149 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1231 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1231 ∣ a / 2) : False := by
  have h0 : 34469 ∈ P := memP_of_fermat c hd p_34469 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1237 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1237 ∣ a / 2) : False := by
  have h0 : 3265681 ∈ P := memP_of_fermat c hd p_3265681 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1249 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1249 ∣ a / 2) : False := by
  have h0 : 74941 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_74941 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1259 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1259 ∣ a / 2) : False := by
  have h0 : 513673 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_513673 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1277 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1277 ∣ a / 2) : False := by
  have h0 : 30649 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_30649 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1279 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1279 ∣ a / 2) : False := by
  have h0 : 15349 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_15349 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1283 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1283 ∣ a / 2) : False := by
  have h0 : 35564761 ∈ P := memP_of_fermat c hd p_35564761 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 23 ∈ P := memP_of_succ c h0 p_23 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1289 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1289 ∣ a / 2) : False := by
  have h0 : 2206769 ∈ P := memP_of_fermat c hd p_2206769 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1291 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1291 ∣ a / 2) : False := by
  have h0 : 867553 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_867553 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 433777 ∈ P := memP_of_succ c h0 p_433777 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 2027 ∈ P := memP_of_succ c h1 p_2027 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 13 ∈ P := memP_of_succ c h2 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1297 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1297 ∣ a / 2) : False := by
  have h0 : 5189 ∈ P := memP_of_fermat c hd p_5189 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1301 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1301 ∣ a / 2) : False := by
  have h0 : 947129 ∈ P := memP_of_fermat c hd p_947129 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1303 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1303 ∣ a / 2) : False := by
  have h0 : 67757 ∈ P := memP_of_fermat c hd p_67757 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 23 ∈ P := memP_of_succ c h0 p_23 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1307 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1307 ∣ a / 2) : False := by
  have h0 : 109789 ∈ P := memP_of_fermat c hd p_109789 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1319 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1319 ∣ a / 2) : False := by
  have h0 : 31657 ∈ P := memP_of_fermat c hd p_31657 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1439 ∈ P := memP_of_succ c h0 p_1439 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1321 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1321 ∣ a / 2) : False := by
  have h0 : 63409 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_63409 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1327 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1327 ∣ a / 2) : False := by
  have h0 : 5309 ∈ P := memP_of_fermat c hd p_5309 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1361 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1361 ∣ a / 2) : False := by
  have h0 : 16333 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_16333 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 8167 ∈ P := memP_of_succ c h0 p_8167 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 1021 ∈ P := memP_of_succ c h1 p_1021 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 7 ∈ P := memP_of_succ c h2 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1367 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1367 ∣ a / 2) : False := by
  have h0 : 82021 ∈ P := memP_of_fermat c hd p_82021 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 41011 ∈ P := memP_of_succ c h0 p_41011 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 10253 ∈ P := memP_of_succ c h1 p_10253 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 1709 ∈ P := memP_of_succ c h2 p_1709 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 5 ∈ P := memP_of_succ c h3 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_1373 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1373 ∣ a / 2) : False := by
  have h0 : 16477 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_16477 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1381 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1381 ∣ a / 2) : False := by
  have h0 : 16573 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_16573 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 8287 ∈ P := memP_of_succ c h0 p_8287 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 7 ∈ P := memP_of_succ c h1 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1399 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1399 ∣ a / 2) : False := by
  have h0 : 1163969 ∈ P := memP_of_fermat c hd p_1163969 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1409 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1409 ∣ a / 2) : False := by
  have h0 : 11273 ∈ P := memP_of_fermat c hd p_11273 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1879 ∈ P := memP_of_succ c h0 p_1879 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1423 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1423 ∣ a / 2) : False := by
  have h0 : 5693 ∈ P := memP_of_fermat c hd p_5693 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1427 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1427 ∣ a / 2) : False := by
  have h0 : 136993 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_136993 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1433 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1433 ∣ a / 2) : False := by
  have h0 : 1478857 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_1478857 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 379 ∈ P := memP_of_succ c h0 p_379 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1439 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1439 ∣ a / 2) : False := by
  have h0 : 34537 ∈ P := memP_of_fermat c hd p_34537 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7 ∈ P := memP_of_succ c h0 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1447 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1447 ∣ a / 2) : False := by
  have h0 : 34729 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_34729 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1451 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1451 ∣ a / 2) : False := by
  have h0 : 52237 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_52237 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 26119 ∈ P := memP_of_succ c h0 p_26119 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1453 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1453 ∣ a / 2) : False := by
  have h0 : 5813 ∈ P := memP_of_fermat c hd p_5813 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 19 ∈ P := memP_of_succ c h0 p_19 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 5 ∈ P := memP_of_succ c h1 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1459 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1459 ∣ a / 2) : False := by
  have h0 : 17509 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_17509 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1471 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1471 ∣ a / 2) : False := by
  have h0 : 23537 ∈ P := memP_of_fermat c hd p_23537 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 3923 ∈ P := memP_of_succ c h0 p_3923 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 109 ∈ P := memP_of_succ c h1 p_109 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 5 ∈ P := memP_of_succ c h2 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1481 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1481 ∣ a / 2) : False := by
  have h0 : 3424073 ∈ P := memP_of_fermat c hd p_3424073 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 41 ∈ P := memP_of_succ c h0 p_41 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 7 ∈ P := memP_of_succ c h1 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1483 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1483 ∣ a / 2) : False := by
  have h0 : 35593 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_35593 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 13 ∈ P := memP_of_succ c h0 p_13 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private lemma kill_1487 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1487 ∣ a / 2) : False := by
  have h0 : 11897 ∈ P := memP_of_fermat c hd p_11897 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 661 ∈ P := memP_of_succ c h0 p_661 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 331 ∈ P := memP_of_succ c h1 p_331 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 83 ∈ P := memP_of_succ c h2 p_83 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 7 ∈ P := memP_of_succ c h3 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h4 (by norm_num)

private lemma kill_1489 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1489 ∣ a / 2) : False := by
  have h0 : 59561 ∈ P := memP_of_fermat c hd p_59561 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 1103 ∈ P := memP_of_succ c h0 p_1103 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 23 ∈ P := memP_of_succ c h1 p_23 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h2 (by norm_num)

private lemma kill_1493 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1493 ∣ a / 2) : False := by
  have h0 : 47777 ∈ P := memP_of_fermat c hd p_47777 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 7963 ∈ P := memP_of_succ c h0 p_7963 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 181 ∈ P := memP_of_succ c h1 p_181 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 7 ∈ P := memP_of_succ c h2 p_7 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h3 (by norm_num)

private lemma kill_1499 {a : ℕ} {P : Finset ℕ} (c : Ctx a P) (hd : 1499 ∣ a / 2) : False := by
  have h0 : 17989 ∈ P := memP_of_fermat c (three_mul_dvd c (by norm_num) hd) p_17989 (by norm_num) (by norm_num) (modPow_dvd_two_pow_add_one (by norm_num) rfl)
  have h1 : 5 ∈ P := memP_of_succ c h0 p_5 (by norm_num) (by norm_num) (by norm_num)
  exact kill_forb c h1 (by norm_num)

private def oldL : List ℕ := [137, 139, 149, 163, 181, 191, 193, 197, 199]
private def killL : List ℕ := [131, 151, 157, 167, 173, 179, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 751, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499]
private def survL : List ℕ := [353, 367, 443, 557, 743, 757, 1429]

set_option maxRecDepth 100000 in
private lemma kill_all {a : ℕ} {P : Finset ℕ} (c : Ctx a P) :
    ∀ p ∈ killL, p ∣ a / 2 → False := by
  simp only [killL, List.forall_mem_cons]
  exact ⟨kill_131 c, kill_151 c, kill_157 c, kill_167 c, kill_173 c, kill_179 c, kill_211 c, kill_223 c, kill_227 c, kill_229 c, kill_233 c, kill_239 c, kill_241 c, kill_251 c, kill_257 c, kill_263 c, kill_269 c, kill_271 c, kill_277 c, kill_281 c, kill_283 c, kill_293 c, kill_307 c, kill_311 c, kill_313 c, kill_317 c, kill_331 c, kill_337 c, kill_347 c, kill_349 c, kill_359 c, kill_373 c, kill_379 c, kill_383 c, kill_389 c, kill_397 c, kill_401 c, kill_409 c, kill_419 c, kill_421 c, kill_431 c, kill_433 c, kill_439 c, kill_449 c, kill_457 c, kill_461 c, kill_463 c, kill_467 c, kill_479 c, kill_487 c, kill_491 c, kill_499 c, kill_503 c, kill_509 c, kill_521 c, kill_523 c, kill_541 c, kill_547 c, kill_563 c, kill_569 c, kill_571 c, kill_577 c, kill_587 c, kill_593 c, kill_599 c, kill_601 c, kill_607 c, kill_613 c, kill_617 c, kill_619 c, kill_631 c, kill_641 c, kill_643 c, kill_647 c, kill_653 c, kill_659 c, kill_661 c, kill_673 c, kill_677 c, kill_683 c, kill_691 c, kill_701 c, kill_709 c, kill_719 c, kill_727 c, kill_733 c, kill_739 c, kill_751 c, kill_761 c, kill_769 c, kill_773 c, kill_787 c, kill_797 c, kill_809 c, kill_811 c, kill_821 c, kill_823 c, kill_827 c, kill_829 c, kill_839 c, kill_853 c, kill_857 c, kill_859 c, kill_863 c, kill_877 c, kill_881 c, kill_883 c, kill_887 c, kill_907 c, kill_911 c, kill_919 c, kill_929 c, kill_937 c, kill_941 c, kill_947 c, kill_953 c, kill_967 c, kill_971 c, kill_977 c, kill_983 c, kill_991 c, kill_997 c, kill_1009 c, kill_1013 c, kill_1019 c, kill_1021 c, kill_1031 c, kill_1033 c, kill_1039 c, kill_1049 c, kill_1051 c, kill_1061 c, kill_1063 c, kill_1069 c, kill_1087 c, kill_1091 c, kill_1093 c, kill_1097 c, kill_1103 c, kill_1109 c, kill_1117 c, kill_1123 c, kill_1129 c, kill_1151 c, kill_1153 c, kill_1163 c, kill_1171 c, kill_1181 c, kill_1187 c, kill_1193 c, kill_1201 c, kill_1213 c, kill_1217 c, kill_1223 c, kill_1229 c, kill_1231 c, kill_1237 c, kill_1249 c, kill_1259 c, kill_1277 c, kill_1279 c, kill_1283 c, kill_1289 c, kill_1291 c, kill_1297 c, kill_1301 c, kill_1303 c, kill_1307 c, kill_1319 c, kill_1321 c, kill_1327 c, kill_1361 c, kill_1367 c, kill_1373 c, kill_1381 c, kill_1399 c, kill_1409 c, kill_1423 c, kill_1427 c, kill_1433 c, kill_1439 c, kill_1447 c, kill_1451 c, kill_1453 c, kill_1459 c, kill_1471 c, kill_1481 c, kill_1483 c, kill_1487 c, kill_1489 c, kill_1493 c, kill_1499 c, fun _ h => absurd h List.not_mem_nil⟩

private def cover (x : ℕ) : Bool :=
  decide (x < 131) || oldL.contains x || killL.contains x || survL.contains x ||
  (List.range' 2 37).any (fun m => x % m == 0 && m < x)

private lemma cover_all : (List.range 1500).all cover = true := by decide +kernel

end Kills

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1.H1 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  intro a ha
  obtain ⟨ha10, ha12, h65, hsq, h9, hsurv, P', hc1, hc2, hP, hbal, h81, hseed, hv2, hv3, hmass⟩ := ha
  have h3 : 3 ∣ a / 2 := Nat.dvd_of_mod_eq_zero (by omega)
  have c : Ctx a P' := ⟨by omega, h3, h65, hP, hbal, hseed⟩
  by_cases hS : ∃ p ∈ ({353, 367, 443, 557, 743, 757, 1429} : Finset ℕ), p ∣ a / 2
  · exact Or.inl ⟨ha10, ha12, h65, hsq, h9, hS, P', hc1, hc2, hP, hbal, h81, hseed, hv2, hv3, hmass⟩
  · refine Or.inr ⟨ha10, ha12, h65, hsq, h9, ?_, P', hc1, hc2, hP, hbal, h81, hseed, hv2, hv3, hmass⟩
    intro p hp hd hp3
    by_contra hlt
    push Not at hlt
    obtain ⟨h131, hold⟩ := hsurv p hp hd hp3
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

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1_H1_R1
