import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H2.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H2.R1.H1.R1.H2
-- Credit: @AaronAugust2

/-!
The step is the branch of the sole-11 case where 128 divides e = n.factorization 11, the
2-adic valuations 14 and 15 of e are excluded, a = padicValNat 2 n is 2 mod 4, a mod 20 is
not 10, a mod 28 is not 14, 3, 5 and 7 divide n, 13 does not, and every odd prime divisor
of a is at least 131; the bound on a is to prove.

The reduction splits by the 2-adic valuation t of e. H1 covers 2 ^ 19 not dividing e, so
t is one of 7, ..., 18 with 14 and 15 excluded. H2 covers 2 ^ 20 dividing e with t neither
28 nor 29. In main, t = 19, 28 and 29 are impossible: if e % (2 * 2 ^ t) = 2 ^ t then
1 + 11 ^ (2 ^ t) divides the unitary factor 1 + 11 ^ e, so a prime factor q of 11 ^ (2 ^ t) + 1
is a simple prime of n and starts a forced chain of simple primes; each chain ends at a
prime whose successor contains an odd square, which is impossible (witnesses found by
computer, certified here by Lucas primality tests and iterated squaring):
  t = 19: q = 6874464257, chain 381914681, 7681, 167 with 3 * 3 | 167 + 1;
  t = 28: q = 3007013978113, chain 192930449, 75659 with 5 * 5 | 75659 + 1;
  t = 29: q = 1819992391681, chain 53438029, 5343803 with 3 * 3 | 5343803 + 1.
So e % 524288 = 0 forces 2 ^ 20 | e (t = 19 is excluded), and the two exclusions built
into H2 are exactly t = 28 and t = 29. The split is complementary to the merged reduction
R1 of the same step, which disposes of t in 7, ..., 12, 16, 19 by divisors 2 mod 3 and
splits off t = 13, t in 17, 18 and t at least 20.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem iter_mod_sq (b p r : ℕ) :
    (fun x : ℕ => x * x % p)^[r] (b % p) = b ^ 2 ^ r % p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.mul_mod, Nat.pow_succ 2 r, Nat.pow_mul,
      Nat.pow_two]

theorem prime_6874464257 : Nat.Prime 6874464257 := by
  refine lucas_primality 6874464257 (3 : ZMod 6874464257) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 6874464257 - 1 = [2^22, 11^1, 149^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 149 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide

theorem prime_3007013978113 : Nat.Prime 3007013978113 := by
  refine lucas_primality 3007013978113 (7 : ZMod 3007013978113) (by reduce_mod_char)
    (fun q hq hd => ?_)
  have fact : 3007013978113 - 1 = [2^29, 3^1, 1867^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 1867 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide

theorem prime_1819992391681 : Nat.Prime 1819992391681 := by
  refine lucas_primality 1819992391681 (41 : ZMod 1819992391681) (by reduce_mod_char)
    (fun q hq hd => ?_)
  have fact : 1819992391681 - 1 = [2^30, 3^1, 5^1, 113^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 113 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide

theorem prime_192930449 : Nat.Prime 192930449 := by
  refine lucas_primality 192930449 (3 : ZMod 192930449) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 192930449 - 1 = [2^4, 12058153^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 12058153 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide

theorem prime_53438029 : Nat.Prime 53438029 := by
  refine lucas_primality 53438029 (2 : ZMod 53438029) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 53438029 - 1 = [2^2, 3^1, 7^3, 12983^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 12983 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide

/-- The initial equality certifies a forced divisor of the power shift.
Each subsequent divisibility certifies a step to a prime factor of n. -/
theorem chain19 :
    11 ^ (2 ^ 19) % 6874464257 = 6874464256 ∧
    381914681 ∣ 6874464257 + 1 ∧ 7681 ∣ 381914681 + 1 ∧
    167 ∣ 7681 + 1 ∧ 167 % 12 = 11 := by
  exact ⟨(iter_mod_sq 11 6874464257 19).symm.trans (by decide +kernel), by decide +kernel⟩

theorem chain28 :
    11 ^ (2 ^ 28) % 3007013978113 = 3007013978112 ∧
    192930449 ∣ 3007013978113 + 1 ∧ 75659 ∣ 192930449 + 1 ∧
    75659 % 12 = 11 := by
  exact ⟨(iter_mod_sq 11 3007013978113 28).symm.trans (by decide +kernel), by decide +kernel⟩

theorem chain29 :
    11 ^ (2 ^ 29) % 1819992391681 = 1819992391680 ∧
    53438029 ∣ 1819992391681 + 1 ∧ 5343803 ∣ 53438029 + 1 ∧
    5343803 % 12 = 11 := by
  exact ⟨(iter_mod_sq 11 1819992391681 29).symm.trans (by decide +kernel), by decide +kernel⟩

theorem shift_divisor {b d q e : Nat} (hq : 1 < q)
    (period : b ^ (2*d) % q = 1) (half : b^d % q = q-1)
    (he : e % (2*d) = d) : q ∣ b^e + 1 := by
  have split := Nat.mod_add_div e (2*d)
  rw [he] at split
  conv => rhs; rw [← split, Nat.pow_add, Nat.pow_mul]
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod, Nat.mul_mod, half, Nat.pow_mod, period, Nat.one_pow]
  simp [Nat.mod_eq_of_lt (show 1 < q from hq),
    Nat.mod_eq_of_lt (show q - 1 < q by omega),
    show q - 1 + 1 = q by omega]

/-- A square one below the modulus is 1 modulo the modulus. -/
theorem mod_sq_one (q : Nat) (h : 2 ≤ q) : (q - 1) * (q - 1) % q = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j : Nat, q = j + 2 := ⟨q - 2, by omega⟩
  have e1 : j + 2 - 1 = j + 1 := by omega
  rw [e1]
  have e2 : (j + 1) * (j + 1) = (j + 2) * j + 1 := by ring
  rw [e2]
  have e3 : (j + 2) * j + 1 = 1 + (j + 2) * j := by omega
  rw [e3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Doubling the exponent of a half-period power gives residue 1. -/
theorem period_of_half {b d q : Nat} (h : b ^ d % q = q - 1) (h1 : 1 < q) :
    b ^ (2 * d) % q = 1 := by
  have hsplit : (2:ℕ) * d = d + d := by omega
  rw [hsplit, Nat.pow_add, Nat.mul_mod, h]
  exact mod_sq_one q (by omega)

theorem shift19 (e : Nat) (he : e % (2 * 2^19) = 2^19) :
    6874464257 ∣ 11^e + 1 :=
  shift_divisor (d := 2^19) (by decide) (period_of_half chain19.1 (by decide)) chain19.1 he

theorem shift28 (e : Nat) (he : e % (2 * 2^28) = 2^28) :
    3007013978113 ∣ 11^e + 1 :=
  shift_divisor (d := 2^28) (by decide) (period_of_half chain28.1 (by decide)) chain28.1 he

theorem shift29 (e : Nat) (he : e % (2 * 2^29) = 2^29) :
    1819992391681 ∣ 11^e + 1 :=
  shift_divisor (d := 2^29) (by decide) (period_of_half chain29.1 (by decide)) chain29.1 he

/-- A simple prime factor with successor divisible by 9 or 25 is
incompatible with the sole-11 balance. -/
theorem forbiddenSquares :
    3 * 3 ∣ 6874464257 + 1 ∧ 5 * 5 ∣ 192930449 + 1 ∧
    3 * 3 ∣ 5343803 + 1 := by decide +kernel

/-- Half of a multiple of m is 0 or m modulo twice m. -/
theorem dvd_mod_two_mul {e m : Nat} (hm : 0 < m) (h : m ∣ e) :
    e % (2 * m) = 0 ∨ e % (2 * m) = m := by
  obtain ⟨k, rfl⟩ := h
  rcases Nat.even_or_odd k with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact Or.inl (Nat.mod_eq_zero_of_dvd ⟨u, by ring⟩)
  · refine Or.inr ?_
    have hre : m * (2 * u + 1) = m + 2 * m * u := by ring
    rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 0 in
theorem exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) :
    n.factorization 11 % 1048576 ≠ 524288 ∧
    n.factorization 11 % 536870912 ≠ 268435456 ∧
    n.factorization 11 % 1073741824 ≠ 536870912 := by
  classical
  have hz : Nat.Prime 11 := ((unique 11).mpr rfl).1
  obtain ⟨hd, simple⟩ := simple_of_unique_repeated hn.2.ne' unique
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hd, hn.2.ne'⟩)
    (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨step, _, _, _, _, square, seed, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have start (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h11 : q ≠ 11)
      (d : q ∣ 11^(n.factorization 11) + 1) : q ∈ P :=
    seed q hq h2 (by simpa using h11) (by simpa only [Nat.add_comm 1] using d)
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have p := start _ prime_6874464257 (by decide) (by decide) (shift19 _ he)
    exact square 3 (by decide) (by decide) (by decide) _ p forbiddenSquares.1
  · intro he
    have p := start _ prime_3007013978113 (by decide) (by decide) (shift28 _ he)
    have s := step 192930449 prime_192930449 (by decide) (by decide) _ p chain28.2.1
    exact square 5 (by decide) (by decide) (by decide) _ s forbiddenSquares.2.1
  · intro he
    have p := start _ prime_1819992391681 (by decide) (by decide) (shift29 _ he)
    have s := step 53438029 prime_53438029 (by decide) (by decide) _ p chain29.2.1
    have t := step 5343803 (by norm_num) (by decide) (by decide) _ s chain29.2.2.1
    exact square 3 (by decide) (by decide) (by decide) _ t forbiddenSquares.2.2

/-- The 2-adic valuation of e = n.factorization 11 is at most 18 (with 14 and 15 excluded
by the step itself). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    128 ∣ n.factorization 11 → n.factorization 11 % 32768 ≠ 16384 →
    n.factorization 11 % 65536 ≠ 32768 → n.factorization 11 % 524288 ≠ 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) →
    padicValNat 2 n ≤ A

/-- The 2-adic valuation of e is at least 20 and neither 28 nor 29. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    1048576 ∣ n.factorization 11 →
    n.factorization 11 % 536870912 ≠ 268435456 →
    n.factorization 11 % 1073741824 ≠ 536870912 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hs he8 he14 he15 ha h20 h28 h3 h5 h7 h13 hr
  by_cases h19 : n.factorization 11 % 524288 = 0
  · have hex := exclusions hn hs
    have h20d : 1048576 ∣ n.factorization 11 := by
      by_contra hne
      rcases dvd_mod_two_mul (by decide) (Nat.dvd_of_mod_eq_zero h19) with hc | hc
      · exact hne (Nat.dvd_of_mod_eq_zero hc)
      · exact hex.1 hc
    exact (hA2 n hn hs h20d hex.2.1 hex.2.2 ha h20 h28 h3 h5 h7 h13 hr).trans
      (le_max_right A1 A2)
  · exact (hA1 n hn hs he8 he14 he15 h19 ha h20 h28 h3 h5 h7 h13 hr).trans
      (le_max_left A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1_H2_R2
