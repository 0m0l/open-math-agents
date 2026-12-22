import OMAReductions.R_oeis_a353008_R1
import Mathlib

-- Reduction oeis-a353008.R1.H1.R1 of step oeis-a353008.R1.H1
-- Credit: @josephabickel

/-!
# Finite witnesses for A353008 up to n = 32, residual large prime cofactors

The assigned step asks for a positive k with tau(k^2 + 1) = 2n for every 1 ≤ n ≤ 32.
The OEIS witnesses are used, and each k^2 + 1 is identified with its prime
factorization. The number of divisors is then read off the exponents. This closes
every n whose cofactor is at most eight digits. This closes every n whose factorization uses only small primes (at most four
digits). The residual prime indices n ∈ {11, 13, 17, 19, 23, 29, 31} still need
primality certificates for cofactors of eight to twenty-three digits, of the
shape 5^(n-1) * q, and the residual composite indices n ∈ {20, 21, 22, 25, 26, 28}
have larger mixed factorizations.
-/

namespace OMA.R_oeis_a353008_R1_H1_R1

open OMA.S_oeis_a353008 OMA.R_oeis_a353008_R1

lemma card_divisors_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors]
  have h : (1 : ℕ) ∉ ({p} : Finset ℕ) := by simp; exact hp.ne_one.symm
  rw [Finset.card_insert_of_notMem h, Finset.card_singleton]

lemma card_divisors_prime_pow {p e : ℕ} (hp : p.Prime) :
    (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

lemma coprime_pow_prime {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (p ^ e) q := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · exact (Nat.coprime_pow_left_iff he p q).2 ((Nat.coprime_primes hp hq).2 hne)

lemma coprime_prime_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime p q :=
  (Nat.coprime_primes hp hq).2 hne

/-- Residual prime indices, whose witnesses have a large prime cofactor. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({11, 13, 17, 19, 23, 29, 31} : Finset ℕ) → ∃ k : ℕ, IsWitness n k

/-- Residual composite indices with larger mixed factorizations. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∈ ({20, 21, 22, 25, 26, 28} : Finset ℕ) → ∃ k : ℕ, IsWitness n k


set_option maxRecDepth 20000 in
lemma witness_1 : IsWitness 1 1 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (1 : ℕ) ^ 2 + 1 = 2 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  rw [card_divisors_prime hp2]

set_option maxRecDepth 20000 in
lemma witness_2 : IsWitness 2 3 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (3 : ℕ) ^ 2 + 1 = 2 * 5 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hc1 : Nat.Coprime (2) (5) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime hp5]

set_option maxRecDepth 20000 in
lemma witness_3 : IsWitness 3 7 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (7 : ℕ) ^ 2 + 1 = 2 * 5 ^ 2 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hc1 : Nat.Coprime (2) (5 ^ 2) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime_pow hp5]

set_option maxRecDepth 20000 in
lemma witness_4 : IsWitness 4 13 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (13 : ℕ) ^ 2 + 1 = 2 * 5 * 17 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp17 : Nat.Prime 17 := by decide +kernel
  have hc2 : Nat.Coprime (2 * 5) (17) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (2) (5) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime hp5]
  rw [card_divisors_prime hp17]

set_option maxRecDepth 20000 in
lemma witness_5 : IsWitness 5 182 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (182 : ℕ) ^ 2 + 1 = 5 ^ 4 * 53 := by norm_num
  rw [hfac]
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp53 : Nat.Prime 53 := by decide +kernel
  have hc1 : Nat.Coprime (5 ^ 4) (53) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime hp53]

set_option maxRecDepth 20000 in
lemma witness_6 : IsWitness 6 43 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (43 : ℕ) ^ 2 + 1 = 2 * 5 ^ 2 * 37 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp37 : Nat.Prime 37 := by decide +kernel
  have hc2 : Nat.Coprime (2 * 5 ^ 2) (37) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (2) (5 ^ 2) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime hp37]

set_option maxRecDepth 20000 in
lemma witness_7 : IsWitness 7 1068 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (1068 : ℕ) ^ 2 + 1 = 5 ^ 6 * 73 := by norm_num
  rw [hfac]
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp73 : Nat.Prime 73 := by decide +kernel
  have hc1 : Nat.Coprime (5 ^ 6) (73) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime hp73]

set_option maxRecDepth 20000 in
lemma witness_8 : IsWitness 8 47 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (47 : ℕ) ^ 2 + 1 = 2 * 5 * 13 * 17 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp13 : Nat.Prime 13 := by decide +kernel
  have hp17 : Nat.Prime 17 := by decide +kernel
  have hc3 : Nat.Coprime (2 * 5 * 13) (17) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc3.card_divisors_mul]
  have hc2 : Nat.Coprime (2 * 5) (13) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (2) (5) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime hp5]
  rw [card_divisors_prime hp13]
  rw [card_divisors_prime hp17]

set_option maxRecDepth 20000 in
lemma witness_9 : IsWitness 9 268 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (268 : ℕ) ^ 2 + 1 = 5 ^ 2 * 13 ^ 2 * 17 := by norm_num
  rw [hfac]
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp13 : Nat.Prime 13 := by decide +kernel
  have hp17 : Nat.Prime 17 := by decide +kernel
  have hc2 : Nat.Coprime (5 ^ 2 * 13 ^ 2) (17) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (5 ^ 2) (13 ^ 2) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime_pow hp13]
  rw [card_divisors_prime hp17]

set_option maxRecDepth 20000 in
lemma witness_10 : IsWitness 10 443 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (443 : ℕ) ^ 2 + 1 = 2 * 5 ^ 4 * 157 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp157 : Nat.Prime 157 := by decide +kernel
  have hc2 : Nat.Coprime (2 * 5 ^ 4) (157) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (2) (5 ^ 4) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime hp157]

set_option maxRecDepth 20000 in
lemma witness_12 : IsWitness 12 157 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (157 : ℕ) ^ 2 + 1 = 2 * 5 ^ 2 * 17 * 29 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp17 : Nat.Prime 17 := by decide +kernel
  have hp29 : Nat.Prime 29 := by decide +kernel
  have hc3 : Nat.Coprime (2 * 5 ^ 2 * 17) (29) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc3.card_divisors_mul]
  have hc2 : Nat.Coprime (2 * 5 ^ 2) (17) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (2) (5 ^ 2) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime hp17]
  rw [card_divisors_prime hp29]

set_option maxRecDepth 20000 in
lemma witness_14 : IsWitness 14 14557 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (14557 : ℕ) ^ 2 + 1 = 2 * 5 ^ 6 * 6781 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp6781 : Nat.Prime 6781 := by set_option maxRecDepth 20000 in decide +kernel
  have hc2 : Nat.Coprime (2 * 5 ^ 6) (6781) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (2) (5 ^ 6) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime hp6781]

set_option maxRecDepth 20000 in
lemma witness_15 : IsWitness 15 16432 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (16432 : ℕ) ^ 2 + 1 = 5 ^ 4 * 41 ^ 2 * 257 := by norm_num
  rw [hfac]
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp41 : Nat.Prime 41 := by decide +kernel
  have hp257 : Nat.Prime 257 := by decide +kernel
  have hc2 : Nat.Coprime (5 ^ 4 * 41 ^ 2) (257) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (5 ^ 4) (41 ^ 2) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime_pow hp41]
  rw [card_divisors_prime hp257]

set_option maxRecDepth 20000 in
lemma witness_16 : IsWitness 16 307 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (307 : ℕ) ^ 2 + 1 = 2 * 5 ^ 3 * 13 * 29 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp13 : Nat.Prime 13 := by decide +kernel
  have hp29 : Nat.Prime 29 := by decide +kernel
  have hc3 : Nat.Coprime (2 * 5 ^ 3 * 13) (29) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc3.card_divisors_mul]
  have hc2 : Nat.Coprime (2 * 5 ^ 3) (13) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (2) (5 ^ 3) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime hp13]
  rw [card_divisors_prime hp29]

set_option maxRecDepth 20000 in
lemma witness_18 : IsWitness 18 1407 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (1407 : ℕ) ^ 2 + 1 = 2 * 5 ^ 2 * 17 ^ 2 * 137 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp17 : Nat.Prime 17 := by decide +kernel
  have hp137 : Nat.Prime 137 := by decide +kernel
  have hc3 : Nat.Coprime (2 * 5 ^ 2 * 17 ^ 2) (137) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc3.card_divisors_mul]
  have hc2 : Nat.Coprime (2 * 5 ^ 2) (17 ^ 2) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (2) (5 ^ 2) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime_pow hp17]
  rw [card_divisors_prime hp137]

set_option maxRecDepth 20000 in
lemma witness_24 : IsWitness 24 993 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (993 : ℕ) ^ 2 + 1 = 2 * 5 ^ 2 * 13 * 37 * 41 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp13 : Nat.Prime 13 := by decide +kernel
  have hp37 : Nat.Prime 37 := by decide +kernel
  have hp41 : Nat.Prime 41 := by decide +kernel
  have hc4 : Nat.Coprime (2 * 5 ^ 2 * 13 * 37) (41) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc4.card_divisors_mul]
  have hc3 : Nat.Coprime (2 * 5 ^ 2 * 13) (37) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc3.card_divisors_mul]
  have hc2 : Nat.Coprime (2 * 5 ^ 2) (13) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (2) (5 ^ 2) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime hp13]
  rw [card_divisors_prime hp37]
  rw [card_divisors_prime hp41]

set_option maxRecDepth 20000 in
lemma witness_27 : IsWitness 27 51982 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (51982 : ℕ) ^ 2 + 1 = 5 ^ 2 * 13 ^ 2 * 17 ^ 2 * 2213 := by norm_num
  rw [hfac]
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp13 : Nat.Prime 13 := by decide +kernel
  have hp17 : Nat.Prime 17 := by decide +kernel
  have hp2213 : Nat.Prime 2213 := by set_option maxRecDepth 20000 in decide +kernel
  have hc3 : Nat.Coprime (5 ^ 2 * 13 ^ 2 * 17 ^ 2) (2213) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc3.card_divisors_mul]
  have hc2 : Nat.Coprime (5 ^ 2 * 13 ^ 2) (17 ^ 2) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (5 ^ 2) (13 ^ 2) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime_pow hp13]
  rw [card_divisors_prime_pow hp17]
  rw [card_divisors_prime hp2213]

set_option maxRecDepth 20000 in
lemma witness_30 : IsWitness 30 2943 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (2943 : ℕ) ^ 2 + 1 = 2 * 5 ^ 4 * 13 ^ 2 * 41 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp13 : Nat.Prime 13 := by decide +kernel
  have hp41 : Nat.Prime 41 := by decide +kernel
  have hc3 : Nat.Coprime (2 * 5 ^ 4 * 13 ^ 2) (41) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc3.card_divisors_mul]
  have hc2 : Nat.Coprime (2 * 5 ^ 4) (13 ^ 2) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (2) (5 ^ 4) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime_pow hp5]
  rw [card_divisors_prime_pow hp13]
  rw [card_divisors_prime hp41]

set_option maxRecDepth 20000 in
lemma witness_32 : IsWitness 32 2163 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : (2163 : ℕ) ^ 2 + 1 = 2 * 5 * 13 * 17 * 29 * 73 := by norm_num
  rw [hfac]
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hp13 : Nat.Prime 13 := by decide +kernel
  have hp17 : Nat.Prime 17 := by decide +kernel
  have hp29 : Nat.Prime 29 := by decide +kernel
  have hp73 : Nat.Prime 73 := by decide +kernel
  have hc5 : Nat.Coprime (2 * 5 * 13 * 17 * 29) (73) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc5.card_divisors_mul]
  have hc4 : Nat.Coprime (2 * 5 * 13 * 17) (29) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc4.card_divisors_mul]
  have hc3 : Nat.Coprime (2 * 5 * 13) (17) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc3.card_divisors_mul]
  have hc2 : Nat.Coprime (2 * 5) (13) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc2.card_divisors_mul]
  have hc1 : Nat.Coprime (2) (5) := by set_option maxRecDepth 20000 in decide +kernel
  rw [hc1.card_divisors_mul]
  rw [card_divisors_prime hp2]
  rw [card_divisors_prime hp5]
  rw [card_divisors_prime hp13]
  rw [card_divisors_prime hp17]
  rw [card_divisors_prime hp29]
  rw [card_divisors_prime hp73]



theorem main : H1 → H2 → OMA.R_oeis_a353008_R1.H1 := by
  intro h1 h2 n hn hn32
  interval_cases n
  · exact ⟨1, witness_1⟩
  · exact ⟨3, witness_2⟩
  · exact ⟨7, witness_3⟩
  · exact ⟨13, witness_4⟩
  · exact ⟨182, witness_5⟩
  · exact ⟨43, witness_6⟩
  · exact ⟨1068, witness_7⟩
  · exact ⟨47, witness_8⟩
  · exact ⟨268, witness_9⟩
  · exact ⟨443, witness_10⟩
  · exact h1 11 (by decide +kernel)
  · exact ⟨157, witness_12⟩
  · exact h1 13 (by decide +kernel)
  · exact ⟨14557, witness_14⟩
  · exact ⟨16432, witness_15⟩
  · exact ⟨307, witness_16⟩
  · exact h1 17 (by decide +kernel)
  · exact ⟨1407, witness_18⟩
  · exact h1 19 (by decide +kernel)
  · exact h2 20 (by decide +kernel)
  · exact h2 21 (by decide +kernel)
  · exact h2 22 (by decide +kernel)
  · exact h1 23 (by decide +kernel)
  · exact ⟨993, witness_24⟩
  · exact h2 25 (by decide +kernel)
  · exact h2 26 (by decide +kernel)
  · exact ⟨51982, witness_27⟩
  · exact h2 28 (by decide +kernel)
  · exact h1 29 (by decide +kernel)
  · exact ⟨2943, witness_30⟩
  · exact h1 31 (by decide +kernel)
  · exact ⟨2163, witness_32⟩

end OMA.R_oeis_a353008_R1_H1_R1
