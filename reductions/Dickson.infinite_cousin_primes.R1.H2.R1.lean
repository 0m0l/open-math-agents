import OMAReductions.R_Dickson_infinite_cousin_primes_R1

/-!
# A cube-root sieve and two parity moments for cousin primes

Retain indices for which each form has least prime factor strictly larger
than its own cube root. On this set each form is prime or a product of
two primes, with squares allowed. Thus the sign given by the parity of
the factor count detects primality exactly.

The two moment bounds below allow positive bias in the sum of the signs
and negative bias in their product. Together they force at least one
sixteenth of the surviving indices to give prime pairs.
-/

namespace OMA.R_Dickson_infinite_cousin_primes_R1_H2_R1

open Finset ArithmeticFunction

/-- The simultaneous sieve has survivors in arbitrarily late blocks. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ X : ℕ, L ≤ X ∧
    ((Ioc X (2 * X)).filter fun k =>
      6*k+1 < (6*k+1).minFac ^ 3 ∧ 6*k+5 < (6*k+5).minFac ^ 3).Nonempty

/-- Upper bound on the sum of the two marginal parity moments. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
    let S := (Ioc X (2 * X)).filter fun k =>
      6*k+1 < (6*k+1).minFac ^ 3 ∧ 6*k+5 < (6*k+5).minFac ^ 3
    let s := fun n : ℕ => (-1 : ℤ) ^ cardFactors n
    2 * (∑ k ∈ S, (s (6*k+1) + s (6*k+5))) ≤ (S.card : ℤ)

/-- One-sided lower bound on the joint parity moment. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
    let S := (Ioc X (2 * X)).filter fun k =>
      6*k+1 < (6*k+1).minFac ^ 3 ∧ 6*k+5 < (6*k+5).minFac ^ 3
    let s := fun n : ℕ => (-1 : ℤ) ^ cardFactors n
    (-(S.card : ℤ) ≤ 4 * (∑ k ∈ S, s (6*k+1) * s (6*k+5)))

lemma parity_indicator {n : ℕ} (hn : 2 ≤ n) (hr : n < n.minFac ^ 3) :
    1 - (-1 : ℤ) ^ cardFactors n = if n.Prime then 2 else 0 := by
  by_cases hp : n.Prime
  · rw [if_pos hp, cardFactors_apply_prime hp]
    norm_num
  rw [if_neg hp]
  obtain ⟨q, hq⟩ := Nat.minFac_dvd n
  have hp' := Nat.minFac_prime (n := n) (by omega)
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hq
    omega
  have hq1 : q ≠ 1 := by
    intro he
    rw [he, mul_one] at hq
    exact hp (Nat.prime_def_minFac.mpr ⟨hn, hq.symm⟩)
  have hprime : q.Prime := by
    by_contra hc
    have hd : q ∣ n := ⟨n.minFac, hq.trans (Nat.mul_comm _ _)⟩
    have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le
      (dvd_trans (Nat.minFac_dvd q) hd)
    apply (not_le.mpr hr)
    calc
      n.minFac ^ 3 = n.minFac * n.minFac ^ 2 := by ring
      _ ≤ n.minFac * q := Nat.mul_le_mul_left _ <|
        (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) hc)
      _ = n := hq.symm
  rw [hq, cardFactors_mul hp'.ne_zero hq0, cardFactors_apply_prime hp',
    cardFactors_apply_prime hprime]
  norm_num

theorem main : H1 → H2 → H3 → OMA.R_Dickson_infinite_cousin_primes_R1.H2 := by
  rintro hs ⟨A, ha⟩ ⟨B, hb⟩ N
  obtain ⟨X, hx, hne⟩ := hs (max N (max A B))
  let S := (Ioc X (2 * X)).filter fun k =>
    6*k+1 < (6*k+1).minFac ^ 3 ∧ 6*k+5 < (6*k+5).minFac ^ 3
  let s := fun n : ℕ => (-1 : ℤ) ^ cardFactors n
  let P := fun k : ℕ => (6*k+1).Prime ∧ (6*k+5).Prime
  classical
  have hm : 2 * (∑ k ∈ S, (s (6*k+1) + s (6*k+5))) ≤ (S.card : ℤ) :=
    ha X (by omega)
  have hc : -(S.card : ℤ) ≤ 4 * (∑ k ∈ S, s (6*k+1) * s (6*k+5)) :=
    hb X (by omega)
  have heq : (∑ k ∈ S, (1 - (s (6*k+1) + s (6*k+5)) + s (6*k+1) * s (6*k+5))) =
      ∑ k ∈ S, if P k then (4 : ℤ) else 0 := by
    refine sum_congr rfl ?_
    intro k hk
    obtain ⟨hi, h₁, h₅⟩ := mem_filter.mp hk
    have hkx := (mem_Ioc.mp hi).1
    rw [show (1 - (s (6*k+1) + s (6*k+5)) + s (6*k+1) * s (6*k+5)) =
        (1 - s (6*k+1)) * (1 - s (6*k+5)) by ring]
    unfold s P
    rw [parity_indicator (by omega) h₁, parity_indicator (by omega) h₅]
    split_ifs <;> grind
  rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    ← sum_filter, sum_const, nsmul_eq_mul] at heq
  have hcount : (S.card : ℤ) ≤ 16 * ((S.filter P).card : ℤ) := by linarith
  have hpos : 0 < S.card := card_pos.mpr hne
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < (S.filter P).card by omega)
  obtain ⟨hkS, hkP⟩ := mem_filter.mp hk
  have hkx := (mem_Ioc.mp (mem_filter.mp hkS).1).1
  exact ⟨k, by omega, by omega, hkP⟩

end OMA.R_Dickson_infinite_cousin_primes_R1_H2_R1
