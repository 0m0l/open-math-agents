import OMAReductions.R_Erdos677_erdos_677_R5
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds

-- Credit: @mikkolaaks0
-- Source: https://www.erdosproblems.com/677
-- Related split: https://github.com/Ethan-prog-netizen/erdos-677-tier1-v3/blob/main/core/Erdos677/LinearShift.lean
-- Uses lcmInterval_pos and prime_pow_dvd_lcmInterval_iff from the parent reduction by @Ethan-prog-netizen.

/-!
For a coincidence, the common lcm divides the lcm of a block of length
2k-1 centred at the displacement. Kummer's carry formula puts the binomial
coefficient of each endpoint into that common lcm. A dyadic estimate
for lcm(1,...,N) then bounds m+k by 4^(C+1) k whenever m-n ≤ Ck.
No lower threshold on k is needed. The split uses C = 4.
-/

namespace OMA.R_Erdos677_erdos_677_R5_H4_R2

open Finset
open OMA.R_Erdos677_erdos_677_R5 (lcmInterval_pos prime_pow_dvd_lcmInterval_iff)

/-- A carry at the s-th place gives a multiple of p^s in the block. -/
lemma binomial_dvd_block (m k : ℕ) :
    (m + k).choose k ∣ lcmInterval m k := by
  apply (Nat.factorization_prime_le_iff_dvd
    (Nat.choose_pos (show k ≤ m + k by omega)).ne' (lcmInterval_pos m k).ne').mp
  intro p hp
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  refine (card_le_card (t := Icc 1 ((lcmInterval m k).factorization p)) ?_).trans (by simp)
  intro s hs
  obtain ⟨hs, hc⟩ := mem_filter.mp hs
  refine mem_Icc.mpr ⟨(mem_Ico.mp hs).1,
    (hp.pow_dvd_iff_le_factorization (lcmInterval_pos m k).ne').mp ?_⟩
  have hm := Nat.mod_lt m (pow_pos hp.pos s)
  have := Nat.mod_le k (p ^ s)
  apply (prime_pow_dvd_lcmInterval_iff hp).mpr
  refine Or.inr ⟨p ^ s - m % p ^ s, mem_Ioc.mpr ⟨by omega, by omega⟩, m / p ^ s + 1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  have := Nat.mod_add_div m (p ^ s)
  omega

/-- Every prime power in the common lcm divides a positive difference.
The parameter block can be any interval containing all those differences. -/
lemma common_dvd_differences {m n k a b : ℕ} (hmn : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (ha : a ≤ m - n - k) (hb : m - n + k - 1 ≤ a + b) :
    lcmInterval m k ∣ lcmInterval a b := by
  apply (Nat.factorization_prime_le_iff_dvd (lcmInterval_pos m k).ne'
    (lcmInterval_pos a b).ne').mp
  intro p hp
  let s := (lcmInterval m k).factorization p
  have hd : p ^ s ∣ lcmInterval m k :=
    (hp.pow_dvd_iff_le_factorization (lcmInterval_pos m k).ne').mpr le_rfl
  apply (hp.pow_dvd_iff_le_factorization (lcmInterval_pos a b).ne').mp
  change p ^ s ∣ lcmInterval a b
  rcases (prime_pow_dvd_lcmInterval_iff hp).mp hd with hz | ⟨i, hi, hi'⟩
  · rw [hz, pow_zero]; exact one_dvd _
  rw [he] at hd
  rcases (prime_pow_dvd_lcmInterval_iff hp).mp hd with hz | ⟨j, hj, hj'⟩
  · rw [hz, pow_zero]; exact one_dvd _
  simp only [mem_Ioc] at hi hj
  exact (Nat.dvd_sub hi' hj').trans
    (Finset.dvd_lcm (f := id) (mem_Ioc.mpr ⟨by omega, by omega⟩))

lemma short_power {a q : ℕ} (hq : 0 < q) (h : q ≤ a) : q ∣ lcmInterval 0 a := by
  exact Finset.dvd_lcm (f := id) (mem_Ioc.mpr ⟨hq, by simpa using h⟩)

/-- In passing from b to b+a ≤ 2b, an exponent can increase by only
one, and any such increase forces a carry in the addition b+a. -/
lemma dyadic {a b : ℕ} (ha : a ≤ b) :
    lcmInterval 0 (b + a) ∣ lcmInterval 0 b * (b + a).choose a := by
  have hc := Nat.choose_pos (show a ≤ b + a by omega)
  have ht := Nat.mul_pos (lcmInterval_pos 0 b) hc
  apply (Nat.factorization_prime_le_iff_dvd (lcmInterval_pos 0 (b + a)).ne' ht.ne').mp
  intro p hp
  let s := (lcmInterval 0 (b + a)).factorization p
  have hd : p ^ s ∣ lcmInterval 0 (b + a) :=
    (hp.pow_dvd_iff_le_factorization (lcmInterval_pos 0 (b + a)).ne').mpr le_rfl
  apply (hp.pow_dvd_iff_le_factorization ht.ne').mp
  change p ^ s ∣ _
  rcases (prime_pow_dvd_lcmInterval_iff hp).mp hd with hz | ⟨i, hi, hi'⟩
  · rw [hz, pow_zero]; exact one_dvd _
  rw [zero_add] at hi'
  have hu := (Nat.le_of_dvd (mem_Ioc.mp hi).1 hi').trans (mem_Ioc.mp hi).2
  by_cases hb : p ^ s ≤ b
  · exact dvd_mul_of_dvd_left (short_power (pow_pos hp.pos s) hb) _
  have hs : 1 ≤ s := by
    by_contra! h
    rw [show s = 0 by omega, pow_zero] at hu hb
    omega
  have hpow : p ^ (s - 1) * p = p ^ s := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  have hsmall : p ^ (s - 1) ≤ b := by
    have := Nat.mul_le_mul_left (p ^ (s - 1)) hp.two_le
    omega
  have hlarge : p ∣ (b + a).choose a := by
    suffices p ^ 1 ∣ (b + a).choose a by simpa using this
    apply (hp.pow_dvd_iff_le_factorization hc.ne').mpr
    rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    apply Finset.card_pos.mpr
    refine ⟨s, mem_filter.mpr ⟨mem_Ico.mpr ⟨hs, Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le hp.one_lt hu)⟩, ?_⟩⟩
    rw [Nat.mod_eq_of_lt (by omega : a < p ^ s), Nat.mod_eq_of_lt (by omega : b < p ^ s)]
    omega
  rw [← hpow]
  exact mul_dvd_mul (short_power (pow_pos hp.pos _) hsmall) hlarge

lemma block_bound (n : ℕ) : lcmInterval 0 n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> decide
    let a := n / 2
    let b := n - a
    have hx : b + a = n := by unfold b a; omega
    have hl : a ≤ b := by unfold b a; omega
    have hb : b < n := by unfold b a; omega
    have hu : n.choose a ≤ 4 ^ a := by
      rcases (show n = 2 * a ∨ n = 2 * a + 1 by unfold a; omega) with he | ho
      · apply (Nat.choose_le_two_pow n a).trans
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← he]
      · rw [ho]
        exact Nat.choose_middle_le_pow a
    have hd := dyadic hl
    rw [hx] at hd
    exact (Nat.le_of_dvd (Nat.mul_pos (lcmInterval_pos 0 b)
      (Nat.choose_pos (show a ≤ n by omega))) hd).trans
      ((Nat.mul_le_mul (ih b hb) hu).trans (by rw [← pow_add, hx]))

lemma binomial_lower (m k : ℕ) : (m + k) ^ k ≤ (m + k).choose k * k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < k ^ k := by cases k <;> simp
    apply Nat.le_of_mul_le_mul_right _ hp
    let n := m + k
    change (n + 1) ^ (k + 1) * k ^ k ≤ (n + 1).choose (k + 1) * (k + 1) ^ (k + 1) * k ^ k
    calc
      _ = (n + 1) * ((n + 1) * k) ^ k := by rw [mul_pow]; ring
      _ ≤ (n + 1) * (n * (k + 1)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold n; nlinarith) _)
      _ = (n + 1) * (n ^ k * (k + 1) ^ k) := by rw [mul_pow]
      _ ≤ (n + 1) * (n.choose k * k ^ k * (k + 1) ^ k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
      _ = (n + 1) * n.choose k * (k + 1) ^ k * k ^ k := by ring
      _ = _ := by rw [Nat.add_one_mul_choose_eq]; ring

/-- A linear endpoint bound valid from k = 1 for every fixed relative shift. -/
lemma endpoint_bound {m n k C : ℕ} (hk : 0 < k) (hmn : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) (hc : m ≤ n + C * k) :
    m + k < 4 ^ (C + 1) * k := by
  have hd : (m + k).choose k ∣ lcmInterval 0 (m - n + k - 1) :=
    (binomial_dvd_block m k).trans (common_dvd_differences hmn he (by omega) (by omega))
  have hl := (Nat.le_of_dvd (lcmInterval_pos _ _) hd).trans (block_bound _)
  have hext : 4 ^ (m - n + k - 1) < (4 ^ (C + 1)) ^ k := by
    rw [← pow_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  by_contra! h
  have hx := Nat.pow_le_pow_left h k
  rw [mul_pow] at hx
  exact (not_lt_of_ge (hx.trans (binomial_lower m k)))
    (Nat.mul_lt_mul_of_pos_right (hl.trans_lt hext) (pow_pos hk k))

/-- The remaining bounded-shift search has two linearly bounded endpoints.
The common lcm must divide the lcm of the centred difference block. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 0 < k → n + k ≤ m → 5 * k < m → 5 * k < 4 * n → m + k < 3 * (n + k) →
    ¬ lcmInterval 0 (k - 1) ∣ (m - n) → m ≤ n + 4 * k → m + k < 1024 * k →
    lcmInterval m k ∣ lcmInterval (m - n - k) (2 * k - 1) →
    lcmInterval m k ≠ lcmInterval n k

/-- At larger displacements the difference block has fixed length 2k-1,
and is separated from zero by more than 3k. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 0 < k → n + 4 * k < m → 5 * k < m → 5 * k < 4 * n → m + k < 3 * (n + k) →
    ¬ lcmInterval 0 (k - 1) ∣ (m - n) →
    lcmInterval m k ∣ lcmInterval (m - n - k) (2 * k - 1) →
    lcmInterval m k ≠ lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R5.H4 := by
  intro small large m n k hk hn hm hn' hr hcrt he
  have hd : lcmInterval m k ∣ lcmInterval (m - n - k) (2 * k - 1) :=
    common_dvd_differences hn he le_rfl (by omega)
  rcases le_or_gt m (n + 4 * k) with h | h
  · exact small m n k hk hn hm hn' hr hcrt h (endpoint_bound hk hn he h) hd he
  · exact large m n k hk h hm hn' hr hcrt hd he

end OMA.R_Erdos677_erdos_677_R5_H4_R2
