import OMAStatements.S_oeis_a316111
import Mathlib

-- Problem: OEIS A316111, conjecture of Ordowski: each term k = a(n) (the smallest k > 1 with
-- gcd(k, n^k - n) = 1, for n > 1) is a term of A121707 (k^3 | Sum_{j=1..k-1} j^k), and k is an
-- anti-Carmichael number (p - 1 does not divide k - 1 for every prime p that divides k).
-- Statement: statements/oeis-a316111.lean (declaration OMA.S_oeis_a316111.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. Let k > 1 and b > 1 with gcd(k, b^k - b) = 1 (the minimality of k is not necessary).
-- The number b^k - b = b (b^(k-1) - 1) is even, thus k is odd, k >= 3, gcd(k, b) = 1 and
-- gcd(k, b^(k-1) - 1) = 1.
-- Step 1. Let S = Sum_{x in Z/kZ} x^(k-1). The map x -> b x is a permutation of Z/kZ, thus
-- S = b^(k-1) S. The element b^(k-1) - 1 is a unit of Z/kZ, thus S = 0.
-- Step 2. For an odd k and an integer j, the binomial theorem gives
-- (k - j)^k + j^k == k^2 j^(k-1) (mod k^3), because k divides C(k, 2).
-- Step 3. Let T = Sum_{j=1..k-1} j^k. The map j -> k - j gives
-- 2 T == k^2 Sum_{j=1..k-1} j^(k-1) == 0 (mod k^3). The number k is odd, thus k^3 divides T.
-- Anti-Carmichael. If a prime p divides k and p - 1 divides k - 1, then b^k == b (mod p) by
-- Fermat, thus p divides gcd(k, b^k - b) = 1, which is not possible.

namespace OMA.A316111

open Finset

lemma sum_Icc_eq_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f k = ∑ j ∈ range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma zmod_sum (n m b : ℕ) [NeZero n] (hb : 0 < b) (h2 : Nat.Coprime b n)
    (hc : Nat.Coprime (b ^ m - 1) n) : ∑ x : ZMod n, x ^ m = 0 := by
  have h := Equiv.sum_comp (Units.mulLeft (ZMod.unitOfCoprime b h2)) (fun x => x ^ m)
  simp only [Units.mulLeft_apply, ZMod.coe_unitOfCoprime, mul_pow, ← mul_sum] at h
  apply (Units.mul_right_eq_zero (ZMod.unitOfCoprime _ hc)).1
  rw [ZMod.coe_unitOfCoprime, Nat.cast_sub (Nat.one_le_pow _ _ hb)]
  push_cast
  linear_combination h

lemma range_sum_zmod (n : ℕ) [NeZero n] (f : ZMod n → ZMod n) :
    ∑ k ∈ range n, f (k : ZMod n) = ∑ x : ZMod n, f x := by
  symm
  apply Finset.sum_bij (fun x _ => x.val)
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · intro x _ y _ h; exact ZMod.val_injective n h
  · intro k hk; exact ⟨(k : ZMod n), mem_univ _, ZMod.val_natCast_of_lt (mem_range.1 hk)⟩
  · intro x _; rw [ZMod.natCast_zmod_val]

lemma term (n : ℕ) (hodd : Odd n) (hn : 3 ≤ n) (k : ℤ) :
    (n : ℤ) ^ 3 ∣ ((n : ℤ) - k) ^ n + k ^ n - (n : ℤ) ^ 2 * k ^ (n - 1) := by
  obtain ⟨t, ht⟩ := hodd
  have hch : (n.choose 2 : ℤ) = n * t := by
    have h : n.choose 2 = n * t := by
      rw [Nat.choose_two_right, ht]
      have : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by
        rw [Nat.add_sub_cancel]; ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    exact_mod_cast h
  have h := add_pow (n : ℤ) (-k) n
  have hsplit : ∑ j ∈ range (n + 1), (n : ℤ) ^ j * (-k) ^ (n - j) * (n.choose j : ℤ)
      = (∑ i ∈ range (n - 2),
          (n : ℤ) ^ (i + 3) * (-k) ^ (n - (i + 3)) * (n.choose (i + 3) : ℤ))
        + (n : ℤ) ^ 2 * (-k) ^ (n - 2) * (n.choose 2 : ℤ) + (n : ℤ) * (-k) ^ (n - 1) * n
        + (-k) ^ n := by
    have e : n + 1 = (n - 2) + 1 + 1 + 1 := by omega
    rw [e, sum_range_succ', sum_range_succ', sum_range_succ']
    simp
  rw [hsplit] at h
  have hR : (n : ℤ) ^ 3 ∣ ∑ i ∈ range (n - 2),
      (n : ℤ) ^ (i + 3) * (-k) ^ (n - (i + 3)) * (n.choose (i + 3) : ℤ) :=
    dvd_sum (fun i _ => Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _) _)
  obtain ⟨c, hc⟩ := hR
  have e1 : (-k) ^ n = -k ^ n := Odd.neg_pow ⟨t, ht⟩ k
  have e2 : (-k) ^ (n - 1) = k ^ (n - 1) := Even.neg_pow ⟨t, by omega⟩ k
  have e3 : (n : ℤ) - k = n + -k := by ring
  rw [e3, h, hc, hch, e1, e2]
  exact ⟨c + (-k) ^ (n - 2) * t, by ring⟩

lemma anti (n k p : ℕ) (hk : 1 < k) (hg : Nat.gcd k (n ^ k - n) = 1)
    (hp : p.Prime) (hpk : p ∣ k) : ¬ (p - 1 ∣ k - 1) := by
  rintro ⟨j, hj⟩
  have hfp : Fact p.Prime := ⟨hp⟩
  have hle : n ≤ n ^ k := Nat.le_self_pow (by omega) n
  have hpow : (n : ZMod p) ^ k = n := by
    by_cases h0 : (n : ZMod p) = 0
    · rw [h0, zero_pow (by omega)]
    · have e : k = (p - 1) * j + 1 := by omega
      rw [e, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one h0, one_pow, one_mul]
  have hd : p ∣ n ^ k - n := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle]
    push_cast; rw [hpow]; ring
  have := Nat.dvd_gcd hpk hd
  rw [hg] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

lemma cube_dvd (m b : ℕ) (hm : 0 < m) (hb : 1 < b) (ho : Odd (m + 1))
    (hg : Nat.Coprime (m + 1) (b ^ (m + 1) - b)) :
    (m + 1) ^ 3 ∣ ∑ j ∈ Icc 1 m, j ^ (m + 1) := by
  have e : b ^ (m + 1) - b = b * (b ^ m - 1) := by rw [pow_succ', Nat.mul_sub, mul_one]
  rw [e] at hg
  obtain ⟨hbc, hc⟩ := Nat.coprime_mul_iff_right.mp hg
  let S := ∑ j ∈ range m, ((j : ℤ) + 1) ^ m
  have hs : ((m + 1 : ℕ) : ℤ) ∣ S := by
    have h := zmod_sum (m + 1) m b (by omega) hbc.symm hc.symm
    rw [← range_sum_zmod _ (fun x => x ^ m), sum_range_succ'] at h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa [S, zero_pow hm.ne'] using h
  rw [sum_Icc_eq_range]
  let T := ∑ j ∈ range m, (j + 1) ^ (m + 1)
  have hreflect : ∑ j ∈ range m, ((m + 1 : ℕ) - ((j : ℤ) + 1)) ^ (m + 1) = (T : ℤ) := by
    dsimp [T]
    rw [← sum_range_reflect (fun j => (j + 1) ^ (m + 1)) m]
    push_cast
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    congr 1
    omega
  have hterms := dvd_sum (s := range m) (fun j _ =>
    term (m + 1) ho (by obtain ⟨t, ht⟩ := ho; omega) ((j : ℤ) + 1))
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hreflect] at hterms
  change _ ∣ (T : ℤ) + _ - _ * S at hterms
  have ht : (T : ℤ) = ∑ j ∈ range m, ((j : ℤ) + 1) ^ (m + 1) := by simp [T]
  rw [← ht] at hterms
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, ht⟩ := hterms
  apply ((Nat.coprime_two_right.mpr ho).pow_left 3).dvd_of_dvd_mul_left
  change (m + 1) ^ 3 ∣ 2 * T
  apply Int.natCast_dvd_natCast.mp
  push_cast at *
  exact ⟨t + s, by rw [hs] at ht; linear_combination ht⟩

end OMA.A316111

open OMA.A316111 in
theorem OMA.solution : type_of% @OMA.S_oeis_a316111.main := by
  intro b k hb h
  obtain ⟨hk, hg⟩ := h.1
  have ha := fun p => anti b k p hk hg
  have ho : Odd k := by
    by_contra he
    exact ha 2 Nat.prime_two (Nat.not_odd_iff_even.mp he).two_dvd (one_dvd _)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact ⟨⟨hk, cube_dvd m b (by omega) hb ho hg⟩, ha⟩
