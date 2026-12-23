import OMAStatements.S_mo_251029
import Mathlib

-- Problem: mo-251029
-- Upstream: https://mathoverflow.net/questions/251029
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_251029
open OMA.S_mo_251029

lemma sums (n : ℕ) (f : ℕ → ℕ) : natSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [natSum, ih, Finset.sum_range_succ]

lemma coeff (p d : ℕ) (hp : 2 ≤ p) :
    steenrodU p d = ((p - 1) *
      (if d = 2 then 1 else if d = p + 1 then 2 else if d = 2*p then 1 else 0)) % p := by
  unfold steenrodU polyScaleMod polyMulMod
  rw [sums, Nat.mul_mod_mod]
  have ht (i : ℕ) : steenrodT p i =
      (if i = 1 then 1 else 0) + (if i = p then 1 else 0) := by
    unfold steenrodT
    rw [Nat.mod_eq_of_lt (show 1 < p by omega)]
    split_ifs <;> omega
  simp only [ht, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_range]
  congr 2
  split_ifs <;> omega

lemma powers (q : RatPair) (m : ℕ) :
    (ratPow q m).num = q.num ^ m ∧ ((ratPow q m).den : ℤ) = (q.den : ℤ) ^ m := by
  induction m with
  | zero => simp [ratPow]
  | succ m ih => simp [ratPow, ratMul, ih.1, ih.2, pow_succ]

lemma cancel (a b : RatPair) (h : a.num * b.num = (a.den : ℤ) * b.den)
    (m : ℕ) (c : RatPair) :
    ratEq (ratMul (ratPow a m) (ratMul (ratPow b m) c)) c := by
  simp only [ratEq, ratMul, Nat.cast_mul, (powers a m).1, (powers b m).1,
    (powers a m).2, (powers b m).2]
  rw [← mul_assoc, ← mul_pow, h, mul_pow]
  ring

end OMA.Aux_mo_251029

open OMA.S_mo_251029 OMA.Aux_mo_251029

theorem OMA.solution : type_of% @OMA.S_mo_251029.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp ho
    have h := hp.1
    have h1 := Nat.mod_eq_of_lt (show p - 1 < p by omega)
    have h2 : (p - 1) * 2 % p = p - 2 := by
      rw [show (p - 1) * 2 = p - 2 + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [coeff p _ h]
      simp [h1]
    · rw [coeff p _ h, if_neg (by omega), if_pos rfl, h2]
    · rw [coeff p _ h, if_neg (by omega), if_pos rfl, h2]
      omega
    · rw [coeff p _ h, if_neg (by omega), if_neg (by omega), if_pos rfl, mul_one, h1]
    · intro d ha hb hc
      simp [coeff p d h, ha, hb, hc]
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro d ha hb
      rw [coeff 2 d (by decide)]
      split_ifs <;> omega
    · intro k
      rw [Int.sub_emod, Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one k with h | h <;> norm_num [h]
  · intro k hk
    obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (k.natAbs + 3)
    obtain ⟨M, x, y, hi, he⟩ := hk p (Nat.prime_def.mp prime)
      (prime.eq_two_or_odd.resolve_left (by omega))
    have hz := (hi _ _ he).1
    unfold intModNat at hz
    have pos : 0 < (p : ℤ) := by omega
    have lo := Int.emod_nonneg k pos.ne'
    have lt := Int.emod_lt_of_pos k pos
    rw [Nat.mod_eq_of_lt (by omega)] at hz
    have hd : p ∣ k.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero (by omega))
    have zero : k = 0 := by
      by_contra hn
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
      omega
    exact ⟨zero, fun m hm => by rw [zero, zero_pow (by omega : m ≠ 0)]⟩
  · intro q hq
    let r : RatPair := ⟨q.num.sign * q.den, q.num.natAbs, Int.natAbs_pos.mpr hq⟩
    have h : q.num * r.num = (q.den : ℤ) * r.den := by
      change q.num * (q.num.sign * q.den) = (q.den : ℤ) * q.num.natAbs
      rw [← mul_assoc, Int.mul_sign_self, mul_comm]
    exact ⟨r, fun m c => ⟨cancel r q (by rw [mul_comm, h, mul_comm]) m c, cancel q r h m c⟩⟩
