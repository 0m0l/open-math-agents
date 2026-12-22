import OMAStatements.S_oeis_a394382

-- The two counterexamples to Chai Wah Wu's conjectures use the same
-- pair of primes, discovered in PR #32098. We certify their primality
-- by bounding the least prime divisor using a single prime order.
namespace OMA.S_oeis_a394382

private theorem fastPow {M : Type*} [Monoid M] (a : M) (k : ℕ) :
    npowBinRec k a = a ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

-- Each prime divisor p of n sees an element of order q, so p = 1 mod q.
-- It suffices to test divisors of the shape q*k+1 up to the square root.
private theorem certify (n q v : ℕ) (hq : q.Prime)
    (h : 1 < n ∧ v.Coprime n ∧ npowBinRec q ((v : ZMod n) + 1) = 1 ∧
      ∀ k ∈ Finset.Icc 1 (n.sqrt/q), ¬ (q*k+1) ∣ n) : n.Prime := by
  obtain ⟨hn, cop, pow, skip⟩ := h
  by_contra hc
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd n
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hv : (v : ZMod p) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime _ _).2 (cop.coprime_dvd_right hd)).ne_zero
  rw [fastPow] at pow
  have he : ((v : ZMod p) + 1)^q = 1 := by
    simpa only [map_pow, map_add, map_one, map_natCast] using
      congrArg (ZMod.castHom hd (ZMod p)) pow
  have nz : (v : ZMod p) + 1 ≠ 0 := by
    intro hz
    simp [hz, hq.ne_zero] at he
  have ord : orderOf ((v : ZMod p) + 1) = q :=
    orderOf_eq_prime he (by simpa using hv)
  have dvd := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at dvd
  obtain ⟨k, hk⟩ := dvd
  have hs : p ≤ n.sqrt := Nat.le_sqrt'.2 (Nat.minFac_sq_le_self (by omega) hc)
  have hp2 := hp.two_le
  have hkpos : 0 < k := by
    cases k with
    | zero => simp at hk; omega
    | succ => omega
  have hkle : k ≤ n.sqrt / q := (Nat.le_div_iff_mul_le hq.pos).2 (by
    rw [Nat.mul_comm, ← hk]; omega)
  have e : q * k + 1 = p := by omega
  exact skip k (Finset.mem_Icc.2 ⟨hkpos, hkle⟩) (e.symm ▸ hd)

private abbrev p : ℕ := 301101000010109901101
private abbrev q : ℕ := 101099011010000101103

private theorem primeP : p.Prime := by
  apply certify _ 39013332643609 39364644455869422872
  · apply certify _ 61683889 29979333010816
    · apply certify _ 10799 400175
      · norm_num
      · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem primeQ : q.Prime := by
  apply certify _ 8820248497 66375626594369231841
  · apply certify _ 183755177 3206674391
    · apply certify _ 1087 35704555
      · norm_num
      · decide +kernel
    · decide +kernel
  · decide +kernel

private def decimal : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => if n = 0 then [] else n%10 :: decimal k (n/10)

private theorem digits (k n : ℕ) (h : n < 10^k) : Nat.digits 10 n = decimal k n := by
  induction k generalizing n with
  | zero => simp at h; simp [h, decimal]
  | succ k ih =>
    by_cases hn : n = 0
    · simp [hn, decimal]
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn), decimal, if_neg hn, ih]
      exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)

private theorem term : IsTerm p := by
  refine ⟨primeP, q, primeQ, ?_, by decide, ?_⟩
  · rw [reverseDecimal, digits 42 (p^2) (by decide)]; decide
  · rw [reverseDecimal, digits 21 p (by decide)]; decide

private theorem failures : ¬ outerDigitsOne p ∧ ¬ allowedDigits p := by
  unfold outerDigitsOne allowedDigits
  rw [digits 21 p (by decide)]
  decide

end OMA.S_oeis_a394382

open OMA.S_oeis_a394382 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394382.main) :=
  fun h => failures.1 (h.1 p term)
