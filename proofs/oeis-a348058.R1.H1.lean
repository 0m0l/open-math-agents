import OMAReductions.R_oeis_a348058_R1
import Mathlib

/-!
Step oeis-a348058.R1.H1: for every `k ≥ 1`,
`A235137 k + ∑ p ∈ k.primeFactors, k / p ≡ 0 [MOD k]`, where `A235137 k = ∑_{j=1}^{k} j ^ φ(k)`.

Proof. It suffices that `p ^ e ∣` the sum for every prime power `p ^ e ∣ k` with `e ≥ 1`.
Work modulo `p ^ e`.
* If `p ∤ j` then `j ^ φ(k) ≡ 1`: by Euler `j ^ φ(p ^ e) ≡ 1`, and `φ(p ^ e) ∣ φ(k)`.
* If `p ∣ j` then `j ^ φ(k) ≡ 0`: `p ^ φ(k) ∣ j ^ φ(k)` and `e ≤ φ(p ^ e) ≤ φ(k)`.
So `A235137 k ≡ #{j ≤ k : p ∤ j} = k - k / p`.
* For a prime `q ∣ k` other than `p`, `p ^ e ∣ k / q` (as `p ^ e ∣ q * (k / q)` and `p ^ e` is
  coprime to `q`). So `∑ q, k / q ≡ k / p`.
The total is `≡ k - k / p + k / p = k ≡ 0`.
-/

namespace OMA.A348058R1H1Proof

open Finset

/-- `e ≤ φ (p ^ e)` for a prime `p`. -/
theorem le_totient_prime_pow (p e : ℕ) (hp : p.Prime) : e ≤ Nat.totient (p ^ e) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp]
  have h1 : f + 1 ≤ 2 ^ f := Nat.lt_two_pow_self
  have h2 : 2 ^ f ≤ p ^ f := Nat.pow_le_pow_left hp.two_le f
  have h3 : 1 ≤ p - 1 := by have := hp.two_le; omega
  calc f + 1 ≤ p ^ f := h1.trans h2
    _ = p ^ f * 1 := (mul_one _).symm
    _ ≤ p ^ f * (p - 1) := Nat.mul_le_mul_left _ h3

/-- The multiples of `p` in `[1, k]` number `k / p`, so the others number `k - k / p`. -/
theorem card_not_dvd (k p : ℕ) :
    #{j ∈ Icc 1 k | ¬ p ∣ j} + k / p = k := by
  have h1 := card_filter_add_card_filter_not (s := Icc 1 k) (fun j => p ∣ j)
  have h2 : #{j ∈ Icc 1 k | p ∣ j} = k / p := by
    have h := Nat.Ioc_filter_dvd_card_eq_div k p
    have hs : Ioc 0 k = Icc 1 k := by
      ext x
      simp only [mem_Ioc, mem_Icc]
      omega
    rwa [hs] at h
  rw [Nat.card_Icc] at h1
  omega

/-- The sum is divisible by each prime power dividing `k`. -/
theorem key (k p e : ℕ) (hp : p.Prime) (hpe : p ^ e ∣ k) (hk : 1 ≤ k) :
    p ^ e ∣ OMA.S_oeis_a348058.A235137 k + ∑ q ∈ k.primeFactors, k / q := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have hpk : p ∣ k := (dvd_pow_self p he.ne').trans hpe
  have hpmem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, by omega⟩
  have hφ : e ≤ Nat.totient k :=
    (le_totient_prime_pow p e hp).trans
      (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hpe))
  have hterm : ∀ j ∈ Icc 1 k,
      ((j ^ Nat.totient k : ℕ) : ZMod (p ^ e)) = if ¬ p ∣ j then 1 else 0 := by
    intro j _
    by_cases hj : p ∣ j
    · rw [if_neg (not_not.mpr hj), ZMod.natCast_eq_zero_iff]
      exact (pow_dvd_pow p hφ).trans (pow_dvd_pow_of_dvd hj _)
    · rw [if_pos hj, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      have hcop : Nat.Coprime j (p ^ e) :=
        Nat.Coprime.pow_right e (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hj))
      obtain ⟨m, hm⟩ := Nat.totient_dvd_of_dvd hpe
      have h1 : j ^ Nat.totient (p ^ e) ≡ 1 [MOD p ^ e] := Nat.ModEq.pow_totient hcop
      rw [hm, pow_mul]
      simpa using h1.pow m
  have hsum2 : ∑ q ∈ k.primeFactors, ((k / q : ℕ) : ZMod (p ^ e)) = ((k / p : ℕ) : ZMod (p ^ e)) := by
    rw [Finset.sum_eq_single_of_mem p hpmem]
    intro q hq hqp
    rw [ZMod.natCast_eq_zero_iff]
    have hq' := Nat.mem_primeFactors.mp hq
    have hcop : Nat.Coprime (p ^ e) q :=
      Nat.Coprime.pow_left e ((Nat.coprime_primes hp hq'.1).mpr (Ne.symm hqp))
    have hdiv : p ^ e ∣ q * (k / q) := by
      rw [Nat.mul_div_cancel' hq'.2.1]
      exact hpe
    exact hcop.dvd_of_dvd_mul_left hdiv
  rw [← ZMod.natCast_eq_zero_iff]
  unfold OMA.S_oeis_a348058.A235137
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_boole, hsum2]
  have hc := card_not_dvd k p
  have hk0 : ((k : ℕ) : ZMod (p ^ e)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpe
  rw [← Nat.cast_add, hc, hk0]

end OMA.A348058R1H1Proof

theorem OMA.solution : OMA.R_oeis_a348058_R1.H1 := by
  intro k hk
  rw [Nat.modEq_zero_iff_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  exact OMA.A348058R1H1Proof.key k p e hp hpe hk
