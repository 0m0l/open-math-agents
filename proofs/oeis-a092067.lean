import OMAStatements.S_oeis_a092067
import Mathlib

/-!
Credit: @ivillar
Proof: the set is nonempty (m = 2 for odd n; m = n + 1 for even n, since n + 1 is odd and
n + 1 divides n^(n+1) + 1). Let m be its least element and suppose m is not prime; let p be
the least prime factor of m, so p < m and gcd(m, p - 1) = 1. If p = 2 then n is odd and 2
divides n^2 + 1, contradicting minimality. Otherwise, in ZMod p, x = n satisfies x^m = -1,
so x ≠ 0, x^(2m) = 1 and x^(p-1) = 1, hence x^gcd(2m, p-1) = 1 with gcd(2m, p-1) = gcd(2, p-1),
so x^2 = 1 and x = 1 or x = -1. The case x = 1 forces 1 = -1, i.e. p = 2; in the case x = -1,
x^p + 1 = 0, so p divides n^p + 1 with 1 < p < m, contradicting minimality.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a092067.main := by
  intro n hn
  show Nat.Prime (sInf {m : ℕ | 1 < m ∧ m ∣ n ^ m + 1})
  have hne : ({m : ℕ | 1 < m ∧ m ∣ n ^ m + 1} : Set ℕ).Nonempty := by
    rcases Nat.even_or_odd n with he | ho
    · exact ⟨n + 1, by omega, by simpa using Odd.nat_add_dvd_pow_add_pow n 1 he.add_one⟩
    · exact ⟨2, by norm_num, ho.pow.add_one.two_dvd⟩
  obtain ⟨hm1, hmd⟩ := Nat.sInf_mem hne
  have hmin := fun k (hk : k < sInf {m : ℕ | 1 < m ∧ m ∣ n ^ m + 1}) => Nat.notMem_of_lt_sInf hk
  generalize sInf {m : ℕ | 1 < m ∧ m ∣ n ^ m + 1} = m at hm1 hmd hmin ⊢
  by_contra hnp
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hpm := (Nat.not_prime_iff_minFac_lt (by omega)).mp hnp
  have hpn := (Nat.minFac_dvd m).trans hmd
  generalize hpd : m.minFac = p at hp hpm hpn
  by_cases h2 : p = 2
  · rw [h2, ← even_iff_two_dvd, Nat.even_add_one, Nat.even_pow] at hpn
    exact hmin 2 (by omega)
      ⟨by norm_num, (Nat.not_even_iff_odd.mp fun h => hpn ⟨h, by omega⟩).pow.add_one.two_dvd⟩
  have := Fact.mk hp
  have hx : (n : ZMod p) ^ m + 1 = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hpn
  have hx0 : (n : ZMod p) ≠ 0 := fun h0 => by simp [h0, zero_pow (by omega : m ≠ 0)] at hx
  have hcop : Nat.Coprime m (p - 1) := by
    apply Nat.coprime_of_dvd
    intro q hq hqm hqp
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hqp
    have := hpd ▸ Nat.minFac_le_of_dvd hq.two_le hqm
    have := hq.two_le
    omega
  have hG : (n : ZMod p) ^ Nat.gcd (m * 2) (p - 1) = 1 := pow_gcd_eq_one.mpr
    ⟨by rw [pow_mul, show (n : ZMod p) ^ m = -1 by linear_combination hx]; norm_num,
      ZMod.pow_card_sub_one_eq_one hx0⟩
  rw [Nat.Coprime.gcd_mul_left_cancel 2 hcop] at hG
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_left 2 (p - 1)
  rcases mul_self_eq_one_iff.mp (by rw [← pow_two, hc, pow_mul, hG, one_pow] :
    (n : ZMod p) * n = 1) with h1 | h1
  · rw [h1, one_pow] at hx
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by push_cast; linear_combination hx)))
  · exact hmin p hpm ⟨hp.one_lt, (ZMod.natCast_eq_zero_iff _ p).mp (by
      push_cast; rw [h1, Odd.neg_one_pow (hp.odd_of_ne_two h2)]; ring)⟩
