import OMAStatements.S_oeis_a056606
import Mathlib.NumberTheory.Chebyshev

/-! Bill McEachen's conjecture on the odd values of A056606.
First proof #34969, shortened in #130989. The common divisibility argument below
uses the identity (n+1) choose(n,k) = (k+1) choose(n+1,k+1). -/

open OMA.S_oeis_a056606 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a056606.main := by
  intro n hodd
  let L := (range (n + 1)).lcm (n.choose ·)
  have upper : L ∣ Nat.lcmUpto n :=
    lcm_dvd fun k hk => Chebyshev.choose_dvd_lcmUpto (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have hL : L ≠ 0 := fun h => Nat.lcmUpto_ne_zero n (zero_dvd_iff.mp (h ▸ upper))
  have missing : ¬ 2 ∣ L := fun h => hodd.not_two_dvd_nat
    (dvd_prod_of_mem id (Nat.prime_two.mem_primeFactors h hL))
  have divides (d : ℕ) (hd : 0 < d) (hle : d ≤ n + 1) : d ∣ (n + 1) * L := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    apply dvd_trans _ (Nat.mul_dvd_mul_left (n + 1)
      (dvd_lcm (f := n.choose) (mem_range.mpr (by omega : k < n + 1))))
    rw [Nat.add_one_mul_choose_eq]
    exact dvd_mul_left _ _
  let e := Nat.log 2 (n + 1)
  have power : n + 1 = 2 ^ e := by
    apply Nat.eq_of_dvd_of_lt_two_mul (by omega)
    · exact ((Nat.prime_two.coprime_iff_not_dvd.mpr missing).pow_left e).dvd_of_dvd_mul_right
        (divides _ (by positivity) (Nat.pow_log_le_self 2 (by omega)))
    · simpa [e, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
  refine ⟨n, ?_⟩
  change (∏ p ∈ L.primeFactors, p) = _
  congr 1
  ext p
  simp only [mem_filter, mem_range]
  constructor
  · intro hp
    have hm := Nat.primeFactors_mono upper (Nat.lcmUpto_ne_zero n) hp
    rw [Nat.primeFactors_lcmUpto, Nat.mem_primesLE] at hm
    have hne : p ≠ 2 := fun he => missing (he ▸ Nat.dvd_of_mem_primeFactors hp)
    exact ⟨by omega, hm.2, by have := hm.2.two_le; omega⟩
  · rintro ⟨hlt, hp, hgt⟩
    apply hp.mem_primeFactors _ hL
    apply (hp.dvd_mul.mp (divides p hp.pos (by omega))).resolve_left
    rw [power]
    exact fun h => (Nat.not_le_of_lt hgt) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))
