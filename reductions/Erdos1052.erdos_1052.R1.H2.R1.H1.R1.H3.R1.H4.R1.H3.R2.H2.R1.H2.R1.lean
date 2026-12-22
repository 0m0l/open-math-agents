import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1
import Mathlib

/-!
# Repeated Fermat factors in the no-3/no-5 branch

When the exponent of 2 has binary valuation k, each prime divisor of
the Fermat number 2^(2^k)+1 divides n. The listed divisors cannot occur
to exponent one because of the simple-prime residue restrictions. This
extends the existing ledger through k=13 and adds witnesses at five
higher indices. Each witness is checked by modular exponentiation.
-/

-- Credit: @cfopuser
-- Uses: #42231, #42414
-- F8 factor: Brent and Pollard, https://maths-people.anu.edu.au/brent/F8.html

open scoped BigOperators

open scoped BigOperators

namespace OMA.Lease36FermatAdapter

private theorem shift_layer {z e d : ℕ} (h : e % (2 * d) = d) : z ^ d + 1 ∣ z ^ e + 1 := by
  have he := Nat.div_add_mod e (2 * d)
  rw [h] at he
  obtain ⟨j, hj⟩ : ∃ j, 2 * d * j + d = e := ⟨_, he⟩
  have hform : e = d * (2 * j + 1) := by rw [← hj]; ring
  rw [hform, pow_mul]
  simpa using (show Odd (2 * j + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow (z ^ d) 1

theorem repeated_seed_witness {n a k p : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hprod : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2 * n)
    (ha : n.factorization 2 = a) (ha0 : 1 ≤ a)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hsimple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 = 1 ∧ q % 5 ≠ 4)
    (hp : p.Prime) (hp2 : p ≠ 2) (hbad : p % 3 ≠ 1 ∨ p % 5 = 4)
    (hseed : p ∣ (2 : ℕ) ^ (2 ^ k) + 1) (hphase : a % (2 ^ (k + 1)) = 2 ^ k) :
    p ∈ S := by
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr (by simpa only [ha] using ha0), hn⟩
  have hlayer : (2 : ℕ) ^ (2 ^ k) + 1 ∣ 2 ^ a + 1 := by
    apply shift_layer
    simpa only [pow_succ, mul_comm] using hphase
  have hpd : p ∣ 2 * n := by
    rw [← hprod]
    exact (hseed.trans hlayer).trans (by
      simpa only [ha, add_comm] using
        (Finset.dvd_prod_of_mem (fun z : ℕ => 1 + z ^ n.factorization z) htwo))
  have hpn := (hp.dvd_mul.mp hpd).resolve_left (fun h => hp2
    ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have hep : n.factorization p ≠ 1 := by
    intro he
    obtain ⟨h3, h5⟩ := hsimple p hmem hp2 he
    exact hbad.elim (fun h => h h3) (fun h => h5 h)
  have hpos := hp.factorization_pos_of_dvd hn hpn
  exact (hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩

end OMA.Lease36FermatAdapter

namespace OMA.Lease36Fermat

-- Lucas certificate interface and F7 factor chain adapted from @asher-lanzone (#42231).
theorem prime_of_lucas_factors {p : ℕ} (g : ZMod p) (L : List (ℕ × ℕ))
    (fac : p - 1 = (L.map (fun f => f.1 ^ f.2)).prod)
    (unit : g ^ (p - 1) = 1)
    (factors : ∀ f ∈ L, Nat.Prime f.1 ∧ g ^ ((p - 1) / f.1) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p g unit
  intro q hq hd
  rw [fac] at hd
  obtain ⟨_, hm, hd⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hprime, hpow⟩ := factors f hf
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hd)]

private theorem fermat78_prime1896229 : Nat.Prime 1896229 := by
  apply prime_of_lucas_factors (2 : ZMod 1896229) [(2, 2), (3, 2), (52673, 1)]
    (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> exact ⟨by norm_num, by reduce_mod_char; decide⟩

private theorem fermat78_prime18533742247 : Nat.Prime 18533742247 := by
  apply prime_of_lucas_factors (6 : ZMod 18533742247) [(2, 1), (3, 3), (181, 1), (1896229, 1)]
    (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact fermat78_prime1896229 | norm_num, by reduce_mod_char; decide⟩

private theorem fermat78_prime116503103764643 : Nat.Prime 116503103764643 := by
  apply prime_of_lucas_factors (2 : ZMod 116503103764643) [(2, 1), (7, 1), (449, 1), (18533742247, 1)]
    (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact fermat78_prime18533742247 | norm_num, by reduce_mod_char; decide⟩

private theorem fermat78_prime59649589127497217 : Nat.Prime 59649589127497217 := by
  apply prime_of_lucas_factors (3 : ZMod 59649589127497217) [(2, 9), (116503103764643, 1)]
    (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact fermat78_prime116503103764643 | norm_num, by reduce_mod_char; decide⟩

private theorem fermat78_prime3853149761 : Nat.Prime 3853149761 := by
  apply prime_of_lucas_factors (6 : ZMod 3853149761) [(2, 6), (5, 1), (719, 1), (16747, 1)]
    (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by reduce_mod_char; decide⟩

private theorem fermat78_prime1238926361552897 : Nat.Prime 1238926361552897 := by
  apply prime_of_lucas_factors (3 : ZMod 1238926361552897) [(2, 11), (157, 1), (3853149761, 1)]
    (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact fermat78_prime3853149761 | norm_num, by reduce_mod_char; decide⟩

theorem fermat7_certificate : Nat.Prime 59649589127497217 ∧
    59649589127497217 % 3 = 2 ∧ 59649589127497217 % 5 = 2 ∧
    59649589127497217 ∣ (2 : ℕ) ^ 128 + 1 :=
  ⟨fermat78_prime59649589127497217, by decide, by decide, by decide +kernel⟩

theorem fermat8_certificate : Nat.Prime 1238926361552897 ∧
    1238926361552897 % 3 = 2 ∧ 1238926361552897 % 5 = 2 ∧
    1238926361552897 ∣ (2 : ℕ) ^ 256 + 1 :=
  ⟨fermat78_prime1238926361552897, by decide, by decide, by decide +kernel⟩

end OMA.Lease36Fermat

namespace OMA.Lease36FermatWitnesses

private theorem fold_mod_pow (p b : ℕ) (bits : List Bool) (k r : ℕ)
    (hr : b ^ k % p = r) :
    b ^ (bits.foldl (fun a bit => a * 2 + if bit then 1 else 0) k) % p =
      bits.foldl (fun a bit => (a ^ 2 * (if bit then b else 1)) % p) r := by
  induction bits generalizing k r with
  | nil => exact hr
  | cons bit bits ih =>
    simp only [List.foldl_cons]
    apply ih
    have hmod : b ^ k ≡ r [MOD p] := by
      show b ^ k % p = r % p
      rw [← hr, Nat.mod_mod]
    rw [pow_add, pow_mul]
    exact (hmod.pow 2).mul (by cases bit <;> simp [Nat.ModEq])

private theorem mod_pow_certificate {p b k r : ℕ} (bits : List Bool)
    (hn : bits.foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 = k)
    (hr : bits.foldl (fun a bit => (a ^ 2 * (if bit then b else 1)) % p) (1 % p) = r) :
    b ^ k % p = r := by
  have h := fold_mod_pow p b bits 0 (1 % p) (by rw [pow_zero])
  rwa [hn, hr] at h

private theorem prime_of_modular_lucas {p g : ℕ} (hg : g ^ (p - 1) % p = 1 % p)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → g ^ ((p - 1) / q) % p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · have h := (ZMod.natCast_eq_natCast_iff' (g ^ (p - 1)) 1 p).mpr hg
    push_cast at h
    exact h
  · intro q hq hqp h
    apply hd q hq hqp
    apply (ZMod.natCast_eq_natCast_iff' (g ^ ((p - 1) / q)) 1 p).mp
    push_cast
    exact h

private theorem layer_dvd {p t : ℕ} (hp : 1 < p)
    (h : (2 : ℕ) ^ (2 ^ t) % p = p - 1) : p ∣ (2 : ℕ) ^ (2 ^ t) + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h, Nat.mod_eq_of_lt hp,
    show p - 1 + 1 = p by omega, Nat.mod_self]

private theorem prime2424833 : Nat.Prime 2424833 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (2424833 : ℕ) - 1 = 2 ^ 16 * (37) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((2424833 - 1) / 2) % 2424833 = 2424832 :=
        mod_pow_certificate [true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((2424833 - 1) / 37) % 2424833 = 2139377 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified9_2424833 : Nat.Prime 2424833 ∧ 2424833 ≠ 2 ∧
    (2424833 % 3 ≠ 1 ∨ 2424833 % 5 = 4) ∧ 2424833 ∣ (2 : ℕ) ^ (2 ^ 9) + 1 := by
  refine ⟨prime2424833, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem prime45592577 : Nat.Prime 45592577 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, true, false, true, true, false, true, true, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (45592577 : ℕ) - 1 = 2 ^ 12 * (11131) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((45592577 - 1) / 2) % 45592577 = 45592576 :=
        mod_pow_certificate [true, false, true, false, true, true, false, true, true, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 11131 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((45592577 - 1) / 11131) % 45592577 = 6181419 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified10_45592577 : Nat.Prime 45592577 ∧ 45592577 ≠ 2 ∧
    (45592577 % 3 ≠ 1 ∨ 45592577 % 5 = 4) ∧ 45592577 ∣ (2 : ℕ) ^ (2 ^ 10) + 1 := by
  refine ⟨prime45592577, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem prime6487031809 : Nat.Prime 6487031809 := by
  apply prime_of_modular_lucas (g := 7)
  · exact
      mod_pow_certificate [true, true, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (6487031809 : ℕ) - 1 = 2 ^ 14 * (3 ^ 2 * (29 * (37 * (41)))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (7 : ℕ) ^ ((6487031809 - 1) / 2) % 6487031809 = 6487031808 :=
        mod_pow_certificate [true, true, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (7 : ℕ) ^ ((6487031809 - 1) / 3) % 6487031809 = 370700344 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (7 : ℕ) ^ ((6487031809 - 1) / 29) % 6487031809 = 1706837087 :=
        mod_pow_certificate [true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (7 : ℕ) ^ ((6487031809 - 1) / 37) % 6487031809 = 2803872759 :=
        mod_pow_certificate [true, false, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (7 : ℕ) ^ ((6487031809 - 1) / 41) % 6487031809 = 2843121849 :=
        mod_pow_certificate [true, false, false, true, false, true, true, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified10_6487031809 : Nat.Prime 6487031809 ∧ 6487031809 ≠ 2 ∧
    (6487031809 % 3 ≠ 1 ∨ 6487031809 % 5 = 4) ∧ 6487031809 ∣ (2 : ℕ) ^ (2 ^ 10) + 1 := by
  refine ⟨prime6487031809, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem prime974849 : Nat.Prime 974849 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, true, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (974849 : ℕ) - 1 = 2 ^ 13 * (7 * (17)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((974849 - 1) / 2) % 974849 = 974848 :=
        mod_pow_certificate [true, true, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((974849 - 1) / 7) % 974849 = 487579 :=
        mod_pow_certificate [true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((974849 - 1) / 17) % 974849 = 190050 :=
        mod_pow_certificate [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified11_974849 : Nat.Prime 974849 ∧ 974849 ≠ 2 ∧
    (974849 % 3 ≠ 1 ∨ 974849 % 5 = 4) ∧ 974849 ∣ (2 : ℕ) ^ (2 ^ 11) + 1 := by
  refine ⟨prime974849, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem prime114689 : Nat.Prime 114689 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (114689 : ℕ) - 1 = 2 ^ 14 * (7) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((114689 - 1) / 2) % 114689 = 114688 :=
        mod_pow_certificate [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((114689 - 1) / 7) % 114689 = 72185 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified12_114689 : Nat.Prime 114689 ∧ 114689 ≠ 2 ∧
    (114689 % 3 ≠ 1 ∨ 114689 % 5 = 4) ∧ 114689 ∣ (2 : ℕ) ^ (2 ^ 12) + 1 := by
  refine ⟨prime114689, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem prime26017793 : Nat.Prime 26017793 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (26017793 : ℕ) - 1 = 2 ^ 16 * (397) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((26017793 - 1) / 2) % 26017793 = 26017792 :=
        mod_pow_certificate [true, true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 397 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((26017793 - 1) / 397) % 26017793 = 6782830 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified12_26017793 : Nat.Prime 26017793 ∧ 26017793 ≠ 2 ∧
    (26017793 % 3 ≠ 1 ∨ 26017793 % 5 = 4) ∧ 26017793 ∣ (2 : ℕ) ^ (2 ^ 12) + 1 := by
  refine ⟨prime26017793, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem prime63766529 : Nat.Prime 63766529 := by
  apply prime_of_modular_lucas (g := 13)
  · exact
      mod_pow_certificate [true, true, true, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (63766529 : ℕ) - 1 = 2 ^ 16 * (7 * (139)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (13 : ℕ) ^ ((63766529 - 1) / 2) % 63766529 = 63766528 :=
        mod_pow_certificate [true, true, true, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (13 : ℕ) ^ ((63766529 - 1) / 7) % 63766529 = 59264981 :=
        mod_pow_certificate [true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 139 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (13 : ℕ) ^ ((63766529 - 1) / 139) % 63766529 = 36823255 :=
        mod_pow_certificate [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified12_63766529 : Nat.Prime 63766529 ∧ 63766529 ≠ 2 ∧
    (63766529 % 3 ≠ 1 ∨ 63766529 % 5 = 4) ∧ 63766529 ∣ (2 : ℕ) ^ (2 ^ 12) + 1 := by
  refine ⟨prime63766529, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem prime2710954639361 : Nat.Prime 2710954639361 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, false, true, true, true, false, true, true, true, false, false, true, true, false, false, false, true, false, true, true, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (2710954639361 : ℕ) - 1 = 2 ^ 16 * (5 * (11 * (752107))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((2710954639361 - 1) / 2) % 2710954639361 = 2710954639360 :=
        mod_pow_certificate [true, false, false, true, true, true, false, true, true, true, false, false, true, true, false, false, false, true, false, true, true, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((2710954639361 - 1) / 5) % 2710954639361 = 578004030706 :=
        mod_pow_certificate [true, true, true, true, true, true, false, false, false, true, true, true, true, false, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((2710954639361 - 1) / 11) % 2710954639361 = 1306675758872 :=
        mod_pow_certificate [true, true, true, false, false, true, false, true, true, false, false, false, false, true, true, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 752107 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((2710954639361 - 1) / 752107) % 2710954639361 = 213065350207 :=
        mod_pow_certificate [true, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified13_2710954639361 : Nat.Prime 2710954639361 ∧ 2710954639361 ≠ 2 ∧
    (2710954639361 % 3 ≠ 1 ∨ 2710954639361 % 5 = 4) ∧ 2710954639361 ∣ (2 : ℕ) ^ (2 ^ 13) + 1 := by
  refine ⟨prime2710954639361, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem prime1214251009 : Nat.Prime 1214251009 := by
  apply prime_of_modular_lucas (g := 7)
  · exact
      mod_pow_certificate [true, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (1214251009 : ℕ) - 1 = 2 ^ 21 * (3 * (193)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (7 : ℕ) ^ ((1214251009 - 1) / 2) % 1214251009 = 1214251008 :=
        mod_pow_certificate [true, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (7 : ℕ) ^ ((1214251009 - 1) / 3) % 1214251009 = 1178454085 :=
        mod_pow_certificate [true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 193 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (7 : ℕ) ^ ((1214251009 - 1) / 193) % 1214251009 = 566651089 :=
        mod_pow_certificate [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified15_1214251009 : Nat.Prime 1214251009 ∧ 1214251009 ≠ 2 ∧
    (1214251009 % 3 ≠ 1 ∨ 1214251009 % 5 = 4) ∧ 1214251009 ∣ (2 : ℕ) ^ (2 ^ 15) + 1 := by
  refine ⟨prime1214251009, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem prime13631489 : Nat.Prime 13631489 := by
  apply prime_of_modular_lucas (g := 15)
  · exact
      mod_pow_certificate [true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (13631489 : ℕ) - 1 = 2 ^ 20 * (13) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (15 : ℕ) ^ ((13631489 - 1) / 2) % 13631489 = 13631488 :=
        mod_pow_certificate [true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (15 : ℕ) ^ ((13631489 - 1) / 13) % 13631489 = 5216385 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified18_13631489 : Nat.Prime 13631489 ∧ 13631489 ≠ 2 ∧
    (13631489 % 3 ≠ 1 ∨ 13631489 % 5 = 4) ∧ 13631489 ∣ (2 : ℕ) ^ (2 ^ 18) + 1 := by
  refine ⟨prime13631489, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem prime70525124609 : Nat.Prime 70525124609 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, false, false, false, false, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (70525124609 : ℕ) - 1 = 2 ^ 21 * (33629) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((70525124609 - 1) / 2) % 70525124609 = 70525124608 :=
        mod_pow_certificate [true, false, false, false, false, false, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 33629 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((70525124609 - 1) / 33629) % 70525124609 = 41758406289 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified19_70525124609 : Nat.Prime 70525124609 ∧ 70525124609 ≠ 2 ∧
    (70525124609 % 3 ≠ 1 ∨ 70525124609 % 5 = 4) ∧ 70525124609 ∣ (2 : ℕ) ^ (2 ^ 19) + 1 := by
  refine ⟨prime70525124609, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem prime167772161 : Nat.Prime 167772161 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (167772161 : ℕ) - 1 = 2 ^ 25 * (5) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((167772161 - 1) / 2) % 167772161 = 167772160 :=
        mod_pow_certificate [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((167772161 - 1) / 5) % 167772161 = 124765 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified23_167772161 : Nat.Prime 167772161 ∧ 167772161 ≠ 2 ∧
    (167772161 % 3 ≠ 1 ∨ 167772161 % 5 = 4) ∧ 167772161 ∣ (2 : ℕ) ^ (2 ^ 23) + 1 := by
  refine ⟨prime167772161, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem prime25991531462657 : Nat.Prime 25991531462657 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, true, true, true, true, false, true, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (25991531462657 : ℕ) - 1 = 2 ^ 29 * (48413) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((25991531462657 - 1) / 2) % 25991531462657 = 25991531462656 :=
        mod_pow_certificate [true, false, true, true, true, true, false, true, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 48413 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((25991531462657 - 1) / 48413) % 25991531462657 = 23187224625299 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem certified25_25991531462657 : Nat.Prime 25991531462657 ∧ 25991531462657 ≠ 2 ∧
    (25991531462657 % 3 ≠ 1 ∨ 25991531462657 % 5 = 4) ∧ 25991531462657 ∣ (2 : ℕ) ^ (2 ^ 25) + 1 := by
  refine ⟨prime25991531462657, by decide, by decide, layer_dvd (by decide) ?_⟩
  exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

end OMA.Lease36FermatWitnesses

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → let a := padicValNat 2 n; ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p
  ^ 2 ∣ n) → 2 ≤ S.card → ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
  2101 / 2097) → ¬ 3 ∣ n → ¬ 5 ∣ n → 608 ≤ a → (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) →
  (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) → (∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
  n.factorization q % 4 = 0) → n.primeFactors.card % 2 = 1 → (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z
  ∧ z ∣ 1 + q ^ n.factorization q) → (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ q - 1) → (∃
  z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1
  + q ^ n.factorization q).factorization z)) → (a % 16 = 8 → 257 ∈ S) → (a % 32 = 16 → 65537 ∈ S) → (a % 64 = 32 → 641 ∈ S ∧
  6700417 ∣ n) → (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) → (257 ∈ S → n.factorization 257 % 4 = 0 ∧ (n.factorization
  257 % 8 = 4 → 17 ∈ S) ∧ (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧ (n.factorization 257 % 32 = 16 → 25409 ∈ S))
  → (65537 ∈ S → n.factorization 65537 % 4 = 0 ∧ (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧ (n.factorization 65537 % 16 = 8 →
  257 ∈ S ∧ 311537 ∈ S)) → (641 ∈ S → (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧ (n.factorization 641 % 16 = 8 →
  17 ∈ S)) → a % 24 = 8 →¬ 128 ∣ a → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → let a := padicValNat 2 n; ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p
  ^ 2 ∣ n) → 2 ≤ S.card → ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
  2101 / 2097) → ¬ 3 ∣ n → ¬ 5 ∣ n → 608 ≤ a → (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) →
  (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) → (∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
  n.factorization q % 4 = 0) → n.primeFactors.card % 2 = 1 → (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z
  ∧ z ∣ 1 + q ^ n.factorization q) → (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ q - 1) → (∃
  z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1
  + q ^ n.factorization q).factorization z)) → (a % 16 = 8 → 257 ∈ S) → (a % 32 = 16 → 65537 ∈ S) → (a % 64 = 32 → 641 ∈ S ∧
  6700417 ∣ n) → (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) → (257 ∈ S → n.factorization 257 % 4 = 0 ∧ (n.factorization
  257 % 8 = 4 → 17 ∈ S) ∧ (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧ (n.factorization 257 % 32 = 16 → 25409 ∈ S))
  → (65537 ∈ S → n.factorization 65537 % 4 = 0 ∧ (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧ (n.factorization 65537 % 16 = 8 →
  257 ∈ S ∧ 311537 ∈ S)) → (641 ∈ S → (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧ (n.factorization 641 % 16 = 8 →
  17 ∈ S)) → a % 24 = 8 →(128 ∣ a ∧ ¬ 16384 ∣ a) → (∀ k p : ℕ, (k, p) ∈ ([(7, 59649589127497217), (8, 1238926361552897), (9,
  2424833), (10, 45592577), (10, 6487031809), (11, 974849), (12, 114689), (12, 26017793), (12, 63766529), (13, 2710954639361)]
  : List (ℕ × ℕ)) → a % (2 ^ (k + 1)) = 2 ^ k → p ∈ S) → a ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → let a := padicValNat 2 n; ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p
  ^ 2 ∣ n) → 2 ≤ S.card → ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
  2101 / 2097) → ¬ 3 ∣ n → ¬ 5 ∣ n → 608 ≤ a → (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) →
  (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) → (∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
  n.factorization q % 4 = 0) → n.primeFactors.card % 2 = 1 → (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z
  ∧ z ∣ 1 + q ^ n.factorization q) → (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ q - 1) → (∃
  z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1
  + q ^ n.factorization q).factorization z)) → (a % 16 = 8 → 257 ∈ S) → (a % 32 = 16 → 65537 ∈ S) → (a % 64 = 32 → 641 ∈ S ∧
  6700417 ∣ n) → (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) → (257 ∈ S → n.factorization 257 % 4 = 0 ∧ (n.factorization
  257 % 8 = 4 → 17 ∈ S) ∧ (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧ (n.factorization 257 % 32 = 16 → 25409 ∈ S))
  → (65537 ∈ S → n.factorization 65537 % 4 = 0 ∧ (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧ (n.factorization 65537 % 16 = 8 →
  257 ∈ S ∧ 311537 ∈ S)) → (641 ∈ S → (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧ (n.factorization 641 % 16 = 8 →
  17 ∈ S)) → a % 24 = 8 →16384 ∣ a → (∀ k p : ℕ, (k, p) ∈ ([(15, 1214251009), (18, 13631489), (19, 70525124609), (23,
  167772161), (25, 25991531462657)] : List (ℕ × ℕ)) → a % (2 ^ (k + 1)) = 2 ^ k → p ∈ S) → a ≤ A

open OMA.Lease36FermatAdapter (repeated_seed_witness)
open OMA.Lease36Fermat (fermat7_certificate fermat8_certificate)
open OMA.Lease36FermatWitnesses
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S hS hsize hweight h3 h5 _ ha hsimple hodd hodd5 hparity hsup hroot hseed
    hf3 hf4 hf5 hf6 he3 he4 he5 h24
  let a := padicValNat 2 n
  have ha0 : 1 ≤ a := by dsimp only [a]; omega
  have force {k p : ℕ} (h : p.Prime ∧ p ≠ 2 ∧ (p % 3 ≠ 1 ∨ p % 5 = 4) ∧
      p ∣ (2 : ℕ) ^ (2 ^ k) + 1) (hk : a % (2 ^ (k + 1)) = 2 ^ k) : p ∈ S :=
    repeated_seed_witness hn.2.ne' (prod_eq_two_mul hn)
      (Nat.factorization_def n Nat.prime_two) ha0 hS hsimple h.1 h.2.1 h.2.2.1 h.2.2.2 hk
  by_cases h128 : 128 ∣ a
  · by_cases h16384 : 16384 ∣ a
    · refine (hC n hn S hS hsize hweight h3 h5 ha hsimple hodd hodd5 hparity hsup hroot hseed
        hf3 hf4 hf5 hf6 he3 he4 he5 h24 h16384 ?_).trans ((le_max_right B C).trans (le_max_right A _))
      intro k p hrow hphase
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with h | h | h | h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified15_1214251009 hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified18_13631489 hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified19_70525124609 hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified23_167772161 hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified25_25991531462657 hphase
    · refine (hB n hn S hS hsize hweight h3 h5 ha hsimple hodd hodd5 hparity hsup hroot hseed
        hf3 hf4 hf5 hf6 he3 he4 he5 h24 ⟨h128, h16384⟩ ?_).trans
        ((le_max_left B C).trans (le_max_right A _))
      intro k p hrow hphase
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with h | h | h | h | h | h | h | h | h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force ⟨fermat7_certificate.1, by decide, by decide, fermat7_certificate.2.2.2⟩ hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force ⟨fermat8_certificate.1, by decide, by decide, fermat8_certificate.2.2.2⟩ hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified9_2424833 hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified10_45592577 hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified10_6487031809 hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified11_974849 hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified12_114689 hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified12_26017793 hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified12_63766529 hphase
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact force certified13_2710954639361 hphase
  · exact (hA n hn S hS hsize hweight h3 h5 ha hsimple hodd hodd5 hparity hsup hroot hseed
      hf3 hf4 hf5 hf6 he3 he4 he5 h24 h128).trans (le_max_left A _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1_H2_R1
