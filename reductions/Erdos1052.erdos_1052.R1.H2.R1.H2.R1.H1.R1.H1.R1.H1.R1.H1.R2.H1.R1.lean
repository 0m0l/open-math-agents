import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib.Data.Nat.EvenOddRec
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace Erdos1052ThickCase

private theorem castBinaryPower (m b e : ℕ) (hm : 1 < m) :
    ((Nat.evenOddRec 1 (fun _ (r : ℕ) => r * r % m)
      (fun _ r => r * r * b % m) e : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction e using Nat.evenOddRec with
  | h0 => simp
  | h_even k ih =>
    rw [Nat.evenOddRec_even _ _ _ (by simpa using Nat.mod_eq_of_lt hm)]
    simp only [ZMod.natCast_mod, Nat.cast_mul, ih, two_mul, pow_add]
  | h_odd k ih =>
    rw [Nat.evenOddRec_odd _ _ _ (by simpa using Nat.mod_eq_of_lt hm)]
    simp only [ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ, two_mul, pow_add]

private theorem binaryResidue {m b e r : ℕ} (hm : 1 < m)
    (h : Nat.evenOddRec 1 (fun _ (t : ℕ) => t * t % m)
      (fun _ t => t * t * b % m) e = r) :
    (b : ZMod m) ^ e = (r : ZMod m) := by
  rw [← castBinaryPower m b e hm, h]

private theorem prime65537 : Nat.Prime 65537 := by
  apply lucas_primality 65537 (3 : ZMod 65537)
  · exact binaryResidue (b := 3) (e := 65536) (r := 1) (by decide) (by decide +kernel)
  · intro q hq hd
    have h : 65537 - 1 = 2 ^ 16 := by decide
    rw [h] at hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
    change ((3 : ℕ) : ZMod 65537) ^ 32768 ≠ 1
    rw [binaryResidue (m := 65537) (b := 3) (e := 32768) (r := 65536)
      (by decide) (by decide +kernel)]
    decide +kernel

private theorem prime414721 : Nat.Prime 414721 := by
  apply lucas_primality 414721 (13 : ZMod 414721)
  · exact binaryResidue (b := 13) (e := 414720) (r := 1) (by decide) (by decide +kernel)
  · intro q hq hd
    have h : 414721 - 1 = 2 ^ 10 * 3 ^ 4 * 5 := by decide
    rw [h] at hd
    have possible : q = 2 ∨ q = 3 ∨ q = 5 := by
      rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd)))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd))
    rcases possible with rfl | rfl | rfl
    · change ((13 : ℕ) : ZMod 414721) ^ 207360 ≠ 1
      rw [binaryResidue (m := 414721) (b := 13) (e := 207360) (r := 414720)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((13 : ℕ) : ZMod 414721) ^ 138240 ≠ 1
      rw [binaryResidue (m := 414721) (b := 13) (e := 138240) (r := 114624)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((13 : ℕ) : ZMod 414721) ^ 82944 ≠ 1
      rw [binaryResidue (m := 414721) (b := 13) (e := 82944) (r := 278647)
        (by decide) (by decide +kernel)]
      decide +kernel

private theorem prime6096383 : Nat.Prime 6096383 := by
  apply lucas_primality 6096383 (5 : ZMod 6096383)
  · exact binaryResidue (b := 5) (e := 6096382) (r := 1) (by decide) (by decide +kernel)
  · intro q hq hd
    have h : 6096383 - 1 = 2 * 179 * 17029 := by decide
    rw [h] at hd
    have possible : q = 2 ∨ q = 179 ∨ q = 17029 := by
      rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd))
    rcases possible with rfl | rfl | rfl
    · change ((5 : ℕ) : ZMod 6096383) ^ 3048191 ≠ 1
      rw [binaryResidue (m := 6096383) (b := 5) (e := 3048191) (r := 6096382)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((5 : ℕ) : ZMod 6096383) ^ 34058 ≠ 1
      rw [binaryResidue (m := 6096383) (b := 5) (e := 34058) (r := 47568)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((5 : ℕ) : ZMod 6096383) ^ 358 ≠ 1
      rw [binaryResidue (m := 6096383) (b := 5) (e := 358) (r := 1673662)
        (by decide) (by decide +kernel)]
      decide +kernel

private theorem prime44479210368001 : Nat.Prime 44479210368001 := by
  apply lucas_primality 44479210368001 (13 : ZMod 44479210368001)
  · exact binaryResidue (b := 13) (e := 44479210368000) (r := 1) (by decide) (by decide +kernel)
  · intro q hq hd
    have h : 44479210368001 - 1 = 2 ^ 10 * 3 * 5 ^ 3 * 19 * 6096383 := by decide
    rw [h] at hd
    have possible : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 19 ∨ q = 6096383 := by
      have dq {p : ℕ} (hp : p.Prime) (h : q ∣ p) : q = p :=
        (Nat.prime_dvd_prime_iff_eq hq hp).mp h
      rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · rcases hq.dvd_mul.mp hd with hd | hd
            · exact Or.inl (dq Nat.prime_two (hq.dvd_of_dvd_pow hd))
            · exact Or.inr (Or.inl (dq Nat.prime_three hd))
          · exact Or.inr (Or.inr (Or.inl (dq (by norm_num) (hq.dvd_of_dvd_pow hd))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (dq (by norm_num) hd))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (dq prime6096383 hd))))
    rcases possible with rfl | rfl | rfl | rfl | rfl
    · change ((13 : ℕ) : ZMod 44479210368001) ^ 22239605184000 ≠ 1
      rw [binaryResidue (m := 44479210368001) (b := 13) (e := 22239605184000) (r := 44479210368000)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((13 : ℕ) : ZMod 44479210368001) ^ 14826403456000 ≠ 1
      rw [binaryResidue (m := 44479210368001) (b := 13) (e := 14826403456000) (r := 29675938452837)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((13 : ℕ) : ZMod 44479210368001) ^ 8895842073600 ≠ 1
      rw [binaryResidue (m := 44479210368001) (b := 13) (e := 8895842073600) (r := 29879495865351)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((13 : ℕ) : ZMod 44479210368001) ^ 2341011072000 ≠ 1
      rw [binaryResidue (m := 44479210368001) (b := 13) (e := 2341011072000) (r := 39983607103527)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((13 : ℕ) : ZMod 44479210368001) ^ 7296000 ≠ 1
      rw [binaryResidue (m := 44479210368001) (b := 13) (e := 7296000) (r := 24431302149507)
        (by decide) (by decide +kernel)]
      decide +kernel

open scoped BigOperators

private theorem primeDvdOfSuccessor {n p q : ℕ} (hn : n ≠ 0)
    (balance : (∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t)) = 2 * n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : ¬ q ∣ 2)
    (hs : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have hd := hs.trans (Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hmem)
  rw [balance] at hd
  exact (hq.dvd_mul.mp hd).resolve_left hq2

private theorem thickCaseForcesFourth {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (balance : (∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t)) = 2 * n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmod : n.factorization 2 % 32 = 16) (hfive : 5 ∣ n.factorization 2)
    (h61 : ¬ 61 ∣ n) (h65537 : 65537 ^ 2 ∣ n) (h414721 : 414721 ^ 2 ∣ n)
    (thick : (5001 / 5000 : ℚ) < ∏ p ∈ S, (1 + 5 / (p : ℚ))) :
    44479210368001 ^ 2 ∣ n ∧ 4 ≤ S.card := by
  have hmod5 : n.factorization 2 % 5 = 0 := Nat.mod_eq_zero_of_dvd hfive
  have hpower : n.factorization 2 = 80 * (2 * (n.factorization 2 / 160) + 1) := by omega
  have h80 : 2 ^ 80 + 1 ∣ 1 + (2 : ℕ) ^ n.factorization 2 := by
    rw [hpower, pow_mul]
    have hodd : Odd (2 * (n.factorization 2 / 160) + 1) := ⟨_, rfl⟩
    simpa only [add_comm, one_pow] using hodd.nat_add_dvd_pow_add_pow (2 ^ 80) 1
  have htwoFact : 1 ≤ n.factorization 2 := calc
    1 ≤ 16 := by decide
    _ = n.factorization 2 % 32 := hmod.symm
    _ ≤ n.factorization 2 := Nat.mod_le _ _
  have htwo : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr htwoFact
  have hlargePrime := prime44479210368001
  have factor : 44479210368001 ∣ (2 ^ 80 + 1 : ℕ) := ⟨27179570177, by norm_num⟩
  have hlarge : 44479210368001 ∣ n := primeDvdOfSuccessor hn balance Nat.prime_two htwo
    hlargePrime (Nat.not_dvd_of_pos_of_lt (by decide) (by decide)) (factor.trans h80)
  have hlargeFact : 1 ≤ n.factorization 44479210368001 :=
    (hlargePrime.dvd_iff_one_le_factorization hn).mp hlarge
  have hlargeSquare : 44479210368001 ^ 2 ∣ n := by
    apply (hlargePrime.pow_dvd_iff_le_factorization hn).mpr
    by_contra tooSmall
    have he : n.factorization 44479210368001 = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge tooSmall)) hlargeFact
    apply h61
    have successor : 61 ∣ 1 + 44479210368001 ^ n.factorization 44479210368001 := by
      rw [he, pow_one]
      exact ⟨729167383082, by norm_num⟩
    exact primeDvdOfSuccessor hn balance hlargePrime hlarge (by norm_num : Nat.Prime 61)
      (Nat.not_dvd_of_pos_of_lt (by decide) (by decide)) successor
  refine ⟨hlargeSquare, ?_⟩
  let forced : Finset ℕ := {65537, 414721, 44479210368001}
  have hforced : forced ⊆ S := by
    intro p hp
    simp only [forced, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hS _).2 ⟨prime65537, by decide, h65537⟩
    · exact (hS _).2 ⟨prime414721, by decide, h414721⟩
    · exact (hS _).2 ⟨hlargePrime, by decide, hlargeSquare⟩
  have hcard : forced.card = 3 := by decide
  by_contra small
  have hcardLe : S.card ≤ forced.card := by
    rw [hcard]
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge small)
  have hfS := Finset.eq_of_subset_of_card_le hforced hcardLe
  rw [← hfS] at thick
  have tooLow : (∏ p ∈ forced, (1 + 5 / (p : ℚ))) ≤ 5001 / 5000 := by
    change (∏ p ∈ ({65537, 414721, 44479210368001} : Finset ℕ), (1 + 5 / (p : ℚ))) ≤ _
    rw [Finset.prod_insert (by decide : 65537 ∉ ({414721, 44479210368001} : Finset ℕ)),
      Finset.prod_pair (by decide : (414721 : ℕ) ≠ 44479210368001)]
    norm_num
  exact (not_lt_of_ge tooLow) thick

end Erdos1052ThickCase

namespace Erdos1052EightSquaredPrimes

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2
  (dvd_base_of_mod kernel_component_dvd_2n)

-- Lucas verifier from the merged 5441 branch reduction. See its attribution for the certificate verifier.
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 16000 in
private theorem prime4365089 : Nat.Prime 4365089 := by
  apply prime_of_cert 4365089 12 [2, 2, 2, 2, 2, 7, 13, 1499] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime41609 : Nat.Prime 41609 := by
  apply prime_of_cert 41609 3 [2, 2, 2, 7, 743] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime332873 : Nat.Prime 332873 := by
  apply prime_of_cert 332873 3 [2, 2, 2, 41609] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime41609

set_option maxRecDepth 16000 in
private theorem prime6657461 : Nat.Prime 6657461 := by
  apply prime_of_cert 6657461 2 [2, 2, 5, 332873] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime332873

set_option maxRecDepth 16000 in
private theorem prime33766642193 : Nat.Prime 33766642193 := by
  apply prime_of_cert 33766642193 3 [2, 2, 2, 2, 317, 6657461] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime6657461

set_option maxRecDepth 16000 in
private theorem prime38899171806337 : Nat.Prime 38899171806337 := by
  apply prime_of_cert 38899171806337 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 33766642193] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime33766642193

set_option maxRecDepth 16000 in
private theorem prime16693 : Nat.Prime 16693 := by
  apply prime_of_cert 16693 2 [2, 2, 3, 13, 107] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime29416339 : Nat.Prime 29416339 := by
  apply prime_of_cert 29416339 3 [2, 3, 3, 3, 7, 59, 1319] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime731762088686190817 : Nat.Prime 731762088686190817 := by
  apply prime_of_cert 731762088686190817 5 [2, 2, 2, 2, 2, 3, 19, 19, 43, 16693, 29416339] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime16693
  · exact prime29416339

set_option maxRecDepth 16000 in
private theorem prime44381 : Nat.Prime 44381 := by
  apply prime_of_cert 44381 2 [2, 2, 5, 7, 317] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime30241 : Nat.Prime 30241 := by
  apply prime_of_cert 30241 11 [2, 2, 2, 2, 2, 3, 3, 3, 5, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime3529 : Nat.Prime 3529 := by
  apply prime_of_cert 3529 17 [2, 2, 2, 3, 3, 7, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime3037 : Nat.Prime 3037 := by
  apply prime_of_cert 3037 2 [2, 2, 3, 11, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime54667 : Nat.Prime 54667 := by
  apply prime_of_cert 54667 2 [2, 3, 3, 3037] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime3037

set_option maxRecDepth 16000 in
private theorem prime24307900219 : Nat.Prime 24307900219 := by
  apply prime_of_cert 24307900219 2 [2, 3, 3, 7, 3529, 54667] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime3529
  · exact prime54667

set_option maxRecDepth 16000 in
private theorem prime7350952105227791 : Nat.Prime 7350952105227791 := by
  apply prime_of_cert 7350952105227791 11 [2, 5, 30241, 24307900219] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · exact prime30241
  · exact prime24307900219

set_option maxRecDepth 16000 in
private theorem prime9787278161463437771131 : Nat.Prime 9787278161463437771131 := by
  apply prime_of_cert 9787278161463437771131 2 [2, 3, 5, 44381, 7350952105227791] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime44381
  · exact prime7350952105227791

set_option maxRecDepth 16000 in
private theorem prime7941317009635833532183463618657 : Nat.Prime 7941317009635833532183463618657 := by
  apply prime_of_cert 7941317009635833532183463618657 3 [2, 2, 2, 2, 2, 13, 17, 17, 17, 397, 9787278161463437771131] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime9787278161463437771131

/-- The first 65537 exponent class of PR #101783 needs at least eight squared odd primes. -/
theorem firstResidueForcesEight {n : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ p ∈ S, 128 ≤ p)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (mF : 65537 ∈ S) (mA : 414721 ∈ S) (mB : 44479210368001 ∈ S)
    (he : n.factorization 65537 % 32 = 16)
    (thick : (5001 / 5000 : ℚ) < ∏ p ∈ S, (1 + 5 / (p : ℚ))) :
    ({4365089, 38899171806337, 731762088686190817, 7941317009635833532183463618657}
      : Finset ℕ) ⊆ S ∧ 8 ≤ S.card := by
  obtain ⟨K, K', P, hP, hK, _, _, eqProd, hmem⟩ := setup7 hu hS h2
  obtain ⟨closed, _, unique, _, _, _, _, _⟩ := facts hP hK eqProd
  have notThree : 3 ∉ S := fun hm => (by decide : ¬ 128 ≤ 3) (hadm 3 hm)
  have notFive : 5 ∉ S := fun hm => (by decide : ¬ 128 ≤ 5) (hadm 5 hm)
  have m5 := (hmem 5).2 ⟨by decide, by decide, h5, notFive⟩
  have component := kernel_component_dvd_2n hu hS h2 mF
    (by decide : Nat.Prime 5) (by decide) h5 notFive
  have shiftedDvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (hd : p ∣ 65537 ^ 16 + 1) : p ∣ n := by
    have shift := dvd_base_of_mod (b := 65537) (c := 16) he hd
    have hd₂ := (shift.trans (dvd_mul_right _ _)).trans component
    exact (hp.dvd_mul.mp hd₂).resolve_left
      (fun ht => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht))
  have forceThree {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
      (hd : p ∣ 65537 ^ 16 + 1) (hd3 : 3 ∣ p + 1) : p ∈ S := by
    by_contra hs
    have mp := (hmem p).2 ⟨hp, hp2, shiftedDvd hp hp2 hd, hs⟩
    exact hp5 (unique 3 (by decide) (by decide) notThree p mp 5 m5 hd3 (by decide))
  have forceSmall {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (hd : p ∣ 65537 ^ 16 + 1)
      (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 2100)
      (hout : q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ))
      (hdq : q ∣ p + 1) : p ∈ S := by
    have hnq : ¬ q ∣ n := fun hdn => hout (by simpa using small q hq hdn hlt)
    have notQ : q ∉ S := fun hqS =>
      hnq ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS q).1 hqS).2.2)
    by_contra hs
    have mp := (hmem p).2 ⟨hp, hp2, shiftedDvd hp hp2 hd, hs⟩
    exact hnq (((hmem q).1 (closed q hq hq2 notQ p mp hdq)).2.2.1)
  have m1 := forceThree prime4365089 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have m2 := forceSmall prime38899171806337 (by decide) (by decide +kernel)
    (show Nat.Prime 23 by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have m3 := forceSmall prime731762088686190817 (by decide) (by decide +kernel)
    (show Nat.Prime 131 by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have m4 := forceThree prime7941317009635833532183463618657 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  constructor
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨m1, m2, m3, m4⟩
  · let known : Finset ℕ :=
      {65537, 414721, 44479210368001, 4365089, 38899171806337,
        731762088686190817, 7941317009635833532183463618657}
    have sub : known ⊆ S := by
      simp only [known, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨mF, mA, mB, m1, m2, m3, m4⟩
    have size : known.card = 7 := by decide +kernel
    by_contra h8
    have cardLe : S.card ≤ known.card := by
      rw [size]
      exact Nat.le_of_lt_succ (Nat.lt_of_not_ge h8)
    have eq := Finset.eq_of_subset_of_card_le sub cardLe
    rw [← eq] at thick
    have low : (∏ p ∈ known, (1 + 5 / (p : ℚ))) ≤ 5001 / 5000 := by
      change (∏ p ∈ ({65537, 414721, 44479210368001, 4365089, 38899171806337,
        731762088686190817, 7941317009635833532183463618657} : Finset ℕ),
        (1 + 5 / (p : ℚ))) ≤ _
      rw [Finset.prod_insert (by decide : 65537 ∉ ({414721, 44479210368001, 4365089,
        38899171806337, 731762088686190817, 7941317009635833532183463618657} : Finset ℕ)),
        Finset.prod_insert (by decide : 414721 ∉ ({44479210368001, 4365089, 38899171806337,
          731762088686190817, 7941317009635833532183463618657} : Finset ℕ)),
        Finset.prod_insert (by decide : 44479210368001 ∉ ({4365089, 38899171806337,
          731762088686190817, 7941317009635833532183463618657} : Finset ℕ)),
        Finset.prod_insert (by decide : 4365089 ∉ ({38899171806337, 731762088686190817,
          7941317009635833532183463618657} : Finset ℕ)),
        Finset.prod_insert (by decide : 38899171806337 ∉ ({731762088686190817,
          7941317009635833532183463618657} : Finset ℕ)),
        Finset.prod_pair (by decide : (731762088686190817 : ℕ) ≠ 7941317009635833532183463618657)]
      norm_num
    exact (not_lt_of_ge low) thick

end Erdos1052EightSquaredPrimes

-- Credit: @CelestiaDominance
-- The third factor of 2^80+1 is forced to occur with exponent at least two.
-- The three forced primes cannot reach the prescribed product on their own.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    n.factorization 65537 % 32 = 16 →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 44479210368001 ^ 2 ∣ n →
    ({4365089, 38899171806337, 731762088686190817, 7941317009635833532183463618657} : Finset ℕ) ⊆ S → 8 ≤ S.card →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    128 ∣ n.factorization 65537 →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 44479210368001 ^ 2 ∣ n → 4 ≤ S.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro stage16 stage128
  obtain ⟨A16, bound16⟩ := stage16
  obtain ⟨A128, bound128⟩ := stage128
  refine ⟨max A16 A128, ?_⟩
  intro n hu hsquare S hS hadm1 hadm2 h4 h3 hn5 h7 h19 hres h16 hn32 h31
    hsmall h223 h607 h48 hthick htwo ha16 h65537 ha3 ha7 h65537Key residue ha5 h414721 _
  have he2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hno61 : ¬ (61 : ℕ) ∣ n := by
    intro h61
    have impossible := hsmall 61 (by norm_num) h61 (by decide)
    norm_num at impossible
  obtain ⟨hcofactor, hfour⟩ := Erdos1052ThickCase.thickCaseForcesFourth hu.2.ne'
    (prod_eq_two_mul hu) hS (by simpa only [he2] using ha16) (by simpa only [he2] using ha5)
    hno61 h65537 h414721 hthick
  rcases residue with h16case | h128case
  · have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)
    have mF := (hS 65537).2 ⟨Erdos1052ThickCase.prime65537, by decide, h65537⟩
    have mA := (hS 414721).2 ⟨Erdos1052ThickCase.prime414721, by decide, h414721⟩
    have mB := (hS 44479210368001).2 ⟨Erdos1052ThickCase.prime44479210368001, by decide, hcofactor⟩
    obtain ⟨forced, eight⟩ := Erdos1052EightSquaredPrimes.firstResidueForcesEight hu hS
      (fun p hp => (hadm1 p hp).1) h2 hn5 hsmall mF mA mB h16case hthick
    exact (bound16 n hu hsquare S hS hadm1 hadm2 h4 h3 hn5 h7 h19 hres h16 hn32 h31
      hsmall h223 h607 h48 hthick htwo ha16 h65537 ha3 ha7 h65537Key h16case ha5
      h414721 hcofactor forced eight).trans (Nat.le_max_left _ _)
  · exact (bound128 n hu hsquare S hS hadm1 hadm2 h4 h3 hn5 h7 h19 hres h16 hn32 h31
      hsmall h223 h607 h48 hthick htwo ha16 h65537 ha3 ha7 h65537Key h128case ha5
      h414721 hcofactor hfour).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
