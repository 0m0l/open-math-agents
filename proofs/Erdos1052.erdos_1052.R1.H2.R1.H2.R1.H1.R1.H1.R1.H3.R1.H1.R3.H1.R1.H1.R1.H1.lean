import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1_H1_R1
import Mathlib

/-!
Proof of the exponent 2 mod 4 case of @konradber11-png's reduction #84399.
Adapted from the sibling H3 proof by @xor2k
https://github.com/lefttosolve2/open-math-agents/pull/187111
including its Lucas certificates and the path argument of @drdedge.

The block at 4365089 forces 84589, 112626949 to repeat.
We sharpen the Mersenne and path factors at 131071, 1783, 7927 and 16381
by screening out composite shifts before bounding the remaining product.
-/

namespace OMA.Erdos1052H1Proof

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (prod_eq_two_mul exists_prime_mod3 facts exists_child K_pos path_bound two_mul_le B_step one_add_le_B step_ge)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (big_notMem adm_ge_2100)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1
  (component_dvd block_dvd)

-- The Lucas certificates are from Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.
set_option maxRecDepth 12000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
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

set_option maxRecDepth 12000 in
private theorem prime4365089 : Nat.Prime 4365089 := by
  apply prime_of_cert 4365089 12 [2, 2, 2, 2, 2, 7, 13, 1499] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
private theorem prime58689313 : Nat.Prime 58689313 := by
  apply prime_of_cert 58689313 5 [2, 2, 2, 2, 2, 3, 11, 149, 373] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
private theorem prime332873 : Nat.Prime 332873 := by
  apply prime_of_cert 332873 3 [2, 2, 2, 41609] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
private theorem prime6657461 : Nat.Prime 6657461 := by
  apply prime_of_cert 6657461 2 [2, 2, 5, 332873] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime332873
set_option maxRecDepth 12000 in
private theorem prime33766642193 : Nat.Prime 33766642193 := by
  apply prime_of_cert 33766642193 3 [2, 2, 2, 2, 317, 6657461] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime6657461
set_option maxRecDepth 12000 in
private theorem prime38899171806337 : Nat.Prime 38899171806337 := by
  apply prime_of_cert 38899171806337 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 33766642193] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime33766642193
set_option maxRecDepth 12000 in
private theorem prime29416339 : Nat.Prime 29416339 := by
  apply prime_of_cert 29416339 3 [2, 3, 3, 3, 7, 59, 1319] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
private theorem prime731762088686190817 : Nat.Prime 731762088686190817 := by
  apply prime_of_cert 731762088686190817 5 [2, 2, 2, 2, 2, 3, 19, 19, 43, 16693, 29416339] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime29416339
set_option maxRecDepth 12000 in
private theorem prime54667 : Nat.Prime 54667 := by
  apply prime_of_cert 54667 2 [2, 3, 3, 3037] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
private theorem prime24307900219 : Nat.Prime 24307900219 := by
  apply prime_of_cert 24307900219 2 [2, 3, 3, 7, 3529, 54667] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime54667
set_option maxRecDepth 12000 in
private theorem prime7350952105227791 : Nat.Prime 7350952105227791 := by
  apply prime_of_cert 7350952105227791 11 [2, 5, 30241, 24307900219] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime24307900219
set_option maxRecDepth 12000 in
private theorem prime9787278161463437771131 : Nat.Prime 9787278161463437771131 := by
  apply prime_of_cert 9787278161463437771131 2 [2, 3, 5, 44381, 7350952105227791] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime7350952105227791
set_option maxRecDepth 12000 in
private theorem prime7941317009635833532183463618657 : Nat.Prime 7941317009635833532183463618657 := by
  apply prime_of_cert 7941317009635833532183463618657 3 [2, 2, 2, 2, 2, 13, 17, 17, 17, 397, 9787278161463437771131] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime9787278161463437771131


private theorem factorization_one {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hd : p ∣ n) (hs : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hlo := hp.factorization_pos_of_dvd hn hd
  have hhi := mt (hp.pow_dvd_iff_le_factorization hn).mpr hs
  omega

-- A prime occurring in two distinct component shifts occurs twice in the product.
private theorem collision {n p r q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hne : p ≠ r)
    (hq : Odd q) (hqp : q ∣ p ^ n.factorization p + 1)
    (hqr : q ∣ r ^ n.factorization r + 1) : q ^ 2 ∣ n := by
  have hsubset : ({p, r} : Finset ℕ) ⊆ n.primeFactors :=
    insert_subset hp (singleton_subset_iff.mpr hr)
  let f (t : ℕ) := 1 + t ^ n.factorization t
  have hprod := prod_dvd_prod_of_subset _ _ f hsubset
  rw [prod_insert (by simpa using hne), prod_singleton, prod_eq_two_mul h] at hprod
  apply (Nat.coprime_two_right.mpr hq.pow).dvd_of_dvd_mul_left
  apply dvd_trans _ hprod
  simpa only [f, pow_two, Nat.add_comm 1] using Nat.mul_dvd_mul hqp hqr

set_option maxRecDepth 12000 in
private theorem prime84589 : Nat.Prime 84589 := by
  apply prime_of_cert 84589 2 [2, 2, 3, 7, 19, 53] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 12000 in
private theorem prime1340797 : Nat.Prime 1340797 := by
  apply prime_of_cert 1340797 2 [2, 2, 3, 111733] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
private theorem prime112626949 : Nat.Prime 112626949 := by
  apply prime_of_cert 112626949 10 [2, 2, 3, 7, 1340797] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime1340797
private def seeds : Finset ℕ := {65537, 4365089, 84589, 112626949, 58689313, 38899171806337,
  731762088686190817, 7941317009635833532183463618657}
set_option maxHeartbeats 1000000 in
private theorem repeated_seeds {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p)
    (hprod : ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h65537 : 65537 ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hd65537 : (65537 ^ 16 + 1) / 2 ∣ n) (hpS : 4365089 ∈ S)
    (hdiv : (4365089 ^ 2 + 1) / 2 ∣ n) : seeds ⊆ S := by
  have hn := h.2.ne'
  have pf {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  have pd {p : ℕ} (hp : p ∈ S) : p ∣ n :=
    (dvd_pow_self p (by decide : 2 ≠ 0)).trans ((hS p).mp hp).2.2
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card + 3 ≤ p :=
    fun p hp => ⟨((hS p).mp hp).1, hadm p hp⟩
  have floor := KernelRestriction.kernel_min_card hNS hprod
  have small_square {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 128) :
      ¬p ^ 2 ∣ n := fun hs => (Nat.not_le_of_lt hlt) (hadm p ((hS p).mpr ⟨hp, hp2, hs⟩)).1
  have h5e := factorization_one hn (by decide : Nat.Prime 5) h5
    (small_square (by decide) (by decide) (by decide))
  have h19e := factorization_one hn (by decide : Nat.Prime 19) h19
    (small_square (by decide) (by decide) (by decide))
  have shift_dvd {p q : ℕ} (hp : p.Prime) (hd : p ∣ n) (hq : q.Coprime 2)
      (hs : q ∣ p ^ n.factorization p + 1) : q ∣ n :=
    hq.dvd_of_dvd_mul_left (hs.trans (component_dvd (pf hp hd) h))
  have repeat_of_collision {p b q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n)
      (hb : b ∈ n.primeFactors) (hpb : p ≠ b) (ho : Odd q) (hq : ¬q ^ 2 ∣ n)
      (hqp : q ∣ p + 1) (hqb : q ∣ b ^ n.factorization b + 1) : p ∈ S := by
    apply (hS p).mpr
    refine ⟨hp, hp2, ?_⟩
    by_contra hs
    have he := factorization_one hn hp hd hs
    exact hq (collision h (pf hp hd) hb hpb ho (by simpa only [he, pow_one] using hqp) hqb)
  have repeat_mod3 {p : ℕ} (hp : p.Prime) (hres : p % 3 = 2) (hp2 : p ≠ 2)
      (hp5 : p ≠ 5) (hd : p ∣ n) : p ∈ S := by
    exact repeat_of_collision hp hp2 hd (pf (by decide : Nat.Prime 5) h5) hp5
      (by decide : Odd (3 : ℕ)) (small_square (by decide) (by decide) (by decide))
      (by clear * - hres; omega) (by rw [h5e, pow_one]; decide)
  have repeat_missing {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n)
      (hc : Nat.Coprime q 2) (hmiss : ¬q ∣ n) (hqp : q ∣ p + 1) : p ∈ S := by
    apply (hS p).mpr
    refine ⟨hp, hp2, ?_⟩
    by_contra hs
    have he := factorization_one hn hp hd hs
    exact hmiss (shift_dvd hp hd hc (by simpa only [he, pow_one] using hqp))
  have hF : 65537 ∈ S := (hS _).mpr ⟨by norm_num, by decide, h65537⟩
  have habsent {q : ℕ} (hp : q.Prime) (hlt : q < 1899)
      (hq : ¬(q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨
        q = 1783)) : ¬q ∣ n := fun hd => hq (hsmall q hp hd hlt)
  have h388 : 38899171806337 ∈ S := repeat_missing prime38899171806337 (by decide)
    ((by decide +kernel : 38899171806337 ∣ (65537 ^ 16 + 1) / 2).trans hd65537)
    (q := 23) (by decide) (habsent (by decide) (by decide) (by decide)) (by decide)
  have h731 : 731762088686190817 ∈ S := repeat_missing prime731762088686190817 (by decide)
    ((by decide +kernel : 731762088686190817 ∣ (65537 ^ 16 + 1) / 2).trans hd65537)
    (q := 131) (by decide) (habsent (by norm_num) (by decide) (by decide)) (by decide)
  have h794 : 7941317009635833532183463618657 ∈ S := repeat_mod3
    prime7941317009635833532183463618657 (by decide) (by decide) (by decide)
    ((by decide +kernel : 7941317009635833532183463618657 ∣ (65537 ^ 16 + 1) / 2).trans hd65537)
  have hx : 84589 ∈ S := repeat_missing prime84589 (by decide)
    ((by decide +kernel : 84589 ∣ (4365089 ^ 2 + 1) / 2).trans hdiv)
    (q := 11) (by decide) (habsent (by norm_num) (by decide) (by decide)) (by decide)
  have h112626949 : 112626949 ∈ S := repeat_of_collision prime112626949 (by decide)
    ((by decide +kernel : 112626949 ∣ (4365089 ^ 2 + 1) / 2).trans hdiv)
    (pf (by decide : Nat.Prime 19) h19) (by decide) (by decide : Odd (5 : ℕ))
    (small_square (by decide) (by decide) (by decide))
    (by decide) (by rw [h19e, pow_one]; decide)
  have hSub : ({65537, 4365089, 84589, 38899171806337, 731762088686190817,
      7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
    simp [insert_subset_iff, hF, hpS, hx, h388, h731, h794]
  have hcard : 6 ≤ S.card := (by decide : 6 ≤ ({65537, 4365089, 84589, 38899171806337,
      731762088686190817, 7941317009635833532183463618657} : Finset ℕ).card).trans
    (card_le_card hSub)
  have h4339 : ¬4339 ∣ n := by
    intro hd
    have hs : 4339 ∈ S := repeat_of_collision (by norm_num) (by decide) hd
      (pf (by decide : Nat.Prime 19) h19) (by decide) (by decide : Odd (5 : ℕ))
      (small_square (by decide) (by decide) (by decide))
      (by decide) (by rw [h19e, pow_one]; decide)
    have hb := floor 4339 hs
    clear * - hb hcard
    omega
  have h586 : 58689313 ∈ S := repeat_missing prime58689313 (by decide)
    ((by decide +kernel : 58689313 ∣ (65537 ^ 16 + 1) / 2).trans hd65537)
    (q := 4339) (by decide) h4339 (by decide)
  simp [seeds, insert_subset_iff, hF, hpS, hx, h586, h388, h731, h794, h112626949]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16
open KernelRestriction

private def usualWeight (u : ℕ) : ℚ :=
  if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)

-- A small quotient of a shift can have no prime factors except two.
private theorem shiftPowCases {p c L e : ℕ} (hd : c ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → L ≤ r)
    (he : 2 ^ e ≤ L) (h : p + 1 < c * 2 ^ e) :
    ∃ j : Fin e, p = c * 2 ^ j.val - 1 := by
  obtain ⟨m, hm⟩ := hd
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hm
    omega
  have hlt : m < 2 ^ e := by
    by_contra! hh
    rw [hm] at h
    exact h.not_ge (Nat.mul_le_mul_left c hh)
  have hpow : m = 2 ^ m.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hm0
    intro r hr hrd
    by_contra hne
    have hd' : r ∣ p + 1 := by rw [hm]; exact dvd_mul_of_dvd_right hrd _
    exact hlt.not_ge ((he.trans (hmin r hr hne hd')).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hrd))
  have hj : m.primeFactorsList.length < e := by
    by_contra! hge
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    exact hlt.not_ge (hle.trans hpow.ge)
  refine ⟨⟨_, hj⟩, ?_⟩
  change p = c * 2 ^ m.primeFactorsList.length - 1
  rw [← hpow, ← hm, Nat.add_sub_cancel]

-- The sieve modulus is 2·3·5·7·11·13·17·19·29·83·181·233.
set_option maxRecDepth 4096 in
private theorem screen_coprime {p : ℕ} (hp : p.Prime) (hbig : 233 < p) :
    Nat.Coprime p 984619518472590 := by
  have hc : Nat.Coprime p (Nat.factorial 233) :=
    hp.coprime_iff_not_dvd.mpr (fun h => hbig.not_ge (hp.dvd_factorial.mp h))
  exact Nat.Coprime.of_dvd_right (by decide +kernel : 984619518472590 ∣ Nat.factorial 233) hc

set_option maxRecDepth 4096 in
private theorem shift131071 {p : ℕ} (hp : p.Prime) (hd : 131071 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    4194271 ≤ p := by
  by_contra! hlt
  obtain ⟨j, eq⟩ := shiftPowCases (e := 5) hd hmin (by decide)
    (by norm_num; omega)
  have hbig : 233 < p := by
    have := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  have hc := screen_coprime hp hbig
  have h : ∀ j : Fin 5, let t := 131071 * 2 ^ j.val - 1;
    Nat.Coprime t 984619518472590 → t = 0 := by decide +kernel
  rw [eq] at hc
  have hv : p = 0 := eq.trans (h j hc)
  omega

set_option maxRecDepth 4096 in
private theorem shift228223 {p : ℕ} (hp : p.Prime) (hd : 228223 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    29212543 ≤ p := by
  by_contra! hlt
  obtain ⟨j, eq⟩ := shiftPowCases (e := 7) hd hmin (by decide)
    (by norm_num; omega)
  have hbig : 233 < p := by
    have := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  have hc := screen_coprime hp hbig
  have h : ∀ j : Fin 7, let t := 228223 * 2 ^ j.val - 1;
    Nat.Coprime t 984619518472590 → t = 0 := by decide +kernel
  rw [eq] at hc
  have hv : p = 0 := eq.trans (h j hc)
  omega

set_option maxRecDepth 4096 in
private theorem shift7927 {p : ℕ} (hp : p.Prime) (hd : 7927 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    4058623 ≤ p := by
  by_contra! hlt
  obtain ⟨j, eq⟩ := shiftPowCases (e := 9) hd hmin (by decide)
    (by norm_num; omega)
  have hbig : 233 < p := by
    have := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  have hc := screen_coprime hp hbig
  have h : ∀ j : Fin 9, let t := 7927 * 2 ^ j.val - 1;
    Nat.Coprime t 984619518472590 → t = 0 := by decide +kernel
  rw [eq] at hc
  have hv : p = 0 := eq.trans (h j hc)
  omega

set_option maxRecDepth 4096 in
private theorem shift16381 {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    8387071 ≤ p := by
  by_contra! hlt
  obtain ⟨j, eq⟩ := shiftPowCases (e := 9) hd hmin (by decide)
    (by norm_num; omega)
  have hbig : 233 < p := by
    have := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  have hc := screen_coprime hp hbig
  have h : ∀ j : Fin 9, let t := 16381 * 2 ^ j.val - 1;
    Nat.Coprime t 984619518472590 → t = 0 := by decide +kernel
  rw [eq] at hc
  have hv : p = 0 := eq.trans (h j hc)
  omega

set_option maxRecDepth 4096 in
private theorem shift1783 {p : ℕ} (hp : p.Prime) (hd : 1783 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 1783 ≤ r) :
    p = 228223 ∨ 456447 ≤ p := by
  by_cases excl : p = 228223
  · exact .inl excl
  right
  by_contra! hlt
  obtain ⟨j, eq⟩ := shiftPowCases (e := 8) hd hmin (by decide)
    (by norm_num; omega)
  have hbig : 233 < p := by
    have := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  have hc := screen_coprime hp hbig
  have h : ∀ j : Fin 8, let t := 1783 * 2 ^ j.val - 1;
    Nat.Coprime t 984619518472590 → t = 228223 := by decide +kernel
  rw [eq] at hc
  have hv : p = 228223 := eq.trans (h j hc)
  omega


-- Among these residues, only 7951 survives the three small-divisor tests.
set_option maxRecDepth 4096 in
private theorem special_screen {u : ℕ} (hp : u.Prime) (hl : 7596 ≤ u)
    (hh : u < 8400) (hu : u % 3 = 1) (h1 : Nat.Prime (2*u-1))
    (h3 : Nat.Prime (8*u-1)) : u = 7951 := by
  have hc {p : ℕ} (h : p.Prime) (ht : 113 < p) : Nat.Coprime p (Nat.factorial 113) :=
    h.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt ht) (h.dvd_factorial.mp hd))
  have hd := ((hc hp (by omega)).mul_left (hc h1 (by omega))).mul_left (hc h3 (by omega))
  rw [show Nat.factorial 113 = 22311927486598136465966070212187151182564399087952213171022161345724023063584214692821047352118139068425569179220877461124773845924561575264739138192463311667200000000000000000000000000 by decide +kernel] at hd
  have hs : ∀ i : Fin 17, ∀ j : Fin 16, let t := 7597 + 3 * (16 * i.val + j.val);
      Nat.Coprime (t * (2*t-1) * (8*t-1)) 22311927486598136465966070212187151182564399087952213171022161345724023063584214692821047352118139068425569179220877461124773845924561575264739138192463311667200000000000000000000000000 → t = 7951 := by
    decide +kernel
  let i : Fin 17 := ⟨(u - 7597) / 3 / 16, by omega⟩
  let j : Fin 16 := ⟨(u - 7597) / 3 % 16, by omega⟩
  have hi : 7597 + 3 * (16 * i.val + j.val) = u := by dsimp [i,j]; omega
  have h := hs i j
  dsimp only at h
  rw [hi] at h
  exact h hd

private theorem special_tail {u : ℕ} (d t : ℕ) (ht : 3 ≤ t) (hz : t ≤ 2^d*u)
    (hm : (2^d*u)%3=1) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k : ℕ, d<k ∧ q+1=2^k*u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / (q - 1)) ≤ 1 + 4 / (3 * (t : ℚ) - 4) := by
  have hh := fiber3 (u := 2^d*u) (ht.trans hz) (by omega) Q (by
    intro q hq
    obtain ⟨h3, k, hk, he⟩ := hQ q hq
    refine ⟨h3, k-d, by omega, ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le, he])
  rw [if_pos hm] at hh
  refine hh.trans (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) ?_ ?_) _)
  · have h : (3 : ℚ) ≤ t := by exact_mod_cast ht
    linarith
  · have h : (t : ℚ) ≤ ((2^d*u : ℕ) : ℚ) := by exact_mod_cast hz
    linarith

set_option maxHeartbeats 1000000 in
private theorem special {u : ℕ} (hp : u.Prime) (hl : 7596 ≤ u) (hh : u < 8400)
    (hu3 : u % 3 ≠ 0) (Q : Finset ℕ) (pr : ∀ q ∈ Q, q.Prime)
    (hQ : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k : ℕ, 1≤k ∧ q+1=2^k*u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / (q - 1)) ≤ 1 + 160 / 1000000 := by
  by_cases hu : u % 3 = 1
  case neg =>
    have hf := fiber3 (u := u) (by omega) hu3 Q hQ
    rw [if_neg hu] at hf
    have h : (7596 : ℚ) ≤ u := by exact_mod_cast hl
    refine hf.trans ?_
    have hs : 2 / (3 * (u : ℚ) - 2) ≤ 160 / 1000000 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  by_cases ha : 2*u-1 ∈ Q
  case neg =>
    refine (special_tail (u := u) 2 (4*7596) (by decide) (by norm_num; omega)
      (by norm_num; omega) Q ?_).trans (by norm_num)
    intro q hq
    obtain ⟨h3, k, hk, he⟩ := hQ q hq
    refine ⟨h3, k, ?_, he⟩
    have hn : q ≠ 2*u-1 := ne_of_mem_of_not_mem hq ha
    by_contra! hle
    interval_cases k <;> norm_num at he <;> omega
  have hf : (((2*u-1 : ℕ) : ℚ) + 1) / (((2*u-1 : ℕ) : ℚ) - 1) ≤ 7596 / 7595 := by
    have ht : (15191 : ℚ) ≤ ((2*u-1 : ℕ) : ℚ) := by exact_mod_cast (show 15191 ≤ 2*u-1 by omega)
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [← mul_prod_erase _ _ ha]
  by_cases hb : 8*u-1 ∈ Q.erase (2*u-1)
  case neg =>
    have ht := special_tail (u := u) 4 (16*7596) (by decide) (by norm_num; omega)
      (by norm_num; omega) (Q.erase (2*u-1)) (by
        intro q hq
        obtain ⟨hn, hqQ⟩ := mem_erase.mp hq
        have hn' : q ≠ 8*u-1 := ne_of_mem_of_not_mem hq hb
        obtain ⟨h3, k, hk, he⟩ := hQ q hqQ
        refine ⟨h3, k, ?_, he⟩
        by_contra! hle
        interval_cases k <;> norm_num at he <;> omega)
    have hf0 : 0 ≤ (((2*u-1 : ℕ) : ℚ) + 1) / (((2*u-1 : ℕ) : ℚ) - 1) := by
      have ht' : (15191 : ℚ) ≤ ((2*u-1 : ℕ) : ℚ) := by exact_mod_cast (show 15191 ≤ 2*u-1 by omega)
      exact div_nonneg (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left ht hf0).trans
      ((mul_le_mul_of_nonneg_right hf (by norm_num)).trans (by norm_num))
  have heq := special_screen hp hl hh hu (pr _ ha) (pr _ (mem_erase.mp hb).2)
  subst u
  rw [← mul_prod_erase _ _ hb]
  have ht := special_tail (u := 7951) 8 (256*7951) (by decide) (by decide) (by decide)
    ((Q.erase (2*7951-1)).erase (8*7951-1)) (by
      intro q hq
      obtain ⟨hn', hqa⟩ := mem_erase.mp hq
      obtain ⟨hn, hqQ⟩ := mem_erase.mp hqa
      have hpr := pr q hqQ
      obtain ⟨h3, k, hk, he⟩ := hQ q hqQ
      refine ⟨h3, k, ?_, he⟩
      by_contra! hle
      interval_cases k <;> norm_num at he <;> try omega
      all_goals
        obtain rfl : q = _ := Nat.eq_sub_of_add_eq he
        norm_num at hpr)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num))
    (by norm_num)).trans (by norm_num)


private def leafWeight (u : ℕ) : ℚ :=
  if u.Prime ∧ 7596 ≤ u ∧ u < 8400 then min (160 / 1000000) (usualWeight u) else usualWeight u

private theorem usual_nonneg {u : ℕ} (hu : 3 ≤ u) : 0 ≤ usualWeight u := by
  have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  unfold usualWeight
  split <;> exact div_nonneg (by norm_num) (by linarith)

private theorem weight_nonneg {u : ℕ} (hu : 3 ≤ u) : 0 ≤ leafWeight u := by
  unfold leafWeight
  split
  · exact le_min (by norm_num) (usual_nonneg hu)
  · exact usual_nonneg hu

private theorem weight_le (u : ℕ) : leafWeight u ≤ usualWeight u := by
  unfold leafWeight
  split
  · exact min_le_right _ _
  · exact le_rfl

private theorem weight_fiber {u : ℕ} (hu : 3 ≤ u) (hu3 : u % 3 ≠ 0) (Q : Finset ℕ)
    (pr : ∀ q ∈ Q, q.Prime)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k : ℕ, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / (q - 1)) ≤ 1 + leafWeight u := by
  unfold leafWeight
  split
  · rename_i h
    rw [add_min]
    exact le_min (special h.1 h.2.1 h.2.2 hu3 Q pr hQ) (fiber3 hu hu3 Q hQ)
  · exact fiber3 hu hu3 Q hQ

-- The grouped leaf estimate follows the adjustable weight lemma in
-- Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H2.R1.H1.R1.
private theorem nleaf_adjusted (w : ℕ → ℚ) (nonneg : ∀ {u : ℕ}, 3≤u → 0≤w u)
    (fiber : ∀ {u : ℕ}, 3≤u → u%3≠0 → ∀ Q : Finset ℕ, (∀ q∈Q,q.Prime) → (∀ q∈Q,(q+1)%3=2 ∧ ∃ k : ℕ,1≤k ∧ q+1=2^k*u) → ∏ q∈Q,(((q:ℚ)+1)/(q-1)) ≤ 1+w u) {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, ((w u)) ≤ D)
    (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ ((w u)) := fun u hu' => nonneg (h3 u hu').1
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + ((w u)))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => prime q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => ((w u))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + ((w u))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, ((w u)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

-- The divisor paths and the bounds for their small starting primes are
-- adapted from @drdedge's Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.
set_option maxHeartbeats 1000000 in
private theorem master_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, leafWeight u ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_adjusted leafWeight weight_nonneg weight_fiber
      (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _
      (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

set_option maxHeartbeats 2400000 in
private theorem obstruct_present {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (L : ℕ) (opts : L = 2622 ∨ L = 7000) (ker : ∀ r ∈ N, L ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ (if 8191 ∈ P then (if L = 7000 then 188 else 164) else (if L = 7000 then 361 else 349))/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, leafWeight u ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ L := by omega
  have lim : L ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542))) else
      if p = 1783 then 1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (4058624 / 4058622))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (4058624 / 4058622)) else
      if p = 7927 then 7928 / 7927 * (4058624 / 4058622) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (8387072 / 8387070)) else 1) else
      if p = 16381 then 16382 / 16381 * (8387072 / 8387070) else
      if p = 228223 then 228224 / 228223 * (29212544 / 29212542) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542))) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (4058624 / 4058622))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (4058624 / 4058622)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (4058624 / 4058622) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (8387072 / 8387070)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (8387072 / 8387070) := by rw [hβ]; norm_num
  have b228223 : β 228223 = 228224 / 228223 * (29212544 / 29212542) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 228223 → c ≠ 131071 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e228223 e131071 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e228223, if_neg e131071, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; rcases opts with rfl|rfl <;> norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; rcases opts with rfl|rfl <;> norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; rcases opts with rfl|rfl <;> norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e228223 : p = 228223
    · subst e228223; rw [b228223]; norm_num
    by_cases e131071 : p = 131071
    · subst e131071; rw [b131071]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e228223 e131071 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_adjusted hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; rcases opts with rfl|rfl <;> norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; rcases opts with rfl|rfl <;> norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*L-1) (by omega) hge (hB p hp).2 (by rcases opts with rfl|rfl <;> norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      rw [b1783]
      rcases shift1783 (hP p hp).1 hd
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd) with rfl | hge
      · rw [b228223]; norm_num
      · exact step_ge (t := 456447) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e228223 : c = 228223
    · subst e228223
      have hge := shift228223 (hP p hp).1 hd (hmin2100 p hp 228223 (by norm_num) hmin)
      rw [b228223]
      exact step_ge (t := 29212543) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131071 : c = 131071
    · subst e131071
      have hge := shift131071 (hP p hp).1 hd (hmin2100 p hp 131071 (by norm_num) hmin)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge := shift7927 (hP p hp).1 hd (hmin2100 p hp 7927 (by norm_num) hmin)
      rw [b7927]
      exact step_ge (t := 4058623) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 8387071 ≤ p := shift16381 (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 8387071) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e228223 e131071 e127) hne
  · rw [b3, b7, b31, b127]; rcases opts with rfl|rfl <;> norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
    have m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    rcases opts with rfl|rfl <;> by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith



set_option maxHeartbeats 600000 in
private theorem kernel_floor {S : Finset ℕ} (hcard : 9 ≤ S.card)
    (hadm : ∀ p ∈ S, S.card + 3 ≤ p)
    (hprod : ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097)
    (hF : 65537 ∈ S) (h463 : 84589 ∈ S) {p : ℕ} (hp : p ∈ S) : 7596 ≤ p := by
  by_contra! hlt
  have hpF : p ≠ 65537 := by omega
  have hp463 : p ≠ 84589 := by omega
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / (z - 2 - S.card)
  have hcardq : (9 : ℚ) ≤ S.card := by exact_mod_cast hcard
  have hpos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have hle : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hadm z hz
    linarith
  have hone (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    dsimp [f]
    rw [one_le_div (hpos z hz)]
    linarith
  have sub : ({p, 65537, 84589} : Finset ℕ) ⊆ S :=
    insert_subset hp (insert_subset hF (singleton_subset_iff.mpr h463))
  have hh := (prod_le_prod_of_subset_of_one_le (f := f) sub
    (fun z hz => zero_le_one.trans (hone z (sub hz))) (fun z hz _ => hone z hz)).trans hprod
  rw [prod_insert (by simpa only [mem_insert, mem_singleton, not_or] using And.intro hpF hp463),
    prod_insert (by decide : (65537 : ℕ) ∉ ({84589} : Finset ℕ)), prod_singleton] at hh
  have hpq : (p : ℚ) ≤ 7596 := by exact_mod_cast hlt.le
  have hb : (7597 : ℚ) / 7585 ≤ f p := by
    dsimp [f]
    rw [le_div_iff₀ (hpos p hp)]
    linarith
  have hbF : (65538 : ℚ) / 65526 ≤ f 65537 := by
    dsimp [f]
    have hden : 0 < (65537 : ℚ) - 2 - S.card := by
      simpa only [Nat.cast_ofNat] using hpos 65537 hF
    rw [le_div_iff₀ hden]
    norm_num
    linarith
  have hb463 : (84590 : ℚ) / 84578 ≤ f 84589 := by
    dsimp [f]
    have hden : 0 < (84589 : ℚ) - 2 - S.card := by
      simpa only [Nat.cast_ofNat] using hpos 84589 h463
    rw [le_div_iff₀ hden]
    norm_num
    linarith
  have ht := mul_le_mul hb (mul_le_mul hbF hb463 (by positivity)
    (zero_le_one.trans (hone 65537 hF))) (by positivity)
    (zero_le_one.trans (hone p hp))
  have bad := ht.trans hh
  norm_num at bad

set_option maxHeartbeats 1500000 in
private theorem smooth_bound {S : Finset ℕ}
    (hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card + 3 ≤ p)
    (hprod : ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097)
    (hseeds : seeds ⊆ S) (hsize : 9 ≤ S.card)
    (hfloor : ∀ p ∈ S, 7596 ≤ p) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) :
    ∑ u ∈ U, leafWeight u ≤ 188 / 1000000 := by
  let c : ℚ := 4 / 3 * (7866 / 7862)
  have hc : 0 ≤ c := by norm_num [c]
  have hB : ({65537} : Finset ℕ) ⊆ S := (by decide : ({65537} : Finset ℕ) ⊆ seeds).trans hseeds
  have hbase (V : Finset ℕ)
      (hV : ∀ u ∈ V, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) :
      ∑ u ∈ V, usualWeight u ≤ c * ((∏ p ∈ S, (p : ℚ) / (p - 1)) - 1) -
        (c / 65537 - 2 / (3 * 65537 - 2)) := by
    have hs := KernelRestriction.discounted_sum
      (fun p hp => ⟨(hNS p hp).1, le_trans (by decide) (hfloor p hp)⟩)
      hB (by decide) V hV
    simpa only [sum_singleton, Nat.cast_ofNat, usualWeight, c] using hs
  have hsum : ∑ u ∈ U, leafWeight u ≤ ∑ u ∈ U, usualWeight u := sum_le_sum (fun u _ => weight_le u)
  by_cases hlarge : 10 ≤ S.card
  · have heuler : (∏ p ∈ S, (p : ℚ) / (p - 1)) - 1 ≤ 4 / (2097 * 13) := by
      apply (euler_bound (fun p hp => (hNS p hp).2.2) hprod).trans
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      have hq : (10 : ℚ) ≤ S.card := by exact_mod_cast hlarge
      linarith
    have hnum : c * (4 / (2097 * 13)) - (c / 65537 - 2 / (3 * 65537 - 2)) ≤
        188 / 1000000 := by decide +kernel
    exact hsum.trans ((hbase U hU).trans ((sub_le_sub_right
      (mul_le_mul_of_nonneg_left heuler hc) _).trans hnum))
  · have hdiff : ¬ S ⊆ seeds := by
      intro sub
      have hle := card_le_card sub
      rw [show seeds.card = 8 by decide] at hle
      omega
    obtain ⟨r, hrS, hr⟩ := not_subset.mp hdiff
    have hsub : insert r seeds ⊆ S := insert_subset hrS hseeds
    have heq : insert r seeds = S := eq_of_subset_of_card_le hsub
      (by rw [card_insert_of_notMem hr, show seeds.card = 8 by decide]; omega)
    have hrp := (hNS r hrS).1
    have hlo := hfloor r hrS
    have hl : (7596 : ℚ) ≤ r := by exact_mod_cast hlo
    let E : ℚ := ∏ p ∈ seeds, (p : ℚ) / (p - 1)
    have hE : 0 ≤ E := by decide +kernel
    let F : ℚ := c / 65537 - 2 / (3 * 65537 - 2)
    have euler : (∏ p ∈ S, (p : ℚ) / (p - 1)) = r / ((r : ℚ) - 1) * E := by
      rw [← heq, prod_insert hr]
    have ratios (t : ℚ) (ht : 1 < t) (htr : t ≤ r) :
        c * ((∏ p ∈ S, (p : ℚ) / (p - 1)) - 1) - F ≤ c * (t / (t - 1) * E - 1) - F := by
      rw [euler]
      have hle : (r : ℚ) / (r - 1) ≤ t / (t - 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (mul_le_mul_of_nonneg_right hle hE) _) hc) _
    by_cases hhi : 8400 ≤ r
    · have hb : c * (8400 / (8400 - 1) * E - 1) - F ≤ 188 / 1000000 := by decide +kernel
      exact hsum.trans ((hbase U hU).trans ((ratios 8400 (by norm_num)
        (by exact_mod_cast hhi)).trans hb))
    have hh : (r : ℚ) < 8400 := by exact_mod_cast lt_of_not_ge hhi
    by_cases hm : r % 3 = 1
    · let V := insert r U
      have hV : ∀ u ∈ V, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · refine ⟨by omega, by omega, fun p hp hd => ?_⟩
          exact (Nat.prime_dvd_prime_iff_eq hp hrp).mp hd ▸ hrS
        · exact hU u hu
      have sub : U ⊆ V := subset_insert r U
      have weights := sum_le_sum_of_subset_of_nonneg (f := leafWeight) sub (fun u hu _ => by
        have hu0 := (hV u hu).1
        have hmem := (hV u hu).2.2 _ (Nat.minFac_prime (hV u hu).2.1) (Nat.minFac_dvd u)
        exact weight_nonneg ((by decide : 3 ≤ 7596).trans
          ((hfloor u.minFac hmem).trans (Nat.minFac_le (Nat.pos_of_ne_zero hu0)))))
      have hcompl : ∑ u ∈ V.erase r, leafWeight u ≤ ∑ u ∈ V.erase r, usualWeight u :=
        sum_le_sum (fun u _ => weight_le u)
      have hs : leafWeight r ≤ 160 / 1000000 := by
        rw [leafWeight, if_pos ⟨hrp, hlo, lt_of_not_ge hhi⟩]
        exact min_le_left _ _
      have hmin : (4 / 3 : ℚ) * (1 / ((r : ℚ) - 1)) ≤ usualWeight r := by
        rw [usualWeight, if_pos hm, ← mul_div_assoc, mul_one,
          div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have haux : c * ((∏ p ∈ S, (p : ℚ) / (p - 1)) - 1) - F -
          4 / 3 * (1 / ((r : ℚ) - 1)) + 160 / 1000000 ≤ 188 / 1000000 := by
        have hnum : c * (E - 1) - F + (c * E - 4 / 3) * (1 / 7595) +
            160 / 1000000 ≤ 188 / 1000000 := by decide +kernel
        have hpos : 0 ≤ c * E - 4 / 3 := by decide +kernel
        have hle : (1 : ℚ) / ((r : ℚ) - 1) ≤ 1 / 7595 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        rw [euler, show (r : ℚ) / (r - 1) = 1 + 1 / ((r : ℚ) - 1) by
          field_simp [show (r : ℚ) - 1 ≠ 0 by linarith]; ring]
        linarith only [mul_le_mul_of_nonneg_left hle hpos, hnum]
      have hmain := hbase V hV
      have hrV : r ∈ V := mem_insert_self _ _
      rw [← sum_erase_add V usualWeight hrV] at hmain
      rw [← sum_erase_add V leafWeight hrV] at weights
      dsimp only [F] at haux
      linarith only [haux, weights, hmain, hcompl, hs, hmin]
    · have hne : r ≠ 65537 := fun he => hr (he.symm ▸ (by decide : 65537 ∈ seeds))
      have hm' : r % 3 = 2 := by
        have hn : ¬ 3 ∣ r := fun h =>
          (by omega : 3 ≠ r) ((Nat.prime_dvd_prime_iff_eq (by decide) hrp).mp h)
        omega
      have hB' : ({r,65537} : Finset ℕ) ⊆ S := insert_subset hrS hB
      have hbad : ∀ u ∈ ({r,65537} : Finset ℕ), u % 3 = 2 := by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hm'
        · decide
      have hs := KernelRestriction.discounted_sum
        (fun p hp => ⟨(hNS p hp).1, le_trans (by decide) (hfloor p hp)⟩)
        hB' hbad U hU
      change (∑ u ∈ U, usualWeight u) ≤ c * ((∏ p ∈ S, (p : ℚ) / (p - 1)) - 1) -
        ∑ p ∈ ({r,65537} : Finset ℕ), (c / (p : ℚ) - 2 / (3 * (p : ℚ) - 2)) at hs
      rw [sum_insert (by simpa using hne), sum_singleton, Nat.cast_ofNat] at hs
      have hu : c / 8400 ≤ c / r := div_le_div_of_nonneg_left hc (by linarith) hh.le
      have hv : (2 : ℚ) / (3 * (r : ℚ) - 2) ≤ 2 / (3 * 7596 - 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hnum : c * (7596 / (7596 - 1) * E - 1) - F -
          (c / 8400 - 2 / (3 * 7596 - 2)) ≤ 188 / 1000000 := by decide +kernel
      have hrr := ratios 7596 (by norm_num) hl
      dsimp only [F] at hrr hnum
      linarith only [hsum, hs, hrr, hu, hv, hnum]

-- Compare abstract sets before evaluating the two finite certificates.
private theorem size_from_thickness {S T : Finset ℕ} (ht : T ⊆ S) (hcard : T.card = 8)
    (htop : (∏ p ∈ T, (1 + 5 / (p : ℚ))) ≤ 2501 / 2500)
    (hthick : 2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ))) : 9 ≤ S.card := by
  by_contra h
  have hle : S.card ≤ 8 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h)
  have heq : T = S := eq_of_subset_of_card_le ht (hle.trans hcard.ge)
  subst S
  exact (not_lt_of_ge htop) hthick

private theorem seeds_card : seeds.card = 8 := by decide +kernel

private theorem seeds_thin :
    (∏ p ∈ seeds, (1 + 5 / (p : ℚ))) ≤ 2501 / 2500 := by decide +kernel

set_option maxHeartbeats 1500000 in
private theorem impossible {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p)
    (hprod : ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 80 ≤ padicValNat 2 n)
    (h8191 : 8191 ∣ n ∧ ¬8191 ^ 2 ∣ n)
    (hcard7 : ¬(7927 ∣ n ∧ ¬7927 ^ 2 ∣ n) → S.card ≤ 7)
    (hseeds : seeds ⊆ S)
    (hthick : 2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ))) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 80).trans ha)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card + 3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1, hadm p hp⟩
  have hsize : 9 ≤ S.card := size_from_thickness hseeds seeds_card seeds_thin hthick
  have h7927 : 7927 ∣ n ∧ ¬7927 ^ 2 ∣ n :=
    Classical.not_not.mp (fun he => (Nat.not_le_of_lt (by decide : 7 < 9))
      (hsize.trans (hcard7 he)))
  have hlower : ∀ p ∈ S, 7596 ≤ p := fun p hp => kernel_floor hsize
    (fun q hq => (hadm q hq).2) hprod (hseeds (by decide)) (hseeds (by decide)) hp
  have hNb : ∀ p ∈ S, 2100 ≤ p := adm_ge_2100 hNS hprod
  have hY := adm_hY hNS hprod
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) :=
    hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hlt : q < 2100) :
      q ∈ P := (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have simple (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n ∧ ¬q ^ 2 ∣ n) : q ∈ P :=
    (hmem q).mpr ⟨hq, hq2, hd.1, fun hs => hd.2 ((hS q).mp hs).2.2⟩
  have m3 := mem 3 (by decide) (by decide) h3 (by decide)
  have m5 := mem 5 (by decide) (by decide) h5 (by decide)
  have m7 := mem 7 (by decide) (by decide) h7 (by decide)
  have m19 := mem 19 (by decide) (by decide) h19 (by decide)
  have m31 := mem 31 (by decide) (by decide) h31 (by decide)
  have m223 := mem 223 (by norm_num) (by decide) h223 (by decide)
  have m991 := mem 991 (by norm_num) (by decide) h991 (by decide)
  have m1783 := mem 1783 (by norm_num) (by decide) h1783 (by decide)
  have m7927 := simple 7927 (by norm_num) (by decide) h7927
  have m8191 := simple 8191 (by norm_num) (by decide) h8191
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have raw (q : ℕ) (hq : q ∈ P) (hlt : q < 1899) :
      q ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
    obtain ⟨hp, hne, hd, _⟩ := (hmem q).mp hq
    simpa only [mem_insert, mem_singleton, hne, false_or] using hsmall q hp hd hlt
  exact obstruct_present (m := padicValNat 2 n) (K := K) (K' := K') (N := S) (P := P)
    hP hNS hK hKr hKK1 hNb 7000 (Or.inr rfl) (fun p hp => le_trans (by decide) (hlower p hp)) raw
    (188 / 1000000) (by norm_num) (by simp [m8191])
    (smooth_bound hNS hprod hseeds hsize hlower) E
    ((by decide : 20 ≤ 80).trans ha) T3 T5
    (fun q hq hlt => by
      have hh := raw q hq (hlt.trans (by decide : 152 < 1899))
      simp only [mem_insert, mem_singleton] at hh
      clear * - hlt hh
      omega) m3 m5 m7 m19 m31 m223 m991 m1783 m7927 ((hmem 7927).mp m7927).2.2.2
    (fun h607 => by have hh := raw 607 h607 (by decide); norm_num at hh)

end OMA.Erdos1052H1Proof

open OMA.Erdos1052H1Proof in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1_H1_R1.H1 := by
  intro z
  refine ⟨0, ?_⟩
  intro n a h hnonsq S hS hadm hprod h3 h5 h7 h19 h31 huniv hsmall h223 h991 h1783
    ha80 hthick hcard3 ha32 h65537 h43 h8191 hcard10 hcard7 hz hzne hzmin ha3 ha7
    he65537 hd65537 hpS hep hdiv
  have hseeds := repeated_seeds h hS hadm hprod h5 h19 h65537 hsmall hd65537 hpS hdiv
  exact (impossible h hS hadm hprod h3 h5 h7 h19 h31 hsmall h223 h991 h1783
    ha80 h8191 hcard7 hseeds hthick).elim
