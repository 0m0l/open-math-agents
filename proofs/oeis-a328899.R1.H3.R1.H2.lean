import OMAReductions.R_oeis_a328899_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality


namespace RepRecord
open OMA.S_oeis_a328899

/- Verify a list of mutually coprime nontrivial blocks in one pass. -/
def audit : List ℕ → ℕ → Bool
  | [], _ => true
  | b::bs, acc => decide (1 < b) && decide (acc.Coprime b) && audit bs (acc*b)

private theorem grow {a b : ℕ} (ha : a ≠ 0) (hb : 1 < b) (hc : a.Coprime b) :
    a.primeFactors.card + 1 ≤ (a*b).primeFactors.card := by
  have hb' : b ≠ 0 := by omega
  have hdis := hc.disjoint_primeFactors
  rw [Nat.primeFactors_mul ha hb', Finset.card_union_of_disjoint hdis]
  have hm : b.minFac ∈ b.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),b.minFac_dvd,hb'⟩
  have := Finset.card_pos.mpr (show b.primeFactors.Nonempty from ⟨_,hm⟩)
  omega

private theorem gain (bs : List ℕ) (a : ℕ) (ha : a ≠ 0) (hc : audit bs a = true) :
    a.primeFactors.card + bs.length ≤ (a*bs.prod).primeFactors.card := by
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
    simp only [audit, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hb,hab⟩,hrest⟩ := hc
    have hi := ih (a*b) (mul_ne_zero ha (by omega)) hrest
    have hg := grow ha hb hab
    simp only [List.length_cons, List.prod_cons, ← mul_assoc]
    omega

theorem lower_bound {N : ℕ} (hN : N ≠ 0) (bs : List ℕ) (hc : audit bs 1 = true)
    (hd : bs.prod ∣ N) : bs.length ≤ N.primeFactors.card := by
  have hg := gain bs 1 (by decide) hc
  simp only [Nat.primeFactors_one, Finset.card_empty, Nat.zero_add, one_mul] at hg
  exact hg.trans (Finset.card_le_card (fun p h => Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors h,(Nat.dvd_of_mem_primeFactors h).trans hd,hN⟩))

end RepRecord


namespace RepRecord

private def modPowAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, a, e, acc =>
      modPowAux m fuel ((a * a) % m) (e / 2)
        (if e % 2 = 0 then acc else (acc * a) % m)

private theorem modPowAux_eq (m fuel a e acc : ℕ) (he : e < 2 ^ fuel) :
    modPowAux m fuel a e acc = (acc * a ^ e) % m := by
  induction fuel generalizing a e acc with
  | zero =>
      have he0 : e = 0 := Nat.lt_one_iff.mp he
      simp [modPowAux, he0]
  | succ fuel ih =>
      have hhalf : e / 2 < 2 ^ fuel := Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using he)
      rw [modPowAux, ih _ _ _ hhalf]
      have hbit := Nat.mod_lt e (by decide : 0 < 2)
      have hacc : (if e % 2 = 0 then acc else (acc * a) % m) ≡
          acc * a ^ (e % 2) [MOD m] := by
        by_cases hz : e % 2 = 0
        · simp [hz, Nat.ModEq]
        · have ho : e % 2 = 1 := by omega
          simpa [ho] using Nat.mod_modEq (acc * a) m
      have hmul := hacc.mul ((Nat.mod_modEq (a * a) m).pow (e / 2))
      have heq : acc * a ^ (e % 2) * (a * a) ^ (e / 2) = acc * a ^ e := by
        rw [mul_assoc, ← pow_two, ← pow_mul, ← pow_add, Nat.mod_add_div]
      exact hmul.trans (heq ▸ Nat.ModEq.refl _)

/- Modular exponentiation by repeated squaring, with one iteration per exponent bit. -/
def modPow (m a e fuel : ℕ) : ℕ := modPowAux m fuel (a % m) e 1

theorem modPow_eq (m a e fuel : ℕ) (he : e < 2 ^ fuel) :
    modPow m a e fuel = a ^ e % m := by
  rw [modPow, modPowAux_eq m fuel (a % m) e 1 he, one_mul]
  exact (Nat.mod_modEq a m).pow e

/- Check a base-two Fermat witness, where `fuel` bounds the bit length of `b - 1`. -/
def fermatCert (b fuel : ℕ) : Bool :=
  decide (2 < b) && decide (b - 1 < 2 ^ fuel) && (modPow b 2 (b - 1) fuel != 1)

theorem not_prime_of_fermat_cert {b fuel : ℕ} (cert : fermatCert b fuel = true) :
    ¬ b.Prime := by
  simp only [fermatCert, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at cert
  obtain ⟨⟨hb, hfuel⟩, hresidue⟩ := cert
  intro hp
  apply hresidue
  rw [modPow_eq b 2 (b - 1) fuel hfuel]
  have hc : Nat.Coprime 2 b := (hp.coprime_iff_not_dvd.mpr
    (fun hd ↦ Nat.not_le_of_gt hb (Nat.le_of_dvd (by decide) hd))).symm
  have hmod : 2 ^ (b - 1) % b = 1 % b := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  exact hmod.trans (Nat.mod_eq_of_lt (by omega : 1 < b))

end RepRecord


namespace RepRecord

open OMA.S_oeis_a328899
open scoped Classical

/- The number of distinct prime factors of the repunit at index `k`. -/
def repunitOmega (k : ℕ) : ℕ := (repunit k).primeFactors.card

/- The number of record indices strictly below `n`. -/
noncomputable def recordCount (n : ℕ) : ℕ := Nat.count IsRecord n

end RepRecord


namespace RepRecord


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem lucas_residue {p a e fuel : ℕ} (hp : 1 < p) (hf : e < 2 ^ fuel) :
    modPow p a e fuel = 1 ↔ (a : ZMod p) ^ e = 1 := by
  rw [modPow_eq _ _ _ _ hf]
  simpa only [Nat.cast_pow, Nat.cast_one, Nat.ModEq, Nat.mod_eq_of_lt hp] using
    (ZMod.natCast_eq_natCast_iff (a ^ e) 1 p).symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_dvd_of_factor_list {q : ℕ} (hq : q.Prime) (bs : List (ℕ × ℕ))
    (hpr : ∀ t ∈ bs, t.1.Prime)
    (hd : q ∣ (bs.map fun (p, m) => p ^ m).prod) : ∃ m, (q, m) ∈ bs := by
  obtain ⟨v, hv, hqv⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain ⟨⟨p, m⟩, hm, rfl⟩ := List.mem_map.mp hv
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq (hpr _ hm)).mp (hq.dvd_of_dvd_pow hqv)
  exact ⟨m, hqp ▸ hm⟩

/- Verify a Lucas primality certificate using a factored predecessor and modular powers. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prime_of_lucas_certificate {p : ℕ} (a fuel : ℕ) (bs : List (ℕ × ℕ))
    (hpr : ∀ t ∈ bs, t.1.Prime)
    (hf : p - 1 < 2 ^ fuel) (hp : 1 < p)
    (hprod : (bs.map fun (q, m) => q ^ m).prod = p - 1)
    (hone : modPow p a (p - 1) fuel = 1)
    (hnot : bs.all (fun (q, _) => modPow p a ((p - 1) / q) fuel != 1) = true) : p.Prime := by
  apply lucas_primality p (a : ZMod p) ((lucas_residue hp hf).mp hone)
  intro q hq hd
  obtain ⟨m, hm⟩ := prime_dvd_of_factor_list hq bs hpr (hprod ▸ hd)
  have hn : modPow p a ((p - 1) / q) fuel ≠ 1 :=
    bne_iff_ne.mp (List.all_eq_true.mp hnot (q, m) hm)
  exact fun h => hn ((lucas_residue hp ((Nat.div_le_self _ _).trans_lt hf)).mpr h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_9999999900000001 : Nat.Prime 9999999900000001 := by
  apply prime_of_lucas_certificate 7 54 [(2, 8), (3, 2), (5, 8), (11, 1), (73, 1), (101, 1), (137, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_30252491 : Nat.Prime 30252491 := by
  apply prime_of_lucas_certificate 6 25 [(2, 1), (5, 1), (47, 1), (191, 1), (337, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_174091288547375684131 : Nat.Prime 174091288547375684131 := by
  apply prime_of_lucas_certificate 10 68 [(2, 1), (3, 1), (5, 1), (197233, 1), (972557, 1), (30252491, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · norm_num1
    · norm_num1
    · exact prime_30252491
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_19721061166646717498359681 : Nat.Prime 19721061166646717498359681 := by
  apply prime_of_lucas_certificate 11 85 [(2, 7), (3, 1), (5, 1), (59, 1), (174091288547375684131, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_174091288547375684131
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_1092479 : Nat.Prime 1092479 := by
  apply prime_of_lucas_certificate 11 21 [(2, 1), (546239, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · decide +kernel
    · norm_num1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_53566430329 : Nat.Prime 53566430329 := by
  apply prime_of_lucas_certificate 35 36 [(2, 3), (3, 3), (227, 1), (1092479, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_1092479
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_6963635942771 : Nat.Prime 6963635942771 := by
  apply prime_of_lucas_certificate 2 43 [(2, 1), (5, 1), (13, 1), (53566430329, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_53566430329
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_127522001020150503761 : Nat.Prime 127522001020150503761 := by
  apply prime_of_lucas_certificate 3 67 [(2, 4), (5, 1), (7, 1), (53, 1), (617, 1), (6963635942771, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_6963635942771
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_1220347 : Nat.Prime 1220347 := by
  apply prime_of_lucas_certificate 12 21 [(2, 1), (3, 9), (31, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_34169717 : Nat.Prime 34169717 := by
  apply prime_of_lucas_certificate 2 26 [(2, 2), (7, 1), (1220347, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_1220347
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_213907579309 : Nat.Prime 213907579309 := by
  apply prime_of_lucas_certificate 2 38 [(2, 2), (3, 2), (61, 1), (173, 1), (563051, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · norm_num1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_1900381976777332243781 : Nat.Prime 1900381976777332243781 := by
  apply prime_of_lucas_certificate 2 71 [(2, 2), (5, 1), (13, 1), (34169717, 1), (213907579309, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_34169717
    · exact prime_213907579309
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_2833843 : Nat.Prime 2833843 := by
  apply prime_of_lucas_certificate 2 22 [(2, 1), (3, 1), (11, 1), (42937, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · norm_num1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_900900900900990990990991 : Nat.Prime 900900900900990990990991 := by
  apply prime_of_lucas_certificate 17 80 [(2, 1), (3, 3), (5, 1), (7, 2), (11, 1), (13, 1), (101, 1), (9901, 1), (168037, 1), (2833843, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · norm_num1
    · norm_num1
    · exact prime_2833843
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_52189481 : Nat.Prime 52189481 := by
  apply prime_of_lucas_certificate 6 26 [(2, 3), (5, 1), (7, 1), (186391, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · norm_num1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prime_440334654777631 : Nat.Prime 440334654777631 := by
  apply prime_of_lucas_certificate 11 49 [(2, 1), (3, 3), (5, 1), (31249, 1), (52189481, 1)]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · norm_num1
    · exact prime_52189481
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/- Large factors whose exact primality is needed to bound the record prefix. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def prefixCertifiedPrimes : List ℕ := [440334654777631, 9999999900000001, 127522001020150503761, 1900381976777332243781, 900900900900990990990991, 19721061166646717498359681]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefixCertifiedPrimes_prime {p : ℕ} (hp : p ∈ prefixCertifiedPrimes) : p.Prime := by
  simp only [prefixCertifiedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_440334654777631
  · exact prime_9999999900000001
  · exact prime_127522001020150503761
  · exact prime_1900381976777332243781
  · exact prime_900900900900990990990991
  · exact prime_19721061166646717498359681

end RepRecord


namespace RepRecord

open OMA.S_oeis_a328899
open scoped Classical


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def prefixFactorData : List (List (ℕ × ℕ)) := [
  [],
  [], -- 1
  [(11, 1)], -- 2
  [(3, 1), (37, 1)], -- 3
  [(11, 1), (101, 1)], -- 4
  [(41, 1), (271, 1)], -- 5
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1)], -- 6
  [(239, 1), (4649, 1)], -- 7
  [(11, 1), (73, 1), (101, 1), (137, 1)], -- 8
  [(3, 2), (37, 1), (333667, 1)], -- 9
  [(11, 1), (41, 1), (271, 1), (9091, 1)], -- 10
  [(21649, 1), (513239, 1)], -- 11
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (101, 1), (9901, 1)], -- 12
  [(53, 1), (79, 1), (265371653, 1)], -- 13
  [(11, 1), (239, 1), (4649, 1), (909091, 1)], -- 14
  [(3, 1), (31, 1), (37, 1), (41, 1), (271, 1), (2906161, 1)], -- 15
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (5882353, 1)], -- 16
  [(2071723, 1), (5363222357, 1)], -- 17
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (52579, 1), (333667, 1)], -- 18
  [(1111111111111111111, 1)], -- 19
  [(11, 1), (41, 1), (101, 1), (271, 1), (3541, 1), (9091, 1), (27961, 1)], -- 20
  [(3, 1), (37, 1), (43, 1), (239, 1), (1933, 1), (4649, 1), (10838689, 1)], -- 21
  [(11, 2), (23, 1), (4093, 1), (8779, 1), (21649, 1), (513239, 1)], -- 22
  [(11111111111111111111111, 1)], -- 23
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (73, 1), (101, 1), (137, 1), (9901, 1), (99990001, 1)], -- 24
  [(41, 1), (271, 1), (21401, 1), (25601, 1), (182521213001, 1)], -- 25
  [(11, 1), (53, 1), (79, 1), (859, 1), (265371653, 1), (1058313049, 1)], -- 26
  [(3, 3), (37, 1), (757, 1), (333667, 1), (440334654777631, 1)], -- 27
  [(11, 1), (29, 1), (101, 1), (239, 1), (281, 1), (4649, 1), (909091, 1), (121499449, 1)], -- 28
  [(3191, 1), (16763, 1), (43037, 1), (62003, 1), (77843839397, 1)], -- 29
  [(3, 1), (7, 1), (11, 1), (13, 1), (31, 1), (37, 1), (41, 1), (211, 1), (241, 1), (271, 1), (2161, 1), (9091, 1), (2906161, 1)], -- 30
  [(2791, 1), (6943319, 1), (57336415063790604359, 1)], -- 31
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (69857, 1), (5882353, 1)], -- 32
  [(3, 1), (37, 1), (67, 1), (21649, 1), (513239, 1), (1344628210313298373, 1)], -- 33
  [(11, 1), (103, 1), (4013, 1), (2071723, 1), (5363222357, 1), (21993833369, 1)], -- 34
  [(41, 1), (71, 1), (239, 1), (271, 1), (4649, 1), (123551, 1), (102598800232111471, 1)], -- 35
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (101, 1), (9901, 1), (52579, 1), (333667, 1), (999999000001, 1)], -- 36
  [(2028119, 1), (247629013, 1), (2212394296770203368013, 1)], -- 37
  [(11, 1), (909090909090909091, 1), (1111111111111111111, 1)], -- 38
  [(3, 1), (37, 1), (53, 1), (79, 1), (265371653, 1), (900900900900990990990991, 1)], -- 39
  [(11, 1), (41, 1), (73, 1), (101, 1), (137, 1), (271, 1), (3541, 1), (9091, 1), (27961, 1), (1676321, 1), (5964848081, 1)], -- 40
  [(83, 1), (1231, 1), (538987, 1), (201763709900322803748657942361, 1)], -- 41
  [(3, 1), (7, 2), (11, 1), (13, 1), (37, 1), (43, 1), (127, 1), (239, 1), (1933, 1), (2689, 1), (4649, 1), (459691, 1), (909091, 1), (10838689, 1)], -- 42
  [(173, 1), (1527791, 1), (4203852214522105994074156592890477, 1)], -- 43
  [(11, 2), (23, 1), (89, 1), (101, 1), (4093, 1), (8779, 1), (21649, 1), (513239, 1), (1052788969, 1), (1056689261, 1)], -- 44
  [(3, 2), (31, 1), (37, 1), (41, 1), (271, 1), (238681, 1), (333667, 1), (2906161, 1), (4185502830133110721, 1)], -- 45
  [(11, 1), (47, 1), (139, 1), (2531, 1), (549797184491917, 1), (11111111111111111111111, 1)], -- 46
  [(35121409, 1), (316362908763458525001406154038726382279, 1)], -- 47
  [(3, 1), (7, 1), (11, 1), (13, 1), (17, 1), (37, 1), (73, 1), (101, 1), (137, 1), (9901, 1), (5882353, 1), (99990001, 1), (9999999900000001, 1)], -- 48
  [(239, 1), (4649, 1), (505885997, 1), (1976730144598190963568023014679333, 1)], -- 49
  [(11, 1), (41, 1), (251, 1), (271, 1), (5051, 1), (9091, 1), (21401, 1), (25601, 1), (182521213001, 1), (78875943472201, 1)], -- 50
  [(3, 1), (37, 1), (613, 1), (210631, 1), (2071723, 1), (52986961, 1), (5363222357, 1), (13168164561429877, 1)], -- 51
  [(11, 1), (53, 1), (79, 1), (101, 1), (521, 1), (859, 1), (265371653, 1), (1058313049, 1), (1900381976777332243781, 1)], -- 52
  [(107, 1), (1659431, 1), (62576967597282605945326429569432422392093283, 1)], -- 53
  [(3, 3), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (757, 1), (52579, 1), (333667, 1), (70541929, 1), (14175966169, 1), (440334654777631, 1)], -- 54
  [(41, 1), (271, 1), (1321, 1), (21649, 1), (62921, 1), (513239, 1), (83251631, 1), (1300635692678058358830121, 1)], -- 55
  [(11, 1), (29, 1), (73, 1), (101, 1), (137, 1), (239, 1), (281, 1), (4649, 1), (7841, 1), (909091, 1), (121499449, 1), (127522001020150503761, 1)], -- 56
  [(3, 1), (37, 1), (21319, 1), (1111111111111111111, 1), (42258121905384910220507105914489, 1)], -- 57
  [(11, 1), (59, 1), (3191, 1), (16763, 1), (43037, 1), (62003, 1), (77843839397, 1), (154083204930662557781201849, 1)], -- 58
  [(2559647034361, 1), (4340876285657460212144534289928559826755746751, 1)], -- 59
  [(3, 1), (7, 1), (11, 1), (13, 1), (31, 1), (37, 1), (41, 1), (61, 1), (101, 1), (211, 1), (241, 1), (271, 1), (2161, 1), (3541, 1), (9091, 1), (9901, 1), (27961, 1), (2906161, 1), (4188901, 1), (39526741, 1)], -- 60
  [(733, 1), (4637, 1), (329401, 1), (974293, 1), (1018595901689638200825796208770072767996587, 1)], -- 61
  [(11, 1), (2791, 1), (6943319, 1), (57336415063790604359, 1), (909090909090909090909090909091, 1)], -- 62
  [(3, 2), (37, 1), (43, 1), (239, 1), (1933, 1), (4649, 1), (10837, 1), (23311, 1), (45613, 1), (333667, 1), (10838689, 1), (45121231, 1), (1921436048294281, 1)], -- 63
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (19841, 1), (69857, 1), (976193, 1), (5882353, 1), (6187457, 1), (834427406578561, 1)], -- 64
  [(41, 1), (53, 1), (79, 1), (271, 1), (265371653, 1), (900009000090090900909009099090990909909999099991, 1)], -- 65
  [(3, 1), (7, 1), (11, 2), (13, 1), (23, 1), (37, 1), (67, 1), (4093, 1), (8779, 1), (21649, 1), (513239, 1), (599144041, 1), (183411838171, 1), (1344628210313298373, 1)], -- 66
  [(493121, 1), (2253222051202668535939680344400484082225480381308261280925191, 1)], -- 67
  [(11, 1), (101, 1), (103, 1), (4013, 1), (2071723, 1), (5363222357, 1), (21993833369, 1), (99009900990099009900990099009901, 1)], -- 68
  [(3, 1), (37, 1), (277, 1), (11111111111111111111111, 1), (325234982274693466029209353758090220184083, 1)], -- 69
  [(11, 1), (41, 1), (71, 1), (239, 1), (271, 1), (4649, 1), (9091, 1), (123551, 1), (909091, 1), (4147571, 1), (102598800232111471, 1), (265212793249617641, 1)], -- 70
  [(11111111111111111111111111111111111111111111111111111111111111111111111, 1)], -- 71
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (73, 1), (101, 1), (137, 1), (3169, 1), (9901, 1), (52579, 1), (98641, 1), (333667, 1), (99990001, 1), (999999000001, 1), (3199044596370769, 1)], -- 72
  [(1111111111111111111111111111111111111111111111111111111111111111111111111, 1)], -- 73
  [(11, 1), (7253, 1), (2028119, 1), (247629013, 1), (2212394296770203368013, 1), (125339984708521865560332401639447, 1)], -- 74
  [(3, 1), (31, 1), (37, 1), (41, 1), (151, 1), (271, 1), (4201, 1), (21401, 1), (25601, 1), (2906161, 1), (182521213001, 1), (15763985553739191709164170940063151, 1)], -- 75
  [(11, 1), (101, 1), (909090909090909091, 1), (1111111111111111111, 1), (990099009900990099009900990099009901, 1)], -- 76
  [(239, 1), (4649, 1), (5237, 1), (21649, 1), (42043, 1), (513239, 1), (29920507, 1), (136614668576002329371496447555915740910181043, 1)], -- 77
  [(3, 1), (7, 1), (11, 1), (13, 2), (37, 1), (53, 1), (79, 1), (157, 1), (859, 1), (6397, 1), (216451, 1), (265371653, 1), (1058313049, 1), (388847808493, 1), (900900900900990990990991, 1)], -- 78
  [(317, 1), (6163, 1), (10271, 1), (307627, 1), (179998498007192867978127821006182312868256693827421272815886173, 1)], -- 79
  [(11, 1), (17, 1), (41, 1), (73, 1), (101, 1), (137, 1), (271, 1), (3541, 1), (9091, 1), (27961, 1), (1676321, 1), (5070721, 1), (5882353, 1), (5964848081, 1), (19721061166646717498359681, 1)], -- 80
  [(3, 4), (37, 1), (163, 1), (757, 1), (9397, 1), (333667, 1), (2462401, 1), (440334654777631, 1), (88377789570983978556045513843723192150997, 1)], -- 81
  [(11, 1), (83, 1), (1231, 1), (538987, 1), (201763709900322803748657942361, 1), (9090909090909090909090909090909090909091, 1)], -- 82
  [(11111111111111111111111111111111111111111111111111111111111111111111111111111111111, 1)], -- 83
  [(3, 1), (7, 2), (11, 1), (13, 1), (29, 1), (37, 1), (43, 1), (101, 1), (127, 1), (239, 1), (281, 1), (1933, 1), (2689, 1), (4649, 1), (9901, 1), (226549, 1), (459691, 1), (909091, 1), (10838689, 1), (121499449, 1), (4458192223320340849, 1)] -- 84
]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prefixFactorData_length : prefixFactorData.length = 85 := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def prefixRow (k : Fin 85) : List (ℕ × ℕ) :=
  prefixFactorData[k.val]'(prefixFactorData_length.symm ▸ k.isLt)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def prefixBases (k : Fin 85) : List ℕ := (prefixRow k).map Prod.fst

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def largeBases : List ℕ :=
  (prefixFactorData.flatten.map Prod.fst).filter (10000 < ·)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem largeBases_coprime : largeBases.prod.Coprime ((10000 : ℕ).factorial) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem largeBase_coprime {k : Fin 85} {b : ℕ} (hb : b ∈ prefixBases k)
    (hlarge : 10000 < b) : b.Coprime ((10000 : ℕ).factorial) := by
  apply largeBases_coprime.of_dvd_left
  apply List.dvd_prod
  apply List.mem_filter.mpr
  refine ⟨?_, by simpa using hlarge⟩
  obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp hb
  exact List.mem_map.mpr ⟨term, List.mem_flatten.mpr ⟨prefixRow k, List.getElem_mem _, hterm⟩, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coprime_factor_count {b : ℕ} (hb : b ≠ 0)
    (hc : b.Coprime ((10000 : ℕ).factorial)) : b.primeFactors.card ≤ Nat.log 10001 b := by
  have hp : ∀ p ∈ b.primeFactors, 10001 ≤ p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_contra! h
    exact Nat.not_coprime_of_dvd_of_dvd hprime.one_lt (Nat.dvd_of_mem_primeFactors hp)
      (Nat.dvd_factorial hprime.pos (by omega : p ≤ 10000)) hc
  have hpow : 10001 ^ b.primeFactors.card ≤ b := by
    have hprod : 10001 ^ b.primeFactors.card ≤ ∏ p ∈ b.primeFactors, p := by
      simpa using Finset.prod_le_prod' (fun p hp' => hp p hp')
    exact hprod.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (Nat.prod_primeFactors_dvd b))
  by_contra! h
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 10001) b).not_ge
    ((pow_le_pow_right' (by decide : 1 ≤ (10001 : ℕ)) (Nat.succ_le_of_lt h)).trans hpow)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def blockUpper (b : ℕ) : ℕ :=
  if b ≤ 10000 ∨ b ∈ prefixCertifiedPrimes then 1 else Nat.log 10001 b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem blockUpper_sound {k : Fin 85} {b : ℕ} (hb : b ∈ prefixBases k)
    (hne : b ≠ 0) (hsmall : b ≤ 10000 → b.Prime) : b.primeFactors.card ≤ blockUpper b := by
  unfold blockUpper
  split
  · rename_i h
    have hp := h.elim hsmall prefixCertifiedPrimes_prime
    simp [hp]
  · rename_i h
    exact coprime_factor_count hne (largeBase_coprime hb (lt_of_not_ge (fun hle => h (Or.inl hle))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def factorProduct (bs : List (ℕ × ℕ)) : ℕ := (bs.map fun (b, e) => b ^ e).prod

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem factorProduct_upper (bs : List (ℕ × ℕ)) (hne : factorProduct bs ≠ 0)
    (h : ∀ b ∈ bs.map Prod.fst, b ≠ 0 → b.primeFactors.card ≤ blockUpper b) :
    (factorProduct bs).primeFactors.card ≤ (bs.map fun t => blockUpper t.1).sum := by
  induction bs with
  | nil => simp [factorProduct]
  | cons t bs ih =>
    obtain ⟨b, e⟩ := t
    simp only [factorProduct, List.map_cons, List.prod_cons, List.sum_cons] at hne ⊢
    obtain ⟨hpow, hprod⟩ := mul_ne_zero_iff.mp hne
    rw [Nat.primeFactors_mul hpow hprod]
    have hhead : (b ^ e).primeFactors.card ≤ blockUpper b := by
      cases e with
      | zero => simp
      | succ e =>
        rw [Nat.primeFactors_pow_succ]
        exact h b (by simp) (fun hb => hpow (by simp [hb]))
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hhead
      (ih hprod (fun q hq => h q (List.mem_cons_of_mem _ hq))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def prefixLower (k : Fin 85) : ℕ := (prefixBases k).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def prefixUpper (k : Fin 85) : ℕ := ((prefixRow k).map fun t => blockUpper t.1).sum

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def prefixBoundData : List (ℕ × ℕ) := [
  (0, 0), (0, 0), (1, 1), (2, 2), (2, 2), (2, 2), (5, 5), (2, 2), (4, 4), (3, 3),
  (4, 4), (2, 2), (7, 7), (3, 4), (4, 4), (6, 6), (6, 6), (2, 3), (8, 8), (1, 4),
  (7, 7), (7, 7), (6, 6), (1, 5), (10, 10), (5, 6), (6, 8), (5, 5), (8, 9), (5, 6),
  (13, 13), (3, 6), (11, 11), (6, 9), (6, 8), (7, 10), (11, 12), (3, 8), (3, 9), (6, 7),
  (11, 12), (4, 10), (14, 14), (3, 10), (10, 12), (9, 12), (6, 12), (2, 10), (13, 13), (4, 12),
  (10, 13), (8, 12), (9, 11), (3, 12), (12, 13), (8, 13), (12, 13), (5, 14), (8, 14), (2, 14),
  (20, 20), (5, 14), (5, 14), (13, 15), (15, 17), (6, 17), (14, 19), (2, 16), (8, 16), (5, 18),
  (12, 18), (1, 17), (17, 20), (1, 18), (6, 18), (12, 20), (5, 18), (8, 18), (15, 18), (5, 19),
  (15, 16), (9, 18), (6, 20), (1, 20), (21, 25)
]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def cachedBounds (k : ℕ) : ℕ × ℕ := prefixBoundData[k]?.getD (0, 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem cachedBounds_check : (List.finRange 85).all (fun k =>
    decide (cachedBounds k.val = (prefixLower k, prefixUpper k))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem cachedBounds_eq (k : Fin 85) :
    cachedBounds k.val = (prefixLower k, prefixUpper k) :=
  of_decide_eq_true (List.all_eq_true.mp cachedBounds_check k (List.mem_finRange k))

private abbrev rowValid (k : Fin 85) : Prop :=
  factorProduct (prefixRow k) = repunit k.val ∧ repunit k.val ≠ 0 ∧
  audit (prefixBases k) 1 = true ∧ repunit k.val % (prefixBases k).prod = 0 ∧
  (prefixBases k).all (fun b => if b ≤ 10000 then decide (2 ≤ b ∧ b.minFac = b) else true) = true

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prefixArithmetic_check : (List.finRange 85).all (fun k =>
    decide (k.val = 0 ∨ rowValid k)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prefixArithmetic (k : Fin 85) (hk : k.val ≠ 0) : rowValid k := by
  have h := List.all_eq_true.mp prefixArithmetic_check k (List.mem_finRange k)
  exact (of_decide_eq_true h : k.val = 0 ∨ rowValid k).resolve_left hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prefixBounds (k : Fin 85) (hk : 1 ≤ k.val) :
    prefixLower k ≤ repunitOmega k.val ∧ repunitOmega k.val ≤ prefixUpper k := by
  obtain ⟨hprod, hpos, haudit, hdvd, hsmall⟩ := prefixArithmetic k (by omega)
  constructor
  · exact lower_bound hpos _ haudit (Nat.dvd_of_mod_eq_zero hdvd)
  · unfold repunitOmega prefixUpper
    rw [← hprod]
    apply factorProduct_upper _ (hprod ▸ hpos)
    intro b hb hne
    apply blockUpper_sound hb hne
    intro hle
    exact Nat.prime_def_minFac.mpr (by simpa [hle] using List.all_eq_true.mp hsmall b hb)

/- All repunit record indices through 84, in increasing order. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def prefixRecords : List ℕ := [1, 2, 3, 6, 12, 18, 24, 30, 42, 60, 84]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def compareRecord (k : ℕ) : Bool :=
  if k ∈ prefixRecords then
    decide (1 ≤ k) && (List.range k).all (fun j =>
      decide (1 ≤ j → (cachedBounds j).2 < (cachedBounds k).1))
  else
    decide (k = 0) || prefixRecords.any (fun j =>
      decide (1 ≤ j ∧ j < k ∧ (cachedBounds k).2 ≤ (cachedBounds j).1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem prefixComparisons : (List.range 85).all compareRecord = true := by
  decide +kernel

/- The certified list agrees with the actual record predicate through index 84. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem isRecord_iff_mem_prefixRecords {k : ℕ} (hk : k < 85) :
    IsRecord k ↔ k ∈ prefixRecords := by
  let i : Fin 85 := ⟨k, hk⟩
  have hcomp := List.all_eq_true.mp prefixComparisons k (List.mem_range.mpr hk)
  by_cases hmem : k ∈ prefixRecords
  · simp only [compareRecord, hmem, if_true, Bool.and_eq_true, decide_eq_true_eq] at hcomp
    refine ⟨fun _ => hmem, fun _ => ⟨hcomp.1, ?_⟩⟩
    intro j hj hjk
    let u : Fin 85 := ⟨j, hjk.trans hk⟩
    have hjcmp := of_decide_eq_true (List.all_eq_true.mp hcomp.2 j (List.mem_range.mpr hjk)) hj
    rw [show j = u.val from rfl, cachedBounds_eq u, show k = i.val from rfl, cachedBounds_eq i]
      at hjcmp
    exact ((prefixBounds u hj).2.trans_lt hjcmp).trans_le (prefixBounds i hcomp.1).1
  · simp only [compareRecord, hmem, if_false, Bool.or_eq_true, decide_eq_true_eq] at hcomp
    refine ⟨fun h => False.elim ?_, fun h => False.elim (hmem h)⟩
    rcases hcomp with hz | hprev
    · exact (by decide : ¬ 1 ≤ (0 : ℕ)) (hz ▸ h.1)
    · obtain ⟨j, _, hc⟩ := List.any_eq_true.mp hprev
      obtain ⟨hj, hjk, hjcmp⟩ := of_decide_eq_true hc
      let u : Fin 85 := ⟨j, hjk.trans hk⟩
      rw [show j = u.val from rfl, cachedBounds_eq u, show k = i.val from rfl, cachedBounds_eq i]
        at hjcmp
      exact (((prefixBounds i h.1).2.trans hjcmp).trans (prefixBounds u hj).1).not_gt (h.2 j hj hjk)

/- Finite record counts through `85` can be computed from the certified record list. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem recordCount_prefix {k : ℕ} (hk : k ≤ 85) :
    recordCount k = Nat.count (fun n => n ∈ prefixRecords) k := by
  unfold recordCount
  apply le_antisymm <;> apply Nat.count_mono_left <;> intro n hn
  · exact (isRecord_iff_mem_prefixRecords (hn.trans_le hk)).mp
  · exact (isRecord_iff_mem_prefixRecords (hn.trans_le hk)).mpr

/- There are exactly eleven actual repunit records below 85. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem count_records_lt_85 : Nat.count IsRecord 85 = 11 := by
  change recordCount 85 = 11
  rw [recordCount_prefix (by decide)]
  decide +kernel

end RepRecord


open scoped BigOperators

namespace RepRecord
open OMA.S_oeis_a328899

private def stripProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun (p, e) => p ^ e).prod

private theorem stripProduct_card_le (factors : List (ℕ × ℕ))
    (hp : ∀ pe ∈ factors, (pe : ℕ × ℕ).1.Prime) (hn : stripProduct factors ≠ 0) :
    (stripProduct factors).primeFactors.card ≤ factors.length := by
  induction factors with
  | nil => simp [stripProduct]
  | cons pe rest ih =>
      have hprime := hp pe (List.mem_cons_self ..)
      change (pe.1 ^ pe.2 * stripProduct rest).primeFactors.card ≤ rest.length + 1
      change pe.1 ^ pe.2 * stripProduct rest ≠ 0 at hn
      have hl := left_ne_zero_of_mul hn
      have hr := right_ne_zero_of_mul hn
      have hrest := ih (fun v hv => hp v (List.mem_cons_of_mem _ hv)) hr
      rw [Nat.primeFactors_mul hl hr]
      have hbase : (pe.1 ^ pe.2).primeFactors.card ≤ 1 := by
        by_cases he : pe.2 = 0
        · simp [he]
        · rw [Nat.primeFactors_prime_pow he hprime, Finset.card_singleton]
      exact (Finset.card_union_le _ _).trans (by omega)

/- Check a factor removal certificate for the repunit at index `k`. -/
def checkStripped (multiple cutoff k : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  let n := repunit k
  let d := stripProduct factors
  let q := n / d
  factors.all (fun pe => @decide _ (Nat.decidablePrime' pe.1)) && decide (q * d = n) &&
    decide (q.gcd multiple = 1) && decide (factors.length < 159) &&
    decide (q < cutoff ^ (159 - factors.length))

/- A multiple of every prime up to `cutoff` detects all small prime divisors of the quotient. -/
theorem stripped_bound {multiple cutoff k : ℕ} {factors : List (ℕ × ℕ)}
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ cutoff → p ∣ multiple)
    (hcheck : checkStripped multiple cutoff k factors = true) :
    (repunit k).primeFactors.card < 159 := by
  let n := repunit k
  let d := stripProduct factors
  let q := n / d
  change (factors.all (fun pe => @decide _ (Nat.decidablePrime' pe.1)) && decide (q * d = n) &&
    decide (q.gcd multiple = 1) && decide (factors.length < 159) &&
    decide (q < cutoff ^ (159 - factors.length))) = true at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨hprime, hmul⟩, hgcd⟩, hlen⟩, hsize⟩ := hcheck
  change n.primeFactors.card < 159
  by_cases hn : n = 0
  · simp [hn]
  have hne : q * d ≠ 0 := hmul.symm ▸ hn
  have hq := left_ne_zero_of_mul hne
  have hd := right_ne_zero_of_mul hne
  have hdcard := stripProduct_card_le factors hprime hd
  change d.primeFactors.card ≤ factors.length at hdcard
  have hprod : cutoff ^ q.primeFactors.card ≤ q := by
    calc
      cutoff ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, cutoff := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p := by
        apply Finset.prod_le_prod'
        intro p hp
        by_contra! hpCut
        have hdiv := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
          (hsmall p (Nat.prime_of_mem_primeFactors hp) hpCut.le)
        rw [hgcd] at hdiv
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hdiv
      _ ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q)
  have hqcard : q.primeFactors.card < 159 - factors.length := by
    by_contra! hc
    have hcutoff : 1 ≤ cutoff := by
      by_contra! hzero
      have hc0 : cutoff = 0 := by omega
      rw [hc0, zero_pow (by omega)] at hsize
      exact Nat.not_lt_zero _ hsize
    exact (not_lt_of_ge ((pow_le_pow_right₀ hcutoff hc).trans hprod)) hsize
  rw [← hmul, Nat.primeFactors_mul hq hd]
  exact (Finset.card_union_le _ _).trans_lt (by omega)

/- Check consecutive indices, beginning at `start`. -/
def checkStrippedRows (multiple cutoff : ℕ) : ℕ → List (List (ℕ × ℕ)) → Bool
  | _, [] => true
  | k, factors :: rows => checkStripped multiple cutoff k factors &&
      checkStrippedRows multiple cutoff (k + 1) rows

theorem stripped_bound_of_rows {multiple cutoff : ℕ}
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ cutoff → p ∣ multiple)
    {start : ℕ} {rows : List (List (ℕ × ℕ))}
    (hrows : checkStrippedRows multiple cutoff start rows = true)
    {k : ℕ} (hk : start ≤ k) (hstop : k < start + rows.length) :
    (repunit k).primeFactors.card < 159 := by
  induction rows generalizing start with
  | nil => simp at hstop; omega
  | cons factors rows ih =>
      simp only [checkStrippedRows, Bool.and_eq_true] at hrows
      by_cases h : k = start
      · subst k
        exact stripped_bound hsmall hrows.1
      · exact ih hrows.2 (by omega) (by simp only [List.length_cons] at hstop; omega)

/- Check that each integer in a finite interval divides `multiple`. -/
def checkStrippedCoverage (multiple start count : ℕ) : Bool :=
  (List.range' start count).all (fun p => decide (multiple % p = 0))

theorem dvd_of_stripped_coverage {multiple start count p : ℕ}
    (hcheck : checkStrippedCoverage multiple start count = true)
    (hstart : start ≤ p) (hstop : p < start + count) : p ∣ multiple := by
  have h := List.all_eq_true.mp hcheck p (List.mem_range'_1.mpr ⟨hstart, hstop⟩)
  simpa [Nat.dvd_iff_mod_eq_zero] using h

end RepRecord


namespace RepRecord


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def strippedPrimeMultiple : ℕ := 3465491291225695180038116678552743309703409681700873547555672223328299522481269393362754275928061313385733557710669386861039952152922382156681557310056338212817181382028459239782200648083527384675822675421448077773370569995542567701130971007245209177142064913630846041932902754310037121465784570000868752466125867376524908691680249381018458050552231584982325897735225745665356783682177543408086329841666855316590070396928758283758225421001095886250248208646740070482522573568505991160765256520994646172719925332641710338934569443004867705969430842053939793190390640451723054932777734203060849878207669095527369619595533467596401618734934811755107807581225226320139266388473984282403937122914372335601130208124545433727427407339545773213104264016990731006749193077148571790662738270902454433902530676397933401934134788254337802196944527724452277794272639637595700735187854180252871860842052947178120211004466700093817461734883321009197940106856946462271384550163048144483645839111962323670309751019764987881197593846680893832492912059353262338847422247613230156114766208626879537005392514793979984015788685882359433710633464500000349577954520200610282231040500386894923787174826029263149594833206039548087888230503062312731425761142759874194868500928343917179390334426253929113556369698791714143405874409792172602463330982444230858602541876111969594861699719986403023121470851922745695243993147237143503010769358790307077311176915540563091307903606277493286539143018266399796879422504132491471481059377934657028133569730091410897453204188098835154022545681060386919851998871503874539048609298762567517915748865297933919323550287939815484863222968830139639644063968027609303833834211366926364881593526807029051040550838287844734856579541402163382325870174421839987669381603465157010604933721098592313234040142731213944680538328916848328308771958615673929743687293033592434335676036818941283608038955850558493029618940615567329861748743848506795835269500622559759244422820987581895110411092677582666767606101643387858399794854558352784610504699720417824556918009542119369438491296158559747107046491136743987562520810396211984962876971234025351744479597615709174184250581494278132300818629325400884670225466770175273195794952517918403925995223930811952004849436891849720877547868780303608503917571904870764956562223153933439969037901600065528699034422248962388583368485167279223914153691396145326420314013665297589064921393644667731585938205741007626463812311945361422089337035047459713953342424737751421155889419546738024641377239485091636004658755370004644109401575467646186462109132891336133112386767547896891107003182894019185660220761125443779381654145184594968881521714724212128458689585884039379058889590523404207461513968722463894208085345555363049915832519387173464900114706486418033466582513330701217442831835346204149673161705876387201286045798218651842884278239114049966147425734636153971806016315711100149264518774740608389203027898722375194149869192357049086769139053266090869969518657417888672405783611566197708615848881795972048210066062596380025699609187749795446437034580409842295227374355155475420863988096315339923666794177050443953961388503282765335342106415031382702272698057537760304637949716590239739081178147997804221347641734131969644400550139710328790754643958230123835211038193252369159284585978958402068036269362808271391086501199913976736802745272290486387301735468769036162088028930764264565550488479829129593294529666578584786429246752849833066897598601827664348617241404144205121208936611614972183145034504974937919560185611993777802169093570550185447891712485386905364260604390479421450945349849106713733414715045688375638015675493235158749260574373551497834533045415018847128163337545476243953918585363483014590799807357737589157501634483556484159851382126491045493000344202742189648720616102930745134901012704146726568829625184969640275767831308810973375193089825655345544674211462632215214767261735324914425766949050149557351979300076531126231182704791670904708694335502606984569075459174069831737675327826194478478256491043705506307023856898789110509130197751842401747706899964871975469252385394478009106677645581303428415917495943293589953635475945297666813822244158544826641022543530307936856258886675587297842184920629859951940034924290023384391831171503012634187824300380830521448686154591349220934183518298432841974722028146316817401410564283636683321688514025221023474389460023756821995826715489947079956879800929896613858075140859314539611791652182916943271516393764572294199637147291776944365224479527225529368395391438514422756415101064931598601401574618850755247046653485805984662643976346727540857146973293573760757462254512780398869045717546628397919646545684547210499613391037601170186073431603318957980935407741308195499744639983608471888433001026771766579437618125521734580087954699950046787658980170412663386096827229469426847314500725647257311369715018071421948923121194836751814049580949757512087619670770893158609580390913346988385481458864663375960041219863166970642577330630355769414565684558324678848045335335987034919691345943244567060937458105901251694105503733552636674731440368581784583294252822913670448347377229789005404812090016737663730621028390509379587858107698631682086095349670610700308592187982855537679295300984425078676921122062596224143012936300160605368640034776486076128196711965032559662777682549710296925275961276328884265177913691433875013826337048868845191250219521616521320119041438898741923614259346952720017554637491332316451333054939528499829612932094606993559826756295443988503674348369240978306639036547499055066823540085990093664705427911676219757458113008422193940870402677125605145816645038804872053676531489485394709606168555288180228996263445659857285931755591941107754957223764502371559011029582315168149774306732911637167040539711087413763762634649516463926525610913045706369341015852588234913804273682353461232406276984806310921099953882169676938198838925691740716340276060061220007334619823896174225045427487572618667907605345361729204031074246840157302168941405499690299363469993019721692916221630566474898475024686456896441299713922442307427202009052448101704766481485897932500341844700174034764189017989712878535483812469393879735900330270787470083702122691718429926880583635991819307175045813167163865247257209661180172008520556462588186919840731319547632290489662425205568022983719674628492406038309012620897867044275388407931761567345998733380001088514924700789072825927208840075102939197499926151556121318400000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage1 :
    checkStrippedCoverage strippedPrimeMultiple 1 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage2 :
    checkStrippedCoverage strippedPrimeMultiple 1001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage3 :
    checkStrippedCoverage strippedPrimeMultiple 2001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage4 :
    checkStrippedCoverage strippedPrimeMultiple 3001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage5 :
    checkStrippedCoverage strippedPrimeMultiple 4001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage6 :
    checkStrippedCoverage strippedPrimeMultiple 5001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage7 :
    checkStrippedCoverage strippedPrimeMultiple 6001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage8 :
    checkStrippedCoverage strippedPrimeMultiple 7001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage9 :
    checkStrippedCoverage strippedPrimeMultiple 8001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage10 :
    checkStrippedCoverage strippedPrimeMultiple 9001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage11 :
    checkStrippedCoverage strippedPrimeMultiple 10001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage12 :
    checkStrippedCoverage strippedPrimeMultiple 11001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage13 :
    checkStrippedCoverage strippedPrimeMultiple 12001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage14 :
    checkStrippedCoverage strippedPrimeMultiple 13001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem coverage15 :
    checkStrippedCoverage strippedPrimeMultiple 14001 1000 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dvd_strippedPrimeMultiple (p : ℕ) (hp : p.Prime) (hcut : p ≤ 15000) :
    p ∣ strippedPrimeMultiple := by
  have hlo := hp.pos
  by_cases h1 : p ≤ 1000
  · exact dvd_of_stripped_coverage coverage1 (by omega) (by omega)
  by_cases h2 : p ≤ 2000
  · exact dvd_of_stripped_coverage coverage2 (by omega) (by omega)
  by_cases h3 : p ≤ 3000
  · exact dvd_of_stripped_coverage coverage3 (by omega) (by omega)
  by_cases h4 : p ≤ 4000
  · exact dvd_of_stripped_coverage coverage4 (by omega) (by omega)
  by_cases h5 : p ≤ 5000
  · exact dvd_of_stripped_coverage coverage5 (by omega) (by omega)
  by_cases h6 : p ≤ 6000
  · exact dvd_of_stripped_coverage coverage6 (by omega) (by omega)
  by_cases h7 : p ≤ 7000
  · exact dvd_of_stripped_coverage coverage7 (by omega) (by omega)
  by_cases h8 : p ≤ 8000
  · exact dvd_of_stripped_coverage coverage8 (by omega) (by omega)
  by_cases h9 : p ≤ 9000
  · exact dvd_of_stripped_coverage coverage9 (by omega) (by omega)
  by_cases h10 : p ≤ 10000
  · exact dvd_of_stripped_coverage coverage10 (by omega) (by omega)
  by_cases h11 : p ≤ 11000
  · exact dvd_of_stripped_coverage coverage11 (by omega) (by omega)
  by_cases h12 : p ≤ 12000
  · exact dvd_of_stripped_coverage coverage12 (by omega) (by omega)
  by_cases h13 : p ≤ 13000
  · exact dvd_of_stripped_coverage coverage13 (by omega) (by omega)
  by_cases h14 : p ≤ 14000
  · exact dvd_of_stripped_coverage coverage14 (by omega) (by omega)
  exact dvd_of_stripped_coverage coverage15 (by omega) (by omega)

end RepRecord


namespace RepRecord
open OMA.S_oeis_a328899


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows1To50 : List (List (ℕ × ℕ)) := [
  [],
  [(11, 1)],
  [(3, 1), (37, 1)],
  [(11, 1), (101, 1)],
  [(41, 1), (271, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1)],
  [(239, 1), (4649, 1)],
  [(11, 1), (73, 1), (101, 1), (137, 1)],
  [(3, 2), (37, 1)],
  [(11, 1), (41, 1), (271, 1), (9091, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (101, 1), (9901, 1)],
  [(53, 1), (79, 1)],
  [(11, 1), (239, 1), (4649, 1)],
  [(3, 1), (31, 1), (37, 1), (41, 1), (271, 1)],
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1)],
  [],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1)],
  [],
  [(11, 1), (41, 1), (101, 1), (271, 1), (3541, 1), (9091, 1)],
  [(3, 1), (37, 1), (43, 1), (239, 1), (1933, 1), (4649, 1)],
  [(11, 2), (23, 1), (4093, 1), (8779, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (73, 1), (101, 1), (137, 1), (9901, 1)],
  [(41, 1), (271, 1)],
  [(11, 1), (53, 1), (79, 1), (859, 1)],
  [(3, 3), (37, 1), (757, 1)],
  [(11, 1), (29, 1), (101, 1), (239, 1), (281, 1), (4649, 1)],
  [(3191, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (31, 1), (37, 1), (41, 1), (211, 1), (241, 1), (271, 1), (2161, 1), (9091, 1)],
  [(2791, 1)],
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (353, 1), (449, 1), (641, 1), (1409, 1)],
  [(3, 1), (37, 1), (67, 1)],
  [(11, 1), (103, 1), (4013, 1)],
  [(41, 1), (71, 1), (239, 1), (271, 1), (4649, 1)],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (101, 1), (9901, 1)],
  [],
  [(11, 1)],
  [(3, 1), (37, 1), (53, 1), (79, 1)],
  [(11, 1), (41, 1), (73, 1), (101, 1), (137, 1), (271, 1), (3541, 1), (9091, 1)],
  [(83, 1), (1231, 1)],
  [(3, 1), (7, 2), (11, 1), (13, 1), (37, 1), (43, 1), (127, 1), (239, 1), (1933, 1), (2689, 1), (4649, 1)],
  [(173, 1)],
  [(11, 2), (23, 1), (89, 1), (101, 1), (4093, 1), (8779, 1)],
  [(3, 2), (31, 1), (37, 1), (41, 1), (271, 1)],
  [(11, 1), (47, 1), (139, 1), (2531, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (17, 1), (37, 1), (73, 1), (101, 1), (137, 1), (9901, 1)],
  [(239, 1), (4649, 1)],
  [(11, 1), (41, 1), (251, 1), (271, 1), (5051, 1), (9091, 1)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows1To50_ok :
    checkStrippedRows strippedPrimeMultiple 15000 1 rows1To50 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows1To50_bound {k : ℕ} (hstart : 1 ≤ k) (hstop : k ≤ 50) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows1To50_ok hstart (show k < 51 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows51To100 : List (List (ℕ × ℕ)) := [
  [(3, 1), (37, 1), (613, 1)],
  [(11, 1), (53, 1), (79, 1), (101, 1), (521, 1), (859, 1)],
  [(107, 1)],
  [(3, 3), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (757, 1)],
  [(41, 1), (271, 1), (1321, 1)],
  [(11, 1), (29, 1), (73, 1), (101, 1), (137, 1), (239, 1), (281, 1), (4649, 1), (7841, 1)],
  [(3, 1), (37, 1)],
  [(11, 1), (59, 1), (3191, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (31, 1), (37, 1), (41, 1), (61, 1), (101, 1), (211, 1), (241, 1), (271, 1), (2161, 1), (3541, 1), (9091, 1), (9901, 1)],
  [(733, 1), (4637, 1)],
  [(11, 1), (2791, 1)],
  [(3, 2), (37, 1), (43, 1), (239, 1), (1933, 1), (4649, 1), (10837, 1)],
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (353, 1), (449, 1), (641, 1), (1409, 1)],
  [(41, 1), (53, 1), (79, 1), (271, 1)],
  [(3, 1), (7, 1), (11, 2), (13, 1), (23, 1), (37, 1), (67, 1), (4093, 1), (8779, 1)],
  [],
  [(11, 1), (101, 1), (103, 1), (4013, 1)],
  [(3, 1), (37, 1), (277, 1)],
  [(11, 1), (41, 1), (71, 1), (239, 1), (271, 1), (4649, 1), (9091, 1)],
  [],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (73, 1), (101, 1), (137, 1), (3169, 1), (9901, 1)],
  [],
  [(11, 1), (7253, 1)],
  [(3, 1), (31, 1), (37, 1), (41, 1), (151, 1), (271, 1), (4201, 1)],
  [(11, 1), (101, 1)],
  [(239, 1), (4649, 1), (5237, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 2), (37, 1), (53, 1), (79, 1), (157, 1), (859, 1), (6397, 1)],
  [(317, 1), (6163, 1), (10271, 1)],
  [(11, 1), (17, 1), (41, 1), (73, 1), (101, 1), (137, 1), (271, 1), (3541, 1), (9091, 1)],
  [(3, 4), (37, 1), (163, 1), (757, 1), (9397, 1)],
  [(11, 1), (83, 1), (1231, 1)],
  [],
  [(3, 1), (7, 2), (11, 1), (13, 1), (29, 1), (37, 1), (43, 1), (101, 1), (127, 1), (239, 1), (281, 1), (1933, 1), (2689, 1), (4649, 1), (9901, 1)],
  [(41, 1), (271, 1)],
  [(11, 1), (173, 1)],
  [(3, 1), (37, 1), (3191, 1), (4003, 1)],
  [(11, 2), (23, 1), (73, 1), (89, 1), (101, 1), (137, 1), (617, 1), (4093, 1), (8779, 1)],
  [],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (31, 1), (37, 1), (41, 1), (211, 1), (241, 1), (271, 1), (2161, 1), (9091, 1)],
  [(53, 1), (79, 1), (239, 1), (547, 1), (4649, 1), (14197, 1)],
  [(11, 1), (47, 1), (101, 1), (139, 1), (1289, 1), (2531, 1)],
  [(3, 1), (37, 1), (2791, 1)],
  [(11, 1), (6299, 1)],
  [(41, 1), (191, 1), (271, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (17, 1), (37, 1), (73, 1), (97, 1), (101, 1), (137, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (9901, 1)],
  [],
  [(11, 1), (197, 1), (239, 1), (4649, 1)],
  [(3, 2), (37, 1), (67, 1), (199, 1), (397, 1)],
  [(11, 1), (41, 1), (101, 1), (251, 1), (271, 1), (3541, 1), (5051, 1), (9091, 1)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows51To100_ok :
    checkStrippedRows strippedPrimeMultiple 15000 51 rows51To100 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows51To100_bound {k : ℕ} (hstart : 51 ≤ k) (hstop : k ≤ 100) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows51To100_ok hstart (show k < 101 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows101To150 : List (List (ℕ × ℕ)) := [
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (103, 1), (613, 1), (4013, 1)],
  [(1031, 1)],
  [(11, 1), (53, 1), (73, 1), (79, 1), (101, 1), (137, 1), (521, 1), (859, 1)],
  [(3, 1), (31, 1), (37, 1), (41, 1), (43, 1), (71, 1), (239, 1), (271, 1), (1933, 1), (4649, 1)],
  [(11, 1), (107, 1)],
  [(643, 1)],
  [(3, 3), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (101, 1), (109, 1), (757, 1), (9901, 1)],
  [],
  [(11, 2), (23, 1), (41, 1), (271, 1), (331, 1), (1321, 1), (4093, 1), (5171, 1), (8779, 1), (9091, 1)],
  [(3, 1), (37, 2)],
  [(11, 1), (17, 1), (29, 1), (73, 1), (101, 1), (113, 1), (137, 1), (239, 1), (281, 1), (4649, 1), (7841, 1)],
  [(227, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1)],
  [(41, 1), (271, 1)],
  [(11, 1), (59, 1), (101, 1), (349, 1), (3191, 1)],
  [(3, 2), (37, 1), (53, 1), (79, 1)],
  [(11, 1), (1889, 1)],
  [(239, 1), (4649, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (31, 1), (37, 1), (41, 1), (61, 1), (73, 1), (101, 1), (137, 1), (211, 1), (241, 1), (271, 1), (2161, 1), (3541, 1), (9091, 1), (9901, 1)],
  [],
  [(11, 1), (733, 1), (4637, 1)],
  [(3, 1), (37, 1), (83, 1), (1231, 1)],
  [(11, 1), (101, 1), (2791, 1)],
  [(41, 1), (271, 1), (751, 1)],
  [(3, 2), (7, 2), (11, 1), (13, 1), (19, 1), (37, 1), (43, 1), (127, 1), (239, 1), (1933, 1), (2689, 1), (4649, 1), (10837, 1)],
  [],
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (353, 1), (449, 1), (641, 1), (1409, 1)],
  [(3, 1), (37, 1), (173, 1)],
  [(11, 1), (41, 1), (53, 1), (79, 1), (131, 1), (271, 1), (859, 1), (9091, 1)],
  [],
  [(3, 1), (7, 1), (11, 2), (13, 1), (23, 1), (37, 1), (67, 1), (89, 1), (101, 1), (4093, 1), (8779, 1), (9901, 1)],
  [(239, 1), (1597, 1), (4649, 1)],
  [(11, 1)],
  [(3, 3), (31, 1), (37, 1), (41, 1), (271, 1), (757, 1)],
  [(11, 1), (73, 1), (101, 1), (103, 1), (137, 1), (4013, 1)],
  [(2467, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (47, 1), (139, 1), (277, 1), (2531, 1)],
  [],
  [(11, 1), (29, 1), (41, 1), (71, 1), (101, 1), (239, 1), (271, 1), (281, 1), (421, 1), (3541, 1), (4649, 1), (9091, 1)],
  [(3, 1), (37, 1), (283, 1)],
  [(11, 1)],
  [(53, 1), (79, 1)],
  [(3, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (37, 1), (73, 1), (101, 1), (137, 1), (3169, 1), (8929, 1), (9901, 1)],
  [(41, 1), (271, 1), (3191, 1)],
  [(11, 1), (293, 1)],
  [(3, 1), (37, 1), (43, 1), (239, 1), (1933, 1), (4649, 1)],
  [(11, 1), (101, 1), (149, 1), (3109, 1), (7253, 1)],
  [(12517, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (31, 1), (37, 1), (41, 1), (151, 1), (211, 1), (241, 1), (251, 1), (271, 1), (2161, 1), (4201, 1), (5051, 1), (9091, 1)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows101To150_ok :
    checkStrippedRows strippedPrimeMultiple 15000 101 rows101To150 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows101To150_bound {k : ℕ} (hstart : 101 ≤ k) (hstop : k ≤ 150) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows101To150_ok hstart (show k < 151 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows151To200 : List (List (ℕ × ℕ)) := [
  [(907, 1)],
  [(11, 1), (73, 1), (101, 1), (137, 1), (457, 1)],
  [(3, 2), (37, 1), (307, 1), (613, 1)],
  [(11, 2), (23, 1), (239, 1), (463, 1), (4093, 1), (4649, 1), (5237, 1), (8779, 1)],
  [(41, 1), (271, 1), (311, 1), (2791, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 2), (37, 1), (53, 1), (79, 1), (101, 1), (157, 1), (521, 1), (859, 1), (3121, 1), (6397, 1), (9901, 1)],
  [],
  [(11, 1), (317, 1), (1423, 1), (6163, 1), (10271, 1)],
  [(3, 1), (37, 1), (107, 1)],
  [(11, 1), (17, 1), (41, 1), (73, 1), (101, 1), (137, 1), (271, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (3541, 1), (9091, 1)],
  [(239, 1), (4649, 1), (6763, 1)],
  [(3, 4), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (163, 1), (757, 1), (1459, 1), (9397, 1)],
  [],
  [(11, 1), (83, 1), (101, 1), (1231, 1)],
  [(3, 1), (31, 1), (37, 1), (41, 1), (67, 1), (271, 1), (1321, 1)],
  [(11, 1), (167, 1), (997, 1)],
  [],
  [(3, 1), (7, 2), (11, 1), (13, 1), (29, 1), (37, 1), (43, 1), (73, 1), (101, 1), (127, 1), (137, 1), (239, 1), (281, 1), (1933, 1), (2689, 1), (4649, 1), (7841, 1), (9901, 1)],
  [(53, 1), (79, 1), (11831, 1)],
  [(11, 1), (41, 1), (103, 1), (271, 1), (4013, 1), (9091, 1)],
  [(3, 2), (37, 1)],
  [(11, 1), (101, 1), (173, 1)],
  [(347, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (59, 1), (3191, 1), (4003, 1)],
  [(41, 1), (71, 1), (239, 1), (271, 1), (4649, 1)],
  [(11, 2), (17, 1), (23, 1), (73, 1), (89, 1), (101, 1), (137, 1), (617, 1), (4093, 1), (8779, 1)],
  [(3, 1), (37, 1), (3187, 1)],
  [(11, 1), (179, 1)],
  [(359, 1)],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (31, 1), (37, 1), (41, 1), (61, 1), (101, 1), (181, 1), (211, 1), (241, 1), (271, 1), (2161, 1), (3541, 1), (9091, 1), (9901, 1)],
  [(12671, 1)],
  [(11, 1), (53, 1), (79, 1), (239, 1), (547, 1), (859, 1), (4649, 1), (14197, 1)],
  [(3, 1), (37, 1), (733, 1), (4637, 1)],
  [(11, 1), (47, 1), (73, 1), (101, 1), (137, 1), (139, 1), (1289, 1), (2393, 1), (2531, 1)],
  [(41, 1), (271, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (373, 1), (2791, 1)],
  [],
  [(11, 1), (101, 1), (6299, 1)],
  [(3, 3), (37, 1), (43, 1), (239, 1), (757, 1), (1933, 1), (4649, 1), (10837, 1)],
  [(11, 1), (41, 1), (191, 1), (271, 1), (9091, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (17, 1), (37, 1), (73, 1), (97, 1), (101, 1), (137, 1), (193, 1), (353, 1), (449, 1), (641, 1), (769, 1), (1409, 1), (9901, 1)],
  [(773, 1)],
  [(11, 1)],
  [(3, 1), (31, 1), (37, 1), (41, 1), (53, 1), (79, 1), (271, 1), (1951, 1)],
  [(11, 1), (29, 1), (101, 1), (197, 1), (239, 1), (281, 1), (4649, 1)],
  [],
  [(3, 2), (7, 1), (11, 2), (13, 1), (19, 1), (23, 1), (37, 1), (67, 1), (199, 1), (397, 1), (4093, 1), (8779, 1)],
  [(797, 1)],
  [(11, 1), (41, 1), (73, 1), (101, 1), (137, 1), (251, 1), (271, 1), (401, 1), (1201, 1), (1601, 1), (3541, 1), (5051, 1), (9091, 1)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows151To200_ok :
    checkStrippedRows strippedPrimeMultiple 15000 151 rows151To200 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows151To200_bound {k : ℕ} (hstart : 151 ≤ k) (hstop : k ≤ 200) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows151To200_ok hstart (show k < 201 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows201To250 : List (List (ℕ × ℕ)) := [
  [(3, 1), (37, 1), (1609, 1)],
  [(11, 1), (607, 1), (809, 1), (1213, 1)],
  [(239, 1), (3191, 1), (4649, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (101, 1), (103, 1), (409, 1), (613, 1), (3061, 1), (4013, 1), (9901, 1)],
  [(41, 2), (83, 1), (271, 1), (1231, 1)],
  [(11, 1), (1031, 1), (1237, 1)],
  [(3, 2), (37, 1), (277, 1)],
  [(11, 1), (17, 1), (53, 1), (73, 1), (79, 1), (101, 1), (137, 1), (521, 1), (859, 1), (1249, 1)],
  [],
  [(3, 1), (7, 2), (11, 1), (13, 1), (31, 1), (37, 1), (41, 1), (43, 1), (71, 1), (127, 1), (211, 1), (239, 1), (241, 1), (271, 1), (1933, 1), (2161, 1), (2689, 1), (4649, 1), (9091, 1)],
  [],
  [(11, 1), (101, 1), (107, 1), (1061, 1)],
  [(3, 1), (37, 1), (853, 1)],
  [(11, 1), (643, 1), (1499, 1)],
  [(41, 1), (173, 1), (271, 1), (431, 1)],
  [(3, 3), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (73, 1), (101, 1), (109, 1), (137, 1), (757, 1), (3169, 1), (9901, 1)],
  [(239, 1), (2791, 1), (4649, 1)],
  [(11, 1)],
  [(3, 1), (37, 1), (439, 1)],
  [(11, 2), (23, 1), (41, 1), (89, 1), (101, 1), (271, 1), (331, 1), (661, 1), (1321, 1), (3541, 1), (4093, 1), (5171, 1), (8779, 1), (9091, 1)],
  [(53, 1), (79, 1), (443, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 2), (223, 1), (4663, 1), (7253, 1)],
  [(2677, 1)],
  [(11, 1), (17, 1), (29, 1), (73, 1), (101, 1), (113, 1), (137, 1), (239, 1), (281, 1), (353, 1), (449, 1), (641, 1), (673, 1), (1409, 1), (4649, 1), (7841, 1)],
  [(3, 2), (31, 1), (37, 1), (41, 1), (151, 1), (271, 1), (4201, 1)],
  [(11, 1), (227, 1), (4973, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (101, 1), (229, 1), (2281, 1), (4789, 1), (9901, 1)],
  [(9161, 1)],
  [(11, 1), (41, 1), (47, 1), (139, 1), (271, 1), (691, 1), (2531, 1), (9091, 1)],
  [(3, 1), (37, 1), (43, 1), (67, 1), (239, 1), (1933, 1), (2311, 1), (4649, 1), (5237, 1)],
  [(11, 1), (59, 1), (73, 1), (101, 1), (137, 1), (233, 1), (349, 1), (3191, 1)],
  [(467, 1)],
  [(3, 2), (7, 1), (11, 1), (13, 2), (19, 1), (37, 1), (53, 1), (79, 1), (157, 1), (859, 1), (6397, 1)],
  [(41, 1), (271, 1)],
  [(11, 1), (101, 1), (1889, 1)],
  [(3, 1), (37, 1), (317, 1), (6163, 1), (10271, 1)],
  [(11, 1), (103, 1), (239, 1), (4013, 1), (4649, 1)],
  [(479, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (17, 1), (31, 1), (37, 1), (41, 1), (61, 1), (73, 1), (101, 1), (137, 1), (211, 1), (241, 1), (271, 1), (2161, 1), (3541, 1), (9091, 1), (9901, 1)],
  [],
  [(11, 3), (23, 1), (4093, 1), (4357, 1), (8779, 1)],
  [(3, 5), (37, 1), (163, 1), (757, 1), (9397, 1)],
  [(11, 1), (101, 1), (733, 1), (4637, 1)],
  [(41, 1), (71, 1), (239, 1), (271, 1), (4649, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (83, 1), (739, 1), (1231, 1)],
  [(53, 1), (79, 1), (1483, 1)],
  [(11, 1), (73, 1), (101, 1), (137, 1), (1489, 1), (2791, 1)],
  [(3, 1), (37, 1), (4483, 1)],
  [(11, 1), (41, 1), (251, 1), (271, 1), (751, 1), (5051, 1), (9091, 1)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows201To250_ok :
    checkStrippedRows strippedPrimeMultiple 15000 201 rows201To250 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows201To250_bound {k : ℕ} (hstart : 201 ≤ k) (hstop : k ≤ 250) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows201To250_ok hstart (show k < 251 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows251To300 : List (List (ℕ × ℕ)) := [
  [],
  [(3, 2), (7, 2), (11, 1), (13, 1), (19, 1), (29, 1), (37, 1), (43, 1), (101, 1), (127, 1), (239, 1), (281, 1), (1009, 1), (1933, 1), (2689, 1), (4649, 1), (9901, 1), (10837, 1)],
  [(1013, 1), (3037, 1)],
  [(11, 1), (3557, 1)],
  [(3, 1), (31, 1), (37, 1), (41, 1), (271, 1), (613, 1)],
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (257, 1), (353, 1), (449, 1), (641, 1), (1409, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (173, 1)],
  [(239, 1), (2591, 1), (4649, 1)],
  [(11, 1), (41, 1), (53, 1), (79, 1), (101, 1), (131, 1), (271, 1), (521, 1), (859, 1), (3541, 1), (9091, 1)],
  [(3, 2), (37, 1), (523, 1), (3191, 1), (4003, 1)],
  [(11, 1), (263, 1)],
  [],
  [(3, 1), (7, 1), (11, 2), (13, 1), (23, 1), (37, 1), (67, 1), (73, 1), (89, 1), (101, 1), (137, 1), (617, 1), (2377, 1), (4093, 1), (8779, 1), (9901, 1)],
  [(41, 1), (107, 1), (271, 1)],
  [(11, 1), (239, 1), (1597, 1), (4649, 1)],
  [(3, 1), (37, 1), (9613, 1)],
  [(11, 1), (101, 1), (269, 1), (4021, 1)],
  [],
  [(3, 3), (7, 1), (11, 1), (13, 1), (19, 1), (31, 1), (37, 1), (41, 1), (211, 1), (241, 1), (271, 1), (757, 1), (2161, 1), (6481, 1), (9091, 1)],
  [(1627, 1)],
  [(11, 1), (17, 2), (73, 1), (101, 1), (103, 1), (137, 1), (4013, 1)],
  [(3, 1), (37, 1), (43, 1), (53, 1), (79, 1), (239, 1), (547, 1), (1093, 1), (1933, 1), (4649, 1), (14197, 1)],
  [(11, 1), (2467, 1)],
  [(41, 1), (271, 1), (1321, 1), (7151, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (47, 1), (101, 1), (139, 1), (277, 1), (829, 1), (1289, 1), (2531, 1), (9901, 1)],
  [],
  [(11, 1), (557, 1), (2503, 1)],
  [(3, 2), (37, 1), (2791, 1)],
  [(11, 1), (29, 1), (41, 1), (71, 1), (73, 1), (101, 1), (137, 1), (239, 1), (271, 1), (281, 1), (421, 1), (3541, 1), (4649, 1), (7841, 1), (9091, 1)],
  [(563, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (283, 1), (6299, 1)],
  [],
  [(11, 1), (101, 1), (569, 1), (7669, 1)],
  [(3, 1), (31, 1), (37, 1), (41, 1), (191, 1), (271, 1)],
  [(11, 2), (23, 1), (53, 1), (79, 1), (859, 1), (4093, 1), (8779, 1)],
  [(83, 1), (239, 1), (1231, 1), (1723, 1), (4649, 1)],
  [(3, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (37, 1), (73, 1), (97, 1), (101, 1), (137, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (3169, 1), (8929, 1), (9901, 1), (13249, 1)],
  [],
  [(11, 1), (41, 1), (59, 1), (271, 1), (1451, 1), (3191, 1), (9091, 1)],
  [(3, 1), (37, 1), (1747, 1)],
  [(11, 1), (101, 1), (293, 1)],
  [(587, 1)],
  [(3, 1), (7, 3), (11, 1), (13, 1), (37, 1), (43, 1), (127, 1), (197, 1), (239, 1), (1933, 1), (2689, 1), (4649, 1)],
  [(41, 1), (271, 1)],
  [(11, 1), (73, 1), (101, 1), (137, 1), (149, 1), (3109, 1), (7253, 1)],
  [(3, 3), (37, 1), (67, 1), (199, 1), (397, 1), (757, 1)],
  [(11, 1), (2087, 1), (12517, 1)],
  [(53, 1), (79, 1), (599, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (31, 1), (37, 1), (41, 1), (61, 1), (101, 1), (151, 1), (211, 1), (241, 1), (251, 1), (271, 1), (601, 1), (2161, 1), (3541, 1), (4201, 1), (5051, 1), (9091, 1), (9901, 1)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows251To300_ok :
    checkStrippedRows strippedPrimeMultiple 15000 251 rows251To300 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows251To300_bound {k : ℕ} (hstart : 251 ≤ k) (hstop : k ≤ 300) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows251To300_ok hstart (show k < 301 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows301To350 : List (List (ℕ × ℕ)) := [
  [(173, 1), (239, 1), (4649, 1)],
  [(11, 1), (907, 1)],
  [(3, 1), (37, 1)],
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (457, 1)],
  [(41, 1), (271, 1), (733, 1), (1831, 1), (2441, 1), (4637, 1)],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (103, 1), (307, 1), (613, 1), (4013, 1)],
  [],
  [(11, 2), (23, 1), (29, 1), (89, 1), (101, 1), (239, 1), (281, 1), (463, 1), (4093, 1), (4649, 1), (5237, 1), (8779, 1)],
  [(3, 1), (37, 1), (1031, 1)],
  [(11, 1), (41, 1), (271, 1), (311, 1), (2791, 1), (9091, 1), (11161, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 2), (37, 1), (53, 1), (73, 1), (79, 1), (101, 1), (137, 1), (157, 1), (313, 1), (521, 1), (859, 1), (3121, 1), (6397, 1), (9901, 1)],
  [(1879, 1)],
  [(11, 1), (4397, 1)],
  [(3, 2), (31, 1), (37, 1), (41, 1), (43, 1), (71, 1), (239, 1), (271, 1), (631, 1), (1933, 1), (4649, 1), (10837, 1)],
  [(11, 1), (101, 1), (317, 1), (1423, 1), (5689, 1), (6163, 1), (10271, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (107, 1), (3499, 1)],
  [(3191, 1)],
  [(11, 1), (17, 1), (41, 1), (73, 1), (101, 1), (137, 1), (271, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (3541, 1), (9091, 1)],
  [(3, 1), (37, 1), (643, 1)],
  [(11, 1), (47, 1), (139, 1), (239, 1), (967, 1), (2531, 1), (4649, 1), (6763, 1)],
  [],
  [(3, 4), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (101, 1), (109, 1), (163, 1), (757, 1), (1459, 1), (9397, 1), (9901, 1)],
  [(41, 1), (53, 1), (79, 1), (271, 1)],
  [(11, 1), (653, 1), (13693, 1)],
  [(3, 1), (37, 1)],
  [(11, 1), (73, 1), (83, 1), (101, 1), (137, 1), (1231, 1)],
  [(239, 1), (4649, 1)],
  [(3, 1), (7, 1), (11, 2), (13, 1), (23, 1), (31, 1), (37, 1), (41, 1), (67, 1), (211, 1), (241, 1), (271, 1), (331, 1), (1321, 1), (2161, 1), (4093, 1), (5171, 1), (8779, 1), (9091, 1)],
  [(1987, 1)],
  [(11, 1), (101, 1), (167, 1), (997, 1)],
  [(3, 2), (37, 2)],
  [(11, 1)],
  [(41, 1), (271, 1)],
  [(3, 1), (7, 2), (11, 1), (13, 1), (17, 1), (29, 1), (37, 1), (43, 1), (73, 1), (101, 1), (113, 1), (127, 1), (137, 1), (239, 1), (281, 1), (337, 1), (1933, 1), (2689, 1), (4649, 1), (7841, 1), (9901, 1)],
  [],
  [(11, 1), (53, 1), (79, 1), (677, 1), (859, 1), (11831, 1)],
  [(3, 1), (37, 1), (227, 1)],
  [(11, 1), (41, 1), (101, 1), (103, 1), (271, 1), (3541, 1), (4013, 1), (9091, 1)],
  [(683, 1), (2791, 1)],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 2), (37, 1), (2053, 1)],
  [(239, 1), (4649, 1)],
  [(11, 1), (73, 1), (101, 1), (137, 1), (173, 1)],
  [(3, 1), (31, 1), (37, 1), (41, 1), (271, 1), (277, 1), (5521, 1)],
  [(11, 1), (347, 1), (9689, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (59, 1), (101, 1), (349, 1), (3191, 1), (4003, 1), (9901, 1)],
  [],
  [(11, 1), (41, 1), (71, 1), (239, 1), (251, 1), (271, 1), (4649, 1), (5051, 1), (9091, 1)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows301To350_ok :
    checkStrippedRows strippedPrimeMultiple 15000 301 rows301To350 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows301To350_bound {k : ℕ} (hstart : 301 ≤ k) (hstop : k ≤ 350) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows301To350_ok hstart (show k < 351 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows351To400 : List (List (ℕ × ℕ)) := [
  [(3, 3), (37, 1), (53, 1), (79, 1), (757, 1)],
  [(11, 2), (17, 1), (23, 1), (73, 1), (89, 1), (101, 1), (137, 1), (353, 1), (449, 1), (617, 1), (641, 1), (1409, 1), (4093, 1), (8779, 1), (11969, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (1889, 1), (3187, 1)],
  [(41, 1), (271, 1), (12071, 1)],
  [(11, 1), (101, 1), (179, 1)],
  [(3, 1), (37, 1), (43, 1), (239, 1), (613, 1), (1933, 1), (4649, 1), (4999, 1)],
  [(11, 1), (359, 1)],
  [(719, 1)],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (31, 1), (37, 1), (41, 1), (61, 1), (73, 1), (101, 1), (137, 1), (181, 1), (211, 1), (241, 1), (271, 1), (2161, 1), (3169, 1), (3541, 1), (9091, 1), (9901, 1)],
  [],
  [(11, 1), (12671, 1), (13757, 1)],
  [(3, 1), (37, 1), (67, 1)],
  [(11, 1), (29, 1), (53, 1), (79, 1), (101, 1), (239, 1), (281, 1), (521, 1), (547, 1), (859, 1), (4649, 1), (14197, 1)],
  [(41, 1), (271, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (367, 1), (733, 1), (4637, 1)],
  [(3671, 1)],
  [(11, 1), (17, 1), (47, 1), (73, 1), (101, 1), (137, 1), (139, 1), (1289, 1), (2393, 1), (2531, 1)],
  [(3, 2), (37, 1), (83, 1), (1231, 1)],
  [(11, 1), (41, 1), (271, 1), (7253, 1), (9091, 1)],
  [(107, 1), (239, 1), (2969, 1), (4649, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (101, 1), (373, 1), (2791, 1), (5209, 1), (9901, 1)],
  [(1493, 1)],
  [(11, 2), (23, 1), (103, 1), (4013, 1), (4093, 1), (8779, 1)],
  [(3, 1), (31, 1), (37, 1), (41, 1), (151, 1), (271, 1), (751, 1), (4201, 1)],
  [(11, 1), (73, 1), (101, 1), (137, 1), (6299, 1)],
  [(53, 1), (79, 1), (3191, 1), (11311, 1)],
  [(3, 3), (7, 2), (11, 1), (13, 1), (19, 1), (37, 1), (43, 1), (127, 1), (239, 1), (379, 1), (757, 1), (1933, 1), (2689, 1), (4649, 1), (10837, 1)],
  [],
  [(11, 1), (41, 1), (101, 1), (191, 1), (271, 1), (761, 1), (1901, 1), (3041, 1), (3541, 1), (9091, 1)],
  [(3, 1), (37, 1)],
  [(11, 1), (383, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (17, 1), (37, 1), (73, 1), (97, 1), (101, 1), (137, 1), (193, 1), (353, 1), (449, 1), (641, 1), (769, 1), (1409, 1), (3457, 1), (9901, 1), (12289, 1)],
  [(41, 1), (71, 1), (239, 1), (271, 1), (1321, 1), (4649, 1), (5237, 1)],
  [(11, 1), (773, 1), (1931, 1), (10037, 1)],
  [(3, 2), (37, 1), (173, 1)],
  [(11, 1), (101, 1), (389, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 2), (31, 1), (37, 1), (41, 1), (53, 1), (79, 1), (131, 1), (157, 1), (211, 1), (241, 1), (271, 1), (859, 1), (1951, 1), (2161, 1), (6397, 1), (9091, 1)],
  [(7039, 1)],
  [(11, 1), (29, 1), (73, 1), (101, 1), (137, 1), (197, 1), (239, 1), (281, 1), (4649, 1), (7841, 1)],
  [(3, 1), (37, 1), (787, 1)],
  [(11, 1)],
  [(41, 1), (271, 1), (317, 1), (6163, 1), (10271, 1)],
  [(3, 2), (7, 1), (11, 2), (13, 1), (19, 1), (23, 1), (37, 1), (67, 1), (89, 1), (101, 1), (199, 1), (397, 1), (4093, 1), (8779, 1), (9901, 1)],
  [],
  [(11, 1), (797, 1)],
  [(3, 1), (37, 1), (43, 1), (239, 1), (1597, 1), (1933, 1), (4649, 1)],
  [(11, 1), (17, 1), (41, 1), (73, 1), (101, 1), (137, 1), (251, 1), (271, 1), (401, 1), (1201, 1), (1601, 1), (3541, 1), (5051, 1), (9091, 1)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows351To400_ok :
    checkStrippedRows strippedPrimeMultiple 15000 351 rows351To400 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows351To400_bound {k : ℕ} (hstart : 351 ≤ k) (hstop : k ≤ 400) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows351To400_ok hstart (show k < 401 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows401To450 : List (List (ℕ × ℕ)) := [
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (1609, 1), (7237, 1)],
  [(53, 1), (79, 1), (1613, 1), (2791, 1)],
  [(11, 1), (101, 2), (607, 1), (809, 1), (1213, 1)],
  [(3, 4), (31, 1), (37, 1), (41, 1), (163, 1), (271, 1), (757, 1), (9397, 1)],
  [(11, 1), (59, 1), (239, 1), (3191, 1), (4649, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (73, 1), (101, 1), (103, 1), (137, 1), (409, 1), (613, 1), (2857, 1), (3061, 1), (4013, 1), (9901, 1)],
  [(1637, 1), (13907, 1)],
  [(11, 1), (41, 2), (83, 1), (271, 1), (1231, 1), (9091, 1)],
  [(3, 1), (37, 1), (2467, 1)],
  [(11, 1), (101, 1), (1031, 1), (1237, 1)],
  [(239, 1), (827, 1), (4649, 1), (4957, 1)],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (47, 1), (139, 1), (277, 1), (2531, 1)],
  [(41, 1), (271, 1)],
  [(11, 1), (17, 1), (53, 1), (73, 1), (79, 1), (101, 1), (137, 1), (353, 1), (449, 1), (521, 1), (641, 1), (859, 1), (1249, 1), (1409, 1)],
  [(3, 1), (37, 1)],
  [(11, 2), (23, 1), (419, 1), (4093, 1), (8779, 1)],
  [(839, 1)],
  [(3, 1), (7, 2), (11, 1), (13, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (61, 1), (71, 1), (101, 1), (127, 1), (211, 1), (239, 1), (241, 1), (271, 1), (281, 1), (421, 1), (1933, 1), (2161, 1), (2689, 1), (3541, 1), (4649, 1), (9091, 1), (9901, 1)],
  [],
  [(11, 1)],
  [(3, 2), (37, 1), (283, 1), (1693, 1)],
  [(11, 1), (73, 1), (101, 1), (107, 1), (137, 1), (1061, 1)],
  [(41, 1), (271, 1), (2551, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (853, 1)],
  [(239, 1), (733, 1), (4637, 1), (4649, 1)],
  [(11, 1), (101, 1), (643, 1), (1499, 1)],
  [(3, 1), (37, 1), (53, 1), (67, 1), (79, 1)],
  [(11, 1), (41, 1), (173, 1), (271, 1), (431, 1), (1721, 1), (9091, 1)],
  [(3449, 1)],
  [(3, 3), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (37, 1), (73, 1), (101, 1), (109, 1), (137, 1), (433, 1), (757, 1), (3169, 1), (8929, 1), (9901, 1)],
  [(5197, 1)],
  [(11, 1), (239, 1), (2791, 1), (4649, 1)],
  [(3, 1), (31, 1), (37, 1), (41, 1), (271, 1), (3191, 1), (4003, 1)],
  [(11, 1), (101, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (293, 1), (439, 1), (877, 1)],
  [],
  [(11, 2), (23, 1), (41, 1), (73, 1), (89, 1), (101, 1), (137, 1), (271, 1), (331, 1), (617, 1), (661, 1), (881, 1), (1321, 1), (3541, 1), (4093, 1), (5171, 1), (8779, 1), (9091, 1)],
  [(3, 2), (37, 1), (43, 1), (239, 1), (883, 1), (1933, 1), (4649, 1), (10837, 1)],
  [(11, 1), (53, 1), (79, 1), (103, 1), (443, 1), (859, 1), (4013, 1)],
  [(6203, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 2), (101, 1), (149, 1), (223, 1), (3109, 1), (4663, 1), (7253, 1), (9901, 1)],
  [(41, 1), (271, 1)],
  [(11, 1), (2677, 1)],
  [(3, 1), (37, 1), (2683, 1), (12517, 1)],
  [(11, 1), (17, 1), (29, 1), (73, 1), (101, 1), (113, 1), (137, 1), (239, 1), (281, 1), (353, 1), (449, 1), (641, 1), (673, 1), (1409, 1), (4649, 1), (7841, 1)],
  [(14369, 1)],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (31, 1), (37, 1), (41, 1), (151, 1), (211, 1), (241, 1), (251, 1), (271, 1), (2161, 1), (4201, 1), (5051, 1), (9091, 1)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows401To450_ok :
    checkStrippedRows strippedPrimeMultiple 15000 401 rows401To450 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows401To450_bound {k : ℕ} (hstart : 401 ≤ k) (hstop : k ≤ 450) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows401To450_ok hstart (show k < 451 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows451To500 : List (List (ℕ × ℕ)) := [
  [(83, 1), (1231, 1)],
  [(11, 1), (101, 1), (227, 1), (4973, 1)],
  [(3, 1), (37, 1), (907, 1)],
  [(11, 1)],
  [(41, 1), (53, 1), (71, 1), (79, 1), (239, 1), (271, 1), (547, 1), (911, 1), (4649, 1), (14197, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (73, 1), (101, 1), (137, 1), (229, 1), (457, 1), (2281, 1), (4789, 1), (9901, 1)],
  [],
  [(11, 1), (9161, 1)],
  [(3, 3), (37, 1), (307, 1), (613, 1), (757, 1), (919, 1), (12853, 1)],
  [(11, 1), (41, 1), (47, 1), (101, 1), (139, 1), (271, 1), (461, 1), (691, 1), (1289, 1), (2531, 1), (3541, 1), (9091, 1)],
  [],
  [(3, 1), (7, 2), (11, 2), (13, 1), (23, 1), (37, 1), (43, 1), (67, 1), (127, 1), (239, 1), (463, 1), (1933, 1), (2311, 1), (2689, 1), (4093, 1), (4649, 1), (5237, 1), (8317, 1), (8779, 1)],
  [],
  [(11, 1), (17, 1), (59, 1), (73, 1), (101, 1), (137, 1), (233, 1), (349, 1), (929, 1), (3191, 1)],
  [(3, 1), (31, 2), (37, 1), (41, 1), (271, 1), (311, 1), (2791, 1)],
  [(11, 1), (467, 1)],
  [],
  [(3, 2), (7, 1), (11, 1), (13, 2), (19, 1), (37, 1), (53, 1), (79, 1), (101, 1), (157, 1), (521, 1), (859, 1), (3121, 1), (6397, 1), (9901, 1)],
  [(239, 1), (4649, 1)],
  [(11, 1), (41, 1), (271, 1), (5641, 1), (6299, 1), (9091, 1)],
  [(3, 1), (37, 1)],
  [(11, 1), (73, 1), (101, 1), (137, 1), (1889, 1)],
  [(173, 1), (947, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (317, 1), (1423, 1), (6163, 1), (6637, 1), (10271, 1)],
  [(41, 1), (191, 1), (271, 1)],
  [(11, 1), (29, 1), (101, 1), (103, 1), (239, 1), (281, 1), (2381, 1), (4013, 1), (4649, 1)],
  [(3, 2), (37, 1), (107, 1)],
  [(11, 1), (479, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (17, 1), (31, 1), (37, 1), (41, 1), (61, 1), (73, 1), (97, 1), (101, 1), (137, 1), (211, 1), (241, 1), (271, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (2161, 1), (3541, 1), (9091, 1), (9901, 1)],
  [(53, 1), (79, 1)],
  [(11, 1), (11087, 1)],
  [(3, 1), (37, 1), (43, 1), (239, 1), (277, 1), (1933, 1), (4649, 1), (6763, 1)],
  [(11, 3), (23, 1), (89, 1), (101, 1), (4093, 1), (4357, 1), (8779, 1)],
  [(41, 1), (271, 1), (14551, 1)],
  [(3, 5), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (163, 1), (487, 2), (757, 1), (1459, 1), (9397, 1)],
  [(11689, 1)],
  [(11, 1), (73, 1), (101, 1), (137, 1), (733, 1), (4637, 1)],
  [(3, 1), (37, 1)],
  [(11, 1), (41, 1), (71, 1), (197, 1), (239, 1), (271, 1), (491, 1), (4649, 1), (9091, 1)],
  [(3929, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (83, 1), (101, 1), (739, 1), (1231, 1), (9901, 1)],
  [(3191, 1)],
  [(11, 1), (53, 1), (79, 1), (859, 1), (1483, 1)],
  [(3, 2), (31, 1), (37, 1), (41, 1), (67, 1), (199, 1), (271, 1), (397, 1), (991, 1), (1321, 1)],
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (1489, 1), (2791, 1)],
  [(239, 1), (4649, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (167, 1), (499, 1), (997, 1), (4483, 1)],
  [],
  [(11, 1), (41, 1), (101, 1), (251, 1), (271, 1), (751, 1), (3541, 1), (4001, 1), (5051, 1), (9091, 1)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows451To500_ok :
    checkStrippedRows strippedPrimeMultiple 15000 451 rows451To500 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows451To500_bound {k : ℕ} (hstart : 451 ≤ k) (hstop : k ≤ 500) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows451To500_ok hstart (show k < 501 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows501To550 : List (List (ℕ × ℕ)) := [
  [(3, 1), (37, 1)],
  [(11, 1), (503, 1)],
  [(7043, 1)],
  [(3, 2), (7, 2), (11, 1), (13, 1), (19, 1), (29, 1), (37, 1), (43, 1), (73, 1), (101, 1), (127, 1), (137, 1), (239, 1), (281, 1), (1009, 1), (1933, 1), (2689, 1), (3169, 1), (4649, 1), (7841, 1), (9901, 1), (10837, 1)],
  [(41, 1), (271, 1)],
  [(11, 2), (23, 2), (47, 1), (139, 1), (1013, 1), (2531, 1), (3037, 1), (4093, 1), (8779, 1)],
  [(3, 1), (37, 1), (53, 1), (79, 1), (11831, 1)],
  [(11, 1), (101, 1), (509, 1), (3049, 1), (3557, 1), (7621, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (31, 1), (37, 1), (41, 1), (103, 1), (211, 1), (241, 1), (271, 1), (613, 1), (2161, 1), (4013, 1), (9091, 1)],
  [(239, 1), (4649, 1)],
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (257, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (10753, 1)],
  [(3, 3), (37, 1), (757, 1)],
  [(11, 1)],
  [(41, 1), (271, 1), (1031, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (101, 1), (173, 1), (9901, 1)],
  [],
  [(11, 1), (239, 1), (2591, 1), (4649, 1), (7253, 1)],
  [(3, 1), (37, 1), (347, 1), (1039, 1), (14533, 1)],
  [(11, 1), (41, 1), (53, 1), (73, 1), (79, 1), (101, 1), (131, 1), (137, 1), (271, 1), (521, 1), (859, 1), (3541, 1), (9091, 1)],
  [],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (59, 1), (523, 1), (3191, 1), (4003, 1)],
  [],
  [(11, 1), (101, 1), (263, 1), (1049, 1), (14149, 1)],
  [(3, 1), (31, 1), (37, 1), (41, 1), (43, 1), (71, 1), (151, 1), (239, 1), (271, 1), (1933, 1), (4201, 1), (4649, 1)],
  [(11, 1)],
  [(2791, 1)],
  [(3, 1), (7, 1), (11, 2), (13, 1), (17, 1), (23, 1), (37, 1), (67, 1), (73, 1), (89, 1), (101, 1), (137, 1), (617, 1), (2377, 1), (4093, 1), (8779, 1), (9901, 1)],
  [],
  [(11, 1), (41, 1), (107, 1), (271, 1), (9091, 1)],
  [(3, 2), (37, 1), (3187, 1)],
  [(11, 1), (29, 1), (101, 1), (239, 1), (281, 1), (1597, 1), (2129, 1), (4649, 1)],
  [(53, 1), (79, 1), (83, 1), (1231, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (179, 1), (9613, 1)],
  [(41, 1), (271, 1), (643, 1)],
  [(11, 1), (73, 1), (101, 1), (137, 1), (269, 1), (4021, 1)],
  [(3, 1), (37, 1), (359, 1)],
  [(11, 1)],
  [(239, 1), (4649, 1), (5237, 1)],
  [(3, 3), (7, 1), (11, 1), (13, 1), (19, 1), (31, 1), (37, 1), (41, 1), (61, 1), (101, 1), (109, 1), (181, 1), (211, 1), (241, 1), (271, 1), (541, 1), (757, 1), (2161, 1), (3541, 1), (6481, 1), (9091, 1), (9901, 1)],
  [],
  [(11, 1), (1627, 1), (3253, 1)],
  [(3, 1), (37, 1), (12671, 1)],
  [(11, 1), (17, 2), (73, 1), (101, 1), (103, 1), (137, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (4013, 1)],
  [(41, 1), (271, 1)],
  [(3, 1), (7, 2), (11, 1), (13, 2), (37, 1), (43, 1), (53, 1), (79, 1), (127, 1), (157, 1), (239, 1), (547, 1), (859, 1), (1093, 1), (1933, 1), (2689, 1), (4649, 1), (6397, 1), (14197, 1)],
  [(5471, 1)],
  [(11, 1), (101, 1), (2467, 1)],
  [(3, 2), (37, 1), (733, 1), (4637, 1)],
  [(11, 2), (23, 1), (41, 1), (251, 1), (271, 1), (331, 1), (1321, 1), (4093, 1), (5051, 1), (5171, 1), (7151, 1), (8779, 1), (9091, 1)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows501To550_ok :
    checkStrippedRows strippedPrimeMultiple 15000 501 rows501To550 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows501To550_bound {k : ℕ} (hstart : 501 ≤ k) (hstop : k ≤ 550) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows501To550_ok hstart (show k < 551 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows551To600 : List (List (ℕ × ℕ)) := [
  [(3191, 1), (4409, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (47, 1), (73, 1), (101, 1), (137, 1), (139, 1), (277, 1), (829, 1), (1289, 1), (1657, 1), (2393, 1), (2531, 1), (9901, 1)],
  [(239, 1), (317, 1), (2213, 1), (3319, 1), (4649, 1), (6163, 1), (8849, 1), (10271, 1)],
  [(11, 1), (9419, 1), (9973, 1)],
  [(3, 1), (31, 1), (37, 2), (41, 1), (271, 1), (14431, 1)],
  [(11, 1), (101, 1), (557, 1), (1669, 1), (2503, 1)],
  [],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (373, 1), (1117, 1), (2791, 1)],
  [(53, 1), (79, 1), (173, 1)],
  [(11, 1), (17, 1), (29, 1), (41, 1), (71, 1), (73, 1), (101, 1), (113, 1), (137, 1), (239, 1), (271, 1), (281, 1), (421, 1), (3541, 1), (4649, 1), (7841, 1), (9091, 1)],
  [(3, 1), (37, 1), (67, 1), (613, 1), (1123, 1)],
  [(11, 1), (563, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (101, 1), (283, 1), (1129, 1), (6299, 1), (9901, 1)],
  [(41, 1), (227, 1), (271, 1)],
  [(11, 1), (1699, 1)],
  [(3, 4), (37, 1), (43, 1), (163, 1), (239, 1), (757, 1), (1933, 1), (4649, 1), (9397, 1), (10837, 1)],
  [(11, 1), (73, 1), (101, 1), (137, 1), (569, 1), (7669, 1)],
  [(10243, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (31, 1), (37, 1), (41, 1), (191, 1), (211, 1), (241, 1), (271, 1), (571, 1), (2161, 1), (9091, 1)],
  [(5711, 1)],
  [(11, 2), (23, 1), (53, 1), (79, 1), (89, 1), (101, 1), (521, 1), (859, 1), (4093, 1), (8779, 1)],
  [(3, 1), (37, 1)],
  [(11, 1), (83, 1), (239, 1), (1231, 1), (1723, 1), (4649, 1)],
  [(41, 1), (271, 1), (1151, 1)],
  [(3, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (37, 1), (73, 1), (97, 1), (101, 1), (137, 1), (193, 1), (353, 1), (449, 1), (577, 1), (641, 1), (769, 1), (1409, 1), (3169, 1), (8929, 1), (9901, 1), (13249, 1)],
  [],
  [(11, 1), (103, 1), (4013, 1)],
  [(3, 1), (37, 1), (773, 1)],
  [(11, 1), (41, 1), (59, 1), (101, 1), (271, 1), (349, 1), (1451, 1), (3191, 1), (3541, 1), (9091, 1)],
  [(239, 1), (1163, 1), (4649, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (1747, 1)],
  [(107, 1), (2333, 1)],
  [(11, 1), (73, 2), (101, 1), (137, 1), (293, 1), (1753, 1)],
  [(3, 2), (31, 1), (37, 1), (41, 1), (53, 1), (79, 1), (271, 1), (1951, 1)],
  [(11, 1), (587, 1)],
  [],
  [(3, 1), (7, 3), (11, 1), (13, 1), (29, 1), (37, 1), (43, 1), (101, 1), (127, 1), (197, 1), (239, 1), (281, 1), (1933, 1), (2689, 1), (4649, 1), (9901, 1)],
  [(2791, 1)],
  [(11, 1), (41, 1), (271, 1), (1889, 1), (9091, 1)],
  [(3, 1), (37, 1)],
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (149, 1), (593, 1), (3109, 1), (7253, 1)],
  [(1187, 1)],
  [(3, 3), (7, 1), (11, 2), (13, 1), (19, 1), (23, 1), (37, 1), (67, 1), (199, 1), (397, 1), (757, 1), (4093, 1), (7129, 1), (8779, 1)],
  [(41, 1), (71, 1), (239, 1), (271, 1), (4649, 1), (9521, 1), (10711, 1)],
  [(11, 1), (101, 1), (2087, 1), (10729, 1), (12517, 1)],
  [(3, 1), (37, 1), (797, 1)],
  [(11, 1), (47, 1), (53, 1), (79, 1), (139, 1), (599, 1), (859, 1), (2531, 1)],
  [(8387, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (31, 1), (37, 1), (41, 1), (61, 1), (73, 1), (101, 1), (137, 1), (151, 1), (211, 1), (241, 1), (251, 1), (271, 1), (401, 1), (601, 1), (1201, 1), (1601, 1), (2161, 1), (3541, 1), (4201, 1), (5051, 1), (9091, 1), (9901, 1)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows551To600_ok :
    checkStrippedRows strippedPrimeMultiple 15000 551 rows551To600 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows551To600_bound {k : ℕ} (hstart : 551 ≤ k) (hstop : k ≤ 600) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows551To600_ok hstart (show k < 601 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private def rows601To629 : List (List (ℕ × ℕ)) := [
  [],
  [(11, 1), (173, 1), (239, 1), (3613, 1), (4649, 1)],
  [(3, 2), (37, 1), (1609, 1), (9649, 1)],
  [(11, 1), (101, 1), (907, 1)],
  [(41, 1), (271, 1), (1321, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (607, 1), (809, 1), (1213, 1)],
  [],
  [(11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (353, 1), (449, 1), (457, 1), (641, 1), (1409, 1)],
  [(3, 1), (37, 1), (43, 1), (239, 1), (1933, 1), (3191, 1), (4003, 1), (4649, 1)],
  [(11, 1), (41, 1), (271, 1), (733, 1), (1831, 1), (2441, 1), (4637, 1), (9091, 1)],
  [(53, 1), (79, 1), (7333, 1)],
  [(3, 2), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (101, 1), (103, 1), (307, 1), (409, 1), (613, 1), (3061, 1), (4013, 1), (9901, 1)],
  [],
  [(11, 1)],
  [(3, 1), (31, 1), (37, 1), (41, 2), (83, 1), (271, 1), (1231, 1), (11071, 1)],
  [(11, 2), (23, 1), (29, 1), (73, 1), (89, 1), (101, 1), (137, 1), (239, 1), (281, 1), (463, 1), (617, 1), (4093, 1), (4649, 1), (5237, 1), (7841, 1), (8779, 1)],
  [],
  [(3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (619, 1), (1031, 1), (1237, 1)],
  [(2477, 1)],
  [(11, 1), (41, 1), (101, 1), (271, 1), (311, 1), (2791, 1), (3541, 1), (9091, 1), (11161, 1)],
  [(3, 3), (37, 1), (277, 1), (757, 1)],
  [(11, 1)],
  [(239, 1), (4649, 1)],
  [(3, 1), (7, 1), (11, 1), (13, 2), (17, 1), (37, 1), (53, 1), (73, 1), (79, 1), (101, 1), (137, 1), (157, 1), (313, 1), (521, 1), (859, 1), (1249, 1), (3121, 1), (6397, 1), (9901, 1)],
  [(41, 1), (271, 1), (751, 1)],
  [(11, 1), (1879, 1), (5009, 1)],
  [(3, 1), (37, 1), (67, 1)],
  [(11, 1), (101, 1), (4397, 1)],
  []]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows601To629_ok :
    checkStrippedRows strippedPrimeMultiple 15000 601 rows601To629 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem rows601To629_bound {k : ℕ} (hstart : 601 ≤ k) (hstop : k ≤ 629) :
    (repunit k).primeFactors.card < 159 :=
  stripped_bound_of_rows dvd_strippedPrimeMultiple rows601To629_ok hstart (show k < 630 by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem stripped_prefix_bound (k : ℕ) (hk : k ≤ 629) :
    (repunit k).primeFactors.card < 159 := by
  by_cases hz : k = 0
  · subst k
    simp [repunit]
  by_cases h50 : k ≤ 50
  · exact rows1To50_bound (by omega) h50
  by_cases h100 : k ≤ 100
  · exact rows51To100_bound (by omega) h100
  by_cases h150 : k ≤ 150
  · exact rows101To150_bound (by omega) h150
  by_cases h200 : k ≤ 200
  · exact rows151To200_bound (by omega) h200
  by_cases h250 : k ≤ 250
  · exact rows201To250_bound (by omega) h250
  by_cases h300 : k ≤ 300
  · exact rows251To300_bound (by omega) h300
  by_cases h350 : k ≤ 350
  · exact rows301To350_bound (by omega) h350
  by_cases h400 : k ≤ 400
  · exact rows351To400_bound (by omega) h400
  by_cases h450 : k ≤ 450
  · exact rows401To450_bound (by omega) h450
  by_cases h500 : k ≤ 500
  · exact rows451To500_bound (by omega) h500
  by_cases h550 : k ≤ 550
  · exact rows501To550_bound (by omega) h550
  by_cases h600 : k ≤ 600
  · exact rows551To600_bound (by omega) h600
  exact rows601To629_bound (by omega) hk

end RepRecord

theorem OMA.solution : OMA.R_oeis_a328899_R1_H3_R1.H2 := by
  constructor
  · change RepRecord.recordCount 43 = 9
    rw [RepRecord.recordCount_prefix (by decide)]
    decide +kernel
  · intro k hk
    exact RepRecord.stripped_prefix_bound k (by omega)
