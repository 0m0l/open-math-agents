import OMAStatements.S_oeis_a084653
import Mathlib

/-!
# Counterexample to OEIS A084653

The three primes 200723, 1806499, 17663537 have orders 200722, 1806498,
8831768 respectively at base 2. Their product is a pseudoprime. Any other
pseudoprime divisible by one of these primes has cofactor congruent to 1
modulo the corresponding order.

For the two larger primes we check the resulting progressions directly.
For 200723 we split the cofactor at its largest divisor u at most 51.
If the quotient is prime q, then q divides 2^(200723*u-1)-1 and belongs
to a progression. We bound their common divisors by taking gcds with
products of progression terms, skipping indices divisible by 3, 5 or 7
where the window starts at a multiple of 105. Otherwise the least prime divisor of the
quotient gives a small divisor of the cofactor. Its order at base 2
further restricts the progression of possible pseudoprimes.
-/

open OMA.S_oeis_a084653 ArithmeticFunction
namespace Fresh

theorem power_iff (p t : ℕ) :
    (2 : ZMod p)^t = 1 ↔ p ∣ 2^t - 1 := by
  have h : 1 ≤ (2 : ℕ)^t := Nat.one_le_pow t 2 (by decide)
  rw [← Nat.modEq_iff_dvd' h, ← ZMod.natCast_eq_natCast_iff, eq_comm]
  simp

theorem progressions (p d m : ℕ) (hp : p.Prime) 
    (ho : orderOf (2 : ZMod p) = d) (hs : d ∣ p - 1)
    (hm : Psp m) (hpm : p ∣ m) : ∃ j : ℕ, 0 < j ∧ m = p * (d*j + 1) := by
  have hx := orderOf_dvd_of_pow_eq_one ((power_iff p (m-1)).mpr (hpm.trans hm.2.2))
  rw [ho] at hx
  obtain ⟨k,rfl⟩ := hpm
  have hk : 1 < k := by
    by_contra! h
    interval_cases k
    · simpa using hm.1
    · exact hm.2.1 (by simpa using hp)
  have hp1 := hp.one_lt
  have hm1 := hm.1
  have hl : p*k ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p*k)).mpr hx).symm
  have ht : 1 ≡ p [MOD d] := (Nat.modEq_iff_dvd' (by omega)).mpr hs
  have hu : k ≡ 1 [MOD d] := by simpa using (ht.mul_right k).trans hl
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hk.le).mp hu.symm
  refine ⟨j, ?_, ?_⟩
  · by_contra! h
    have hj0 : j = 0 := by omega
    simp [hj0] at hj
    omega
  · congr 1
    omega

theorem ordP : orderOf (2 : ZMod 200723) = 200722 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [power_iff]; decide +kernel
  intro p hp hd
  rw [show 200722 = 2 * 100361 by rfl, hp.dvd_mul] at hd
  rcases hd with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp h
    subst p; rw [ne_eq, power_iff]; decide +kernel
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 100361)).mp h
    subst p; rw [ne_eq, power_iff]; decide +kernel

theorem ordQ : orderOf (2 : ZMod 1806499) = 1806498 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [power_iff]; decide +kernel
  intro p hp hd
  rw [show 1806498 = 2 * (3^2 * 100361) by rfl, hp.dvd_mul, hp.dvd_mul] at hd
  rcases hd with h|h|h
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp h
    subst p; rw [ne_eq, power_iff]; decide +kernel
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h)
    subst p; rw [ne_eq, power_iff]; decide +kernel
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 100361)).mp h
    subst p; rw [ne_eq, power_iff]; decide +kernel

theorem ordR : orderOf (2 : ZMod 17663537) = 8831768 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [power_iff]; decide +kernel
  intro p hp hd
  rw [show 8831768 = 2^3 * (11 * 100361) by rfl, hp.dvd_mul, hp.dvd_mul] at hd
  rcases hd with h|h|h
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h)
    subst p; rw [ne_eq, power_iff]; decide +kernel
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)).mp h
    subst p; rw [ne_eq, power_iff]; decide +kernel
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 100361)).mp h
    subst p; rw [ne_eq, power_iff]; decide +kernel

theorem primeP : Nat.Prime 200723 := by norm_num
theorem primeQ : Nat.Prime 1806499 := by norm_num
set_option maxHeartbeats 2000000 in
theorem primeR : Nat.Prime 17663537 := by norm_num

theorem count : cardFactors 6404902709465794249 = 3 := by
  rw [show 6404902709465794249 = 200723 * (1806499 * 17663537) by rfl,
    cardFactors_mul (by decide) (by decide), cardFactors_mul (by decide) (by decide),
    cardFactors_apply_prime primeP, cardFactors_apply_prime primeQ, cardFactors_apply_prime primeR]

theorem factors : Nat.primeFactors 6404902709465794249 = {200723, 1806499, 17663537} := by
  rw [show 6404902709465794249 = 200723 * (1806499 * 17663537) by rfl,
    Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
    primeP.primeFactors, primeQ.primeFactors, primeR.primeFactors]
  decide

theorem witness : Psp 6404902709465794249 := by
  refine ⟨by decide, fun h => ?_, ?_⟩
  · have hf := cardFactors_apply_prime h
    rw [count] at hf
    exact (by decide : (3 : ℕ) ≠ 1) hf
  · have hc : Nat.Coprime 200723 (1806499 * 17663537) := by decide +kernel
    have ht : Nat.Coprime 1806499 17663537 := by decide +kernel
    have hk (p : ℕ) (ho : orderOf (2 : ZMod p) ∣ 6404902709465794249 - 1) :
        p ∣ 2 ^ (6404902709465794249 - 1) - 1 :=
      (power_iff _ _).mp (orderOf_dvd_iff_pow_eq_one.mp ho)
    exact hc.mul_dvd_of_dvd_of_dvd (hk _ (by rw [ordP]; decide +kernel))
      (ht.mul_dvd_of_dvd_of_dvd (hk _ (by rw [ordQ]; decide +kernel))
        (hk _ (by rw [ordR]; decide +kernel)))

def directPow (m : Nat) : Bool :=
  let e := Nat.sub m 1
  !(Nat.beq (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.mod (Nat.pow 2 (Nat.div e 18014398509481984)) m) 64) (Nat.land (Nat.shiftRight e 48) 63)) m) 64) (Nat.land (Nat.shiftRight e 42) 63)) m) 64) (Nat.land (Nat.shiftRight e 36) 63)) m) 64) (Nat.land (Nat.shiftRight e 30) 63)) m) 64) (Nat.land (Nat.shiftRight e 24) 63)) m) 64) (Nat.land (Nat.shiftRight e 18) 63)) m) 64) (Nat.land (Nat.shiftRight e 12) 63)) m) 64) (Nat.land (Nat.shiftRight e 6) 63)) m) 64) (Nat.land (Nat.shiftRight e 0) 63)) m) 1)

def powM (m : Nat) : Bool :=
  !(Nat.beq (Nat.mod (Nat.sub (Nat.pow 2 (Nat.mod (Nat.sub m 1) 2520)) 1)
    (Nat.gcd m 89588474336436075)) 0) || directPow m

def chunk (m d : Nat) : Nat → Bool
  | 0 =>
    powM (Nat.add m (Nat.mul d 0)) &&
    powM (Nat.add m (Nat.mul d 1)) &&
    powM (Nat.add m (Nat.mul d 2)) &&
    powM (Nat.add m (Nat.mul d 3)) &&
    powM (Nat.add m (Nat.mul d 4)) &&
    powM (Nat.add m (Nat.mul d 5)) &&
    powM (Nat.add m (Nat.mul d 6)) &&
    powM (Nat.add m (Nat.mul d 7)) &&
    powM (Nat.add m (Nat.mul d 8)) &&
    powM (Nat.add m (Nat.mul d 9)) &&
    powM (Nat.add m (Nat.mul d 10)) &&
    powM (Nat.add m (Nat.mul d 11)) &&
    powM (Nat.add m (Nat.mul d 12)) &&
    powM (Nat.add m (Nat.mul d 13)) &&
    powM (Nat.add m (Nat.mul d 14)) &&
    powM (Nat.add m (Nat.mul d 15))
  | l+1 => chunk m d l && chunk (Nat.add m (Nat.shiftLeft d (Nat.add l 4))) d l

theorem bits (e k : ℕ) : Nat.shiftRight e k = e / 2^k := Nat.shiftRight_eq_div_pow e k
theorem digit {m e k r : ℕ}
    (h : r ≡ 2 ^ (e / (2^k*64)) [MOD m]) :
    Nat.mod (Nat.shiftLeft (Nat.pow r 64) (Nat.land (Nat.shiftRight e k) 63)) m ≡
      2^(e / 2^k) [MOD m] := by
  rw [bits]
  change (r^64 <<< ((e / 2^k) &&& (2^6 - 1))) % m ≡ 2^(e / 2^k) [MOD m]
  rw [Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]
  rw [← Nat.div_div_eq_div_mul] at h
  refine (Nat.mod_modEq _ _).trans (((h.pow 64).mul_right _).trans ?_)
  rw [← pow_mul, ← pow_add, Nat.mul_comm _ 64]
  rw [show (2:ℕ)^6 = 64 by rfl, Nat.div_add_mod]


theorem endStep {m b : ℕ} (hm : Psp m)
    (hc : Nat.mod b m ≡ 2^((m - 1) / 2^0) [MOD m]) :
    (!(Nat.beq (Nat.mod b m) 1)) ≠ true := by
  have hv : 2^(m-1) ≡ 1 [MOD m] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow (m-1) 2 (by decide))).mpr hm.2.2).symm
  change b % m ≡ 2^((m-1) / 1) [MOD m] at hc
  rw [Nat.div_one] at hc
  have ha := hc.trans hv
  unfold Nat.ModEq at ha
  rw [Nat.mod_mod, Nat.mod_eq_of_lt hm.1] at ha
  change (!(Nat.beq (b % m) 1)) ≠ true
  rw [ha]
  decide

theorem directExcludes (m : ℕ) (h : directPow m = true) : ¬ Psp m := by
  intro hm
  let e := m - 1
  have h9 := Nat.mod_modEq (2^(e / 18014398509481984)) m
  have h8 := digit (e := e) (k := 48) h9
  have h7 := digit (e := e) (k := 42) h8
  have h6 := digit (e := e) (k := 36) h7
  have h5 := digit (e := e) (k := 30) h6
  have h4 := digit (e := e) (k := 24) h5
  have h3 := digit (e := e) (k := 18) h4
  have h2 := digit (e := e) (k := 12) h3
  have h1 := digit (e := e) (k := 6) h2
  have h0 := digit (e := e) (k := 0) h1
  exact endStep hm h0 h

theorem asPeriod {c t : ℕ} (h : c ∣ 2^t - 1) : 2^t ≡ 1 [MOD c] :=
  ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mpr h).symm

-- First test the common divisor on which the exponent has period 2520.
theorem excludes (m : ℕ) (h : powM m = true) : ¬ Psp m := by
  intro hm
  let c := Nat.gcd m 89588474336436075
  have hc : c ∣ 2^2520 - 1 := (Nat.gcd_dvd_right _ _).trans
    (by decide +kernel : 89588474336436075 ∣ 2^2520 - 1)
  have hx : c ∣ 2^(m-1) - 1 := (Nat.gcd_dvd_left _ _).trans hm.2.2
  have period : 2^2520 ≡ 1 [MOD c] :=
    asPeriod hc
  have full : 2^(m-1) ≡ 1 [MOD c] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mpr hx).symm
  have hr := (period.pow ((m-1)/2520)).mul_left (2^((m-1)%2520))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hr
  have hs : c ∣ 2^((m-1)%2520) - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp (full.symm.trans hr)
  have he : Nat.mod (Nat.sub (Nat.pow 2 (Nat.mod (Nat.sub m 1) 2520)) 1)
      (Nat.gcd m 89588474336436075) = 0 := Nat.mod_eq_zero_of_dvd hs
  unfold powM at h
  rw [he] at h
  exact directExcludes m h hm

def Cover (m d len : ℕ) : Prop := ∀ i < len, ¬ Psp (m + d*i)

theorem link {m d a b : ℕ} (l : Cover m d a) (r : Cover (m + d*a) d b) : Cover m d (a+b) := by
  intro i hi
  by_cases h : i < a
  · exact l i h
  · have hx := r (i-a) (by omega)
    rw [add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega)] at hx
    exact hx

theorem cert {m d l : ℕ} (h : chunk m d l = true) : Cover m d (16 * 2^l) := by
  induction l generalizing m with
  | zero =>
    simp only [chunk, Bool.and_eq_true] at h
    intro i hi
    change i < 16 at hi
    apply excludes
    interval_cases i
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.2
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  | succ l ih =>
    rw [chunk, Bool.and_eq_true] at h
    have hs : Nat.shiftLeft d (Nat.add l 4) = d * (16 * 2^l) := by
      change d <<< (l + 4) = _
      rw [Nat.shiftLeft_eq, pow_add, Nat.mul_comm (2^l)]
      rfl
    rw [hs] at h
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    exact link (ih h.1) (ih h.2)

def a2_0 : PLift (chunk 156000278506953 156000260843416 11 = true) := ⟨ by decide +kernel⟩
def a2_1 : PLift (chunk 5111972547595562441 156000260843416 9 = true) := ⟨ by decide +kernel⟩
def a2_2 : PLift (chunk 6389926684424826313 156000260843416 2 = true) := ⟨ by decide +kernel⟩
def a2_3 : PLift (chunk 6399910701118804937 156000260843416 1 = true) := ⟨ by decide +kernel⟩

def a1_0 : PLift (chunk 3263438637001 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_1 : PLift (chunk 106939561500526537 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_2 : PLift (chunk 213875859562416073 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_3 : PLift (chunk 320812157624305609 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_4 : PLift (chunk 427748455686195145 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_5 : PLift (chunk 534684753748084681 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_6 : PLift (chunk 641621051809974217 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_7 : PLift (chunk 748557349871863753 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_8 : PLift (chunk 855493647933753289 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_9 : PLift (chunk 962429945995642825 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_10 : PLift (chunk 1069366244057532361 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_11 : PLift (chunk 1176302542119421897 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_12 : PLift (chunk 1283238840181311433 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_13 : PLift (chunk 1390175138243200969 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_14 : PLift (chunk 1497111436305090505 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_15 : PLift (chunk 1604047734366980041 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_16 : PLift (chunk 1710984032428869577 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_17 : PLift (chunk 1817920330490759113 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_18 : PLift (chunk 1924856628552648649 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_19 : PLift (chunk 2031792926614538185 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_20 : PLift (chunk 2138729224676427721 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_21 : PLift (chunk 2245665522738317257 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_22 : PLift (chunk 2352601820800206793 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_23 : PLift (chunk 2459538118862096329 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_24 : PLift (chunk 2566474416923985865 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_25 : PLift (chunk 2673410714985875401 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_26 : PLift (chunk 2780347013047764937 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_27 : PLift (chunk 2887283311109654473 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_28 : PLift (chunk 2994219609171544009 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_29 : PLift (chunk 3101155907233433545 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_30 : PLift (chunk 3208092205295323081 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_31 : PLift (chunk 3315028503357212617 3263436830502 11 = true) := ⟨ by decide +kernel⟩

def a1_32 : PLift (chunk 3421964801419102153 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_33 : PLift (chunk 3528901099480991689 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_34 : PLift (chunk 3635837397542881225 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_35 : PLift (chunk 3742773695604770761 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_36 : PLift (chunk 3849709993666660297 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_37 : PLift (chunk 3956646291728549833 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_38 : PLift (chunk 4063582589790439369 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_39 : PLift (chunk 4170518887852328905 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_40 : PLift (chunk 4277455185914218441 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_41 : PLift (chunk 4384391483976107977 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_42 : PLift (chunk 4491327782037997513 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_43 : PLift (chunk 4598264080099887049 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_44 : PLift (chunk 4705200378161776585 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_45 : PLift (chunk 4812136676223666121 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_46 : PLift (chunk 4919072974285555657 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_47 : PLift (chunk 5026009272347445193 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_48 : PLift (chunk 5132945570409334729 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_49 : PLift (chunk 5239881868471224265 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_50 : PLift (chunk 5346818166533113801 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_51 : PLift (chunk 5453754464595003337 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_52 : PLift (chunk 5560690762656892873 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_53 : PLift (chunk 5667627060718782409 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_54 : PLift (chunk 5774563358780671945 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_55 : PLift (chunk 5881499656842561481 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_56 : PLift (chunk 5988435954904451017 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_57 : PLift (chunk 6095372252966340553 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_58 : PLift (chunk 6202308551028230089 3263436830502 11 = true) := ⟨ by decide +kernel⟩
def a1_59 : PLift (chunk 6309244849090119625 3263436830502 10 = true) := ⟨ by decide +kernel⟩
def a1_60 : PLift (chunk 6362712998121064393 3263436830502 9 = true) := ⟨ by decide +kernel⟩
def a1_61 : PLift (chunk 6389447072636536777 3263436830502 8 = true) := ⟨ by decide +kernel⟩
def a1_62 : PLift (chunk 6402814109894272969 3263436830502 5 = true) := ⟨ by decide +kernel⟩
def a1_63 : PLift (chunk 6404484989551489993 3263436830502 3 = true) := ⟨ by decide +kernel⟩

theorem result1 : Cover 3263438637001 3263436830502 1962624 :=
  (link (link (link (link (link (link (cert a1_0.down) (cert a1_1.down)) (link (cert a1_2.down) (cert a1_3.down))) (link (link (cert a1_4.down) (cert a1_5.down)) (link (cert a1_6.down) (cert a1_7.down)))) (link (link (link (cert a1_8.down) (cert a1_9.down)) (link (cert a1_10.down) (cert a1_11.down))) (link (link (cert a1_12.down) (cert a1_13.down)) (link (cert a1_14.down) (cert a1_15.down))))) (link (link (link (link (cert a1_16.down) (cert a1_17.down)) (link (cert a1_18.down) (cert a1_19.down))) (link (link (cert a1_20.down) (cert a1_21.down)) (link (cert a1_22.down) (cert a1_23.down)))) (link (link (link (cert a1_24.down) (cert a1_25.down)) (link (cert a1_26.down) (cert a1_27.down))) (link (link (cert a1_28.down) (cert a1_29.down)) (link (cert a1_30.down) (cert a1_31.down)))))) (link (link (link (link (link (cert a1_32.down) (cert a1_33.down)) (link (cert a1_34.down) (cert a1_35.down))) (link (link (cert a1_36.down) (cert a1_37.down)) (link (cert a1_38.down) (cert a1_39.down)))) (link (link (link (cert a1_40.down) (cert a1_41.down)) (link (cert a1_42.down) (cert a1_43.down))) (link (link (cert a1_44.down) (cert a1_45.down)) (link (cert a1_46.down) (cert a1_47.down))))) (link (link (link (link (cert a1_48.down) (cert a1_49.down)) (link (cert a1_50.down) (cert a1_51.down))) (link (link (cert a1_52.down) (cert a1_53.down)) (link (cert a1_54.down) (cert a1_55.down)))) (link (link (link (cert a1_56.down) (cert a1_57.down)) (link (cert a1_58.down) (cert a1_59.down))) (link (link (cert a1_60.down) (cert a1_61.down)) (link (cert a1_62.down) (cert a1_63.down)))))))
theorem result2 : Cover 156000278506953 156000260843416 41056 :=
  (link (link (cert a2_0.down) (cert a2_1.down)) (link (cert a2_2.down) (cert a2_3.down)))


theorem minimum (p d count : ℕ) (hp : p.Prime)
    (ho : orderOf (2 : ZMod p) = d) (hs : d ∣ p - 1)
    (hn : 6404902709465794249 = p * (d*(count+1)+1))
    (checked : Cover (p * (d + 1)) (p*d) count)
    (m : ℕ) (hlt : m < 6404902709465794249) (hm : Psp m) : ¬p ∣ m := by
  intro hpm
  obtain ⟨j, hj, he⟩ := progressions p d m hp ho hs hm hpm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have hi : i < count := by
    by_contra! hl
    rw [he,hn] at hlt
    exact (not_lt.mpr (Nat.mul_le_mul_left p (Nat.add_le_add_right
      (Nat.mul_le_mul_left d (Nat.succ_le_succ hl)) 1))) hlt
  have heq : m = p * (d + 1) + p*d*i := by rw [he, Nat.succ_eq_add_one]; ring
  exact checked i hi (heq ▸ hm)

theorem finish (left : Cover 40289722729 40289522006 158971920) :
    ¬ (∀ n : ℕ, Psp n → (∀ p ∈ n.primeFactors, ∀ m < n, Psp m → ¬ p ∣ m) →
        cardFactors n = 2) := by
  intro h
  have hs := h 6404902709465794249 witness (by
    rw [factors]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact minimum _ _ 158971920 primeP ordP (by decide) rfl left
    · exact minimum _ _ 1962624 primeQ ordQ (by decide) rfl result1
    · exact minimum _ _ 41056 primeR ordR (by decide) rfl result2)
  rw [count] at hs
  exact (by decide : (3 : ℕ) ≠ 2) hs

def polynomial (x y : ℕ) : ℕ :=
  (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x (Nat.mul 0 y)) (Nat.add x (Nat.mul 126 y))) (Nat.mul (Nat.add x (Nat.mul 250 y)) (Nat.add x (Nat.mul 372 y)))) (Nat.mul (Nat.mul (Nat.add x (Nat.mul 492 y)) (Nat.add x (Nat.mul 610 y))) (Nat.mul (Nat.add x (Nat.mul 726 y)) (Nat.add x (Nat.mul 840 y))))) (Nat.mul (Nat.mul (Nat.mul (Nat.add x (Nat.mul 952 y)) (Nat.add x (Nat.mul 1062 y))) (Nat.mul (Nat.add x (Nat.mul 1170 y)) (Nat.add x (Nat.mul 1276 y)))) (Nat.mul (Nat.mul (Nat.add x (Nat.mul 1380 y)) (Nat.add x (Nat.mul 1482 y))) (Nat.mul (Nat.add x (Nat.mul 1582 y)) (Nat.add x (Nat.mul 1680 y)))))) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x (Nat.mul 1776 y)) (Nat.add x (Nat.mul 1870 y))) (Nat.mul (Nat.add x (Nat.mul 1962 y)) (Nat.add x (Nat.mul 2052 y)))) (Nat.mul (Nat.mul (Nat.add x (Nat.mul 2140 y)) (Nat.add x (Nat.mul 2226 y))) (Nat.mul (Nat.add x (Nat.mul 2310 y)) (Nat.add x (Nat.mul 2392 y))))) (Nat.mul (Nat.mul (Nat.mul (Nat.add x (Nat.mul 2472 y)) (Nat.add x (Nat.mul 2550 y))) (Nat.mul (Nat.add x (Nat.mul 2626 y)) (Nat.add x (Nat.mul 2700 y)))) (Nat.mul (Nat.mul (Nat.add x (Nat.mul 2772 y)) (Nat.add x (Nat.mul 2842 y))) (Nat.mul (Nat.add x (Nat.mul 2910 y)) (Nat.add x (Nat.mul 2976 y))))))) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x (Nat.mul 3040 y)) (Nat.add x (Nat.mul 3102 y))) (Nat.mul (Nat.add x (Nat.mul 3162 y)) (Nat.add x (Nat.mul 3220 y)))) (Nat.mul (Nat.mul (Nat.add x (Nat.mul 3276 y)) (Nat.add x (Nat.mul 3330 y))) (Nat.mul (Nat.add x (Nat.mul 3382 y)) (Nat.add x (Nat.mul 3432 y))))) (Nat.mul (Nat.mul (Nat.mul (Nat.add x (Nat.mul 3480 y)) (Nat.add x (Nat.mul 3526 y))) (Nat.mul (Nat.add x (Nat.mul 3570 y)) (Nat.add x (Nat.mul 3612 y)))) (Nat.mul (Nat.mul (Nat.add x (Nat.mul 3652 y)) (Nat.add x (Nat.mul 3690 y))) (Nat.mul (Nat.add x (Nat.mul 3726 y)) (Nat.add x (Nat.mul 3760 y)))))) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x (Nat.mul 3792 y)) (Nat.add x (Nat.mul 3822 y))) (Nat.mul (Nat.add x (Nat.mul 3850 y)) (Nat.add x (Nat.mul 3876 y)))) (Nat.mul (Nat.mul (Nat.add x (Nat.mul 3900 y)) (Nat.add x (Nat.mul 3922 y))) (Nat.mul (Nat.add x (Nat.mul 3942 y)) (Nat.add x (Nat.mul 3960 y))))) (Nat.mul (Nat.mul (Nat.mul (Nat.add x (Nat.mul 3976 y)) (Nat.add x (Nat.mul 3990 y))) (Nat.mul (Nat.add x (Nat.mul 4002 y)) (Nat.add x (Nat.mul 4012 y)))) (Nat.mul (Nat.mul (Nat.add x (Nat.mul 4020 y)) (Nat.add x (Nat.mul 4026 y))) (Nat.mul (Nat.add x (Nat.mul 4030 y)) (Nat.add x (Nat.mul 4032 y))))))))

set_option maxHeartbeats 3000000 in
theorem divpoly (x y i : ℕ) (hi : i < 64) :
    x + i * (127-i) * y ∣ polynomial x y := by
  unfold polynomial
  interval_cases i
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _) _)

def paired (m d : ℕ) : ℕ :=
  polynomial (Nat.mul m (Nat.add m (Nat.mul 127 d))) (Nat.mul d d)

theorem divpair (m d i : ℕ) (hi : i < 128) : m + i*d ∣ paired m d := by
  have h : (m + i*d)*(m + (127-i)*d) ∣ paired m d := by
    unfold paired
    have he : (m + i*d)*(m + (127-i)*d) =
        m * (m + 127*d) + i*(127-i)*(d*d) := by
      have ht : 127 = i + (127-i) := by omega
      conv => rhs; lhs; rhs; rhs; lhs; rw [ht]
      ring
    rw [he]
    by_cases h : i < 64
    · exact divpoly _ _ _ h
    · have hh := divpoly (m*(m+127*d)) (d*d) (127-i) (by omega)
      rw [show 127-(127-i) = i by omega, Nat.mul_comm (127-i) i] at hh
      exact hh
  exact (dvd_mul_right _ _).trans h

def window (m d : ℕ) : ℕ → ℕ
  | 0 => paired m d
  | l+1 => Nat.mul (window m d l)
      (window (Nat.add m (Nat.shiftLeft d (Nat.add l 7))) d l)

def blocks (m d c w : ℕ) : ℕ → ℕ
  | 0 => Nat.mod (window m d w) c
  | l+1 => Nat.mod (Nat.mul (blocks m d c w l)
      (blocks (Nat.add m (Nat.shiftLeft d (Nat.add l (Nat.add w 7)))) d c w l)) c

theorem divwindow (m d w i : ℕ) (hi : i < 2^(w+7)) :
    m + i*d ∣ window m d w := by
  induction w generalizing m i with
  | zero => exact divpair _ _ _ hi
  | succ w ih =>
    rw [show w+1+7 = w+7+1 by omega, pow_succ] at hi
    rw [window]
    change _ ∣ window m d w * window (m + (d <<< (w+7))) d w
    by_cases h : i < 2^(w+7)
    · exact dvd_mul_of_dvd_left (ih m i h) _
    · rw [Nat.shiftLeft_eq, Nat.mul_comm d]
      have ht := ih (m + 2^(w+7)*d) (i-2^(w+7)) (by omega)
      rw [add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)] at ht
      exact dvd_mul_of_dvd_right ht _

theorem divblocks (m d c w l i : ℕ) (hi : i < 2^(l+(w+7))) (hc : m+i*d ∣ c) :
    m+i*d ∣ blocks m d c w l := by
  induction l generalizing m i with
  | zero =>
    rw [Nat.zero_add] at hi
    exact (Nat.dvd_mod_iff hc).mpr (divwindow _ _ _ _ hi)
  | succ l ih =>
    rw [Nat.succ_add, pow_succ] at hi
    rw [blocks]
    apply (Nat.dvd_mod_iff hc).mpr
    change _ ∣ blocks m d c w l * blocks (m + (d <<< (l+(w+7)))) d c w l
    by_cases h : i < 2^(l+(w+7))
    · exact dvd_mul_of_dvd_left (ih m i h hc) _
    · rw [Nat.shiftLeft_eq, Nat.mul_comm d]
      let a := 2^(l+(w+7))
      have he : m + a*d + (i-a)*d = m+i*d := by
        rw [add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (show a ≤ i from Nat.le_of_not_lt h)]
      have ht := ih (m + a*d) (i-a) (by unfold a; omega) (by rw [he]; exact hc)
      rw [he] at ht
      exact dvd_mul_of_dvd_right ht _

def good (m d c g n : ℕ) := ∀ i < n, (m+i*d).Prime → m + i*d ∣ c → m + i*d ∣ g

theorem branch {m d c g w l : ℕ}
    (h : Nat.mod g (Nat.gcd (blocks m d c w l) c) = 0) : good m d c g (2^(l+(w+7))) := by
  exact fun i hi _ hc => (Nat.dvd_gcd (divblocks m d c w l i hi hc) hc).trans
    (Nat.dvd_of_mod_eq_zero h)

theorem extend {m d c g a b : ℕ} (hl : good m d c g a) (hr : good (m + a*d) d c g b) :
    good m d c g (a+b) := by
  intro i hi
  by_cases h : i < a
  · exact hl _ h
  · have hs := hr (i-a) (by omega)
    rw [add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)] at hs
    exact hs

theorem overlap {m d c g a b k : ℕ} (hl : good m d c g a) (hr : good (m + k*d) d c g b)
    (hk : k ≤ a) : good m d c g (k+b) := by
  intro i hi
  by_cases h : i < k
  · exact hl _ (h.trans_le hk)
  · have hs := hr (i-k) (by omega)
    rw [add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)] at hs
    exact hs

-- Start each window at a multiple of 3, 5 and 7. Of the 105 indices,
-- only 48 can yield primes. Pair them by reflection in the window.
def wheelPoly (x y : ℕ) : ℕ :=
  (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x (Nat.mul 104 y)) (Nat.mul (Nat.add x (Nat.mul 206 y)) (Nat.add x (Nat.mul 404 y)))) (Nat.mul (Nat.add x (Nat.mul 776 y)) (Nat.mul (Nat.add x (Nat.mul 1034 y)) (Nat.add x (Nat.mul 1196 y))))) (Nat.mul (Nat.mul (Nat.add x (Nat.mul 1424 y)) (Nat.mul (Nat.add x (Nat.mul 1496 y)) (Nat.add x (Nat.mul 1634 y)))) (Nat.mul (Nat.add x (Nat.mul 1826 y)) (Nat.mul (Nat.add x (Nat.mul 1886 y)) (Nat.add x (Nat.mul 2054 y)))))) (Nat.mul (Nat.mul (Nat.mul (Nat.add x (Nat.mul 2204 y)) (Nat.mul (Nat.add x (Nat.mul 2294 y)) (Nat.add x (Nat.mul 2336 y)))) (Nat.mul (Nat.add x (Nat.mul 2414 y)) (Nat.mul (Nat.add x (Nat.mul 2516 y)) (Nat.add x (Nat.mul 2546 y))))) (Nat.mul (Nat.mul (Nat.add x (Nat.mul 2624 y)) (Nat.mul (Nat.add x (Nat.mul 2666 y)) (Nat.add x (Nat.mul 2684 y)))) (Nat.mul (Nat.add x (Nat.mul 2714 y)) (Nat.mul (Nat.add x (Nat.mul 2726 y)) (Nat.add x (Nat.mul 2756 y)))))))

set_option maxHeartbeats 3000000 in
theorem wheelIndex (x y i : ℕ) (hi : i < 105) (hc : Nat.gcd i 105 = 1) :
    x + i * (105-i) * y ∣ wheelPoly x y := by
  unfold wheelPoly
  interval_cases i
  · exact False.elim ((by decide : ¬ Nat.gcd 0 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 3 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 5 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 6 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 7 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 9 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 10 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 12 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 14 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 15 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 18 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 20 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 21 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 24 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 25 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 27 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 28 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 30 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 33 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 35 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 36 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 39 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 40 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 42 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 45 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 48 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 49 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 50 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 51 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 54 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 55 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 56 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 57 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 60 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 63 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 65 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 66 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 69 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 70 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 72 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 75 105 = 1) hc)
  · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 77 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 78 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 80 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 81 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 84 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 85 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 87 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 90 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 91 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 93 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 95 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 96 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 98 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 99 105 = 1) hc)
  · exact False.elim ((by decide : ¬ Nat.gcd 100 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _) _)
  · exact False.elim ((by decide : ¬ Nat.gcd 102 105 = 1) hc)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)

def wheelProduct (m d c w : ℕ) : ℕ → ℕ
  | 0 => wheelPoly (Nat.mul m (Nat.add m (Nat.mul 105 d))) (Nat.mul d d)
  | n+1 =>
    let z := Nat.mul (wheelProduct m d c w n)
      (wheelProduct (Nat.add m (Nat.shiftLeft (Nat.mul 105 d) n)) d c w n)
    bif Nat.ble n w then z else Nat.mod z c

theorem wheelDiv (m d c w n i : ℕ) (hm : 105 < m) (hm' : 105 ∣ m)
    (hi : i < 105 * 2^n) (hp : (m+i*d).Prime) (hc : m+i*d ∣ c) :
    m+i*d ∣ wheelProduct m d c w n := by
  induction n generalizing m i with
  | zero =>
    have hi' : i < 105 := by simpa using hi
    have he : Nat.gcd i 105 = 1 := by
      have hu := Nat.gcd_dvd_right i 105
      have ht : Nat.gcd i 105 ∣ m+i*d :=
        dvd_add (hu.trans hm') (dvd_mul_of_dvd_left (Nat.gcd_dvd_left i 105) d)
      rcases (Nat.dvd_prime hp).mp ht with h|h
      · exact h
      · have := Nat.le_of_dvd (by decide : 0 < 105) hu
        omega
    have hh : (m+i*d)*(m+(105-i)*d) ∣
        wheelPoly (m*(m+105*d)) (d*d) := by
      have hx : (m+i*d)*(m+(105-i)*d) =
          m*(m+105*d) + i*(105-i)*(d*d) := by
        have h : 105 = i + (105-i) := by omega
        conv => rhs; lhs; rhs; rhs; lhs; rw [h]
        ring
      rw [hx]
      exact wheelIndex _ _ i hi' he
    exact (dvd_mul_right _ _).trans hh
  | succ n ih =>
    let a := 105 * 2^n
    rw [pow_succ, ← mul_assoc] at hi
    have ht : m+i*d ∣ wheelProduct m d c w n * wheelProduct (m+a*d) d c w n := by
      by_cases h : i < a
      · exact dvd_mul_of_dvd_left (ih m i hm hm' h hp hc) _
      have hx : m+a*d+(i-a)*d = m+i*d := by
        rw [add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]
      have ha : 105 ∣ m+a*d := dvd_add hm' (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      have hb := ih (m+a*d) (i-a) (by omega) ha (by unfold a at *; omega)
        (by rw [hx]; exact hp) (by rw [hx]; exact hc)
      rw [hx] at hb
      exact dvd_mul_of_dvd_right hb _
    have hs : Nat.shiftLeft (Nat.mul 105 d) n = a*d := by
      change (105*d) <<< n = a*d
      rw [Nat.shiftLeft_eq, Nat.mul_right_comm]
    rw [wheelProduct, hs]
    cases Nat.ble n w
    · exact (Nat.dvd_mod_iff hc).mpr ht
    · exact ht

theorem wheelBranch {m d c g w n : ℕ} (hm : 105 < m) (hm' : 105 ∣ m)
    (h : Nat.mod g (Nat.gcd (wheelProduct m d c w n) c) = 0) :
    good m d c g (105 * 2^n) := by
  exact fun i hi hp hc => (Nat.dvd_gcd (wheelDiv m d c w n i hm hm' hi hp hc) hc).trans
    (Nat.dvd_of_mod_eq_zero h)

def K : Nat := 13372477493552802137730694707478973075249077111924625039725420082740961528278551284828276796015813181527539752988792824104161576841170718606614004916024991273932827667649317762976694850388846845885246766695024417056792411109964873116302652161774413274847634875486760316355655986853321514456545223162769857594978170273159745394056908418453710941377288018909842114696199761393094958194818952796364555607538598879051704793840139426034830786085702324408925503526119558196480836003984069137558719954346064731884316864278068816476675464140758404497328799453094965104083755300333907358786890460784613647553680495470537374341059849790345153270402888688217036859196817547278437096892402463658647299463696779426677383358307999402427728850709528225482386272312057225599453250791747547007474654805928181905824658752817376534978078632405527402899573507025949546155246193792773350395163364364480858911536040970462045306911215814804383220096747582211554527874220927850604104145580216012429989076742011921698973741675973190

def leaf0 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 13) 1 then 17 else 13
def leaf1 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 23) 1 then 29 else 23
def leaf2 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 19) 1 then (leaf1 y) else 19
def leaf3 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 221) 1 then (leaf2 y) else (leaf0 y)
def leaf4 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 31) 1 then 37 else 31
def leaf5 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 43) 1 then 47 else 43
def leaf6 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 41) 1 then (leaf5 y) else 41
def leaf7 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1147) 1 then (leaf6 y) else (leaf4 y)
def leaf8 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2800733) 1 then (leaf7 y) else (leaf3 y)
def leaf9 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 53) 1 then 59 else 53
def leaf10 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 67) 1 then 71 else 67
def leaf11 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 61) 1 then (leaf10 y) else 61
def leaf12 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 3127) 1 then (leaf11 y) else (leaf9 y)
def leaf13 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 79) 1 then 83 else 79
def leaf14 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 73) 1 then (leaf13 y) else 73
def leaf15 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 97) 1 then 101 else 97
def leaf16 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 89) 1 then (leaf15 y) else 89
def leaf17 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 478661) 1 then (leaf16 y) else (leaf14 y)
def leaf18 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 907383479) 1 then (leaf17 y) else (leaf12 y)
def leaf19 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 266186053068611) 1 then (leaf18 y) else (leaf8 y)
def leaf20 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 103) 1 then 107 else 103
def leaf21 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 113) 1 then 127 else 113
def leaf22 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 109) 1 then (leaf21 y) else 109
def leaf23 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 11021) 1 then (leaf22 y) else (leaf20 y)
def leaf24 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 137) 1 then 139 else 137
def leaf25 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 131) 1 then (leaf24 y) else 131
def leaf26 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 151) 1 then 157 else 151
def leaf27 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 149) 1 then (leaf26 y) else 149
def leaf28 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2494633) 1 then (leaf27 y) else (leaf25 y)
def leaf29 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 17239698439) 1 then (leaf28 y) else (leaf23 y)
def leaf30 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 163) 1 then 167 else 163
def leaf31 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 179) 1 then 181 else 179
def leaf32 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 173) 1 then (leaf31 y) else 173
def leaf33 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 27221) 1 then (leaf32 y) else (leaf30 y)
def leaf34 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 193) 1 then 197 else 193
def leaf35 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 191) 1 then (leaf34 y) else 191
def leaf36 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 211) 1 then 223 else 211
def leaf37 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 199) 1 then (leaf36 y) else 199
def leaf38 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 7262011) 1 then (leaf37 y) else (leaf35 y)
def leaf39 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 152574439967) 1 then (leaf38 y) else (leaf33 y)
def leaf40 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 151914488591452037299241) 1 then (leaf39 y) else (leaf29 y)
def leaf41 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 100806218337011844545481955359526997) 1 then (leaf40 y) else (leaf19 y)
def leaf42 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 227) 1 then 229 else 227
def leaf43 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 239) 1 then 241 else 239
def leaf44 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 233) 1 then (leaf43 y) else 233
def leaf45 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 51983) 1 then (leaf44 y) else (leaf42 y)
def leaf46 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 251) 1 then 257 else 251
def leaf47 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 269) 1 then 271 else 269
def leaf48 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 263) 1 then (leaf47 y) else 263
def leaf49 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 64507) 1 then (leaf48 y) else (leaf46 y)
def leaf50 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 697641334361) 1 then (leaf49 y) else (leaf45 y)
def leaf51 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 277) 1 then 281 else 277
def leaf52 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 293) 1 then 307 else 293
def leaf53 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 283) 1 then (leaf52 y) else 283
def leaf54 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 77837) 1 then (leaf53 y) else (leaf51 y)
def leaf55 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 313) 1 then 317 else 313
def leaf56 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 311) 1 then (leaf55 y) else 311
def leaf57 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 337) 1 then 347 else 337
def leaf58 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 331) 1 then (leaf57 y) else 331
def leaf59 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 30857731) 1 then (leaf58 y) else (leaf56 y)
def leaf60 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1981429024321) 1 then (leaf59 y) else (leaf54 y)
def leaf61 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 862812380681998825780799) 1 then (leaf60 y) else (leaf50 y)
def leaf62 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 349) 1 then 353 else 349
def leaf63 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 367) 1 then 373 else 367
def leaf64 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 359) 1 then (leaf63 y) else 359
def leaf65 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 123197) 1 then (leaf64 y) else (leaf62 y)
def leaf66 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 383) 1 then 389 else 383
def leaf67 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 379) 1 then (leaf66 y) else 379
def leaf68 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 401) 1 then 409 else 401
def leaf69 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 397) 1 then (leaf68 y) else 397
def leaf70 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 56466073) 1 then (leaf69 y) else (leaf67 y)
def leaf71 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 6054377229193) 1 then (leaf70 y) else (leaf65 y)
def leaf72 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 419) 1 then 421 else 419
def leaf73 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 433) 1 then 439 else 433
def leaf74 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 431) 1 then (leaf73 y) else 431
def leaf75 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 176399) 1 then (leaf74 y) else (leaf72 y)
def leaf76 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 449) 1 then 457 else 449
def leaf77 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 443) 1 then (leaf76 y) else 443
def leaf78 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 463) 1 then 467 else 463
def leaf79 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 461) 1 then (leaf78 y) else 461
def leaf80 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 90900499) 1 then (leaf79 y) else (leaf77 y)
def leaf81 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 14451928543303) 1 then (leaf80 y) else (leaf75 y)
def leaf82 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 22259492044924045978814266997) 1 then (leaf81 y) else (leaf71 y)
def leaf83 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2041955375257838965537176697780680014924140598139541) 1 then (leaf82 y) else (leaf61 y)
def leaf84 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 158878671786723773361486824913479104909004464482827611523576821229432066368466522603) 1 then (leaf83 y) else (leaf41 y)
def leaf85 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 479) 1 then 487 else 479
def leaf86 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 499) 1 then 503 else 499
def leaf87 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 491) 1 then (leaf86 y) else 491
def leaf88 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 233273) 1 then (leaf87 y) else (leaf85 y)
def leaf89 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 509) 1 then 521 else 509
def leaf90 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 541) 1 then 547 else 541
def leaf91 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 523) 1 then (leaf90 y) else 523
def leaf92 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 265189) 1 then (leaf91 y) else (leaf89 y)
def leaf93 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 28748454181871) 1 then (leaf92 y) else (leaf88 y)
def leaf94 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 557) 1 then 563 else 557
def leaf95 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 571) 1 then 577 else 571
def leaf96 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 569) 1 then (leaf95 y) else 569
def leaf97 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 313591) 1 then (leaf96 y) else (leaf94 y)
def leaf98 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 593) 1 then 599 else 593
def leaf99 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 587) 1 then (leaf98 y) else 587
def leaf100 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 607) 1 then 613 else 607
def leaf101 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 601) 1 then (leaf100 y) else 601
def leaf102 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 208506509) 1 then (leaf101 y) else (leaf99 y)
def leaf103 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 58787877132293) 1 then (leaf102 y) else (leaf97 y)
def leaf104 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1179930108852407842084867199) 1 then (leaf103 y) else (leaf93 y)
def leaf105 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 617) 1 then 619 else 617
def leaf106 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 641) 1 then 643 else 641
def leaf107 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 631) 1 then (leaf106 y) else 631
def leaf108 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 381923) 1 then (leaf107 y) else (leaf105 y)
def leaf109 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 653) 1 then 659 else 653
def leaf110 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 647) 1 then (leaf109 y) else 647
def leaf111 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 673) 1 then 677 else 673
def leaf112 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 661) 1 then (leaf111 y) else 661
def leaf113 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 278421569) 1 then (leaf112 y) else (leaf110 y)
def leaf114 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 99328568082319) 1 then (leaf113 y) else (leaf108 y)
def leaf115 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 683) 1 then 691 else 683
def leaf116 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 709) 1 then 719 else 709
def leaf117 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 701) 1 then (leaf116 y) else 701
def leaf118 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 471953) 1 then (leaf117 y) else (leaf115 y)
def leaf119 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 733) 1 then 739 else 733
def leaf120 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 727) 1 then (leaf119 y) else 727
def leaf121 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 751) 1 then 757 else 751
def leaf122 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 743) 1 then (leaf121 y) else 743
def leaf123 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 393806449) 1 then (leaf122 y) else (leaf120 y)
def leaf124 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 168652154886863) 1 then (leaf123 y) else (leaf118 y)
def leaf125 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 8328796360133942477159268938791) 1 then (leaf124 y) else (leaf114 y)
def leaf126 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 3234352243146484166830895146464404889157943155478651620733) 1 then (leaf125 y) else (leaf104 y)
def leaf127 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 761) 1 then 769 else 761
def leaf128 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 787) 1 then 797 else 787
def leaf129 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 773) 1 then (leaf128 y) else 773
def leaf130 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 585209) 1 then (leaf129 y) else (leaf127 y)
def leaf131 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 811) 1 then 821 else 811
def leaf132 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 809) 1 then (leaf131 y) else 809
def leaf133 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 827) 1 then 829 else 827
def leaf134 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 823) 1 then (leaf133 y) else 823
def leaf135 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 538657279) 1 then (leaf134 y) else (leaf132 y)
def leaf136 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 283741946846123) 1 then (leaf135 y) else (leaf130 y)
def leaf137 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 839) 1 then 853 else 839
def leaf138 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 859) 1 then 863 else 859
def leaf139 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 857) 1 then (leaf138 y) else 857
def leaf140 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 715667) 1 then (leaf139 y) else (leaf137 y)
def leaf141 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 881) 1 then 883 else 881
def leaf142 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 877) 1 then (leaf141 y) else 877
def leaf143 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 907) 1 then 911 else 907
def leaf144 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 887) 1 then (leaf143 y) else 887
def leaf145 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 682238471) 1 then (leaf144 y) else (leaf142 y)
def leaf146 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 454669449217223) 1 then (leaf145 y) else (leaf140 y)
def leaf147 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 86237459203735678600559273545453) 1 then (leaf146 y) else (leaf136 y)
def leaf148 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 919) 1 then 929 else 919
def leaf149 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 941) 1 then 947 else 941
def leaf150 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 937) 1 then (leaf149 y) else 937
def leaf151 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 853751) 1 then (leaf150 y) else (leaf148 y)
def leaf152 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 967) 1 then 971 else 967
def leaf153 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 953) 1 then (leaf152 y) else 953
def leaf154 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 983) 1 then 991 else 983
def leaf155 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 977) 1 then (leaf154 y) else 977
def leaf156 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 894826021) 1 then (leaf155 y) else (leaf153 y)
def leaf157 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 712870131632249) 1 then (leaf156 y) else (leaf151 y)
def leaf158 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 997) 1 then 1009 else 997
def leaf159 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1019) 1 then 1021 else 1019
def leaf160 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1013) 1 then (leaf159 y) else 1013
def leaf161 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1005973) 1 then (leaf160 y) else (leaf158 y)
def leaf162 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1033) 1 then 1039 else 1033
def leaf163 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1031) 1 then (leaf162 y) else 1031
def leaf164 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1051) 1 then 1061 else 1051
def leaf165 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1049) 1 then (leaf164 y) else 1049
def leaf166 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1106558897) 1 then (leaf165 y) else (leaf163 y)
def leaf167 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1060219276168951) 1 then (leaf166 y) else (leaf161 y)
def leaf168 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 607114715153373363102161771604149) 1 then (leaf167 y) else (leaf157 y)
def leaf169 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 19605468064707615841408744612972396334403329418049839448358449351) 1 then (leaf168 y) else (leaf147 y)
def leaf170 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 755733907635312041370265584433191727912095535682833813054090849732692145134392772642453313178306159297503358768358981761) 1 then (leaf169 y) else (leaf126 y)
def leaf171 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 945622869245966929207710293507354167791342574737988691614111478239165924525539677897458107811518577658236415897908255711218188706075719282044339958078765116495182474309529562056760833156359367) 1 then (leaf170 y) else (leaf84 y)
def leaf172 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1063) 1 then 1069 else 1063
def leaf173 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1091) 1 then 1093 else 1091
def leaf174 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1087) 1 then (leaf173 y) else 1087
def leaf175 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1136347) 1 then (leaf174 y) else (leaf172 y)
def leaf176 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1097) 1 then 1103 else 1097
def leaf177 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1117) 1 then 1123 else 1117
def leaf178 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1109) 1 then (leaf177 y) else 1109
def leaf179 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1209991) 1 then (leaf178 y) else (leaf176 y)
def leaf180 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1472941255142507) 1 then (leaf179 y) else (leaf175 y)
def leaf181 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1129) 1 then 1151 else 1129
def leaf182 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1163) 1 then 1171 else 1163
def leaf183 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1153) 1 then (leaf182 y) else 1153
def leaf184 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1299479) 1 then (leaf183 y) else (leaf181 y)
def leaf185 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1187) 1 then 1193 else 1187
def leaf186 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1181) 1 then (leaf185 y) else 1181
def leaf187 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1213) 1 then 1217 else 1213
def leaf188 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1201) 1 then (leaf187 y) else 1201
def leaf189 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1672403471) 1 then (leaf188 y) else (leaf186 y)
def leaf190 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2040493344884551) 1 then (leaf189 y) else (leaf184 y)
def leaf191 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2479316906635204646504091026503) 1 then (leaf190 y) else (leaf180 y)
def leaf192 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1223) 1 then 1229 else 1223
def leaf193 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1237) 1 then 1249 else 1237
def leaf194 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1231) 1 then (leaf193 y) else 1231
def leaf195 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1503067) 1 then (leaf194 y) else (leaf192 y)
def leaf196 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1277) 1 then 1279 else 1277
def leaf197 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1259) 1 then (leaf196 y) else 1259
def leaf198 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1289) 1 then 1291 else 1289
def leaf199 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1283) 1 then (leaf198 y) else 1283
def leaf200 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2056303297) 1 then (leaf199 y) else (leaf197 y)
def leaf201 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2858699665546201) 1 then (leaf200 y) else (leaf195 y)
def leaf202 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1297) 1 then 1301 else 1297
def leaf203 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1307) 1 then 1319 else 1307
def leaf204 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1303) 1 then (leaf203 y) else 1303
def leaf205 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1687397) 1 then (leaf204 y) else (leaf202 y)
def leaf206 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1327) 1 then 1361 else 1327
def leaf207 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1321) 1 then (leaf206 y) else 1321
def leaf208 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1373) 1 then 1381 else 1373
def leaf209 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1367) 1 then (leaf208 y) else 1367
def leaf210 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2385788087) 1 then (leaf209 y) else (leaf207 y)
def leaf211 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 3790374062238503) 1 then (leaf210 y) else (leaf205 y)
def leaf212 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 12550514179409645379525348134302849) 1 then (leaf211 y) else (leaf201 y)
def leaf213 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 15000394169643302696171480658920598897900628325146119709781265523) 1 then (leaf212 y) else (leaf191 y)
def leaf214 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1399) 1 then 1409 else 1399
def leaf215 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1427) 1 then 1429 else 1427
def leaf216 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1423) 1 then (leaf215 y) else 1423
def leaf217 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1971191) 1 then (leaf216 y) else (leaf214 y)
def leaf218 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1439) 1 then 1447 else 1439
def leaf219 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1433) 1 then (leaf218 y) else 1433
def leaf220 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1453) 1 then 1459 else 1453
def leaf221 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1451) 1 then (leaf220 y) else 1451
def leaf222 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2983839889) 1 then (leaf221 y) else (leaf219 y)
def leaf223 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 5719918088804119) 1 then (leaf222 y) else (leaf217 y)
def leaf224 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1471) 1 then 1481 else 1471
def leaf225 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1487) 1 then 1489 else 1487
def leaf226 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1483) 1 then (leaf225 y) else 1483
def leaf227 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2178551) 1 then (leaf226 y) else (leaf224 y)
def leaf228 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1499) 1 then 1511 else 1499
def leaf229 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1493) 1 then (leaf228 y) else 1493
def leaf230 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1531) 1 then 1543 else 1531
def leaf231 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1523) 1 then (leaf230 y) else 1523
def leaf232 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 3381628577) 1 then (leaf231 y) else (leaf229 y)
def leaf233 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 7153433571594019) 1 then (leaf232 y) else (leaf227 y)
def leaf234 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 52499315823613481965760743592188907) 1 then (leaf233 y) else (leaf223 y)
def leaf235 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1549) 1 then 1553 else 1549
def leaf236 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1567) 1 then 1571 else 1567
def leaf237 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1559) 1 then (leaf236 y) else 1559
def leaf238 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2405597) 1 then (leaf237 y) else (leaf235 y)
def leaf239 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1583) 1 then 1597 else 1583
def leaf240 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1579) 1 then (leaf239 y) else 1579
def leaf241 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1607) 1 then 1609 else 1607
def leaf242 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1601) 1 then (leaf241 y) else 1601
def leaf243 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 3991792529) 1 then (leaf242 y) else (leaf240 y)
def leaf244 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 9232390600875311) 1 then (leaf243 y) else (leaf238 y)
def leaf245 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1613) 1 then 1619 else 1613
def leaf246 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1627) 1 then 1637 else 1627
def leaf247 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1621) 1 then (leaf246 y) else 1621
def leaf248 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2611447) 1 then (leaf247 y) else (leaf245 y)
def leaf249 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1663) 1 then 1667 else 1663
def leaf250 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1657) 1 then (leaf249 y) else 1657
def leaf251 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1693) 1 then 1697 else 1693
def leaf252 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1669) 1 then (leaf251 y) else 1669
def leaf253 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 4593570197) 1 then (leaf252 y) else (leaf250 y)
def leaf254 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 11274582357260213) 1 then (leaf253 y) else (leaf248 y)
def leaf255 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 152561652419502870721487248915027297) 1 then (leaf254 y) else (leaf244 y)
def leaf256 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 4569146860056351802312063261597457236920492692742657212533624995066119) 1 then (leaf255 y) else (leaf234 y)
def leaf257 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 4412765585777701181443614385738703932894291674537391998044881891377443562007910472235694632020735578483934362663473654845943309665637) 1 then (leaf256 y) else (leaf213 y)
def leaf258 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1699) 1 then 1709 else 1699
def leaf259 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1723) 1 then 1733 else 1723
def leaf260 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1721) 1 then (leaf259 y) else 1721
def leaf261 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2903591) 1 then (leaf260 y) else (leaf258 y)
def leaf262 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1741) 1 then 1747 else 1741
def leaf263 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1759) 1 then 1777 else 1759
def leaf264 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1753) 1 then (leaf263 y) else 1753
def leaf265 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 3041527) 1 then (leaf264 y) else (leaf262 y)
def leaf266 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 14921076331161449) 1 then (leaf265 y) else (leaf261 y)
def leaf267 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1783) 1 then 1787 else 1783
def leaf268 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1801) 1 then 1811 else 1801
def leaf269 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1789) 1 then (leaf268 y) else 1789
def leaf270 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 3186221) 1 then (leaf269 y) else (leaf267 y)
def leaf271 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1831) 1 then 1847 else 1831
def leaf272 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1823) 1 then (leaf271 y) else 1823
def leaf273 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1867) 1 then 1871 else 1867
def leaf274 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1861) 1 then (leaf273 y) else 1861
def leaf275 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 6165125311) 1 then (leaf274 y) else (leaf272 y)
def leaf276 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 18591669883573459) 1 then (leaf275 y) else (leaf270 y)
def leaf277 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 248672071147577339643853754987417) 1 then (leaf276 y) else (leaf266 y)
def leaf278 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1873) 1 then 1877 else 1873
def leaf279 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1889) 1 then 1901 else 1889
def leaf280 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1879) 1 then (leaf279 y) else 1879
def leaf281 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 3515621) 1 then (leaf280 y) else (leaf278 y)
def leaf282 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1913) 1 then 1931 else 1913
def leaf283 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1907) 1 then (leaf282 y) else 1907
def leaf284 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1949) 1 then 1951 else 1949
def leaf285 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1933) 1 then (leaf284 y) else 1933
def leaf286 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 7044463721) 1 then (leaf285 y) else (leaf283 y)
def leaf287 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 23721541361298551) 1 then (leaf286 y) else (leaf281 y)
def leaf288 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1973) 1 then 1979 else 1973
def leaf289 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1993) 1 then 1997 else 1993
def leaf290 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1987) 1 then (leaf289 y) else 1987
def leaf291 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 3904567) 1 then (leaf290 y) else (leaf288 y)
def leaf292 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2003) 1 then 2011 else 2003
def leaf293 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1999) 1 then (leaf292 y) else 1999
def leaf294 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2027) 1 then 2029 else 2027
def leaf295 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2017) 1 then (leaf294 y) else 2017
def leaf296 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 8052037967) 1 then (leaf295 y) else (leaf293 y)
def leaf297 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 30878493949287209) 1 then (leaf296 y) else (leaf291 y)
def leaf298 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 1228264229837604907319423661184139657) 1 then (leaf297 y) else (leaf287 y)
def leaf299 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 185289921744282735053814502684644587444726033907301273575048871058941) 1 then (leaf298 y) else (leaf277 y)
def leaf300 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2039) 1 then 2053 else 2039
def leaf301 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2069) 1 then 2081 else 2069
def leaf302 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2063) 1 then (leaf301 y) else 2063
def leaf303 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 4186067) 1 then (leaf302 y) else (leaf300 y)
def leaf304 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2087) 1 then 2089 else 2087
def leaf305 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2083) 1 then (leaf304 y) else 2083
def leaf306 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2111) 1 then 2113 else 2111
def leaf307 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2099) 1 then (leaf306 y) else 2099
def leaf308 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 9081344669) 1 then (leaf307 y) else (leaf305 y)
def leaf309 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 37182447550719169) 1 then (leaf308 y) else (leaf303 y)
def leaf310 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2129) 1 then 2131 else 2129
def leaf311 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2141) 1 then 2143 else 2141
def leaf312 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2137) 1 then (leaf311 y) else 2137
def leaf313 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 4536899) 1 then (leaf312 y) else (leaf310 y)
def leaf314 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2161) 1 then 2179 else 2161
def leaf315 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2153) 1 then (leaf314 y) else 2153
def leaf316 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2207) 1 then 2213 else 2207
def leaf317 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2203) 1 then (leaf316 y) else 2203
def leaf318 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 10138087307) 1 then (leaf317 y) else (leaf315 y)
def leaf319 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 44483860654409569) 1 then (leaf318 y) else (leaf313 y)
def leaf320 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 3161464444963650868270373686958285177) 1 then (leaf319 y) else (leaf309 y)
def leaf321 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2221) 1 then 2237 else 2221
def leaf322 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2243) 1 then 2251 else 2243
def leaf323 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2239) 1 then (leaf322 y) else 2239
def leaf324 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 4968377) 1 then (leaf323 y) else (leaf321 y)
def leaf325 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2269) 1 then 2273 else 2269
def leaf326 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2267) 1 then (leaf325 y) else 2267
def leaf327 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2287) 1 then 2293 else 2287
def leaf328 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2281) 1 then (leaf327 y) else 2281
def leaf329 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 11691909679) 1 then (leaf328 y) else (leaf326 y)
def leaf330 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 56165988254674279) 1 then (leaf329 y) else (leaf324 y)
def leaf331 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2297) 1 then 2309 else 2297
def leaf332 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2333) 1 then 2339 else 2333
def leaf333 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2311) 1 then (leaf332 y) else 2311
def leaf334 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 5303773) 1 then (leaf333 y) else (leaf331 y)
def leaf335 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2347) 1 then 2351 else 2347
def leaf336 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2341) 1 then (leaf335 y) else 2341
def leaf337 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2371) 1 then 2377 else 2371
def leaf338 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 2357) 1 then (leaf337 y) else 2357
def leaf339 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 12917162777) 1 then (leaf338 y) else (leaf336 y)
def leaf340 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 66885169838978461) 1 then (leaf339 y) else (leaf334 y)
def leaf341 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 7855147802814436318968871207133928811) 1 then (leaf340 y) else (leaf330 y)
def leaf342 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 15340695328466470334696471959131121034324001943606396433848114082871968443) 1 then (leaf341 y) else (leaf320 y)
def leaf343 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 469404469264524550770637440734497044399495972068340707595035023298926654342820069247896047907395929149274834007946874255581242966470470411821) 1 then (leaf342 y) else (leaf299 y)
def leaf344 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 763901418824988543882664230177564601917835846934216811781692093545013274228182180539660172862309407115066425123759236290200399316221851405173117506408494764061596909078933917127352614570028487684679113872530138149377346374490712367005524858384627370054029128897008474888699) 1 then (leaf343 y) else (leaf257 y)
def leaf345 (y : Nat) : Nat := bif Nat.beq (Nat.gcd y 11673434962889979150881305287345489505654691476617201129723877203202555745908776028793377137611656935517179391535935402014718570978592257139695479865225736905643873003665877772878728784089236387911855862488084010256899759090085358997662628157294879610954680637492102438994566089514038481780328977476584242187705608275494253721727261943872617012249739530139169293503450728634881832025307629252803773623494769653213513796785946432485044593771629) 1 then (leaf344 y) else (leaf171 y)
def pf (y : Nat) : Nat :=
  (bif Nat.beq (Nat.mod y 2) 0 then 2 else (bif Nat.beq (Nat.mod y 3) 0 then 3 else (bif Nat.beq (Nat.mod y 5) 0 then 5 else (bif Nat.beq (Nat.mod y 7) 0 then 7 else (bif Nat.beq (Nat.mod y 11) 0 then 11 else (bif Nat.beq (Nat.gcd y K) 1 then y else (leaf345 y)))))))

def primeBit (a : Nat) : Bool :=
  Nat.ble a 2377 && Nat.beq (Nat.land (Nat.shiftRight 35894961389841208524515015861341680258938172085934533087952204926360148705245331820378907547150209134502092725303610861870104295721823860298985569071235707388399570707527963504545651566173803401796309144460440413573582944486303509051564546780873990747012331690024837600757181249103663556136868160811509466776141814109785685951742063344515578726433055114134011054889009419702365353936070056761468278690393236568615509339555909860049378470100134963777664883860726959149708040600009014331207199674172637062634442547649918731022905733086104129695834811441204500023976647065074309471177266472832252610358432768947379204555525612405590379360910099582875547862453999764464610176254488796337706608277141808226927551917467820 a) 1) 1

def pick (y : Nat) : Nat :=
  bif Nat.beq (Nat.gcd y K) 1 then y else
    let q := pf y
    bif primeBit q && Nat.beq (Nat.mod y q) 0 then q else 1

def power (s e : Nat) : Nat :=
  (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.mod (Nat.pow 2 (Nat.shiftRight e 12)) s) 64) (Nat.land (Nat.shiftRight e 6) 63)) s) 64) (Nat.land (Nat.shiftRight e 0) 63)) s)

def ord (s e y : Nat) : Nat → Nat
  | 0 => bif Nat.beq y 1 then e else 0
  | l+1 =>
    bif Nat.beq y 1 then e else
      let q := pick y
      let t := Nat.div e q
      ord s (bif Nat.beq (power s t) 1 then t else e) (Nat.div y q) l

def inv (a b : Nat) : Nat → Nat
  | 0 => 1
  | l+1 =>
    bif Nat.ble a 1 then 1 else
    Nat.sub b (Nat.div (Nat.sub (Nat.mul b (inv (Nat.mod b a) a l)) 1) a)

def clean (m d : Nat) : Nat → Bool
  | 0 => Nat.ble 6404902709465794249 m
  | l+1 =>
    Nat.ble 6404902709465794249 m || (powM m && clean (Nat.add m d) d l)

def checker (n : ℕ) : Bool :=
  (bif Nat.ble n 47 then decide (Nat.Prime n) else Nat.beq (Nat.gcd n 258623241511168180642964355153611979969197632389120000000000) 1)

theorem checker_spec (n : ℕ) (hn : n < 2378) : checker n = true ↔ Nat.Prime n := by
  unfold checker
  by_cases h : n ≤ 47
  · rw [show Nat.ble n 47 = true from Nat.ble_eq.mpr h]
    simpa only [cond_true] using (decide_eq_true_iff (p := n.Prime))
  have h47 : Nat.ble n 47 = false := by
    cases he : Nat.ble n 47
    · rfl
    · exact False.elim (h (Nat.le_of_ble_eq_true he))
  rw [h47]
  change Nat.beq (Nat.gcd n (Nat.factorial 47)) 1 = true ↔ Nat.Prime n
  constructor
  · intro hv
    by_contra hnp
    have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hm : n.minFac ≤ 47 := by
      by_contra! hi
      have hl : 49 ≤ n.minFac := by
        by_contra! ht
        rw [show n.minFac = 48 by omega] at hmin
        exact (by decide : ¬ Nat.Prime 48) hmin
      have := Nat.mul_le_mul hl hl
      rw [sq] at hsq
      omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hmin.pos hm)
    rw [Nat.eq_of_beq_eq_true hv] at hd
    exact hmin.not_dvd_one hd
  · intro hp
    have hc := hp.coprime_iff_not_dvd.mpr (show ¬n ∣ Nat.factorial 47 by
      rw [hp.dvd_factorial]; exact h)
    rw [hc.gcd_eq_one]
    rfl

def cTest (i : ℕ) : Bool :=
  checker i == primeBit i && (!primeBit i || Nat.beq (Nat.mod K i) 0)

def tbl (i : ℕ) : ℕ → Bool
  | 0 => cTest i
  | j+1 => tbl i j && tbl (Nat.add i (Nat.pow 2 j)) j
theorem okay (i j : ℕ) (h : tbl i j = true) (n : ℕ) (lo : i ≤ n) (hi : n < i + 2^j) :
    cTest n = true := by
  induction j generalizing i with
  | zero =>
    have hn : n = i := by simp only [pow_zero] at hi; omega
    subst n; exact h
  | succ j ih =>
    rw [tbl, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hh : n < i+2^j
    · exact ih _ h.1 lo hh
    · exact ih (i+2^j) h.2 (by omega) (by omega)
set_option maxHeartbeats 3000000 in
theorem allOK : ∀ n < 2378, cTest n = true := by
  have h0 : tbl 0 11 = true := by decide +kernel
  have h1 : tbl 2048 8 = true := by decide +kernel
  have h2 : tbl 2250 7 = true := by decide +kernel
  intro n hn
  by_cases h : n < 2048
  · exact okay _ _ h0 n (Nat.zero_le _) h
  by_cases h' : n < 2304
  · exact okay _ _ h1 n (by omega) h'
  · exact okay _ _ h2 n (by omega) hn

theorem bitsOK (n : ℕ) (hn : n < 2378) : primeBit n = true ↔ Nat.Prime n := by
  have ht := (Bool.and_eq_true _ _).mp (allOK n hn) |>.1
  rw [← (beq_iff_eq.mp ht : checker n = primeBit n)]
  exact checker_spec n hn

theorem divK (n : ℕ) (hn : n < 2378) (hp : Nat.Prime n) : n ∣ K := by
  have ht := (Bool.and_eq_true _ _).mp (allOK n hn) |>.2
  rw [(bitsOK n hn).mpr hp] at ht
  exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true ht)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem divFactorial : K ∣ Nat.factorial 2377 := by decide +kernel

theorem prime_or_one (y : ℕ) (hy : 1 < y) (hh : y ≤ 5648819) :
    pick y = 1 ∨ (pick y).Prime ∧ pick y ∣ y := by
  unfold pick
  cases hg : Nat.beq (Nat.gcd y K) 1
  · simp only [cond_false]
    generalize pf y = q
    cases ht : primeBit q && Nat.beq (Nat.mod y q) 0
    · exact Or.inl rfl
    · obtain ⟨hq,hd⟩ := Bool.and_eq_true _ _ |>.mp ht
      have hb : q ≤ 2377 := Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hq).1
      exact Or.inr ⟨(bitsOK q (by omega)).mp hq, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)⟩
  · right
    change Nat.Prime y ∧ y ∣ y
    refine ⟨?_, dvd_refl _⟩
    by_contra hn
    have hmin := Nat.minFac_prime (by omega : y ≠ 1)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < y) hn
    have hl : y.minFac < 2378 := by
      by_contra! hi
      have := Nat.mul_le_mul hi hi
      rw [sq] at hsq
      omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd y) (divK _ hl hmin)
    rw [Nat.eq_of_beq_eq_true hg] at hd
    exact hmin.not_dvd_one hd

theorem order_s {q m : ℕ} (hq : q.Prime) (hm : Psp m) (hd : q ∣ m) :
    orderOf (2 : ZMod q) ∣ q-1 ∧ orderOf (2 : ZMod q) ∣ m-1 := by
  let _ : Fact (Nat.Prime q) := ⟨hq⟩
  have he := (power_iff q (m-1)).mpr (hd.trans hm.2.2)
  have hz : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by have := hm.1; omega : m - 1 ≠ 0)] at he
    exact zero_ne_one he
  exact ⟨orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz),
    orderOf_dvd_of_pow_eq_one he⟩

theorem necessary {v q : ℕ} (hq : q.Prime) (hm : Psp (v*q)) : q ∣ 2^(v-1)-1 := by
  obtain ⟨ha,hb⟩ := order_s hq hm (dvd_mul_left _ _)
  have hv : v ≠ 0 := by
    rintro rfl
    simpa using hm.1
  have he : v*q-1 = v*(q-1) + (v-1) := by
    have ht := Nat.mul_le_mul_left v hq.one_lt.le
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  rw [he] at hb
  rw [← power_iff, ← orderOf_dvd_iff_pow_eq_one]
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ha v)).mpr hb

theorem factor_impossible {v d x q : ℕ}
    (hlo : x ≤ q) (he : v*q ≡ 1 [MOD d])
    (f : ℕ) (hu : f < x * (v*f % d)) : ¬ q ∣ f := by
  rintro ⟨r,rfl⟩
  have ht : v*(q*r) ≡ r [MOD d] := by
    rw [← mul_assoc]
    simpa using he.mul_right r
  have hl : v*(q*r) % d ≤ r := by
    unfold Nat.ModEq at ht
    rw [ht]
    exact Nat.mod_le _ _
  exact (not_lt.mpr ((Nat.mul_le_mul_left x hl).trans (Nat.mul_le_mul_right r hlo))) hu


theorem power_spec (s e : ℕ) (hs : 1 < s) :
    power s e = 1 ↔ orderOf (2 : ZMod s) ∣ e := by
  have he : power s e ≡ 2^e [MOD s] := by
    rw [power,bits]
    have ha := Nat.mod_modEq (2^(e / 2^12)) s
    have hb := digit (e:=e) (k:=6) ha
    have hc := digit (e:=e) (k:=0) hb
    simp only [pow_zero, Nat.div_one] at hc
    exact hc
  have ht : power s e % s = power s e := Nat.mod_mod _ _
  rw [orderOf_dvd_iff_pow_eq_one, power_iff,
    ← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))]
  unfold Nat.ModEq at *
  rw [ht] at he
  rw [Nat.mod_eq_of_lt hs, ← he, eq_comm]

theorem ord_ok (s : ℕ) (hs : 1 < s) (a : ℕ) (_ha : 0 < a) (heta : orderOf (2 : ZMod s) = a)
    (e y l : ℕ) (hy : 0 < y) (hh : y ≤ 5648819) (he : y ∣ e) (hu : a ∣ e) (hb : e / a ∣ y)
    (h : ord s e y l ≠ 0) : ord s e y l = a := by
  induction l generalizing e y with
  | zero =>
    rw [ord] at h ⊢
    have hi : y = 1 := by
      cases ht : Nat.beq y 1
      · rw [ht] at h
        exact False.elim (h rfl)
      · exact Nat.eq_of_beq_eq_true ht
    subst y
    have hm := Nat.div_mul_cancel hu
    rw [Nat.eq_one_of_dvd_one hb, one_mul] at hm
    exact hm.symm
  | succ l ih =>
    by_cases hi : y = 1
    · subst y
      have hm := Nat.div_mul_cancel hu
      rw [Nat.eq_one_of_dvd_one hb, one_mul] at hm
      exact hm.symm
    have hf : Nat.beq y 1 = false := by
      cases hh' : Nat.beq y 1
      · rfl
      · exact False.elim (hi (Nat.eq_of_beq_eq_true hh'))
    simp only [ord, hf, cond_false] at h ⊢
    generalize hq : pick y = q at *
    have hx := prime_or_one y (by omega) hh
    rw [hq] at hx
    have hq' : q ∣ y := hx.elim (fun ht => ht.symm ▸ one_dvd _) And.right
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq' hy
    have hqe := hq'.trans he
    have hyy := Nat.div_pos (Nat.le_of_dvd hy hq') hq0
    have hbound := (Nat.div_le_self y q).trans hh
    cases ht : Nat.beq (power s (Nat.div e q)) 1
    · rw [ht] at h
      have hno : ¬ a ∣ e / q := by
        intro hh'
        rw [← heta, ← power_spec s _ hs] at hh'
        change power s (e / q) = 1 at hh'
        change Nat.beq (power s (e / q)) 1 = false at ht
        rw [hh'] at ht
        contradiction
      have hpr : q.Prime := hx.resolve_left (by rintro rfl; rw [Nat.div_one] at hno; contradiction) |>.1
      have hnd : ¬ q ∣ e/a := by
        rw [Nat.dvd_div_iff_mul_dvd hu, Nat.mul_comm, ← Nat.dvd_div_iff_mul_dvd hqe]
        exact hno
      have hd : e / a ∣ y / q :=
        (Nat.dvd_div_iff_mul_dvd hq').mpr ((hpr.coprime_iff_not_dvd.mpr hnd).mul_dvd_of_dvd_of_dvd hq' hb)
      exact ih e (y/q) hyy hbound ((Nat.div_dvd_of_dvd hq').trans he) hu hd h
    · rw [ht] at h
      have hm := (power_spec s (e/q) hs).mp (Nat.eq_of_beq_eq_true ht)
      rw [heta] at hm
      have hd : e/q/a ∣ y/q := by
        rw [Nat.dvd_div_iff_mul_dvd hq', Nat.div_div_eq_div_mul, Nat.mul_comm q a,
          ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel' ((Nat.dvd_div_iff_mul_dvd hu).mpr
            ((Nat.mul_comm q a) ▸ (Nat.dvd_div_iff_mul_dvd hqe).mp hm))]
        exact hb
      have hleft : y / q ∣ e / q := by
        rw [Nat.dvd_div_iff_mul_dvd hqe, Nat.mul_div_cancel' hq']
        exact he
      exact ih (e/q) (y/q) hyy hbound hleft hm hd h


def uptoN (m d : ℕ) : ℕ → Bool
  | 0 => clean m d 16
  | l+1 =>
    let e := Nat.add m (Nat.shiftLeft d (Nat.add l 4))
    bif Nat.ble 6404902709465794249 e then uptoN m d l
    else chunk m d l && uptoN e d l

theorem clean_ok (m d k : ℕ) (hh : clean m d k = true)
    (j : ℕ) (hn : m+d*j < 6404902709465794249) : ¬ Psp (m+d*j) := by
  induction k generalizing m j with
  | zero =>
    have ht : 6404902709465794249 ≤ m := Nat.le_of_ble_eq_true hh
    omega
  | succ k ih =>
    rw [clean, Bool.or_eq_true, Bool.and_eq_true] at hh
    rcases hh with h | ⟨h,hc⟩
    · have := Nat.le_of_ble_eq_true h
      omega
    cases j with
    | zero => simpa using excludes m h
    | succ j =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm] at hn ⊢
      exact ih (m+d) hc j hn

theorem upto_ok (m d k : ℕ) (hh : uptoN m d k = true)
    (j : ℕ) (hn : m+d*j < 6404902709465794249) : ¬ Psp (m+d*j) := by
  induction k generalizing m j with
  | zero => exact clean_ok m d 16 hh j hn
  | succ k ih =>
    rw [uptoN] at hh
    have he : Nat.add m (Nat.shiftLeft d (Nat.add k 4)) = m + d * (16*2^k) := by
      change m + (d <<< (k+4)) = _
      rw [Nat.shiftLeft_eq, pow_add, Nat.mul_comm (2^k)]
      rfl
    simp only [he] at hh
    cases ht : Nat.ble 6404902709465794249 (m + d * (16*2^k)) <;> rw [ht] at hh
    · obtain ⟨hl,hr⟩ := (Bool.and_eq_true _ _).mp hh
      by_cases hj : j < 16*2^k
      · exact cert hl j hj
      let r := 16*2^k
      have eq : m + d*r + d*(j-r) = m+d*j := by
        rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_not_lt hj)]
      have h := ih (m+d*r) hr (j-r) (by rw [eq]; exact hn)
      rw [eq] at h
      exact h
    · exact ih _ hh j hn


theorem coprime_mod {v m d : ℕ} (hm : m ≡ 1 [MOD d]) (hv : v ∣ m) : Nat.gcd d v = 1 := by
  have h : m ≡ 1 [MOD Nat.gcd d v] := hm.of_dvd (Nat.gcd_dvd_left d v)
  have hk : m % Nat.gcd d v = 0 :=
    Nat.mod_eq_zero_of_dvd ((Nat.gcd_dvd_right d v).trans hv)
  unfold Nat.ModEq at h
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mod_eq_zero (h.symm.trans hk))

theorem point {v m d : ℕ} (hm : m ≡ 1 [MOD d]) (hv : v ∣ m)
    (a : ℕ) (ha : v*a % d = 1) (hl : a < d) : ∃ j : ℕ, m = v*a + v*d*j := by
  have hg := coprime_mod hm hv
  obtain ⟨x,rfl⟩ := hv
  have h : v*a ≡ 1 [MOD d] := by
    have ht : 1 < d := ha ▸ Nat.mod_lt (v*a) (show 0 < d by omega)
    exact ha.trans (Nat.mod_eq_of_lt ht).symm
  have hx := Nat.ModEq.cancel_left_of_coprime hg (hm.trans h.symm)
  unfold Nat.ModEq at hx
  rw [Nat.mod_eq_of_lt hl] at hx
  refine ⟨x/d, ?_⟩
  rw [Nat.mul_assoc, ← Nat.left_distrib, ← hx, Nat.mod_add_div]


def passes (v d : ℕ) : Bool :=
  !(Nat.beq (Nat.gcd d v) 1) ||
    (let a := inv (Nat.mod v d) d 64
     Nat.ble a (Nat.sub d 1) && Nat.beq (Nat.mod (Nat.mul v a) d) 1 &&
     (let m := Nat.mul v a
      let r := Nat.mul v d
      Nat.ble 6404902709465794249 m ||
       (bif Nat.ble 6404902709465794249 (Nat.add m (Nat.shiftLeft r 4))
        then clean m r 16 else uptoN m r 15)))

theorem passes_ok (v d m : ℕ) (hd : 0 < d) (h : passes v d = true) (hv : v ∣ m)
    (he : m ≡ 1 [MOD d]) (hn : m < 6404902709465794249) : ¬Psp m := by
  unfold passes at h
  have hg := coprime_mod he hv
  rw [hg] at h
  generalize hx : inv (Nat.mod v d) d 64 = a at h
  let r := Nat.mul v d
  let t := Nat.mul v a
  change (Nat.ble a (d-1) && Nat.beq (v*a % d) 1 &&
    (Nat.ble 6404902709465794249 t ||
      (bif Nat.ble 6404902709465794249 (Nat.add t (Nat.shiftLeft r 4))
      then clean t r 16 else uptoN t r 15))) = true at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  obtain ⟨j, hj⟩ := point he hv a hb (by omega)
  rw [hj] at hn ⊢
  rcases hc with hh | hh
  · change 6404902709465794249 ≤ v*a at hh
    omega
  cases ht : Nat.ble 6404902709465794249 (Nat.add t (Nat.shiftLeft r 4)) <;> rw [ht] at hh
  · simp only [cond_false] at hh
    exact upto_ok t r 15 hh j hn
  · simp only [cond_true] at hh
    exact clean_ok t r 16 hh j hn

def stride (o : ℕ) := Nat.mul 200722 (Nat.div o (Nat.gcd 200722 o))

theorem stride_ok (o m : ℕ) (hu : 200722 ∣ m-1) (hv : o ∣ m-1) :
    stride o ∣ m-1 := by
  have h := Nat.lcm_dvd hu hv
  rw [Nat.lcm_eq_mul_div] at h
  change 200722 * (o / Nat.gcd 200722 o) ∣ m-1
  rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right 200722 o)]
  exact h


def screening (s y : ℕ) : Bool :=
  let o := ord s y y 24
  !(Nat.beq o 0) && passes (Nat.mul 200723 s) (stride o)

theorem screening_ok {s y m : ℕ} (hs : 1 < s) (hy : 0 < y) (hu : y ≤ 5648819)
    (ho : orderOf (2 : ZMod s) ∣ y) (hf : screening s y = true)
    (hm : Psp m) (hv : 200723*s ∣ m) (hn : m < 6404902709465794249) : False := by
  have ha := Nat.pos_of_dvd_of_pos ho hy
  unfold screening at hf
  obtain ⟨hl,hp⟩ := (Bool.and_eq_true _ _).mp hf
  have hne : ord s y y 24 ≠ 0 := by
    intro hz
    rw [hz] at hl
    contradiction
  have ht := ord_ok s hs _ ha rfl y y 24 hy hu (dvd_refl y) ho (Nat.div_dvd_of_dvd ho) hne
  rw [ht] at hp
  have hd : s ∣ m := (dvd_mul_left _ _).trans hv
  have ha' := orderOf_dvd_of_pow_eq_one ((power_iff s _).mpr (hd.trans hm.2.2))
  have hb := (order_s primeP hm ((dvd_mul_right _ s).trans hv)).2
  rw [ordP] at hb
  have hm1 := hm.1
  have he := ((Nat.modEq_iff_dvd' hm1.le).mpr (stride_ok _ _ hb ha')).symm
  exact passes_ok _ _ _ (Nat.pos_of_dvd_of_pos (stride_ok _ _ hb ha') (by omega)) hp hv he hn hm

def largeCheck (s : ℕ) : Bool :=
  !(Nat.beq (Nat.gcd s K) 1) || screening s (Nat.sub s 1)

theorem large_ok {s m : ℕ} (hs : Nat.Prime s) (hl : 2377 < s) (hu : s ≤ 5648819)
    (hc : largeCheck s = true) (hm : Psp m) (hv : 200723*s ∣ m)
    (hn : m < 6404902709465794249) : False := by
  have hg := hs.coprime_iff_not_dvd.mpr (show ¬s ∣ K by
    intro h
    exact (not_le.mpr hl) (hs.dvd_factorial.mp (h.trans divFactorial)))
  unfold largeCheck at hc
  rw [hg.gcd_eq_one] at hc
  have hd : s ∣ m := (dvd_mul_left _ _).trans hv
  exact screening_ok (y:=s-1) hs.one_lt (by omega) (by omega) (order_s hs hm hd).1 hc hm hv hn

def largeBlock (s : Nat) : Nat → Bool
  | 0 =>
    largeCheck (Nat.add s 1) &&
    largeCheck (Nat.add s 3) &&
    largeCheck (Nat.add s 5) &&
    largeCheck (Nat.add s 7) &&
    largeCheck (Nat.add s 9) &&
    largeCheck (Nat.add s 11) &&
    largeCheck (Nat.add s 13) &&
    largeCheck (Nat.add s 15) &&
    largeCheck (Nat.add s 17) &&
    largeCheck (Nat.add s 19) &&
    largeCheck (Nat.add s 21) &&
    largeCheck (Nat.add s 23) &&
    largeCheck (Nat.add s 25) &&
    largeCheck (Nat.add s 27) &&
    largeCheck (Nat.add s 29) &&
    largeCheck (Nat.add s 31)
  | l+1 => largeBlock s l && largeBlock (Nat.add s (Nat.shiftLeft 32 l)) l



theorem block_ok (x l : ℕ) (h : largeBlock x l = true)
    (j : ℕ) (hj : j < 16*2^l) : largeCheck (x + (2*j+1)) = true := by
  induction l generalizing x j with
  | zero =>
    simp only [largeBlock, Bool.and_eq_true] at h
    change j < 16 at hj
    interval_cases j
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.2
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  | succ l ih =>
    rw [largeBlock, Bool.and_eq_true] at h
    rw [pow_succ] at hj
    by_cases ht : j < 16*2^l
    · exact ih _ h.1 _ ht
    have he : Nat.add x (Nat.shiftLeft 32 l) = x+32*2^l := by
      change x + (32 <<< l) = _
      rw [Nat.shiftLeft_eq]
    rw [he] at h
    have hb := ih _ h.2 (j-16*2^l) (by omega)
    rw [show x + 32 * 2^l + (2*(j-16*2^l)+1) = x + (2*j+1) by omega] at hb
    exact hb

def CoversBig (x n : ℕ) : Prop := ∀ j < n, largeCheck (x+(2*j+1)) = true

theorem joinBig {x n m : ℕ} (a : CoversBig x n) (b : CoversBig (x+2*n) m) :
    CoversBig x (n+m) := by
  intro j hj
  by_cases hl : j < n
  · exact a j hl
  have hh := b (j-n) (by omega)
  rw [show x+2*n+(2*(j-n)+1) = x+(2*j+1) by omega] at hh
  exact hh

theorem toBig {x l : ℕ} (h : largeBlock x l = true) : CoversBig x (16*2^l) :=
  block_ok x l h


def marked (s : ℕ) : Bool := primeBit s || Nat.beq (Nat.land (Nat.shiftRight 37059504348747530088717770487236124650172951849832446451055628663895827255558493252672286728868903719227745713675877674177165003344144807747560426009203190477592940742842858501504240467559354833952949564958435711110176028712545210124418228985785423734383471135890980737317564670311401304607069942089720975393564697499087399124078475176200318431863385577544135657006014279786114416191672722586184159468393622229758301589520455763868269025995711106275188633198714165059102016911812773119697018202992180521579672222194428707588937172983940936096748273064257858106309094880240355160168365286064075206421640409144563644558605717433860681543292143906585975301369072201438296177374700256951049950739125486684036365476900374577148 s) 1) 1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem products : ∀ u < 52, 0 < u → ∀ t < 52, primeBit t = true → marked (u*t) = true := by decide +kernel

def Small (s n : ℕ) : Prop := ∀ i < n, marked (s+2*i) = true →
    ∀ m < 6404902709465794249, Psp m → ¬200723*(s+2*i) ∣ m

theorem together {s a b : ℕ} (ha : Small s a) (hb : Small (s+2*a) b) : Small s (a+b) := by
  intro i hi
  by_cases h : i < a
  · exact ha i h
  have ht := hb (i-a) (by omega)
  rw [show s+2*a+2*(i-a) = s+2*i by omega] at ht
  exact ht

theorem oneCase (s y : ℕ)
    (ok : (!marked s || (Nat.ble 2 s && Nat.ble 1 y && Nat.ble y 5648819 &&
      Nat.beq (power s y) 1 && screening s y)) = true) : Small s 1 := by
  intro i hi
  have hz : i = 0 := by omega
  subst i
  simp only [mul_zero, add_zero]
  intro h m hn hm hv
  rw [h] at ok
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨hs,hy⟩,hu⟩,ho⟩,hf⟩ := ok
  exact screening_ok hs hy hu ((power_spec s y hs).mp ho) hf hm hv hn

theorem mod_stride {s m y d : ℕ} (hs : 1 < s) (hy : 0 < y) (hmax : y ≤ 5648819)
    (hp : power s y = 1) (hd : 0 < d)
    (hstride : stride (ord s y y 24) = d) (hm : Psp m) (hv : 200723*s ∣ m) :
    m ≡ 1 [MOD d] := by
  have ho := (power_spec s y hs).mp hp
  have hne : ord s y y 24 ≠ 0 := by
    intro h
    rw [h] at hstride
    change 0 = d at hstride
    omega
  have ht := ord_ok s hs _ (Nat.pos_of_dvd_of_pos ho hy) rfl y y 24 hy hmax
    (dvd_refl y) ho (Nat.div_dvd_of_dvd ho) hne
  rw [ht] at hstride
  have ha := orderOf_dvd_of_pow_eq_one ((power_iff s _).mpr
    (((dvd_mul_left s 200723).trans hv).trans hm.2.2))
  have hb := (order_s primeP hm ((dvd_mul_right _ s).trans hv)).2
  rw [ordP] at hb
  rw [← hstride]
  exact ((Nat.modEq_iff_dvd' hm.1.le).mpr (stride_ok _ _ hb ha)).symm

theorem wide (s y d a n : ℕ)
    (ok : 1 < s ∧ 0 < y ∧ y ≤ 5648819 ∧ power s y = 1 ∧ 0 < d ∧
      stride (ord s y y 24) = d ∧ 200723*s*a % d = 1 ∧ a < d ∧
      6404902709465794249 ≤ 200723*s*a + 200723*s*d*n)
    (h : Cover (200723*s*a) (200723*s*d) n) : Small s 1 := by
  intro i hi
  have hz : i = 0 := by omega
  subst i
  simp only [mul_zero, add_zero]
  intro _ m hn hm hv
  obtain ⟨hs,hy,hu,hp,hd,hr,ha,hl,hb⟩ := ok
  have he := mod_stride hs hy hu hp hd hr hm hv
  obtain ⟨j,hj⟩ := point he hv a ha hl
  have hjn : j < n := by
    by_contra! ht
    have := Nat.mul_le_mul_left (200723*s*d) ht
    omega
  exact h j hjn (hj ▸ hm)

theorem overlapCover {m d a b k : ℕ} (hl : Cover m d a) (hr : Cover (m+d*k) d b)
    (hk : k ≤ a) : Cover m d (k+b) := by
  intro i hi
  by_cases h : i < k
  · exact hl _ (h.trans_le hk)
  have hx := hr (i-k) (by omega)
  rw [add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega)] at hx
  exact hx

def modulusFor (e : Nat) := Nat.sub (Nat.pow 2 e) 1
def primeGood (x d e g n : Nat) := good x d (modulusFor e) g n
def num1 : Nat := modulusFor 200722
def num3 : Nat := modulusFor 602168
def num5 : Nat := modulusFor 1003614
def num7 : Nat := modulusFor 1405060
def num11 : Nat := modulusFor 2207952
def num13 : Nat := modulusFor 2609398
def num15 : Nat := modulusFor 3010844
def num17 : Nat := modulusFor 3412290
def num19 : Nat := modulusFor 3813736
def num23 : Nat := modulusFor 4616628
def num29 : Nat := modulusFor 5820966
def num31 : Nat := modulusFor 6222412
def num33 : Nat := modulusFor 6623858
def num35 : Nat := modulusFor 7025304
def num37 : Nat := modulusFor 7426750
def num41 : Nat := modulusFor 8229642
def num43 : Nat := modulusFor 8631088
def num47 : Nat := modulusFor 9433980
def num51 : Nat := modulusFor 10236872

def factorSafe (v d x : ℕ) (fs : List ℕ) : Bool :=
  fs.all fun f => decide (f < x * (v*f % d))

theorem reject_gcd {v d x q : ℕ} (hq : q.Prime) (hx : x ≤ q) (he : v*q ≡ 1 [MOD d])
    (fs : List ℕ) (h : factorSafe v d x fs = true) : ¬q ∣ fs.prod := by
  induction fs with
  | nil => exact hq.not_dvd_one
  | cons f fs ih =>
    simp only [factorSafe, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.prod_cons, hq.dvd_mul]
    exact not_or.mpr ⟨factor_impossible hx he f h.1, ih h.2⟩

theorem locate {v d x q : ℕ} (_hd : 1 < d) (hx : x < d) (ho : v*x ≡ 1 [MOD d])
    (he : v*q ≡ 1 [MOD d]) : q = x + q/d*d := by
  have hat : x * (v*q) ≡ x [MOD d] := by simpa using he.mul_left x
  have hb : v*x*q ≡ q [MOD d] := by simpa using ho.mul_right q
  rw [mul_comm v x, mul_assoc] at hb
  have hc := hb.symm.trans hat
  unfold Nat.ModEq at hc
  rw [Nat.mod_eq_of_lt hx] at hc
  rw [← hc, Nat.mul_comm (q / d), Nat.mod_add_div]



theorem stop_prime {v d x g count q e : ℕ}
    (hx : x ≤ q) (ho : v*x ≡ 1 [MOD d])
    (hbig : 6404902709465794249 ≤ v*(x+count*d))
    (heq : v-1 = e) (hr : primeGood x d e g count)
    (fs : List ℕ) (hfs : fs.prod = g) (hf : factorSafe v d x fs = true)
    (hq : q.Prime) (hm : Psp (v*q))
    (hn : v*q < 6404902709465794249) (he : v*q ≡ 1 [MOD d]) : False := by
  have hg := coprime_mod he (dvd_mul_right _ _)
  have h := Nat.ModEq.cancel_left_of_coprime hg (ho.trans he.symm)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hx).mp h
  have hl : q = x+j*d := by rw [Nat.mul_comm]; omega
  have hi : j < count := by
    by_contra! hh
    have hb := Nat.mul_le_mul_left v (Nat.add_le_add_left (Nat.mul_le_mul_right d hh) x)
    rw [← hl] at hb
    exact (not_le.mpr hn) (hbig.trans hb)
  have ht := hr _ hi
  rw [← hl] at ht
  have hd := necessary hq hm
  rw [heq] at hd
  have hdiv := ht hq hd
  rw [← hfs] at hdiv
  exact reject_gcd hq hx he fs hf hdiv

theorem congr_small {s y d q : ℕ}
    (h : 1 < s ∧ 0 < y ∧ y ≤ 5648819 ∧ power s y = 1 ∧ 0 < d ∧
      stride (ord s y y 24) = d)
    (hm : Psp (200723*s*q)) : 200723*s*q ≡ 1 [MOD d] := by
  obtain ⟨hs,hy,hu,hp,hd,hr⟩ := h
  exact mod_stride hs hy hu hp hd hr hm (dvd_mul_right _ _)

theorem first_lb (q : ℕ) (hq : Nat.Prime q) (hm : Psp (200723*q))
    (he : 200723*q ≡ 1 [MOD 200722]) : 401445 ≤ q := by
  have ht := locate (by decide : 1 < 200722) (by decide : 1 < 200722)
    (by decide : 200723*1 ≡ 1 [MOD 200722]) he
  have hh : q ≠ 200723 := by
    rintro rfl
    exact excludes (200723*200723) (by decide +kernel) hm
  have hp := hq.one_lt
  omega

def primeTail (u : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → Psp (200723*u*q) → 200723*u*q < 6404902709465794249 → False

set_option maxHeartbeats 2500000 in
theorem tail1 (pr : primeGood 401445 200722 200722 602169 158971919) : primeTail 1 := by
  intro q hq hm hn
  have he : 200723*1*q ≡ 1 [MOD 200722] := by
    have ht := (order_s primeP hm (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).2
    rw [ordP] at ht
    exact ((Nat.modEq_iff_dvd' hm.1.le).mpr ht).symm
  have lb := first_lb q hq hm he
  exact stop_prime (q:=q) (v:=200723*1) (d:=200722) (x:=401445) (count:=158971919) (g:=602169) (e:=200722)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 200723] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail3 (pr : primeGood 133815 200722 602168 327678578921904309906709751479206587037581699610391360467746083462095 52990640) : primeTail 3 := by
  intro q hq hm hn
  have he := congr_small (s:=3) (d:=200722) (y:=2) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 200722) (by decide : 133815 < 200722) (by decide +kernel) he
  have lb : 133815 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*3) (d:=200722) (x:=133815) (count:=52990640) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (e:=602168)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 5, 17, 29, 43, 113, 127, 43013, 172049, 1204337, 3613009, 10236857, 15656369, 15790321, 21678049, 40646341] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail5 (pr : primeGood 281011 401444 1003614 5564036079 15897192) : primeTail 5 := by
  intro q hq hm hn
  have he := congr_small (s:=5) (d:=401444) (y:=4) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 401444) (by decide : 281011 < 401444) (by decide +kernel) he
  have lb : 281011 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*5) (d:=401444) (x:=281011) (count:=15897192) (g:=5564036079) (e:=1003614)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 3, 7, 88318033] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail7 (pr : primeGood 544817 602166 1405060 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 7570091) : primeTail 7 := by
  intro q hq hm hn
  have he := congr_small (s:=7) (d:=602166) (y:=3) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 602166) (by decide : 544817 < 602166) (by decide +kernel) he
  have lb : 544817 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*7) (d:=602166) (x:=544817) (count:=7570091) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (e:=1405060)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [5, 5, 11, 31, 41, 653, 863, 3449, 6521, 9781, 11411, 45641, 86201, 91373, 148331, 150287, 704161, 2982521, 3512651, 3754873, 5637481, 6744289, 7807049, 9248621, 10116433] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail9 : primeTail 9 := by
  intro q hq hm hn
  have he := congr_small (s:=9) (d:=602166) (y:=6) (by decide +kernel) hm
  exact (by decide : Nat.gcd 602166 (200723*9) ≠ 1) (coprime_mod he (dvd_mul_right _ _))

set_option maxHeartbeats 2500000 in
theorem tail11 (pr : primeGood 237217 1003610 2207952 1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833 2890399) : primeTail 11 := by
  intro q hq hm hn
  have he := congr_small (s:=11) (d:=1003610) (y:=10) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 1003610) (by decide : 237217 < 1003610) (by decide +kernel) he
  have lb : 237217 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*11) (d:=1003610) (x:=237217) (count:=2890399) (g:=1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833) (e:=2207952)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 3, 3, 3, 7, 13, 17, 19, 19, 37, 73, 97, 109, 229, 241, 257, 433, 457, 571, 577, 673, 1217, 2053, 2153, 3229, 5381, 8209, 8609, 10223, 11299, 16141, 16417, 25309, 27361, 32377, 38737, 57457, 61333, 87211, 90289, 109441, 131101, 144667, 148961, 160969, 174763, 232417, 246241, 262657, 279073, 295363, 337327, 416413, 524287, 525313, 654209, 1022201, 1212847, 1287973, 1465129, 1717297, 2621137, 2771239, 2943937, 4037153, 4273873, 4598533, 5331043, 5519881, 6041089, 6910073, 9843787, 16191649] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail13 (pr : primeGood 293363 1204332 2609398 49668652062851824492971836759359 2038102) : primeTail 13 := by
  intro q hq hm hn
  have he := congr_small (s:=13) (d:=1204332) (y:=12) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 1204332) (by decide : 293363 < 1204332) (by decide +kernel) he
  have lb : 293363 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*13) (d:=1204332) (x:=293363) (count:=2038102) (g:=49668652062851824492971836759359) (e:=2609398)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [23, 89, 683, 41863, 43691, 131071, 209311, 707983] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail15 (pr : primeGood 227485 401444 3010844 671871924338667716491545 5299064) : primeTail 15 := by
  intro q hq hm hn
  have he := congr_small (s:=15) (d:=401444) (y:=4) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 401444) (by decide : 227485 < 401444) (by decide +kernel) he
  have lb : 227485 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*15) (d:=401444) (x:=227485) (count:=5299064) (g:=671871924338667716491545) (e:=3010844)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 5, 5581, 8681, 48563, 49477, 384773] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail17 (pr : primeGood 531323 802888 3412290 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 2337822) : primeTail 17 := by
  intro q hq hm hn
  have he := congr_small (s:=17) (d:=802888) (y:=8) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 802888) (by decide : 531323 < 802888) (by decide +kernel) he
  have lb : 531323 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*17) (d:=802888) (x:=531323) (count:=2337822) (g:=355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679) (e:=3412290)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 3, 7, 7, 11, 31, 43, 71, 127, 151, 211, 281, 331, 337, 5419, 29191, 86171, 106681, 122921, 152041, 487471, 664441, 1564921, 3379793, 4387231, 29898161] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail19 (pr : primeGood 834581 1806498 3813736 69723017609472315721251733595501130474784495 929660) : primeTail 19 := by
  intro q hq hm hn
  have he := congr_small (s:=19) (d:=1806498) (y:=18) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 1806498) (by decide : 834581 < 1806498) (by decide +kernel) he
  have lb : 834581 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*19) (d:=1806498) (x:=834581) (count:=929660) (g:=69723017609472315721251733595501130474784495) (e:=3813736)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [5, 17, 1109, 13297, 96377, 175543, 232681, 550721, 1121297, 22882417] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail21 : primeTail 21 := by
  intro q hq hm hn
  have he := congr_small (s:=21) (d:=602166) (y:=6) (by decide +kernel) hm
  exact (by decide : Nat.gcd 602166 (200723*21) ≠ 1) (coprime_mod he (dvd_mul_right _ _))

set_option maxHeartbeats 2500000 in
theorem tail23 (pr : primeGood 1998493 2207942 4616628 4095 628347) : primeTail 23 := by
  intro q hq hm hn
  have he := congr_small (s:=23) (d:=2207942) (y:=11) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 2207942) (by decide : 1998493 < 2207942) (by decide +kernel) he
  have lb : 1998493 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*23) (d:=2207942) (x:=1998493) (count:=628347) (g:=4095) (e:=4616628)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 3, 5, 7, 13] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail25 : primeTail 25 := by
  intro q hq hm hn
  have he := congr_small (s:=25) (d:=2007220) (y:=20) (by decide +kernel) hm
  exact (by decide : Nat.gcd 2007220 (200723*25) ≠ 1) (coprime_mod he (dvd_mul_right _ _))

set_option maxHeartbeats 2500000 in
theorem tail27 : primeTail 27 := by
  intro q hq hm hn
  have he := congr_small (s:=27) (d:=1806498) (y:=18) (by decide +kernel) hm
  exact (by decide : Nat.gcd 1806498 (200723*27) ≠ 1) (coprime_mod he (dvd_mul_right _ _))

set_option maxHeartbeats 2500000 in
theorem tail29 (pr : primeGood 1142039 2810108 5820966 240873812335906593793304469028483286488770735065686626922740388674393 391557) : primeTail 29 := by
  intro q hq hm hn
  have he := congr_small (s:=29) (d:=2810108) (y:=28) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 2810108) (by decide : 1142039 < 2810108) (by decide +kernel) he
  have lb : 1142039 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*29) (d:=2810108) (x:=1142039) (count:=391557) (g:=240873812335906593793304469028483286488770735065686626922740388674393) (e:=5820966)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 3, 3, 19, 73, 1987, 5297, 7817, 23833, 25819, 55609, 101287, 142993, 228619, 601759, 728843, 867577, 1813313] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail31 (pr : primeGood 537417 1003610 6222412 235609855425100028270597374824047979074557669706829231654433497652605887046102505839 1025625) : primeTail 31 := by
  intro q hq hm hn
  have he := congr_small (s:=31) (d:=1003610) (y:=5) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 1003610) (by decide : 537417 < 1003610) (by decide +kernel) he
  have lb : 537417 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*31) (d:=1003610) (x:=537417) (count:=1025625) (g:=235609855425100028270597374824047979074557669706829231654433497652605887046102505839) (e:=6222412)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 29, 43, 107, 113, 127, 197, 743, 2969, 4793, 6361, 8387, 69431, 86257, 125791, 126989, 155821, 234809, 306689, 310283, 888917, 1246561] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail33 (pr : primeGood 413609 1003610 6623858 3 963466) : primeTail 33 := by
  intro q hq hm hn
  have he := congr_small (s:=33) (d:=1003610) (y:=10) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 1003610) (by decide : 413609 < 1003610) (by decide +kernel) he
  have lb : 413609 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*33) (d:=1003610) (x:=413609) (count:=963466) (g:=3) (e:=6623858)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail35 (pr : primeGood 1072429 1204332 7025304 256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005 757009) : primeTail 35 := by
  intro q hq hm hn
  have he := congr_small (s:=35) (d:=1204332) (y:=12) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 1204332) (by decide : 1072429 < 1204332) (by decide +kernel) he
  have lb : 1072429 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*35) (d:=1204332) (x:=1072429) (count:=757009) (g:=256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005) (e:=7025304)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [5, 7, 13, 13, 17, 23, 23, 47, 53, 67, 79, 89, 89, 139, 157, 179, 241, 277, 313, 353, 397, 599, 683, 859, 1013, 1069, 1249, 1613, 1657, 2003, 2113, 2137, 2393, 2731, 3037, 3121, 3433, 3739, 3917, 4049, 4273, 6073, 7177, 7393, 8191, 9109, 9257, 10627, 20333, 20593, 20857, 21529, 21841, 23497, 25301, 25741, 30269, 38273, 39161, 46993, 50909, 70489, 85009, 98257, 105733, 109297, 121369, 131009, 140977, 159667, 176089, 178481, 180137, 194377, 217517, 252583, 258337, 305449, 312709, 510049, 585443, 599479, 724153, 724639, 858001, 892849, 956801, 958673, 992707, 1080817, 1131547, 1157729, 1221793, 2796203, 2873989, 3426853, 4863673, 7330753] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail37 (pr : primeGood 135623 3612996 7426750 1961664984878769445763232889026131992194455959425655514562831451186515941 238697) : primeTail 37 := by
  intro q hq hm hn
  have he := congr_small (s:=37) (d:=3612996) (y:=36) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 3612996) (by decide : 135623 < 3612996) (by decide +kernel) he
  have lb : 135623 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*37) (d:=3612996) (x:=135623) (count:=238697) (g:=1961664984878769445763232889026131992194455959425655514562831451186515941) (e:=7426750)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [11, 31, 251, 601, 1801, 1831, 2441, 4051, 4271, 4871, 58441, 106751, 160711, 228751, 270841, 331841, 706151, 3861911] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail39 : primeTail 39 := by
  intro q hq hm hn
  have he := congr_small (s:=39) (d:=1204332) (y:=12) (by decide +kernel) hm
  exact (by decide : Nat.gcd 1204332 (200723*39) ≠ 1) (coprime_mod he (dvd_mul_right _ _))

set_option maxHeartbeats 2500000 in
theorem tail41 (pr : primeGood 14687 2007220 8229642 63 387737) : primeTail 41 := by
  intro q hq hm hn
  have he := congr_small (s:=41) (d:=2007220) (y:=20) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 2007220) (by decide : 14687 < 2007220) (by decide +kernel) he
  have lb : 14687 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*41) (d:=2007220) (x:=14687) (count:=387737) (g:=63) (e:=8229642)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 3, 7] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail43 (pr : primeGood 704861 1405054 8631088 510415223974521816987158565615 528146) : primeTail 43 := by
  intro q hq hm hn
  have he := congr_small (s:=43) (d:=1405054) (y:=14) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 1405054) (by decide : 704861 < 1405054) (by decide +kernel) he
  have lb : 704861 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*43) (d:=1405054) (x:=704861) (count:=528146) (g:=510415223974521816987158565615) (e:=8631088)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 5, 17, 257, 257, 67169, 92357, 1889101, 2585969] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail45 : primeTail 45 := by
  intro q hq hm hn
  have he := congr_small (s:=45) (d:=1204332) (y:=12) (by decide +kernel) hm
  exact (by decide : Nat.gcd 1204332 (200723*45) ≠ 1) (coprime_mod he (dvd_mul_right _ _))

set_option maxHeartbeats 2500000 in
theorem tail47 (pr : primeGood 2502619 4616606 9433980 13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075 147060) : primeTail 47 := by
  intro q hq hm hn
  have he := congr_small (s:=47) (d:=4616606) (y:=23) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 4616606) (by decide : 2502619 < 4616606) (by decide +kernel) he
  have lb : 2502619 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*47) (d:=4616606) (x:=2502619) (count:=147060) (g:=13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075) (e:=9433980)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 3, 3, 5, 5, 7, 11, 13, 19, 31, 37, 41, 61, 73, 103, 109, 137, 151, 181, 307, 331, 409, 613, 631, 919, 953, 1021, 1321, 1531, 2143, 2857, 3061, 4421, 6121, 6529, 11119, 12241, 13669, 16831, 23311, 26317, 36721, 36997, 43691, 51001, 54001, 70381, 106591, 110989, 123931, 131071, 246641, 314467, 369961] (by decide +kernel) (by decide +kernel) hq hm hn he

set_option maxHeartbeats 2500000 in
theorem tail49 : primeTail 49 := by
  intro q hq hm hn
  have he := congr_small (s:=49) (d:=4215162) (y:=21) (by decide +kernel) hm
  exact (by decide : Nat.gcd 4215162 (200723*49) ≠ 1) (coprime_mod he (dvd_mul_right _ _))

set_option maxHeartbeats 2500000 in
theorem tail51 (pr : primeGood 444737 802888 10236872 255 779274) : primeTail 51 := by
  intro q hq hm hn
  have he := congr_small (s:=51) (d:=802888) (y:=8) (by decide +kernel) hm
  have hl := locate (by decide : 1 < 802888) (by decide : 444737 < 802888) (by decide +kernel) he
  have lb : 444737 ≤ q := by omega
  exact stop_prime (q:=q) (v:=200723*51) (d:=802888) (x:=444737) (count:=779274) (g:=255) (e:=10236872)
    lb (by decide +kernel) (by decide +kernel) (by decide) pr
    [3, 5, 17] (by decide +kernel) (by decide +kernel) hq hm hn he

theorem divide_cases (k : ℕ) (hk : 51 < k) (hmax : k ≤ 31909161926962) :
    (∃ u x : ℕ, 0 < u ∧ u ≤ 51 ∧ x.Prime ∧ k = u*x) ∨
    (∃ s : ℕ, 51 < s ∧ s ≤ 2601 ∧ marked s = true ∧ s ∣ k) ∨
    (∃ s : ℕ, 51 < s ∧ s ≤ 5648819 ∧ s.Prime ∧ s ∣ k) := by
  let u := Nat.findGreatest (fun u => u ∣ k) 51
  have hlu : 1 ≤ u := Nat.le_findGreatest (P := fun u => u ∣ k) (by decide : 1 ≤ 51) (one_dvd k)
  have hhu : u ≤ 51 := Nat.findGreatest_le _
  have hd : u ∣ k := Nat.findGreatest_spec (P := fun u => u ∣ k) (by decide : 1 ≤ 51) (one_dvd k)
  obtain ⟨x,hx⟩ := hd
  have hxx : 1 < x := by
    by_contra! h
    have hh := Nat.mul_le_mul_left u h
    rw [Nat.mul_one] at hh
    omega
  by_cases hp : Nat.Prime x
  · exact Or.inl ⟨u,x,hlu,hhu,hp,hx⟩
  let s := x.minFac
  have hs : s.Prime := Nat.minFac_prime (by omega)
  have hds : s ∣ x := Nat.minFac_dvd x
  have hu : u * s ∣ k := by rw [hx]; exact Nat.mul_dvd_mul_left u hds
  by_cases h : s ≤ 51
  · have ht : u < u * s := by
      have := Nat.mul_lt_mul_of_pos_left hs.one_lt hlu
      simpa using this
    have hnot : 51 < u*s := by
      by_contra! hle
      exact (not_le.mpr ht) (Nat.le_findGreatest (P := fun u => u ∣ k) hle hu)
    exact Or.inr (Or.inl ⟨u*s,hnot,Nat.mul_le_mul hhu h,
      products u (by omega) hlu s (by omega) ((bitsOK s (by omega)).mpr hs),hu⟩)
  have hxk : x ≤ k := Nat.le_of_dvd (by omega) ⟨u, by rw [Nat.mul_comm x u]; exact hx⟩
  have hsq : s^2 ≤ x := Nat.minFac_sq_le_self (by omega) hp
  have hsmax : s ≤ 5648819 := by
    by_contra! htt
    have := Nat.mul_le_mul (show 5648820 ≤ s by omega) (show 5648820 ≤ s by omega)
    rw [sq] at hsq
    omega
  exact Or.inr (Or.inr ⟨s,by omega,hsmax,hs,(dvd_mul_left s u).trans hu⟩)



theorem reduced (hu : ∀ u, u ≤ 51 → u%2=1 → primeTail u)
    (sm : Small 53 1275) (bg : CoversBig 2378 2823232) :
    Cover 40289722729 40289522006 158971920 := by
  intro i hi hm
  let k := 200722*(i+1)+1
  have he : 40289722729 + 40289522006*i = 200723*k := by unfold k; ring
  rw [he] at hm
  have hn : 200723*k < 6404902709465794249 := by unfold k; omega
  have odd_of_dvd (s : ℕ) (hs : s ∣ k) : s%2=1 := by
    have ht : ¬2 ∣ k := by unfold k; omega
    have : ¬2 ∣ s := fun h => ht (h.trans hs)
    omega
  have small (s : ℕ) (h : 51 < s) (hl : s ≤ 2601) (ht : marked s = true) (hs : s ∣ k) : False := by
    have ho := odd_of_dvd _ hs
    have hh := sm ((s-53)/2) (by omega)
    rw [show 53+2*((s-53)/2)=s by omega] at hh
    exact hh ht _ hn hm (Nat.mul_dvd_mul_left 200723 hs)
  rcases divide_cases k (by unfold k; omega) (by unfold k; omega) with
    ⟨u,q,_,hl,hq,heq⟩ | ⟨s,h,hl,ht,hs⟩ | ⟨s,h,hl,hp,hs⟩
  · have ho := odd_of_dvd u ⟨q,heq⟩
    rw [heq, ← Nat.mul_assoc] at hn hm
    exact hu u hl ho q hq hm hn
  · exact small s h hl ht hs
  · by_cases hle : s ≤ 2377
    · have ht : marked s = true := by
        unfold marked
        rw [(bitsOK s (by omega)).mpr hp]
        rfl
      exact small s h (by omega) ht hs
    have ho := odd_of_dvd _ hs
    have hh := bg ((s-2379)/2) (by omega)
    rw [show 2378+(2*((s-2379)/2)+1)=s by omega] at hh
    exact large_ok hp (by omega) hl hh hm (Nat.mul_dvd_mul_left 200723 hs) hn

def z1_0 : PLift (good 401445 200722 num1 602169 128) := ⟨ branch (m:=401445) (d:=200722) (c:=num1) (g:=602169) (w:=0) (l:=0) (by decide +kernel)⟩
def z1_1 : PLift (good 9433935 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=9433935) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_2 : PLift (good 345315504975 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=345315504975) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_3 : PLift (good 690621576015 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=690621576015) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_4 : PLift (good 1035927647055 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=1035927647055) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_5 : PLift (good 1381233718095 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=1381233718095) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_6 : PLift (good 1726539789135 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=1726539789135) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_7 : PLift (good 2071845860175 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=2071845860175) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_8 : PLift (good 2417151931215 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=2417151931215) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_9 : PLift (good 2762458002255 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=2762458002255) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_10 : PLift (good 3107764073295 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=3107764073295) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_11 : PLift (good 3453070144335 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=3453070144335) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_12 : PLift (good 3798376215375 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=3798376215375) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_13 : PLift (good 4143682286415 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=4143682286415) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_14 : PLift (good 4488988357455 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=4488988357455) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_15 : PLift (good 4834294428495 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=4834294428495) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_16 : PLift (good 5179600499535 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=5179600499535) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_17 : PLift (good 5524906570575 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=5524906570575) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_18 : PLift (good 5870212641615 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=5870212641615) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_19 : PLift (good 6215518712655 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=6215518712655) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_20 : PLift (good 6560824783695 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=6560824783695) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_21 : PLift (good 6906130854735 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=6906130854735) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_22 : PLift (good 7251436925775 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=7251436925775) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_23 : PLift (good 7596742996815 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=7596742996815) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_24 : PLift (good 7942049067855 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=7942049067855) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_25 : PLift (good 8287355138895 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=8287355138895) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_26 : PLift (good 8632661209935 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=8632661209935) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_27 : PLift (good 8977967280975 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=8977967280975) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_28 : PLift (good 9323273352015 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=9323273352015) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_29 : PLift (good 9668579423055 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=9668579423055) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_30 : PLift (good 10013885494095 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=10013885494095) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_31 : PLift (good 10359191565135 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=10359191565135) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_32 : PLift (good 10704497636175 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=10704497636175) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_33 : PLift (good 11049803707215 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=11049803707215) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_34 : PLift (good 11395109778255 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=11395109778255) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_35 : PLift (good 11740415849295 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=11740415849295) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_36 : PLift (good 12085721920335 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=12085721920335) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_37 : PLift (good 12431027991375 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=12431027991375) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_38 : PLift (good 12776334062415 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=12776334062415) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_39 : PLift (good 13121640133455 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=13121640133455) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_40 : PLift (good 13466946204495 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=13466946204495) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_41 : PLift (good 13812252275535 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=13812252275535) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_42 : PLift (good 14157558346575 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=14157558346575) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_43 : PLift (good 14502864417615 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=14502864417615) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_44 : PLift (good 14848170488655 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=14848170488655) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_45 : PLift (good 15193476559695 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=15193476559695) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_46 : PLift (good 15538782630735 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=15538782630735) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_47 : PLift (good 15884088701775 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=15884088701775) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_48 : PLift (good 16229394772815 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=16229394772815) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_49 : PLift (good 16574700843855 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=16574700843855) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_50 : PLift (good 16920006914895 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=16920006914895) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_51 : PLift (good 17265312985935 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=17265312985935) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_52 : PLift (good 17610619056975 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=17610619056975) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_53 : PLift (good 17955925128015 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=17955925128015) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_54 : PLift (good 18301231199055 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=18301231199055) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_55 : PLift (good 18646537270095 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=18646537270095) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_56 : PLift (good 18991843341135 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=18991843341135) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_57 : PLift (good 19337149412175 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=19337149412175) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_58 : PLift (good 19682455483215 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=19682455483215) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_59 : PLift (good 20027761554255 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=20027761554255) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_60 : PLift (good 20373067625295 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=20373067625295) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_61 : PLift (good 20718373696335 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=20718373696335) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_62 : PLift (good 21063679767375 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=21063679767375) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_63 : PLift (good 21408985838415 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=21408985838415) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_64 : PLift (good 21754291909455 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=21754291909455) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_65 : PLift (good 22099597980495 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=22099597980495) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_66 : PLift (good 22444904051535 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=22444904051535) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_67 : PLift (good 22790210122575 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=22790210122575) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_68 : PLift (good 23135516193615 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=23135516193615) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_69 : PLift (good 23480822264655 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=23480822264655) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_70 : PLift (good 23826128335695 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=23826128335695) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_71 : PLift (good 24171434406735 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=24171434406735) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_72 : PLift (good 24516740477775 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=24516740477775) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_73 : PLift (good 24862046548815 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=24862046548815) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_74 : PLift (good 25207352619855 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=25207352619855) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_75 : PLift (good 25552658690895 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=25552658690895) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_76 : PLift (good 25897964761935 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=25897964761935) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_77 : PLift (good 26243270832975 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=26243270832975) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_78 : PLift (good 26588576904015 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=26588576904015) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_79 : PLift (good 26933882975055 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=26933882975055) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_80 : PLift (good 27279189046095 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=27279189046095) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_81 : PLift (good 27624495117135 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=27624495117135) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_82 : PLift (good 27969801188175 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=27969801188175) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_83 : PLift (good 28315107259215 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=28315107259215) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_84 : PLift (good 28660413330255 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=28660413330255) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_85 : PLift (good 29005719401295 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=29005719401295) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_86 : PLift (good 29351025472335 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=29351025472335) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_87 : PLift (good 29696331543375 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=29696331543375) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_88 : PLift (good 30041637614415 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=30041637614415) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_89 : PLift (good 30386943685455 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=30386943685455) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_90 : PLift (good 30732249756495 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=30732249756495) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_91 : PLift (good 31077555827535 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=31077555827535) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_92 : PLift (good 31422861898575 200722 num1 602169 1720320) := ⟨ wheelBranch (m:=31422861898575) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z1_93 : PLift (good 31768167969615 200722 num1 602169 430080) := ⟨ wheelBranch (m:=31768167969615) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=12) (by decide) (by decide) (by decide +kernel)⟩
def z1_94 : PLift (good 31854494487375 200722 num1 602169 215040) := ⟨ wheelBranch (m:=31854494487375) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=11) (by decide) (by decide) (by decide +kernel)⟩
def z1_95 : PLift (good 31897657746255 200722 num1 602169 53760) := ⟨ wheelBranch (m:=31897657746255) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=9) (by decide) (by decide) (by decide +kernel)⟩
def z1_96 : PLift (good 31908448560975 200722 num1 602169 3360) := ⟨ wheelBranch (m:=31908448560975) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=5) (by decide) (by decide) (by decide +kernel)⟩
def z1_97 : PLift (good 31909122986895 200722 num1 602169 105) := ⟨ wheelBranch (m:=31909122986895) (d:=200722) (c:=num1) (g:=602169) (w:=5) (n:=0) (by decide) (by decide) (by decide +kernel)⟩
def z1_98 : PLift (good 31909136234547 200722 num1 602169 128) := ⟨ branch (m:=31909136234547) (d:=200722) (c:=num1) (g:=602169) (w:=0) (l:=0) (by decide +kernel)⟩
set_option maxHeartbeats 8000000 in
theorem range1 : good 401445 200722 num1 602169 158971919 :=
  (overlap (k:=158971791) (overlap (k:=45) z1_0.down (extend (extend (extend (extend (extend (extend z1_1.down z1_2.down) (extend z1_3.down (extend z1_4.down z1_5.down))) (extend (extend z1_6.down (extend z1_7.down z1_8.down)) (extend z1_9.down (extend z1_10.down z1_11.down)))) (extend (extend (extend z1_12.down (extend z1_13.down z1_14.down)) (extend z1_15.down (extend z1_16.down z1_17.down))) (extend (extend z1_18.down (extend z1_19.down z1_20.down)) (extend z1_21.down (extend z1_22.down z1_23.down))))) (extend (extend (extend (extend z1_24.down z1_25.down) (extend z1_26.down (extend z1_27.down z1_28.down))) (extend (extend z1_29.down (extend z1_30.down z1_31.down)) (extend z1_32.down (extend z1_33.down z1_34.down)))) (extend (extend (extend z1_35.down (extend z1_36.down z1_37.down)) (extend z1_38.down (extend z1_39.down z1_40.down))) (extend (extend z1_41.down (extend z1_42.down z1_43.down)) (extend z1_44.down (extend z1_45.down z1_46.down)))))) (extend (extend (extend (extend (extend z1_47.down z1_48.down) (extend z1_49.down (extend z1_50.down z1_51.down))) (extend (extend z1_52.down (extend z1_53.down z1_54.down)) (extend z1_55.down (extend z1_56.down z1_57.down)))) (extend (extend (extend z1_58.down (extend z1_59.down z1_60.down)) (extend z1_61.down (extend z1_62.down z1_63.down))) (extend (extend z1_64.down (extend z1_65.down z1_66.down)) (extend z1_67.down (extend z1_68.down z1_69.down))))) (extend (extend (extend (extend z1_70.down z1_71.down) (extend z1_72.down (extend z1_73.down z1_74.down))) (extend (extend z1_75.down (extend z1_76.down z1_77.down)) (extend z1_78.down (extend z1_79.down z1_80.down)))) (extend (extend (extend z1_81.down (extend z1_82.down z1_83.down)) (extend z1_84.down (extend z1_85.down z1_86.down))) (extend (extend z1_87.down (extend z1_88.down z1_89.down)) (extend z1_90.down (extend z1_91.down (extend z1_92.down (extend z1_93.down (extend z1_94.down (extend z1_95.down (extend z1_96.down z1_97.down)))))))))))) (by decide)) z1_98.down (by decide))
def z3_0 : PLift (good 133815 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 128) := ⟨ branch (m:=133815) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=0) (l:=0) (by decide +kernel)⟩
def z3_1 : PLift (good 3144645 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=3144645) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_2 : PLift (good 345309215685 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=345309215685) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_3 : PLift (good 690615286725 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=690615286725) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_4 : PLift (good 1035921357765 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=1035921357765) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_5 : PLift (good 1381227428805 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=1381227428805) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_6 : PLift (good 1726533499845 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=1726533499845) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_7 : PLift (good 2071839570885 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=2071839570885) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_8 : PLift (good 2417145641925 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=2417145641925) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_9 : PLift (good 2762451712965 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=2762451712965) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_10 : PLift (good 3107757784005 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=3107757784005) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_11 : PLift (good 3453063855045 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=3453063855045) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_12 : PLift (good 3798369926085 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=3798369926085) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_13 : PLift (good 4143675997125 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=4143675997125) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_14 : PLift (good 4488982068165 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=4488982068165) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_15 : PLift (good 4834288139205 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=4834288139205) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_16 : PLift (good 5179594210245 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=5179594210245) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_17 : PLift (good 5524900281285 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=5524900281285) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_18 : PLift (good 5870206352325 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=5870206352325) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_19 : PLift (good 6215512423365 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=6215512423365) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_20 : PLift (good 6560818494405 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=6560818494405) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_21 : PLift (good 6906124565445 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=6906124565445) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_22 : PLift (good 7251430636485 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=7251430636485) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_23 : PLift (good 7596736707525 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=7596736707525) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_24 : PLift (good 7942042778565 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=7942042778565) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_25 : PLift (good 8287348849605 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=8287348849605) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_26 : PLift (good 8632654920645 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=8632654920645) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_27 : PLift (good 8977960991685 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=8977960991685) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_28 : PLift (good 9323267062725 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=9323267062725) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_29 : PLift (good 9668573133765 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=9668573133765) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_30 : PLift (good 10013879204805 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 1720320) := ⟨ wheelBranch (m:=10013879204805) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z3_31 : PLift (good 10359185275845 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 860160) := ⟨ wheelBranch (m:=10359185275845) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=13) (by decide) (by decide) (by decide +kernel)⟩
def z3_32 : PLift (good 10531838311365 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 430080) := ⟨ wheelBranch (m:=10531838311365) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=12) (by decide) (by decide) (by decide +kernel)⟩
def z3_33 : PLift (good 10618164829125 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 53760) := ⟨ wheelBranch (m:=10618164829125) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=9) (by decide) (by decide) (by decide +kernel)⟩
def z3_34 : PLift (good 10628955643845 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 26880) := ⟨ wheelBranch (m:=10628955643845) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=8) (by decide) (by decide) (by decide +kernel)⟩
def z3_35 : PLift (good 10634351051205 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 6720) := ⟨ wheelBranch (m:=10634351051205) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=6) (by decide) (by decide) (by decide +kernel)⟩
def z3_36 : PLift (good 10635699903045 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 3360) := ⟨ wheelBranch (m:=10635699903045) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=7) (n:=5) (by decide) (by decide) (by decide +kernel)⟩
def z3_37 : PLift (good 10636361683479 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 128) := ⟨ branch (m:=10636361683479) (d:=200722) (c:=num3) (g:=327678578921904309906709751479206587037581699610391360467746083462095) (w:=0) (l:=0) (by decide +kernel)⟩
set_option maxHeartbeats 8000000 in
theorem range3 : good 133815 200722 num3 327678578921904309906709751479206587037581699610391360467746083462095 52990640 :=
  (overlap (k:=52990512) (overlap (k:=15) z3_0.down (extend (extend (extend (extend z3_1.down (extend z3_2.down z3_3.down)) (extend (extend z3_4.down z3_5.down) (extend z3_6.down z3_7.down))) (extend (extend (extend z3_8.down z3_9.down) (extend z3_10.down z3_11.down)) (extend (extend z3_12.down z3_13.down) (extend z3_14.down z3_15.down)))) (extend (extend (extend z3_16.down (extend z3_17.down z3_18.down)) (extend (extend z3_19.down z3_20.down) (extend z3_21.down z3_22.down))) (extend (extend (extend z3_23.down z3_24.down) (extend z3_25.down z3_26.down)) (extend (extend z3_27.down z3_28.down) (extend z3_29.down (extend z3_30.down (extend z3_31.down (extend z3_32.down (extend z3_33.down (extend z3_34.down (extend z3_35.down z3_36.down))))))))))) (by decide)) z3_37.down (by decide))
def z5_0 : PLift (good 281011 401444 num5 5564036079 128) := ⟨ branch (m:=281011) (d:=401444) (c:=num5) (g:=5564036079) (w:=0) (l:=0) (by decide +kernel)⟩
def z5_1 : PLift (good 18747435 401444 num5 5564036079 1720320) := ⟨ wheelBranch (m:=18747435) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z5_2 : PLift (good 690630889515 401444 num5 5564036079 1720320) := ⟨ wheelBranch (m:=690630889515) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z5_3 : PLift (good 1381243031595 401444 num5 5564036079 1720320) := ⟨ wheelBranch (m:=1381243031595) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z5_4 : PLift (good 2071855173675 401444 num5 5564036079 1720320) := ⟨ wheelBranch (m:=2071855173675) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z5_5 : PLift (good 2762467315755 401444 num5 5564036079 1720320) := ⟨ wheelBranch (m:=2762467315755) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z5_6 : PLift (good 3453079457835 401444 num5 5564036079 1720320) := ⟨ wheelBranch (m:=3453079457835) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z5_7 : PLift (good 4143691599915 401444 num5 5564036079 1720320) := ⟨ wheelBranch (m:=4143691599915) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z5_8 : PLift (good 4834303741995 401444 num5 5564036079 1720320) := ⟨ wheelBranch (m:=4834303741995) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z5_9 : PLift (good 5524915884075 401444 num5 5564036079 1720320) := ⟨ wheelBranch (m:=5524915884075) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z5_10 : PLift (good 6215528026155 401444 num5 5564036079 215040) := ⟨ wheelBranch (m:=6215528026155) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=11) (by decide) (by decide) (by decide +kernel)⟩
def z5_11 : PLift (good 6301854543915 401444 num5 5564036079 107520) := ⟨ wheelBranch (m:=6301854543915) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=10) (by decide) (by decide) (by decide +kernel)⟩
def z5_12 : PLift (good 6345017802795 401444 num5 5564036079 53760) := ⟨ wheelBranch (m:=6345017802795) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=9) (by decide) (by decide) (by decide +kernel)⟩
def z5_13 : PLift (good 6366599432235 401444 num5 5564036079 26880) := ⟨ wheelBranch (m:=6366599432235) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=8) (by decide) (by decide) (by decide +kernel)⟩
def z5_14 : PLift (good 6377390246955 401444 num5 5564036079 6720) := ⟨ wheelBranch (m:=6377390246955) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=6) (by decide) (by decide) (by decide +kernel)⟩
def z5_15 : PLift (good 6380087950635 401444 num5 5564036079 3360) := ⟨ wheelBranch (m:=6380087950635) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=5) (by decide) (by decide) (by decide +kernel)⟩
def z5_16 : PLift (good 6381436802475 401444 num5 5564036079 840) := ⟨ wheelBranch (m:=6381436802475) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=3) (by decide) (by decide) (by decide +kernel)⟩
def z5_17 : PLift (good 6381774015435 401444 num5 5564036079 105) := ⟨ wheelBranch (m:=6381774015435) (d:=401444) (c:=num5) (g:=5564036079) (w:=7) (n:=0) (by decide) (by decide) (by decide +kernel)⟩
def z5_18 : PLift (good 6381781241427 401444 num5 5564036079 128) := ⟨ branch (m:=6381781241427) (d:=401444) (c:=num5) (g:=5564036079) (w:=0) (l:=0) (by decide +kernel)⟩
set_option maxHeartbeats 8000000 in
theorem range5 : good 281011 401444 num5 5564036079 15897192 :=
  (overlap (k:=15897064) (overlap (k:=46) z5_0.down (extend (extend (extend z5_1.down z5_2.down) (extend z5_3.down z5_4.down)) (extend (extend z5_5.down z5_6.down) (extend z5_7.down (extend z5_8.down (extend z5_9.down (extend z5_10.down (extend z5_11.down (extend z5_12.down (extend z5_13.down (extend z5_14.down (extend z5_15.down (extend z5_16.down z5_17.down)))))))))))) (by decide)) z5_18.down (by decide))
def z7_0 : PLift (good 544817 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 1048576) := ⟨ branch (m:=544817) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=7) (l:=6) (by decide +kernel)⟩
def z7_1 : PLift (good 631417360433 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 1048576) := ⟨ branch (m:=631417360433) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=7) (l:=6) (by decide +kernel)⟩
def z7_2 : PLift (good 1262834176049 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 1048576) := ⟨ branch (m:=1262834176049) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=7) (l:=6) (by decide +kernel)⟩
def z7_3 : PLift (good 1894250991665 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 1048576) := ⟨ branch (m:=1894250991665) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=7) (l:=6) (by decide +kernel)⟩
def z7_4 : PLift (good 2525667807281 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 1048576) := ⟨ branch (m:=2525667807281) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=7) (l:=6) (by decide +kernel)⟩
def z7_5 : PLift (good 3157084622897 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 1048576) := ⟨ branch (m:=3157084622897) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=7) (l:=6) (by decide +kernel)⟩
def z7_6 : PLift (good 3788501438513 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 128) := ⟨ branch (m:=3788501438513) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=0) (l:=0) (by decide +kernel)⟩
def z7_7 : PLift (good 3788527331651 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 128) := ⟨ branch (m:=3788527331651) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=0) (l:=0) (by decide +kernel)⟩
def z7_8 : PLift (good 3788604408899 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 512) := ⟨ branch (m:=3788604408899) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=2) (l:=0) (by decide +kernel)⟩
def z7_9 : PLift (good 3788912717891 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 32768) := ⟨ branch (m:=3788912717891) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=7) (l:=1) (by decide +kernel)⟩
def z7_10 : PLift (good 3808644493379 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 65536) := ⟨ branch (m:=3808644493379) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=7) (l:=2) (by decide +kernel)⟩
def z7_11 : PLift (good 3848108044355 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 131072) := ⟨ branch (m:=3848108044355) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=7) (l:=3) (by decide +kernel)⟩
def z7_12 : PLift (good 3927035146307 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 1048576) := ⟨ branch (m:=3927035146307) (d:=602166) (c:=num7) (g:=3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975) (w:=7) (l:=6) (by decide +kernel)⟩
set_option maxHeartbeats 6000000 in
theorem range7 : good 544817 602166 num7 3048270853686613161831212103458172806185007873356855935777632964865690577341333322991915329534602226595802204975 7570091 :=
  (extend (extend z7_0.down (extend z7_1.down z7_2.down)) (extend (extend z7_3.down z7_4.down) (extend z7_5.down (extend (extend (extend (extend (extend (overlap (k:=43) z7_6.down z7_7.down (by decide)) z7_8.down) z7_9.down) z7_10.down) z7_11.down) z7_12.down))))
def z11_0 : PLift (good 237217 1003610 num11 1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833 1048576) := ⟨ branch (m:=237217) (d:=1003610) (c:=num11) (g:=1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833) (w:=8) (l:=5) (by decide +kernel)⟩
def z11_1 : PLift (good 1052361596577 1003610 num11 1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833 128) := ⟨ branch (m:=1052361596577) (d:=1003610) (c:=num11) (g:=1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833) (w:=0) (l:=0) (by decide +kernel)⟩
def z11_2 : PLift (good 1052392708487 1003610 num11 1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833 128) := ⟨ branch (m:=1052392708487) (d:=1003610) (c:=num11) (g:=1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833) (w:=0) (l:=0) (by decide +kernel)⟩
def z11_3 : PLift (good 1052521170567 1003610 num11 1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833 512) := ⟨ branch (m:=1052521170567) (d:=1003610) (c:=num11) (g:=1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833) (w:=2) (l:=0) (by decide +kernel)⟩
def z11_4 : PLift (good 1053035018887 1003610 num11 1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833 2048) := ⟨ branch (m:=1053035018887) (d:=1003610) (c:=num11) (g:=1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833) (w:=4) (l:=0) (by decide +kernel)⟩
def z11_5 : PLift (good 1055090412167 1003610 num11 1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833 4096) := ⟨ branch (m:=1055090412167) (d:=1003610) (c:=num11) (g:=1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833) (w:=5) (l:=0) (by decide +kernel)⟩
def z11_6 : PLift (good 1059201198727 1003610 num11 1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833 262144) := ⟨ branch (m:=1059201198727) (d:=1003610) (c:=num11) (g:=1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833) (w:=8) (l:=3) (by decide +kernel)⟩
def z11_7 : PLift (good 1322291538567 1003610 num11 1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833 524288) := ⟨ branch (m:=1322291538567) (d:=1003610) (c:=num11) (g:=1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833) (w:=8) (l:=4) (by decide +kernel)⟩
def z11_8 : PLift (good 1848472218247 1003610 num11 1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833 1048576) := ⟨ branch (m:=1848472218247) (d:=1003610) (c:=num11) (g:=1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833) (w:=8) (l:=5) (by decide +kernel)⟩
set_option maxHeartbeats 6000000 in
theorem range11 : good 237217 1003610 num11 1426057177280697242739871770988322605254974785025780269591296042002364681394143274466733279826808944254116214524094989255556113974879110733363486462580424369265137455931440975426195424218857132029863248473578928960814878567594432710299957406214880994813363644812895715632955098486725494623424959424058916750447833 2890399 :=
  (extend z11_0.down (extend (extend (extend (extend (extend (extend (overlap (k:=31) z11_1.down z11_2.down (by decide)) z11_3.down) z11_4.down) z11_5.down) z11_6.down) z11_7.down) z11_8.down))
def z13_0 : PLift (good 293363 1204332 num13 49668652062851824492971836759359 128) := ⟨ branch (m:=293363) (d:=1204332) (c:=num13) (g:=49668652062851824492971836759359) (w:=0) (l:=0) (by decide +kernel)⟩
def z13_1 : PLift (good 103865915 1204332 num13 49668652062851824492971836759359 256) := ⟨ branch (m:=103865915) (d:=1204332) (c:=num13) (g:=49668652062851824492971836759359) (w:=1) (l:=0) (by decide +kernel)⟩
def z13_2 : PLift (good 412174907 1204332 num13 49668652062851824492971836759359 2048) := ⟨ branch (m:=412174907) (d:=1204332) (c:=num13) (g:=49668652062851824492971836759359) (w:=4) (l:=0) (by decide +kernel)⟩
def z13_3 : PLift (good 2878646843 1204332 num13 49668652062851824492971836759359 4096) := ⟨ branch (m:=2878646843) (d:=1204332) (c:=num13) (g:=49668652062851824492971836759359) (w:=5) (l:=0) (by decide +kernel)⟩
def z13_4 : PLift (good 7811590715 1204332 num13 49668652062851824492971836759359 65536) := ⟨ branch (m:=7811590715) (d:=1204332) (c:=num13) (g:=49668652062851824492971836759359) (w:=8) (l:=1) (by decide +kernel)⟩
def z13_5 : PLift (good 86738692667 1204332 num13 49668652062851824492971836759359 131072) := ⟨ branch (m:=86738692667) (d:=1204332) (c:=num13) (g:=49668652062851824492971836759359) (w:=8) (l:=2) (by decide +kernel)⟩
def z13_6 : PLift (good 244592896571 1204332 num13 49668652062851824492971836759359 262144) := ⟨ branch (m:=244592896571) (d:=1204332) (c:=num13) (g:=49668652062851824492971836759359) (w:=8) (l:=3) (by decide +kernel)⟩
def z13_7 : PLift (good 560301304379 1204332 num13 49668652062851824492971836759359 524288) := ⟨ branch (m:=560301304379) (d:=1204332) (c:=num13) (g:=49668652062851824492971836759359) (w:=8) (l:=4) (by decide +kernel)⟩
def z13_8 : PLift (good 1191718119995 1204332 num13 49668652062851824492971836759359 1048576) := ⟨ branch (m:=1191718119995) (d:=1204332) (c:=num13) (g:=49668652062851824492971836759359) (w:=8) (l:=5) (by decide +kernel)⟩
set_option maxHeartbeats 6000000 in
theorem range13 : good 293363 1204332 num13 49668652062851824492971836759359 2038102 :=
  (extend (extend (extend (extend (extend (extend (extend (overlap (k:=86) z13_0.down z13_1.down (by decide)) z13_2.down) z13_3.down) z13_4.down) z13_5.down) z13_6.down) z13_7.down) z13_8.down)
def z15_0 : PLift (good 227485 401444 num15 671871924338667716491545 128) := ⟨ branch (m:=227485) (d:=401444) (c:=num15) (g:=671871924338667716491545) (w:=0) (l:=0) (by decide +kernel)⟩
def z15_1 : PLift (good 34350225 401444 num15 671871924338667716491545 1720320) := ⟨ wheelBranch (m:=34350225) (d:=401444) (c:=num15) (g:=671871924338667716491545) (w:=9) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z15_2 : PLift (good 690646492305 401444 num15 671871924338667716491545 1720320) := ⟨ wheelBranch (m:=690646492305) (d:=401444) (c:=num15) (g:=671871924338667716491545) (w:=9) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z15_3 : PLift (good 1381258634385 401444 num15 671871924338667716491545 1720320) := ⟨ wheelBranch (m:=1381258634385) (d:=401444) (c:=num15) (g:=671871924338667716491545) (w:=9) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z15_4 : PLift (good 2071870776465 401444 num15 671871924338667716491545 107520) := ⟨ wheelBranch (m:=2071870776465) (d:=401444) (c:=num15) (g:=671871924338667716491545) (w:=9) (n:=10) (by decide) (by decide) (by decide +kernel)⟩
def z15_5 : PLift (good 2115034035345 401444 num15 671871924338667716491545 26880) := ⟨ wheelBranch (m:=2115034035345) (d:=401444) (c:=num15) (g:=671871924338667716491545) (w:=9) (n:=8) (by decide) (by decide) (by decide +kernel)⟩
def z15_6 : PLift (good 2125824850065 401444 num15 671871924338667716491545 3360) := ⟨ wheelBranch (m:=2125824850065) (d:=401444) (c:=num15) (g:=671871924338667716491545) (w:=9) (n:=5) (by decide) (by decide) (by decide +kernel)⟩
def z15_7 : PLift (good 2127173701905 401444 num15 671871924338667716491545 210) := ⟨ wheelBranch (m:=2127173701905) (d:=401444) (c:=num15) (g:=671871924338667716491545) (w:=9) (n:=1) (by decide) (by decide) (by decide +kernel)⟩
def z15_8 : PLift (good 2127226291069 401444 num15 671871924338667716491545 128) := ⟨ branch (m:=2127226291069) (d:=401444) (c:=num15) (g:=671871924338667716491545) (w:=0) (l:=0) (by decide +kernel)⟩
set_option maxHeartbeats 8000000 in
theorem range15 : good 227485 401444 num15 671871924338667716491545 5299064 :=
  (overlap (k:=5298936) (overlap (k:=85) z15_0.down (extend z15_1.down (extend z15_2.down (extend z15_3.down (extend z15_4.down (extend z15_5.down (extend z15_6.down z15_7.down)))))) (by decide)) z15_8.down (by decide))
def z17_0 : PLift (good 531323 802888 num17 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 128) := ⟨ branch (m:=531323) (d:=802888) (c:=num17) (g:=355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679) (w:=0) (l:=0) (by decide +kernel)⟩
def z17_1 : PLift (good 27829515 802888 num17 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 1720320) := ⟨ wheelBranch (m:=27829515) (d:=802888) (c:=num17) (g:=355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679) (w:=9) (n:=14) (by decide) (by decide) (by decide +kernel)⟩
def z17_2 : PLift (good 1381252113675 802888 num17 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 430080) := ⟨ wheelBranch (m:=1381252113675) (d:=802888) (c:=num17) (g:=355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679) (w:=9) (n:=12) (by decide) (by decide) (by decide +kernel)⟩
def z17_3 : PLift (good 1726558184715 802888 num17 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 107520) := ⟨ wheelBranch (m:=1726558184715) (d:=802888) (c:=num17) (g:=355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679) (w:=9) (n:=10) (by decide) (by decide) (by decide +kernel)⟩
def z17_4 : PLift (good 1812884702475 802888 num17 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 53760) := ⟨ wheelBranch (m:=1812884702475) (d:=802888) (c:=num17) (g:=355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679) (w:=9) (n:=9) (by decide) (by decide) (by decide +kernel)⟩
def z17_5 : PLift (good 1856047961355 802888 num17 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 13440) := ⟨ wheelBranch (m:=1856047961355) (d:=802888) (c:=num17) (g:=355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679) (w:=9) (n:=7) (by decide) (by decide) (by decide +kernel)⟩
def z17_6 : PLift (good 1866838776075 802888 num17 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 6720) := ⟨ wheelBranch (m:=1866838776075) (d:=802888) (c:=num17) (g:=355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679) (w:=9) (n:=6) (by decide) (by decide) (by decide +kernel)⟩
def z17_7 : PLift (good 1872234183435 802888 num17 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 3360) := ⟨ wheelBranch (m:=1872234183435) (d:=802888) (c:=num17) (g:=355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679) (w:=9) (n:=5) (by decide) (by decide) (by decide +kernel)⟩
def z17_8 : PLift (good 1874931887115 802888 num17 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 1680) := ⟨ wheelBranch (m:=1874931887115) (d:=802888) (c:=num17) (g:=355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679) (w:=9) (n:=4) (by decide) (by decide) (by decide +kernel)⟩
def z17_9 : PLift (good 1876280738955 802888 num17 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 840) := ⟨ wheelBranch (m:=1876280738955) (d:=802888) (c:=num17) (g:=355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679) (w:=9) (n:=3) (by decide) (by decide) (by decide +kernel)⟩
def z17_10 : PLift (good 1876906991595 802888 num17 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 128) := ⟨ branch (m:=1876906991595) (d:=802888) (c:=num17) (g:=355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679) (w:=0) (l:=0) (by decide +kernel)⟩
set_option maxHeartbeats 8000000 in
theorem range17 : good 531323 802888 num17 355609172004615917330218870634230969129997934719593065183539118152233197094922699326313679 2337822 :=
  (overlap (k:=2337694) (overlap (k:=34) z17_0.down (extend z17_1.down (extend z17_2.down (extend z17_3.down (extend z17_4.down (extend z17_5.down (extend z17_6.down (extend z17_7.down (extend z17_8.down z17_9.down)))))))) (by decide)) z17_10.down (by decide))
def z19_0 : PLift (good 834581 1806498 num19 69723017609472315721251733595501130474784495 128) := ⟨ branch (m:=834581) (d:=1806498) (c:=num19) (g:=69723017609472315721251733595501130474784495) (w:=0) (l:=0) (by decide +kernel)⟩
def z19_1 : PLift (good 224840333 1806498 num19 69723017609472315721251733595501130474784495 256) := ⟨ branch (m:=224840333) (d:=1806498) (c:=num19) (g:=69723017609472315721251733595501130474784495) (w:=1) (l:=0) (by decide +kernel)⟩
def z19_2 : PLift (good 687303821 1806498 num19 69723017609472315721251733595501130474784495 512) := ⟨ branch (m:=687303821) (d:=1806498) (c:=num19) (g:=69723017609472315721251733595501130474784495) (w:=2) (l:=0) (by decide +kernel)⟩
def z19_3 : PLift (good 1612230797 1806498 num19 69723017609472315721251733595501130474784495 1024) := ⟨ branch (m:=1612230797) (d:=1806498) (c:=num19) (g:=69723017609472315721251733595501130474784495) (w:=3) (l:=0) (by decide +kernel)⟩
def z19_4 : PLift (good 3462084749 1806498 num19 69723017609472315721251733595501130474784495 2048) := ⟨ branch (m:=3462084749) (d:=1806498) (c:=num19) (g:=69723017609472315721251733595501130474784495) (w:=4) (l:=0) (by decide +kernel)⟩
def z19_5 : PLift (good 7161792653 1806498 num19 69723017609472315721251733595501130474784495 8192) := ⟨ branch (m:=7161792653) (d:=1806498) (c:=num19) (g:=69723017609472315721251733595501130474784495) (w:=6) (l:=0) (by decide +kernel)⟩
def z19_6 : PLift (good 21960624269 1806498 num19 69723017609472315721251733595501130474784495 131072) := ⟨ branch (m:=21960624269) (d:=1806498) (c:=num19) (g:=69723017609472315721251733595501130474784495) (w:=9) (l:=1) (by decide +kernel)⟩
def z19_7 : PLift (good 258741930125 1806498 num19 69723017609472315721251733595501130474784495 262144) := ⟨ branch (m:=258741930125) (d:=1806498) (c:=num19) (g:=69723017609472315721251733595501130474784495) (w:=9) (l:=2) (by decide +kernel)⟩
def z19_8 : PLift (good 732304541837 1806498 num19 69723017609472315721251733595501130474784495 524288) := ⟨ branch (m:=732304541837) (d:=1806498) (c:=num19) (g:=69723017609472315721251733595501130474784495) (w:=9) (l:=3) (by decide +kernel)⟩
set_option maxHeartbeats 6000000 in
theorem range19 : good 834581 1806498 num19 69723017609472315721251733595501130474784495 929660 :=
  (extend (extend (extend (extend (extend (extend (extend (overlap (k:=124) z19_0.down z19_1.down (by decide)) z19_2.down) z19_3.down) z19_4.down) z19_5.down) z19_6.down) z19_7.down) z19_8.down)
def z23_0 : PLift (good 1998493 2207942 num23 4095 128) := ⟨ branch (m:=1998493) (d:=2207942) (c:=num23) (g:=4095) (w:=0) (l:=0) (by decide +kernel)⟩
def z23_1 : PLift (good 202921215 2207942 num23 4095 430080) := ⟨ wheelBranch (m:=202921215) (d:=2207942) (c:=num23) (g:=4095) (w:=10) (n:=12) (by decide) (by decide) (by decide +kernel)⟩
def z23_2 : PLift (good 949794616575 2207942 num23 4095 107520) := ⟨ wheelBranch (m:=949794616575) (d:=2207942) (c:=num23) (g:=4095) (w:=10) (n:=10) (by decide) (by decide) (by decide +kernel)⟩
def z23_3 : PLift (good 1187192540415 2207942 num23 4095 53760) := ⟨ wheelBranch (m:=1187192540415) (d:=2207942) (c:=num23) (g:=4095) (w:=10) (n:=9) (by decide) (by decide) (by decide +kernel)⟩
def z23_4 : PLift (good 1305891502335 2207942 num23 4095 26880) := ⟨ wheelBranch (m:=1305891502335) (d:=2207942) (c:=num23) (g:=4095) (w:=10) (n:=8) (by decide) (by decide) (by decide +kernel)⟩
def z23_5 : PLift (good 1365240983295 2207942 num23 4095 6720) := ⟨ wheelBranch (m:=1365240983295) (d:=2207942) (c:=num23) (g:=4095) (w:=10) (n:=6) (by decide) (by decide) (by decide +kernel)⟩
def z23_6 : PLift (good 1380078353535 2207942 num23 4095 1680) := ⟨ wheelBranch (m:=1380078353535) (d:=2207942) (c:=num23) (g:=4095) (w:=10) (n:=4) (by decide) (by decide) (by decide +kernel)⟩
def z23_7 : PLift (good 1383787696095 2207942 num23 4095 840) := ⟨ wheelBranch (m:=1383787696095) (d:=2207942) (c:=num23) (g:=4095) (w:=10) (n:=3) (by decide) (by decide) (by decide +kernel)⟩
def z23_8 : PLift (good 1385642367375 2207942 num23 4095 420) := ⟨ wheelBranch (m:=1385642367375) (d:=2207942) (c:=num23) (g:=4095) (w:=10) (n:=2) (by decide) (by decide) (by decide +kernel)⟩
def z23_9 : PLift (good 1386569703015 2207942 num23 4095 210) := ⟨ wheelBranch (m:=1386569703015) (d:=2207942) (c:=num23) (g:=4095) (w:=10) (n:=1) (by decide) (by decide) (by decide +kernel)⟩
def z23_10 : PLift (good 1387033370835 2207942 num23 4095 105) := ⟨ wheelBranch (m:=1387033370835) (d:=2207942) (c:=num23) (g:=4095) (w:=10) (n:=0) (by decide) (by decide) (by decide +kernel)⟩
def z23_11 : PLift (good 1387073113791 2207942 num23 4095 128) := ⟨ branch (m:=1387073113791) (d:=2207942) (c:=num23) (g:=4095) (w:=0) (l:=0) (by decide +kernel)⟩
set_option maxHeartbeats 8000000 in
theorem range23 : good 1998493 2207942 num23 4095 628347 :=
  (overlap (k:=628219) (overlap (k:=91) z23_0.down (extend z23_1.down (extend z23_2.down (extend z23_3.down (extend z23_4.down (extend z23_5.down (extend z23_6.down (extend z23_7.down (extend z23_8.down (extend z23_9.down z23_10.down))))))))) (by decide)) z23_11.down (by decide))
def z29_0 : PLift (good 1142039 2810108 num29 240873812335906593793304469028483286488770735065686626922740388674393 128) := ⟨ branch (m:=1142039) (d:=2810108) (c:=num29) (g:=240873812335906593793304469028483286488770735065686626922740388674393) (w:=0) (l:=0) (by decide +kernel)⟩
def z29_1 : PLift (good 15192579 2810108 num29 240873812335906593793304469028483286488770735065686626922740388674393 128) := ⟨ branch (m:=15192579) (d:=2810108) (c:=num29) (g:=240873812335906593793304469028483286488770735065686626922740388674393) (w:=0) (l:=0) (by decide +kernel)⟩
def z29_2 : PLift (good 374886403 2810108 num29 240873812335906593793304469028483286488770735065686626922740388674393 256) := ⟨ branch (m:=374886403) (d:=2810108) (c:=num29) (g:=240873812335906593793304469028483286488770735065686626922740388674393) (w:=1) (l:=0) (by decide +kernel)⟩
def z29_3 : PLift (good 1094274051 2810108 num29 240873812335906593793304469028483286488770735065686626922740388674393 2048) := ⟨ branch (m:=1094274051) (d:=2810108) (c:=num29) (g:=240873812335906593793304469028483286488770735065686626922740388674393) (w:=4) (l:=0) (by decide +kernel)⟩
def z29_4 : PLift (good 6849375235 2810108 num29 240873812335906593793304469028483286488770735065686626922740388674393 4096) := ⟨ branch (m:=6849375235) (d:=2810108) (c:=num29) (g:=240873812335906593793304469028483286488770735065686626922740388674393) (w:=5) (l:=0) (by decide +kernel)⟩
def z29_5 : PLift (good 18359577603 2810108 num29 240873812335906593793304469028483286488770735065686626922740388674393 8192) := ⟨ branch (m:=18359577603) (d:=2810108) (c:=num29) (g:=240873812335906593793304469028483286488770735065686626922740388674393) (w:=6) (l:=0) (by decide +kernel)⟩
def z29_6 : PLift (good 41379982339 2810108 num29 240873812335906593793304469028483286488770735065686626922740388674393 16384) := ⟨ branch (m:=41379982339) (d:=2810108) (c:=num29) (g:=240873812335906593793304469028483286488770735065686626922740388674393) (w:=7) (l:=0) (by decide +kernel)⟩
def z29_7 : PLift (good 87420791811 2810108 num29 240873812335906593793304469028483286488770735065686626922740388674393 32768) := ⟨ branch (m:=87420791811) (d:=2810108) (c:=num29) (g:=240873812335906593793304469028483286488770735065686626922740388674393) (w:=8) (l:=0) (by decide +kernel)⟩
def z29_8 : PLift (good 179502410755 2810108 num29 240873812335906593793304469028483286488770735065686626922740388674393 65536) := ⟨ branch (m:=179502410755) (d:=2810108) (c:=num29) (g:=240873812335906593793304469028483286488770735065686626922740388674393) (w:=9) (l:=0) (by decide +kernel)⟩
def z29_9 : PLift (good 363665648643 2810108 num29 240873812335906593793304469028483286488770735065686626922740388674393 262144) := ⟨ branch (m:=363665648643) (d:=2810108) (c:=num29) (g:=240873812335906593793304469028483286488770735065686626922740388674393) (w:=9) (l:=2) (by decide +kernel)⟩
set_option maxHeartbeats 6000000 in
theorem range29 : good 1142039 2810108 num29 240873812335906593793304469028483286488770735065686626922740388674393 391557 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (overlap (k:=5) z29_0.down z29_1.down (by decide)) z29_2.down) z29_3.down) z29_4.down) z29_5.down) z29_6.down) z29_7.down) z29_8.down) z29_9.down)
def z31_0 : PLift (good 537417 1003610 num31 235609855425100028270597374824047979074557669706829231654433497652605887046102505839 128) := ⟨ branch (m:=537417) (d:=1003610) (c:=num31) (g:=235609855425100028270597374824047979074557669706829231654433497652605887046102505839) (w:=0) (l:=0) (by decide +kernel)⟩
def z31_1 : PLift (good 89858707 1003610 num31 235609855425100028270597374824047979074557669706829231654433497652605887046102505839 512) := ⟨ branch (m:=89858707) (d:=1003610) (c:=num31) (g:=235609855425100028270597374824047979074557669706829231654433497652605887046102505839) (w:=2) (l:=0) (by decide +kernel)⟩
def z31_2 : PLift (good 603707027 1003610 num31 235609855425100028270597374824047979074557669706829231654433497652605887046102505839 1024) := ⟨ branch (m:=603707027) (d:=1003610) (c:=num31) (g:=235609855425100028270597374824047979074557669706829231654433497652605887046102505839) (w:=3) (l:=0) (by decide +kernel)⟩
def z31_3 : PLift (good 1631403667 1003610 num31 235609855425100028270597374824047979074557669706829231654433497652605887046102505839 8192) := ⟨ branch (m:=1631403667) (d:=1003610) (c:=num31) (g:=235609855425100028270597374824047979074557669706829231654433497652605887046102505839) (w:=6) (l:=0) (by decide +kernel)⟩
def z31_4 : PLift (good 9852976787 1003610 num31 235609855425100028270597374824047979074557669706829231654433497652605887046102505839 32768) := ⟨ branch (m:=9852976787) (d:=1003610) (c:=num31) (g:=235609855425100028270597374824047979074557669706829231654433497652605887046102505839) (w:=8) (l:=0) (by decide +kernel)⟩
def z31_5 : PLift (good 42739269267 1003610 num31 235609855425100028270597374824047979074557669706829231654433497652605887046102505839 65536) := ⟨ branch (m:=42739269267) (d:=1003610) (c:=num31) (g:=235609855425100028270597374824047979074557669706829231654433497652605887046102505839) (w:=9) (l:=0) (by decide +kernel)⟩
def z31_6 : PLift (good 108511854227 1003610 num31 235609855425100028270597374824047979074557669706829231654433497652605887046102505839 131072) := ⟨ branch (m:=108511854227) (d:=1003610) (c:=num31) (g:=235609855425100028270597374824047979074557669706829231654433497652605887046102505839) (w:=10) (l:=0) (by decide +kernel)⟩
def z31_7 : PLift (good 240057024147 1003610 num31 235609855425100028270597374824047979074557669706829231654433497652605887046102505839 262144) := ⟨ branch (m:=240057024147) (d:=1003610) (c:=num31) (g:=235609855425100028270597374824047979074557669706829231654433497652605887046102505839) (w:=10) (l:=1) (by decide +kernel)⟩
def z31_8 : PLift (good 503147363987 1003610 num31 235609855425100028270597374824047979074557669706829231654433497652605887046102505839 524288) := ⟨ branch (m:=503147363987) (d:=1003610) (c:=num31) (g:=235609855425100028270597374824047979074557669706829231654433497652605887046102505839) (w:=10) (l:=2) (by decide +kernel)⟩
set_option maxHeartbeats 6000000 in
theorem range31 : good 537417 1003610 num31 235609855425100028270597374824047979074557669706829231654433497652605887046102505839 1025625 :=
  (extend (extend (extend (extend (extend (extend (extend (overlap (k:=89) z31_0.down z31_1.down (by decide)) z31_2.down) z31_3.down) z31_4.down) z31_5.down) z31_6.down) z31_7.down) z31_8.down)
def z33_0 : PLift (good 413609 1003610 num33 3 128) := ⟨ branch (m:=413609) (d:=1003610) (c:=num33) (g:=3) (w:=0) (l:=0) (by decide +kernel)⟩
def z33_1 : PLift (good 10449709 1003610 num33 3 128) := ⟨ branch (m:=10449709) (d:=1003610) (c:=num33) (g:=3) (w:=0) (l:=0) (by decide +kernel)⟩
def z33_2 : PLift (good 138911789 1003610 num33 3 256) := ⟨ branch (m:=138911789) (d:=1003610) (c:=num33) (g:=3) (w:=1) (l:=0) (by decide +kernel)⟩
def z33_3 : PLift (good 395835949 1003610 num33 3 512) := ⟨ branch (m:=395835949) (d:=1003610) (c:=num33) (g:=3) (w:=2) (l:=0) (by decide +kernel)⟩
def z33_4 : PLift (good 909684269 1003610 num33 3 4096) := ⟨ branch (m:=909684269) (d:=1003610) (c:=num33) (g:=3) (w:=5) (l:=0) (by decide +kernel)⟩
def z33_5 : PLift (good 5020470829 1003610 num33 3 8192) := ⟨ branch (m:=5020470829) (d:=1003610) (c:=num33) (g:=3) (w:=6) (l:=0) (by decide +kernel)⟩
def z33_6 : PLift (good 13242043949 1003610 num33 3 32768) := ⟨ branch (m:=13242043949) (d:=1003610) (c:=num33) (g:=3) (w:=8) (l:=0) (by decide +kernel)⟩
def z33_7 : PLift (good 46128336429 1003610 num33 3 131072) := ⟨ branch (m:=46128336429) (d:=1003610) (c:=num33) (g:=3) (w:=10) (l:=0) (by decide +kernel)⟩
def z33_8 : PLift (good 177673506349 1003610 num33 3 262144) := ⟨ branch (m:=177673506349) (d:=1003610) (c:=num33) (g:=3) (w:=10) (l:=1) (by decide +kernel)⟩
def z33_9 : PLift (good 440763846189 1003610 num33 3 524288) := ⟨ branch (m:=440763846189) (d:=1003610) (c:=num33) (g:=3) (w:=10) (l:=2) (by decide +kernel)⟩
set_option maxHeartbeats 6000000 in
theorem range33 : good 413609 1003610 num33 3 963466 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (overlap (k:=10) z33_0.down z33_1.down (by decide)) z33_2.down) z33_3.down) z33_4.down) z33_5.down) z33_6.down) z33_7.down) z33_8.down) z33_9.down)
def z35_0 : PLift (good 1072429 1204332 num35 256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005 128) := ⟨ branch (m:=1072429) (d:=1204332) (c:=num35) (g:=256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005) (w:=0) (l:=0) (by decide +kernel)⟩
def z35_1 : PLift (good 21546073 1204332 num35 256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005 256) := ⟨ branch (m:=21546073) (d:=1204332) (c:=num35) (g:=256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005) (w:=1) (l:=0) (by decide +kernel)⟩
def z35_2 : PLift (good 329855065 1204332 num35 256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005 1024) := ⟨ branch (m:=329855065) (d:=1204332) (c:=num35) (g:=256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005) (w:=3) (l:=0) (by decide +kernel)⟩
def z35_3 : PLift (good 1563091033 1204332 num35 256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005 2048) := ⟨ branch (m:=1563091033) (d:=1204332) (c:=num35) (g:=256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005) (w:=4) (l:=0) (by decide +kernel)⟩
def z35_4 : PLift (good 4029562969 1204332 num35 256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005 32768) := ⟨ branch (m:=4029562969) (d:=1204332) (c:=num35) (g:=256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005) (w:=8) (l:=0) (by decide +kernel)⟩
def z35_5 : PLift (good 43493113945 1204332 num35 256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005 65536) := ⟨ branch (m:=43493113945) (d:=1204332) (c:=num35) (g:=256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005) (w:=9) (l:=0) (by decide +kernel)⟩
def z35_6 : PLift (good 122420215897 1204332 num35 256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005 131072) := ⟨ branch (m:=122420215897) (d:=1204332) (c:=num35) (g:=256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005) (w:=10) (l:=0) (by decide +kernel)⟩
def z35_7 : PLift (good 280274419801 1204332 num35 256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005 524288) := ⟨ branch (m:=280274419801) (d:=1204332) (c:=num35) (g:=256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005) (w:=10) (l:=2) (by decide +kernel)⟩
set_option maxHeartbeats 6000000 in
theorem range35 : good 1072429 1204332 num35 256642652315024107590680967734946363279479883931925422810256500814577020238474338508787330262991279540769662452397151424375071096288441310910683475161405732048931581537236838353591162606311855330863783454138804766453013259861097162502372300992590133950734867214144836486210873531585084259808482897028320647863880059098682830320577304530030190008009159592608029137352129361182318207102810234775560005 757009 :=
  (extend (extend (extend (extend (extend (extend (overlap (k:=17) z35_0.down z35_1.down (by decide)) z35_2.down) z35_3.down) z35_4.down) z35_5.down) z35_6.down) z35_7.down)
def z37_0 : PLift (good 135623 3612996 num37 1961664984878769445763232889026131992194455959425655514562831451186515941 128) := ⟨ branch (m:=135623) (d:=3612996) (c:=num37) (g:=1961664984878769445763232889026131992194455959425655514562831451186515941) (w:=0) (l:=0) (by decide +kernel)⟩
def z37_1 : PLift (good 379500203 3612996 num37 1961664984878769445763232889026131992194455959425655514562831451186515941 1024) := ⟨ branch (m:=379500203) (d:=3612996) (c:=num37) (g:=1961664984878769445763232889026131992194455959425655514562831451186515941) (w:=3) (l:=0) (by decide +kernel)⟩
def z37_2 : PLift (good 4079208107 3612996 num37 1961664984878769445763232889026131992194455959425655514562831451186515941 8192) := ⟨ branch (m:=4079208107) (d:=3612996) (c:=num37) (g:=1961664984878769445763232889026131992194455959425655514562831451186515941) (w:=6) (l:=0) (by decide +kernel)⟩
def z37_3 : PLift (good 33676871339 3612996 num37 1961664984878769445763232889026131992194455959425655514562831451186515941 32768) := ⟨ branch (m:=33676871339) (d:=3612996) (c:=num37) (g:=1961664984878769445763232889026131992194455959425655514562831451186515941) (w:=8) (l:=0) (by decide +kernel)⟩
def z37_4 : PLift (good 152067524267 3612996 num37 1961664984878769445763232889026131992194455959425655514562831451186515941 65536) := ⟨ branch (m:=152067524267) (d:=3612996) (c:=num37) (g:=1961664984878769445763232889026131992194455959425655514562831451186515941) (w:=9) (l:=0) (by decide +kernel)⟩
def z37_5 : PLift (good 388848830123 3612996 num37 1961664984878769445763232889026131992194455959425655514562831451186515941 131072) := ⟨ branch (m:=388848830123) (d:=3612996) (c:=num37) (g:=1961664984878769445763232889026131992194455959425655514562831451186515941) (w:=10) (l:=0) (by decide +kernel)⟩
set_option maxHeartbeats 6000000 in
theorem range37 : good 135623 3612996 num37 1961664984878769445763232889026131992194455959425655514562831451186515941 238697 :=
  (extend (extend (extend (extend (overlap (k:=105) z37_0.down z37_1.down (by decide)) z37_2.down) z37_3.down) z37_4.down) z37_5.down)
def z41_0 : PLift (good 14687 2007220 num41 63 128) := ⟨ branch (m:=14687) (d:=2007220) (c:=num41) (g:=63) (w:=0) (l:=0) (by decide +kernel)⟩
def z41_1 : PLift (good 50195187 2007220 num41 63 128) := ⟨ branch (m:=50195187) (d:=2007220) (c:=num41) (g:=63) (w:=0) (l:=0) (by decide +kernel)⟩
def z41_2 : PLift (good 307119347 2007220 num41 63 512) := ⟨ branch (m:=307119347) (d:=2007220) (c:=num41) (g:=63) (w:=2) (l:=0) (by decide +kernel)⟩
def z41_3 : PLift (good 1334815987 2007220 num41 63 2048) := ⟨ branch (m:=1334815987) (d:=2007220) (c:=num41) (g:=63) (w:=4) (l:=0) (by decide +kernel)⟩
def z41_4 : PLift (good 5445602547 2007220 num41 63 8192) := ⟨ branch (m:=5445602547) (d:=2007220) (c:=num41) (g:=63) (w:=6) (l:=0) (by decide +kernel)⟩
def z41_5 : PLift (good 21888748787 2007220 num41 63 16384) := ⟨ branch (m:=21888748787) (d:=2007220) (c:=num41) (g:=63) (w:=7) (l:=0) (by decide +kernel)⟩
def z41_6 : PLift (good 54775041267 2007220 num41 63 32768) := ⟨ branch (m:=54775041267) (d:=2007220) (c:=num41) (g:=63) (w:=8) (l:=0) (by decide +kernel)⟩
def z41_7 : PLift (good 120547626227 2007220 num41 63 65536) := ⟨ branch (m:=120547626227) (d:=2007220) (c:=num41) (g:=63) (w:=9) (l:=0) (by decide +kernel)⟩
def z41_8 : PLift (good 252092796147 2007220 num41 63 262144) := ⟨ branch (m:=252092796147) (d:=2007220) (c:=num41) (g:=63) (w:=10) (l:=1) (by decide +kernel)⟩
set_option maxHeartbeats 6000000 in
theorem range41 : good 14687 2007220 num41 63 387737 :=
  (extend (extend (extend (extend (extend (extend (extend (overlap (k:=25) z41_0.down z41_1.down (by decide)) z41_2.down) z41_3.down) z41_4.down) z41_5.down) z41_6.down) z41_7.down) z41_8.down)
def z43_0 : PLift (good 704861 1405054 num43 510415223974521816987158565615 128) := ⟨ branch (m:=704861) (d:=1405054) (c:=num43) (g:=510415223974521816987158565615) (w:=0) (l:=0) (by decide +kernel)⟩
def z43_1 : PLift (good 25995833 1405054 num43 510415223974521816987158565615 256) := ⟨ branch (m:=25995833) (d:=1405054) (c:=num43) (g:=510415223974521816987158565615) (w:=1) (l:=0) (by decide +kernel)⟩
def z43_2 : PLift (good 385689657 1405054 num43 510415223974521816987158565615 512) := ⟨ branch (m:=385689657) (d:=1405054) (c:=num43) (g:=510415223974521816987158565615) (w:=2) (l:=0) (by decide +kernel)⟩
def z43_3 : PLift (good 1105077305 1405054 num43 510415223974521816987158565615 1024) := ⟨ branch (m:=1105077305) (d:=1405054) (c:=num43) (g:=510415223974521816987158565615) (w:=3) (l:=0) (by decide +kernel)⟩
def z43_4 : PLift (good 2543852601 1405054 num43 510415223974521816987158565615 2048) := ⟨ branch (m:=2543852601) (d:=1405054) (c:=num43) (g:=510415223974521816987158565615) (w:=4) (l:=0) (by decide +kernel)⟩
def z43_5 : PLift (good 5421403193 1405054 num43 510415223974521816987158565615 524288) := ⟨ branch (m:=5421403193) (d:=1405054) (c:=num43) (g:=510415223974521816987158565615) (w:=10) (l:=2) (by decide +kernel)⟩
set_option maxHeartbeats 6000000 in
theorem range43 : good 704861 1405054 num43 510415223974521816987158565615 528146 :=
  (extend (extend (extend (extend (overlap (k:=18) z43_0.down z43_1.down (by decide)) z43_2.down) z43_3.down) z43_4.down) z43_5.down)
def z47_0 : PLift (good 2502619 4616606 num47 13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075 128) := ⟨ branch (m:=2502619) (d:=4616606) (c:=num47) (g:=13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075) (w:=0) (l:=0) (by decide +kernel)⟩
def z47_1 : PLift (good 538028915 4616606 num47 13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075 512) := ⟨ branch (m:=538028915) (d:=4616606) (c:=num47) (g:=13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075) (w:=2) (l:=0) (by decide +kernel)⟩
def z47_2 : PLift (good 2901731187 4616606 num47 13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075 1024) := ⟨ branch (m:=2901731187) (d:=4616606) (c:=num47) (g:=13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075) (w:=3) (l:=0) (by decide +kernel)⟩
def z47_3 : PLift (good 7629135731 4616606 num47 13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075 2048) := ⟨ branch (m:=7629135731) (d:=4616606) (c:=num47) (g:=13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075) (w:=4) (l:=0) (by decide +kernel)⟩
def z47_4 : PLift (good 17083944819 4616606 num47 13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075 4096) := ⟨ branch (m:=17083944819) (d:=4616606) (c:=num47) (g:=13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075) (w:=5) (l:=0) (by decide +kernel)⟩
def z47_5 : PLift (good 35993562995 4616606 num47 13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075 8192) := ⟨ branch (m:=35993562995) (d:=4616606) (c:=num47) (g:=13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075) (w:=6) (l:=0) (by decide +kernel)⟩
def z47_6 : PLift (good 73812799347 4616606 num47 13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075 131072) := ⟨ branch (m:=73812799347) (d:=4616606) (c:=num47) (g:=13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075) (w:=10) (l:=0) (by decide +kernel)⟩
set_option maxHeartbeats 6000000 in
theorem range47 : good 2502619 4616606 num47 13259496860554131092980405475540671870276911511476057445796123034684026762579439262294822808505107644188844999310066874543507893057949232042412883625503751383411519075 147060 :=
  (extend (extend (extend (extend (extend (overlap (k:=116) z47_0.down z47_1.down (by decide)) z47_2.down) z47_3.down) z47_4.down) z47_5.down) z47_6.down)
def z51_0 : PLift (good 444737 802888 num51 255 128) := ⟨ branch (m:=444737) (d:=802888) (c:=num51) (g:=255) (w:=0) (l:=0) (by decide +kernel)⟩
def z51_1 : PLift (good 37377585 802888 num51 255 430080) := ⟨ wheelBranch (m:=37377585) (d:=802888) (c:=num51) (g:=255) (w:=11) (n:=12) (by decide) (by decide) (by decide +kernel)⟩
def z51_2 : PLift (good 345343448625 802888 num51 255 215040) := ⟨ wheelBranch (m:=345343448625) (d:=802888) (c:=num51) (g:=255) (w:=11) (n:=11) (by decide) (by decide) (by decide +kernel)⟩
def z51_3 : PLift (good 517996484145 802888 num51 255 107520) := ⟨ wheelBranch (m:=517996484145) (d:=802888) (c:=num51) (g:=255) (w:=11) (n:=10) (by decide) (by decide) (by decide +kernel)⟩
def z51_4 : PLift (good 604323001905 802888 num51 255 13440) := ⟨ wheelBranch (m:=604323001905) (d:=802888) (c:=num51) (g:=255) (w:=11) (n:=7) (by decide) (by decide) (by decide +kernel)⟩
def z51_5 : PLift (good 615113816625 802888 num51 255 6720) := ⟨ wheelBranch (m:=615113816625) (d:=802888) (c:=num51) (g:=255) (w:=11) (n:=6) (by decide) (by decide) (by decide +kernel)⟩
def z51_6 : PLift (good 620509223985 802888 num51 255 3360) := ⟨ wheelBranch (m:=620509223985) (d:=802888) (c:=num51) (g:=255) (w:=11) (n:=5) (by decide) (by decide) (by decide +kernel)⟩
def z51_7 : PLift (good 623206927665 802888 num51 255 1680) := ⟨ wheelBranch (m:=623206927665) (d:=802888) (c:=num51) (g:=255) (w:=11) (n:=4) (by decide) (by decide) (by decide +kernel)⟩
def z51_8 : PLift (good 624555779505 802888 num51 255 840) := ⟨ wheelBranch (m:=624555779505) (d:=802888) (c:=num51) (g:=255) (w:=11) (n:=3) (by decide) (by decide) (by decide +kernel)⟩
def z51_9 : PLift (good 625230205425 802888 num51 255 420) := ⟨ wheelBranch (m:=625230205425) (d:=802888) (c:=num51) (g:=255) (w:=11) (n:=2) (by decide) (by decide) (by decide +kernel)⟩
def z51_10 : PLift (good 625567418385 802888 num51 255 105) := ⟨ wheelBranch (m:=625567418385) (d:=802888) (c:=num51) (g:=255) (w:=11) (n:=0) (by decide) (by decide) (by decide +kernel)⟩
def z51_11 : PLift (good 625567418385 802888 num51 255 128) := ⟨ branch (m:=625567418385) (d:=802888) (c:=num51) (g:=255) (w:=0) (l:=0) (by decide +kernel)⟩
set_option maxHeartbeats 8000000 in
theorem range51 : good 444737 802888 num51 255 779274 :=
  (overlap (k:=779146) (overlap (k:=46) z51_0.down (extend z51_1.down (extend z51_2.down (extend z51_3.down (extend z51_4.down (extend z51_5.down (extend z51_6.down (extend z51_7.down (extend z51_8.down (extend z51_9.down z51_10.down))))))))) (by decide)) z51_11.down (by decide))

def f53_0 : PLift (chunk 41538497388909 55518961324268 10=true) := ⟨ by decide +kernel⟩
def f53_16384 : PLift (chunk 909664200834195821 55518961324268 10=true) := ⟨ by decide +kernel⟩
def f53_32768 : PLift (chunk 1819286863171002733 55518961324268 10=true) := ⟨ by decide +kernel⟩
def f53_49152 : PLift (chunk 2728909525507809645 55518961324268 10=true) := ⟨ by decide +kernel⟩
def f53_65536 : PLift (chunk 3638532187844616557 55518961324268 10=true) := ⟨ by decide +kernel⟩
def f53_81920 : PLift (chunk 4548154850181423469 55518961324268 10=true) := ⟨ by decide +kernel⟩
def f53_98304 : PLift (chunk 5457777512518230381 55518961324268 0=true) := ⟨ by decide +kernel⟩
def f53_98308 : PLift (chunk 5457999588363527453 55518961324268 1=true) := ⟨ by decide +kernel⟩
def f53_98340 : PLift (chunk 5459776195125904029 55518961324268 3=true) := ⟨ by decide +kernel⟩
def f53_98468 : PLift (chunk 5466882622175410333 55518961324268 5=true) := ⟨ by decide +kernel⟩
def f53_98980 : PLift (chunk 5495308330373435549 55518961324268 10=true) := ⟨ by decide +kernel⟩
def sm53 : PLift (Small 53 1) := ⟨ wide 53 52 5218772 3904611 115364 (by decide +kernel)
  (link (link (cert f53_0.down) (link (cert f53_16384.down) (cert f53_32768.down))) (link (link (cert f53_49152.down) (cert f53_65536.down)) (link (cert f53_81920.down) (link (link (link (overlapCover (k:=4) (cert f53_98304.down) (cert f53_98308.down) (by decide)) (cert f53_98340.down)) (cert f53_98468.down)) (cert f53_98980.down)))))⟩
def f59_0 : PLift (chunk 39806047942651 68935372152266 10=true) := ⟨ by decide +kernel⟩
def f59_16384 : PLift (chunk 1129476943390668795 68935372152266 10=true) := ⟨ by decide +kernel⟩
def f59_32768 : PLift (chunk 2258914080733394939 68935372152266 10=true) := ⟨ by decide +kernel⟩
def f59_49152 : PLift (chunk 3388351218076121083 68935372152266 10=true) := ⟨ by decide +kernel⟩
def f59_65536 : PLift (chunk 4517788355418847227 68935372152266 0=true) := ⟨ by decide +kernel⟩
def f59_65552 : PLift (chunk 4518891321373283483 68935372152266 1=true) := ⟨ by decide +kernel⟩
def f59_65584 : PLift (chunk 4521097253282155995 68935372152266 2=true) := ⟨ by decide +kernel⟩
def f59_65648 : PLift (chunk 4525509117099901019 68935372152266 3=true) := ⟨ by decide +kernel⟩
def f59_65776 : PLift (chunk 4534332844735391067 68935372152266 5=true) := ⟨ by decide +kernel⟩
def f59_66288 : PLift (chunk 4569627755277351259 68935372152266 7=true) := ⟨ by decide +kernel⟩
def f59_68336 : PLift (chunk 4710807397445192027 68935372152266 9=true) := ⟨ by decide +kernel⟩
def f59_76528 : PLift (chunk 5275525966116555099 68935372152266 10=true) := ⟨ by decide +kernel⟩
def sm59 : PLift (Small 59 1) := ⟨ wide 59 58 5820938 3361243 92912 (by decide +kernel)
  (link (link (cert f59_0.down) (cert f59_16384.down)) (link (cert f59_32768.down) (link (cert f59_49152.down) (link (link (link (link (link (link (link (cert f59_65536.down) (cert f59_65552.down)) (cert f59_65584.down)) (cert f59_65648.down)) (cert f59_65776.down)) (cert f59_66288.down)) (cert f59_68336.down)) (cert f59_76528.down)))))⟩
def f61_0 : PLift (chunk 8984563608061 73729825270980 10=true) := ⟨ by decide +kernel⟩
def f61_16384 : PLift (chunk 1207998441803344381 73729825270980 10=true) := ⟨ by decide +kernel⟩
def f61_32768 : PLift (chunk 2415987899043080701 73729825270980 10=true) := ⟨ by decide +kernel⟩
def f61_49152 : PLift (chunk 3623977356282817021 73729825270980 10=true) := ⟨ by decide +kernel⟩
def f61_65536 : PLift (chunk 4831966813522553341 73729825270980 0=true) := ⟨ by decide +kernel⟩
def f61_65542 : PLift (chunk 4832409192474179221 73729825270980 0=true) := ⟨ by decide +kernel⟩
def f61_65558 : PLift (chunk 4833588869678514901 73729825270980 2=true) := ⟨ by decide +kernel⟩
def f61_65622 : PLift (chunk 4838307578495857621 73729825270980 4=true) := ⟨ by decide +kernel⟩
def f61_65878 : PLift (chunk 4857182413765228501 73729825270980 5=true) := ⟨ by decide +kernel⟩
def f61_66390 : PLift (chunk 4894932084303970261 73729825270980 8=true) := ⟨ by decide +kernel⟩
def f61_70486 : PLift (chunk 5196929448613904341 73729825270980 10=true) := ⟨ by decide +kernel⟩
def sm61 : PLift (Small 61 1) := ⟨ wide 61 60 6021660 733787 86870 (by decide +kernel)
  (link (link (cert f61_0.down) (cert f61_16384.down)) (link (cert f61_32768.down) (link (cert f61_49152.down) (link (link (link (link (link (overlapCover (k:=6) (cert f61_65536.down) (cert f61_65542.down) (by decide)) (cert f61_65558.down)) (cert f61_65622.down)) (cert f61_65878.down)) (cert f61_66390.down)) (cert f61_70486.down)))))⟩
def f65_0 : PLift (chunk 3908083835305 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_16384 : PLift (chunk 257444284216893865 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_32768 : PLift (chunk 514884660349952425 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_49152 : PLift (chunk 772325036483010985 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_65536 : PLift (chunk 1029765412616069545 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_81920 : PLift (chunk 1287205788749128105 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_98304 : PLift (chunk 1544646164882186665 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_114688 : PLift (chunk 1802086541015245225 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_131072 : PLift (chunk 2059526917148303785 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_147456 : PLift (chunk 2316967293281362345 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_163840 : PLift (chunk 2574407669414420905 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_180224 : PLift (chunk 2831848045547479465 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_196608 : PLift (chunk 3089288421680538025 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_212992 : PLift (chunk 3346728797813596585 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_229376 : PLift (chunk 3604169173946655145 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_245760 : PLift (chunk 3861609550079713705 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_262144 : PLift (chunk 4119049926212772265 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_278528 : PLift (chunk 4376490302345830825 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_294912 : PLift (chunk 4633930678478889385 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_311296 : PLift (chunk 4891371054611947945 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_327680 : PLift (chunk 5148811430745006505 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_344064 : PLift (chunk 5406251806878065065 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_360448 : PLift (chunk 5663692183011123625 15712913582340 10=true) := ⟨ by decide +kernel⟩
def f65_376832 : PLift (chunk 5921132559144182185 15712913582340 0=true) := ⟨ by decide +kernel⟩
def f65_376837 : PLift (chunk 5921211123712093885 15712913582340 2=true) := ⟨ by decide +kernel⟩
def f65_376901 : PLift (chunk 5922216750181363645 15712913582340 7=true) := ⟨ by decide +kernel⟩
def f65_378949 : PLift (chunk 5954396797197995965 15712913582340 8=true) := ⟨ by decide +kernel⟩
def f65_383045 : PLift (chunk 6018756891231260605 15712913582340 9=true) := ⟨ by decide +kernel⟩
def f65_391237 : PLift (chunk 6147477079297789885 15712913582340 10=true) := ⟨ by decide +kernel⟩
def sm65 : PLift (Small 65 1) := ⟨ wide 65 12 1204332 299539 407621 (by decide +kernel)
  (link (link (link (link (cert f65_0.down) (link (cert f65_16384.down) (cert f65_32768.down))) (link (cert f65_49152.down) (link (cert f65_65536.down) (cert f65_81920.down)))) (link (link (cert f65_98304.down) (link (cert f65_114688.down) (cert f65_131072.down))) (link (cert f65_147456.down) (link (cert f65_163840.down) (cert f65_180224.down))))) (link (link (link (cert f65_196608.down) (link (cert f65_212992.down) (cert f65_229376.down))) (link (cert f65_245760.down) (link (cert f65_262144.down) (cert f65_278528.down)))) (link (link (cert f65_294912.down) (link (cert f65_311296.down) (cert f65_327680.down))) (link (cert f65_344064.down) (link (cert f65_360448.down) (link (link (link (link (overlapCover (k:=5) (cert f65_376832.down) (cert f65_376837.down) (by decide)) (cert f65_376901.down)) (cert f65_378949.down)) (cert f65_383045.down)) (cert f65_391237.down)))))))⟩
def f67_0 : PLift (chunk 47783373299839 89080133155266 10=true) := ⟨ by decide +kernel⟩
def f67_16384 : PLift (chunk 1459536684989177983 89080133155266 10=true) := ⟨ by decide +kernel⟩
def f67_32768 : PLift (chunk 2919025586605056127 89080133155266 10=true) := ⟨ by decide +kernel⟩
def f67_49152 : PLift (chunk 4378514488220934271 89080133155266 0=true) := ⟨ by decide +kernel⟩
def f67_49164 : PLift (chunk 4379583449818797463 89080133155266 0=true) := ⟨ by decide +kernel⟩
def f67_49180 : PLift (chunk 4381008731949281719 89080133155266 2=true) := ⟨ by decide +kernel⟩
def f67_49244 : PLift (chunk 4386709860471218743 89080133155266 3=true) := ⟨ by decide +kernel⟩
def f67_49372 : PLift (chunk 4398112117515092791 89080133155266 7=true) := ⟨ by decide +kernel⟩
def f67_51420 : PLift (chunk 4580548230217077559 89080133155266 8=true) := ⟨ by decide +kernel⟩
def f67_55516 : PLift (chunk 4945420455621047095 89080133155266 10=true) := ⟨ by decide +kernel⟩
def sm67 : PLift (Small 67 1) := ⟨ wide 67 66 6623826 3553079 71900 (by decide +kernel)
  (link (link (cert f67_0.down) (cert f67_16384.down)) (link (cert f67_32768.down) (link (link (link (link (link (overlapCover (k:=12) (cert f67_49152.down) (cert f67_49164.down) (by decide)) (cert f67_49180.down)) (cert f67_49244.down)) (cert f67_49372.down)) (cert f67_51420.down)) (cert f67_55516.down))))⟩
def f69_0 : PLift (chunk 19419549807615 30579747202554 10=true) := ⟨ by decide +kernel⟩
def f69_16384 : PLift (chunk 501037997716452351 30579747202554 10=true) := ⟨ by decide +kernel⟩
def f69_32768 : PLift (chunk 1002056575883097087 30579747202554 10=true) := ⟨ by decide +kernel⟩
def f69_49152 : PLift (chunk 1503075154049741823 30579747202554 10=true) := ⟨ by decide +kernel⟩
def f69_65536 : PLift (chunk 2004093732216386559 30579747202554 10=true) := ⟨ by decide +kernel⟩
def f69_81920 : PLift (chunk 2505112310383031295 30579747202554 10=true) := ⟨ by decide +kernel⟩
def f69_98304 : PLift (chunk 3006130888549676031 30579747202554 10=true) := ⟨ by decide +kernel⟩
def f69_114688 : PLift (chunk 3507149466716320767 30579747202554 10=true) := ⟨ by decide +kernel⟩
def f69_131072 : PLift (chunk 4008168044882965503 30579747202554 10=true) := ⟨ by decide +kernel⟩
def f69_147456 : PLift (chunk 4509186623049610239 30579747202554 10=true) := ⟨ by decide +kernel⟩
def f69_163840 : PLift (chunk 5010205201216254975 30579747202554 10=true) := ⟨ by decide +kernel⟩
def f69_180224 : PLift (chunk 5511223779382899711 30579747202554 0=true) := ⟨ by decide +kernel⟩
def f69_180233 : PLift (chunk 5511498997107722697 30579747202554 1=true) := ⟨ by decide +kernel⟩
def f69_180265 : PLift (chunk 5512477549018204425 30579747202554 5=true) := ⟨ by decide +kernel⟩
def f69_180777 : PLift (chunk 5528134379585912073 30579747202554 8=true) := ⟨ by decide +kernel⟩
def f69_184873 : PLift (chunk 5653389024127573257 30579747202554 9=true) := ⟨ by decide +kernel⟩
def f69_193065 : PLift (chunk 5903898313210895625 30579747202554 10=true) := ⟨ by decide +kernel⟩
def sm69 : PLift (Small 69 1) := ⟨ wide 69 22 2207942 1402145 209449 (by decide +kernel)
  (link (link (link (cert f69_0.down) (link (cert f69_16384.down) (cert f69_32768.down))) (link (cert f69_49152.down) (link (cert f69_65536.down) (cert f69_81920.down)))) (link (link (cert f69_98304.down) (link (cert f69_114688.down) (cert f69_131072.down))) (link (cert f69_147456.down) (link (cert f69_163840.down) (link (link (link (link (overlapCover (k:=9) (cert f69_180224.down) (cert f69_180233.down) (by decide)) (cert f69_180265.down)) (cert f69_180777.down)) (cert f69_184873.down)) (cert f69_193065.down))))))⟩
def f71_0 : PLift (chunk 12006277758511 100119462184910 10=true) := ⟨ by decide +kernel⟩
def f71_16384 : PLift (chunk 1640369274715323951 100119462184910 10=true) := ⟨ by decide +kernel⟩
def f71_32768 : PLift (chunk 3280726543152889391 100119462184910 0=true) := ⟨ by decide +kernel⟩
def f71_32773 : PLift (chunk 3281227140463813941 100119462184910 1=true) := ⟨ by decide +kernel⟩
def f71_32805 : PLift (chunk 3284430963253731061 100119462184910 2=true) := ⟨ by decide +kernel⟩
def f71_32869 : PLift (chunk 3290838608833565301 100119462184910 3=true) := ⟨ by decide +kernel⟩
def f71_32997 : PLift (chunk 3303653899993233781 100119462184910 4=true) := ⟨ by decide +kernel⟩
def f71_33253 : PLift (chunk 3329284482312570741 100119462184910 7=true) := ⟨ by decide +kernel⟩
def f71_35301 : PLift (chunk 3534329140867266421 100119462184910 8=true) := ⟨ by decide +kernel⟩
def f71_39397 : PLift (chunk 3944418457976657781 100119462184910 9=true) := ⟨ by decide +kernel⟩
def f71_47589 : PLift (chunk 4764597092195440501 100119462184910 10=true) := ⟨ by decide +kernel⟩
def sm71 : PLift (Small 71 1) := ⟨ wide 71 35 7025270 842467 63973 (by decide +kernel)
  (link (cert f71_0.down) (link (cert f71_16384.down) (link (link (link (link (link (link (link (overlapCover (k:=5) (cert f71_32768.down) (cert f71_32773.down) (by decide)) (cert f71_32805.down)) (cert f71_32869.down)) (cert f71_32997.down)) (cert f71_33253.down)) (cert f71_35301.down)) (cert f71_39397.down)) (cert f71_47589.down))))⟩
def f73_0 : PLift (chunk 5358506627521 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_16384 : PLift (chunk 433693376761549249 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_32768 : PLift (chunk 867381395016470977 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_49152 : PLift (chunk 1301069413271392705 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_65536 : PLift (chunk 1734757431526314433 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_81920 : PLift (chunk 2168445449781236161 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_98304 : PLift (chunk 2602133468036157889 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_114688 : PLift (chunk 3035821486291079617 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_131072 : PLift (chunk 3469509504546001345 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_147456 : PLift (chunk 3903197522800923073 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_163840 : PLift (chunk 4336885541055844801 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_180224 : PLift (chunk 4770573559310766529 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_196608 : PLift (chunk 5204261577565688257 26470215957942 10=true) := ⟨ by decide +kernel⟩
def f73_212992 : PLift (chunk 5637949595820609985 26470215957942 0=true) := ⟨ by decide +kernel⟩
def f73_213007 : PLift (chunk 5638346649059979115 26470215957942 1=true) := ⟨ by decide +kernel⟩
def f73_213039 : PLift (chunk 5639193695970633259 26470215957942 4=true) := ⟨ by decide +kernel⟩
def f73_213295 : PLift (chunk 5645970071255866411 26470215957942 8=true) := ⟨ by decide +kernel⟩
def f73_217391 : PLift (chunk 5754392075819596843 26470215957942 9=true) := ⟨ by decide +kernel⟩
def f73_225583 : PLift (chunk 5971236084947057707 26470215957942 10=true) := ⟨ by decide +kernel⟩
def sm73 : PLift (Small 73 1) := ⟨ wide 73 9 1806498 365699 241967 (by decide +kernel)
  (link (link (link (cert f73_0.down) (link (cert f73_16384.down) (cert f73_32768.down))) (link (link (cert f73_49152.down) (cert f73_65536.down)) (link (cert f73_81920.down) (cert f73_98304.down)))) (link (link (cert f73_114688.down) (link (cert f73_131072.down) (cert f73_147456.down))) (link (link (cert f73_163840.down) (cert f73_180224.down)) (link (cert f73_196608.down) (link (link (link (link (overlapCover (k:=15) (cert f73_212992.down) (cert f73_213007.down) (by decide)) (cert f73_213039.down)) (cert f73_213295.down)) (cert f73_217391.down)) (cert f73_225583.down))))))⟩
def f77_0 : PLift (chunk 33762619641751 46534397916930 10=true) := ⟨ by decide +kernel⟩
def f77_16384 : PLift (chunk 762453338090622871 46534397916930 10=true) := ⟨ by decide +kernel⟩
def f77_32768 : PLift (chunk 1524872913561603991 46534397916930 10=true) := ⟨ by decide +kernel⟩
def f77_49152 : PLift (chunk 2287292489032585111 46534397916930 10=true) := ⟨ by decide +kernel⟩
def f77_65536 : PLift (chunk 3049712064503566231 46534397916930 10=true) := ⟨ by decide +kernel⟩
def f77_81920 : PLift (chunk 3812131639974547351 46534397916930 10=true) := ⟨ by decide +kernel⟩
def f77_98304 : PLift (chunk 4574551215445528471 46534397916930 10=true) := ⟨ by decide +kernel⟩
def f77_114688 : PLift (chunk 5336970790916509591 46534397916930 0=true) := ⟨ by decide +kernel⟩
def f77_114694 : PLift (chunk 5337249997304011171 46534397916930 1=true) := ⟨ by decide +kernel⟩
def f77_114726 : PLift (chunk 5338739098037352931 46534397916930 3=true) := ⟨ by decide +kernel⟩
def f77_114854 : PLift (chunk 5344695500970719971 46534397916930 4=true) := ⟨ by decide +kernel⟩
def f77_115110 : PLift (chunk 5356608306837454051 46534397916930 7=true) := ⟨ by decide +kernel⟩
def f77_117158 : PLift (chunk 5451910753771326691 46534397916930 8=true) := ⟨ by decide +kernel⟩
def f77_121254 : PLift (chunk 5642515647639071971 46534397916930 10=true) := ⟨ by decide +kernel⟩
def sm77 : PLift (Small 77 1) := ⟨ wide 77 30 3010830 2184481 137638 (by decide +kernel)
  (link (link (link (cert f77_0.down) (cert f77_16384.down)) (link (cert f77_32768.down) (cert f77_49152.down))) (link (link (cert f77_65536.down) (cert f77_81920.down)) (link (cert f77_98304.down) (link (link (link (link (link (overlapCover (k:=6) (cert f77_114688.down) (cert f77_114694.down) (by decide)) (cert f77_114726.down)) (cert f77_114854.down)) (cert f77_115110.down)) (cert f77_117158.down)) (cert f77_121254.down)))))⟩
def f79_0 : PLift (chunk 92867348424553 124132017300486 10=true) := ⟨ by decide +kernel⟩
def f79_16384 : PLift (chunk 2033871838799587177 124132017300486 10=true) := ⟨ by decide +kernel⟩
def f79_32768 : PLift (chunk 4067650810250749801 124132017300486 0=true) := ⟨ by decide +kernel⟩
def f79_32781 : PLift (chunk 4069264526475656119 124132017300486 3=true) := ⟨ by decide +kernel⟩
def f79_32909 : PLift (chunk 4085153424690118327 124132017300486 4=true) := ⟨ by decide +kernel⟩
def f79_33165 : PLift (chunk 4116931221119042743 124132017300486 7=true) := ⟨ by decide +kernel⟩
def f79_35213 : PLift (chunk 4371153592550438071 124132017300486 10=true) := ⟨ by decide +kernel⟩
def sm79 : PLift (Small 79 1) := ⟨ wide 79 39 7828158 5856509 51597 (by decide +kernel)
  (link (cert f79_0.down) (link (cert f79_16384.down) (link (link (link (overlapCover (k:=13) (cert f79_32768.down) (cert f79_32781.down) (by decide)) (cert f79_32909.down)) (cert f79_33165.down)) (cert f79_35213.down))))⟩
def f83_0 : PLift (chunk 73447798817661 137105243386418 10=true) := ⟨ by decide +kernel⟩
def f83_16384 : PLift (chunk 2246405755441890173 137105243386418 0=true) := ⟨ by decide +kernel⟩
def f83_16395 : PLift (chunk 2247913913119140771 137105243386418 0=true) := ⟨ by decide +kernel⟩
def f83_16411 : PLift (chunk 2250107597013323459 137105243386418 1=true) := ⟨ by decide +kernel⟩
def f83_16443 : PLift (chunk 2254494964801688835 137105243386418 2=true) := ⟨ by decide +kernel⟩
def f83_16507 : PLift (chunk 2263269700378419587 137105243386418 5=true) := ⟨ by decide +kernel⟩
def f83_17019 : PLift (chunk 2333467584992265603 137105243386418 6=true) := ⟨ by decide +kernel⟩
def f83_18043 : PLift (chunk 2473863354219957635 137105243386418 8=true) := ⟨ by decide +kernel⟩
def f83_22139 : PLift (chunk 3035446431130725763 137105243386418 9=true) := ⟨ by decide +kernel⟩
def f83_30331 : PLift (chunk 4158612584952262019 137105243386418 10=true) := ⟨ by decide +kernel⟩
def sm83 : PLift (Small 83 1) := ⟨ wide 83 82 8229602 4408629 46715 (by decide +kernel)
  (link (cert f83_0.down) (link (link (link (link (link (link (link (overlapCover (k:=11) (cert f83_16384.down) (cert f83_16395.down) (by decide)) (cert f83_16411.down)) (cert f83_16443.down)) (cert f83_16507.down)) (cert f83_17019.down)) (cert f83_18043.down)) (cert f83_22139.down)) (cert f83_30331.down)))⟩
def f85_0 : PLift (chunk 12771778676625 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_16384 : PLift (chunk 224447971484419985 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_32768 : PLift (chunk 448883171190163345 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_49152 : PLift (chunk 673318370895906705 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_65536 : PLift (chunk 897753570601650065 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_81920 : PLift (chunk 1122188770307393425 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_98304 : PLift (chunk 1346623970013136785 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_114688 : PLift (chunk 1571059169718880145 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_131072 : PLift (chunk 1795494369424623505 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_147456 : PLift (chunk 2019929569130366865 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_163840 : PLift (chunk 2244364768836110225 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_180224 : PLift (chunk 2468799968541853585 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_196608 : PLift (chunk 2693235168247596945 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_212992 : PLift (chunk 2917670367953340305 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_229376 : PLift (chunk 3142105567659083665 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_245760 : PLift (chunk 3366540767364827025 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_262144 : PLift (chunk 3590975967070570385 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_278528 : PLift (chunk 3815411166776313745 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_294912 : PLift (chunk 4039846366482057105 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_311296 : PLift (chunk 4264281566187800465 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_327680 : PLift (chunk 4488716765893543825 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_344064 : PLift (chunk 4713151965599287185 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_360448 : PLift (chunk 4937587165305030545 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_376832 : PLift (chunk 5162022365010773905 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_393216 : PLift (chunk 5386457564716517265 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_409600 : PLift (chunk 5610892764422260625 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_425984 : PLift (chunk 5835327964128003985 13698437482040 10=true) := ⟨ by decide +kernel⟩
def f85_442368 : PLift (chunk 6059763163833747345 13698437482040 0=true) := ⟨ by decide +kernel⟩
def f85_442380 : PLift (chunk 6059927545083531825 13698437482040 1=true) := ⟨ by decide +kernel⟩
def f85_442412 : PLift (chunk 6060365895082957105 13698437482040 2=true) := ⟨ by decide +kernel⟩
def f85_442476 : PLift (chunk 6061242595081807665 13698437482040 5=true) := ⟨ by decide +kernel⟩
def f85_442988 : PLift (chunk 6068256195072612145 13698437482040 9=true) := ⟨ by decide +kernel⟩
def f85_451180 : PLift (chunk 6180473794925483825 13698437482040 10=true) := ⟨ by decide +kernel⟩
def sm85 : PLift (Small 85 1) := ⟨ wide 85 8 802888 748575 467564 (by decide +kernel)
  (link (link (link (link (cert f85_0.down) (link (cert f85_16384.down) (cert f85_32768.down))) (link (link (cert f85_49152.down) (cert f85_65536.down)) (link (cert f85_81920.down) (cert f85_98304.down)))) (link (link (cert f85_114688.down) (link (cert f85_131072.down) (cert f85_147456.down))) (link (link (cert f85_163840.down) (cert f85_180224.down)) (link (cert f85_196608.down) (cert f85_212992.down))))) (link (link (link (cert f85_229376.down) (link (cert f85_245760.down) (cert f85_262144.down))) (link (link (cert f85_278528.down) (cert f85_294912.down)) (link (cert f85_311296.down) (cert f85_327680.down)))) (link (link (cert f85_344064.down) (link (cert f85_360448.down) (cert f85_376832.down))) (link (link (cert f85_393216.down) (cert f85_409600.down)) (link (cert f85_425984.down) (link (link (link (link (overlapCover (k:=12) (cert f85_442368.down) (cert f85_442380.down) (by decide)) (cert f85_442412.down)) (cert f85_442476.down)) (cert f85_442988.down)) (cert f85_451180.down)))))))⟩
def f87_0 : PLift (chunk 39362863200585 49072637803308 10=true) := ⟨ by decide +kernel⟩
def f87_16384 : PLift (chunk 804045460632598857 49072637803308 10=true) := ⟨ by decide +kernel⟩
def f87_32768 : PLift (chunk 1608051558401997129 49072637803308 10=true) := ⟨ by decide +kernel⟩
def f87_49152 : PLift (chunk 2412057656171395401 49072637803308 10=true) := ⟨ by decide +kernel⟩
def f87_65536 : PLift (chunk 3216063753940793673 49072637803308 10=true) := ⟨ by decide +kernel⟩
def f87_81920 : PLift (chunk 4020069851710191945 49072637803308 10=true) := ⟨ by decide +kernel⟩
def f87_98304 : PLift (chunk 4824075949479590217 49072637803308 0=true) := ⟨ by decide +kernel⟩
def f87_98311 : PLift (chunk 4824419457944213373 49072637803308 0=true) := ⟨ by decide +kernel⟩
def f87_98327 : PLift (chunk 4825204620149066301 49072637803308 2=true) := ⟨ by decide +kernel⟩
def f87_98391 : PLift (chunk 4828345268968478013 49072637803308 3=true) := ⟨ by decide +kernel⟩
def f87_98519 : PLift (chunk 4834626566607301437 49072637803308 4=true) := ⟨ by decide +kernel⟩
def f87_98775 : PLift (chunk 4847189161884948285 49072637803308 6=true) := ⟨ by decide +kernel⟩
def f87_99799 : PLift (chunk 4897439542995535677 49072637803308 7=true) := ⟨ by decide +kernel⟩
def f87_101847 : PLift (chunk 4997940305216710461 49072637803308 8=true) := ⟨ by decide +kernel⟩
def f87_105943 : PLift (chunk 5198941829659060029 49072637803308 9=true) := ⟨ by decide +kernel⟩
def f87_114135 : PLift (chunk 5600944878543759165 49072637803308 10=true) := ⟨ by decide +kernel⟩
def sm87 : PLift (Small 87 1) := ⟨ wide 87 28 2810108 2254085 130519 (by decide +kernel)
  (link (link (cert f87_0.down) (link (cert f87_16384.down) (cert f87_32768.down))) (link (link (cert f87_49152.down) (cert f87_65536.down)) (link (cert f87_81920.down) (link (link (link (link (link (link (link (link (overlapCover (k:=7) (cert f87_98304.down) (cert f87_98311.down) (by decide)) (cert f87_98327.down)) (cert f87_98391.down)) (cert f87_98519.down)) (cert f87_98775.down)) (cert f87_99799.down)) (cert f87_101847.down)) (cert f87_105943.down)) (cert f87_114135.down)))))⟩
def f89_0 : PLift (chunk 30942353101331 39443442043874 10=true) := ⟨ by decide +kernel⟩
def f89_16384 : PLift (chunk 646272296799932947 39443442043874 10=true) := ⟨ by decide +kernel⟩
def f89_32768 : PLift (chunk 1292513651246764563 39443442043874 10=true) := ⟨ by decide +kernel⟩
def f89_49152 : PLift (chunk 1938755005693596179 39443442043874 10=true) := ⟨ by decide +kernel⟩
def f89_65536 : PLift (chunk 2584996360140427795 39443442043874 10=true) := ⟨ by decide +kernel⟩
def f89_81920 : PLift (chunk 3231237714587259411 39443442043874 10=true) := ⟨ by decide +kernel⟩
def f89_98304 : PLift (chunk 3877479069034091027 39443442043874 10=true) := ⟨ by decide +kernel⟩
def f89_114688 : PLift (chunk 4523720423480922643 39443442043874 10=true) := ⟨ by decide +kernel⟩
def f89_131072 : PLift (chunk 5169961777927754259 39443442043874 0=true) := ⟨ by decide +kernel⟩
def f89_131086 : PLift (chunk 5170513986116368495 39443442043874 2=true) := ⟨ by decide +kernel⟩
def f89_131150 : PLift (chunk 5173038366407176431 39443442043874 5=true) := ⟨ by decide +kernel⟩
def f89_131662 : PLift (chunk 5193233408733639919 39443442043874 7=true) := ⟨ by decide +kernel⟩
def f89_133710 : PLift (chunk 5274013578039493871 39443442043874 8=true) := ⟨ by decide +kernel⟩
def f89_137806 : PLift (chunk 5435573916651201775 39443442043874 9=true) := ⟨ by decide +kernel⟩
def f89_145998 : PLift (chunk 5758694593874617583 39443442043874 10=true) := ⟨ by decide +kernel⟩
def sm89 : PLift (Small 89 1) := ⟨ wide 89 11 2207942 1732073 162382 (by decide +kernel)
  (link (link (link (cert f89_0.down) (cert f89_16384.down)) (link (cert f89_32768.down) (cert f89_49152.down))) (link (link (cert f89_65536.down) (cert f89_81920.down)) (link (cert f89_98304.down) (link (cert f89_114688.down) (link (link (link (link (link (overlapCover (k:=14) (cert f89_131072.down) (cert f89_131086.down) (by decide)) (cert f89_131150.down)) (cert f89_131662.down)) (cert f89_133710.down)) (cert f89_137806.down)) (cert f89_145998.down))))))⟩
def f91_0 : PLift (chunk 765501118837 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_16384 : PLift (chunk 360417292087400821 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_32768 : PLift (chunk 720833818673682805 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_49152 : PLift (chunk 1081250345259964789 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_65536 : PLift (chunk 1441666871846246773 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_81920 : PLift (chunk 1802083398432528757 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_98304 : PLift (chunk 2162499925018810741 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_114688 : PLift (chunk 2522916451605092725 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_131072 : PLift (chunk 2883332978191374709 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_147456 : PLift (chunk 3243749504777656693 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_163840 : PLift (chunk 3604166031363938677 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_180224 : PLift (chunk 3964582557950220661 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_196608 : PLift (chunk 4324999084536502645 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_212992 : PLift (chunk 4685415611122784629 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_229376 : PLift (chunk 5045832137709066613 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_245760 : PLift (chunk 5406248664295348597 21998079015276 10=true) := ⟨ by decide +kernel⟩
def f91_262144 : PLift (chunk 5766665190881630581 21998079015276 0=true) := ⟨ by decide +kernel⟩
def f91_262150 : PLift (chunk 5766797179355722237 21998079015276 0=true) := ⟨ by decide +kernel⟩
def f91_262166 : PLift (chunk 5767149148619966653 21998079015276 2=true) := ⟨ by decide +kernel⟩
def f91_262230 : PLift (chunk 5768557025676944317 21998079015276 4=true) := ⟨ by decide +kernel⟩
def f91_262486 : PLift (chunk 5774188533904854973 21998079015276 8=true) := ⟨ by decide +kernel⟩
def f91_266582 : PLift (chunk 5864292665551425469 21998079015276 9=true) := ⟨ by decide +kernel⟩
def f91_274774 : PLift (chunk 6044500928844566461 21998079015276 10=true) := ⟨ by decide +kernel⟩
def sm91 : PLift (Small 91 1) := ⟨ wide 91 12 1204332 41909 291158 (by decide +kernel)
  (link (link (link (link (cert f91_0.down) (cert f91_16384.down)) (link (cert f91_32768.down) (cert f91_49152.down))) (link (link (cert f91_65536.down) (cert f91_81920.down)) (link (cert f91_98304.down) (cert f91_114688.down)))) (link (link (link (cert f91_131072.down) (cert f91_147456.down)) (link (cert f91_163840.down) (cert f91_180224.down))) (link (link (cert f91_196608.down) (cert f91_212992.down)) (link (cert f91_229376.down) (link (cert f91_245760.down) (link (link (link (link (link (overlapCover (k:=6) (cert f91_262144.down) (cert f91_262150.down) (by decide)) (cert f91_262166.down)) (cert f91_262230.down)) (cert f91_262486.down)) (cert f91_266582.down)) (cert f91_274774.down)))))))⟩
def f93_0 : PLift (chunk 3344030527221 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_16384 : PLift (chunk 306951484804558581 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_32768 : PLift (chunk 613899625578589941 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_49152 : PLift (chunk 920847766352621301 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_65536 : PLift (chunk 1227795907126652661 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_81920 : PLift (chunk 1534744047900684021 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_98304 : PLift (chunk 1841692188674715381 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_114688 : PLift (chunk 2148640329448746741 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_131072 : PLift (chunk 2455588470222778101 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_147456 : PLift (chunk 2762536610996809461 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_163840 : PLift (chunk 3069484751770840821 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_180224 : PLift (chunk 3376432892544872181 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_196608 : PLift (chunk 3683381033318903541 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_212992 : PLift (chunk 3990329174092934901 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_229376 : PLift (chunk 4297277314866966261 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_245760 : PLift (chunk 4604225455640997621 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_262144 : PLift (chunk 4911173596415028981 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_278528 : PLift (chunk 5218121737189060341 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_294912 : PLift (chunk 5525069877963091701 18734627732790 10=true) := ⟨ by decide +kernel⟩
def f93_311296 : PLift (chunk 5832018018737123061 18734627732790 0=true) := ⟨ by decide +kernel⟩
def f93_311299 : PLift (chunk 5832074222620321431 18734627732790 0=true) := ⟨ by decide +kernel⟩
def f93_311315 : PLift (chunk 5832373976664046071 18734627732790 1=true) := ⟨ by decide +kernel⟩
def f93_311347 : PLift (chunk 5832973484751495351 18734627732790 2=true) := ⟨ by decide +kernel⟩
def f93_311411 : PLift (chunk 5834172500926393911 18734627732790 4=true) := ⟨ by decide +kernel⟩
def f93_311667 : PLift (chunk 5838968565625988151 18734627732790 5=true) := ⟨ by decide +kernel⟩
def f93_312179 : PLift (chunk 5848560695025176631 18734627732790 6=true) := ⟨ by decide +kernel⟩
def f93_313203 : PLift (chunk 5867744953823553591 18734627732790 8=true) := ⟨ by decide +kernel⟩
def f93_317299 : PLift (chunk 5944481989017061431 18734627732790 9=true) := ⟨ by decide +kernel⟩
def f93_325491 : PLift (chunk 6097956059404077111 18734627732790 10=true) := ⟨ by decide +kernel⟩
def sm93 : PLift (Small 93 1) := ⟨ wide 93 10 1003610 179139 341875 (by decide +kernel)
  (link (link (link (link (cert f93_0.down) (cert f93_16384.down)) (link (cert f93_32768.down) (link (cert f93_49152.down) (cert f93_65536.down)))) (link (link (cert f93_81920.down) (cert f93_98304.down)) (link (cert f93_114688.down) (link (cert f93_131072.down) (cert f93_147456.down))))) (link (link (link (cert f93_163840.down) (cert f93_180224.down)) (link (cert f93_196608.down) (link (cert f93_212992.down) (cert f93_229376.down)))) (link (link (cert f93_245760.down) (cert f93_262144.down)) (link (cert f93_278528.down) (link (cert f93_294912.down) (link (link (link (link (link (link (link (link (overlapCover (k:=3) (cert f93_311296.down) (cert f93_311299.down) (by decide)) (cert f93_311315.down)) (cert f93_311347.down)) (cert f93_311411.down)) (cert f93_311667.down)) (cert f93_312179.down)) (cert f93_313203.down)) (cert f93_317299.down)) (cert f93_325491.down)))))))⟩
def f95_0 : PLift (chunk 58298938543405 68895082630260 10=true) := ⟨ by decide +kernel⟩
def f95_16384 : PLift (chunk 1128835332752723245 68895082630260 10=true) := ⟨ by decide +kernel⟩
def f95_32768 : PLift (chunk 2257612366566903085 68895082630260 10=true) := ⟨ by decide +kernel⟩
def f95_49152 : PLift (chunk 3386389400381082925 68895082630260 10=true) := ⟨ by decide +kernel⟩
def f95_65536 : PLift (chunk 4515166434195262765 68895082630260 0=true) := ⟨ by decide +kernel⟩
def f95_65542 : PLift (chunk 4515579804691044325 68895082630260 1=true) := ⟨ by decide +kernel⟩
def f95_65574 : PLift (chunk 4517784447335212645 68895082630260 4=true) := ⟨ by decide +kernel⟩
def f95_65830 : PLift (chunk 4535421588488559205 68895082630260 5=true) := ⟨ by decide +kernel⟩
def f95_66342 : PLift (chunk 4570695870795252325 68895082630260 7=true) := ⟨ by decide +kernel⟩
def f95_68390 : PLift (chunk 4711793000022024805 68895082630260 9=true) := ⟨ by decide +kernel⟩
def f95_76582 : PLift (chunk 5276181516929114725 68895082630260 10=true) := ⟨ by decide +kernel⟩
def sm95 : PLift (Small 95 1) := ⟨ wide 95 36 3612996 3057313 92966 (by decide +kernel)
  (link (link (cert f95_0.down) (cert f95_16384.down)) (link (cert f95_32768.down) (link (cert f95_49152.down) (link (link (link (link (link (overlapCover (k:=6) (cert f95_65536.down) (cert f95_65542.down) (by decide)) (cert f95_65574.down)) (cert f95_65830.down)) (cert f95_66342.down)) (cert f95_68390.down)) (cert f95_76582.down)))))⟩
def f97_0 : PLift (chunk 12127146324529 93794007229968 10=true) := ⟨ by decide +kernel⟩
def f97_16384 : PLift (chunk 1536733141602120241 93794007229968 10=true) := ⟨ by decide +kernel⟩
def f97_32768 : PLift (chunk 3073454156057915953 93794007229968 10=true) := ⟨ by decide +kernel⟩
def f97_49152 : PLift (chunk 4610175170513711665 93794007229968 0=true) := ⟨ by decide +kernel⟩
def f97_49167 : PLift (chunk 4611582080622161185 93794007229968 0=true) := ⟨ by decide +kernel⟩
def f97_49183 : PLift (chunk 4613082784737840673 93794007229968 1=true) := ⟨ by decide +kernel⟩
def f97_49215 : PLift (chunk 4616084192969199649 93794007229968 3=true) := ⟨ by decide +kernel⟩
def f97_49343 : PLift (chunk 4628089825894635553 93794007229968 5=true) := ⟨ by decide +kernel⟩
def f97_49855 : PLift (chunk 4676112357596379169 93794007229968 7=true) := ⟨ by decide +kernel⟩
def f97_51903 : PLift (chunk 4868202484403353633 93794007229968 10=true) := ⟨ by decide +kernel⟩
def sm97 : PLift (Small 97 1) := ⟨ wide 97 48 4817328 622859 68287 (by decide +kernel)
  (link (link (cert f97_0.down) (cert f97_16384.down)) (link (cert f97_32768.down) (link (link (link (link (link (overlapCover (k:=15) (cert f97_49152.down) (cert f97_49167.down) (by decide)) (cert f97_49183.down)) (cert f97_49215.down)) (cert f97_49343.down)) (cert f97_49855.down)) (cert f97_51903.down))))⟩
def f101_0 : PLift (chunk 157652899810201 203462086130300 0=true) := ⟨ by decide +kernel⟩
def f101_7 : PLift (chunk 1581887502722301 203462086130300 0=true) := ⟨ by decide +kernel⟩
def f101_23 : PLift (chunk 4837280880807101 203462086130300 1=true) := ⟨ by decide +kernel⟩
def f101_55 : PLift (chunk 11348067636976701 203462086130300 2=true) := ⟨ by decide +kernel⟩
def f101_119 : PLift (chunk 24369641149315901 203462086130300 3=true) := ⟨ by decide +kernel⟩
def f101_247 : PLift (chunk 50412788173994301 203462086130300 5=true) := ⟨ by decide +kernel⟩
def f101_759 : PLift (chunk 154585376272707901 203462086130300 7=true) := ⟨ by decide +kernel⟩
def f101_2807 : PLift (chunk 571275728667562301 203462086130300 8=true) := ⟨ by decide +kernel⟩
def f101_6903 : PLift (chunk 1404656433457271101 203462086130300 9=true) := ⟨ by decide +kernel⟩
def f101_15095 : PLift (chunk 3071417843036688701 203462086130300 10=true) := ⟨ by decide +kernel⟩
def sm101 : PLift (Small 101 1) := ⟨ wide 101 100 10036100 7776487 31479 (by decide +kernel)
  (link (link (link (link (link (link (link (link (overlapCover (k:=7) (cert f101_0.down) (cert f101_7.down) (by decide)) (cert f101_23.down)) (cert f101_55.down)) (cert f101_119.down)) (cert f101_247.down)) (cert f101_759.down)) (cert f101_2807.down)) (cert f101_6903.down)) (cert f101_15095.down))⟩
def f103_0 : PLift (chunk 92625611292517 211640859097518 0=true) := ⟨ by decide +kernel⟩
def f103_7 : PLift (chunk 1574111624975143 211640859097518 0=true) := ⟨ by decide +kernel⟩
def f103_23 : PLift (chunk 4960365370535431 211640859097518 1=true) := ⟨ by decide +kernel⟩
def f103_55 : PLift (chunk 11732872861656007 211640859097518 5=true) := ⟨ by decide +kernel⟩
def f103_567 : PLift (chunk 120092992719585223 211640859097518 6=true) := ⟨ by decide +kernel⟩
def f103_1591 : PLift (chunk 336813232435443655 211640859097518 8=true) := ⟨ by decide +kernel⟩
def f103_5687 : PLift (chunk 1203694191298877383 211640859097518 9=true) := ⟨ by decide +kernel⟩
def f103_13879 : PLift (chunk 2937456109025744839 211640859097518 10=true) := ⟨ by decide +kernel⟩
def sm103 : PLift (Small 103 1) := ⟨ wide 103 51 10236822 4480193 30263 (by decide +kernel)
  (link (link (link (link (link (link (overlapCover (k:=7) (cert f103_0.down) (cert f103_7.down) (by decide)) (cert f103_23.down)) (cert f103_55.down)) (cert f103_567.down)) (cert f103_1591.down)) (cert f103_5687.down)) (cert f103_13879.down))⟩
def f107_0 : PLift (chunk 3021714351173 228481879296026 0=true) := ⟨ by decide +kernel⟩
def f107_1 : PLift (chunk 231503593647199 228481879296026 3=true) := ⟨ by decide +kernel⟩
def f107_129 : PLift (chunk 29477184143538527 228481879296026 4=true) := ⟨ by decide +kernel⟩
def f107_385 : PLift (chunk 87968545243321183 228481879296026 6=true) := ⟨ by decide +kernel⟩
def f107_1409 : PLift (chunk 321933989642451807 228481879296026 7=true) := ⟨ by decide +kernel⟩
def f107_3457 : PLift (chunk 789864878440713055 228481879296026 9=true) := ⟨ by decide +kernel⟩
def f107_11649 : PLift (chunk 2661588433633758047 228481879296026 10=true) := ⟨ by decide +kernel⟩
def sm107 : PLift (Small 107 1) := ⟨ wide 107 106 10638266 140693 28033 (by decide +kernel)
  (link (link (link (link (link (overlapCover (k:=1) (cert f107_0.down) (cert f107_1.down) (by decide)) (cert f107_129.down)) (cert f107_385.down)) (cert f107_1409.down)) (cert f107_3457.down)) (cert f107_11649.down))⟩
def f109_0 : PLift (chunk 27840059906869 79048042175772 10=true) := ⟨ by decide +kernel⟩
def f109_16384 : PLift (chunk 1295150963067755317 79048042175772 10=true) := ⟨ by decide +kernel⟩
def f109_32768 : PLift (chunk 2590274086075603765 79048042175772 10=true) := ⟨ by decide +kernel⟩
def f109_49152 : PLift (chunk 3885397209083452213 79048042175772 0=true) := ⟨ by decide +kernel⟩
def f109_49154 : PLift (chunk 3885555305167803757 79048042175772 3=true) := ⟨ by decide +kernel⟩
def f109_49282 : PLift (chunk 3895673454566302573 79048042175772 6=true) := ⟨ by decide +kernel⟩
def f109_50306 : PLift (chunk 3976618649754293101 79048042175772 7=true) := ⟨ by decide +kernel⟩
def f109_52354 : PLift (chunk 4138509040130274157 79048042175772 8=true) := ⟨ by decide +kernel⟩
def f109_56450 : PLift (chunk 4462289820882236269 79048042175772 9=true) := ⟨ by decide +kernel⟩
def f109_64642 : PLift (chunk 5109851382386160493 79048042175772 10=true) := ⟨ by decide +kernel⟩
def sm109 : PLift (Small 109 1) := ⟨ wide 109 36 3612996 1272467 81026 (by decide +kernel)
  (link (link (cert f109_0.down) (cert f109_16384.down)) (link (cert f109_32768.down) (link (link (link (link (link (overlapCover (k:=2) (cert f109_49152.down) (cert f109_49154.down) (by decide)) (cert f109_49282.down)) (cert f109_50306.down)) (cert f109_52354.down)) (cert f109_56450.down)) (cert f109_64642.down))))⟩
def f113_0 : PLift (chunk 31466116887409 63738023813492 10=true) := ⟨ by decide +kernel⟩
def f113_16384 : PLift (chunk 1044315248277140337 63738023813492 10=true) := ⟨ by decide +kernel⟩
def f113_32768 : PLift (chunk 2088599030437393265 63738023813492 10=true) := ⟨ by decide +kernel⟩
def f113_49152 : PLift (chunk 3132882812597646193 63738023813492 10=true) := ⟨ by decide +kernel⟩
def f113_65536 : PLift (chunk 4177166594757899121 63738023813492 10=true) := ⟨ by decide +kernel⟩
def f113_81920 : PLift (chunk 5221450376918152049 63738023813492 0=true) := ⟨ by decide +kernel⟩
def f113_81928 : PLift (chunk 5221960281108659985 63738023813492 3=true) := ⟨ by decide +kernel⟩
def f113_82056 : PLift (chunk 5230118748156786961 63738023813492 7=true) := ⟨ by decide +kernel⟩
def f113_84104 : PLift (chunk 5360654220926818577 63738023813492 10=true) := ⟨ by decide +kernel⟩
def sm113 : PLift (Small 113 1) := ⟨ wide 113 28 2810108 1387291 100488 (by decide +kernel)
  (link (link (cert f113_0.down) (link (cert f113_16384.down) (cert f113_32768.down))) (link (cert f113_49152.down) (link (cert f113_65536.down) (link (link (overlapCover (k:=8) (cert f113_81920.down) (cert f113_81928.down) (by decide)) (cert f113_82056.down)) (cert f113_84104.down)))))⟩
def f115_0 : PLift (chunk 70385795145205 101932490675180 10=true) := ⟨ by decide +kernel⟩
def f115_16384 : PLift (chunk 1670132313017294325 101932490675180 10=true) := ⟨ by decide +kernel⟩
def f115_32768 : PLift (chunk 3340194240239443445 101932490675180 0=true) := ⟨ by decide +kernel⟩
def f115_32771 : PLift (chunk 3340500037711468985 101932490675180 0=true) := ⟨ by decide +kernel⟩
def f115_32787 : PLift (chunk 3342130957562271865 101932490675180 1=true) := ⟨ by decide +kernel⟩
def f115_32819 : PLift (chunk 3345392797263877625 101932490675180 2=true) := ⟨ by decide +kernel⟩
def f115_32883 : PLift (chunk 3351916476667089145 101932490675180 4=true) := ⟨ by decide +kernel⟩
def f115_33139 : PLift (chunk 3378011194279935225 101932490675180 6=true) := ⟨ by decide +kernel⟩
def f115_34163 : PLift (chunk 3482390064731319545 101932490675180 8=true) := ⟨ by decide +kernel⟩
def f115_38259 : PLift (chunk 3899905546536856825 101932490675180 9=true) := ⟨ by decide +kernel⟩
def f115_46451 : PLift (chunk 4734936510147931385 101932490675180 10=true) := ⟨ by decide +kernel⟩
def sm115 : PLift (Small 115 1) := ⟨ wide 115 44 4415884 3049229 62835 (by decide +kernel)
  (link (cert f115_0.down) (link (cert f115_16384.down) (link (link (link (link (link (link (link (overlapCover (k:=3) (cert f115_32768.down) (cert f115_32771.down) (by decide)) (cert f115_32787.down)) (cert f115_32819.down)) (cert f115_32883.down)) (cert f115_33139.down)) (cert f115_34163.down)) (cert f115_38259.down)) (cert f115_46451.down))))⟩
def f119_0 : PLift (chunk 56606778619153 57533437424568 10=true) := ⟨ by decide +kernel⟩
def f119_16384 : PLift (chunk 942684445542741265 57533437424568 10=true) := ⟨ by decide +kernel⟩
def f119_32768 : PLift (chunk 1885312284306863377 57533437424568 10=true) := ⟨ by decide +kernel⟩
def f119_49152 : PLift (chunk 2827940123070985489 57533437424568 10=true) := ⟨ by decide +kernel⟩
def f119_65536 : PLift (chunk 3770567961835107601 57533437424568 10=true) := ⟨ by decide +kernel⟩
def f119_81920 : PLift (chunk 4713195800599229713 57533437424568 0=true) := ⟨ by decide +kernel⟩
def f119_81932 : PLift (chunk 4713886201848324529 57533437424568 0=true) := ⟨ by decide +kernel⟩
def f119_81948 : PLift (chunk 4714806736847117617 57533437424568 2=true) := ⟨ by decide +kernel⟩
def f119_82012 : PLift (chunk 4718488876842289969 57533437424568 3=true) := ⟨ by decide +kernel⟩
def f119_82140 : PLift (chunk 4725853156832634673 57533437424568 5=true) := ⟨ by decide +kernel⟩
def f119_82652 : PLift (chunk 4755310276794013489 57533437424568 8=true) := ⟨ by decide +kernel⟩
def f119_86748 : PLift (chunk 4990967236485044017 57533437424568 9=true) := ⟨ by decide +kernel⟩
def f119_94940 : PLift (chunk 5462281155867105073 57533437424568 10=true) := ⟨ by decide +kernel⟩
def sm119 : PLift (Small 119 1) := ⟨ wide 119 24 2408664 2369869 111324 (by decide +kernel)
  (link (link (cert f119_0.down) (link (cert f119_16384.down) (cert f119_32768.down))) (link (cert f119_49152.down) (link (cert f119_65536.down) (link (link (link (link (link (link (overlapCover (k:=12) (cert f119_81920.down) (cert f119_81932.down) (by decide)) (cert f119_81948.down)) (cert f119_82012.down)) (cert f119_82140.down)) (cert f119_82652.down)) (cert f119_86748.down)) (cert f119_94940.down)))))⟩
def f123_0 : PLift (chunk 16639572789201 49556112067380 10=true) := ⟨ by decide +kernel⟩
def f123_16384 : PLift (chunk 811943979684743121 49556112067380 10=true) := ⟨ by decide +kernel⟩
def f123_32768 : PLift (chunk 1623871319796697041 49556112067380 10=true) := ⟨ by decide +kernel⟩
def f123_49152 : PLift (chunk 2435798659908650961 49556112067380 10=true) := ⟨ by decide +kernel⟩
def f123_65536 : PLift (chunk 3247726000020604881 49556112067380 10=true) := ⟨ by decide +kernel⟩
def f123_81920 : PLift (chunk 4059653340132558801 49556112067380 10=true) := ⟨ by decide +kernel⟩
def f123_98304 : PLift (chunk 4871580680244512721 49556112067380 0=true) := ⟨ by decide +kernel⟩
def f123_98318 : PLift (chunk 4872274465813456041 49556112067380 0=true) := ⟨ by decide +kernel⟩
def f123_98334 : PLift (chunk 4873067363606534121 49556112067380 2=true) := ⟨ by decide +kernel⟩
def f123_98398 : PLift (chunk 4876238954778846441 49556112067380 3=true) := ⟨ by decide +kernel⟩
def f123_98526 : PLift (chunk 4882582137123471081 49556112067380 7=true) := ⟨ by decide +kernel⟩
def f123_100574 : PLift (chunk 4984073054637465321 49556112067380 8=true) := ⟨ by decide +kernel⟩
def f123_104670 : PLift (chunk 5187054889665453801 49556112067380 9=true) := ⟨ by decide +kernel⟩
def f123_112862 : PLift (chunk 5593018559721430761 49556112067380 10=true) := ⟨ by decide +kernel⟩
def sm123 : PLift (Small 123 1) := ⟨ wide 123 20 2007220 673969 129246 (by decide +kernel)
  (link (link (cert f123_0.down) (link (cert f123_16384.down) (cert f123_32768.down))) (link (link (cert f123_49152.down) (cert f123_65536.down)) (link (cert f123_81920.down) (link (link (link (link (link (link (overlapCover (k:=14) (cert f123_98304.down) (cert f123_98318.down) (by decide)) (cert f123_98334.down)) (cert f123_98398.down)) (cert f123_98526.down)) (cert f123_100574.down)) (cert f123_104670.down)) (cert f123_112862.down)))))⟩
def f127_0 : PLift (chunk 17082757531267 35817385063334 10=true) := ⟨ by decide +kernel⟩
def f127_16384 : PLift (chunk 586849119635195523 35817385063334 10=true) := ⟨ by decide +kernel⟩
def f127_32768 : PLift (chunk 1173681156512859779 35817385063334 10=true) := ⟨ by decide +kernel⟩
def f127_49152 : PLift (chunk 1760513193390524035 35817385063334 10=true) := ⟨ by decide +kernel⟩
def f127_65536 : PLift (chunk 2347345230268188291 35817385063334 10=true) := ⟨ by decide +kernel⟩
def f127_81920 : PLift (chunk 2934177267145852547 35817385063334 10=true) := ⟨ by decide +kernel⟩
def f127_98304 : PLift (chunk 3521009304023516803 35817385063334 10=true) := ⟨ by decide +kernel⟩
def f127_114688 : PLift (chunk 4107841340901181059 35817385063334 10=true) := ⟨ by decide +kernel⟩
def f127_131072 : PLift (chunk 4694673377778845315 35817385063334 10=true) := ⟨ by decide +kernel⟩
def f127_147456 : PLift (chunk 5281505414656509571 35817385063334 0=true) := ⟨ by decide +kernel⟩
def f127_147461 : PLift (chunk 5281684501581826241 35817385063334 3=true) := ⟨ by decide +kernel⟩
def f127_147589 : PLift (chunk 5286269126869932993 35817385063334 5=true) := ⟨ by decide +kernel⟩
def f127_148101 : PLift (chunk 5304607628022360001 35817385063334 7=true) := ⟨ by decide +kernel⟩
def f127_150149 : PLift (chunk 5377961632632068033 35817385063334 8=true) := ⟨ by decide +kernel⟩
def f127_154245 : PLift (chunk 5524669641851484097 35817385063334 9=true) := ⟨ by decide +kernel⟩
def f127_162437 : PLift (chunk 5818085660290316225 35817385063334 10=true) := ⟨ by decide +kernel⟩
def sm127 : PLift (Small 127 1) := ⟨ wide 127 7 1405054 670127 178821 (by decide +kernel)
  (link (link (link (cert f127_0.down) (cert f127_16384.down)) (link (cert f127_32768.down) (link (cert f127_49152.down) (cert f127_65536.down)))) (link (link (cert f127_81920.down) (cert f127_98304.down)) (link (cert f127_114688.down) (link (cert f127_131072.down) (link (link (link (link (link (overlapCover (k:=5) (cert f127_147456.down) (cert f127_147461.down) (by decide)) (cert f127_147589.down)) (cert f127_148101.down)) (cert f127_150149.down)) (cert f127_154245.down)) (cert f127_162437.down))))))⟩
def f129_0 : PLift (chunk 18210864147435 36381438371418 10=true) := ⟨ by decide +kernel⟩
def f129_16384 : PLift (chunk 596091697141459947 36381438371418 10=true) := ⟨ by decide +kernel⟩
def f129_32768 : PLift (chunk 1192165183418772459 36381438371418 10=true) := ⟨ by decide +kernel⟩
def f129_49152 : PLift (chunk 1788238669696084971 36381438371418 10=true) := ⟨ by decide +kernel⟩
def f129_65536 : PLift (chunk 2384312155973397483 36381438371418 10=true) := ⟨ by decide +kernel⟩
def f129_81920 : PLift (chunk 2980385642250709995 36381438371418 10=true) := ⟨ by decide +kernel⟩
def f129_98304 : PLift (chunk 3576459128528022507 36381438371418 10=true) := ⟨ by decide +kernel⟩
def f129_114688 : PLift (chunk 4172532614805335019 36381438371418 10=true) := ⟨ by decide +kernel⟩
def f129_131072 : PLift (chunk 4768606101082647531 36381438371418 10=true) := ⟨ by decide +kernel⟩
def f129_147456 : PLift (chunk 5364679587359960043 36381438371418 0=true) := ⟨ by decide +kernel⟩
def f129_147457 : PLift (chunk 5364715968798331461 36381438371418 0=true) := ⟨ by decide +kernel⟩
def f129_147473 : PLift (chunk 5365298071812274149 36381438371418 1=true) := ⟨ by decide +kernel⟩
def f129_147505 : PLift (chunk 5366462277840159525 36381438371418 3=true) := ⟨ by decide +kernel⟩
def f129_147633 : PLift (chunk 5371119101951701029 36381438371418 4=true) := ⟨ by decide +kernel⟩
def f129_147889 : PLift (chunk 5380432750174784037 36381438371418 5=true) := ⟨ by decide +kernel⟩
def f129_148401 : PLift (chunk 5399060046620950053 36381438371418 6=true) := ⟨ by decide +kernel⟩
def f129_149425 : PLift (chunk 5436314639513282085 36381438371418 7=true) := ⟨ by decide +kernel⟩
def f129_151473 : PLift (chunk 5510823825297946149 36381438371418 9=true) := ⟨ by decide +kernel⟩
def f129_159665 : PLift (chunk 5808860568436602405 36381438371418 10=true) := ⟨ by decide +kernel⟩
def sm129 : PLift (Small 129 1) := ⟨ wide 129 14 1405054 703305 176049 (by decide +kernel)
  (link (link (link (cert f129_0.down) (cert f129_16384.down)) (link (cert f129_32768.down) (link (cert f129_49152.down) (cert f129_65536.down)))) (link (link (cert f129_81920.down) (cert f129_98304.down)) (link (cert f129_114688.down) (link (cert f129_131072.down) (link (link (link (link (link (link (link (link (overlapCover (k:=1) (cert f129_147456.down) (cert f129_147457.down) (by decide)) (cert f129_147473.down)) (cert f129_147505.down)) (cert f129_147633.down)) (cert f129_147889.down)) (cert f129_148401.down)) (cert f129_149425.down)) (cert f129_151473.down)) (cert f129_159665.down))))))⟩
def f131_0 : PLift (chunk 318609540224171 343065279881090 0=true) := ⟨ by decide +kernel⟩
def f131_13 : PLift (chunk 4778458178678341 343065279881090 1=true) := ⟨ by decide +kernel⟩
def f131_45 : PLift (chunk 15756547134873221 343065279881090 2=true) := ⟨ by decide +kernel⟩
def f131_109 : PLift (chunk 37712725047262981 343065279881090 3=true) := ⟨ by decide +kernel⟩
def f131_237 : PLift (chunk 81625080872042501 343065279881090 7=true) := ⟨ by decide +kernel⟩
def f131_2285 : PLift (chunk 784222774068514821 343065279881090 10=true) := ⟨ by decide +kernel⟩
def sm131 : PLift (Small 131 1) := ⟨ wide 131 130 13046930 12116867 18669 (by decide +kernel)
  (link (link (link (link (overlapCover (k:=13) (cert f131_0.down) (cert f131_13.down) (by decide)) (cert f131_45.down)) (cert f131_109.down)) (cert f131_237.down)) (cert f131_2285.down))⟩
def f133_0 : PLift (chunk 10072380702223 48226557841182 10=true) := ⟨ by decide +kernel⟩
def f133_16384 : PLift (chunk 790153996050628111 48226557841182 10=true) := ⟨ by decide +kernel⟩
def f133_32768 : PLift (chunk 1580297919720553999 48226557841182 10=true) := ⟨ by decide +kernel⟩
def f133_49152 : PLift (chunk 2370441843390479887 48226557841182 10=true) := ⟨ by decide +kernel⟩
def f133_65536 : PLift (chunk 3160585767060405775 48226557841182 10=true) := ⟨ by decide +kernel⟩
def f133_81920 : PLift (chunk 3950729690730331663 48226557841182 10=true) := ⟨ by decide +kernel⟩
def f133_98304 : PLift (chunk 4740873614400257551 48226557841182 10=true) := ⟨ by decide +kernel⟩
def f133_114688 : PLift (chunk 5531017538070183439 48226557841182 0=true) := ⟨ by decide +kernel⟩
def f133_114697 : PLift (chunk 5531451577090754077 48226557841182 2=true) := ⟨ by decide +kernel⟩
def f133_114761 : PLift (chunk 5534538076792589725 48226557841182 3=true) := ⟨ by decide +kernel⟩
def f133_114889 : PLift (chunk 5540711076196261021 48226557841182 5=true) := ⟨ by decide +kernel⟩
def f133_115401 : PLift (chunk 5565403073810946205 48226557841182 6=true) := ⟨ by decide +kernel⟩
def f133_116425 : PLift (chunk 5614787069040316573 48226557841182 10=true) := ⟨ by decide +kernel⟩
def sm133 : PLift (Small 133 1) := ⟨ wide 133 18 1806498 377297 132809 (by decide +kernel)
  (link (link (link (cert f133_0.down) (cert f133_16384.down)) (link (cert f133_32768.down) (cert f133_49152.down))) (link (link (cert f133_65536.down) (cert f133_81920.down)) (link (cert f133_98304.down) (link (link (link (link (overlapCover (k:=9) (cert f133_114688.down) (cert f133_114697.down) (by decide)) (cert f133_114761.down)) (cert f133_114889.down)) (cert f133_115401.down)) (cert f133_116425.down)))))⟩
def f137_0 : PLift (chunk 72077955069457 187668593503948 10=true) := ⟨ by decide +kernel⟩
def f137_16384 : PLift (chunk 3074834313923753489 187668593503948 0=true) := ⟨ by decide +kernel⟩
def f137_16385 : PLift (chunk 3075021982517257437 187668593503948 0=true) := ⟨ by decide +kernel⟩
def f137_16401 : PLift (chunk 3078024680013320605 187668593503948 2=true) := ⟨ by decide +kernel⟩
def f137_16465 : PLift (chunk 3090035469997573277 187668593503948 4=true) := ⟨ by decide +kernel⟩
def f137_16721 : PLift (chunk 3138078629934583965 187668593503948 6=true) := ⟨ by decide +kernel⟩
def f137_17745 : PLift (chunk 3330251269682626717 187668593503948 10=true) := ⟨ by decide +kernel⟩
def sm137 : PLift (Small 137 1) := ⟨ wide 137 68 6824548 2621107 34129 (by decide +kernel)
  (link (cert f137_0.down) (link (link (link (link (overlapCover (k:=1) (cert f137_16384.down) (cert f137_16385.down) (by decide)) (cert f137_16401.down)) (cert f137_16465.down)) (cert f137_16721.down)) (cert f137_17745.down)))⟩
def f139_0 : PLift (chunk 62529338354035 386416805559546 0=true) := ⟨ by decide +kernel⟩
def f139_15 : PLift (chunk 5858781421747225 386416805559546 0=true) := ⟨ by decide +kernel⟩
def f139_31 : PLift (chunk 12041450310699961 386416805559546 1=true) := ⟨ by decide +kernel⟩
def f139_63 : PLift (chunk 24406788088605433 386416805559546 3=true) := ⟨ by decide +kernel⟩
def f139_191 : PLift (chunk 73868139200227321 386416805559546 10=true) := ⟨ by decide +kernel⟩
def sm139 : PLift (Small 139 1) := ⟨ wide 139 138 13849818 2241155 16575 (by decide +kernel)
  (link (link (link (overlapCover (k:=15) (cert f139_0.down) (cert f139_15.down) (by decide)) (cert f139_31.down)) (cert f139_63.down)) (cert f139_191.down))⟩
def f141_0 : PLift (chunk 67162633384725 130658919865458 10=true) := ⟨ by decide +kernel⟩
def f141_16384 : PLift (chunk 2140782905709048597 130658919865458 0=true) := ⟨ by decide +kernel⟩
def f141_16396 : PLift (chunk 2142350812747434093 130658919865458 0=true) := ⟨ by decide +kernel⟩
def f141_16412 : PLift (chunk 2144441355465281421 130658919865458 1=true) := ⟨ by decide +kernel⟩
def f141_16444 : PLift (chunk 2148622440900976077 130658919865458 2=true) := ⟨ by decide +kernel⟩
def f141_16508 : PLift (chunk 2156984611772365389 130658919865458 4=true) := ⟨ by decide +kernel⟩
def f141_16764 : PLift (chunk 2190433295257922637 130658919865458 5=true) := ⟨ by decide +kernel⟩
def f141_17276 : PLift (chunk 2257330662229037133 130658919865458 6=true) := ⟨ by decide +kernel⟩
def f141_18300 : PLift (chunk 2391125396171266125 130658919865458 7=true) := ⟨ by decide +kernel⟩
def f141_20348 : PLift (chunk 2658714864055724109 130658919865458 8=true) := ⟨ by decide +kernel⟩
def f141_24444 : PLift (chunk 3193893799824640077 130658919865458 9=true) := ⟨ by decide +kernel⟩
def f141_32636 : PLift (chunk 4264251671362472013 130658919865458 10=true) := ⟨ by decide +kernel⟩
def sm141 : PLift (Small 141 1) := ⟨ wide 141 46 4616606 2373075 49020 (by decide +kernel)
  (link (cert f141_0.down) (link (link (link (link (link (link (link (link (link (overlapCover (k:=12) (cert f141_16384.down) (cert f141_16396.down) (by decide)) (cert f141_16412.down)) (cert f141_16444.down)) (cert f141_16508.down)) (cert f141_16764.down)) (cert f141_17276.down)) (cert f141_18300.down)) (cert f141_20348.down)) (cert f141_24444.down)) (cert f141_32636.down)))⟩
def f143_0 : PLift (chunk 120183644344621 172842049405740 10=true) := ⟨ by decide +kernel⟩
def f143_16384 : PLift (chunk 2831964321107988781 172842049405740 2=true) := ⟨ by decide +kernel⟩
def f143_16448 : PLift (chunk 2843026212269956141 172842049405740 3=true) := ⟨ by decide +kernel⟩
def f143_16576 : PLift (chunk 2865149994593890861 172842049405740 8=true) := ⟨ by decide +kernel⟩
def f143_20672 : PLift (chunk 3573111028959801901 172842049405740 10=true) := ⟨ by decide +kernel⟩
def sm143 : PLift (Small 143 1) := ⟨ wide 143 60 6021660 4187089 37056 (by decide +kernel)
  (link (cert f143_0.down) (link (link (link (cert f143_16384.down) (cert f143_16448.down)) (cert f143_16576.down)) (cert f143_20672.down)))⟩
def f145_0 : PLift (chunk 39362863200585 81787729672180 10=true) := ⟨ by decide +kernel⟩
def f145_16384 : PLift (chunk 1340049525812197705 81787729672180 10=true) := ⟨ by decide +kernel⟩
def f145_32768 : PLift (chunk 2680059688761194825 81787729672180 10=true) := ⟨ by decide +kernel⟩
def f145_49152 : PLift (chunk 4020069851710191945 81787729672180 0=true) := ⟨ by decide +kernel⟩
def f145_49159 : PLift (chunk 4020642365817897205 81787729672180 1=true) := ⟨ by decide +kernel⟩
def f145_49191 : PLift (chunk 4023259573167406965 81787729672180 2=true) := ⟨ by decide +kernel⟩
def f145_49255 : PLift (chunk 4028493987866426485 81787729672180 3=true) := ⟨ by decide +kernel⟩
def f145_49383 : PLift (chunk 4038962817264465525 81787729672180 4=true) := ⟨ by decide +kernel⟩
def f145_49639 : PLift (chunk 4059900476060543605 81787729672180 8=true) := ⟨ by decide +kernel⟩
def f145_53735 : PLift (chunk 4394903016797792885 81787729672180 9=true) := ⟨ by decide +kernel⟩
def f145_61927 : PLift (chunk 5064908098272291445 81787729672180 10=true) := ⟨ by decide +kernel⟩
def sm145 : PLift (Small 145 1) := ⟨ wide 145 28 2810108 1352451 78311 (by decide +kernel)
  (link (link (cert f145_0.down) (cert f145_16384.down)) (link (cert f145_32768.down) (link (link (link (link (link (link (overlapCover (k:=7) (cert f145_49152.down) (cert f145_49159.down) (by decide)) (cert f145_49191.down)) (cert f145_49255.down)) (cert f145_49383.down)) (cert f145_49639.down)) (cert f145_53735.down)) (cert f145_61927.down))))⟩
def f151_0 : PLift (chunk 36784333792201 91255767343590 10=true) := ⟨ by decide +kernel⟩
def f151_16384 : PLift (chunk 1495171276491170761 91255767343590 10=true) := ⟨ by decide +kernel⟩
def f151_32768 : PLift (chunk 2990305768648549321 91255767343590 10=true) := ⟨ by decide +kernel⟩
def f151_49152 : PLift (chunk 4485440260805927881 91255767343590 0=true) := ⟨ by decide +kernel⟩
def f151_49162 : PLift (chunk 4486352818479363781 91255767343590 1=true) := ⟨ by decide +kernel⟩
def f151_49194 : PLift (chunk 4489273003034358661 91255767343590 5=true) := ⟨ by decide +kernel⟩
def f151_49706 : PLift (chunk 4535995955914276741 91255767343590 8=true) := ⟨ by decide +kernel⟩
def f151_53802 : PLift (chunk 4909779578953621381 91255767343590 10=true) := ⟨ by decide +kernel⟩
def sm151 : PLift (Small 151 1) := ⟨ wide 151 15 3010830 1213637 70186 (by decide +kernel)
  (link (link (cert f151_0.down) (cert f151_16384.down)) (link (cert f151_32768.down) (link (link (link (overlapCover (k:=10) (cert f151_49152.down) (cert f151_49162.down) (by decide)) (cert f151_49194.down)) (cert f151_49706.down)) (cert f151_53802.down))))⟩
def f157_0 : PLift (chunk 137911034027261 164461828828492 10=true) := ⟨ by decide +kernel⟩
def f157_16384 : PLift (chunk 2694680514560040189 164461828828492 1=true) := ⟨ by decide +kernel⟩
def f157_16416 : PLift (chunk 2699943293082551933 164461828828492 7=true) := ⟨ by decide +kernel⟩
def f157_18464 : PLift (chunk 3036761118523303549 164461828828492 8=true) := ⟨ by decide +kernel⟩
def f157_22560 : PLift (chunk 3710396769404806781 164461828828492 10=true) := ⟨ by decide +kernel⟩
def sm157 : PLift (Small 157 1) := ⟨ wide 157 52 5218772 4376251 38944 (by decide +kernel)
  (link (cert f157_0.down) (link (link (link (cert f157_16384.down) (cert f157_16416.down)) (cert f157_18464.down)) (cert f157_22560.down)))⟩
def f161_0 : PLift (chunk 9226300740097 214058230417878 0=true) := ⟨ by decide +kernel⟩
def f161_2 : PLift (chunk 437342761575853 214058230417878 1=true) := ⟨ by decide +kernel⟩
def f161_34 : PLift (chunk 7287206134947949 214058230417878 2=true) := ⟨ by decide +kernel⟩
def f161_98 : PLift (chunk 20986932881692141 214058230417878 3=true) := ⟨ by decide +kernel⟩
def f161_226 : PLift (chunk 48386386375180525 214058230417878 6=true) := ⟨ by decide +kernel⟩
def f161_1250 : PLift (chunk 267582014323087597 214058230417878 8=true) := ⟨ by decide +kernel⟩
def f161_5346 : PLift (chunk 1144364526114715885 214058230417878 9=true) := ⟨ by decide +kernel⟩
def f161_13538 : PLift (chunk 2897929549697972461 214058230417878 10=true) := ⟨ by decide +kernel⟩
def sm161 : PLift (Small 161 1) := ⟨ wide 161 33 6623826 285499 29922 (by decide +kernel)
  (link (link (link (link (link (link (overlapCover (k:=2) (cert f161_0.down) (cert f161_2.down) (by decide)) (cert f161_34.down)) (cert f161_98.down)) (cert f161_226.down)) (cert f161_1250.down)) (cert f161_5346.down)) (cert f161_13538.down))⟩
def f185_0 : PLift (chunk 54672881562865 134164108279980 10=true) := ⟨ by decide +kernel⟩
def f185_16384 : PLift (chunk 2198199422940755185 134164108279980 0=true) := ⟨ by decide +kernel⟩
def f185_16395 : PLift (chunk 2199675228131834965 134164108279980 0=true) := ⟨ by decide +kernel⟩
def f185_16411 : PLift (chunk 2201821853864314645 134164108279980 1=true) := ⟨ by decide +kernel⟩
def f185_16443 : PLift (chunk 2206115105329274005 134164108279980 2=true) := ⟨ by decide +kernel⟩
def f185_16507 : PLift (chunk 2214701608259192725 134164108279980 5=true) := ⟨ by decide +kernel⟩
def f185_17019 : PLift (chunk 2283393631698542485 134164108279980 7=true) := ⟨ by decide +kernel⟩
def f185_19067 : PLift (chunk 2558161725455941525 134164108279980 8=true) := ⟨ by decide +kernel⟩
def f185_23163 : PLift (chunk 3107697912970739605 134164108279980 9=true) := ⟨ by decide +kernel⟩
def f185_31355 : PLift (chunk 4206770288000335765 134164108279980 10=true) := ⟨ by decide +kernel⟩
def sm185 : PLift (Small 185 1) := ⟨ wide 185 36 3612996 1472323 47739 (by decide +kernel)
  (link (cert f185_0.down) (link (link (link (link (link (link (link (overlapCover (k:=11) (cert f185_16384.down) (cert f185_16395.down) (by decide)) (cert f185_16411.down)) (cert f185_16443.down)) (cert f185_16507.down)) (cert f185_17019.down)) (cert f185_19067.down)) (cert f185_23163.down)) (cert f185_31355.down)))⟩
def f187_0 : PLift (chunk 18251153669441 150682812302440 10=true) := ⟨ by decide +kernel⟩
def f187_16384 : PLift (chunk 2468805447916846401 150682812302440 0=true) := ⟨ by decide +kernel⟩
def f187_16394 : PLift (chunk 2470312276039870801 150682812302440 5=true) := ⟨ by decide +kernel⟩
def f187_16906 : PLift (chunk 2547461875938720081 150682812302440 6=true) := ⟨ by decide +kernel⟩
def f187_17930 : PLift (chunk 2701761075736418641 150682812302440 9=true) := ⟨ by decide +kernel⟩
def f187_26122 : PLift (chunk 3936154674118007121 150682812302440 10=true) := ⟨ by decide +kernel⟩
def sm187 : PLift (Small 187 1) := ⟨ wide 187 40 4014440 486241 42506 (by decide +kernel)
  (link (cert f187_0.down) (link (link (link (overlapCover (k:=10) (cert f187_16384.down) (cert f187_16394.down) (by decide)) (cert f187_16906.down)) (cert f187_17930.down)) (cert f187_26122.down)))⟩
def f193_0 : PLift (chunk 291575270958145 373242131863584 0=true) := ⟨ by decide +kernel⟩
def f193_8 : PLift (chunk 3277512325866817 373242131863584 4=true) := ⟨ by decide +kernel⟩
def f193_264 : PLift (chunk 98827498082944321 373242131863584 5=true) := ⟨ by decide +kernel⟩
def f193_776 : PLift (chunk 289927469597099329 373242131863584 10=true) := ⟨ by decide +kernel⟩
def sm193 : PLift (Small 193 1) := ⟨ wide 193 96 9634656 7526555 17160 (by decide +kernel)
  (link (link (overlapCover (k:=8) (cert f193_0.down) (cert f193_8.down) (by decide)) (cert f193_264.down)) (cert f193_776.down))⟩
def f209_0 : PLift (chunk 306321236012341 378922954466430 0=true) := ⟨ by decide +kernel⟩
def f209_7 : PLift (chunk 2958781917277351 378922954466430 5=true) := ⟨ by decide +kernel⟩
def f209_519 : PLift (chunk 196967334604089511 378922954466430 10=true) := ⟨ by decide +kernel⟩
def sm209 : PLift (Small 209 1) := ⟨ wide 209 90 9032490 7301863 16903 (by decide +kernel)
  (link (overlapCover (k:=7) (cert f209_0.down) (cert f209_7.down) (by decide)) (cert f209_519.down))⟩
def f215_0 : PLift (chunk 78846594766465 121271461238060 10=true) := ⟨ by decide +kernel⟩
def f215_16384 : PLift (chunk 1986990467519141505 121271461238060 10=true) := ⟨ by decide +kernel⟩
def f215_32768 : PLift (chunk 3973902088443516545 121271461238060 0=true) := ⟨ by decide +kernel⟩
def f215_32782 : PLift (chunk 3975599888900849385 121271461238060 2=true) := ⟨ by decide +kernel⟩
def f215_32846 : PLift (chunk 3983361262420085225 121271461238060 5=true) := ⟨ by decide +kernel⟩
def f215_33358 : PLift (chunk 4045452250573971945 121271461238060 6=true) := ⟨ by decide +kernel⟩
def f215_34382 : PLift (chunk 4169634226881745385 121271461238060 7=true) := ⟨ by decide +kernel⟩
def f215_36430 : PLift (chunk 4417998179497292265 121271461238060 10=true) := ⟨ by decide +kernel⟩
def sm215 : PLift (Small 215 1) := ⟨ wide 215 28 2810108 1827037 52814 (by decide +kernel)
  (link (cert f215_0.down) (link (cert f215_16384.down) (link (link (link (link (overlapCover (k:=14) (cert f215_32768.down) (cert f215_32782.down) (by decide)) (cert f215_32846.down)) (cert f215_33358.down)) (cert f215_34382.down)) (cert f215_36430.down))))⟩
def f217_0 : PLift (chunk 84527417369311 131142394129530 10=true) := ⟨ by decide +kernel⟩
def f217_16384 : PLift (chunk 2148721512835588831 131142394129530 0=true) := ⟨ by decide +kernel⟩
def f217_16391 : PLift (chunk 2149639509594495541 131142394129530 2=true) := ⟨ by decide +kernel⟩
def f217_16455 : PLift (chunk 2158032622818785461 131142394129530 3=true) := ⟨ by decide +kernel⟩
def f217_16583 : PLift (chunk 2174818849267365301 131142394129530 5=true) := ⟨ by decide +kernel⟩
def f217_17095 : PLift (chunk 2241963755061684661 131142394129530 6=true) := ⟨ by decide +kernel⟩
def f217_18119 : PLift (chunk 2376253566650323381 131142394129530 7=true) := ⟨ by decide +kernel⟩
def f217_20167 : PLift (chunk 2644833189827600821 131142394129530 8=true) := ⟨ by decide +kernel⟩
def f217_24263 : PLift (chunk 3181992436182155701 131142394129530 9=true) := ⟨ by decide +kernel⟩
def f217_32455 : PLift (chunk 4256310928891265461 131142394129530 10=true) := ⟨ by decide +kernel⟩
def sm217 : PLift (Small 217 1) := ⟨ wide 217 15 3010830 1940621 48839 (by decide +kernel)
  (link (cert f217_0.down) (link (link (link (link (link (link (link (overlapCover (k:=7) (cert f217_16384.down) (cert f217_16391.down) (by decide)) (cert f217_16455.down)) (cert f217_16583.down)) (cert f217_17095.down)) (cert f217_18119.down)) (cert f217_20167.down)) (cert f217_24263.down)) (cert f217_32455.down)))⟩
def f221_0 : PLift (chunk 73044903597601 106847812359912 10=true) := ⟨ by decide +kernel⟩
def f221_16384 : PLift (chunk 1750667602608395809 106847812359912 10=true) := ⟨ by decide +kernel⟩
def f221_32768 : PLift (chunk 3501262160313194017 106847812359912 0=true) := ⟨ by decide +kernel⟩
def f221_32776 : PLift (chunk 3502116942812073313 106847812359912 1=true) := ⟨ by decide +kernel⟩
def f221_32808 : PLift (chunk 3505536072807590497 106847812359912 5=true) := ⟨ by decide +kernel⟩
def f221_33320 : PLift (chunk 3560242152735865441 106847812359912 7=true) := ⟨ by decide +kernel⟩
def f221_35368 : PLift (chunk 3779066472448965217 106847812359912 9=true) := ⟨ by decide +kernel⟩
def f221_43560 : PLift (chunk 4654363751301364321 106847812359912 10=true) := ⟨ by decide +kernel⟩
def sm221 : PLift (Small 221 1) := ⟨ wide 221 24 2408664 1646647 59944 (by decide +kernel)
  (link (cert f221_0.down) (link (cert f221_16384.down) (link (link (link (link (overlapCover (k:=8) (cert f221_32768.down) (cert f221_32776.down) (by decide)) (cert f221_32808.down)) (cert f221_33320.down)) (cert f221_35368.down)) (cert f221_43560.down))))⟩
def f223_0 : PLift (chunk 140892458655705 332428846071506 0=true) := ⟨ by decide +kernel⟩
def f223_3 : PLift (chunk 1138178996870223 332428846071506 2=true) := ⟨ by decide +kernel⟩
def f223_67 : PLift (chunk 22413625145446607 332428846071506 4=true) := ⟨ by decide +kernel⟩
def f223_323 : PLift (chunk 107515409739752143 332428846071506 5=true) := ⟨ by decide +kernel⟩
def f223_835 : PLift (chunk 277718978928363215 332428846071506 7=true) := ⟨ by decide +kernel⟩
def f223_2883 : PLift (chunk 958533255682807503 332428846071506 10=true) := ⟨ by decide +kernel⟩
def sm223 : PLift (Small 223 1) := ⟨ wide 223 37 7426714 3147645 19267 (by decide +kernel)
  (link (link (link (link (overlapCover (k:=3) (cert f223_0.down) (cert f223_3.down) (by decide)) (cert f223_67.down)) (cert f223_323.down)) (cert f223_835.down)) (cert f223_2883.down))⟩
def f229_0 : PLift (chunk 201649057840753 350599420496212 0=true) := ⟨ by decide +kernel⟩
def f229_12 : PLift (chunk 4408842103795297 350599420496212 0=true) := ⟨ by decide +kernel⟩
def f229_28 : PLift (chunk 10018432831734689 350599420496212 2=true) := ⟨ by decide +kernel⟩
def f229_92 : PLift (chunk 32456795743492257 350599420496212 4=true) := ⟨ by decide +kernel⟩
def f229_348 : PLift (chunk 122210247390522529 350599420496212 5=true) := ⟨ by decide +kernel⟩
def f229_860 : PLift (chunk 301717150684583073 350599420496212 6=true) := ⟨ by decide +kernel⟩
def f229_1884 : PLift (chunk 660730957272704161 350599420496212 10=true) := ⟨ by decide +kernel⟩
def sm229 : PLift (Small 229 1) := ⟨ wide 229 76 7627436 4386959 18268 (by decide +kernel)
  (link (link (link (link (link (overlapCover (k:=12) (cert f229_0.down) (cert f229_12.down) (by decide)) (cert f229_28.down)) (cert f229_92.down)) (cert f229_348.down)) (cert f229_860.down)) (cert f229_1884.down))⟩
def f233_0 : PLift (chunk 53826801600739 272236300194542 0=true) := ⟨ by decide +kernel⟩
def f233_7 : PLift (chunk 1959480902962533 272236300194542 1=true) := ⟨ by decide +kernel⟩
def f233_39 : PLift (chunk 10671042509187877 272236300194542 2=true) := ⟨ by decide +kernel⟩
def f233_103 : PLift (chunk 28094165721638565 272236300194542 3=true) := ⟨ by decide +kernel⟩
def f233_231 : PLift (chunk 62940412146539941 272236300194542 4=true) := ⟨ by decide +kernel⟩
def f233_487 : PLift (chunk 132632904996342693 272236300194542 5=true) := ⟨ by decide +kernel⟩
def f233_999 : PLift (chunk 272017890695948197 272236300194542 7=true) := ⟨ by decide +kernel⟩
def f233_3047 : PLift (chunk 829557833494370213 272236300194542 8=true) := ⟨ by decide +kernel⟩
def f233_7143 : PLift (chunk 1944637719091214245 272236300194542 10=true) := ⟨ by decide +kernel⟩
def sm233 : PLift (Small 233 1) := ⟨ wide 233 29 5820938 1150921 23527 (by decide +kernel)
  (link (link (link (link (link (link (link (overlapCover (k:=7) (cert f233_0.down) (cert f233_7.down) (by decide)) (cert f233_39.down)) (cert f233_103.down)) (cert f233_231.down)) (cert f233_487.down)) (cert f233_999.down)) (cert f233_3047.down)) (cert f233_7143.down))⟩
def f241_0 : PLift (chunk 31949591151481 116517297641352 10=true) := ⟨ by decide +kernel⟩
def f241_16384 : PLift (chunk 1909051354147062649 116517297641352 10=true) := ⟨ by decide +kernel⟩
def f241_32768 : PLift (chunk 3818070758702973817 116517297641352 0=true) := ⟨ by decide +kernel⟩
def f241_32778 : PLift (chunk 3819235931679387337 116517297641352 0=true) := ⟨ by decide +kernel⟩
def f241_32794 : PLift (chunk 3821100208441648969 116517297641352 1=true) := ⟨ by decide +kernel⟩
def f241_32826 : PLift (chunk 3824828761966172233 116517297641352 3=true) := ⟨ by decide +kernel⟩
def f241_32954 : PLift (chunk 3839742976064265289 116517297641352 5=true) := ⟨ by decide +kernel⟩
def f241_33466 : PLift (chunk 3899399832456637513 116517297641352 6=true) := ⟨ by decide +kernel⟩
def f241_34490 : PLift (chunk 4018713545241381961 116517297641352 8=true) := ⟨ by decide +kernel⟩
def f241_38586 : PLift (chunk 4495968396380359753 116517297641352 10=true) := ⟨ by decide +kernel⟩
def sm241 : PLift (Small 241 1) := ⟨ wide 241 24 2408664 660467 54970 (by decide +kernel)
  (link (cert f241_0.down) (link (cert f241_16384.down) (link (link (link (link (link (link (overlapCover (k:=10) (cert f241_32768.down) (cert f241_32778.down) (by decide)) (cert f241_32794.down)) (cert f241_32826.down)) (cert f241_32954.down)) (cert f241_33466.down)) (cert f241_34490.down)) (cert f241_38586.down))))⟩
def f247_0 : PLift (chunk 154752054225769 179127214838676 10=true) := ⟨ by decide +kernel⟩
def f247_16384 : PLift (chunk 2934975039971093353 179127214838676 0=true) := ⟨ by decide +kernel⟩
def f247_16396 : PLift (chunk 2937124566549157465 179127214838676 1=true) := ⟨ by decide +kernel⟩
def f247_16428 : PLift (chunk 2942856637423995097 179127214838676 3=true) := ⟨ by decide +kernel⟩
def f247_16556 : PLift (chunk 2965784920923345625 179127214838676 4=true) := ⟨ by decide +kernel⟩
def f247_16812 : PLift (chunk 3011641487922046681 179127214838676 5=true) := ⟨ by decide +kernel⟩
def f247_17324 : PLift (chunk 3103354621919448793 179127214838676 7=true) := ⟨ by decide +kernel⟩
def f247_19372 : PLift (chunk 3470207157909057241 179127214838676 10=true) := ⟨ by decide +kernel⟩
def sm247 : PLift (Small 247 1) := ⟨ wide 247 36 3612996 3121349 35756 (by decide +kernel)
  (link (cert f247_0.down) (link (link (link (link (link (overlapCover (k:=12) (cert f247_16384.down) (cert f247_16396.down) (by decide)) (cert f247_16428.down)) (cert f247_16556.down)) (cert f247_16812.down)) (cert f247_17324.down)) (cert f247_19372.down)))⟩
def f251_0 : PLift (chunk 118370615854351 252816750587650 0=true) := ⟨ by decide +kernel⟩
def f251_6 : PLift (chunk 1635271119380251 252816750587650 0=true) := ⟨ by decide +kernel⟩
def f251_22 : PLift (chunk 5680339128782651 252816750587650 1=true) := ⟨ by decide +kernel⟩
def f251_54 : PLift (chunk 13770475147587451 252816750587650 2=true) := ⟨ by decide +kernel⟩
def f251_118 : PLift (chunk 29950747185197051 252816750587650 3=true) := ⟨ by decide +kernel⟩
def f251_246 : PLift (chunk 62311291260416251 252816750587650 5=true) := ⟨ by decide +kernel⟩
def f251_758 : PLift (chunk 191753467561293051 252816750587650 9=true) := ⟨ by decide +kernel⟩
def f251_8950 : PLift (chunk 2262828288375321851 252816750587650 10=true) := ⟨ by decide +kernel⟩
def sm251 : PLift (Small 251 1) := ⟨ wide 251 50 5018050 2349487 25334 (by decide +kernel)
  (link (link (link (link (link (link (overlapCover (k:=6) (cert f251_0.down) (cert f251_6.down) (by decide)) (cert f251_22.down)) (cert f251_54.down)) (cert f251_118.down)) (cert f251_246.down)) (cert f251_758.down)) (cert f251_8950.down))⟩
def f255_0 : PLift (chunk 12771778676625 41095312446120 10=true) := ⟨ by decide +kernel⟩
def f255_16384 : PLift (chunk 673318370895906705 41095312446120 10=true) := ⟨ by decide +kernel⟩
def f255_32768 : PLift (chunk 1346623970013136785 41095312446120 10=true) := ⟨ by decide +kernel⟩
def f255_49152 : PLift (chunk 2019929569130366865 41095312446120 10=true) := ⟨ by decide +kernel⟩
def f255_65536 : PLift (chunk 2693235168247596945 41095312446120 10=true) := ⟨ by decide +kernel⟩
def f255_81920 : PLift (chunk 3366540767364827025 41095312446120 10=true) := ⟨ by decide +kernel⟩
def f255_98304 : PLift (chunk 4039846366482057105 41095312446120 10=true) := ⟨ by decide +kernel⟩
def f255_114688 : PLift (chunk 4713151965599287185 41095312446120 10=true) := ⟨ by decide +kernel⟩
def f255_131072 : PLift (chunk 5386457564716517265 41095312446120 0=true) := ⟨ by decide +kernel⟩
def f255_131087 : PLift (chunk 5387073994403209065 41095312446120 2=true) := ⟨ by decide +kernel⟩
def f255_131151 : PLift (chunk 5389704094399760745 41095312446120 3=true) := ⟨ by decide +kernel⟩
def f255_131279 : PLift (chunk 5394964294392864105 41095312446120 9=true) := ⟨ by decide +kernel⟩
def f255_139471 : PLift (chunk 5731617093951479145 41095312446120 10=true) := ⟨ by decide +kernel⟩
def sm255 : PLift (Small 255 1) := ⟨ wide 255 8 802888 249525 155855 (by decide +kernel)
  (link (link (link (cert f255_0.down) (cert f255_16384.down)) (link (cert f255_32768.down) (cert f255_49152.down))) (link (link (cert f255_65536.down) (cert f255_81920.down)) (link (cert f255_98304.down) (link (cert f255_114688.down) (link (link (link (overlapCover (k:=15) (cert f255_131072.down) (cert f255_131087.down) (by decide)) (cert f255_131151.down)) (cert f255_131279.down)) (cert f255_139471.down))))))⟩
def f257_0 : PLift (chunk 37267808056273 82835257244336 10=true) := ⟨ by decide +kernel⟩
def f257_16384 : PLift (chunk 1357210122499257297 82835257244336 10=true) := ⟨ by decide +kernel⟩
def f257_32768 : PLift (chunk 2714382977190458321 82835257244336 10=true) := ⟨ by decide +kernel⟩
def f257_49152 : PLift (chunk 4071555831881659345 82835257244336 0=true) := ⟨ by decide +kernel⟩
def f257_49161 : PLift (chunk 4072301349196858369 82835257244336 5=true) := ⟨ by decide +kernel⟩
def f257_49673 : PLift (chunk 4114713000905958401 82835257244336 6=true) := ⟨ by decide +kernel⟩
def f257_50697 : PLift (chunk 4199536304324158465 82835257244336 7=true) := ⟨ by decide +kernel⟩
def f257_52745 : PLift (chunk 4369182911160558593 82835257244336 9=true) := ⟨ by decide +kernel⟩
def f257_60937 : PLift (chunk 5047769338506159105 82835257244336 10=true) := ⟨ by decide +kernel⟩
def sm257 : PLift (Small 257 1) := ⟨ wide 257 16 1605776 722443 77321 (by decide +kernel)
  (link (link (cert f257_0.down) (cert f257_16384.down)) (link (cert f257_32768.down) (link (link (link (link (overlapCover (k:=9) (cert f257_49152.down) (cert f257_49161.down) (by decide)) (cert f257_49673.down)) (cert f257_50697.down)) (cert f257_52745.down)) (cert f257_60937.down))))⟩
def f259_0 : PLift (chunk 27840059906869 187829751591972 10=true) := ⟨ by decide +kernel⟩
def f259_16384 : PLift (chunk 3077430490142776117 187829751591972 0=true) := ⟨ by decide +kernel⟩
def f259_16388 : PLift (chunk 3078181809149144005 187829751591972 0=true) := ⟨ by decide +kernel⟩
def f259_16404 : PLift (chunk 3081187085174615557 187829751591972 1=true) := ⟨ by decide +kernel⟩
def f259_16436 : PLift (chunk 3087197637225558661 187829751591972 4=true) := ⟨ by decide +kernel⟩
def f259_16692 : PLift (chunk 3135282053633103493 187829751591972 6=true) := ⟨ by decide +kernel⟩
def f259_17716 : PLift (chunk 3327619719263282821 187829751591972 10=true) := ⟨ by decide +kernel⟩
def sm259 : PLift (Small 259 1) := ⟨ wide 259 36 3612996 535517 34100 (by decide +kernel)
  (link (cert f259_0.down) (link (link (link (link (overlapCover (k:=4) (cert f259_16384.down) (cert f259_16388.down) (by decide)) (cert f259_16404.down)) (cert f259_16436.down)) (cert f259_16692.down)) (cert f259_17716.down)))⟩
def f287_0 : PLift (chunk 181826613013801 346892784471660 1=true) := ⟨ by decide +kernel⟩
def f287_32 : PLift (chunk 11282395716106921 346892784471660 7=true) := ⟨ by decide +kernel⟩
def f287_2080 : PLift (chunk 721718818314066601 346892784471660 10=true) := ⟨ by decide +kernel⟩
def sm287 : PLift (Small 287 1) := ⟨ wide 287 60 6021660 3156301 18464 (by decide +kernel)
  (link (link (cert f287_0.down) (cert f287_32.down)) (cert f287_2080.down))⟩
def f331_0 : PLift (chunk 88153474349851 200037476759790 0=true) := ⟨ by decide +kernel⟩
def f331_3 : PLift (chunk 688265904629221 200037476759790 0=true) := ⟨ by decide +kernel⟩
def f331_19 : PLift (chunk 3888865532785861 200037476759790 4=true) := ⟨ by decide +kernel⟩
def f331_275 : PLift (chunk 55098459583292101 200037476759790 6=true) := ⟨ by decide +kernel⟩
def f331_1299 : PLift (chunk 259936835785317061 200037476759790 7=true) := ⟨ by decide +kernel⟩
def f331_3347 : PLift (chunk 669613588189366981 200037476759790 8=true) := ⟨ by decide +kernel⟩
def f331_7443 : PLift (chunk 1488967092997466821 200037476759790 9=true) := ⟨ by decide +kernel⟩
def f331_15635 : PLift (chunk 3127674102613666501 200037476759790 10=true) := ⟨ by decide +kernel⟩
def sm331 : PLift (Small 331 1) := ⟨ wide 331 30 3010830 1326827 32019 (by decide +kernel)
  (link (link (link (link (link (link (overlapCover (k:=3) (cert f331_0.down) (cert f331_3.down) (by decide)) (cert f331_19.down)) (cert f331_275.down)) (cert f331_1299.down)) (cert f331_3347.down)) (cert f331_7443.down)) (cert f331_15635.down))⟩
def f337_0 : PLift (chunk 247216507229539 285128947236462 0=true) := ⟨ by decide +kernel⟩
def f337_15 : PLift (chunk 4524150715776469 285128947236462 0=true) := ⟨ by decide +kernel⟩
def f337_31 : PLift (chunk 9086213871559861 285128947236462 1=true) := ⟨ by decide +kernel⟩
def f337_63 : PLift (chunk 18210340183126645 285128947236462 3=true) := ⟨ by decide +kernel⟩
def f337_191 : PLift (chunk 54706845429393781 285128947236462 4=true) := ⟨ by decide +kernel⟩
def f337_447 : PLift (chunk 127699855921928053 285128947236462 5=true) := ⟨ by decide +kernel⟩
def f337_959 : PLift (chunk 273685876906996597 285128947236462 6=true) := ⟨ by decide +kernel⟩
def f337_1983 : PLift (chunk 565657918877133685 285128947236462 8=true) := ⟨ by decide +kernel⟩
def f337_6079 : PLift (chunk 1733546086757682037 285128947236462 10=true) := ⟨ by decide +kernel⟩
def sm337 : PLift (Small 337 1) := ⟨ wide 337 21 4215162 3654689 22463 (by decide +kernel)
  (link (link (link (link (link (link (link (overlapCover (k:=15) (cert f337_0.down) (cert f337_15.down) (by decide)) (cert f337_31.down)) (cert f337_63.down)) (cert f337_191.down)) (cert f337_447.down)) (cert f337_959.down)) (cert f337_1983.down)) (cert f337_6079.down))⟩
def f341_0 : PLift (chunk 47058161903731 68693635020230 10=true) := ⟨ by decide +kernel⟩
def f341_16384 : PLift (chunk 1125523574333352051 68693635020230 10=true) := ⟨ by decide +kernel⟩
def f341_32768 : PLift (chunk 2251000090504800371 68693635020230 10=true) := ⟨ by decide +kernel⟩
def f341_49152 : PLift (chunk 3376476606676248691 68693635020230 10=true) := ⟨ by decide +kernel⟩
def f341_65536 : PLift (chunk 4501953122847697011 68693635020230 0=true) := ⟨ by decide +kernel⟩
def f341_65542 : PLift (chunk 4502365284657818391 68693635020230 0=true) := ⟨ by decide +kernel⟩
def f341_65558 : PLift (chunk 4503464382818142071 68693635020230 1=true) := ⟨ by decide +kernel⟩
def f341_65590 : PLift (chunk 4505662579138789431 68693635020230 6=true) := ⟨ by decide +kernel⟩
def f341_66614 : PLift (chunk 4576004861399504951 68693635020230 7=true) := ⟨ by decide +kernel⟩
def f341_68662 : PLift (chunk 4716689425920935991 68693635020230 9=true) := ⟨ by decide +kernel⟩
def f341_76854 : PLift (chunk 5279427684006660151 68693635020230 10=true) := ⟨ by decide +kernel⟩
def sm341 : PLift (Small 341 1) := ⟨ wide 341 10 1003610 687517 93238 (by decide +kernel)
  (link (link (cert f341_0.down) (cert f341_16384.down)) (link (cert f341_32768.down) (link (cert f341_49152.down) (link (link (link (link (link (overlapCover (k:=6) (cert f341_65536.down) (cert f341_65542.down) (by decide)) (cert f341_65558.down)) (cert f341_65590.down)) (cert f341_66614.down)) (cert f341_68662.down)) (cert f341_76854.down)))))⟩
def f345_0 : PLift (chunk 172318285820385 305797472025540 0=true) := ⟨ by decide +kernel⟩
def f345_1 : PLift (chunk 478115757845925 305797472025540 0=true) := ⟨ by decide +kernel⟩
def f345_17 : PLift (chunk 5370875310254565 305797472025540 2=true) := ⟨ by decide +kernel⟩
def f345_81 : PLift (chunk 24941913519889125 305797472025540 3=true) := ⟨ by decide +kernel⟩
def f345_209 : PLift (chunk 64083989939158245 305797472025540 4=true) := ⟨ by decide +kernel⟩
def f345_465 : PLift (chunk 142368142777696485 305797472025540 8=true) := ⟨ by decide +kernel⟩
def f345_4561 : PLift (chunk 1394914588194308325 305797472025540 10=true) := ⟨ by decide +kernel⟩
def sm345 : PLift (Small 345 1) := ⟨ wide 345 44 4415884 2488371 20945 (by decide +kernel)
  (link (link (link (link (link (overlapCover (k:=1) (cert f345_0.down) (cert f345_1.down) (by decide)) (cert f345_17.down)) (cert f345_81.down)) (cert f345_209.down)) (cert f345_465.down)) (cert f345_4561.down))⟩
def f397_0 : PLift (chunk 130658920066181 351888685200404 0=true) := ⟨ by decide +kernel⟩
def f397_10 : PLift (chunk 3649545772070221 351888685200404 0=true) := ⟨ by decide +kernel⟩
def f397_26 : PLift (chunk 9279764735276685 351888685200404 4=true) := ⟨ by decide +kernel⟩
def f397_282 : PLift (chunk 99363268146580109 351888685200404 5=true) := ⟨ by decide +kernel⟩
def f397_794 : PLift (chunk 279530274969186957 351888685200404 6=true) := ⟨ by decide +kernel⟩
def f397_1818 : PLift (chunk 639864288614400653 351888685200404 10=true) := ⟨ by decide +kernel⟩
def sm397 : PLift (Small 397 1) := ⟨ wide 397 44 4415884 1639651 18202 (by decide +kernel)
  (link (link (link (link (overlapCover (k:=10) (cert f397_0.down) (cert f397_10.down) (by decide)) (cert f397_26.down)) (cert f397_282.down)) (cert f397_794.down)) (cert f397_1818.down))⟩
def f435_0 : PLift (chunk 39362863200585 245363189016540 0=true) := ⟨ by decide +kernel⟩
def f435_8 : PLift (chunk 2002268375332905 245363189016540 0=true) := ⟨ by decide +kernel⟩
def f435_24 : PLift (chunk 5928079399597545 245363189016540 1=true) := ⟨ by decide +kernel⟩
def f435_56 : PLift (chunk 13779701448126825 245363189016540 2=true) := ⟨ by decide +kernel⟩
def f435_120 : PLift (chunk 29482945545185385 245363189016540 3=true) := ⟨ by decide +kernel⟩
def f435_248 : PLift (chunk 60889433739302505 245363189016540 4=true) := ⟨ by decide +kernel⟩
def f435_504 : PLift (chunk 123702410127536745 245363189016540 6=true) := ⟨ by decide +kernel⟩
def f435_1528 : PLift (chunk 374954315680473705 245363189016540 9=true) := ⟨ by decide +kernel⟩
def f435_9720 : PLift (chunk 2384969560103969385 245363189016540 10=true) := ⟨ by decide +kernel⟩
def sm435 : PLift (Small 435 1) := ⟨ wide 435 28 2810108 450817 26104 (by decide +kernel)
  (link (link (link (link (link (link (link (overlapCover (k:=8) (cert f435_0.down) (cert f435_8.down) (by decide)) (cert f435_24.down)) (cert f435_56.down)) (cert f435_120.down)) (cert f435_248.down)) (cert f435_504.down)) (cert f435_1528.down)) (cert f435_9720.down))⟩
def f451_0 : PLift (chunk 115751796923961 181705744247060 10=true) := ⟨ by decide +kernel⟩
def f451_16384 : PLift (chunk 2977182665540755001 181705744247060 0=true) := ⟨ by decide +kernel⟩
def f451_16385 : PLift (chunk 2977364371285002061 181705744247060 0=true) := ⟨ by decide +kernel⟩
def f451_16401 : PLift (chunk 2980271663192955021 181705744247060 1=true) := ⟨ by decide +kernel⟩
def f451_16433 : PLift (chunk 2986086247008860941 181705744247060 3=true) := ⟨ by decide +kernel⟩
def f451_16561 : PLift (chunk 3009344582272484621 181705744247060 4=true) := ⟨ by decide +kernel⟩
def f451_16817 : PLift (chunk 3055861252799731981 181705744247060 7=true) := ⟨ by decide +kernel⟩
def f451_18865 : PLift (chunk 3427994617017710861 181705744247060 10=true) := ⟨ by decide +kernel⟩
def sm451 : PLift (Small 451 1) := ⟨ wide 451 20 2007220 1278657 35249 (by decide +kernel)
  (link (cert f451_0.down) (link (link (link (link (link (overlapCover (k:=1) (cert f451_16384.down) (cert f451_16385.down) (by decide)) (cert f451_16401.down)) (cert f451_16433.down)) (cert f451_16561.down)) (cert f451_16817.down)) (cert f451_18865.down)))⟩
def f455_0 : PLift (chunk 66759738164665 109990395076380 10=true) := ⟨ by decide +kernel⟩
def f455_16384 : PLift (chunk 1802149392669574585 109990395076380 10=true) := ⟨ by decide +kernel⟩
def f455_32768 : PLift (chunk 3604232025600984505 109990395076380 0=true) := ⟨ by decide +kernel⟩
def f455_32775 : PLift (chunk 3605001958366519165 109990395076380 0=true) := ⟨ by decide +kernel⟩
def f455_32791 : PLift (chunk 3606761804687741245 109990395076380 1=true) := ⟨ by decide +kernel⟩
def f455_32823 : PLift (chunk 3610281497330185405 109990395076380 2=true) := ⟨ by decide +kernel⟩
def f455_32887 : PLift (chunk 3617320882615073725 109990395076380 4=true) := ⟨ by decide +kernel⟩
def f455_33143 : PLift (chunk 3645478423754627005 109990395076380 5=true) := ⟨ by decide +kernel⟩
def f455_33655 : PLift (chunk 3701793506033733565 109990395076380 9=true) := ⟨ by decide +kernel⟩
def f455_41847 : PLift (chunk 4602834822499438525 109990395076380 10=true) := ⟨ by decide +kernel⟩
def sm455 : PLift (Small 455 1) := ⟨ wide 455 12 1204332 730981 58231 (by decide +kernel)
  (link (cert f455_0.down) (link (cert f455_16384.down) (link (link (link (link (link (link (overlapCover (k:=7) (cert f455_32768.down) (cert f455_32775.down) (by decide)) (cert f455_32791.down)) (cert f455_32823.down)) (cert f455_32887.down)) (cert f455_33143.down)) (cert f455_33655.down)) (cert f455_41847.down))))⟩
def f481_0 : PLift (chunk 296168276466829 348826681527948 0=true) := ⟨ by decide +kernel⟩
def f481_9 : PLift (chunk 3435608410218361 348826681527948 0=true) := ⟨ by decide +kernel⟩
def f481_25 : PLift (chunk 9016835314665529 348826681527948 1=true) := ⟨ by decide +kernel⟩
def f481_57 : PLift (chunk 20179289123559865 348826681527948 3=true) := ⟨ by decide +kernel⟩
def f481_185 : PLift (chunk 64829104359137209 348826681527948 4=true) := ⟨ by decide +kernel⟩
def f481_441 : PLift (chunk 154128734830291897 348826681527948 5=true) := ⟨ by decide +kernel⟩
def f481_953 : PLift (chunk 332727995772601273 348826681527948 6=true) := ⟨ by decide +kernel⟩
def f481_1977 : PLift (chunk 689926517657220025 348826681527948 10=true) := ⟨ by decide +kernel⟩
def sm481 : PLift (Small 481 1) := ⟨ wide 481 36 3612996 3067583 18361 (by decide +kernel)
  (link (link (link (link (link (link (overlapCover (k:=9) (cert f481_0.down) (cert f481_9.down) (by decide)) (cert f481_25.down)) (cert f481_57.down)) (cert f481_185.down)) (cert f481_441.down)) (cert f481_953.down)) (cert f481_1977.down))⟩
def f595_0 : PLift (chunk 286740528317425 287667187122840 0=true) := ⟨ by decide +kernel⟩
def f595_8 : PLift (chunk 2588078025300145 287667187122840 0=true) := ⟨ by decide +kernel⟩
def f595_24 : PLift (chunk 7190753019265585 287667187122840 1=true) := ⟨ by decide +kernel⟩
def f595_56 : PLift (chunk 16396103007196465 287667187122840 2=true) := ⟨ by decide +kernel⟩
def f595_120 : PLift (chunk 34806802983058225 287667187122840 3=true) := ⟨ by decide +kernel⟩
def f595_248 : PLift (chunk 71628202934781745 287667187122840 5=true) := ⟨ by decide +kernel⟩
def f595_760 : PLift (chunk 218913802741675825 287667187122840 6=true) := ⟨ by decide +kernel⟩
def f595_1784 : PLift (chunk 513485002355463985 287667187122840 8=true) := ⟨ by decide +kernel⟩
def f595_5880 : PLift (chunk 1691769800810616625 287667187122840 10=true) := ⟨ by decide +kernel⟩
def sm595 : PLift (Small 595 1) := ⟨ wide 595 24 2408664 2400905 22264 (by decide +kernel)
  (link (link (link (link (link (link (link (overlapCover (k:=8) (cert f595_0.down) (cert f595_8.down) (by decide)) (cert f595_24.down)) (cert f595_56.down)) (cert f595_120.down)) (cert f595_248.down)) (cert f595_760.down)) (cert f595_1784.down)) (cert f595_5880.down))⟩
def f645_0 : PLift (chunk 200118056004525 363814383714180 0=true) := ⟨ by decide +kernel⟩
def f645_5 : PLift (chunk 2019189974575425 363814383714180 2=true) := ⟨ by decide +kernel⟩
def f645_69 : PLift (chunk 25303310532282945 363814383714180 3=true) := ⟨ by decide +kernel⟩
def f645_197 : PLift (chunk 71871551647697985 363814383714180 6=true) := ⟨ by decide +kernel⟩
def f645_1221 : PLift (chunk 444417480571018305 363814383714180 10=true) := ⟨ by decide +kernel⟩
def sm645 : PLift (Small 645 1) := ⟨ wide 645 28 2810108 1545715 17605 (by decide +kernel)
  (link (link (link (overlapCover (k:=5) (cert f645_0.down) (cert f645_5.down) (by decide)) (cert f645_69.down)) (cert f645_197.down)) (cert f645_1221.down))⟩
def f683_0 : PLift (chunk 224614085384173 302695178831078 0=true) := ⟨ by decide +kernel⟩
def f683_7 : PLift (chunk 2343480337201719 302695178831078 1=true) := ⟨ by decide +kernel⟩
def f683_39 : PLift (chunk 12029726059796215 302695178831078 3=true) := ⟨ by decide +kernel⟩
def f683_167 : PLift (chunk 50774708950174199 302695178831078 5=true) := ⟨ by decide +kernel⟩
def f683_679 : PLift (chunk 205754640511686135 302695178831078 8=true) := ⟨ by decide +kernel⟩
def f683_4775 : PLift (chunk 1445594093003781623 302695178831078 10=true) := ⟨ by decide +kernel⟩
def sm683 : PLift (Small 683 1) := ⟨ wide 683 22 2207942 1638397 21159 (by decide +kernel)
  (link (link (link (link (overlapCover (k:=7) (cert f683_0.down) (cert f683_7.down) (by decide)) (cert f683_39.down)) (cert f683_167.down)) (cert f683_679.down)) (cert f683_4775.down))⟩
def f1023_0 : PLift (chunk 115751796923961 206080905060690 0=true) := ⟨ by decide +kernel⟩
def f1023_7 : PLift (chunk 1558318132348791 206080905060690 1=true) := ⟨ by decide +kernel⟩
def f1023_39 : PLift (chunk 8152907094290871 206080905060690 2=true) := ⟨ by decide +kernel⟩
def f1023_103 : PLift (chunk 21342085018175031 206080905060690 4=true) := ⟨ by decide +kernel⟩
def f1023_359 : PLift (chunk 74098796713711671 206080905060690 7=true) := ⟨ by decide +kernel⟩
def f1023_2407 : PLift (chunk 496152490278004791 206080905060690 8=true) := ⟨ by decide +kernel⟩
def f1023_6503 : PLift (chunk 1340259877406591031 206080905060690 9=true) := ⟨ by decide +kernel⟩
def f1023_14695 : PLift (chunk 3028474651663763511 206080905060690 10=true) := ⟨ by decide +kernel⟩
def sm1023 : PLift (Small 1023 1) := ⟨ wide 1023 10 1003610 563709 31079 (by decide +kernel)
  (link (link (link (link (link (link (overlapCover (k:=7) (cert f1023_0.down) (cert f1023_7.down) (by decide)) (cert f1023_39.down)) (cert f1023_103.down)) (cert f1023_359.down)) (cert f1023_2407.down)) (cert f1023_6503.down)) (cert f1023_14695.down))⟩
set_option maxHeartbeats 4000000 in
def seg53 : PLift (Small 53 32) := ⟨
  (together (together (together (together (together sm53.down (oneCase 55 20 (by decide +kernel))) (together (oneCase 57 18 (by decide +kernel)) sm59.down)) (together (together sm61.down (oneCase 63 6 (by decide +kernel))) (together sm65.down sm67.down))) (together (together (together sm69.down sm71.down) (together sm73.down (oneCase 75 20 (by decide +kernel)))) (together (together sm77.down sm79.down) (together (oneCase 81 54 (by decide +kernel)) sm83.down)))) (together (together (together (together sm85.down sm87.down) (together sm89.down sm91.down)) (together (together sm93.down sm95.down) (together sm97.down (oneCase 99 30 (by decide +kernel))))) (together (together (together sm101.down sm103.down) (together (oneCase 105 12 (by decide +kernel)) sm107.down)) (together (together sm109.down (oneCase 111 36 (by decide +kernel))) (together sm113.down sm115.down)))))⟩
set_option maxHeartbeats 4000000 in
def seg117 : PLift (Small 117 32) := ⟨
  (together (together (together (together (together (oneCase 117 12 (by decide +kernel)) sm119.down) (together (oneCase 121 110 (by decide +kernel)) sm123.down)) (together (together (oneCase 125 100 (by decide +kernel)) sm127.down) (together sm129.down sm131.down))) (together (together (together sm133.down (oneCase 135 36 (by decide +kernel))) (together sm137.down sm139.down)) (together (together sm141.down sm143.down) (together sm145.down (oneCase 147 42 (by decide +kernel)))))) (together (together (together (together (oneCase 149 148 (by decide +kernel)) sm151.down) (together (oneCase 153 24 (by decide +kernel)) (oneCase 155 20 (by decide +kernel)))) (together (together sm157.down (oneCase 159 1 (by decide +kernel))) (together sm161.down (oneCase 163 162 (by decide +kernel))))) (together (together (together (oneCase 165 20 (by decide +kernel)) (oneCase 167 83 (by decide +kernel))) (together (oneCase 169 156 (by decide +kernel)) (oneCase 171 18 (by decide +kernel)))) (together (together (oneCase 173 172 (by decide +kernel)) (oneCase 175 60 (by decide +kernel))) (together (oneCase 177 1 (by decide +kernel)) (oneCase 179 178 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg181 : PLift (Small 181 32) := ⟨
  (together (together (together (together (together (oneCase 181 180 (by decide +kernel)) (oneCase 183 1 (by decide +kernel))) (together sm185.down sm187.down)) (together (together (oneCase 189 18 (by decide +kernel)) (oneCase 191 95 (by decide +kernel))) (together sm193.down (oneCase 195 12 (by decide +kernel))))) (together (together (together (oneCase 197 196 (by decide +kernel)) (oneCase 199 99 (by decide +kernel))) (together (oneCase 201 1 (by decide +kernel)) (oneCase 203 84 (by decide +kernel)))) (together (together (oneCase 205 20 (by decide +kernel)) (oneCase 207 66 (by decide +kernel))) (together sm209.down (oneCase 211 210 (by decide +kernel)))))) (together (together (together (together (oneCase 213 1 (by decide +kernel)) sm215.down) (together sm217.down (oneCase 219 1 (by decide +kernel)))) (together (together sm221.down sm223.down) (together (oneCase 225 60 (by decide +kernel)) (oneCase 227 226 (by decide +kernel))))) (together (together (together sm229.down (oneCase 231 30 (by decide +kernel))) (together sm233.down (oneCase 235 92 (by decide +kernel)))) (together (together (oneCase 237 1 (by decide +kernel)) (oneCase 239 119 (by decide +kernel))) (together sm241.down (oneCase 243 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg245 : PLift (Small 245 32) := ⟨
  (together (together (together (together (together (oneCase 245 84 (by decide +kernel)) sm247.down) (together (oneCase 249 1 (by decide +kernel)) sm251.down)) (together (together (oneCase 253 110 (by decide +kernel)) sm255.down) (together sm257.down sm259.down))) (together (together (together (oneCase 261 84 (by decide +kernel)) (oneCase 263 131 (by decide +kernel))) (together (oneCase 265 1 (by decide +kernel)) (oneCase 267 1 (by decide +kernel)))) (together (together (oneCase 269 268 (by decide +kernel)) (oneCase 271 135 (by decide +kernel))) (together (oneCase 273 12 (by decide +kernel)) (oneCase 275 20 (by decide +kernel)))))) (together (together (together (together (oneCase 277 92 (by decide +kernel)) (oneCase 279 30 (by decide +kernel))) (together (oneCase 281 70 (by decide +kernel)) (oneCase 283 94 (by decide +kernel)))) (together (together (oneCase 285 36 (by decide +kernel)) sm287.down) (together (oneCase 289 136 (by decide +kernel)) (oneCase 291 1 (by decide +kernel))))) (together (together (together (oneCase 293 292 (by decide +kernel)) (oneCase 295 1 (by decide +kernel))) (together (oneCase 297 90 (by decide +kernel)) (oneCase 299 132 (by decide +kernel)))) (together (together (oneCase 301 42 (by decide +kernel)) (oneCase 303 1 (by decide +kernel))) (together (oneCase 305 1 (by decide +kernel)) (oneCase 307 102 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg309 : PLift (Small 309 32) := ⟨
  (together (together (together (together (together (oneCase 309 1 (by decide +kernel)) (oneCase 311 155 (by decide +kernel))) (together (oneCase 313 156 (by decide +kernel)) (oneCase 315 12 (by decide +kernel)))) (together (together (oneCase 317 316 (by decide +kernel)) (oneCase 319 140 (by decide +kernel))) (together (oneCase 321 1 (by decide +kernel)) (oneCase 323 72 (by decide +kernel))))) (together (together (together (oneCase 325 60 (by decide +kernel)) (oneCase 327 1 (by decide +kernel))) (together (oneCase 329 69 (by decide +kernel)) sm331.down)) (together (together (oneCase 333 36 (by decide +kernel)) (oneCase 335 1 (by decide +kernel))) (together sm337.down (oneCase 339 1 (by decide +kernel)))))) (together (together (together (together sm341.down (oneCase 343 147 (by decide +kernel))) (together sm345.down (oneCase 347 346 (by decide +kernel)))) (together (together (oneCase 349 348 (by decide +kernel)) (oneCase 351 36 (by decide +kernel))) (together (oneCase 353 88 (by decide +kernel)) (oneCase 355 1 (by decide +kernel))))) (together (together (together (oneCase 357 24 (by decide +kernel)) (oneCase 359 179 (by decide +kernel))) (together (oneCase 361 342 (by decide +kernel)) (oneCase 363 110 (by decide +kernel)))) (together (together (oneCase 365 1 (by decide +kernel)) (oneCase 367 183 (by decide +kernel))) (together (oneCase 369 60 (by decide +kernel)) (oneCase 371 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg373 : PLift (Small 373 32) := ⟨
  (together (together (together (together (together (oneCase 373 372 (by decide +kernel)) (oneCase 375 1 (by decide +kernel))) (together (oneCase 377 84 (by decide +kernel)) (oneCase 379 378 (by decide +kernel)))) (together (together (oneCase 381 1 (by decide +kernel)) (oneCase 383 191 (by decide +kernel))) (together (oneCase 385 60 (by decide +kernel)) (oneCase 387 42 (by decide +kernel))))) (together (together (together (oneCase 389 388 (by decide +kernel)) (oneCase 391 88 (by decide +kernel))) (together (oneCase 393 1 (by decide +kernel)) (oneCase 395 1 (by decide +kernel)))) (together (together sm397.down (oneCase 399 18 (by decide +kernel))) (together (oneCase 401 200 (by decide +kernel)) (oneCase 403 60 (by decide +kernel)))))) (together (together (together (together (oneCase 405 1 (by decide +kernel)) (oneCase 407 180 (by decide +kernel))) (together (oneCase 409 204 (by decide +kernel)) (oneCase 411 1 (by decide +kernel)))) (together (together (oneCase 413 1 (by decide +kernel)) (oneCase 415 1 (by decide +kernel))) (together (oneCase 417 1 (by decide +kernel)) (oneCase 419 418 (by decide +kernel))))) (together (together (together (oneCase 421 420 (by decide +kernel)) (oneCase 423 138 (by decide +kernel))) (together (oneCase 425 40 (by decide +kernel)) (oneCase 427 1 (by decide +kernel)))) (together (together (oneCase 429 60 (by decide +kernel)) (oneCase 431 43 (by decide +kernel))) (together (oneCase 433 72 (by decide +kernel)) sm435.down)))))⟩
set_option maxHeartbeats 4000000 in
def seg437 : PLift (Small 437 32) := ⟨
  (together (together (together (together (together (oneCase 437 198 (by decide +kernel)) (oneCase 439 73 (by decide +kernel))) (together (oneCase 441 1 (by decide +kernel)) (oneCase 443 442 (by decide +kernel)))) (together (together (oneCase 445 1 (by decide +kernel)) (oneCase 447 1 (by decide +kernel))) (together (oneCase 449 224 (by decide +kernel)) sm451.down))) (together (together (together (oneCase 453 1 (by decide +kernel)) sm455.down) (together (oneCase 457 76 (by decide +kernel)) (oneCase 459 72 (by decide +kernel)))) (together (together (oneCase 461 460 (by decide +kernel)) (oneCase 463 231 (by decide +kernel))) (together (oneCase 465 20 (by decide +kernel)) (oneCase 467 466 (by decide +kernel)))))) (together (together (together (together (oneCase 469 1 (by decide +kernel)) (oneCase 471 1 (by decide +kernel))) (together (oneCase 473 70 (by decide +kernel)) (oneCase 475 180 (by decide +kernel)))) (together (together (oneCase 477 1 (by decide +kernel)) (oneCase 479 239 (by decide +kernel))) (together sm481.down (oneCase 483 66 (by decide +kernel))))) (together (together (together (oneCase 485 1 (by decide +kernel)) (oneCase 487 243 (by decide +kernel))) (together (oneCase 489 1 (by decide +kernel)) (oneCase 491 490 (by decide +kernel)))) (together (together (oneCase 493 56 (by decide +kernel)) (oneCase 495 60 (by decide +kernel))) (together (oneCase 497 1 (by decide +kernel)) (oneCase 499 166 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg501 : PLift (Small 501 32) := ⟨
  (together (together (together (together (together (oneCase 501 1 (by decide +kernel)) (oneCase 503 251 (by decide +kernel))) (together (oneCase 505 1 (by decide +kernel)) (oneCase 507 156 (by decide +kernel)))) (together (together (oneCase 509 508 (by decide +kernel)) (oneCase 511 1 (by decide +kernel))) (together (oneCase 513 18 (by decide +kernel)) (oneCase 515 1 (by decide +kernel))))) (together (together (together (oneCase 517 230 (by decide +kernel)) (oneCase 519 1 (by decide +kernel))) (together (oneCase 521 260 (by decide +kernel)) (oneCase 523 522 (by decide +kernel)))) (together (together (oneCase 525 1 (by decide +kernel)) (oneCase 527 40 (by decide +kernel))) (together (oneCase 529 253 (by decide +kernel)) (oneCase 531 1 (by decide +kernel)))))) (together (together (together (together (oneCase 533 60 (by decide +kernel)) (oneCase 535 1 (by decide +kernel))) (together (oneCase 537 1 (by decide +kernel)) (oneCase 539 210 (by decide +kernel)))) (together (together (oneCase 541 540 (by decide +kernel)) (oneCase 543 1 (by decide +kernel))) (together (oneCase 545 1 (by decide +kernel)) (oneCase 547 546 (by decide +kernel))))) (together (together (together (oneCase 549 1 (by decide +kernel)) (oneCase 551 252 (by decide +kernel))) (together (oneCase 553 1 (by decide +kernel)) (oneCase 555 36 (by decide +kernel)))) (together (together (oneCase 557 556 (by decide +kernel)) (oneCase 559 84 (by decide +kernel))) (together (oneCase 561 40 (by decide +kernel)) (oneCase 563 562 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg565 : PLift (Small 565 32) := ⟨
  (together (together (together (together (together (oneCase 565 1 (by decide +kernel)) (oneCase 567 1 (by decide +kernel))) (together (oneCase 569 284 (by decide +kernel)) (oneCase 571 114 (by decide +kernel)))) (together (together (oneCase 573 1 (by decide +kernel)) (oneCase 575 220 (by decide +kernel))) (together (oneCase 577 144 (by decide +kernel)) (oneCase 579 1 (by decide +kernel))))) (together (together (together (oneCase 581 1 (by decide +kernel)) (oneCase 583 1 (by decide +kernel))) (together (oneCase 585 12 (by decide +kernel)) (oneCase 587 586 (by decide +kernel)))) (together (together (oneCase 589 90 (by decide +kernel)) (oneCase 591 1 (by decide +kernel))) (together (oneCase 593 148 (by decide +kernel)) sm595.down)))) (together (together (together (together (oneCase 597 1 (by decide +kernel)) (oneCase 599 299 (by decide +kernel))) (together (oneCase 601 25 (by decide +kernel)) (oneCase 603 1 (by decide +kernel)))) (together (together (oneCase 605 1 (by decide +kernel)) (oneCase 607 303 (by decide +kernel))) (together (oneCase 609 84 (by decide +kernel)) (oneCase 611 276 (by decide +kernel))))) (together (together (together (oneCase 613 612 (by decide +kernel)) (oneCase 615 20 (by decide +kernel))) (together (oneCase 617 154 (by decide +kernel)) (oneCase 619 618 (by decide +kernel)))) (together (together (oneCase 621 198 (by decide +kernel)) (oneCase 623 1 (by decide +kernel))) (together (oneCase 625 1 (by decide +kernel)) (oneCase 627 90 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg629 : PLift (Small 629 32) := ⟨
  (together (together (together (together (together (oneCase 629 72 (by decide +kernel)) (oneCase 631 45 (by decide +kernel))) (together (oneCase 633 1 (by decide +kernel)) (oneCase 635 1 (by decide +kernel)))) (together (together (oneCase 637 84 (by decide +kernel)) (oneCase 639 1 (by decide +kernel))) (together (oneCase 641 64 (by decide +kernel)) (oneCase 643 214 (by decide +kernel))))) (together (together (together sm645.down (oneCase 647 323 (by decide +kernel))) (together (oneCase 649 1 (by decide +kernel)) (oneCase 651 30 (by decide +kernel)))) (together (together (oneCase 653 652 (by decide +kernel)) (oneCase 655 1 (by decide +kernel))) (together (oneCase 657 1 (by decide +kernel)) (oneCase 659 658 (by decide +kernel)))))) (together (together (together (together (oneCase 661 660 (by decide +kernel)) (oneCase 663 24 (by decide +kernel))) (together (oneCase 665 36 (by decide +kernel)) (oneCase 667 308 (by decide +kernel)))) (together (together (oneCase 669 1 (by decide +kernel)) (oneCase 671 1 (by decide +kernel))) (together (oneCase 673 48 (by decide +kernel)) (oneCase 675 1 (by decide +kernel))))) (together (together (together (oneCase 677 676 (by decide +kernel)) (oneCase 679 1 (by decide +kernel))) (together (oneCase 681 1 (by decide +kernel)) sm683.down)) (together (together (oneCase 685 1 (by decide +kernel)) (oneCase 687 1 (by decide +kernel))) (together (oneCase 689 1 (by decide +kernel)) (oneCase 691 230 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg693 : PLift (Small 693 32) := ⟨
  (together (together (together (together (together (oneCase 693 1 (by decide +kernel)) (oneCase 695 1 (by decide +kernel))) (together (oneCase 697 40 (by decide +kernel)) (oneCase 699 1 (by decide +kernel)))) (together (together (oneCase 701 700 (by decide +kernel)) (oneCase 703 36 (by decide +kernel))) (together (oneCase 705 92 (by decide +kernel)) (oneCase 707 1 (by decide +kernel))))) (together (together (together (oneCase 709 708 (by decide +kernel)) (oneCase 711 1 (by decide +kernel))) (together (oneCase 713 55 (by decide +kernel)) (oneCase 715 1 (by decide +kernel)))) (together (together (oneCase 717 1 (by decide +kernel)) (oneCase 719 359 (by decide +kernel))) (together (oneCase 721 1 (by decide +kernel)) (oneCase 723 1 (by decide +kernel)))))) (together (together (together (together (oneCase 725 140 (by decide +kernel)) (oneCase 727 121 (by decide +kernel))) (together (oneCase 729 1 (by decide +kernel)) (oneCase 731 56 (by decide +kernel)))) (together (together (oneCase 733 244 (by decide +kernel)) (oneCase 735 1 (by decide +kernel))) (together (oneCase 737 1 (by decide +kernel)) (oneCase 739 246 (by decide +kernel))))) (together (together (together (oneCase 741 36 (by decide +kernel)) (oneCase 743 371 (by decide +kernel))) (together (oneCase 745 1 (by decide +kernel)) (oneCase 747 1 (by decide +kernel)))) (together (together (oneCase 749 1 (by decide +kernel)) (oneCase 751 375 (by decide +kernel))) (together (oneCase 753 1 (by decide +kernel)) (oneCase 755 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg757 : PLift (Small 757 32) := ⟨
  (together (together (together (together (together (oneCase 757 756 (by decide +kernel)) (oneCase 759 110 (by decide +kernel))) (together (oneCase 761 380 (by decide +kernel)) (oneCase 763 1 (by decide +kernel)))) (together (together (oneCase 765 24 (by decide +kernel)) (oneCase 767 1 (by decide +kernel))) (together (oneCase 769 384 (by decide +kernel)) (oneCase 771 1 (by decide +kernel))))) (together (together (together (oneCase 773 772 (by decide +kernel)) (oneCase 775 20 (by decide +kernel))) (together (oneCase 777 36 (by decide +kernel)) (oneCase 779 180 (by decide +kernel)))) (together (together (oneCase 781 1 (by decide +kernel)) (oneCase 783 252 (by decide +kernel))) (together (oneCase 785 1 (by decide +kernel)) (oneCase 787 786 (by decide +kernel)))))) (together (together (together (together (oneCase 789 1 (by decide +kernel)) (oneCase 791 1 (by decide +kernel))) (together (oneCase 793 1 (by decide +kernel)) (oneCase 795 1 (by decide +kernel)))) (together (together (oneCase 797 796 (by decide +kernel)) (oneCase 799 184 (by decide +kernel))) (together (oneCase 801 1 (by decide +kernel)) (oneCase 803 1 (by decide +kernel))))) (together (together (together (oneCase 805 132 (by decide +kernel)) (oneCase 807 1 (by decide +kernel))) (together (oneCase 809 404 (by decide +kernel)) (oneCase 811 270 (by decide +kernel)))) (together (together (oneCase 813 1 (by decide +kernel)) (oneCase 815 1 (by decide +kernel))) (together (oneCase 817 126 (by decide +kernel)) (oneCase 819 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg821 : PLift (Small 821 32) := ⟨
  (together (together (together (together (together (oneCase 821 820 (by decide +kernel)) (oneCase 823 411 (by decide +kernel))) (together (oneCase 825 1 (by decide +kernel)) (oneCase 827 826 (by decide +kernel)))) (together (together (oneCase 829 828 (by decide +kernel)) (oneCase 831 1 (by decide +kernel))) (together (oneCase 833 168 (by decide +kernel)) (oneCase 835 1 (by decide +kernel))))) (together (together (together (oneCase 837 90 (by decide +kernel)) (oneCase 839 419 (by decide +kernel))) (together (oneCase 841 812 (by decide +kernel)) (oneCase 843 1 (by decide +kernel)))) (together (together (oneCase 845 1 (by decide +kernel)) (oneCase 847 1 (by decide +kernel))) (together (oneCase 849 1 (by decide +kernel)) (oneCase 851 396 (by decide +kernel)))))) (together (together (together (together (oneCase 853 852 (by decide +kernel)) (oneCase 855 36 (by decide +kernel))) (together (oneCase 857 428 (by decide +kernel)) (oneCase 859 858 (by decide +kernel)))) (together (together (oneCase 861 60 (by decide +kernel)) (oneCase 863 431 (by decide +kernel))) (together (oneCase 865 1 (by decide +kernel)) (oneCase 867 136 (by decide +kernel))))) (together (together (together (oneCase 869 1 (by decide +kernel)) (oneCase 871 1 (by decide +kernel))) (together (oneCase 873 1 (by decide +kernel)) (oneCase 875 1 (by decide +kernel)))) (together (together (oneCase 877 876 (by decide +kernel)) (oneCase 879 1 (by decide +kernel))) (together (oneCase 881 55 (by decide +kernel)) (oneCase 883 882 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg885 : PLift (Small 885 32) := ⟨
  (together (together (together (together (together (oneCase 885 1 (by decide +kernel)) (oneCase 887 443 (by decide +kernel))) (together (oneCase 889 1 (by decide +kernel)) (oneCase 891 1 (by decide +kernel)))) (together (together (oneCase 893 414 (by decide +kernel)) (oneCase 895 1 (by decide +kernel))) (together (oneCase 897 132 (by decide +kernel)) (oneCase 899 140 (by decide +kernel))))) (together (together (together (oneCase 901 1 (by decide +kernel)) (oneCase 903 42 (by decide +kernel))) (together (oneCase 905 1 (by decide +kernel)) (oneCase 907 906 (by decide +kernel)))) (together (together (oneCase 909 1 (by decide +kernel)) (oneCase 911 91 (by decide +kernel))) (together (oneCase 913 1 (by decide +kernel)) (oneCase 915 1 (by decide +kernel)))))) (together (together (together (together (oneCase 917 1 (by decide +kernel)) (oneCase 919 153 (by decide +kernel))) (together (oneCase 921 1 (by decide +kernel)) (oneCase 923 1 (by decide +kernel)))) (together (together (oneCase 925 180 (by decide +kernel)) (oneCase 927 1 (by decide +kernel))) (together (oneCase 929 464 (by decide +kernel)) (oneCase 931 126 (by decide +kernel))))) (together (together (together (oneCase 933 1 (by decide +kernel)) (oneCase 935 1 (by decide +kernel))) (together (oneCase 937 117 (by decide +kernel)) (oneCase 939 1 (by decide +kernel)))) (together (together (oneCase 941 940 (by decide +kernel)) (oneCase 943 220 (by decide +kernel))) (together (oneCase 945 1 (by decide +kernel)) (oneCase 947 946 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg949 : PLift (Small 949 32) := ⟨
  (together (together (together (together (together (oneCase 949 1 (by decide +kernel)) (oneCase 951 1 (by decide +kernel))) (together (oneCase 953 68 (by decide +kernel)) (oneCase 955 1 (by decide +kernel)))) (together (together (oneCase 957 140 (by decide +kernel)) (oneCase 959 1 (by decide +kernel))) (together (oneCase 961 155 (by decide +kernel)) (oneCase 963 1 (by decide +kernel))))) (together (together (together (oneCase 965 1 (by decide +kernel)) (oneCase 967 483 (by decide +kernel))) (together (oneCase 969 72 (by decide +kernel)) (oneCase 971 194 (by decide +kernel)))) (together (together (oneCase 973 1 (by decide +kernel)) (oneCase 975 1 (by decide +kernel))) (together (oneCase 977 488 (by decide +kernel)) (oneCase 979 1 (by decide +kernel)))))) (together (together (together (together (oneCase 981 1 (by decide +kernel)) (oneCase 983 491 (by decide +kernel))) (together (oneCase 985 1 (by decide +kernel)) (oneCase 987 138 (by decide +kernel)))) (together (together (oneCase 989 154 (by decide +kernel)) (oneCase 991 495 (by decide +kernel))) (together (oneCase 993 1 (by decide +kernel)) (oneCase 995 1 (by decide +kernel))))) (together (together (together (oneCase 997 332 (by decide +kernel)) (oneCase 999 36 (by decide +kernel))) (together (oneCase 1001 1 (by decide +kernel)) (oneCase 1003 1 (by decide +kernel)))) (together (together (oneCase 1005 1 (by decide +kernel)) (oneCase 1007 1 (by decide +kernel))) (together (oneCase 1009 504 (by decide +kernel)) (oneCase 1011 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1013 : PLift (Small 1013 32) := ⟨
  (together (together (together (together (together (oneCase 1013 92 (by decide +kernel)) (oneCase 1015 84 (by decide +kernel))) (together (oneCase 1017 1 (by decide +kernel)) (oneCase 1019 1018 (by decide +kernel)))) (together (together (oneCase 1021 340 (by decide +kernel)) sm1023.down) (together (oneCase 1025 20 (by decide +kernel)) (oneCase 1027 1 (by decide +kernel))))) (together (together (together (oneCase 1029 1 (by decide +kernel)) (oneCase 1031 515 (by decide +kernel))) (together (oneCase 1033 258 (by decide +kernel)) (oneCase 1035 132 (by decide +kernel)))) (together (together (oneCase 1037 1 (by decide +kernel)) (oneCase 1039 519 (by decide +kernel))) (together (oneCase 1041 1 (by decide +kernel)) (oneCase 1043 1 (by decide +kernel)))))) (together (together (together (together (oneCase 1045 1 (by decide +kernel)) (oneCase 1047 1 (by decide +kernel))) (together (oneCase 1049 262 (by decide +kernel)) (oneCase 1051 350 (by decide +kernel)))) (together (together (oneCase 1053 1 (by decide +kernel)) (oneCase 1055 1 (by decide +kernel))) (together (oneCase 1057 1 (by decide +kernel)) (oneCase 1059 1 (by decide +kernel))))) (together (together (together (oneCase 1061 1060 (by decide +kernel)) (oneCase 1063 531 (by decide +kernel))) (together (oneCase 1065 1 (by decide +kernel)) (oneCase 1067 1 (by decide +kernel)))) (together (together (oneCase 1069 356 (by decide +kernel)) (oneCase 1071 1 (by decide +kernel))) (together (oneCase 1073 252 (by decide +kernel)) (oneCase 1075 140 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1077 : PLift (Small 1077 32) := ⟨
  (together (together (together (together (together (oneCase 1077 1 (by decide +kernel)) (oneCase 1079 1 (by decide +kernel))) (together (oneCase 1081 253 (by decide +kernel)) (oneCase 1083 1 (by decide +kernel)))) (together (together (oneCase 1085 60 (by decide +kernel)) (oneCase 1087 543 (by decide +kernel))) (together (oneCase 1089 1 (by decide +kernel)) (oneCase 1091 1090 (by decide +kernel))))) (together (together (together (oneCase 1093 364 (by decide +kernel)) (oneCase 1095 1 (by decide +kernel))) (together (oneCase 1097 274 (by decide +kernel)) (oneCase 1099 1 (by decide +kernel)))) (together (together (oneCase 1101 1 (by decide +kernel)) (oneCase 1103 29 (by decide +kernel))) (together (oneCase 1105 1 (by decide +kernel)) (oneCase 1107 180 (by decide +kernel)))))) (together (together (together (together (oneCase 1109 1108 (by decide +kernel)) (oneCase 1111 1 (by decide +kernel))) (together (oneCase 1113 1 (by decide +kernel)) (oneCase 1115 1 (by decide +kernel)))) (together (together (oneCase 1117 1116 (by decide +kernel)) (oneCase 1119 1 (by decide +kernel))) (together (oneCase 1121 1 (by decide +kernel)) (oneCase 1123 1122 (by decide +kernel))))) (together (together (together (oneCase 1125 1 (by decide +kernel)) (oneCase 1127 231 (by decide +kernel))) (together (oneCase 1129 564 (by decide +kernel)) (oneCase 1131 84 (by decide +kernel)))) (together (together (oneCase 1133 1 (by decide +kernel)) (oneCase 1135 1 (by decide +kernel))) (together (oneCase 1137 1 (by decide +kernel)) (oneCase 1139 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1141 : PLift (Small 1141 32) := ⟨
  (together (together (together (together (together (oneCase 1141 1 (by decide +kernel)) (oneCase 1143 1 (by decide +kernel))) (together (oneCase 1145 1 (by decide +kernel)) (oneCase 1147 180 (by decide +kernel)))) (together (together (oneCase 1149 1 (by decide +kernel)) (oneCase 1151 575 (by decide +kernel))) (together (oneCase 1153 288 (by decide +kernel)) (oneCase 1155 1 (by decide +kernel))))) (together (together (together (oneCase 1157 1 (by decide +kernel)) (oneCase 1159 1 (by decide +kernel))) (together (oneCase 1161 126 (by decide +kernel)) (oneCase 1163 166 (by decide +kernel)))) (together (together (oneCase 1165 1 (by decide +kernel)) (oneCase 1167 1 (by decide +kernel))) (together (oneCase 1169 1 (by decide +kernel)) (oneCase 1171 1170 (by decide +kernel)))))) (together (together (together (together (oneCase 1173 88 (by decide +kernel)) (oneCase 1175 460 (by decide +kernel))) (together (oneCase 1177 1 (by decide +kernel)) (oneCase 1179 1 (by decide +kernel)))) (together (together (oneCase 1181 236 (by decide +kernel)) (oneCase 1183 1 (by decide +kernel))) (together (oneCase 1185 1 (by decide +kernel)) (oneCase 1187 1186 (by decide +kernel))))) (together (together (together (oneCase 1189 140 (by decide +kernel)) (oneCase 1191 1 (by decide +kernel))) (together (oneCase 1193 298 (by decide +kernel)) (oneCase 1195 1 (by decide +kernel)))) (together (together (oneCase 1197 1 (by decide +kernel)) (oneCase 1199 1 (by decide +kernel))) (together (oneCase 1201 300 (by decide +kernel)) (oneCase 1203 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1205 : PLift (Small 1205 32) := ⟨
  (together (together (together (together (together (oneCase 1205 1 (by decide +kernel)) (oneCase 1207 1 (by decide +kernel))) (together (oneCase 1209 60 (by decide +kernel)) (oneCase 1211 1 (by decide +kernel)))) (together (together (oneCase 1213 1212 (by decide +kernel)) (oneCase 1215 1 (by decide +kernel))) (together (oneCase 1217 152 (by decide +kernel)) (oneCase 1219 1 (by decide +kernel))))) (together (together (together (oneCase 1221 180 (by decide +kernel)) (oneCase 1223 611 (by decide +kernel))) (together (oneCase 1225 1 (by decide +kernel)) (oneCase 1227 1 (by decide +kernel)))) (together (together (oneCase 1229 1228 (by decide +kernel)) (oneCase 1231 615 (by decide +kernel))) (together (oneCase 1233 1 (by decide +kernel)) (oneCase 1235 1 (by decide +kernel)))))) (together (together (together (together (oneCase 1237 1236 (by decide +kernel)) (oneCase 1239 1 (by decide +kernel))) (together (oneCase 1241 1 (by decide +kernel)) (oneCase 1243 1 (by decide +kernel)))) (together (together (oneCase 1245 1 (by decide +kernel)) (oneCase 1247 28 (by decide +kernel))) (together (oneCase 1249 156 (by decide +kernel)) (oneCase 1251 1 (by decide +kernel))))) (together (together (together (oneCase 1253 1 (by decide +kernel)) (oneCase 1255 1 (by decide +kernel))) (together (oneCase 1257 1 (by decide +kernel)) (oneCase 1259 1258 (by decide +kernel)))) (together (together (oneCase 1261 1 (by decide +kernel)) (oneCase 1263 1 (by decide +kernel))) (together (oneCase 1265 1 (by decide +kernel)) (oneCase 1267 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1269 : PLift (Small 1269 32) := ⟨
  (together (together (together (together (together (oneCase 1269 414 (by decide +kernel)) (oneCase 1271 20 (by decide +kernel))) (together (oneCase 1273 1 (by decide +kernel)) (oneCase 1275 1 (by decide +kernel)))) (together (together (oneCase 1277 1276 (by decide +kernel)) (oneCase 1279 639 (by decide +kernel))) (together (oneCase 1281 1 (by decide +kernel)) (oneCase 1283 1282 (by decide +kernel))))) (together (together (together (oneCase 1285 1 (by decide +kernel)) (oneCase 1287 1 (by decide +kernel))) (together (oneCase 1289 161 (by decide +kernel)) (oneCase 1291 1290 (by decide +kernel)))) (together (together (oneCase 1293 1 (by decide +kernel)) (oneCase 1295 36 (by decide +kernel))) (together (oneCase 1297 648 (by decide +kernel)) (oneCase 1299 1 (by decide +kernel)))))) (together (together (together (together (oneCase 1301 1300 (by decide +kernel)) (oneCase 1303 651 (by decide +kernel))) (together (oneCase 1305 84 (by decide +kernel)) (oneCase 1307 1306 (by decide +kernel)))) (together (together (oneCase 1309 1 (by decide +kernel)) (oneCase 1311 1 (by decide +kernel))) (together (oneCase 1313 1 (by decide +kernel)) (oneCase 1315 1 (by decide +kernel))))) (together (together (together (oneCase 1317 1 (by decide +kernel)) (oneCase 1319 659 (by decide +kernel))) (together (oneCase 1321 60 (by decide +kernel)) (oneCase 1323 1 (by decide +kernel)))) (together (together (oneCase 1325 1 (by decide +kernel)) (oneCase 1327 221 (by decide +kernel))) (together (oneCase 1329 1 (by decide +kernel)) (oneCase 1331 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1333 : PLift (Small 1333 32) := ⟨
  (together (together (together (together (together (oneCase 1333 70 (by decide +kernel)) (oneCase 1335 1 (by decide +kernel))) (together (oneCase 1337 1 (by decide +kernel)) (oneCase 1339 1 (by decide +kernel)))) (together (together (oneCase 1341 1 (by decide +kernel)) (oneCase 1343 1 (by decide +kernel))) (together (oneCase 1345 1 (by decide +kernel)) (oneCase 1347 1 (by decide +kernel))))) (together (together (together (oneCase 1349 1 (by decide +kernel)) (oneCase 1351 1 (by decide +kernel))) (together (oneCase 1353 20 (by decide +kernel)) (oneCase 1355 1 (by decide +kernel)))) (together (together (oneCase 1357 1 (by decide +kernel)) (oneCase 1359 1 (by decide +kernel))) (together (oneCase 1361 680 (by decide +kernel)) (oneCase 1363 644 (by decide +kernel)))))) (together (together (together (together (oneCase 1365 1 (by decide +kernel)) (oneCase 1367 683 (by decide +kernel))) (together (oneCase 1369 1332 (by decide +kernel)) (oneCase 1371 1 (by decide +kernel)))) (together (together (oneCase 1373 1372 (by decide +kernel)) (oneCase 1375 1 (by decide +kernel))) (together (oneCase 1377 1 (by decide +kernel)) (oneCase 1379 1 (by decide +kernel))))) (together (together (together (oneCase 1381 1380 (by decide +kernel)) (oneCase 1383 1 (by decide +kernel))) (together (oneCase 1385 1 (by decide +kernel)) (oneCase 1387 1 (by decide +kernel)))) (together (together (oneCase 1389 1 (by decide +kernel)) (oneCase 1391 1 (by decide +kernel))) (together (oneCase 1393 1 (by decide +kernel)) (oneCase 1395 60 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1397 : PLift (Small 1397 32) := ⟨
  (together (together (together (together (together (oneCase 1397 1 (by decide +kernel)) (oneCase 1399 233 (by decide +kernel))) (together (oneCase 1401 1 (by decide +kernel)) (oneCase 1403 1 (by decide +kernel)))) (together (together (oneCase 1405 1 (by decide +kernel)) (oneCase 1407 1 (by decide +kernel))) (together (oneCase 1409 704 (by decide +kernel)) (oneCase 1411 1 (by decide +kernel))))) (together (together (together (oneCase 1413 1 (by decide +kernel)) (oneCase 1415 1 (by decide +kernel))) (together (oneCase 1417 1 (by decide +kernel)) (oneCase 1419 70 (by decide +kernel)))) (together (together (oneCase 1421 84 (by decide +kernel)) (oneCase 1423 237 (by decide +kernel))) (together (oneCase 1425 1 (by decide +kernel)) (oneCase 1427 1426 (by decide +kernel)))))) (together (together (together (together (oneCase 1429 84 (by decide +kernel)) (oneCase 1431 1 (by decide +kernel))) (together (oneCase 1433 179 (by decide +kernel)) (oneCase 1435 60 (by decide +kernel)))) (together (together (oneCase 1437 1 (by decide +kernel)) (oneCase 1439 719 (by decide +kernel))) (together (oneCase 1441 1 (by decide +kernel)) (oneCase 1443 36 (by decide +kernel))))) (together (together (together (oneCase 1445 1 (by decide +kernel)) (oneCase 1447 723 (by decide +kernel))) (together (oneCase 1449 1 (by decide +kernel)) (oneCase 1451 1450 (by decide +kernel)))) (together (together (oneCase 1453 1452 (by decide +kernel)) (oneCase 1455 1 (by decide +kernel))) (together (oneCase 1457 115 (by decide +kernel)) (oneCase 1459 486 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1461 : PLift (Small 1461 32) := ⟨
  (together (together (together (together (together (oneCase 1461 1 (by decide +kernel)) (oneCase 1463 1 (by decide +kernel))) (together (oneCase 1465 1 (by decide +kernel)) (oneCase 1467 1 (by decide +kernel)))) (together (together (oneCase 1469 1 (by decide +kernel)) (oneCase 1471 245 (by decide +kernel))) (together (oneCase 1473 1 (by decide +kernel)) (oneCase 1475 1 (by decide +kernel))))) (together (together (together (oneCase 1477 1 (by decide +kernel)) (oneCase 1479 56 (by decide +kernel))) (together (oneCase 1481 370 (by decide +kernel)) (oneCase 1483 1482 (by decide +kernel)))) (together (together (oneCase 1485 1 (by decide +kernel)) (oneCase 1487 743 (by decide +kernel))) (together (oneCase 1489 744 (by decide +kernel)) (oneCase 1491 1 (by decide +kernel)))))) (together (together (together (together (oneCase 1493 1492 (by decide +kernel)) (oneCase 1495 1 (by decide +kernel))) (together (oneCase 1497 1 (by decide +kernel)) (oneCase 1499 1498 (by decide +kernel)))) (together (together (oneCase 1501 1 (by decide +kernel)) (oneCase 1503 1 (by decide +kernel))) (together (oneCase 1505 84 (by decide +kernel)) (oneCase 1507 1 (by decide +kernel))))) (together (together (together (oneCase 1509 1 (by decide +kernel)) (oneCase 1511 755 (by decide +kernel))) (together (oneCase 1513 1 (by decide +kernel)) (oneCase 1515 1 (by decide +kernel)))) (together (together (oneCase 1517 180 (by decide +kernel)) (oneCase 1519 105 (by decide +kernel))) (together (oneCase 1521 1 (by decide +kernel)) (oneCase 1523 1522 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1525 : PLift (Small 1525 32) := ⟨
  (together (together (together (together (together (oneCase 1525 1 (by decide +kernel)) (oneCase 1527 1 (by decide +kernel))) (together (oneCase 1529 1 (by decide +kernel)) (oneCase 1531 1530 (by decide +kernel)))) (together (together (oneCase 1533 1 (by decide +kernel)) (oneCase 1535 1 (by decide +kernel))) (together (oneCase 1537 1 (by decide +kernel)) (oneCase 1539 1 (by decide +kernel))))) (together (together (together (oneCase 1541 1 (by decide +kernel)) (oneCase 1543 771 (by decide +kernel))) (together (oneCase 1545 1 (by decide +kernel)) (oneCase 1547 1 (by decide +kernel)))) (together (together (oneCase 1549 1548 (by decide +kernel)) (oneCase 1551 230 (by decide +kernel))) (together (oneCase 1553 194 (by decide +kernel)) (oneCase 1555 1 (by decide +kernel)))))) (together (together (together (together (oneCase 1557 1 (by decide +kernel)) (oneCase 1559 779 (by decide +kernel))) (together (oneCase 1561 1 (by decide +kernel)) (oneCase 1563 1 (by decide +kernel)))) (together (together (oneCase 1565 1 (by decide +kernel)) (oneCase 1567 783 (by decide +kernel))) (together (oneCase 1569 1 (by decide +kernel)) (oneCase 1571 1570 (by decide +kernel))))) (together (together (together (oneCase 1573 1 (by decide +kernel)) (oneCase 1575 1 (by decide +kernel))) (together (oneCase 1577 1 (by decide +kernel)) (oneCase 1579 526 (by decide +kernel)))) (together (together (oneCase 1581 40 (by decide +kernel)) (oneCase 1583 791 (by decide +kernel))) (together (oneCase 1585 1 (by decide +kernel)) (oneCase 1587 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1589 : PLift (Small 1589 32) := ⟨
  (together (together (together (together (together (oneCase 1589 1 (by decide +kernel)) (oneCase 1591 252 (by decide +kernel))) (together (oneCase 1593 1 (by decide +kernel)) (oneCase 1595 1 (by decide +kernel)))) (together (together (oneCase 1597 532 (by decide +kernel)) (oneCase 1599 60 (by decide +kernel))) (together (oneCase 1601 400 (by decide +kernel)) (oneCase 1603 1 (by decide +kernel))))) (together (together (together (oneCase 1605 1 (by decide +kernel)) (oneCase 1607 803 (by decide +kernel))) (together (oneCase 1609 201 (by decide +kernel)) (oneCase 1611 1 (by decide +kernel)))) (together (together (oneCase 1613 52 (by decide +kernel)) (oneCase 1615 1 (by decide +kernel))) (together (oneCase 1617 1 (by decide +kernel)) (oneCase 1619 1618 (by decide +kernel)))))) (together (together (together (together (oneCase 1621 1620 (by decide +kernel)) (oneCase 1623 1 (by decide +kernel))) (together (oneCase 1625 1 (by decide +kernel)) (oneCase 1627 542 (by decide +kernel)))) (together (together (oneCase 1629 1 (by decide +kernel)) (oneCase 1631 1 (by decide +kernel))) (together (oneCase 1633 1 (by decide +kernel)) (oneCase 1635 1 (by decide +kernel))))) (together (together (together (oneCase 1637 1636 (by decide +kernel)) (oneCase 1639 1 (by decide +kernel))) (together (oneCase 1641 1 (by decide +kernel)) (oneCase 1643 1 (by decide +kernel)))) (together (together (oneCase 1645 276 (by decide +kernel)) (oneCase 1647 1 (by decide +kernel))) (together (oneCase 1649 1 (by decide +kernel)) (oneCase 1651 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1653 : PLift (Small 1653 32) := ⟨
  (together (together (together (together (together (oneCase 1653 1 (by decide +kernel)) (oneCase 1655 1 (by decide +kernel))) (together (oneCase 1657 92 (by decide +kernel)) (oneCase 1659 1 (by decide +kernel)))) (together (together (oneCase 1661 1 (by decide +kernel)) (oneCase 1663 831 (by decide +kernel))) (together (oneCase 1665 36 (by decide +kernel)) (oneCase 1667 1666 (by decide +kernel))))) (together (together (together (oneCase 1669 1668 (by decide +kernel)) (oneCase 1671 1 (by decide +kernel))) (together (oneCase 1673 1 (by decide +kernel)) (oneCase 1675 1 (by decide +kernel)))) (together (together (oneCase 1677 84 (by decide +kernel)) (oneCase 1679 1 (by decide +kernel))) (together (oneCase 1681 820 (by decide +kernel)) (oneCase 1683 1 (by decide +kernel)))))) (together (together (together (together (oneCase 1685 1 (by decide +kernel)) (oneCase 1687 1 (by decide +kernel))) (together (oneCase 1689 1 (by decide +kernel)) (oneCase 1691 1 (by decide +kernel)))) (together (together (oneCase 1693 1692 (by decide +kernel)) (oneCase 1695 1 (by decide +kernel))) (together (oneCase 1697 848 (by decide +kernel)) (oneCase 1699 566 (by decide +kernel))))) (together (together (together (oneCase 1701 1 (by decide +kernel)) (oneCase 1703 1 (by decide +kernel))) (together (oneCase 1705 1 (by decide +kernel)) (oneCase 1707 1 (by decide +kernel)))) (together (together (oneCase 1709 244 (by decide +kernel)) (oneCase 1711 1 (by decide +kernel))) (together (oneCase 1713 1 (by decide +kernel)) (oneCase 1715 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1717 : PLift (Small 1717 32) := ⟨
  (together (together (together (together (together (oneCase 1717 1 (by decide +kernel)) (oneCase 1719 1 (by decide +kernel))) (together (oneCase 1721 215 (by decide +kernel)) (oneCase 1723 574 (by decide +kernel)))) (together (together (oneCase 1725 1 (by decide +kernel)) (oneCase 1727 1 (by decide +kernel))) (together (oneCase 1729 1 (by decide +kernel)) (oneCase 1731 1 (by decide +kernel))))) (together (together (together (oneCase 1733 1732 (by decide +kernel)) (oneCase 1735 1 (by decide +kernel))) (together (oneCase 1737 1 (by decide +kernel)) (oneCase 1739 828 (by decide +kernel)))) (together (together (oneCase 1741 1740 (by decide +kernel)) (oneCase 1743 1 (by decide +kernel))) (together (oneCase 1745 1 (by decide +kernel)) (oneCase 1747 1746 (by decide +kernel)))))) (together (together (together (together (oneCase 1749 1 (by decide +kernel)) (oneCase 1751 1 (by decide +kernel))) (together (oneCase 1753 146 (by decide +kernel)) (oneCase 1755 1 (by decide +kernel)))) (together (together (oneCase 1757 1 (by decide +kernel)) (oneCase 1759 879 (by decide +kernel))) (together (oneCase 1761 1 (by decide +kernel)) (oneCase 1763 140 (by decide +kernel))))) (together (together (together (oneCase 1765 1 (by decide +kernel)) (oneCase 1767 1 (by decide +kernel))) (together (oneCase 1769 1 (by decide +kernel)) (oneCase 1771 1 (by decide +kernel)))) (together (together (oneCase 1773 1 (by decide +kernel)) (oneCase 1775 1 (by decide +kernel))) (together (oneCase 1777 74 (by decide +kernel)) (oneCase 1779 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1781 : PLift (Small 1781 32) := ⟨
  (together (together (together (together (together (oneCase 1781 1 (by decide +kernel)) (oneCase 1783 891 (by decide +kernel))) (together (oneCase 1785 1 (by decide +kernel)) (oneCase 1787 1786 (by decide +kernel)))) (together (together (oneCase 1789 596 (by decide +kernel)) (oneCase 1791 1 (by decide +kernel))) (together (oneCase 1793 1 (by decide +kernel)) (oneCase 1795 1 (by decide +kernel))))) (together (together (together (oneCase 1797 1 (by decide +kernel)) (oneCase 1799 1 (by decide +kernel))) (together (oneCase 1801 25 (by decide +kernel)) (oneCase 1803 1 (by decide +kernel)))) (together (together (oneCase 1805 1 (by decide +kernel)) (oneCase 1807 1 (by decide +kernel))) (together (oneCase 1809 1 (by decide +kernel)) (oneCase 1811 362 (by decide +kernel)))))) (together (together (together (together (oneCase 1813 252 (by decide +kernel)) (oneCase 1815 1 (by decide +kernel))) (together (oneCase 1817 1 (by decide +kernel)) (oneCase 1819 1 (by decide +kernel)))) (together (together (oneCase 1821 1 (by decide +kernel)) (oneCase 1823 911 (by decide +kernel))) (together (oneCase 1825 1 (by decide +kernel)) (oneCase 1827 1 (by decide +kernel))))) (together (together (together (oneCase 1829 1 (by decide +kernel)) (oneCase 1831 305 (by decide +kernel))) (together (oneCase 1833 276 (by decide +kernel)) (oneCase 1835 1 (by decide +kernel)))) (together (together (oneCase 1837 1 (by decide +kernel)) (oneCase 1839 1 (by decide +kernel))) (together (oneCase 1841 1 (by decide +kernel)) (oneCase 1843 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1845 : PLift (Small 1845 32) := ⟨
  (together (together (together (together (together (oneCase 1845 60 (by decide +kernel)) (oneCase 1847 923 (by decide +kernel))) (together (oneCase 1849 602 (by decide +kernel)) (oneCase 1851 1 (by decide +kernel)))) (together (together (oneCase 1853 1 (by decide +kernel)) (oneCase 1855 1 (by decide +kernel))) (together (oneCase 1857 1 (by decide +kernel)) (oneCase 1859 1 (by decide +kernel))))) (together (together (together (oneCase 1861 1860 (by decide +kernel)) (oneCase 1863 1 (by decide +kernel))) (together (oneCase 1865 1 (by decide +kernel)) (oneCase 1867 1866 (by decide +kernel)))) (together (together (oneCase 1869 1 (by decide +kernel)) (oneCase 1871 935 (by decide +kernel))) (together (oneCase 1873 936 (by decide +kernel)) (oneCase 1875 1 (by decide +kernel)))))) (together (together (together (together (oneCase 1877 1876 (by decide +kernel)) (oneCase 1879 939 (by decide +kernel))) (together (oneCase 1881 1 (by decide +kernel)) (oneCase 1883 1 (by decide +kernel)))) (together (together (oneCase 1885 1 (by decide +kernel)) (oneCase 1887 72 (by decide +kernel))) (together (oneCase 1889 472 (by decide +kernel)) (oneCase 1891 1 (by decide +kernel))))) (together (together (together (oneCase 1893 1 (by decide +kernel)) (oneCase 1895 1 (by decide +kernel))) (together (oneCase 1897 1 (by decide +kernel)) (oneCase 1899 1 (by decide +kernel)))) (together (together (oneCase 1901 1900 (by decide +kernel)) (oneCase 1903 1 (by decide +kernel))) (together (oneCase 1905 1 (by decide +kernel)) (oneCase 1907 1906 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1909 : PLift (Small 1909 32) := ⟨
  (together (together (together (together (together (oneCase 1909 1 (by decide +kernel)) (oneCase 1911 1 (by decide +kernel))) (together (oneCase 1913 239 (by decide +kernel)) (oneCase 1915 1 (by decide +kernel)))) (together (together (oneCase 1917 1 (by decide +kernel)) (oneCase 1919 1 (by decide +kernel))) (together (oneCase 1921 1 (by decide +kernel)) (oneCase 1923 1 (by decide +kernel))))) (together (together (together (oneCase 1925 1 (by decide +kernel)) (oneCase 1927 460 (by decide +kernel))) (together (oneCase 1929 1 (by decide +kernel)) (oneCase 1931 1930 (by decide +kernel)))) (together (together (oneCase 1933 644 (by decide +kernel)) (oneCase 1935 84 (by decide +kernel))) (together (oneCase 1937 1 (by decide +kernel)) (oneCase 1939 1 (by decide +kernel)))))) (together (together (together (together (oneCase 1941 1 (by decide +kernel)) (oneCase 1943 1 (by decide +kernel))) (together (oneCase 1945 1 (by decide +kernel)) (oneCase 1947 1 (by decide +kernel)))) (together (together (oneCase 1949 1948 (by decide +kernel)) (oneCase 1951 975 (by decide +kernel))) (together (oneCase 1953 1 (by decide +kernel)) (oneCase 1955 1 (by decide +kernel))))) (together (together (together (oneCase 1957 1 (by decide +kernel)) (oneCase 1959 1 (by decide +kernel))) (together (oneCase 1961 1 (by decide +kernel)) (oneCase 1963 1 (by decide +kernel)))) (together (together (oneCase 1965 1 (by decide +kernel)) (oneCase 1967 1 (by decide +kernel))) (together (oneCase 1969 1 (by decide +kernel)) (oneCase 1971 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg1973 : PLift (Small 1973 32) := ⟨
  (together (together (together (together (together (oneCase 1973 1972 (by decide +kernel)) (oneCase 1975 1 (by decide +kernel))) (together (oneCase 1977 1 (by decide +kernel)) (oneCase 1979 1978 (by decide +kernel)))) (together (together (oneCase 1981 1 (by decide +kernel)) (oneCase 1983 1 (by decide +kernel))) (together (oneCase 1985 1 (by decide +kernel)) (oneCase 1987 1986 (by decide +kernel))))) (together (together (together (oneCase 1989 1 (by decide +kernel)) (oneCase 1991 1 (by decide +kernel))) (together (oneCase 1993 996 (by decide +kernel)) (oneCase 1995 1 (by decide +kernel)))) (together (together (oneCase 1997 1996 (by decide +kernel)) (oneCase 1999 333 (by decide +kernel))) (together (oneCase 2001 1 (by decide +kernel)) (oneCase 2003 286 (by decide +kernel)))))) (together (together (together (together (oneCase 2005 1 (by decide +kernel)) (oneCase 2007 1 (by decide +kernel))) (together (oneCase 2009 420 (by decide +kernel)) (oneCase 2011 402 (by decide +kernel)))) (together (together (oneCase 2013 1 (by decide +kernel)) (oneCase 2015 1 (by decide +kernel))) (together (oneCase 2017 336 (by decide +kernel)) (oneCase 2019 1 (by decide +kernel))))) (together (together (together (oneCase 2021 322 (by decide +kernel)) (oneCase 2023 1 (by decide +kernel))) (together (oneCase 2025 1 (by decide +kernel)) (oneCase 2027 2026 (by decide +kernel)))) (together (together (oneCase 2029 2028 (by decide +kernel)) (oneCase 2031 1 (by decide +kernel))) (together (oneCase 2033 1 (by decide +kernel)) (oneCase 2035 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg2037 : PLift (Small 2037 32) := ⟨
  (together (together (together (together (together (oneCase 2037 1 (by decide +kernel)) (oneCase 2039 1019 (by decide +kernel))) (together (oneCase 2041 1 (by decide +kernel)) (oneCase 2043 1 (by decide +kernel)))) (together (together (oneCase 2045 1 (by decide +kernel)) (oneCase 2047 1 (by decide +kernel))) (together (oneCase 2049 1 (by decide +kernel)) (oneCase 2051 1 (by decide +kernel))))) (together (together (together (oneCase 2053 2052 (by decide +kernel)) (oneCase 2055 1 (by decide +kernel))) (together (oneCase 2057 1 (by decide +kernel)) (oneCase 2059 1 (by decide +kernel)))) (together (together (oneCase 2061 1 (by decide +kernel)) (oneCase 2063 1031 (by decide +kernel))) (together (oneCase 2065 1 (by decide +kernel)) (oneCase 2067 1 (by decide +kernel)))))) (together (together (together (together (oneCase 2069 2068 (by decide +kernel)) (oneCase 2071 1 (by decide +kernel))) (together (oneCase 2073 1 (by decide +kernel)) (oneCase 2075 1 (by decide +kernel)))) (together (together (oneCase 2077 1 (by decide +kernel)) (oneCase 2079 1 (by decide +kernel))) (together (oneCase 2081 1040 (by decide +kernel)) (oneCase 2083 2082 (by decide +kernel))))) (together (together (together (oneCase 2085 1 (by decide +kernel)) (oneCase 2087 1043 (by decide +kernel))) (together (oneCase 2089 29 (by decide +kernel)) (oneCase 2091 40 (by decide +kernel)))) (together (together (oneCase 2093 1 (by decide +kernel)) (oneCase 2095 1 (by decide +kernel))) (together (oneCase 2097 1 (by decide +kernel)) (oneCase 2099 2098 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg2101 : PLift (Small 2101 32) := ⟨
  (together (together (together (together (together (oneCase 2101 1 (by decide +kernel)) (oneCase 2103 1 (by decide +kernel))) (together (oneCase 2105 1 (by decide +kernel)) (oneCase 2107 42 (by decide +kernel)))) (together (together (oneCase 2109 1 (by decide +kernel)) (oneCase 2111 1055 (by decide +kernel))) (together (oneCase 2113 44 (by decide +kernel)) (oneCase 2115 276 (by decide +kernel))))) (together (together (together (oneCase 2117 1 (by decide +kernel)) (oneCase 2119 1 (by decide +kernel))) (together (oneCase 2121 1 (by decide +kernel)) (oneCase 2123 1 (by decide +kernel)))) (together (together (oneCase 2125 1 (by decide +kernel)) (oneCase 2127 1 (by decide +kernel))) (together (oneCase 2129 532 (by decide +kernel)) (oneCase 2131 2130 (by decide +kernel)))))) (together (together (together (together (oneCase 2133 1 (by decide +kernel)) (oneCase 2135 1 (by decide +kernel))) (together (oneCase 2137 1068 (by decide +kernel)) (oneCase 2139 1 (by decide +kernel)))) (together (together (oneCase 2141 2140 (by decide +kernel)) (oneCase 2143 51 (by decide +kernel))) (together (oneCase 2145 1 (by decide +kernel)) (oneCase 2147 1 (by decide +kernel))))) (together (together (together (oneCase 2149 1 (by decide +kernel)) (oneCase 2151 1 (by decide +kernel))) (together (oneCase 2153 1076 (by decide +kernel)) (oneCase 2155 1 (by decide +kernel)))) (together (together (oneCase 2157 1 (by decide +kernel)) (oneCase 2159 1 (by decide +kernel))) (together (oneCase 2161 1080 (by decide +kernel)) (oneCase 2163 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg2165 : PLift (Small 2165 32) := ⟨
  (together (together (together (together (together (oneCase 2165 1 (by decide +kernel)) (oneCase 2167 1 (by decide +kernel))) (together (oneCase 2169 1 (by decide +kernel)) (oneCase 2171 1 (by decide +kernel)))) (together (together (oneCase 2173 1 (by decide +kernel)) (oneCase 2175 1 (by decide +kernel))) (together (oneCase 2177 1 (by decide +kernel)) (oneCase 2179 726 (by decide +kernel))))) (together (together (together (oneCase 2181 1 (by decide +kernel)) (oneCase 2183 1 (by decide +kernel))) (together (oneCase 2185 1 (by decide +kernel)) (oneCase 2187 1 (by decide +kernel)))) (together (together (oneCase 2189 1 (by decide +kernel)) (oneCase 2191 1 (by decide +kernel))) (together (oneCase 2193 56 (by decide +kernel)) (oneCase 2195 1 (by decide +kernel)))))) (together (together (together (together (oneCase 2197 1 (by decide +kernel)) (oneCase 2199 1 (by decide +kernel))) (together (oneCase 2201 1 (by decide +kernel)) (oneCase 2203 734 (by decide +kernel)))) (together (together (oneCase 2205 1 (by decide +kernel)) (oneCase 2207 1103 (by decide +kernel))) (together (oneCase 2209 1081 (by decide +kernel)) (oneCase 2211 1 (by decide +kernel))))) (together (together (together (oneCase 2213 2212 (by decide +kernel)) (oneCase 2215 1 (by decide +kernel))) (together (oneCase 2217 1 (by decide +kernel)) (oneCase 2219 1 (by decide +kernel)))) (together (together (oneCase 2221 2220 (by decide +kernel)) (oneCase 2223 1 (by decide +kernel))) (together (oneCase 2225 1 (by decide +kernel)) (oneCase 2227 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg2229 : PLift (Small 2229 32) := ⟨
  (together (together (together (together (together (oneCase 2229 1 (by decide +kernel)) (oneCase 2231 1 (by decide +kernel))) (together (oneCase 2233 1 (by decide +kernel)) (oneCase 2235 1 (by decide +kernel)))) (together (together (oneCase 2237 2236 (by decide +kernel)) (oneCase 2239 1119 (by decide +kernel))) (together (oneCase 2241 1 (by decide +kernel)) (oneCase 2243 2242 (by decide +kernel))))) (together (together (together (oneCase 2245 1 (by decide +kernel)) (oneCase 2247 1 (by decide +kernel))) (together (oneCase 2249 1 (by decide +kernel)) (oneCase 2251 750 (by decide +kernel)))) (together (together (oneCase 2253 1 (by decide +kernel)) (oneCase 2255 1 (by decide +kernel))) (together (oneCase 2257 1 (by decide +kernel)) (oneCase 2259 1 (by decide +kernel)))))) (together (together (together (together (oneCase 2261 1 (by decide +kernel)) (oneCase 2263 1 (by decide +kernel))) (together (oneCase 2265 1 (by decide +kernel)) (oneCase 2267 2266 (by decide +kernel)))) (together (together (oneCase 2269 2268 (by decide +kernel)) (oneCase 2271 1 (by decide +kernel))) (together (oneCase 2273 568 (by decide +kernel)) (oneCase 2275 1 (by decide +kernel))))) (together (together (together (oneCase 2277 1 (by decide +kernel)) (oneCase 2279 1 (by decide +kernel))) (together (oneCase 2281 190 (by decide +kernel)) (oneCase 2283 1 (by decide +kernel)))) (together (together (oneCase 2285 1 (by decide +kernel)) (oneCase 2287 381 (by decide +kernel))) (together (oneCase 2289 1 (by decide +kernel)) (oneCase 2291 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg2293 : PLift (Small 2293 32) := ⟨
  (together (together (together (together (together (oneCase 2293 2292 (by decide +kernel)) (oneCase 2295 1 (by decide +kernel))) (together (oneCase 2297 1148 (by decide +kernel)) (oneCase 2299 1 (by decide +kernel)))) (together (together (oneCase 2301 1 (by decide +kernel)) (oneCase 2303 483 (by decide +kernel))) (together (oneCase 2305 1 (by decide +kernel)) (oneCase 2307 1 (by decide +kernel))))) (together (together (together (oneCase 2309 2308 (by decide +kernel)) (oneCase 2311 1155 (by decide +kernel))) (together (oneCase 2313 1 (by decide +kernel)) (oneCase 2315 1 (by decide +kernel)))) (together (together (oneCase 2317 1 (by decide +kernel)) (oneCase 2319 1 (by decide +kernel))) (together (oneCase 2321 1 (by decide +kernel)) (oneCase 2323 1 (by decide +kernel)))))) (together (together (together (together (oneCase 2325 1 (by decide +kernel)) (oneCase 2327 1 (by decide +kernel))) (together (oneCase 2329 1 (by decide +kernel)) (oneCase 2331 1 (by decide +kernel)))) (together (together (oneCase 2333 2332 (by decide +kernel)) (oneCase 2335 1 (by decide +kernel))) (together (oneCase 2337 1 (by decide +kernel)) (oneCase 2339 2338 (by decide +kernel))))) (together (together (together (oneCase 2341 780 (by decide +kernel)) (oneCase 2343 1 (by decide +kernel))) (together (oneCase 2345 1 (by decide +kernel)) (oneCase 2347 782 (by decide +kernel)))) (together (together (oneCase 2349 1 (by decide +kernel)) (oneCase 2351 47 (by decide +kernel))) (together (oneCase 2353 1 (by decide +kernel)) (oneCase 2355 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg2357 : PLift (Small 2357 32) := ⟨
  (together (together (together (together (together (oneCase 2357 2356 (by decide +kernel)) (oneCase 2359 1 (by decide +kernel))) (together (oneCase 2361 1 (by decide +kernel)) (oneCase 2363 1 (by decide +kernel)))) (together (together (oneCase 2365 1 (by decide +kernel)) (oneCase 2367 1 (by decide +kernel))) (together (oneCase 2369 1 (by decide +kernel)) (oneCase 2371 2370 (by decide +kernel))))) (together (together (together (oneCase 2373 1 (by decide +kernel)) (oneCase 2375 1 (by decide +kernel))) (together (oneCase 2377 1188 (by decide +kernel)) (oneCase 2379 1 (by decide +kernel)))) (together (together (oneCase 2381 1 (by decide +kernel)) (oneCase 2383 1 (by decide +kernel))) (together (oneCase 2385 1 (by decide +kernel)) (oneCase 2387 1 (by decide +kernel)))))) (together (together (together (together (oneCase 2389 1 (by decide +kernel)) (oneCase 2391 1 (by decide +kernel))) (together (oneCase 2393 1 (by decide +kernel)) (oneCase 2395 1 (by decide +kernel)))) (together (together (oneCase 2397 184 (by decide +kernel)) (oneCase 2399 1 (by decide +kernel))) (together (oneCase 2401 1 (by decide +kernel)) (oneCase 2403 1 (by decide +kernel))))) (together (together (together (oneCase 2405 1 (by decide +kernel)) (oneCase 2407 1 (by decide +kernel))) (together (oneCase 2409 1 (by decide +kernel)) (oneCase 2411 1 (by decide +kernel)))) (together (together (oneCase 2413 1 (by decide +kernel)) (oneCase 2415 1 (by decide +kernel))) (together (oneCase 2417 1 (by decide +kernel)) (oneCase 2419 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg2421 : PLift (Small 2421 32) := ⟨
  (together (together (together (together (together (oneCase 2421 1 (by decide +kernel)) (oneCase 2423 1 (by decide +kernel))) (together (oneCase 2425 1 (by decide +kernel)) (oneCase 2427 1 (by decide +kernel)))) (together (together (oneCase 2429 1 (by decide +kernel)) (oneCase 2431 1 (by decide +kernel))) (together (oneCase 2433 1 (by decide +kernel)) (oneCase 2435 1 (by decide +kernel))))) (together (together (together (oneCase 2437 1 (by decide +kernel)) (oneCase 2439 1 (by decide +kernel))) (together (oneCase 2441 1 (by decide +kernel)) (oneCase 2443 1 (by decide +kernel)))) (together (together (oneCase 2445 1 (by decide +kernel)) (oneCase 2447 1 (by decide +kernel))) (together (oneCase 2449 1 (by decide +kernel)) (oneCase 2451 1 (by decide +kernel)))))) (together (together (together (together (oneCase 2453 1 (by decide +kernel)) (oneCase 2455 1 (by decide +kernel))) (together (oneCase 2457 1 (by decide +kernel)) (oneCase 2459 1 (by decide +kernel)))) (together (together (oneCase 2461 1 (by decide +kernel)) (oneCase 2463 1 (by decide +kernel))) (together (oneCase 2465 1 (by decide +kernel)) (oneCase 2467 1 (by decide +kernel))))) (together (together (together (oneCase 2469 1 (by decide +kernel)) (oneCase 2471 1 (by decide +kernel))) (together (oneCase 2473 1 (by decide +kernel)) (oneCase 2475 1 (by decide +kernel)))) (together (together (oneCase 2477 1 (by decide +kernel)) (oneCase 2479 1 (by decide +kernel))) (together (oneCase 2481 1 (by decide +kernel)) (oneCase 2483 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg2485 : PLift (Small 2485 32) := ⟨
  (together (together (together (together (together (oneCase 2485 1 (by decide +kernel)) (oneCase 2487 1 (by decide +kernel))) (together (oneCase 2489 1 (by decide +kernel)) (oneCase 2491 1 (by decide +kernel)))) (together (together (oneCase 2493 1 (by decide +kernel)) (oneCase 2495 1 (by decide +kernel))) (together (oneCase 2497 1 (by decide +kernel)) (oneCase 2499 1 (by decide +kernel))))) (together (together (together (oneCase 2501 1 (by decide +kernel)) (oneCase 2503 1 (by decide +kernel))) (together (oneCase 2505 1 (by decide +kernel)) (oneCase 2507 1 (by decide +kernel)))) (together (together (oneCase 2509 1 (by decide +kernel)) (oneCase 2511 1 (by decide +kernel))) (together (oneCase 2513 1 (by decide +kernel)) (oneCase 2515 1 (by decide +kernel)))))) (together (together (together (together (oneCase 2517 1 (by decide +kernel)) (oneCase 2519 1 (by decide +kernel))) (together (oneCase 2521 1 (by decide +kernel)) (oneCase 2523 1 (by decide +kernel)))) (together (together (oneCase 2525 1 (by decide +kernel)) (oneCase 2527 1 (by decide +kernel))) (together (oneCase 2529 1 (by decide +kernel)) (oneCase 2531 1 (by decide +kernel))))) (together (together (together (oneCase 2533 1 (by decide +kernel)) (oneCase 2535 1 (by decide +kernel))) (together (oneCase 2537 1 (by decide +kernel)) (oneCase 2539 1 (by decide +kernel)))) (together (together (oneCase 2541 1 (by decide +kernel)) (oneCase 2543 1 (by decide +kernel))) (together (oneCase 2545 1 (by decide +kernel)) (oneCase 2547 1 (by decide +kernel)))))))⟩
set_option maxHeartbeats 4000000 in
def seg2549 : PLift (Small 2549 27) := ⟨
  (together (together (together (together (oneCase 2549 1 (by decide +kernel)) (together (oneCase 2551 1 (by decide +kernel)) (oneCase 2553 1 (by decide +kernel)))) (together (oneCase 2555 1 (by decide +kernel)) (together (oneCase 2557 1 (by decide +kernel)) (oneCase 2559 1 (by decide +kernel))))) (together (together (oneCase 2561 1 (by decide +kernel)) (together (oneCase 2563 1 (by decide +kernel)) (oneCase 2565 1 (by decide +kernel)))) (together (together (oneCase 2567 1 (by decide +kernel)) (oneCase 2569 1 (by decide +kernel))) (together (oneCase 2571 1 (by decide +kernel)) (oneCase 2573 1 (by decide +kernel)))))) (together (together (together (oneCase 2575 1 (by decide +kernel)) (together (oneCase 2577 1 (by decide +kernel)) (oneCase 2579 1 (by decide +kernel)))) (together (together (oneCase 2581 1 (by decide +kernel)) (oneCase 2583 1 (by decide +kernel))) (together (oneCase 2585 1 (by decide +kernel)) (oneCase 2587 1 (by decide +kernel))))) (together (together (oneCase 2589 1 (by decide +kernel)) (together (oneCase 2591 1 (by decide +kernel)) (oneCase 2593 1 (by decide +kernel)))) (together (together (oneCase 2595 1 (by decide +kernel)) (oneCase 2597 1 (by decide +kernel))) (together (oneCase 2599 1 (by decide +kernel)) (oneCase 2601 1 (by decide +kernel)))))))⟩
theorem below53 : Small 53 1275 :=
  (together (together (together (together (together seg53.down seg117.down) (together seg181.down (together seg245.down seg309.down))) (together (together seg373.down seg437.down) (together seg501.down (together seg565.down seg629.down)))) (together (together (together seg693.down seg757.down) (together seg821.down (together seg885.down seg949.down))) (together (together seg1013.down seg1077.down) (together seg1141.down (together seg1205.down seg1269.down))))) (together (together (together (together seg1333.down seg1397.down) (together seg1461.down (together seg1525.down seg1589.down))) (together (together seg1653.down seg1717.down) (together seg1781.down (together seg1845.down seg1909.down)))) (together (together (together seg1973.down seg2037.down) (together seg2101.down (together seg2165.down seg2229.down))) (together (together seg2293.down seg2357.down) (together seg2421.down (together seg2485.down seg2549.down))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block0 : PLift (largeBlock 2378 4 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block1 : PLift (largeBlock 2890 4 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block2 : PLift (largeBlock 3402 4 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block3 : PLift (largeBlock 3914 4 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block4 : PLift (largeBlock 4426 4 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block5 : PLift (largeBlock 4938 4 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block6 : PLift (largeBlock 5450 4 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block7 : PLift (largeBlock 5962 4 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block8 : PLift (largeBlock 6474 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block9 : PLift (largeBlock 10570 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block10 : PLift (largeBlock 14666 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block11 : PLift (largeBlock 18762 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block12 : PLift (largeBlock 22858 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block13 : PLift (largeBlock 26954 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block14 : PLift (largeBlock 31050 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block15 : PLift (largeBlock 35146 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block16 : PLift (largeBlock 39242 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block17 : PLift (largeBlock 43338 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block18 : PLift (largeBlock 47434 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block19 : PLift (largeBlock 51530 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block20 : PLift (largeBlock 55626 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block21 : PLift (largeBlock 59722 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block22 : PLift (largeBlock 63818 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block23 : PLift (largeBlock 67914 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block24 : PLift (largeBlock 72010 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block25 : PLift (largeBlock 76106 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block26 : PLift (largeBlock 80202 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block27 : PLift (largeBlock 84298 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block28 : PLift (largeBlock 88394 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block29 : PLift (largeBlock 92490 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block30 : PLift (largeBlock 96586 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block31 : PLift (largeBlock 100682 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block32 : PLift (largeBlock 104778 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block33 : PLift (largeBlock 108874 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block34 : PLift (largeBlock 112970 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block35 : PLift (largeBlock 117066 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block36 : PLift (largeBlock 121162 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block37 : PLift (largeBlock 125258 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block38 : PLift (largeBlock 129354 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block39 : PLift (largeBlock 133450 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block40 : PLift (largeBlock 137546 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block41 : PLift (largeBlock 153930 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block42 : PLift (largeBlock 170314 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block43 : PLift (largeBlock 186698 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block44 : PLift (largeBlock 203082 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block45 : PLift (largeBlock 219466 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block46 : PLift (largeBlock 235850 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block47 : PLift (largeBlock 252234 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block48 : PLift (largeBlock 268618 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block49 : PLift (largeBlock 285002 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block50 : PLift (largeBlock 301386 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block51 : PLift (largeBlock 317770 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block52 : PLift (largeBlock 334154 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block53 : PLift (largeBlock 350538 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block54 : PLift (largeBlock 366922 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block55 : PLift (largeBlock 383306 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block56 : PLift (largeBlock 399690 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block57 : PLift (largeBlock 416074 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block58 : PLift (largeBlock 432458 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block59 : PLift (largeBlock 448842 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block60 : PLift (largeBlock 465226 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block61 : PLift (largeBlock 481610 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block62 : PLift (largeBlock 497994 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block63 : PLift (largeBlock 514378 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block64 : PLift (largeBlock 530762 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block65 : PLift (largeBlock 547146 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block66 : PLift (largeBlock 563530 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block67 : PLift (largeBlock 579914 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block68 : PLift (largeBlock 596298 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block69 : PLift (largeBlock 612682 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block70 : PLift (largeBlock 629066 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block71 : PLift (largeBlock 645450 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block72 : PLift (largeBlock 661834 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block73 : PLift (largeBlock 678218 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block74 : PLift (largeBlock 694602 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block75 : PLift (largeBlock 710986 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block76 : PLift (largeBlock 727370 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block77 : PLift (largeBlock 743754 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block78 : PLift (largeBlock 760138 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block79 : PLift (largeBlock 776522 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block80 : PLift (largeBlock 792906 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block81 : PLift (largeBlock 809290 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block82 : PLift (largeBlock 825674 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block83 : PLift (largeBlock 842058 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block84 : PLift (largeBlock 858442 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block85 : PLift (largeBlock 874826 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block86 : PLift (largeBlock 891210 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block87 : PLift (largeBlock 907594 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block88 : PLift (largeBlock 923978 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block89 : PLift (largeBlock 940362 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block90 : PLift (largeBlock 956746 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block91 : PLift (largeBlock 973130 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block92 : PLift (largeBlock 989514 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block93 : PLift (largeBlock 1005898 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block94 : PLift (largeBlock 1022282 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block95 : PLift (largeBlock 1038666 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block96 : PLift (largeBlock 1055050 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block97 : PLift (largeBlock 1071434 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block98 : PLift (largeBlock 1087818 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block99 : PLift (largeBlock 1104202 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block100 : PLift (largeBlock 1120586 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block101 : PLift (largeBlock 1136970 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block102 : PLift (largeBlock 1153354 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block103 : PLift (largeBlock 1169738 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block104 : PLift (largeBlock 1186122 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block105 : PLift (largeBlock 1202506 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block106 : PLift (largeBlock 1218890 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block107 : PLift (largeBlock 1235274 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block108 : PLift (largeBlock 1251658 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block109 : PLift (largeBlock 1268042 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block110 : PLift (largeBlock 1284426 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block111 : PLift (largeBlock 1300810 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block112 : PLift (largeBlock 1317194 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block113 : PLift (largeBlock 1333578 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block114 : PLift (largeBlock 1349962 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block115 : PLift (largeBlock 1366346 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block116 : PLift (largeBlock 1382730 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block117 : PLift (largeBlock 1399114 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block118 : PLift (largeBlock 1415498 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block119 : PLift (largeBlock 1431882 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block120 : PLift (largeBlock 1448266 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block121 : PLift (largeBlock 1464650 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block122 : PLift (largeBlock 1481034 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block123 : PLift (largeBlock 1497418 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block124 : PLift (largeBlock 1513802 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block125 : PLift (largeBlock 1530186 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block126 : PLift (largeBlock 1546570 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block127 : PLift (largeBlock 1562954 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block128 : PLift (largeBlock 1579338 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block129 : PLift (largeBlock 1595722 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block130 : PLift (largeBlock 1612106 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block131 : PLift (largeBlock 1628490 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block132 : PLift (largeBlock 1644874 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block133 : PLift (largeBlock 1661258 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block134 : PLift (largeBlock 1677642 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block135 : PLift (largeBlock 1694026 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block136 : PLift (largeBlock 1710410 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block137 : PLift (largeBlock 1726794 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block138 : PLift (largeBlock 1743178 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block139 : PLift (largeBlock 1759562 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block140 : PLift (largeBlock 1775946 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block141 : PLift (largeBlock 1792330 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block142 : PLift (largeBlock 1808714 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block143 : PLift (largeBlock 1825098 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block144 : PLift (largeBlock 1841482 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block145 : PLift (largeBlock 1857866 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block146 : PLift (largeBlock 1874250 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block147 : PLift (largeBlock 1890634 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block148 : PLift (largeBlock 1907018 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block149 : PLift (largeBlock 1923402 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block150 : PLift (largeBlock 1939786 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block151 : PLift (largeBlock 1956170 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block152 : PLift (largeBlock 1972554 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block153 : PLift (largeBlock 1988938 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block154 : PLift (largeBlock 2005322 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block155 : PLift (largeBlock 2021706 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block156 : PLift (largeBlock 2038090 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block157 : PLift (largeBlock 2054474 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block158 : PLift (largeBlock 2070858 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block159 : PLift (largeBlock 2087242 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block160 : PLift (largeBlock 2103626 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block161 : PLift (largeBlock 2120010 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block162 : PLift (largeBlock 2136394 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block163 : PLift (largeBlock 2152778 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block164 : PLift (largeBlock 2169162 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block165 : PLift (largeBlock 2185546 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block166 : PLift (largeBlock 2201930 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block167 : PLift (largeBlock 2218314 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block168 : PLift (largeBlock 2234698 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block169 : PLift (largeBlock 2251082 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block170 : PLift (largeBlock 2267466 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block171 : PLift (largeBlock 2283850 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block172 : PLift (largeBlock 2300234 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block173 : PLift (largeBlock 2316618 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block174 : PLift (largeBlock 2333002 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block175 : PLift (largeBlock 2349386 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block176 : PLift (largeBlock 2365770 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block177 : PLift (largeBlock 2382154 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block178 : PLift (largeBlock 2398538 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block179 : PLift (largeBlock 2414922 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block180 : PLift (largeBlock 2431306 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block181 : PLift (largeBlock 2447690 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block182 : PLift (largeBlock 2464074 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block183 : PLift (largeBlock 2480458 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block184 : PLift (largeBlock 2496842 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block185 : PLift (largeBlock 2513226 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block186 : PLift (largeBlock 2529610 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block187 : PLift (largeBlock 2545994 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block188 : PLift (largeBlock 2562378 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block189 : PLift (largeBlock 2578762 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block190 : PLift (largeBlock 2595146 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block191 : PLift (largeBlock 2611530 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block192 : PLift (largeBlock 2627914 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block193 : PLift (largeBlock 2644298 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block194 : PLift (largeBlock 2660682 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block195 : PLift (largeBlock 2677066 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block196 : PLift (largeBlock 2693450 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block197 : PLift (largeBlock 2709834 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block198 : PLift (largeBlock 2726218 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block199 : PLift (largeBlock 2742602 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block200 : PLift (largeBlock 2758986 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block201 : PLift (largeBlock 2775370 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block202 : PLift (largeBlock 2791754 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block203 : PLift (largeBlock 2808138 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block204 : PLift (largeBlock 2824522 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block205 : PLift (largeBlock 2840906 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block206 : PLift (largeBlock 2857290 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block207 : PLift (largeBlock 2873674 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block208 : PLift (largeBlock 2890058 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block209 : PLift (largeBlock 2906442 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block210 : PLift (largeBlock 2922826 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block211 : PLift (largeBlock 2939210 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block212 : PLift (largeBlock 2955594 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block213 : PLift (largeBlock 2971978 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block214 : PLift (largeBlock 2988362 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block215 : PLift (largeBlock 3004746 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block216 : PLift (largeBlock 3021130 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block217 : PLift (largeBlock 3037514 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block218 : PLift (largeBlock 3053898 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block219 : PLift (largeBlock 3070282 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block220 : PLift (largeBlock 3086666 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block221 : PLift (largeBlock 3103050 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block222 : PLift (largeBlock 3119434 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block223 : PLift (largeBlock 3135818 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block224 : PLift (largeBlock 3152202 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block225 : PLift (largeBlock 3168586 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block226 : PLift (largeBlock 3184970 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block227 : PLift (largeBlock 3201354 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block228 : PLift (largeBlock 3217738 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block229 : PLift (largeBlock 3234122 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block230 : PLift (largeBlock 3250506 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block231 : PLift (largeBlock 3266890 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block232 : PLift (largeBlock 3283274 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block233 : PLift (largeBlock 3299658 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block234 : PLift (largeBlock 3316042 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block235 : PLift (largeBlock 3332426 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block236 : PLift (largeBlock 3348810 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block237 : PLift (largeBlock 3365194 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block238 : PLift (largeBlock 3381578 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block239 : PLift (largeBlock 3397962 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block240 : PLift (largeBlock 3414346 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block241 : PLift (largeBlock 3430730 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block242 : PLift (largeBlock 3447114 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block243 : PLift (largeBlock 3463498 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block244 : PLift (largeBlock 3479882 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block245 : PLift (largeBlock 3496266 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block246 : PLift (largeBlock 3512650 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block247 : PLift (largeBlock 3529034 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block248 : PLift (largeBlock 3545418 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block249 : PLift (largeBlock 3561802 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block250 : PLift (largeBlock 3578186 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block251 : PLift (largeBlock 3594570 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block252 : PLift (largeBlock 3610954 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block253 : PLift (largeBlock 3627338 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block254 : PLift (largeBlock 3643722 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block255 : PLift (largeBlock 3660106 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block256 : PLift (largeBlock 3676490 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block257 : PLift (largeBlock 3692874 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block258 : PLift (largeBlock 3709258 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block259 : PLift (largeBlock 3725642 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block260 : PLift (largeBlock 3742026 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block261 : PLift (largeBlock 3758410 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block262 : PLift (largeBlock 3774794 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block263 : PLift (largeBlock 3791178 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block264 : PLift (largeBlock 3807562 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block265 : PLift (largeBlock 3823946 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block266 : PLift (largeBlock 3840330 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block267 : PLift (largeBlock 3856714 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block268 : PLift (largeBlock 3873098 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block269 : PLift (largeBlock 3889482 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block270 : PLift (largeBlock 3905866 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block271 : PLift (largeBlock 3922250 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block272 : PLift (largeBlock 3938634 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block273 : PLift (largeBlock 3955018 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block274 : PLift (largeBlock 3971402 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block275 : PLift (largeBlock 3987786 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block276 : PLift (largeBlock 4004170 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block277 : PLift (largeBlock 4020554 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block278 : PLift (largeBlock 4036938 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block279 : PLift (largeBlock 4053322 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block280 : PLift (largeBlock 4069706 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block281 : PLift (largeBlock 4086090 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block282 : PLift (largeBlock 4102474 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block283 : PLift (largeBlock 4118858 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block284 : PLift (largeBlock 4135242 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block285 : PLift (largeBlock 4151626 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block286 : PLift (largeBlock 4168010 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block287 : PLift (largeBlock 4184394 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block288 : PLift (largeBlock 4200778 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block289 : PLift (largeBlock 4217162 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block290 : PLift (largeBlock 4233546 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block291 : PLift (largeBlock 4249930 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block292 : PLift (largeBlock 4266314 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block293 : PLift (largeBlock 4282698 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block294 : PLift (largeBlock 4299082 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block295 : PLift (largeBlock 4315466 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block296 : PLift (largeBlock 4331850 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block297 : PLift (largeBlock 4348234 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block298 : PLift (largeBlock 4364618 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block299 : PLift (largeBlock 4381002 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block300 : PLift (largeBlock 4397386 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block301 : PLift (largeBlock 4413770 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block302 : PLift (largeBlock 4430154 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block303 : PLift (largeBlock 4446538 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block304 : PLift (largeBlock 4462922 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block305 : PLift (largeBlock 4479306 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block306 : PLift (largeBlock 4495690 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block307 : PLift (largeBlock 4512074 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block308 : PLift (largeBlock 4528458 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block309 : PLift (largeBlock 4544842 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block310 : PLift (largeBlock 4561226 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block311 : PLift (largeBlock 4577610 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block312 : PLift (largeBlock 4593994 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block313 : PLift (largeBlock 4610378 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block314 : PLift (largeBlock 4626762 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block315 : PLift (largeBlock 4643146 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block316 : PLift (largeBlock 4659530 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block317 : PLift (largeBlock 4675914 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block318 : PLift (largeBlock 4692298 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block319 : PLift (largeBlock 4708682 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block320 : PLift (largeBlock 4725066 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block321 : PLift (largeBlock 4741450 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block322 : PLift (largeBlock 4757834 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block323 : PLift (largeBlock 4774218 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block324 : PLift (largeBlock 4790602 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block325 : PLift (largeBlock 4806986 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block326 : PLift (largeBlock 4823370 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block327 : PLift (largeBlock 4839754 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block328 : PLift (largeBlock 4856138 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block329 : PLift (largeBlock 4872522 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block330 : PLift (largeBlock 4888906 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block331 : PLift (largeBlock 4905290 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block332 : PLift (largeBlock 4921674 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block333 : PLift (largeBlock 4938058 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block334 : PLift (largeBlock 4954442 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block335 : PLift (largeBlock 4970826 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block336 : PLift (largeBlock 4987210 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block337 : PLift (largeBlock 5003594 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block338 : PLift (largeBlock 5019978 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block339 : PLift (largeBlock 5036362 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block340 : PLift (largeBlock 5052746 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block341 : PLift (largeBlock 5069130 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block342 : PLift (largeBlock 5085514 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block343 : PLift (largeBlock 5101898 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block344 : PLift (largeBlock 5118282 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block345 : PLift (largeBlock 5134666 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block346 : PLift (largeBlock 5151050 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block347 : PLift (largeBlock 5167434 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block348 : PLift (largeBlock 5183818 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block349 : PLift (largeBlock 5200202 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block350 : PLift (largeBlock 5216586 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block351 : PLift (largeBlock 5232970 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block352 : PLift (largeBlock 5249354 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block353 : PLift (largeBlock 5265738 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block354 : PLift (largeBlock 5282122 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block355 : PLift (largeBlock 5298506 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block356 : PLift (largeBlock 5314890 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block357 : PLift (largeBlock 5331274 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block358 : PLift (largeBlock 5347658 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block359 : PLift (largeBlock 5364042 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block360 : PLift (largeBlock 5380426 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block361 : PLift (largeBlock 5396810 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block362 : PLift (largeBlock 5413194 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block363 : PLift (largeBlock 5429578 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block364 : PLift (largeBlock 5445962 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block365 : PLift (largeBlock 5462346 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block366 : PLift (largeBlock 5478730 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block367 : PLift (largeBlock 5495114 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block368 : PLift (largeBlock 5511498 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block369 : PLift (largeBlock 5527882 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block370 : PLift (largeBlock 5544266 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block371 : PLift (largeBlock 5560650 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block372 : PLift (largeBlock 5577034 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block373 : PLift (largeBlock 5593418 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block374 : PLift (largeBlock 5609802 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block375 : PLift (largeBlock 5626186 9 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block376 : PLift (largeBlock 5642570 7 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block377 : PLift (largeBlock 5646666 6 = true) := ⟨ by decide +kernel⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
def block378 : PLift (largeBlock 5648714 2 = true) := ⟨ by decide +kernel⟩
set_option maxHeartbeats 4000000 in
theorem partBig0 : CoversBig 2378 51200 :=
  (joinBig (joinBig (joinBig (joinBig (joinBig (toBig block0.down) (toBig block1.down)) (joinBig (toBig block2.down) (toBig block3.down))) (joinBig (joinBig (toBig block4.down) (toBig block5.down)) (joinBig (toBig block6.down) (toBig block7.down)))) (joinBig (joinBig (joinBig (toBig block8.down) (toBig block9.down)) (joinBig (toBig block10.down) (toBig block11.down))) (joinBig (joinBig (toBig block12.down) (toBig block13.down)) (joinBig (toBig block14.down) (toBig block15.down))))) (joinBig (joinBig (joinBig (joinBig (toBig block16.down) (toBig block17.down)) (joinBig (toBig block18.down) (toBig block19.down))) (joinBig (joinBig (toBig block20.down) (toBig block21.down)) (joinBig (toBig block22.down) (toBig block23.down)))) (joinBig (joinBig (joinBig (toBig block24.down) (toBig block25.down)) (joinBig (toBig block26.down) (toBig block27.down))) (joinBig (joinBig (toBig block28.down) (toBig block29.down)) (joinBig (toBig block30.down) (toBig block31.down))))))
set_option maxHeartbeats 4000000 in
theorem partBig32 : CoversBig 104778 212992 :=
  (joinBig (joinBig (joinBig (joinBig (joinBig (toBig block32.down) (toBig block33.down)) (joinBig (toBig block34.down) (toBig block35.down))) (joinBig (joinBig (toBig block36.down) (toBig block37.down)) (joinBig (toBig block38.down) (toBig block39.down)))) (joinBig (joinBig (joinBig (toBig block40.down) (toBig block41.down)) (joinBig (toBig block42.down) (toBig block43.down))) (joinBig (joinBig (toBig block44.down) (toBig block45.down)) (joinBig (toBig block46.down) (toBig block47.down))))) (joinBig (joinBig (joinBig (joinBig (toBig block48.down) (toBig block49.down)) (joinBig (toBig block50.down) (toBig block51.down))) (joinBig (joinBig (toBig block52.down) (toBig block53.down)) (joinBig (toBig block54.down) (toBig block55.down)))) (joinBig (joinBig (joinBig (toBig block56.down) (toBig block57.down)) (joinBig (toBig block58.down) (toBig block59.down))) (joinBig (joinBig (toBig block60.down) (toBig block61.down)) (joinBig (toBig block62.down) (toBig block63.down))))))
set_option maxHeartbeats 4000000 in
theorem partBig64 : CoversBig 530762 262144 :=
  (joinBig (joinBig (joinBig (joinBig (joinBig (toBig block64.down) (toBig block65.down)) (joinBig (toBig block66.down) (toBig block67.down))) (joinBig (joinBig (toBig block68.down) (toBig block69.down)) (joinBig (toBig block70.down) (toBig block71.down)))) (joinBig (joinBig (joinBig (toBig block72.down) (toBig block73.down)) (joinBig (toBig block74.down) (toBig block75.down))) (joinBig (joinBig (toBig block76.down) (toBig block77.down)) (joinBig (toBig block78.down) (toBig block79.down))))) (joinBig (joinBig (joinBig (joinBig (toBig block80.down) (toBig block81.down)) (joinBig (toBig block82.down) (toBig block83.down))) (joinBig (joinBig (toBig block84.down) (toBig block85.down)) (joinBig (toBig block86.down) (toBig block87.down)))) (joinBig (joinBig (joinBig (toBig block88.down) (toBig block89.down)) (joinBig (toBig block90.down) (toBig block91.down))) (joinBig (joinBig (toBig block92.down) (toBig block93.down)) (joinBig (toBig block94.down) (toBig block95.down))))))
set_option maxHeartbeats 4000000 in
theorem partBig96 : CoversBig 1055050 262144 :=
  (joinBig (joinBig (joinBig (joinBig (joinBig (toBig block96.down) (toBig block97.down)) (joinBig (toBig block98.down) (toBig block99.down))) (joinBig (joinBig (toBig block100.down) (toBig block101.down)) (joinBig (toBig block102.down) (toBig block103.down)))) (joinBig (joinBig (joinBig (toBig block104.down) (toBig block105.down)) (joinBig (toBig block106.down) (toBig block107.down))) (joinBig (joinBig (toBig block108.down) (toBig block109.down)) (joinBig (toBig block110.down) (toBig block111.down))))) (joinBig (joinBig (joinBig (joinBig (toBig block112.down) (toBig block113.down)) (joinBig (toBig block114.down) (toBig block115.down))) (joinBig (joinBig (toBig block116.down) (toBig block117.down)) (joinBig (toBig block118.down) (toBig block119.down)))) (joinBig (joinBig (joinBig (toBig block120.down) (toBig block121.down)) (joinBig (toBig block122.down) (toBig block123.down))) (joinBig (joinBig (toBig block124.down) (toBig block125.down)) (joinBig (toBig block126.down) (toBig block127.down))))))
set_option maxHeartbeats 4000000 in
theorem partBig128 : CoversBig 1579338 262144 :=
  (joinBig (joinBig (joinBig (joinBig (joinBig (toBig block128.down) (toBig block129.down)) (joinBig (toBig block130.down) (toBig block131.down))) (joinBig (joinBig (toBig block132.down) (toBig block133.down)) (joinBig (toBig block134.down) (toBig block135.down)))) (joinBig (joinBig (joinBig (toBig block136.down) (toBig block137.down)) (joinBig (toBig block138.down) (toBig block139.down))) (joinBig (joinBig (toBig block140.down) (toBig block141.down)) (joinBig (toBig block142.down) (toBig block143.down))))) (joinBig (joinBig (joinBig (joinBig (toBig block144.down) (toBig block145.down)) (joinBig (toBig block146.down) (toBig block147.down))) (joinBig (joinBig (toBig block148.down) (toBig block149.down)) (joinBig (toBig block150.down) (toBig block151.down)))) (joinBig (joinBig (joinBig (toBig block152.down) (toBig block153.down)) (joinBig (toBig block154.down) (toBig block155.down))) (joinBig (joinBig (toBig block156.down) (toBig block157.down)) (joinBig (toBig block158.down) (toBig block159.down))))))
set_option maxHeartbeats 4000000 in
theorem partBig160 : CoversBig 2103626 262144 :=
  (joinBig (joinBig (joinBig (joinBig (joinBig (toBig block160.down) (toBig block161.down)) (joinBig (toBig block162.down) (toBig block163.down))) (joinBig (joinBig (toBig block164.down) (toBig block165.down)) (joinBig (toBig block166.down) (toBig block167.down)))) (joinBig (joinBig (joinBig (toBig block168.down) (toBig block169.down)) (joinBig (toBig block170.down) (toBig block171.down))) (joinBig (joinBig (toBig block172.down) (toBig block173.down)) (joinBig (toBig block174.down) (toBig block175.down))))) (joinBig (joinBig (joinBig (joinBig (toBig block176.down) (toBig block177.down)) (joinBig (toBig block178.down) (toBig block179.down))) (joinBig (joinBig (toBig block180.down) (toBig block181.down)) (joinBig (toBig block182.down) (toBig block183.down)))) (joinBig (joinBig (joinBig (toBig block184.down) (toBig block185.down)) (joinBig (toBig block186.down) (toBig block187.down))) (joinBig (joinBig (toBig block188.down) (toBig block189.down)) (joinBig (toBig block190.down) (toBig block191.down))))))
set_option maxHeartbeats 4000000 in
theorem partBig192 : CoversBig 2627914 262144 :=
  (joinBig (joinBig (joinBig (joinBig (joinBig (toBig block192.down) (toBig block193.down)) (joinBig (toBig block194.down) (toBig block195.down))) (joinBig (joinBig (toBig block196.down) (toBig block197.down)) (joinBig (toBig block198.down) (toBig block199.down)))) (joinBig (joinBig (joinBig (toBig block200.down) (toBig block201.down)) (joinBig (toBig block202.down) (toBig block203.down))) (joinBig (joinBig (toBig block204.down) (toBig block205.down)) (joinBig (toBig block206.down) (toBig block207.down))))) (joinBig (joinBig (joinBig (joinBig (toBig block208.down) (toBig block209.down)) (joinBig (toBig block210.down) (toBig block211.down))) (joinBig (joinBig (toBig block212.down) (toBig block213.down)) (joinBig (toBig block214.down) (toBig block215.down)))) (joinBig (joinBig (joinBig (toBig block216.down) (toBig block217.down)) (joinBig (toBig block218.down) (toBig block219.down))) (joinBig (joinBig (toBig block220.down) (toBig block221.down)) (joinBig (toBig block222.down) (toBig block223.down))))))
set_option maxHeartbeats 4000000 in
theorem partBig224 : CoversBig 3152202 262144 :=
  (joinBig (joinBig (joinBig (joinBig (joinBig (toBig block224.down) (toBig block225.down)) (joinBig (toBig block226.down) (toBig block227.down))) (joinBig (joinBig (toBig block228.down) (toBig block229.down)) (joinBig (toBig block230.down) (toBig block231.down)))) (joinBig (joinBig (joinBig (toBig block232.down) (toBig block233.down)) (joinBig (toBig block234.down) (toBig block235.down))) (joinBig (joinBig (toBig block236.down) (toBig block237.down)) (joinBig (toBig block238.down) (toBig block239.down))))) (joinBig (joinBig (joinBig (joinBig (toBig block240.down) (toBig block241.down)) (joinBig (toBig block242.down) (toBig block243.down))) (joinBig (joinBig (toBig block244.down) (toBig block245.down)) (joinBig (toBig block246.down) (toBig block247.down)))) (joinBig (joinBig (joinBig (toBig block248.down) (toBig block249.down)) (joinBig (toBig block250.down) (toBig block251.down))) (joinBig (joinBig (toBig block252.down) (toBig block253.down)) (joinBig (toBig block254.down) (toBig block255.down))))))
set_option maxHeartbeats 4000000 in
theorem partBig256 : CoversBig 3676490 262144 :=
  (joinBig (joinBig (joinBig (joinBig (joinBig (toBig block256.down) (toBig block257.down)) (joinBig (toBig block258.down) (toBig block259.down))) (joinBig (joinBig (toBig block260.down) (toBig block261.down)) (joinBig (toBig block262.down) (toBig block263.down)))) (joinBig (joinBig (joinBig (toBig block264.down) (toBig block265.down)) (joinBig (toBig block266.down) (toBig block267.down))) (joinBig (joinBig (toBig block268.down) (toBig block269.down)) (joinBig (toBig block270.down) (toBig block271.down))))) (joinBig (joinBig (joinBig (joinBig (toBig block272.down) (toBig block273.down)) (joinBig (toBig block274.down) (toBig block275.down))) (joinBig (joinBig (toBig block276.down) (toBig block277.down)) (joinBig (toBig block278.down) (toBig block279.down)))) (joinBig (joinBig (joinBig (toBig block280.down) (toBig block281.down)) (joinBig (toBig block282.down) (toBig block283.down))) (joinBig (joinBig (toBig block284.down) (toBig block285.down)) (joinBig (toBig block286.down) (toBig block287.down))))))
set_option maxHeartbeats 4000000 in
theorem partBig288 : CoversBig 4200778 262144 :=
  (joinBig (joinBig (joinBig (joinBig (joinBig (toBig block288.down) (toBig block289.down)) (joinBig (toBig block290.down) (toBig block291.down))) (joinBig (joinBig (toBig block292.down) (toBig block293.down)) (joinBig (toBig block294.down) (toBig block295.down)))) (joinBig (joinBig (joinBig (toBig block296.down) (toBig block297.down)) (joinBig (toBig block298.down) (toBig block299.down))) (joinBig (joinBig (toBig block300.down) (toBig block301.down)) (joinBig (toBig block302.down) (toBig block303.down))))) (joinBig (joinBig (joinBig (joinBig (toBig block304.down) (toBig block305.down)) (joinBig (toBig block306.down) (toBig block307.down))) (joinBig (joinBig (toBig block308.down) (toBig block309.down)) (joinBig (toBig block310.down) (toBig block311.down)))) (joinBig (joinBig (joinBig (toBig block312.down) (toBig block313.down)) (joinBig (toBig block314.down) (toBig block315.down))) (joinBig (joinBig (toBig block316.down) (toBig block317.down)) (joinBig (toBig block318.down) (toBig block319.down))))))
set_option maxHeartbeats 4000000 in
theorem partBig320 : CoversBig 4725066 262144 :=
  (joinBig (joinBig (joinBig (joinBig (joinBig (toBig block320.down) (toBig block321.down)) (joinBig (toBig block322.down) (toBig block323.down))) (joinBig (joinBig (toBig block324.down) (toBig block325.down)) (joinBig (toBig block326.down) (toBig block327.down)))) (joinBig (joinBig (joinBig (toBig block328.down) (toBig block329.down)) (joinBig (toBig block330.down) (toBig block331.down))) (joinBig (joinBig (toBig block332.down) (toBig block333.down)) (joinBig (toBig block334.down) (toBig block335.down))))) (joinBig (joinBig (joinBig (joinBig (toBig block336.down) (toBig block337.down)) (joinBig (toBig block338.down) (toBig block339.down))) (joinBig (joinBig (toBig block340.down) (toBig block341.down)) (joinBig (toBig block342.down) (toBig block343.down)))) (joinBig (joinBig (joinBig (toBig block344.down) (toBig block345.down)) (joinBig (toBig block346.down) (toBig block347.down))) (joinBig (joinBig (toBig block348.down) (toBig block349.down)) (joinBig (toBig block350.down) (toBig block351.down))))))
set_option maxHeartbeats 4000000 in
theorem partBig352 : CoversBig 5249354 199744 :=
  (joinBig (joinBig (joinBig (joinBig (toBig block352.down) (joinBig (toBig block353.down) (toBig block354.down))) (joinBig (toBig block355.down) (joinBig (toBig block356.down) (toBig block357.down)))) (joinBig (joinBig (toBig block358.down) (joinBig (toBig block359.down) (toBig block360.down))) (joinBig (joinBig (toBig block361.down) (toBig block362.down)) (joinBig (toBig block363.down) (toBig block364.down))))) (joinBig (joinBig (joinBig (toBig block365.down) (joinBig (toBig block366.down) (toBig block367.down))) (joinBig (joinBig (toBig block368.down) (toBig block369.down)) (joinBig (toBig block370.down) (toBig block371.down)))) (joinBig (joinBig (toBig block372.down) (joinBig (toBig block373.down) (toBig block374.down))) (joinBig (joinBig (toBig block375.down) (toBig block376.down)) (joinBig (toBig block377.down) (toBig block378.down))))))
theorem allbig : CoversBig 2378 2823232 :=
  (joinBig (joinBig (joinBig partBig0 (joinBig partBig32 partBig64)) (joinBig partBig96 (joinBig partBig128 partBig160))) (joinBig (joinBig partBig192 (joinBig partBig224 partBig256)) (joinBig partBig288 (joinBig partBig320 partBig352))))

set_option maxHeartbeats 4000000 in
theorem allTail (u : ℕ) (hu : u ≤ 51) (ho : u%2=1) : primeTail u := by
  have hx : ∃ j < 26, u = 2*j+1 := ⟨u/2, by omega, by omega⟩
  obtain ⟨j,hj,rfl⟩ := hx
  interval_cases j
  · exact tail1 range1
  · exact tail3 range3
  · exact tail5 range5
  · exact tail7 range7
  · exact tail9
  · exact tail11 range11
  · exact tail13 range13
  · exact tail15 range15
  · exact tail17 range17
  · exact tail19 range19
  · exact tail21
  · exact tail23 range23
  · exact tail25
  · exact tail27
  · exact tail29 range29
  · exact tail31 range31
  · exact tail33 range33
  · exact tail35 range35
  · exact tail37 range37
  · exact tail39
  · exact tail41 range41
  · exact tail43 range43
  · exact tail45
  · exact tail47 range47
  · exact tail49
  · exact tail51 range51

end Fresh

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a084653.main) :=
  Fresh.finish (Fresh.reduced Fresh.allTail Fresh.below53 Fresh.allbig)
