import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2
import Mathlib

/-!
All-prime prefixes through index 946 impose simultaneous congruences from 67
certified primitive roots. If the head is a Mersenne number, its exponent
minus one is a multiple of the least common multiple of all 67 orders. The
odd-divisor case uses a Fermat congruence to exclude small odd divisors.

The odd-divisor argument and initial covering sieve are due to @Nutcasey in
R2. The preceding R1 used @builtfirst-ops's small-modulus covers.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R2.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R2.H2
-- Credit: @JJYYY-JJY

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H2_R3

open scoped BigOperators

private theorem two_ne_zero {q : ℕ} (hq : 2 < q) : (2 : ZMod q) ≠ 0 := by
  exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) hq
    ((ZMod.natCast_eq_zero_iff 2 q).mp h)

private theorem two_is_primitive {q : ℕ} [Fact q.Prime] (hc : (q.Prime ∧ 2 < q ∧
      ∀ p ∈ (q - 1).primeFactors, 2 ^ ((q - 1) / p) % q ≠ 1)) :
    IsPrimitiveRoot (2 : ZMod q) (q - 1) := by
  let d := orderOf (2 : ZMod q)
  have hdvd : d ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one (two_ne_zero hc.2.1)
  obtain ⟨m, hm⟩ := hdvd
  have hm1 : m = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨u, hu⟩ := hpm
    have heq : q - 1 = (d * u) * p := by rw [hm, hu]; ac_rfl
    have hdp : p ∣ q - 1 := by rw [heq]; exact dvd_mul_left _ _
    have hmem : p ∈ (q - 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hdp, by have := hc.2.1; omega⟩
    have hquot : (q - 1) / p = d * u := by rw [heq, Nat.mul_div_cancel _ hp.pos]
    have hz : (2 : ZMod q) ^ ((q - 1) / p) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hquot ▸ dvd_mul_right d u)
    have hcst : ((2 ^ ((q - 1) / p) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      simpa using hz
    exact hc.2.2 p hmem <|
      ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hcst).trans (Nat.mod_eq_of_lt hc.1.one_lt)
  have heq : q - 1 = orderOf (2 : ZMod q) := by simpa [hm1, d] using hm
  rw [heq]
  exact IsPrimitiveRoot.orderOf _

/-- If the head exceeds `q`, primitive-root coverage needs at most `q - 1`
terms, since a hit on zero modulo `q` is already a proper multiple. -/
private theorem dvd_head_sub_one_of_prefix {q r : ℕ} (hc : (q.Prime ∧ 2 < q ∧
      ∀ p ∈ (q - 1).primeFactors, 2 ^ ((q - 1) / p) % q ≠ 1)) (hqr : q < r)
    (hprefix : ∀ j < q - 1, (2 ^ j * (r - 1) + 1).Prime) : q ∣ r - 1 := by
  let : Fact q.Prime := ⟨hc.1⟩
  let : NeZero (q - 1) := ⟨by have := hc.2.1; omega⟩
  by_contra hdiv
  let x : ZMod q := ((r - 1 : ℕ) : ZMod q)
  have hx : x ≠ 0 := fun h => hdiv ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have ht : (-x⁻¹) ^ (q - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr (inv_ne_zero hx))
  obtain ⟨j, hj, hpow⟩ := (two_is_primitive hc).eq_pow_of_pow_eq_one ht
  have hz : ((2 ^ j * (r - 1) + 1 : ℕ) : ZMod q) = 0 := by
    push_cast
    change (2 : ZMod q) ^ j * x + 1 = 0
    rw [hpow, neg_mul, inv_mul_cancel₀ hx, neg_add_cancel]
  have hd : q ∣ (2 ^ j * (r - 1) + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hb : r ≤ (2 ^ j * (r - 1) + 1) := by
    have hmul := Nat.le_mul_of_pos_left (r - 1) (Nat.two_pow_pos j)
    omega
  exact (ne_of_lt (hqr.trans_le hb)) ((Nat.prime_dvd_prime_iff_eq hc.1 (hprefix j hj)).mp hd)

/-- The prime head itself divides the term with index `r - 1`. -/
private theorem head_exit {r : ℕ} (hr : r.Prime) (hro : 2 < r) : ¬ (2 ^ (r - 1) * (r - 1) + 1).Prime := by
  let : Fact r.Prime := ⟨hr⟩
  have hp := ZMod.pow_card_sub_one_eq_one (two_ne_zero hro)
  have hs : (((r - 1 : ℕ) : ZMod r)) + 1 = 0 := by
    calc
      _ = (((r - 1) + 1 : ℕ) : ZMod r) := by push_cast; rfl
      _ = (r : ZMod r) := by rw [Nat.sub_add_cancel hr.one_lt.le]
      _ = 0 := ZMod.natCast_self r
  have hz : ((2 ^ (r - 1) * (r - 1) + 1 : ℕ) : ZMod r) = 0 := by
    push_cast
    rw [hp, one_mul, hs]
  have hd : r ∣ (2 ^ (r - 1) * (r - 1) + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hpgt : 1 < 2 ^ (r - 1) := by have := (r - 1).lt_two_pow_self; omega
  have hrm := Nat.mul_lt_mul_of_pos_right hpgt (show 0 < r - 1 by omega)
  rw [one_mul] at hrm
  have ht : r < (2 ^ (r - 1) * (r - 1) + 1) := by
    omega
  exact fun htprime => (ne_of_lt ht) ((Nat.prime_dvd_prime_iff_eq hr htprime).mp hd)

private theorem absent_of_proper_divisor {n q x : ℕ} (hq : q.Prime) (hd : q ∣ x)
    (hlt : q < x) : x ∉ n.primeFactors := by
  intro hx
  exact (ne_of_lt hlt) ((Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hx)).mp hd)

private theorem exit_from_odd_divisor {n r q : ℕ} (hr : r ∈ n.primeFactors)
    (hr3 : r % 3 = 1) (hq : q.Prime) (hq2 : q ≠ 2) (hdiv : q ∣ r + 1) :
    2^(q-2)*(r-1)+1 ∉ n.primeFactors := by
  have rp := Nat.prime_of_mem_primeFactors hr
  have rlo := rp.two_le
  obtain ⟨s, hs⟩ := rp.odd_of_ne_two (by omega)
  have qlo := hq.two_le
  have hhalf : q ∣ (r+1)/2 := by
    have hd : q ∣ 2 * ((r+1)/2) := by rwa [show 2 * ((r+1)/2) = r+1 by omega]
    exact (hq.dvd_mul.mp hd).resolve_left fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hqle := Nat.le_of_dvd (show 0 < (r+1)/2 by omega) hhalf
  have hmem : q ∣ 2^(q-1) - 1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hq
      (Nat.coprime_two_left.mpr (hq.odd_of_ne_two hq2)))
  have hp : (2:ℕ)^(q-1) = 2^(q-2)*2 := by
    rw [show q-1 = (q-2)+1 by omega, pow_succ]
  have hpos := Nat.two_pow_pos (q-1)
  have identity : (2^(q-2)*(r-1)+1) + (2^(q-1)-1) = 2^(q-2)*(r+1) := by
    rw [show r+1 = (r-1)+2 by omega, Nat.mul_add]
    omega
  have hd : q ∣ 2^(q-2)*(r-1)+1 := by
    apply (Nat.dvd_add_iff_left hmem).mpr
    rw [identity]
    exact dvd_mul_of_dvd_right hdiv _
  have ht := Nat.mul_le_mul_right (r-1) (Nat.two_pow_pos (q-2))
  simp only [Nat.one_mul] at ht
  exact absent_of_proper_divisor hq hd (by omega)

private theorem exponent_order_dvd {r t q : ℕ} (hr : 2 < r)
    (hc : q.Prime ∧ 2 < q ∧ ∀ p ∈ (q - 1).primeFactors, 2 ^ ((q - 1) / p) % q ≠ 1)
    (hd : q ∣ r - 1) (hm : r + 1 = 2 ^ t) : q - 1 ∣ t - 1 := by
  let : Fact q.Prime := ⟨hc.1⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hrepr : (2 : ZMod q) ^ t = 2 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_pow, ← hm,
      show r + 1 = (r - 1) + 2 by omega, Nat.cast_add, hz, zero_add, Nat.cast_ofNat]
  have ht : 0 < t := by
    by_contra h
    have ht0 : t = 0 := by omega
    simp [ht0] at hm
    omega
  have hprod : (2 : ZMod q) ^ (t - 1) * 2 = 1 * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel ht, hrepr, one_mul]
  exact (two_is_primitive hc).dvd_of_pow_eq_one _ (mul_right_cancel₀ (two_ne_zero hc.2.1) hprod)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem prefix_congruences {r : ℕ} (hr : 2 < r)
    (hprefix : ∀ j ≤ 946, (2 ^ j * (r - 1) + 1).Prime) :
    804100458216126061408138213680481230348904525086577213741434661621536354066211540412059138809133708708117730732573258617730880492831893603680088206653931998206835 ∣ r - 1 ∧
    ∀ t : ℕ, r + 1 = 2 ^ t → 944781856706440495453764600955498078190209817136815341135829246700 ∣ t - 1 := by
  let s : Finset ℕ := {3, 5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83, 101, 107, 131, 139, 149, 163, 173,
    179, 181, 197, 211, 227, 269, 293, 317, 347, 349, 373, 379, 389, 419, 421, 443,
    461, 467, 491, 509, 523, 541, 547, 557, 563, 587, 613, 619, 653, 659, 661, 677,
    701, 709, 757, 773, 787, 797, 821, 827, 829, 853, 859, 877, 883, 907, 941, 947}
  have cert : ∀ q ∈ s, (q.Prime ∧ 2 < q ∧
      ∀ p ∈ (q - 1).primeFactors, 2 ^ ((q - 1) / p) % q ≠ 1) ∧ q ≤ 947 := by
    decide +kernel
  have product : (∏ q ∈ s, q) = 804100458216126061408138213680481230348904525086577213741434661621536354066211540412059138809133708708117730732573258617730880492831893603680088206653931998206835 := by
    decide +kernel
  have orders : s.lcm (fun q => q - 1) = 944781856706440495453764600955498078190209817136815341135829246700 := by
    decide +kernel
  have hrPrime : r.Prime := by
    simpa [Nat.sub_add_cancel (show 1 ≤ r by omega)] using (hprefix 0 (by decide))
  have hbig : 947 < r := by
    by_contra hsmall
    exact head_exit hrPrime hr (hprefix (r - 1) (by omega))
  have hdiv (q : ℕ) (hq : q ∈ s) : q ∣ r - 1 := by
    obtain ⟨hc, hqle⟩ := cert q hq
    exact dvd_head_sub_one_of_prefix hc (hqle.trans_lt hbig) (fun j hj => hprefix j (by omega))
  refine ⟨?_, ?_⟩
  · rw [← product]
    exact Finset.prod_primes_dvd _ (fun q hq => (cert q hq).1.1.prime) hdiv
  · intro t ht
    rw [← orders]
    exact Finset.lcm_dvd_iff.mpr (fun q hq => exponent_order_dvd hr (cert q hq).1 (hdiv q hq) ht)

/-- The remaining Mersenne heads satisfy the strengthened exponent restriction. -/
def H1 : Prop :=
  ∀ E : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    ∀ r ∈ n.primeFactors, r % 3 = 1 → ¬ ((r+1)/2).Prime →
      804100458216126061408138213680481230348904525086577213741434661621536354066211540412059138809133708708117730732573258617730880492831893603680088206653931998206835 ∣ r - 1 →
      ∀ t : ℕ, r + 1 = 2 ^ t → 944781856706440495453764600955498078190209817136815341135829246700 ∣ t - 1 →
      ∃ j ≤ B, 2 ^ j * (r - 1) + 1 ∉ n.primeFactors

/-- The remaining non-Mersenne heads have only large odd divisors of `r + 1`. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    ∀ r ∈ n.primeFactors, r % 3 = 1 → ¬ ((r+1)/2).Prime →
      804100458216126061408138213680481230348904525086577213741434661621536354066211540412059138809133708708117730732573258617730880492831893603680088206653931998206835 ∣ r - 1 →
      (∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ r + 1) →
      (∀ q, q.Prime → q ≠ 2 → q ∣ r + 1 → 3 ^ E + 1 < q) →
      ∃ j ≤ B, 2 ^ j * (r - 1) + 1 ∉ n.primeFactors

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2.H2 := by
  classical
  intro hMersenne hOther E
  obtain ⟨A, hA⟩ := hMersenne E
  obtain ⟨B, hB⟩ := hOther E
  let C := 3 ^ E + 1
  let bound := max (max A B) (max 946 C)
  have leA : A ≤ bound := (le_max_left A B).trans (le_max_left _ _)
  have leB : B ≤ bound := (le_max_right A B).trans (le_max_left _ _)
  have leSieve : 946 ≤ bound := (le_max_left 946 C).trans (le_max_right _ _)
  have leC : C ≤ bound := (le_max_right 946 C).trans (le_max_right _ _)
  refine ⟨bound, ?_⟩
  intro n hn hu hc hd he r hr hr3 hstart
  by_contra hmissing
  push Not at hmissing
  have hrgt : 2 < r := by have := (Nat.prime_of_mem_primeFactors hr).two_le; omega
  obtain ⟨hhead, hexponent⟩ := prefix_congruences hrgt
    (fun j hj => Nat.prime_of_mem_primeFactors (hmissing j (hj.trans leSieve)))
  by_cases hsmall : ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ r + 1 ∧ q ≤ C
  · obtain ⟨q, hq, hq2, hqd, hqle⟩ := hsmall
    exact exit_from_odd_divisor hr hr3 hq hq2 hqd
      (hmissing (q - 2) ((Nat.sub_le q 2).trans (hqle.trans leC)))
  · by_cases hodd : ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ r + 1
    · have hlarge : ∀ q, q.Prime → q ≠ 2 → q ∣ r + 1 → C < q := by
        intro q hq hq2 hqd
        exact lt_of_not_ge (fun hqle => hsmall ⟨q, hq, hq2, hqd, hqle⟩)
      obtain ⟨j, hj, hnot⟩ := hB n hn hu hc hd he r hr hr3 hstart hhead hodd hlarge
      exact hnot (hmissing j (hj.trans leB))
    · let t := (r + 1).primeFactorsList.length
      have hpower : r + 1 = 2 ^ t :=
        Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hq hqd =>
          by_contra fun hq2 => hodd ⟨_, hq, hq2, hqd⟩)
      obtain ⟨j, hj, hnot⟩ := hA n hn hu hc hd he r hr hr3 hstart hhead t hpower (hexponent t hpower)
      exact hnot (hmissing j (hj.trans leA))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H2_R3
