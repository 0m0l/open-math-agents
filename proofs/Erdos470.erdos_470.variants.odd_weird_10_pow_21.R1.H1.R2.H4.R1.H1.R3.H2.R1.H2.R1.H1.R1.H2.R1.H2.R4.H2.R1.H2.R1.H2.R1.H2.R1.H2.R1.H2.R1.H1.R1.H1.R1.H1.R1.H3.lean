import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Divisors of 825 and the extra prime 19

Credit: @para1lel. This is the primitive abundant case from the Fang 2022
bound. See @willdannemann-code, PR 276461, for the neighboring exponent.

The proper divisors of 825 cover [23,600]. Scales from the coprime cofactor
are close enough because 19 is available between successive large factors.
The only gaps lie below 23. The excess avoids them by divisibility by 3, 19
or 25, depending on the exponent of 11. A weighted product estimate using
primitive abundance bounds this exponent and settles the last case.
-/

namespace OddWeirdNineteen
open Finset

private def bits : List ℕ → ℕ
  | [] => 1
  | d :: ds => let b := bits ds; b ||| (b <<< d)

private lemma sum_of_bit {ds : List ℕ} (hd : ds.Nodup) {x : ℕ}
    (h : (bits ds).testBit x = true) :
    ∃ T ⊆ ds.toFinset, ∑ i ∈ T, i = x := by
  induction ds generalizing x with
  | nil =>
    rw [bits, show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.testBit_two_pow_sub_one] at h
    have hx : x < 1 := of_decide_eq_true h
    exact ⟨∅, empty_subset _, by simp [show x = 0 by omega]⟩
  | cons d ds ih =>
    rw [List.nodup_cons] at hd
    rw [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨hle, h⟩
    · obtain ⟨T, ht, hs⟩ := ih hd.2 h
      exact ⟨T, ht.trans (subset_insert _ _), hs⟩
    · obtain ⟨T, ht, hs⟩ := ih hd.2 h
      have hnot : d ∉ T := fun h' => hd.1 (List.mem_toFinset.mp (ht h'))
      exact ⟨insert d T, insert_subset_insert d ht, by rw [sum_insert hnot, hs]; omega⟩

private def seed : List ℕ :=
  [1, 3, 5, 11, 15, 25, 33, 55, 75, 165, 275]

private lemma bit_interval {a b k x : ℕ} (h : (b >>> a) % 2 ^ k = 2 ^ k - 1)
    (hl : a ≤ x) (hu : x - a < k) : b.testBit x = true := by
  have he : ((b >>> a) % 2 ^ k).testBit (x - a) = (2 ^ k - 1).testBit (x - a) :=
    congrArg (fun n : ℕ => n.testBit (x - a)) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.add_sub_of_le hl, decide_eq_true hu, Bool.true_and] at he
  exact he

private lemma seed_sum (x : ℕ) (hx : x ≤ 600) (hx' : 23 ≤ x ∨ 3 ∣ x ∨ 19 ∣ x ∨ 25 ∣ x) :
    ∃ T ⊆ seed.toFinset, ∑ i ∈ T, i = x := by
  apply sum_of_bit (by decide : seed.Nodup)
  by_cases h : 23 ≤ x
  · have mask : (bits seed >>> 23) % 2 ^ 600 = 2 ^ 600 - 1 := by decide +kernel
    exact bit_interval mask h (by omega)
  · have small : bits seed % 2 ^ 23 = 4184955 := by decide +kernel
    have ok : ∀ i : Fin 23, 3 ∣ i.val ∨ 19 ∣ i.val ∨ 25 ∣ i.val → Nat.testBit 4184955 i.val = true := by decide
    have hb : Nat.testBit (bits seed % 2 ^ 23) x = true := by
      rw [small]
      exact ok ⟨x, by omega⟩ (hx'.resolve_left h)
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hb
    exact hb.2

private lemma seed_dvd {d : ℕ} (hd : d ∈ seed.toFinset) : d ∣ 825 ∧ d < 825 := by
  have h : ∀ d ∈ seed, d ∣ (825 : ℕ) ∧ d < 825 := by decide
  exact h d (List.mem_toFinset.mp hd)

/-- Once 19 is available, a factor up to 150 · 19 can be inserted while
keeping the ratio between successive divisors at most 150. -/
private lemma first_crossing {p : ℕ} (hp : 19 < p) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q ≤ 2850) (h : p ≤ 150 * (19 * ∏ q ∈ S, q)) :
    ∃ z, z ∣ (19 * ∏ q ∈ S, q) ∧ z < p ∧ p ≤ 150 * z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨19, dvd_mul_right _ _, hp, by simpa using h⟩
  | @insert q S hq ih =>
    rw [prod_insert hq] at h ⊢
    have hd : 19 * (∏ r ∈ S, r) ∣ 19 * (q * ∏ r ∈ S, r) :=
      mul_dvd_mul_left _ (dvd_mul_left _ _)
    by_cases hsmall : 19 * (∏ r ∈ S, r) < p
    · by_cases hnew : 19 * (q * ∏ r ∈ S, r) < p
      · exact ⟨_, dvd_refl _, hnew, h⟩
      by_cases hmid : q * (∏ r ∈ S, r) < p
      · exact ⟨_, dvd_mul_left _ _, hmid, by omega⟩
      refine ⟨_, hd, hsmall, (le_of_not_gt hmid).trans ?_⟩
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (hs q (mem_insert_self _ _))
    obtain ⟨z, hz, hzp, hpz⟩ := ih (fun r hr => hs r (mem_insert_of_mem hr)) (by omega)
    exact ⟨z, hz.trans hd, hzp, hpz⟩

/-- Among the six other primes one is 19 and the rest are at least 23.
Each contributes its square or a factor exceeding 2850. -/
private lemma prime_bound {m p k : ℕ} (hm : m < 2 * 10 ^ 18 * 360 ^ k)
    (hc : 7 + k ≤ m.primeFactors.card) (hr : ∀ r ∈ m.primeFactors, r = 19 ∨ 23 ≤ r)
    (h19 : 19 ∈ m.primeFactors) (hp : p ∈ m.primeFactors) (hl : 150 < p) :
    p ≤ 150 * ∏ r ∈ m.primeFactors.filter (fun q => q < p ∧ q ≤ 2850), r := by
  let S := m.primeFactors.filter (fun q => q < p ∧ q ≤ 2850)
  have hS : 19 ∈ S := mem_filter.mpr ⟨h19, by omega, by decide⟩
  by_cases hsmall : p ≤ 2850
  · have hprod : 0 < ∏ q ∈ S, q := prod_pos fun q h =>
      (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos
    have hle := Nat.le_of_dvd hprod (dvd_prod_of_mem (fun q : ℕ => q) hS)
    exact hsmall.trans (Nat.mul_le_mul_left 150 hle)
  let P := ∏ r ∈ S, r
  let f (q : ℕ) := q * if q < p ∧ q ≤ 2850 then q else 1
  have hprod : (∏ r ∈ m.primeFactors, f r) ≤ m * P := by
    unfold f P S
    rw [prod_mul_distrib, ← prod_filter]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.pos_of_ne_zero
      (Nat.mem_primeFactors.mp hp).2.2) (Nat.prod_primeFactors_dvd m))
  have h19' : 19 ∈ m.primeFactors.erase p := mem_erase.mpr ⟨by omega, h19⟩
  have htail : 529 ^ (5 + k) ≤ ∏ r ∈ (m.primeFactors.erase p).erase 19, f r := by
    have hcard : 5 + k ≤ ((m.primeFactors.erase p).erase 19).card := by
      rw [card_erase_of_mem h19', card_erase_of_mem hp]; omega
    refine (Nat.pow_le_pow_right (by decide : 0 < 529) hcard).trans ?_
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have hrq := (hr q (mem_of_mem_erase (mem_of_mem_erase hq))).resolve_left (mem_erase.mp hq).1
    unfold f
    split
    · exact Nat.mul_le_mul hrq hrq
    · omega
  have hf19 : f 19 = 361 := by unfold f; rw [if_pos ⟨by omega, by decide⟩]
  have hfp : f p = p := by simp [f]
  have htail' : 529 ^ 5 * 360 ^ k ≤ ∏ r ∈ (m.primeFactors.erase p).erase 19, f r := by
    rw [pow_add] at htail
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 360 ≤ 529) k)).trans htail
  have h := calc
    (p * (361 * 529 ^ 5)) * 360 ^ k = p * (361 * (529 ^ 5 * 360 ^ k)) := by ac_rfl
    _ ≤ f p * (f 19 * ∏ r ∈ (m.primeFactors.erase p).erase 19, f r) :=
      Nat.mul_le_mul hfp.ge (Nat.mul_le_mul hf19.ge htail')
    _ = ∏ r ∈ m.primeFactors, f r := by rw [mul_prod_erase _ f h19', mul_prod_erase _ f hp]
    _ ≤ m * P := hprod
    _ ≤ 2 * 10 ^ 18 * 360 ^ k * P := Nat.mul_le_mul_right P hm.le
    _ = (2 * 10 ^ 18 * P) * 360 ^ k := by ac_rfl
  change p ≤ 150 * P
  have hbound := Nat.le_of_mul_le_mul_right h (by positivity)
  norm_num at hbound
  omega

/-- With seven distinct prime factors, the scales can be decreased without
losing a factor greater than 150. -/
private lemma previous_scale {m t k : ℕ} (hm : m < 2 * 10 ^ 18 * 360 ^ k)
    (hc : 7 + k ≤ m.primeFactors.card) (hr : ∀ r ∈ m.primeFactors, r = 19 ∨ 23 ≤ r)
    (h19 : 19 ∈ m.primeFactors)
    (ht : t ∣ m) (ht' : 1 < t) (hm0 : 0 < m) :
    ∃ s, s ∣ m ∧ s < t ∧ t ≤ 150 * s := by
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpt : p ∣ t := Nat.minFac_dvd _
  obtain ⟨u, hu⟩ := hpt
  have hu' : 0 < u := Nat.pos_of_ne_zero fun he => by rw [he, mul_zero] at hu; omega
  by_cases h : p ≤ 150
  · refine ⟨u, (dvd_mul_left u p).trans (hu ▸ ht), ?_, ?_⟩
    · simpa only [one_mul, ← hu] using Nat.mul_lt_mul_of_pos_right hp.one_lt hu'
    · exact hu.le.trans (Nat.mul_le_mul_right u h)
  let S := m.primeFactors.filter (fun q => q < p ∧ q ≤ 2850)
  have hsub : S ⊆ m.primeFactors := filter_subset _ _
  have hprod : (∏ q ∈ S, q) ∣ m :=
    (prod_dvd_prod_of_subset S m.primeFactors (fun x => x) hsub).trans
      (Nat.prod_primeFactors_dvd m)
  have hcop : (∏ q ∈ S, q).Coprime t := by
    rw [Nat.coprime_prod_left_iff]
    intro q hq
    have hq' := (Nat.mem_primeFactors.mp (hsub hq)).1
    apply hq'.coprime_iff_not_dvd.mpr
    intro hd
    have hle : p ≤ q := Nat.minFac_le_of_dvd hq'.one_lt hd
    exact (mem_filter.mp hq).2.1.not_ge hle
  have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_mul_right p u).trans (hu ▸ ht), hm0.ne'⟩
  have hS : 19 ∈ S := mem_filter.mpr ⟨h19, by omega, by decide⟩
  have hb : p ≤ 150 * ∏ q ∈ S, q := prime_bound hm hc hr h19 hpm (by omega)
  rw [← mul_prod_erase S (fun x => x) hS] at hb
  obtain ⟨z, hz, hzp, hpz⟩ := first_crossing (p := p) (by omega) (S.erase 19)
    (fun q hq => (mem_filter.mp (mem_of_mem_erase hq)).2.2) hb
  rw [mul_prod_erase S (fun x => x) hS] at hz
  have hut : u ∣ t := hu.symm ▸ dvd_mul_left u p
  refine ⟨z * u, ((hcop.of_dvd_left hz).of_dvd_right hut).mul_dvd_of_dvd_of_dvd
    (hz.trans hprod) (hut.trans ht), ?_, ?_⟩
  · exact (Nat.mul_lt_mul_of_pos_right hzp hu').trans_eq hu.symm
  · rw [← mul_assoc]
    exact hu.le.trans (Nat.mul_le_mul_right u hpz)

/-- A block indexed by `t` cannot meet one from a smaller scale since
its projection onto the prime factors of `m` is exactly `t`. -/
private def supported (m t : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∃ a d : ℕ, a ∣ m ∧ a ≤ t ∧ d ∈ seed.toFinset ∧ x = a * d

private lemma scale_cover {m k : ℕ} (hm0 : 0 < m) (hm : m < 2 * 10 ^ 18 * 360 ^ k)
    (hc : 7 + k ≤ m.primeFactors.card) (hr : ∀ r ∈ m.primeFactors, r = 19 ∨ 23 ≤ r)
    (h19 : 19 ∈ m.primeFactors)
    (hcop : m.Coprime 825) (t : ℕ) (ht : t ∣ m)
    (x : ℕ) (hxl : 23 ≤ x) (hx : x ≤ 600 * t) :
    ∃ S, supported m t S ∧ ∑ d ∈ S, d = x := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht hm0
    by_cases ht1 : t = 1
    · obtain ⟨S, hs, hsum⟩ := seed_sum x (by omega) (.inl hxl)
      exact ⟨S, fun d hd => ⟨1, d, one_dvd _, ht0, hs hd, (one_mul _).symm⟩, hsum⟩
    obtain ⟨s, hsm, hst, hts⟩ := previous_scale hm hc hr h19 ht (by omega) hm0
    have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hsm hm0
    let q := (x - 23) / t
    let y := 3 * (q / 3)
    have hy : y ≤ q := Nat.mul_div_le _ _
    have hy' : q < y + 3 := by
      have := Nat.div_add_mod q 3
      unfold y
      omega
    have hq : q ≤ 600 := Nat.div_le_of_le_mul (by rw [mul_comm]; omega)
    obtain ⟨S, hs, hsum⟩ := seed_sum y (hy.trans hq) (.inr (.inl (dvd_mul_right _ _)))
    have hsub : 23 ≤ x - t * y := by
      have := (Nat.mul_le_mul_left t hy).trans (Nat.mul_div_le (x - 23) t)
      omega
    have hupper : x - t * y ≤ 600 * s := by
      have hlt : x - 23 < t * (q + 1) := Nat.lt_mul_div_succ _ ht0
      have := hlt.trans_le (Nat.mul_le_mul_left t hy')
      rw [mul_add] at this
      omega
    obtain ⟨T, hT, hTsum⟩ := ih s hst hsm _ hsub hupper
    let U := S.image (fun d => t * d)
    have hU : ∀ w ∈ U, ∃ d ∈ seed.toFinset, t * d = w := by
      intro w hw
      obtain ⟨d, hd, he⟩ := mem_image.mp hw
      exact ⟨d, hs hd, he⟩
    have hd : Disjoint T U := by
      refine disjoint_left.mpr ?_
      intro w hw hw'
      obtain ⟨a, d, ham, has, hd, he⟩ := hT w hw
      obtain ⟨e, _, he'⟩ := hU w hw'
      have htd : t ∣ a * d := ⟨e, he.symm.trans he'.symm⟩
      have hta := ((hcop.of_dvd_left ht).of_dvd_right (seed_dvd hd).1).dvd_of_dvd_mul_right htd
      have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos ham hm0) hta
      omega
    refine ⟨T ∪ U, ?_, ?_⟩
    · intro w hw
      rcases mem_union.mp hw with hw | hw
      · obtain ⟨a, d, ham, has, hd, he⟩ := hT w hw
        exact ⟨a, d, ham, has.trans hst.le, hd, he⟩
      · obtain ⟨d, hd, he⟩ := hU w hw
        exact ⟨t, d, ht, le_rfl, hd, he.symm⟩
    · have hu : ∑ i ∈ U, i = t * y := by
        unfold U
        rw [sum_image (fun a _ b _ e => Nat.eq_of_mul_eq_mul_left ht0 e), ← mul_sum, hsum]
      rw [sum_union hd, hTsum, hu]
      omega

open ArithmeticFunction

private lemma sigma_lt {n r : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hr : r ∣ n) (hlt : r < n) : sigma 1 r < 2 * r := by
  have h := hd r (Nat.mem_properDivisors.mpr ⟨hr, hlt⟩)
  unfold Nat.Deficient at h
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

/-- The old divisors of `r` contribute once and every other divisor
contributes eleven times a divisor of `n/11`. -/
private lemma excess_le {n r a : ℕ} (hn : 0 < n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (he : n = 11 ^ (a + 1) * r) (hcop : Nat.Coprime 11 r) :
    sigma 1 n - 2 * n ≤ 2 * r := by
  have hu : n = 11 * (11 ^ a * r) := by rw [he, pow_succ']; ring
  have hlo : 11 ^ a * r < n := by omega
  have h₁ := sigma_lt hd (show 11 ^ a * r ∣ n from ⟨11, hu.trans (mul_comm _ _)⟩) hlo
  have h₂ := sigma_lt hd (show r ∣ n from ⟨_, he.trans (mul_comm _ _)⟩)
    (lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < 11 ^ a * r) (dvd_mul_left _ _)) hlo)
  have hs : sigma 1 n = 11 * sigma 1 (11 ^ a * r) + sigma 1 r := by
    rw [he, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (a+1)).gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left a).gcd_eq_one,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 11), sum_range_succ']
    simp only [pow_succ', ← mul_sum, pow_zero]
    ring
  omega

/-- For the critical point 132, apply the elementary inequality
(1+x)^133 ≥ 1 + 133x for x ≥ -1. -/
private lemma weight_bound (q : ℕ) : 360 * q ^ 133 ≤ q * (q + 1) ^ 133 := by
  by_cases h : q = 0
  · simp [h]
  have hq : 0 < (q : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero h
  let x := ((132 : ℚ) - q) / (133 * q)
  have hx : -1 ≤ x := by
    unfold x
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hB := one_add_mul_le_pow (show -2 ≤ x by linarith) 133
  have hx' : 1 + 133 * x = 132 / (q : ℚ) := by
    unfold x
    field_simp
    ring
  have hy : 1 + x = (132 * (q + 1 : ℚ)) / (133 * (q : ℚ)) := by
    unfold x
    field_simp
    ring
  norm_num only [Nat.cast_ofNat] at hB
  rw [hx', hy, div_pow, div_le_div_iff₀ hq (by positivity), mul_pow, mul_pow] at hB
  have hconst : 360 * (132 : ℚ) ^ 133 ≤ 132 * 133 ^ 133 := by norm_num
  have hout : (360 : ℚ) * (q : ℚ) ^ 133 ≤ q * (q + 1 : ℚ) ^ 133 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℚ) < 132 ^ 133 by positivity)
    calc
      _ = (360 * 132 ^ 133) * (q : ℚ) ^ 133 := by ac_rfl
      _ ≤ (132 * 133 ^ 133) * (q : ℚ) ^ 133 := mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = 132 * (133 ^ 133 * (q : ℚ) ^ 133) := by rw [mul_assoc]
      _ ≤ _ := hB.trans_eq (by ac_rfl)
  exact_mod_cast hout

private lemma sigma_product (R : Finset ℕ) (hp : ∀ q ∈ R, Nat.Prime q) :
    sigma 1 (∏ q ∈ R, q) = ∏ q ∈ R, (q + 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hpR ih =>
    have hpp := hp p (mem_insert_self _ _)
    have hpr := fun q hq => hp q (mem_insert_of_mem hq)
    have hc : Nat.Coprime (∏ q ∈ R, q) p := by
      rw [Nat.coprime_prod_left_iff]
      intro q hq
      apply (hpr q hq).coprime_iff_not_dvd.mpr
      intro hd
      exact hpR (((Nat.prime_dvd_prime_iff_eq (hpr q hq) hpp).mp hd) ▸ hq)
    have hs : sigma 1 p = p + 1 := by
      conv_lhs => rw [← pow_one p]
      rw [sigma_one_apply_prime_pow hpp]
      simp [sum_range_succ, Nat.add_comm]
    rw [prod_insert hpR, prod_insert hpR,
      isMultiplicative_sigma.map_mul_of_coprime hc.symm.gcd_eq_one, hs, ih hpr]

/-- The deficiency constraint strengthens the size bound. It rules out
having the remaining primes all near the minimum of the weight. -/
private lemma product_estimate {k : ℕ} (R : Finset ℕ) (hp : ∀ q ∈ R, Nat.Prime q)
    (hc : 6 + k ≤ R.card)
    (hd : 39940400 * (∏ q ∈ R, (q + 1)) ≤ 41726850 * (∏ q ∈ R, q)) :
    6200000000000 * 360 ^ k ≤ ∏ q ∈ R, q := by
  let A := ∏ q ∈ R, q
  let B := ∏ q ∈ R, (q + 1)
  let F := ∏ q ∈ R, q
  have hw : 360 ^ (6 + k) * A ^ 133 ≤ F * B ^ 133 := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 360) hc)).trans ?_
    unfold A B F
    rw [← prod_const, ← prod_pow, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => weight_bound q)
  have ha : 0 < A := prod_pos (fun q hq => (hp q hq).pos)
  have h : 0 < 41726850 ^ 133 * A ^ 133 := by positivity
  apply Nat.le_of_mul_le_mul_right _ h
  calc
    _ = (6200000000000 * 41726850 ^ 133) * (360 ^ k * A ^ 133) := by ac_rfl
    _ ≤ (360 ^ 6 * 39940400 ^ 133) * (360 ^ k * A ^ 133) :=
        Nat.mul_le_mul_right _ (by decide +kernel)
    _ = 39940400 ^ 133 * (360 ^ (6 + k) * A ^ 133) := by rw [pow_add]; ac_rfl
    _ ≤ 39940400 ^ 133 * (F * B ^ 133) := Nat.mul_le_mul_left _ hw
    _ = F * (39940400 * B) ^ 133 := by rw [mul_pow]; ac_rfl
    _ ≤ F * (41726850 * A) ^ 133 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
    _ = _ := by rw [mul_pow]

private lemma sigma_value {a b c d : ℕ} (hc : Nat.Coprime a b)
    (ha : sigma 1 a = c) (hb : sigma 1 b = d) : sigma 1 (a * b) = c * d := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc.gcd_eq_one, ha, hb]

private lemma sigma_base : sigma 1 20863425 = 39940400 := by
  have h1 : sigma 1 (3 ^ 1) = 4 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]; decide
  have h2 : sigma 1 (5 ^ 2) = 31 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; decide
  have h3 : sigma 1 (11 ^ 4) = 16105 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]; decide
  have h4 : sigma 1 (19 ^ 1) = 20 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 19)]; decide
  have hm := sigma_value (by decide : Nat.Coprime (3 ^ 1) (5 ^ 2)) h1 h2
  have hm' := sigma_value (by decide : Nat.Coprime (11 ^ 4) (19 ^ 1)) h3 h4
  have he := sigma_value (by decide : Nat.Coprime (3 ^ 1 * 5 ^ 2) (11 ^ 4 * 19 ^ 1)) hm hm'
  exact he

/-- With four or more factors of 11 the remaining primes occur only once.
Any further factor would cost at least 11, contradicting the size bound. -/
private lemma terminal {n m a k : ℕ} (hn : n < 14 * 10 ^ 20 * 360 ^ k) (hn0 : 0 < n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (he : n = 11 ^ (a + 1) * (75 * m))
    (hc : 7 + k ≤ m.primeFactors.card) (hr : ∀ r ∈ m.primeFactors, r = 19 ∨ 23 ≤ r)
    (h19 : 19 ∈ m.primeFactors) (ha : 3 ≤ a) : 25 ∣ sigma 1 n := by
  let R := m.primeFactors.erase 19
  let A := ∏ q ∈ R, q
  have hp : ∀ q ∈ R, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp (mem_of_mem_erase h)).1
  have hA : 0 < A := prod_pos fun q h => (hp q h).pos
  have hcop : Nat.Coprime 20863425 A := by
    apply Nat.Coprime.symm
    rw [Nat.coprime_prod_left_iff]
    intro q hq
    apply (hp q hq).coprime_iff_not_dvd.mpr
    have hl := (hr q (mem_of_mem_erase hq)).resolve_left (mem_erase.mp hq).1
    rw [show (20863425 : ℕ) = 3 * 5 ^ 2 * 11 ^ 4 * 19 by decide,
      (hp q hq).dvd_mul, (hp q hq).dvd_mul, (hp q hq).dvd_mul]
    rintro (((h | h) | h) | h)
    · have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) ((hp q hq).dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by decide : 0 < 11) ((hp q hq).dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by decide : 0 < 19) h; omega
  have hσ : sigma 1 (20863425 * A) = 39940400 * (∏ q ∈ R, (q + 1)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop.gcd_eq_one, sigma_base, sigma_product R hp]
  have hm : 19 * A ∣ m := by
    unfold A R
    rw [mul_prod_erase _ (fun r => r) h19]
    exact Nat.prod_primeFactors_dvd _
  obtain ⟨u, hu⟩ := hm
  let v := 11 ^ (a - 3) * u
  have he' : n = 20863425 * A * v := by
    unfold v
    rw [he, hu, show a + 1 = 4 + (a - 3) by omega, pow_add]
    ring
  have hv : 0 < v := Nat.pos_of_dvd_of_pos ⟨_, he'.trans (mul_comm _ _)⟩ hn0
  by_cases hv1 : v = 1
  · rw [he', hv1, mul_one, hσ]
    exact dvd_mul_of_dvd_left (by decide) _
  have hv11 : 11 ≤ v := by
    let q := v.minFac
    have hq : Nat.Prime q := Nat.minFac_prime hv1
    have hqd : q ∣ v := Nat.minFac_dvd _
    have hlow : 11 ≤ q := by
      rcases hq.dvd_mul.mp hqd with h | h
      · exact ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp
          (hq.dvd_of_dvd_pow h)).ge
      have hqm := h.trans (show u ∣ m from ⟨_, hu.trans (mul_comm _ _)⟩)
      have hrq := hr q (Nat.mem_primeFactors.mpr ⟨hq, hqm, (Nat.mem_primeFactors.mp h19).2.2⟩)
      omega
    exact hlow.trans (Nat.le_of_dvd hv hqd)
  have hdv : 20863425 * A ∣ n := ⟨v, he'⟩
  have hlt : 20863425 * A < n := by
    have h := Nat.mul_lt_mul_of_pos_left (show 1 < v by omega) (Nat.mul_pos (by decide : 0 < 20863425) hA)
    rwa [mul_one, ← he'] at h
  have hb := sigma_lt hd hdv hlt
  rw [hσ, ← mul_assoc] at hb
  have hcard : 6 + k ≤ R.card := by unfold R; rw [card_erase_of_mem h19]; omega
  have hA' : 6200000000000 * 360 ^ k ≤ A := product_estimate R hp hcard hb.le
  have hmin := (Nat.mul_le_mul (Nat.mul_le_mul_left 20863425 hA') hv11).trans_lt
    (he'.symm.trans_lt hn)
  clear * - hmin
  norm_num at hmin
  omega

private lemma residues {n m a k : ℕ} (hn : n < 14 * 10 ^ 20 * 360 ^ k) (hn0 : 0 < n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (he : n = 11 ^ (a + 1) * (75 * m))
    (hcop : Nat.Coprime 11 (75 * m)) (hc : 7 + k ≤ m.primeFactors.card)
    (hr : ∀ r ∈ m.primeFactors, r = 19 ∨ 23 ≤ r) (h19 : 19 ∈ m.primeFactors)
    (h3 : 3 ∣ n) (h19n : 19 ∣ n) (h25 : 25 ∣ n) :
    3 ∣ sigma 1 n - 2 * n ∨ 19 ∣ sigma 1 n - 2 * n ∨ 25 ∣ sigma 1 n - 2 * n := by
  by_cases ha : 3 ≤ a
  · exact .inr (.inr (Nat.dvd_sub (terminal hn hn0 hd he hc hr h19 ha) (dvd_mul_of_dvd_right h25 _)))
  have hf : sigma 1 (11 ^ (a + 1)) ∣ sigma 1 n := by
    conv_rhs => rw [he]
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left _).gcd_eq_one]
    exact dvd_mul_right _ _
  have hl : 3 ∣ sigma 1 (11 ^ (a + 1)) ∨ 19 ∣ sigma 1 (11 ^ (a + 1)) := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
    interval_cases a <;> decide
  rcases hl with h | h
  · exact .inl (Nat.dvd_sub (h.trans hf) (dvd_mul_of_dvd_right h3 _))
  · exact .inr (.inl (Nat.dvd_sub (h.trans hf) (dvd_mul_of_dvd_right h19n _)))

private lemma many_primes {n m a k : ℕ} (hm : 0 < m)
    (he : n = 11 ^ (a + 1) * (75 * m)) (hc : 10 + k ≤ n.primeFactors.card) :
    7 + k ≤ m.primeFactors.card := by
  have hsub : n.primeFactors ⊆ ({3, 5, 11} : Finset ℕ) ∪ m.primeFactors := by
    rw [he, Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_pow _ (by omega), (by decide : Nat.Prime 11).primeFactors,
        Nat.primeFactors_mul (by decide) hm.ne',
        show (75 : ℕ).primeFactors = {3, 5} by
          rw [show (75 : ℕ) = 3 * 5 ^ 2 by decide, Nat.primeFactors_mul (by decide) (by decide),
            Nat.primeFactors_pow _ (by decide), (by decide : Nat.Prime 5).primeFactors,
            (by decide : Nat.Prime 3).primeFactors]
          decide]
    intro p hp
    simp only [mem_union, mem_insert, mem_singleton] at hp ⊢
    tauto
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [show ({3, 5, 11} : Finset ℕ).card = 3 by decide] at h
  omega

private lemma finish {n m k : ℕ} (hn : 0 < n) (ha : n.Abundant) (hm0 : 0 < m)
    (hm : m < 2 * 10 ^ 18 * 360 ^ k) (hc : 7 + k ≤ m.primeFactors.card)
    (hr : ∀ r ∈ m.primeFactors, r = 19 ∨ 23 ≤ r) (h19 : 19 ∈ m.primeFactors)
    (hcop : m.Coprime 825)
    (hdvd : m * 825 ∣ n) (he : sigma 1 n - 2 * n ≤ 600 * m)
    (he3 : 3 ∣ sigma 1 n - 2 * n ∨ 19 ∣ sigma 1 n - 2 * n ∨ 25 ∣ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  let E := sigma 1 n - 2 * n
  obtain ⟨T, ht, hsum⟩ : ∃ T, supported m m T ∧ ∑ d ∈ T, d = E := by
    by_cases hl : 23 ≤ E
    · exact scale_cover hm0 hm hc hr h19 hcop m (dvd_refl _) E hl he
    obtain ⟨T, ht, hsum⟩ := seed_sum E (by omega) (.inr he3)
    exact ⟨T, fun d hd => ⟨1, d, one_dvd _, hm0, ht hd, (one_mul _).symm⟩, hsum⟩
  have hsub : T ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨a, d, ham, hle, hd, rfl⟩ := ht x hx
    obtain ⟨hdvd', hlt⟩ := seed_dvd hd
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mul_dvd_mul ham hdvd').trans hdvd,
      (Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_dvd_of_pos ham hm0)).trans_le
        ((Nat.mul_le_mul_right _ hle).trans (Nat.le_of_dvd hn hdvd))⟩
  refine ⟨hn, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  unfold E at hsum
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  unfold Nat.Abundant at ha
  omega

/-- This also handles additional distinct primes and a correspondingly
larger bound on n. -/
theorem pseudoperfect_of_nineteen {n k : ℕ} (hn : n < 14 * 10 ^ 20 * 360 ^ k)
    (ho : Odd n) (ha : n.Abundant) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hc : 10 + k ≤ n.primeFactors.card) (h9 : ¬ 9 ∣ n) (h7 : ¬ 7 ∣ n)
    (h11 : 11 ∣ n) (h5 : n.factorization 5 = 2) (h13 : ¬ 13 ∣ n) (h17 : ¬ 17 ∣ n)
    (h19 : 19 ∣ n) : n.Pseudoperfect := by
  have hn0 := ho.pos
  have hp : Nat.Prime 11 := by decide
  have hc11 := Nat.coprime_ordCompl hp hn0.ne'
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n 11
  obtain ⟨a, ha11⟩ := Nat.exists_eq_succ_of_ne_zero
    (hp.factorization_pos_of_dvd hn0.ne' h11).ne'
  rw [ha11] at hc11 hsplit
  have h25 : 25 ∣ n := by
    have h := Nat.ordProj_dvd n 5
    rw [h5] at h
    exact h
  have h75 : 75 ∣ n :=
    (by decide : Nat.Coprime 3 25).mul_dvd_of_dvd_of_dvd h3 h25
  have hbase : 75 ∣ n / 11 ^ (a + 1) := by
    apply ((by decide : Nat.Coprime 11 75).pow_left (a + 1)).symm.dvd_of_dvd_mul_left
    rw [hsplit]
    exact h75
  obtain ⟨m, hm⟩ := hbase
  rw [hm] at hc11 hsplit
  have he : n = 11 ^ (a + 1) * (75 * m) := hsplit.symm
  have hdiv : 75 * m ∣ n := ⟨_, he.trans (mul_comm _ _)⟩
  have hm0 := Nat.pos_of_dvd_of_pos ((dvd_mul_left m 75).trans hdiv) hn0
  have hdvd : m * 825 ∣ n := by
    refine ⟨11 ^ a, ?_⟩
    rw [he, pow_succ]
    ring
  have hmb : m < 2 * 10 ^ 18 * 360 ^ k := by
    have hlt := (Nat.le_of_dvd hn0 hdvd).trans_lt hn
    clear * - hlt
    norm_num at hlt ⊢
    omega
  have h3m : ¬ 3 ∣ m := fun h => h9
    ((show 9 ∣ 75 * m from Nat.mul_dvd_mul (by decide : 3 ∣ 75) h).trans hdiv)
  have h5m : ¬ 5 ∣ m := by
    intro h
    have hpow : 5 ^ 3 ∣ n := (Nat.mul_dvd_mul (by decide : 25 ∣ 75) h).trans hdiv
    have hle := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn0.ne').mp hpow
    rw [h5] at hle
    exact (by decide : ¬ 3 ≤ 2) hle
  have h11m := hc11.of_dvd_right (dvd_mul_left m 75)
  have hcop : m.Coprime 825 :=
    ((((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3m).mul_left
      (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5m).pow_left 2)).mul_left h11m).symm
  have hr : ∀ r ∈ m.primeFactors, r = 19 ∨ 23 ≤ r := by
    intro r h
    obtain ⟨hp', hrm, _⟩ := Nat.mem_primeFactors.mp h
    have hrn := hrm.trans ((dvd_mul_left m 75).trans hdiv)
    have h11' := hp.coprime_iff_not_dvd.mp h11m
    by_cases hl : 23 ≤ r
    · exact .inr hl
    have small : ∀ i : Fin 23, i.val.Prime →
        i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨
        i.val = 13 ∨ i.val = 17 ∨ i.val = 19 := by decide
    have hcases : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 :=
      small ⟨r, by omega⟩ hp'
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (ho.not_two_dvd_nat hrn).elim
    · exact (h3m hrm).elim
    · exact (h5m hrm).elim
    · exact (h7 hrn).elim
    · exact (h11' hrm).elim
    · exact (h13 hrn).elim
    · exact (h17 hrn).elim
    · exact .inl rfl
  have h19m : 19 ∈ m.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨by decide, ?_, hm0.ne'⟩
    rw [he] at h19
    exact (by decide : Nat.Coprime 19 75).dvd_of_dvd_mul_left
      (((by decide : Nat.Coprime 19 11).pow_right _).dvd_of_dvd_mul_left h19)
  have hcard := many_primes hm0 he hc
  refine finish hn0 ha hm0 hmb hcard hr h19m hcop hdvd ?_ ?_
  · exact (excess_le hn0 hd he hc11).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right m (by decide))
  · exact residues hn hn0 hd he hc11 hcard hr h19m h3 h19 h25

end OddWeirdNineteen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro n hn ho ha hd h3 hc h9 _ h7 _ _ h11 h5 h13 h17 h19
  exact OddWeirdNineteen.pseudoperfect_of_nineteen (k := 0)
    (hn.trans_le (by decide)) ho ha hd h3 hc.ge h9 h7 h11 h5 h13 h17 h19

