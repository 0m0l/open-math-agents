import OMAReductions.R_oeis_a246133_R1_H1_R2_H2_R1

-- Reduction oeis-a246133.R1.H1.R2.H2.R1.H3.R1 of step oeis-a246133.R1.H1.R2.H2.R1.H3
-- Credit: @Pampasgras

/-!
# Coupled harmonic structure, B_{p-5} regularity, and mod-p^8 product collision for the digit case

In the digit case (`R1.H1.R2.H2.R1.H3`), an unknown Wolstenholme prime `p ≥ 7`
(`p ≠ 16843, 2124679`, `p ∣ B_{p-3}.num`) satisfies `p^3 ∣ first`, `second / p % p ≠ 0`, and
`first / p^3 = second / p % p`, where `first` and `second` are the half-interval sums of
`w_k = (k(p-k))⁻¹` and `w_k^2` in `ZMod (p^4)`.

Proved unconditionally in this reduction:
1. `digit_case_harmonic4`: `p^3 ∣ first` forces order-4 harmonic vanishing
   `∑_{k=1}^{p-1} k⁻¹ = 0` in `ZMod (p^4)`.
2. `digit_case_harmonic3_ne_zero`: `second / p % p ≠ 0` forces non-vanishing of the order-3 cubic
   harmonic sum `∑_{k=1}^{p-1} k⁻³ ≠ 0` in `ZMod (p^3)` (exact dichotomy with the zero case).
3. `digit_case_coupled_harmonic5` & `digit_case_harmonic5_ne_zero`: from `prime_digit_test` and
   `moments_iff`, `∑ w_k = p^2 ∑ w_k^2` in `ZMod (p^4)` lifts via
   `3(k⁻¹ + (p-k)⁻¹) + p^2(k⁻³ + (p-k)⁻³) = 3p(w_k - p^2 w_k^2)` in `ZMod (p^5)` to prove the
   coupled Tauraso harmonic relation `3 ∑ k⁻¹ + p^2 ∑ k⁻³ = 0` in `ZMod (p^5)` directly (without
   Tauraso's theorem), together with `∑_{k=1}^{p-1} k⁻¹ ≠ 0` in `ZMod (p^5)`.
4. `digit_case_product_p8` & `hundred_one_le_of_product_p8`: the coupled order-5 harmonic equation
   implies the mod-`p^8` integer product collision
   `∏_{k=1}^{p/2} (k(p-k) + p^2 + p^4) ≡ ∏_{k=1}^{p/2} (k(p-k) + p^2) [MOD p^8]`, which directly
   rules out all 23 primes `7 ≤ p < 101`, sharpening `7 ≤ p` to `101 ≤ p`.

Remaining hypotheses:
* `H1` (known, Glaisher 1900, reverse direction): `p ∣ B_{p-5}.num` implies cubic harmonic
  vanishing mod `p^3`, so by contrapositive any prime in the digit case is regular at `B_{p-5}`
  (`¬ p ∣ B_{p-5}.num`).
* `H2` (known, Z.-W. Sun 2000, Thm. 5.2(c)): harmonic vanishing mod `p^4` forces the mod-`p^2`
  Kummer-Bernoulli relation linking `B_{p-3} / (p - 3)` and `B_{2p-4} / (2p - 4)`.
* `H3` (open core, `101 ≤ p`): no unknown Wolstenholme prime `p ≥ 101` regular at `B_{p-5}`
  satisfies all of these Kummer-Bernoulli, coupled harmonic, and mod-`p^8` product conditions.
-/

namespace OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1

open Finset

lemma pow_mul_eq_zero_of_castHom {p a c b : ℕ} (hp : 0 < p) (hab : a + c = b)
    (x : ZMod (p ^ b))
    (hx : ZMod.castHom (pow_dvd_pow p (by omega : a ≤ b)) (ZMod (p ^ a)) x = 0) :
    (p : ZMod (p ^ b)) ^ c * x = 0 := by
  have : NeZero (p ^ b) := ⟨(pow_pos hp b).ne'⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have hpow : p ^ b = p ^ c * p ^ a := by rw [← hab, add_comm a c, pow_add]
  exact (dvd_of_eq hpow).trans (Nat.mul_dvd_mul_left (p ^ c) hx)

lemma castHom_eq_zero_of_pow_mul {p a c b : ℕ} (hp : 0 < p) (hab : a + c = b)
    (y : ZMod (p ^ b)) (hy : (p : ZMod (p ^ b)) ^ c * y = 0) :
    ZMod.castHom (pow_dvd_pow p (by omega : a ≤ b)) (ZMod (p ^ a)) y = 0 := by
  have : NeZero (p ^ b) := ⟨(pow_pos hp b).ne'⟩
  rw [← ZMod.natCast_zmod_val y, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hy
  rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff]
  have hpow : p ^ c * p ^ a = p ^ b := by rw [← hab, add_comm a c, pow_add]
  exact (Nat.mul_dvd_mul_iff_left (pow_pos hp c)).mp ((dvd_of_eq hpow).trans hy)

lemma paired_sum {M : Type*} [AddCommMonoid M] (p : ℕ) (ho : Odd p) (f : ℕ → M) :
    ∑ k ∈ Ico 1 p, f k = ∑ k ∈ Ico 1 (p / 2 + 1), (f k + f (p - k)) := by
  obtain ⟨half, hval⟩ := ho
  have mirror := Finset.sum_Ico_reflect f 1 (m := p / 2 + 1) (n := p) (by omega)
  rw [show p + 1 - (p / 2 + 1) = p / 2 + 1 by omega, show p + 1 - 1 = p by omega] at mirror
  rw [Finset.sum_add_distrib, mirror]
  exact (Finset.sum_Ico_consecutive f (by omega) (by omega : p / 2 + 1 ≤ p)).symm

lemma inv_pair_add {R : Type*} [CommRing R] (P x y a b w : R)
    (hxy : x + y = P) (ha : x * a = 1) (hb : y * b = 1) (hw : x * y * w = 1) :
    a + b = P * w := by
  linear_combination w * hxy + y * w * ha + x * w * hb - (a + b) * hw

lemma inv_pair_cube_add {R : Type*} [CommRing R] (P x y a b w : R)
    (hxy : x + y = P) (ha : x * a = 1) (hb : y * b = 1) (hw : x * y * w = 1)
    (hnil : P ^ 3 = 0) :
    a ^ 3 + b ^ 3 = -(3 * (P * w ^ 2)) := by
  have hs : a + b = P * w := inv_pair_add P x y a b w hxy ha hb hw
  have hab : a * b = w := by linear_combination w * y * b * ha + w * hb - a * b * hw
  linear_combination ((a + b) ^ 2 + (a + b) * P * w + P ^ 2 * w ^ 2 - 3 * w) * hs -
    3 * (a + b) * hab + w ^ 3 * hnil

lemma inv_pair_coupled5 {R : Type*} [CommRing R] (P x y a b w : R)
    (hxy : x + y = P) (ha : x * a = 1) (hb : y * b = 1) (hw : x * y * w = 1)
    (hnil : P ^ 5 = 0) :
    3 * (a + b) + P ^ 2 * (a ^ 3 + b ^ 3) = 3 * (P * (w - P ^ 2 * w ^ 2)) := by
  have hs : a + b = P * w := inv_pair_add P x y a b w hxy ha hb hw
  have hab : a * b = w := by linear_combination w * y * b * ha + w * hb - a * b * hw
  linear_combination
    (3 + P ^ 2 * ((a + b) ^ 2 + (a + b) * P * w + P ^ 2 * w ^ 2 - 3 * w)) * hs -
      3 * P ^ 2 * (a + b) * hab + w ^ 3 * hnil

lemma single_unit (p e k : ℕ) (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    IsUnit ((k : ℕ) : ZMod (p ^ e)) := by
  obtain ⟨h1, h2⟩ := mem_Ico.mp hk
  exact (ZMod.isUnit_iff_coprime k (p ^ e)).mpr
    (((Nat.coprime_of_lt_prime (by omega) h2 hp).symm).pow_right e)

lemma digit_case_harmonic4 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hd : p ^ 3 ∣ (∑ digit ∈ Ico 1 (p / 2 + 1),
      (((digit * (p - digit) : ℕ) : ZMod (p ^ 4))⁻¹)).val) :
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0 := by
  have : NeZero (p ^ 4) := ⟨(pow_pos hp.pos 4).ne'⟩
  let S := Ico 1 (p / 2 + 1)
  let w4 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹)
  have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 4)) (ZMod (p ^ 3))
      (∑ k ∈ S, w4 k) = 0 := by
    rw [← ZMod.natCast_zmod_val (∑ k ∈ S, w4 k), map_natCast, ZMod.natCast_eq_zero_iff]
    exact hd
  have hmul : (p : ZMod (p ^ 4)) * ∑ k ∈ S, w4 k = 0 := by
    simpa only [pow_one] using
      pow_mul_eq_zero_of_castHom hp.pos (a := 3) (c := 1) (b := 4) rfl (∑ k ∈ S, w4 k) hcast
  rw [paired_sum p (hp.odd_of_ne_two (by omega)) (fun k => ((k : ZMod (p ^ 4)))⁻¹),
    ← hmul, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨lo, hi⟩ := mem_Ico.mp hk
  have hk_full : k ∈ Ico 1 p := mem_Ico.mpr ⟨lo, by omega⟩
  have hpk_full : p - k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
  refine inv_pair_add (p : ZMod (p ^ 4)) (k : ZMod (p ^ 4)) ((p - k : ℕ) : ZMod (p ^ 4))
    ((k : ZMod (p ^ 4)))⁻¹ (((p - k : ℕ) : ZMod (p ^ 4)))⁻¹ (w4 k) ?_
    (ZMod.mul_inv_of_unit _ (single_unit p 4 k hp hk_full))
    (ZMod.mul_inv_of_unit _ (single_unit p 4 (p - k) hp hpk_full)) ?_
  · rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
  · rw [← Nat.cast_mul]
    exact ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 4 k hp hk_full)

lemma digit_case_harmonic3_ne_zero (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hn : (∑ digit ∈ Ico 1 (p / 2 + 1),
      ((((digit * (p - digit) : ℕ) : ZMod (p ^ 4))⁻¹) ^ 2)).val / p % p ≠ 0) :
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 ≠ 0 := by
  have : NeZero (p ^ 4) := ⟨(pow_pos hp.pos 4).ne'⟩
  let S := Ico 1 (p / 2 + 1)
  let w4 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹)
  let w3 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 3))⁻¹)
  let w2 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 2))⁻¹)
  have hndvd : ¬ p ^ 2 ∣ (∑ k ∈ S, (w4 k) ^ 2).val := by
    rintro ⟨q, hq⟩
    apply hn
    have hmul : (∑ k ∈ S, (w4 k) ^ 2).val = p * (p * q) := by rw [hq]; ring
    rw [hmul, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_mod_right]
  intro hh3
  have hnil : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hrel : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 =
      -(3 * ((p : ZMod (p ^ 3)) * ∑ k ∈ S, (w3 k) ^ 2)) := by
    calc
      ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3
        = ∑ k ∈ S, (((k : ZMod (p ^ 3)))⁻¹ ^ 3 + (((p - k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 3) :=
          paired_sum p (hp.odd_of_ne_two (by omega)) (fun k => ((k : ZMod (p ^ 3)))⁻¹ ^ 3)
      _ = ∑ k ∈ S, -(3 * ((p : ZMod (p ^ 3)) * (w3 k) ^ 2)) := by
          refine sum_congr rfl fun k hk => ?_
          obtain ⟨lo, hi⟩ := mem_Ico.mp hk
          have hk_full : k ∈ Ico 1 p := mem_Ico.mpr ⟨lo, by omega⟩
          have hpk_full : p - k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
          refine inv_pair_cube_add (p : ZMod (p ^ 3)) (k : ZMod (p ^ 3))
            ((p - k : ℕ) : ZMod (p ^ 3)) ((k : ZMod (p ^ 3)))⁻¹
            (((p - k : ℕ) : ZMod (p ^ 3)))⁻¹ (w3 k) ?_
            (ZMod.mul_inv_of_unit _ (single_unit p 3 k hp hk_full))
            (ZMod.mul_inv_of_unit _ (single_unit p 3 (p - k) hp hpk_full)) ?_ hnil
          · rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
          · rw [← Nat.cast_mul]
            exact ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 3 k hp hk_full)
      _ = -(3 * ((p : ZMod (p ^ 3)) * ∑ k ∈ S, (w3 k) ^ 2)) := by
          rw [sum_neg_distrib, mul_sum, mul_sum]
  have h3mul : (3 : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * ∑ k ∈ S, (w3 k) ^ 2) = 0 := by
    rw [hrel] at hh3
    linear_combination -hh3
  have hu3 : IsUnit (3 : ZMod (p ^ 3)) := by
    change IsUnit ((3 : ℕ) : ZMod (p ^ 3))
    exact single_unit p 3 3 hp (mem_Ico.mpr ⟨by omega, by omega⟩)
  have hpmul : (p : ZMod (p ^ 3)) * ∑ k ∈ S, (w3 k) ^ 2 = 0 :=
    hu3.mul_left_cancel (h3mul.trans (mul_zero (3 : ZMod (p ^ 3))).symm)
  have h23 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))
      (∑ k ∈ S, (w3 k) ^ 2) = 0 :=
    castHom_eq_zero_of_pow_mul hp.pos (a := 2) (c := 1) (b := 3) rfl _
      (by simpa only [pow_one] using hpmul)
  have hw2 : ∑ k ∈ S, (w2 k) ^ 2 = 0 := by
    rw [← h23, map_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    rw [map_pow, OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _
      (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 3 k hp (mem_Ico.mpr ⟨lo, by omega⟩))]
  have h24 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2))
      (∑ k ∈ S, (w4 k) ^ 2) = 0 := by
    rw [map_sum, ← hw2]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    rw [map_pow, OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _
      (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 4 k hp (mem_Ico.mpr ⟨lo, by omega⟩))]
  rw [← ZMod.natCast_zmod_val (∑ k ∈ S, (w4 k) ^ 2), map_natCast, ZMod.natCast_eq_zero_iff] at h24
  exact hndvd h24

lemma digit_case_coupled_harmonic5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (h6 : p ^ 6 ∣ Nat.centralBinom p - 2) :
    3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 := by
  let S := Ico 1 (p / 2 + 1)
  let w4 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹)
  let w5 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 5))⁻¹)
  have hmom : ∑ k ∈ S, w4 k = (p : ZMod (p ^ 4)) ^ 2 * ∑ k ∈ S, (w4 k) ^ 2 :=
    (OMA.R_oeis_a246133_R1_H1_R2.moments_iff p hp (by omega)).mp h6
  have hdiff4 : ∑ k ∈ S, (w4 k - (p : ZMod (p ^ 4)) ^ 2 * (w4 k) ^ 2) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, hmom, sub_self]
  have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 5)) (ZMod (p ^ 4))
      (∑ k ∈ S, (w5 k - (p : ZMod (p ^ 5)) ^ 2 * (w5 k) ^ 2)) = 0 := by
    rw [map_sum, ← hdiff4]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    have hw : ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 5)) (ZMod (p ^ 4)) (w5 k) = w4 k :=
      OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _
        (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 5 k hp (mem_Ico.mpr ⟨lo, by omega⟩))
    rw [map_sub, map_mul, map_pow, map_pow, map_natCast, hw]
  have hmul : (p : ZMod (p ^ 5)) * ∑ k ∈ S, (w5 k - (p : ZMod (p ^ 5)) ^ 2 * (w5 k) ^ 2) = 0 := by
    simpa only [pow_one] using
      pow_mul_eq_zero_of_castHom hp.pos (a := 4) (c := 1) (b := 5) rfl _ hcast
  have hnil : (p : ZMod (p ^ 5)) ^ 5 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  calc
    3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
        (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3
      = ∑ k ∈ S, (3 * (((k : ZMod (p ^ 5)))⁻¹ + (((p - k : ℕ) : ZMod (p ^ 5)))⁻¹) +
          (p : ZMod (p ^ 5)) ^ 2 *
            (((k : ZMod (p ^ 5)))⁻¹ ^ 3 + (((p - k : ℕ) : ZMod (p ^ 5)))⁻¹ ^ 3)) := by
        rw [paired_sum p (hp.odd_of_ne_two (by omega)) (fun k => ((k : ZMod (p ^ 5)))⁻¹),
          paired_sum p (hp.odd_of_ne_two (by omega)) (fun k => ((k : ZMod (p ^ 5)))⁻¹ ^ 3),
          mul_sum, mul_sum, ← sum_add_distrib]
    _ = ∑ k ∈ S, 3 * ((p : ZMod (p ^ 5)) * (w5 k - (p : ZMod (p ^ 5)) ^ 2 * (w5 k) ^ 2)) := by
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨lo, hi⟩ := mem_Ico.mp hk
        have hk_full : k ∈ Ico 1 p := mem_Ico.mpr ⟨lo, by omega⟩
        have hpk_full : p - k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
        refine inv_pair_coupled5 (p : ZMod (p ^ 5)) (k : ZMod (p ^ 5))
          ((p - k : ℕ) : ZMod (p ^ 5)) ((k : ZMod (p ^ 5)))⁻¹
          (((p - k : ℕ) : ZMod (p ^ 5)))⁻¹ (w5 k) ?_
          (ZMod.mul_inv_of_unit _ (single_unit p 5 k hp hk_full))
          (ZMod.mul_inv_of_unit _ (single_unit p 5 (p - k) hp hpk_full)) ?_ hnil
        · rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        · rw [← Nat.cast_mul]
          exact ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 5 k hp hk_full)
    _ = 3 * ((p : ZMod (p ^ 5)) * ∑ k ∈ S, (w5 k - (p : ZMod (p ^ 5)) ^ 2 * (w5 k) ^ 2)) := by
        rw [← mul_sum, ← mul_sum]
    _ = 0 := by rw [hmul, mul_zero]

lemma digit_case_harmonic5_ne_zero (p : ℕ) (hp : p.Prime)
    (hcoup : 3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0)
    (hh3_ne : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 ≠ 0) :
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ≠ 0 := by
  intro hh5
  rw [hh5, mul_zero, zero_add] at hcoup
  have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) (ZMod (p ^ 3))
      (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3) = 0 :=
    castHom_eq_zero_of_pow_mul hp.pos (a := 3) (c := 2) (b := 5) rfl _ hcoup
  apply hh3_ne
  rw [← hcast, map_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [map_pow, OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _ (single_unit p 5 k hp hk)]

lemma pair_p8 {R : Type*} [CommRing R] (P x y a b : R)
    (hxy : x + y = P) (ha : x * a = 1) (hb : y * b = 1) (hn : P ^ 8 = 0) :
    3 * (P ^ 3 * (a + b)) + P ^ 5 * (a ^ 3 + b ^ 3) =
      3 * (P ^ 4 * (a * b - P ^ 2 * (a * b) ^ 2)) ∧
    (x * y + P ^ 2) * (1 - (-P ^ 4) * (a * b - P ^ 2 * (a * b) ^ 2)) =
      x * y + P ^ 2 + P ^ 4 := by
  have hs : a + b = P * (a * b) := by linear_combination a * b * hxy - b * ha - a * hb
  have he : x * y * (a * b) = 1 := by rw [mul_mul_mul_comm, ha, hb, one_mul]
  have ht : a ^ 3 + b ^ 3 = (P * (a * b)) ^ 3 - 3 * (a * b) * (P * (a * b)) := by
    rw [← hs]; ring
  constructor
  · linear_combination 3 * P ^ 3 * hs + P ^ 5 * ht + (a * b) ^ 3 * hn
  · linear_combination (P ^ 4 - P ^ 6 * (a * b)) * he - (a * b) ^ 2 * hn

lemma digit_case_product_p8 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hcoup : 3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0) :
    (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2 + p ^ 4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2) [MOD p ^ 8] := by
  let R := ZMod (p ^ 8)
  let P : R := p
  let a := fun k : ℕ => ((k : R))⁻¹
  let S := Ico 1 (p / 2 + 1)
  let g := fun k : ℕ => a k * a (p - k) - P ^ 2 * (a k * a (p - k)) ^ 2
  have nil : P ^ 8 = 0 := by
    change (p : ZMod (p ^ 8)) ^ 8 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 5 ≤ 8)) (ZMod (p ^ 5))
      (3 * ∑ k ∈ Ico 1 p, a k + P ^ 2 * ∑ k ∈ Ico 1 p, a k ^ 3) = 0 := by
    rw [map_add, map_mul, map_mul, map_ofNat, map_pow, map_natCast, map_sum, map_sum, ← hcoup]
    congr 1
    · congr 1
      exact sum_congr rfl fun k hk =>
        OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _ (single_unit p 8 k hp hk)
    · congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [map_pow, OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _ (single_unit p 8 k hp hk)]
  have hlift : P ^ 3 * (3 * ∑ k ∈ Ico 1 p, a k + P ^ 2 * ∑ k ∈ Ico 1 p, a k ^ 3) = 0 :=
    pow_mul_eq_zero_of_castHom hp.pos (a := 5) (c := 3) (b := 8) rfl _ hcast
  have hcomb : 3 * (P ^ 3 * ∑ k ∈ Ico 1 p, a k) + P ^ 5 * ∑ k ∈ Ico 1 p, a k ^ 3 = 0 := by
    linear_combination hlift
  have fact (k : ℕ) (hk : k ∈ S) :
      3 * (P ^ 3 * (a k + a (p - k))) + P ^ 5 * (a k ^ 3 + a (p - k) ^ 3) = 3 * (P ^ 4 * g k) ∧
      ((k : R) * ((p - k : ℕ) : R) + P ^ 2) * (1 - (-P ^ 4) * g k) =
        (k : R) * ((p - k : ℕ) : R) + P ^ 2 + P ^ 4 := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    exact pair_p8 P (k : R) ((p - k : ℕ) : R) (a k) (a (p - k))
      (by rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)])
      (ZMod.mul_inv_of_unit _ (single_unit p 8 k hp (mem_Ico.mpr ⟨lo, by omega⟩)))
      (ZMod.mul_inv_of_unit _ (single_unit p 8 (p - k) hp (mem_Ico.mpr ⟨by omega, by omega⟩)))
      nil
  have h3sum : (3 : R) * (P ^ 4 * ∑ k ∈ S, g k) = 0 := by
    rw [mul_sum, mul_sum]
    rw [← sum_congr rfl (fun k hk => (fact k hk).1)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      ← paired_sum p (hp.odd_of_ne_two (by omega)) a,
      ← paired_sum p (hp.odd_of_ne_two (by omega)) (fun k => a k ^ 3),
      hcomb]
  have hu3 : IsUnit (3 : R) := by
    change IsUnit ((3 : ℕ) : ZMod (p ^ 8))
    exact single_unit p 8 3 hp (mem_Ico.mpr ⟨by omega, by omega⟩)
  have hg0 : P ^ 4 * ∑ k ∈ S, g k = 0 :=
    hu3.mul_left_cancel (h3sum.trans (mul_zero (3 : R)).symm)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_prod, Nat.cast_prod]
  calc
    (∏ k ∈ S, ((k * (p - k) + p ^ 2 + p ^ 4 : ℕ) : R))
      = ∏ k ∈ S, (((k * (p - k) + p ^ 2 : ℕ) : R) * (1 - (-P ^ 4) * g k)) := by
        refine prod_congr rfl fun k hk => ?_
        dsimp only [R, P]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
        exact (fact k hk).2.symm
    _ = ∏ k ∈ S, ((k * (p - k) + p ^ 2 : ℕ) : R) := by
        rw [prod_mul_distrib,
          OMA.R_oeis_a246133_R1.prod_one_sub_of_sq_zero (-P ^ 4) (by linear_combination nil),
          neg_mul, hg0, neg_zero, sub_zero, mul_one]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
lemma hundred_one_le_of_product_p8 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hprod : (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2 + p ^ 4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2) [MOD p ^ 8]) :
    101 ≤ p := by
  by_contra hlt
  have hall : ∀ q ∈ Ico 7 101, q.Prime →
      ¬ (∏ k ∈ Ico 1 (q / 2 + 1), (k * (q - k) + q ^ 2 + q ^ 4)) ≡
        ∏ k ∈ Ico 1 (q / 2 + 1), (k * (q - k) + q ^ 2) [MOD q ^ 8] := by decide
  exact hall p (mem_Ico.mpr ⟨h7, by omega⟩) hp hprod

/-- Glaisher's cubic harmonic congruence, reverse direction (1900): for `p ≥ 11`, irregularity
at `B_{p-5}` forces order-3 vanishing of the cubic harmonic sum. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    (p : ℤ) ∣ (bernoulli (p - 5)).num →
      ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0

/-- Sun's order-4 harmonic congruence (Discrete Appl. Math. 105, 2000, Thm. 5.2(c)):
order-4 vanishing of `H_{p-1}` forces the mod-`p^2` Kummer-Bernoulli relation between
`B_{p-3}` and `B_{2p-4}`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0 →
      ((p : ℤ) ^ 2) ∣
        4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
          ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ)

/-- Strengthened open core (`101 ≤ p`): no unknown Wolstenholme prime `p ≥ 101` that is regular
at `B_{p-5}` satisfies Sun's mod-`p^2` Kummer-Bernoulli relation, non-vanishing of both
`H_{p-1} mod p^5` and `H_{p-1}^{(3)} mod p^3` with coupled cancellation
`3 H_{p-1} + p^2 H_{p-1}^{(3)} = 0` in `ZMod (p^5)`, and the mod-`p^8` product collision. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 101 ≤ p →
    (p : ℤ) ∣ (bernoulli (p - 3)).num →
    ¬ (p : ℤ) ∣ (bernoulli (p - 5)).num →
    ((p : ℤ) ^ 2) ∣
      4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
        ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ) →
    p ≠ 16843 → p ≠ 2124679 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ≠ 0 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 ≠ 0 →
    3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 →
    ¬ (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2 + p ^ 4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2) [MOD p ^ 8]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246133_R1_H1_R2_H2_R1.H3 := by
  intro h1 h2 h3 p hp h7 hb3 n1 n2 digits weight first second hd hn he
  have h6 : p ^ 6 ∣ Nat.centralBinom p - 2 :=
    (OMA.R_oeis_a246133_R1_H1_R2.prime_digit_test p hp h7).2 (by
      change first = p ^ 3 * (second / p % p)
      rw [← he, Nat.mul_div_cancel' hd])
  have hh4 : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0 :=
    digit_case_harmonic4 p hp h7 hd
  have hh3_ne : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 ≠ 0 :=
    digit_case_harmonic3_ne_zero p hp h7 hn
  have hcoup : 3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 :=
    digit_case_coupled_harmonic5 p hp h7 h6
  have hh5_ne : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ≠ 0 :=
    digit_case_harmonic5_ne_zero p hp hcoup hh3_ne
  have hprod := digit_case_product_p8 p hp h7 hcoup
  have h101 : 101 ≤ p := hundred_one_le_of_product_p8 p hp h7 hprod
  have hnb5 : ¬ (p : ℤ) ∣ (bernoulli (p - 5)).num := fun hb5 =>
    hh3_ne (h1 p hp (by omega) hb5)
  have hsun := h2 p hp h7 hh4
  exact h3 p hp h101 hb3 hnb5 hsun n1 n2 hh5_ne hh3_ne hcoup hprod

end OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1
