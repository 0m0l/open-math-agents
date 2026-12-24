import OMAReductions.R_oeis_a246133_R1_H1_R2_H1_R1

-- Reduction oeis-a246133.R1.H1.R2.H1.R1.H3.R1 of step oeis-a246133.R1.H1.R2.H1.R1.H3
-- Credit: @Pampasgras

/-!
# Harmonic-Bernoulli structure and mod-p^8 product collision for the zero case of A246133 R1.H1.R2

In the zero case (`R1.H1.R2.H1.R1.H3`), a Wolstenholme prime `p ≥ 7` (`p ≠ 16843, 2124679`,
`p ∣ B_{p-3}.num`) satisfies `p^2 ∣ second` and `first = 0`, where `first` and `second` are the
half-interval sums of `w_k = (k(p-k))⁻¹` and `w_k^2` in `ZMod (p^4)`.

Proved unconditionally in this reduction:
1. `second_dvd_harmonic3`: `p^2 ∣ second` forces order-3 cubic harmonic vanishing
   `∑_{k=1}^{p-1} k⁻³ = 0` in `ZMod (p^3)` via `k⁻³ + (p-k)⁻³ = -3 p w_k^2` modulo `p^3`.
2. `thirty_seven_le_of_harmonic3`: no prime `7 ≤ p < 37` satisfies order-3 cubic harmonic
   vanishing, sharpening `7 ≤ p` to `37 ≤ p` (`37` is the first irregular prime, `37 ∣ B_32`).
3. `first_zero_harmonic5`: `first = 0` forces pure order-5 harmonic vanishing
   `∑_{k=1}^{p-1} k⁻¹ = 0` in `ZMod (p^5)` (and hence in `ZMod (p^4)`).
4. `zero_case_product_p8`: combining order-5 harmonic vanishing and order-3 cubic harmonic
   vanishing yields the mod-`p^8` integer product supercongruence
   `∏_{k=1}^{p/2} (k(p-k) + p^2 + p^4) ≡ ∏_{k=1}^{p/2} (k(p-k) + p^2) [MOD p^8]` directly,
   without invoking Tauraso's mod-`p^6` harmonic expansion.

Remaining hypotheses:
* `H1` (known, Glaisher 1900): cubic harmonic vanishing mod `p^3` implies `p ∣ B_{p-5}.num`
  (simultaneous irregularity at `(p, p-3)` and `(p, p-5)`).
* `H2` (known, Z.-W. Sun 2000, Thm. 5.2(c)): harmonic vanishing mod `p^4` forces the mod-`p^2`
  Kummer-Bernoulli relation linking `B_{p-3} / (p - 3)` and `B_{2p-4} / (2p - 4)`.
* `H3` (open core, `p ≥ 37`): no prime `p ≥ 37` other than `16843, 2124679` satisfies all of
  these simultaneous irregular-prime, Kummer-Bernoulli, harmonic, and mod-`p^8` product conditions.
-/

namespace OMA.R_oeis_a246133_R1_H1_R2_H1_R1_H3_R1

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

lemma single_unit (p e k : ℕ) (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    IsUnit ((k : ℕ) : ZMod (p ^ e)) := by
  obtain ⟨h1, h2⟩ := mem_Ico.mp hk
  exact (ZMod.isUnit_iff_coprime k (p ^ e)).mpr
    (((Nat.coprime_of_lt_prime (by omega) h2 hp).symm).pow_right e)

lemma first_zero_harmonic5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hz : (∑ digit ∈ Ico 1 (p / 2 + 1),
      (((digit * (p - digit) : ℕ) : ZMod (p ^ 4))⁻¹)).val = 0) :
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ = 0 := by
  have : NeZero (p ^ 4) := ⟨(pow_pos hp.pos 4).ne'⟩
  let S := Ico 1 (p / 2 + 1)
  let w4 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹)
  let w5 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 5))⁻¹)
  have hw4 : ∑ k ∈ S, w4 k = 0 := by
    rw [← ZMod.natCast_zmod_val (∑ k ∈ S, w4 k), hz, Nat.cast_zero]
  have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 5)) (ZMod (p ^ 4))
      (∑ k ∈ S, w5 k) = 0 := by
    rw [map_sum, ← hw4]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    exact OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _
      (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 5 k hp (mem_Ico.mpr ⟨lo, by omega⟩))
  have hmul : (p : ZMod (p ^ 5)) * ∑ k ∈ S, w5 k = 0 := by
    simpa only [pow_one] using
      pow_mul_eq_zero_of_castHom hp.pos (a := 4) (c := 1) (b := 5) rfl (∑ k ∈ S, w5 k) hcast
  rw [paired_sum p (hp.odd_of_ne_two (by omega)) (fun k => ((k : ZMod (p ^ 5)))⁻¹),
    ← hmul, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨lo, hi⟩ := mem_Ico.mp hk
  have hk_full : k ∈ Ico 1 p := mem_Ico.mpr ⟨lo, by omega⟩
  have hpk_full : p - k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
  refine inv_pair_add (p : ZMod (p ^ 5)) (k : ZMod (p ^ 5)) ((p - k : ℕ) : ZMod (p ^ 5))
    ((k : ZMod (p ^ 5)))⁻¹ (((p - k : ℕ) : ZMod (p ^ 5)))⁻¹ (w5 k) ?_
    (ZMod.mul_inv_of_unit _ (single_unit p 5 k hp hk_full))
    (ZMod.mul_inv_of_unit _ (single_unit p 5 (p - k) hp hpk_full)) ?_
  · rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
  · rw [← Nat.cast_mul]
    exact ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 5 k hp hk_full)

lemma harmonic5_to_harmonic4 (p : ℕ) (hp : p.Prime)
    (hh5 : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ = 0) :
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0 := by
  have h := congrArg (ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 5)) (ZMod (p ^ 4))) hh5
  rw [map_sum, map_zero] at h
  rw [← h]
  refine (sum_congr rfl fun k hk => ?_).symm
  exact OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _ (single_unit p 5 k hp hk)

lemma second_dvd_harmonic3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hs : p ^ 2 ∣ (∑ digit ∈ Ico 1 (p / 2 + 1),
      ((((digit * (p - digit) : ℕ) : ZMod (p ^ 4))⁻¹) ^ 2)).val) :
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0 := by
  have : NeZero (p ^ 4) := ⟨(pow_pos hp.pos 4).ne'⟩
  let S := Ico 1 (p / 2 + 1)
  let w4 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹)
  let w3 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 3))⁻¹)
  let w2 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 2))⁻¹)
  have h24 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2))
      (∑ k ∈ S, (w4 k) ^ 2) = 0 := by
    rw [← ZMod.natCast_zmod_val (∑ k ∈ S, (w4 k) ^ 2), map_natCast, ZMod.natCast_eq_zero_iff]
    exact hs
  have hw2 : ∑ k ∈ S, (w2 k) ^ 2 = 0 := by
    rw [← h24, map_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    rw [map_pow, OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _
      (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 4 k hp (mem_Ico.mpr ⟨lo, by omega⟩))]
  have h23 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))
      (∑ k ∈ S, (w3 k) ^ 2) = 0 := by
    rw [map_sum, ← hw2]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    rw [map_pow, OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _
      (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 3 k hp (mem_Ico.mpr ⟨lo, by omega⟩))]
  have hmul : (p : ZMod (p ^ 3)) * ∑ k ∈ S, (w3 k) ^ 2 = 0 := by
    simpa only [pow_one] using
      pow_mul_eq_zero_of_castHom hp.pos (a := 2) (c := 1) (b := 3) rfl (∑ k ∈ S, (w3 k) ^ 2) h23
  have hnil : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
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
    _ = 0 := by rw [hmul, mul_zero, neg_zero]

lemma harmonic3_dvd_factorial_sum (p : ℕ) (hp : p.Prime)
    (hh3 : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0) :
    p ^ 3 ∣ ∑ k ∈ Ico 1 p, ((p - 1).factorial / k) ^ 3 := by
  let F := (p - 1).factorial
  have hterm : ∀ k ∈ Ico 1 p,
      ((F : ℕ) : ZMod (p ^ 3)) ^ 3 * ((k : ZMod (p ^ 3)))⁻¹ ^ 3 =
        (((F / k) ^ 3 : ℕ) : ZMod (p ^ 3)) := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
    have hdvd : k ∣ F := Nat.dvd_factorial hk1 (by omega)
    have hfk : ((F : ℕ) : ZMod (p ^ 3)) = (k : ZMod (p ^ 3)) * ((F / k : ℕ) : ZMod (p ^ 3)) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have hinv : (k : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (single_unit p 3 k hp hk)
    have h1 : ((F : ℕ) : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3)))⁻¹ = ((F / k : ℕ) : ZMod (p ^ 3)) := by
      rw [hfk]
      linear_combination ((F / k : ℕ) : ZMod (p ^ 3)) * hinv
    rw [← mul_pow, h1, Nat.cast_pow]
  have hsum : (((∑ k ∈ Ico 1 p, (F / k) ^ 3 : ℕ) : ZMod (p ^ 3))) = 0 := by
    rw [Nat.cast_sum, ← sum_congr rfl hterm, ← mul_sum, hh3, mul_zero]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hsum

lemma thirty_seven_le_of_harmonic3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hh3 : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0) :
    37 ≤ p := by
  have hdvd := harmonic3_dvd_factorial_sum p hp hh3
  by_contra hlt
  have hcases : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
    have np : ∀ n ∈ ({8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36} : Finset ℕ), ¬ n.Prime := by decide
    by_contra hno
    have hmem : p ∈ ({8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]
      omega
    exact np p hmem hp
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact absurd hdvd (by decide)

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

lemma zero_case_product_p8 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hh5 : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ = 0)
    (hh3 : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0) :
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
  have hcast5 : ZMod.castHom (pow_dvd_pow p (by decide : 5 ≤ 8)) (ZMod (p ^ 5))
      (∑ k ∈ Ico 1 p, a k) = 0 := by
    rw [map_sum, ← hh5]
    exact sum_congr rfl fun k hk =>
      OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _ (single_unit p 8 k hp hk)
  have hcast3 : ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 8)) (ZMod (p ^ 3))
      (∑ k ∈ Ico 1 p, a k ^ 3) = 0 := by
    rw [map_sum, ← hh3]
    refine sum_congr rfl fun k hk => ?_
    rw [map_pow, OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _ (single_unit p 8 k hp hk)]
  have hlift5 : P ^ 3 * ∑ k ∈ Ico 1 p, a k = 0 :=
    pow_mul_eq_zero_of_castHom hp.pos (a := 5) (c := 3) (b := 8) rfl _ hcast5
  have hlift3 : P ^ 5 * ∑ k ∈ Ico 1 p, a k ^ 3 = 0 :=
    pow_mul_eq_zero_of_castHom hp.pos (a := 3) (c := 5) (b := 8) rfl _ hcast3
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
      hlift5, hlift3, mul_zero, add_zero]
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

/-- Glaisher's cubic harmonic congruence (1900): order-3 vanishing of the cubic harmonic sum
makes `p ≥ 11` an irregular prime at index `p - 5`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0 →
      (p : ℤ) ∣ (bernoulli (p - 5)).num

/-- Sun's order-4 harmonic congruence (Discrete Appl. Math. 105, 2000, Thm. 5.2(c)):
order-4 vanishing of `H_{p-1}` forces the mod-`p^2` Kummer-Bernoulli relation between
`B_{p-3}` and `B_{2p-4}`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0 →
      ((p : ℤ) ^ 2) ∣
        4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
          ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ)

/-- Strengthened open core (`p ≥ 37`): no further prime simultaneously irregular at both
`B_{p-3}` and `B_{p-5}` satisfies Sun's mod-`p^2` Kummer-Bernoulli relation, order-5 harmonic
vanishing, order-3 cubic harmonic vanishing, and the mod-`p^8` half-interval product collision. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 37 ≤ p →
    (p : ℤ) ∣ (bernoulli (p - 3)).num →
    (p : ℤ) ∣ (bernoulli (p - 5)).num →
    ((p : ℤ) ^ 2) ∣
      4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
        ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ) →
    p ≠ 16843 → p ≠ 2124679 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ = 0 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0 →
    ¬ (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2 + p ^ 4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2) [MOD p ^ 8]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246133_R1_H1_R2_H1_R1.H3 := by
  intro h1 h2 h3 p hp h7 hb3 n1 n2 digits weight first second hs hz
  have hh5 : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ = 0 :=
    first_zero_harmonic5 p hp h7 hz
  have hh4 : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0 :=
    harmonic5_to_harmonic4 p hp hh5
  have hh3 : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0 :=
    second_dvd_harmonic3 p hp h7 hs
  have h37 : 37 ≤ p := thirty_seven_le_of_harmonic3 p hp h7 hh3
  have hb5 : (p : ℤ) ∣ (bernoulli (p - 5)).num := h1 p hp (by omega) hh3
  have hsun := h2 p hp h7 hh4
  have hprod := zero_case_product_p8 p hp h7 hh5 hh3
  exact h3 p hp h37 hb3 hb5 hsun n1 n2 hh5 hh3 hprod

end OMA.R_oeis_a246133_R1_H1_R2_H1_R1_H3_R1
