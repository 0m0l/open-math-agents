import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Reduction oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1 of step oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @Pampasgras

/-!
# Full-precision moment recovery, order-4 harmonic vanishing, and coupled Tauraso structure for p ≥ 2457600

In the parent reduction (`R1.H1.R1.H2.R1.H3.R1.H2.R1`), `crit2` multiplied the mod-`p^8` product
obstruction `P^4 ∑_{k=1}^{p/2} (w_k - P^2 w_k^2) = 0` by `P^2`, discarding two full powers of `p`
to extract the mod-`p` short inverse-cube filter.

Here we retain all four powers of `p` and prove unconditionally inside this reduction:
1. `product_p8_to_moments`: the mod-`p^8` half-interval product congruence implies the exact
   mod-`p^4` paired-moment equation `∑_{k=1}^{p/2} w_k = p^2 ∑_{k=1}^{p/2} w_k^2` in `ZMod (p^4)`
   (unifying the `R1.H1.R1` product branch with the `R1.H1.R2` moment branch).
2. `moments_to_coupled_harmonic5` & `harmonic5_zero_iff_harmonic3_zero`: the mod-`p^4` moment
   equation lifts to `ZMod (p^5)` via `3(k⁻¹ + (p-k)⁻¹) + p^2(k⁻³ + (p-k)⁻³) = 3p(w_k - p^2 w_k^2)`
   to give the coupled Tauraso cancellation `3 ∑ k⁻¹ + p^2 ∑ k⁻³ = 0` in `ZMod (p^5)`, and hence
   the exact equivalence `∑_{k=1}^{p-1} k⁻¹ = 0 (mod p^5) ↔ ∑_{k=1}^{p-1} k⁻³ = 0 (mod p^3)`.
3. `sum_inv_cube_mod_p2` & `coupled_to_harmonic4`: `∑_{k=1}^{p-1} k⁻³ = 0` in `ZMod (p^2)`, so
   reducing the coupled order-5 equation modulo `p^4` forces pure order-4 harmonic vanishing
   `∑_{k=1}^{p-1} k⁻¹ = 0` in `ZMod (p^4)`.

Remaining hypotheses:
* `H1` (known, Z.-W. Sun 2000, Thm. 5.2(c)): order-4 harmonic vanishing forces the mod-`p^2`
  Kummer-Bernoulli relation linking `B_{p-3} / (p - 3)` and `B_{2p-4} / (2p - 4)`.
* `H2` (known, Glaisher 1900): for `p ≥ 11`, `∑_{k=1}^{p-1} k⁻³ = 0` in `ZMod (p^3)` is
  equivalent to `(p : ℤ) ∣ (bernoulli (p - 5)).num`.
* `H3` (unified open core, `2457600 ≤ p`): no prime `p ≥ 2457600` satisfies all of these
  simultaneous Bernoulli, Kummer-Bernoulli, short mod-`p`, order-4/order-5 harmonic, and mod-`p^4`
  moment conditions.
-/

namespace OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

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

lemma mul_prime_sq_of_castHom_p {p : ℕ} (hp : 0 < p) (x : ZMod (p ^ 2))
    (hx : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 2)) * x = 0 := by
  have : NeZero (p ^ 2) := ⟨(pow_pos hp 2).ne'⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact (dvd_of_eq (show p ^ 2 = p * p by ring)).trans (Nat.mul_dvd_mul_left p hx)

lemma single_unit (p e k : ℕ) (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    IsUnit ((k : ℕ) : ZMod (p ^ e)) := by
  obtain ⟨h1, h2⟩ := mem_Ico.mp hk
  exact (ZMod.isUnit_iff_coprime k (p ^ e)).mpr
    (((Nat.coprime_of_lt_prime (by omega) h2 hp).symm).pow_right e)

lemma pair_unit (p e k : ℕ) (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    IsUnit ((k * (p - k) : ℕ) : ZMod (p ^ e)) := by
  obtain ⟨lo, hi⟩ := mem_Ico.mp hk
  exact (ZMod.isUnit_iff_coprime _ _).mpr
    (((Nat.coprime_of_lt_prime (by omega) hi hp).symm.mul_left
      (Nat.coprime_of_lt_prime (by omega) (by omega : p - k < p) hp).symm).pow_right e)

lemma cast_inv {m n : ℕ} (hmn : m ∣ n) (x : ℕ) (hu : IsUnit ((x : ℕ) : ZMod n)) :
    ZMod.castHom hmn (ZMod m) (((x : ℕ) : ZMod n)⁻¹) = (((x : ℕ) : ZMod m)⁻¹) := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  simpa only [map_mul, map_natCast, map_one] using
    congrArg (ZMod.castHom hmn (ZMod m)) (ZMod.mul_inv_of_unit ((x : ℕ) : ZMod n) hu)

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

lemma product_p8_to_moments (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hc : (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2 + p ^ 4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2) [MOD p ^ 8]) :
    ∑ k ∈ Ico 1 (p / 2 + 1), (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹) =
      (p : ZMod (p ^ 4)) ^ 2 *
        ∑ k ∈ Ico 1 (p / 2 + 1), (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹) ^ 2 := by
  let R := ZMod (p ^ 8)
  let P : R := p
  let a := fun k : ℕ => ((k : R))⁻¹
  let S := Ico 1 (p / 2 + 1)
  let g := fun k : ℕ => a k * a (p - k) - P ^ 2 * (a k * a (p - k)) ^ 2
  let w4 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹)
  let w8 := fun k : ℕ => (((k * (p - k) : ℕ) : R)⁻¹)
  have nil : P ^ 8 = 0 := by
    change (p : ZMod (p ^ 8)) ^ 8 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have inv (k : ℕ) (hk : k ∈ Ico 1 p) : (k : R) * a k = 1 :=
    ZMod.mul_inv_of_unit _ (single_unit p 8 k hp hk)
  have fact (k : ℕ) (hk : k ∈ S) :
      (k : R) * ((p - k : ℕ) : R) + P ^ 2 + P ^ 4 =
        ((k : R) * ((p - k : ℕ) : R) + P ^ 2) * (1 - (-P ^ 4) * g k) := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    exact (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1.pair2 P (k : R)
      ((p - k : ℕ) : R) (a k) (a (p - k))
      (by rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)])
      (inv k (mem_Ico.mpr ⟨lo, by omega⟩))
      (inv (p - k) (mem_Ico.mpr ⟨by omega, by omega⟩)) nil).1.1
  have hN : IsUnit ((∏ k ∈ S, (k * (p - k) + p ^ 2) : ℕ) : R) := by
    refine (ZMod.isUnit_iff_coprime _ _).mpr
      (Nat.Coprime.prod_left fun k hk => Nat.Coprime.pow_right 8 ?_)
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    rw [sq, Nat.coprime_add_mul_right_left]
    exact Nat.Coprime.mul_left (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
      (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  have hprod : ((∏ k ∈ S, (k * (p - k) + p ^ 2) : ℕ) : R) * (1 - (-P ^ 4) * ∑ k ∈ S, g k) =
      ((∏ k ∈ S, (k * (p - k) + p ^ 2 + p ^ 4) : ℕ) : R) := by
    rw [← OMA.R_oeis_a246133_R1.prod_one_sub_of_sq_zero (-P ^ 4) (by linear_combination nil),
      Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    dsimp only [R, P]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    exact (fact k hk).symm
  have h1 : 1 - (-P ^ 4) * ∑ k ∈ S, g k = 1 :=
    hN.mul_left_cancel ((hprod.trans ((ZMod.natCast_eq_natCast_iff ..).mpr hc)).trans (mul_one _).symm)
  have hg8 : P ^ 4 * ∑ k ∈ S, g k = 0 := by linear_combination h1
  have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 8)) (ZMod (p ^ 4))
      (∑ k ∈ S, g k) = 0 :=
    castHom_eq_zero_of_pow_mul hp.pos (a := 4) (c := 4) (b := 8) rfl _ hg8
  have haw8 : ∀ k ∈ S, a k * a (p - k) = w8 k := by
    intro k hk
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    have hk_full : k ∈ Ico 1 p := mem_Ico.mpr ⟨lo, by omega⟩
    have hpk_full : p - k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
    have hu : IsUnit ((k * (p - k) : ℕ) : R) := pair_unit p 8 k hp hk_full
    apply hu.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ hu, Nat.cast_mul]
    linear_combination ((p - k : ℕ) : R) * a (p - k) * inv k hk_full + inv (p - k) hpk_full
  have hdiff4 : ∑ k ∈ S, (w4 k - (p : ZMod (p ^ 4)) ^ 2 * (w4 k) ^ 2) = 0 := by
    rw [← hcast, map_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    dsimp only [g]
    rw [haw8 k hk, map_sub, map_mul, map_pow, map_pow, map_natCast,
      cast_inv _ _ (pair_unit p 8 k hp (mem_Ico.mpr ⟨lo, by omega⟩))]
  rw [sum_sub_distrib, ← mul_sum, sub_eq_zero] at hdiff4
  exact hdiff4

lemma moments_to_coupled_harmonic5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hmom : ∑ k ∈ Ico 1 (p / 2 + 1), (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹) =
      (p : ZMod (p ^ 4)) ^ 2 *
        ∑ k ∈ Ico 1 (p / 2 + 1), (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹) ^ 2) :
    3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 := by
  let S := Ico 1 (p / 2 + 1)
  let w4 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹)
  let w5 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 5))⁻¹)
  have hdiff4 : ∑ k ∈ S, (w4 k - (p : ZMod (p ^ 4)) ^ 2 * (w4 k) ^ 2) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, hmom, sub_self]
  have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 5)) (ZMod (p ^ 4))
      (∑ k ∈ S, (w5 k - (p : ZMod (p ^ 5)) ^ 2 * (w5 k) ^ 2)) = 0 := by
    rw [map_sum, ← hdiff4]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    rw [map_sub, map_mul, map_pow, map_pow, map_natCast,
      cast_inv _ _ (pair_unit p 5 k hp (mem_Ico.mpr ⟨lo, by omega⟩))]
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
          exact ZMod.mul_inv_of_unit _ (pair_unit p 5 k hp hk_full)
    _ = 3 * ((p : ZMod (p ^ 5)) * ∑ k ∈ S, (w5 k - (p : ZMod (p ^ 5)) ^ 2 * (w5 k) ^ 2)) := by
        rw [← mul_sum, ← mul_sum]
    _ = 0 := by rw [hmul, mul_zero]

lemma harmonic5_zero_iff_harmonic3_zero (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hcoup : 3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0) :
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ = 0 ↔
      ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0 := by
  constructor
  · intro hh5
    have hc : (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 := by
      rw [hh5, mul_zero, zero_add] at hcoup
      exact hcoup
    have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) (ZMod (p ^ 3))
        (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3) = 0 :=
      castHom_eq_zero_of_pow_mul hp.pos (a := 3) (c := 2) (b := 5) rfl _ hc
    rw [← hcast, map_sum]
    refine (sum_congr rfl fun k hk => ?_).symm
    rw [map_pow, cast_inv _ _ (single_unit p 5 k hp hk)]
  · intro hh3
    have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) (ZMod (p ^ 3))
        (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3) = 0 := by
      rw [map_sum, ← hh3]
      refine sum_congr rfl fun k hk => ?_
      rw [map_pow, cast_inv _ _ (single_unit p 5 k hp hk)]
    have hmul : (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 :=
      pow_mul_eq_zero_of_castHom hp.pos (a := 3) (c := 2) (b := 5) rfl _ hcast
    have h30 : (3 : ZMod (p ^ 5)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ = 0 := by
      rw [hmul, add_zero] at hcoup
      exact hcoup
    have hu3 : IsUnit (3 : ZMod (p ^ 5)) := by
      change IsUnit ((3 : ℕ) : ZMod (p ^ 5))
      exact single_unit p 5 3 hp (mem_Ico.mpr ⟨by omega, by omega⟩)
    exact hu3.mul_left_cancel (h30.trans (mul_zero (3 : ZMod (p ^ 5))).symm)

lemma sum_inv_cube_mod_p2 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 3 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let S := Ico 1 (p / 2 + 1)
  let w1 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod p)⁻¹)
  let w2 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 2))⁻¹)
  have hw1_pow : ∀ k ∈ Ico 1 p, (w1 k) ^ 2 = ((k : ℕ) : ZMod p) ^ (p - 5) := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
    have hu1 : IsUnit ((k * (p - k) : ℕ) : ZMod p) :=
      (ZMod.isUnit_iff_coprime _ _).mpr
        ((Nat.coprime_of_lt_prime (by omega) hkp hp).symm.mul_left
          (Nat.coprime_of_lt_prime (by omega) (by omega : p - k < p) hp).symm)
    have hk_ne : ((k : ℕ) : ZMod p) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff k p).not.mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp)
    have hfermat : ((k : ℕ) : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hk_ne
    have ha : ((k * (p - k) : ℕ) : ZMod p) = - (((k : ℕ) : ZMod p) ^ 2) := by
      rw [Nat.cast_mul, Nat.cast_sub hkp.le, ZMod.natCast_self, zero_sub]
      ring
    have hlhs : ((k * (p - k) : ℕ) : ZMod p) ^ 2 * (w1 k) ^ 2 = 1 := by
      rw [← mul_pow, ZMod.mul_inv_of_unit _ hu1, one_pow]
    have hrhs : ((k * (p - k) : ℕ) : ZMod p) ^ 2 * ((k : ℕ) : ZMod p) ^ (p - 5) = 1 := by
      rw [ha, neg_sq, ← pow_mul, ← pow_add, show 2 * 2 + (p - 5) = p - 1 by omega, hfermat]
    exact (hu1.pow 2).mul_left_cancel (hlhs.trans hrhs.symm)
  have hsum_full0 : ∑ k ∈ Ico 1 p, (w1 k) ^ 2 = 0 := by
    rw [sum_congr rfl hw1_pow]
    have hdvd := OMA.R_oeis_a246133_R1.dvd_sum_pow p hp (p - 5) (by omega) (by omega)
    rw [← ZMod.natCast_eq_zero_iff] at hdvd
    simpa only [Nat.cast_sum, Nat.cast_pow] using hdvd
  have hdouble : (2 : ZMod p) * ∑ k ∈ S, (w1 k) ^ 2 = 0 := by
    rw [two_mul, ← sum_add_distrib, ← hsum_full0,
      paired_sum p (hp.odd_of_ne_two (by omega)) (fun k => (w1 k) ^ 2)]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨_, hi⟩ := mem_Ico.mp hk
    dsimp only [w1]
    rw [Nat.sub_sub_self (by omega : k ≤ p), mul_comm (p - k) k]
  have hu2 : IsUnit (2 : ZMod p) := by
    change IsUnit ((2 : ℕ) : ZMod p)
    exact (ZMod.isUnit_iff_coprime 2 p).mpr
      ((Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm)
  have hw1_half0 : ∑ k ∈ S, (w1 k) ^ 2 = 0 :=
    hu2.mul_left_cancel (hdouble.trans (mul_zero (2 : ZMod p)).symm)
  have hcast : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      (∑ k ∈ S, (w2 k) ^ 2) = 0 := by
    rw [map_sum, ← hw1_half0]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    rw [map_pow, cast_inv _ _ (pair_unit p 2 k hp (mem_Ico.mpr ⟨lo, by omega⟩))]
  have hmul : (p : ZMod (p ^ 2)) * ∑ k ∈ S, (w2 k) ^ 2 = 0 :=
    mul_prime_sq_of_castHom_p hp.pos _ hcast
  have hnil : (p : ZMod (p ^ 2)) ^ 3 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by decide : 2 ≤ 3))
  calc
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 3
      = ∑ k ∈ S, (((k : ZMod (p ^ 2)))⁻¹ ^ 3 + (((p - k : ℕ) : ZMod (p ^ 2)))⁻¹ ^ 3) :=
        paired_sum p (hp.odd_of_ne_two (by omega)) (fun k => ((k : ZMod (p ^ 2)))⁻¹ ^ 3)
    _ = ∑ k ∈ S, -(3 * ((p : ZMod (p ^ 2)) * (w2 k) ^ 2)) := by
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨lo, hi⟩ := mem_Ico.mp hk
        have hk_full : k ∈ Ico 1 p := mem_Ico.mpr ⟨lo, by omega⟩
        have hpk_full : p - k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
        refine inv_pair_cube_add (p : ZMod (p ^ 2)) (k : ZMod (p ^ 2))
          ((p - k : ℕ) : ZMod (p ^ 2)) ((k : ZMod (p ^ 2)))⁻¹
          (((p - k : ℕ) : ZMod (p ^ 2)))⁻¹ (w2 k) ?_
          (ZMod.mul_inv_of_unit _ (single_unit p 2 k hp hk_full))
          (ZMod.mul_inv_of_unit _ (single_unit p 2 (p - k) hp hpk_full)) ?_ hnil
        · rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        · rw [← Nat.cast_mul]
          exact ZMod.mul_inv_of_unit _ (pair_unit p 2 k hp hk_full)
    _ = -(3 * ((p : ZMod (p ^ 2)) * ∑ k ∈ S, (w2 k) ^ 2)) := by
        rw [sum_neg_distrib, mul_sum, mul_sum]
    _ = 0 := by rw [hmul, mul_zero, neg_zero]

lemma coupled_to_harmonic4 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hcoup : 3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0) :
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0 := by
  have h45 := congrArg (ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 5)) (ZMod (p ^ 4))) hcoup
  rw [map_add, map_mul, map_mul, map_ofNat, map_pow, map_natCast, map_sum, map_sum, map_zero] at h45
  have h1 : ∑ k ∈ Ico 1 p,
      ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 5)) (ZMod (p ^ 4)) ((k : ZMod (p ^ 5))⁻¹) =
      ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ :=
    sum_congr rfl fun k hk => cast_inv _ _ (single_unit p 5 k hp hk)
  have h3 : ∑ k ∈ Ico 1 p,
      ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 5)) (ZMod (p ^ 4))
        (((k : ZMod (p ^ 5))⁻¹) ^ 3) =
      ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 3 := by
    refine sum_congr rfl fun k hk => ?_
    rw [map_pow, cast_inv _ _ (single_unit p 5 k hp hk)]
  rw [h1, h3] at h45
  have hcast24 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2))
      (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 3) = 0 := by
    rw [map_sum, ← sum_inv_cube_mod_p2 p hp h7]
    refine sum_congr rfl fun k hk => ?_
    rw [map_pow, cast_inv _ _ (single_unit p 4 k hp hk)]
  have hsq0 : (p : ZMod (p ^ 4)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 3 = 0 :=
    pow_mul_eq_zero_of_castHom hp.pos (a := 2) (c := 2) (b := 4) rfl _ hcast24
  rw [hsq0, add_zero] at h45
  have hu3 : IsUnit (3 : ZMod (p ^ 4)) := by
    change IsUnit ((3 : ℕ) : ZMod (p ^ 4))
    exact single_unit p 4 3 hp (mem_Ico.mpr ⟨by omega, by omega⟩)
  exact hu3.mul_left_cancel (h45.trans (mul_zero (3 : ZMod (p ^ 4))).symm)

/-- Sun's order-4 harmonic congruence (Discrete Appl. Math. 105, 2000, Thm. 5.2(c)):
order-4 vanishing of `H_{p-1}` forces the mod-`p^2` Kummer-Bernoulli relation between
`B_{p-3}` and `B_{2p-4}`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0 →
      ((p : ℤ) ^ 2) ∣
        4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
          ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ)

/-- Glaisher's cubic harmonic congruence (1900): for `p ≥ 11`, order-3 vanishing of the cubic
harmonic sum is equivalent to irregularity at `B_{p-5}`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0 ↔
      (p : ℤ) ∣ (bernoulli (p - 5)).num)

/-- Unified strengthened open core (`2457600 ≤ p`): no prime `p ≥ 2457600` satisfies
`p ∣ B_{p-3}.num`, Sun's mod-`p^2` Kummer-Bernoulli relation, short sixth-interval inverse-cube
vanishing mod `p`, order-4 harmonic vanishing, coupled order-5 Tauraso cancellation, and the exact
dichotomy `H_{p-1} ≡ 0 (mod p^5) ↔ p ∣ B_{p-5}.num` alongside the paired-moment equality
`∑ w_k = p^2 ∑ w_k^2` in `ZMod (p^4)`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 2457600 ≤ p →
    (p : ℤ) ∣ (bernoulli (p - 3)).num →
    ((p : ℤ) ^ 2) ∣
      4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
        ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ) →
    ∑ k ∈ Ico 1 (p / 6 + 1), ((k : ZMod p))⁻¹ ^ 3 = 0 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0 →
    3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 →
    (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ = 0 ↔ (p : ℤ) ∣ (bernoulli (p - 5)).num) →
    ∑ k ∈ Ico 1 (p / 2 + 1), (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹) ≠
      (p : ZMod (p ^ 4)) ^ 2 *
        ∑ k ∈ Ico 1 (p / 2 + 1), (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 p hp hbig hb3 _ _ hc
  have h7 : 7 ≤ p := by omega
  have h11 : 11 ≤ p := by omega
  have hmom := product_p8_to_moments p hp h7 hc
  have hcoup := moments_to_coupled_harmonic5 p hp h7 hmom
  have hh4 := coupled_to_harmonic4 p hp h7 hcoup
  have hsun := h1 p hp h7 hh4
  have hdich : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ = 0 ↔ (p : ℤ) ∣ (bernoulli (p - 5)).num :=
    (harmonic5_zero_iff_harmonic3_zero p hp h7 hcoup).trans (h2 p hp h11)
  have hsix : ∑ k ∈ Ico 1 (p / 6 + 1), ((k : ZMod p))⁻¹ ^ 3 = 0 := by
    rw [OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1.six p hp h7,
      OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1.crit2 p hp h7 hc, mul_zero]
  exact h3 p hp hbig hb3 hsun hsix hh4 hcoup hdich hmom

end OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
