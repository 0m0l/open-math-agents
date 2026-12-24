import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Reduction oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1 of step oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @Pampasgras

/-!
# A246133: digit-level mod p^3, p = 5 mod 3125, and p = 3 mod 27/243 obstructions

Strengthens the open multi-prime core `n >= 10000000` with four new congruence obstructions:

Proved unconditionally in this reduction:
* `cb_five_mod3125`: exact `p = 5` supercongruence modulo `5^5 = 3125`,
  `C(10m, 5m) ≡ C(2m, m) * (1 + 750 * m^3 + 2500 * m) [MOD 3125]`, proved via period 25 of the
  5-coprime block product. Whenever `5^2 | n`, the cofactor `m = n / 5^v` satisfies
  `C(2m, m) * (1 + 750 * m^3 + 2500 * m) ≡ 2 [MOD 3125]` and `¬ (C(2m, m) ≡ 2 [MOD 625])`.
* `cb_three_mod243`: exact `p = 3` supercongruence modulo `3^5 = 243`,
  `C(6m, 3m) ≡ C(2m, m) * (1 + 9 * m^3 + 81 * m + 162 * m^2) [MOD 243]`, proved via period 27
  of the 3-coprime block product. Whenever `3^2 | n`, the cofactor `m = n / 3^v` has `m ≡ 1 [MOD 3]`,
  so `81 * m + 162 * m^2 ≡ 0 [MOD 243]`, giving `C(2m, m) * (1 + 9 * m^3) ≡ 2 [MOD 243]`.
* `granville_mod_p2`: linear projection of the `ZMod (p^3)` digit formula to `ZMod (p^2)`.
* `base3_mod27_constraints`: exact base-3 combinatorial constraints (`Odd w`, `3 | (w - 1) / 2 + a`,
  and `3 | ((w - 1) / 2 + a) / 3 + b + w + 2 * a`) deduced from the base-3 `mod 27` formula (`H2`).

Hypotheses:
* `H1` (provable general theorem): Granville-Jacobsthal base-`p` digit supercongruence modulo `p^3`
  for every prime `p >= 5` and carry-free `m` (all base-`p` digits `d` satisfy `2 * d < p`).
* `H2` (provable general theorem): exact closed-form `p = 3` supercongruence modulo `27` for all
  `m` with `¬ 3 | m` and base-3 digits in `{0, 1}`.
* `H3` (open core): the parent `n >= 10000000` statement augmented with all four new obstructions.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Nat Finset

/-- Granville-Jacobsthal base-`p` digit supercongruence modulo `p ^ 3` for primes `p >= 5` and
numbers `m` whose base-`p` digits all satisfy `2 * d < p`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → 5 ≤ p → (∀ d ∈ digits p m, 2 * d < p) →
    (centralBinom m : ZMod (p ^ 3)) =
      ∏ i ∈ range (digits p m).length,
        let d := m / p ^ i % p
        let q : ZMod (p ^ 3) := (m / p ^ (i + 1) : ℕ)
        let A : ZMod (p ^ 3) := ∑ j ∈ Ico (d + 1) (2 * d + 1), (j : ZMod (p ^ 3))⁻¹
        let B : ZMod (p ^ 3) :=
          2 * A ^ 2 - 2 * ∑ j ∈ Ico 1 (2 * d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2 +
            ∑ j ∈ Ico 1 (d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2
        (centralBinom d : ZMod (p ^ 3)) *
          (1 + 2 * p * q * A + (p : ZMod (p ^ 3)) ^ 2 * q ^ 2 * B)

/-- Exact closed-form modulo `27` formula for `centralBinom m * (1 + 9 * m ^ 3)` when `¬ 3 ∣ m`
and all base-3 digits of `m` lie in `{0, 1}`. -/
def H2 : Prop :=
  ∀ m : ℕ, ¬ 3 ∣ m → (∀ d ∈ digits 3 m, d ≤ 1) →
    let L := (digits 3 m).length
    let w := (digits 3 m).sum
    let a := ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 1) % 3 = 1).card
    let b := ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 2) % 3 = 1).card
    centralBinom m * (1 + 9 * m ^ 3) ≡ 2 ^ w * 4 ^ a * (1 + 9 * (b + w + 2 * a)) [MOD 27]

/-- Strengthened multi-prime core for `n >= 10000000`, carrying the Granville `mod p^3` digit
obstruction, the `5^2 | n` `mod 3125` / `mod 625` obstructions, the `3^2 | n` `mod 243`
obstruction, and the exact base-3 combinatorial constraints for `3 | n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 10000000 ≤ n → Odd n → 1 < n → ¬ IsPrimePow n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      let m := n / p ^ n.factorization p
      (∀ d ∈ digits p m, 2 * d < p) ∧ ((digits p m).map centralBinom).prod ≡ 2 [MOD p] ∧
      (5 ≤ p → centralBinom m ≡ 2 [MOD p ^ 3] ∧
        ((∏ i ∈ range (digits p m).length,
          let d := m / p ^ i % p; let Z := ZMod (p ^ 3); let q : Z := (m / p ^ (i + 1) : ℕ)
          let A : Z := ∑ j ∈ Ico (d + 1) (2 * d + 1), (j : Z)⁻¹
          let B : Z := 2 * A ^ 2 - 2 * ∑ j ∈ Ico 1 (2 * d + 1), (j : Z)⁻¹ ^ 2 + ∑ j ∈ Ico 1 (d + 1), (j : Z)⁻¹ ^ 2
          (centralBinom d : Z) * (1 + 2 * p * q * A + (p : Z) ^ 2 * q ^ 2 * B)) = 2) ∧
        (∀ L : List (ℕ × ℕ), (∀ d ∈ L, 0 < d.1 ∧ 2 * d.1 < p ^ d.2) →
          m = L.foldr (fun d u => p ^ (d.2 + 2) * u + d.1) 0 →
          let D := L.map Prod.fst; 17 ≤ D.sum ∧ (D.map centralBinom).prod ≡ 2 [MOD p ^ 3] ∧ p ^ 3 + 2 ≤ 4 ^ D.sum)) ∧
      (7 ≤ p → 2 ≤ n.factorization p → let W := ZMod (p ^ 5)
        (centralBinom m : W) * (1 + 2 * (m : W) ^ 3 * p * ∑ k ∈ Ico 1 p, (k : W)⁻¹) = 2)) →
    (5 ∣ n → 2 ≤ n.factorization 5 → let m := n / 5 ^ n.factorization 5
      centralBinom m * (1 + 750 * m ^ 3 + 2500 * m) ≡ 2 [MOD 3125] ∧ ¬ centralBinom m ≡ 2 [MOD 625]) →
    (3 ∣ n →
      let m := n / 3 ^ n.factorization 3; let L := (digits 3 m).length; let w := (digits 3 m).sum
      let a := ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 1) % 3 = 1).card
      let b := ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 2) % 3 = 1).card
      centralBinom m * (1 + 9 * m ^ 3) ≡ 2 [MOD 27] ∧
      (2 ≤ n.factorization 3 → centralBinom m * (1 + 9 * m ^ 3) ≡ 2 [MOD 243]) ∧
      Odd w ∧ 3 ∣ (w - 1) / 2 + a ∧ 3 ∣ ((w - 1) / 2 + a) / 3 + b + w + 2 * a) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧ ¬ centralBinom (n / p) ≡ 2 [MOD p ^ (3 * n.factorization p)]) ∨
    (3 ∣ n ∧ ¬ centralBinom (n / 3) * (1 + 9 * (n / 3) ^ 3) ≡ 2 [MOD 3 ^ (3 * n.factorization 3)])

/-! ## Part 1: Periodic block products -/

lemma prod_filter_blocks {R : Type*} [CommMonoid R] (q m : ℕ) (f : ℕ → R) :
    ∏ k ∈ (range ((q + 1) * m)).filter (fun k => ¬ (q + 1) ∣ k), f k =
      ∏ j ∈ range m, ∏ i ∈ range q, f ((q + 1) * j + (i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [OMA.R_oeis_a246133_R1_H2_R1.prod_filter_step, Finset.prod_range_succ, ih]

lemma prod_periodic_shift {R : Type*} [CommMonoid R] {T : ℕ} (g : ℕ → R)
    (hper : ∀ x, g (x + T) = g x) (a : ℕ) :
    ∏ j ∈ range T, g (a + j) = ∏ j ∈ range T, g j := by
  induction a with
  | zero => simp
  | succ a ih =>
    cases T with
    | zero => simp
    | succ T' =>
      rw [← ih, Finset.prod_range_succ, Finset.prod_range_succ', mul_comm]
      have hlast : g (a + 1 + T') = g a := by
        simpa [add_assoc, add_comm, add_left_comm] using hper a
      rw [hlast, add_zero]
      have hrest : ∏ j ∈ range T', g (a + 1 + j) = ∏ j ∈ range T', g (a + (j + 1)) :=
        Finset.prod_congr rfl fun j _ => congrArg g (by omega)
      rw [hrest, mul_comm]

lemma prod_periodic_block {R : Type*} [CommMonoid R] {T : ℕ} (g : ℕ → R)
    (hper : ∀ x, g (x + T) = g x) (a q r : ℕ) :
    ∏ j ∈ range (T * q + r), g (a + j) =
      (∏ j ∈ range r, g (a + j)) * (∏ j ∈ range T, g j) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show T * (q + 1) + r = (T * q + r) + T by ring, Finset.prod_range_add, ih, pow_succ]
    have hshift : ∏ x ∈ range T, g (a + (T * q + r + x)) = ∏ j ∈ range T, g j := by
      simpa [add_assoc] using prod_periodic_shift g hper (a + (T * q + r))
    rw [hshift]
    ac_rfl

/-! ## Part 2: Exact p = 5 supercongruence modulo 3125 -/

lemma block5_periodic (x : ℕ) :
    (((5 * (x + 25) + 1) * (5 * (x + 25) + 2) * (5 * (x + 25) + 3) * (5 * (x + 25) + 4) : ℕ) : ZMod 3125) =
      (((5 * x + 1) * (5 * x + 2) * (5 * x + 3) * (5 * x + 4) : ℕ) : ZMod 3125) := by
  have h0 : (3125 : ZMod 3125) = 0 := by decide
  push_cast
  linear_combination (20 * (x : ZMod 3125) ^ 3 + 780 * (x : ZMod 3125) ^ 2 +
    13264 * (x : ZMod 3125) + 84552) * h0

lemma block5_ratio_small (r : ℕ) (hr : r < 25) :
    (∏ j ∈ range r, (((5 * (r + j) + 1) * (5 * (r + j) + 2) * (5 * (r + j) + 3) * (5 * (r + j) + 4) : ℕ) : ZMod 3125)) =
      (∏ j ∈ range r, (((5 * j + 1) * (5 * j + 2) * (5 * j + 3) * (5 * j + 4) : ℕ) : ZMod 3125)) *
        ((1 + 750 * r ^ 3 + 2500 * r : ℕ) : ZMod 3125) := by
  interval_cases r <;> decide

lemma cb_five_mod3125 (m : ℕ) :
    centralBinom (5 * m) ≡ centralBinom m * (1 + 750 * m ^ 3 + 2500 * m) [MOD 3125] := by
  have hmul := OMA.R_oeis_a246133_R1_H2_R1.cb_mul_prod 4 m
  change centralBinom (5 * m) *
      ∏ k ∈ (range (5 * m)).filter (fun k => ¬ 5 ∣ k), k =
    centralBinom m *
      ∏ k ∈ (range (5 * m)).filter (fun k => ¬ 5 ∣ k), (5 * m + k) at hmul
  have hnd : ¬ 5 ∣ ∏ k ∈ (range (5 * m)).filter (fun k => ¬ 5 ∣ k), k :=
    OMA.R_oeis_a246133_R1_H2_R1.not_dvd_prod_filter 5 (by decide) (5 * m)
  have hcop : Nat.Coprime (∏ k ∈ (range (5 * m)).filter (fun k => ¬ 5 ∣ k), k) 3125 := by
    rw [show (3125 : ℕ) = 5 ^ 5 by decide]
    exact ((Nat.prime_five.coprime_iff_not_dvd.mpr hnd).symm).pow_right 5
  have hQeq :
      ((∏ k ∈ (range (5 * m)).filter (fun k => ¬ 5 ∣ k), (5 * m + k) : ℕ) : ZMod 3125) =
        ((∏ k ∈ (range (5 * m)).filter (fun k => ¬ 5 ∣ k), k : ℕ) : ZMod 3125) *
          ((1 + 750 * m ^ 3 + 2500 * m : ℕ) : ZMod 3125) := by
    have hF :
        ((∏ k ∈ (range (5 * m)).filter (fun k => ¬ 5 ∣ k), k : ℕ) : ZMod 3125) =
          ∏ j ∈ range m, (((5 * j + 1) * (5 * j + 2) * (5 * j + 3) * (5 * j + 4) : ℕ) : ZMod 3125) := by
      rw [prod_filter_blocks 4 m (fun k => k), Nat.cast_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Finset.prod_range_succ, mul_assoc]
    have hQ :
        ((∏ k ∈ (range (5 * m)).filter (fun k => ¬ 5 ∣ k), (5 * m + k) : ℕ) : ZMod 3125) =
          ∏ j ∈ range m, (((5 * (m + j) + 1) * (5 * (m + j) + 2) * (5 * (m + j) + 3) * (5 * (m + j) + 4) : ℕ) : ZMod 3125) := by
      rw [prod_filter_blocks 4 m (fun k => 5 * m + k), Nat.cast_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Finset.prod_range_succ, mul_add, add_assoc]
    rw [hF, hQ]
    let q := m / 25
    let r := m % 25
    have hmr : m = 25 * q + r := (Nat.div_add_mod m 25).symm
    have hr : r < 25 := Nat.mod_lt m (by decide)
    let g : ℕ → ZMod 3125 := fun x =>
      (((5 * x + 1) * (5 * x + 2) * (5 * x + 3) * (5 * x + 4) : ℕ) : ZMod 3125)
    have hper : ∀ x, g (x + 25) = g x := block5_periodic
    have hFblock : ∏ j ∈ range m, g j = (∏ j ∈ range r, g j) * (∏ j ∈ range 25, g j) ^ q := by
      have := prod_periodic_block g hper 0 q r
      simpa [hmr] using this
    have hQblock : ∏ j ∈ range m, g (m + j) = (∏ j ∈ range r, g (r + j)) * (∏ j ∈ range 25, g j) ^ q := by
      have h1 := prod_periodic_block g hper m q r
      rw [← hmr] at h1
      rw [h1]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hsh : ∀ k x, g (25 * k + x) = g x := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [show 25 * (k + 1) + x = (25 * k + x) + 25 by ring, hper, ih]
      simpa [hmr, add_assoc] using hsh q (r + j)
    have hpoly : ((1 + 750 * m ^ 3 + 2500 * m : ℕ) : ZMod 3125) =
        ((1 + 750 * r ^ 3 + 2500 * r : ℕ) : ZMod 3125) := by
      rw [hmr]
      have h0 : (3125 : ZMod 3125) = 0 := by decide
      push_cast
      linear_combination (3750 * (q : ZMod 3125) ^ 3 + 450 * (q : ZMod 3125) ^ 2 * (r : ZMod 3125) +
        18 * (q : ZMod 3125) * (r : ZMod 3125) ^ 2 + 20 * (q : ZMod 3125)) * h0
    change ∏ j ∈ range m, g (m + j) = (∏ j ∈ range m, g j) * ((1 + 750 * m ^ 3 + 2500 * m : ℕ) : ZMod 3125)
    rw [hQblock, hFblock, hpoly]
    have hsm := block5_ratio_small r hr
    change ∏ j ∈ range r, g (r + j) = (∏ j ∈ range r, g j) * ((1 + 750 * r ^ 3 + 2500 * r : ℕ) : ZMod 3125) at hsm
    rw [hsm]
    ring
  have hQmod : (∏ k ∈ (range (5 * m)).filter (fun k => ¬ 5 ∣ k), (5 * m + k)) ≡
      (∏ k ∈ (range (5 * m)).filter (fun k => ¬ 5 ∣ k), k) * (1 + 750 * m ^ 3 + 2500 * m) [MOD 3125] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Nat.cast_mul] using hQeq
  apply Nat.ModEq.cancel_right_of_coprime hcop.symm.gcd_eq_one
  have h1 : centralBinom (5 * m) * ∏ k ∈ (range (5 * m)).filter (fun k => ¬ 5 ∣ k), k ≡
      centralBinom m * ((∏ k ∈ (range (5 * m)).filter (fun k => ¬ 5 ∣ k), k) *
        (1 + 750 * m ^ 3 + 2500 * m)) [MOD 3125] := by
    rw [hmul]
    exact hQmod.mul_left _
  simpa [mul_assoc, mul_left_comm, mul_comm] using h1

/-! ## Part 3: Exact p = 3 supercongruence modulo 243 -/

lemma block3_periodic (x : ℕ) :
    (((3 * (x + 27) + 1) * (3 * (x + 27) + 2) : ℕ) : ZMod 243) =
      (((3 * x + 1) * (3 * x + 2) : ℕ) : ZMod 243) := by
  have h0 : (243 : ZMod 243) = 0 := by decide
  push_cast
  linear_combination (2 * (x : ZMod 243) + 28) * h0

lemma block3_ratio_small (r : ℕ) (hr : r < 27) :
    (∏ j ∈ range r, (((3 * (r + j) + 1) * (3 * (r + j) + 2) : ℕ) : ZMod 243)) =
      (∏ j ∈ range r, (((3 * j + 1) * (3 * j + 2) : ℕ) : ZMod 243)) *
        ((1 + 9 * r ^ 3 + 81 * r + 162 * r ^ 2 : ℕ) : ZMod 243) := by
  interval_cases r <;> decide

lemma cb_three_mod243 (m : ℕ) :
    centralBinom (3 * m) ≡
      centralBinom m * (1 + 9 * m ^ 3 + 81 * m + 162 * m ^ 2) [MOD 243] := by
  have hmul := OMA.R_oeis_a246133_R1_H2_R1.cb_mul_prod 2 m
  change centralBinom (3 * m) *
      ∏ k ∈ (range (3 * m)).filter (fun k => ¬ 3 ∣ k), k =
    centralBinom m *
      ∏ k ∈ (range (3 * m)).filter (fun k => ¬ 3 ∣ k), (3 * m + k) at hmul
  have hnd : ¬ 3 ∣ ∏ k ∈ (range (3 * m)).filter (fun k => ¬ 3 ∣ k), k :=
    OMA.R_oeis_a246133_R1_H2_R1.not_dvd_prod_filter 3 Nat.prime_three (3 * m)
  have hcop : Nat.Coprime (∏ k ∈ (range (3 * m)).filter (fun k => ¬ 3 ∣ k), k) 243 := by
    rw [show (243 : ℕ) = 3 ^ 5 by decide]
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr hnd).symm).pow_right 5
  have hQeq :
      ((∏ k ∈ (range (3 * m)).filter (fun k => ¬ 3 ∣ k), (3 * m + k) : ℕ) : ZMod 243) =
        ((∏ k ∈ (range (3 * m)).filter (fun k => ¬ 3 ∣ k), k : ℕ) : ZMod 243) *
          ((1 + 9 * m ^ 3 + 81 * m + 162 * m ^ 2 : ℕ) : ZMod 243) := by
    have hF :
        ((∏ k ∈ (range (3 * m)).filter (fun k => ¬ 3 ∣ k), k : ℕ) : ZMod 243) =
          ∏ j ∈ range m, (((3 * j + 1) * (3 * j + 2) : ℕ) : ZMod 243) := by
      rw [prod_filter_blocks 2 m (fun k => k), Nat.cast_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Finset.prod_range_succ]
    have hQ :
        ((∏ k ∈ (range (3 * m)).filter (fun k => ¬ 3 ∣ k), (3 * m + k) : ℕ) : ZMod 243) =
          ∏ j ∈ range m, (((3 * (m + j) + 1) * (3 * (m + j) + 2) : ℕ) : ZMod 243) := by
      rw [prod_filter_blocks 2 m (fun k => 3 * m + k), Nat.cast_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Finset.prod_range_succ, mul_add, add_assoc]
    rw [hF, hQ]
    let q := m / 27
    let r := m % 27
    have hmr : m = 27 * q + r := (Nat.div_add_mod m 27).symm
    have hr : r < 27 := Nat.mod_lt m (by decide)
    let g : ℕ → ZMod 243 := fun x => (((3 * x + 1) * (3 * x + 2) : ℕ) : ZMod 243)
    have hper : ∀ x, g (x + 27) = g x := block3_periodic
    have hFblock : ∏ j ∈ range m, g j = (∏ j ∈ range r, g j) * (∏ j ∈ range 27, g j) ^ q := by
      have := prod_periodic_block g hper 0 q r
      simpa [hmr] using this
    have hQblock : ∏ j ∈ range m, g (m + j) = (∏ j ∈ range r, g (r + j)) * (∏ j ∈ range 27, g j) ^ q := by
      have h1 := prod_periodic_block g hper m q r
      rw [← hmr] at h1
      rw [h1]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hsh : ∀ k x, g (27 * k + x) = g x := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [show 27 * (k + 1) + x = (27 * k + x) + 27 by ring, hper, ih]
      simpa [hmr, add_assoc] using hsh q (r + j)
    have hpoly : ((1 + 9 * m ^ 3 + 81 * m + 162 * m ^ 2 : ℕ) : ZMod 243) =
        ((1 + 9 * r ^ 3 + 81 * r + 162 * r ^ 2 : ℕ) : ZMod 243) := by
      rw [hmr]
      have h0 : (243 : ZMod 243) = 0 := by decide
      push_cast
      linear_combination (729 * (q : ZMod 243) ^ 3 + 81 * (q : ZMod 243) ^ 2 * (r : ZMod 243) +
        3 * (q : ZMod 243) * (r : ZMod 243) ^ 2 + 486 * (q : ZMod 243) ^ 2 +
        36 * (q : ZMod 243) * (r : ZMod 243) + 9 * (q : ZMod 243)) * h0
    change ∏ j ∈ range m, g (m + j) = (∏ j ∈ range m, g j) * ((1 + 9 * m ^ 3 + 81 * m + 162 * m ^ 2 : ℕ) : ZMod 243)
    rw [hQblock, hFblock, hpoly]
    have hsm := block3_ratio_small r hr
    change ∏ j ∈ range r, g (r + j) = (∏ j ∈ range r, g j) * ((1 + 9 * r ^ 3 + 81 * r + 162 * r ^ 2 : ℕ) : ZMod 243) at hsm
    rw [hsm]
    ring
  have hQmod : (∏ k ∈ (range (3 * m)).filter (fun k => ¬ 3 ∣ k), (3 * m + k)) ≡
      (∏ k ∈ (range (3 * m)).filter (fun k => ¬ 3 ∣ k), k) * (1 + 9 * m ^ 3 + 81 * m + 162 * m ^ 2) [MOD 243] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Nat.cast_mul] using hQeq
  apply Nat.ModEq.cancel_right_of_coprime hcop.symm.gcd_eq_one
  have h1 : centralBinom (3 * m) * ∏ k ∈ (range (3 * m)).filter (fun k => ¬ 3 ∣ k), k ≡
      centralBinom m * ((∏ k ∈ (range (3 * m)).filter (fun k => ¬ 3 ∣ k), k) *
        (1 + 9 * m ^ 3 + 81 * m + 162 * m ^ 2)) [MOD 243] := by
    rw [hmul]
    exact hQmod.mul_left _
  simpa [mul_assoc, mul_left_comm, mul_comm] using h1

lemma cb_three_pow_succ_mod243 (j c : ℕ) :
    centralBinom (3 ^ (j + 1) * c) ≡ centralBinom (3 * c) [MOD 243] := by
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    have hstep := cb_three_mod243 (3 ^ (j + 1) * c)
    rw [show 3 * (3 ^ (j + 1) * c) = 3 ^ (j + 1 + 1) * c by ring] at hstep
    have h1 : 1 + 9 * (3 ^ (j + 1) * c) ^ 3 + 81 * (3 ^ (j + 1) * c) +
        162 * (3 ^ (j + 1) * c) ^ 2 ≡ 1 [MOD 243] := by
      have hd3 : 3 ∣ 3 ^ (j + 1) * c := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) c
      obtain ⟨t, ht⟩ := hd3
      rw [ht, Nat.ModEq]
      have : 1 + 9 * (3 * t) ^ 3 + 81 * (3 * t) + 162 * (3 * t) ^ 2 =
          1 + 243 * (t ^ 3 + t + 6 * t ^ 2) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    exact (hstep.trans (by simpa using h1.mul_left (centralBinom (3 ^ (j + 1) * c)))).trans ih

/-! ## Part 4: Projection of Granville mod p^3 to ZMod (p^2) and base-3 combinatorial constraints -/

lemma zmod_castHom_inv {p j : ℕ} (hp : p.Prime) (hj0 : 0 < j) (hjp : j < p) :
    ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) ((j : ZMod (p ^ 3))⁻¹) =
      (j : ZMod (p ^ 2))⁻¹ := by
  have hcop : Nat.Coprime j p := (Nat.coprime_of_lt_prime hj0.ne' hjp hp).symm
  have hcop3 : Nat.Coprime j (p ^ 3) := hcop.pow_right 3
  have hcop2 : Nat.Coprime j (p ^ 2) := hcop.pow_right 2
  have hp2 : p ≤ p ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
  have hp3 : p ≤ p ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) p
  have hmul3 : (j : ZMod (p ^ 3)) * (j : ZMod (p ^ 3))⁻¹ = 1 := by
    rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast_of_lt (lt_of_lt_of_le hjp hp3),
      hcop3.gcd_eq_one, Nat.cast_one]
  have hmul2 : (j : ZMod (p ^ 2)) * (j : ZMod (p ^ 2))⁻¹ = 1 := by
    rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast_of_lt (lt_of_lt_of_le hjp hp2),
      hcop2.gcd_eq_one, Nat.cast_one]
  let f := ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))
  have hf : (j : ZMod (p ^ 2)) * f ((j : ZMod (p ^ 3))⁻¹) = 1 := by
    have := congrArg f hmul3
    simpa [map_mul, map_one, map_natCast] using this
  calc
    f ((j : ZMod (p ^ 3))⁻¹) = (j : ZMod (p ^ 2))⁻¹ * ((j : ZMod (p ^ 2)) * f ((j : ZMod (p ^ 3))⁻¹)) := by
      rw [← mul_assoc, mul_comm ((j : ZMod (p ^ 2))⁻¹), hmul2, one_mul]
    _ = (j : ZMod (p ^ 2))⁻¹ := by rw [hf, mul_one]

lemma digits_getElem_eq (p : ℕ) (hp : 1 < p) :
    ∀ (i m : ℕ) (hi : i < (digits p m).length), (digits p m)[i] = m / p ^ i % p := by
  intro i
  induction i with
  | zero =>
    intro m hi
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hi
      · exact h
    simp [Nat.digits_def' hp hm]
  | succ i ih =>
    intro m hi
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hi
      · exact h
    have hdef : digits p m = m % p :: digits p (m / p) := Nat.digits_def' hp hm
    have hi' : i < (digits p (m / p)).length := by
      rw [hdef, List.length_cons] at hi
      omega
    have hget : (digits p m)[i + 1] = (digits p (m / p))[i] := by
      simp [hdef]
    rw [hget, ih (m / p) hi', Nat.div_div_eq_div_mul, ← pow_succ']

lemma prod_digits_cb_eq (p m : ℕ) (hp : 1 < p) :
    ∏ i ∈ range (digits p m).length, centralBinom (m / p ^ i % p) =
      ((digits p m).map centralBinom).prod := by
  rw [← Fin.prod_univ_eq_prod_range, ← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map]
    congr 1
    exact (digits_getElem_eq p hp i m (by simpa using h2)).symm

/-- Linearized `ZMod (p ^ 2)` projection of the Granville `ZMod (p ^ 3)` digit formula. -/
theorem granville_mod_p2 {p m : ℕ} (hp : p.Prime) (hdm : ∀ d ∈ digits p m, 2 * d < p)
    (hG3 : (∏ i ∈ range (digits p m).length,
      let d := m / p ^ i % p
      let q : ZMod (p ^ 3) := (m / p ^ (i + 1) : ℕ)
      let A : ZMod (p ^ 3) := ∑ j ∈ Ico (d + 1) (2 * d + 1), (j : ZMod (p ^ 3))⁻¹
      let B : ZMod (p ^ 3) :=
        2 * A ^ 2 - 2 * ∑ j ∈ Ico 1 (2 * d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2 +
          ∑ j ∈ Ico 1 (d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2
      (centralBinom d : ZMod (p ^ 3)) *
        (1 + 2 * p * q * A + (p : ZMod (p ^ 3)) ^ 2 * q ^ 2 * B)) = 2) :
    ((((digits p m).map centralBinom).prod : ℕ) : ZMod (p ^ 2)) *
      (1 + 2 * (p : ZMod (p ^ 2)) *
        ∑ i ∈ range (digits p m).length,
          ((m / p ^ (i + 1) % p : ℕ) : ZMod (p ^ 2)) *
            ∑ j ∈ Ico (m / p ^ i % p + 1) (2 * (m / p ^ i % p) + 1),
              (j : ZMod (p ^ 2))⁻¹) = 2 := by
  let f := ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))
  have hG2 := congrArg f hG3
  rw [map_prod, map_ofNat] at hG2
  have hp2_zero : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hfac : ∀ i ∈ range (digits p m).length,
      f (let d := m / p ^ i % p
        let q : ZMod (p ^ 3) := (m / p ^ (i + 1) : ℕ)
        let A : ZMod (p ^ 3) := ∑ j ∈ Ico (d + 1) (2 * d + 1), (j : ZMod (p ^ 3))⁻¹
        let B : ZMod (p ^ 3) :=
          2 * A ^ 2 - 2 * ∑ j ∈ Ico 1 (2 * d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2 +
            ∑ j ∈ Ico 1 (d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2
        (centralBinom d : ZMod (p ^ 3)) *
          (1 + 2 * p * q * A + (p : ZMod (p ^ 3)) ^ 2 * q ^ 2 * B)) =
      (centralBinom (m / p ^ i % p) : ZMod (p ^ 2)) *
        (1 - (-(2 * (p : ZMod (p ^ 2)))) *
          (((m / p ^ (i + 1) % p : ℕ) : ZMod (p ^ 2)) *
            ∑ j ∈ Ico (m / p ^ i % p + 1) (2 * (m / p ^ i % p) + 1),
              (j : ZMod (p ^ 2))⁻¹)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hd_mem : m / p ^ i % p ∈ digits p m := by
      rw [← digits_getElem_eq p hp.one_lt i m hi']
      exact List.getElem_mem hi'
    have hd_lt : 2 * (m / p ^ i % p) < p := hdm _ hd_mem
    have hA : f (∑ j ∈ Ico (m / p ^ i % p + 1) (2 * (m / p ^ i % p) + 1), (j : ZMod (p ^ 3))⁻¹) =
        ∑ j ∈ Ico (m / p ^ i % p + 1) (2 * (m / p ^ i % p) + 1), (j : ZMod (p ^ 2))⁻¹ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_Ico.mp hj
      exact zmod_castHom_inv hp (by omega) (by omega)
    have hq_mod : (p : ZMod (p ^ 2)) * ((m / p ^ (i + 1) : ℕ) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * ((m / p ^ (i + 1) % p : ℕ) : ZMod (p ^ 2)) := by
      have hdiv : m / p ^ (i + 1) = p * (m / p ^ (i + 1) / p) + m / p ^ (i + 1) % p :=
        (Nat.div_add_mod (m / p ^ (i + 1)) p).symm
      conv_lhs => rw [hdiv]
      push_cast
      have : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by simpa [sq] using hp2_zero
      linear_combination ((m / p ^ (i + 1) / p : ℕ) : ZMod (p ^ 2)) * this
    simp only [map_mul, map_add, map_one, map_pow, map_natCast, map_ofNat]
    rw [hA, hp2_zero]
    linear_combination 2 * (centralBinom (m / p ^ i % p) : ZMod (p ^ 2)) *
      (∑ j ∈ Ico (m / p ^ i % p + 1) (2 * (m / p ^ i % p) + 1), (j : ZMod (p ^ 2))⁻¹) * hq_mod
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib] at hG2
  have heps : (-(2 * (p : ZMod (p ^ 2)))) * (-(2 * (p : ZMod (p ^ 2)))) = 0 := by
    calc
      (-(2 * (p : ZMod (p ^ 2)))) * (-(2 * (p : ZMod (p ^ 2)))) = 4 * (p : ZMod (p ^ 2)) ^ 2 := by ring
      _ = 0 := by rw [hp2_zero, mul_zero]
  rw [OMA.R_oeis_a246133_R1_H2_R1.prod_one_sub_of_sq_zero _ heps] at hG2
  have hprod_eq : (∏ i ∈ range (digits p m).length,
      (centralBinom (m / p ^ i % p) : ZMod (p ^ 2))) =
      ((((digits p m).map centralBinom).prod : ℕ) : ZMod (p ^ 2)) := by
    rw [← Nat.cast_prod, prod_digits_cb_eq p m hp.one_lt]
  rw [hprod_eq] at hG2
  simpa [sub_neg_eq_add] using hG2

lemma digits_three_sum_parity (m : ℕ) : (digits 3 m).sum % 2 = m % 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Nat.digits_def' (by decide : 1 < 3) hm, List.sum_cons, Nat.add_mod,
        ih (m / 3) (Nat.div_lt_self hm (by decide))]
      omega

lemma base3_mod27_constraints {w a b : ℕ} (hodd : Odd w)
    (hmod : 2 ^ w * 4 ^ a * (1 + 9 * (b + w + 2 * a)) ≡ 2 [MOD 27]) :
    3 ∣ (w - 1) / 2 + a ∧ 3 ∣ ((w - 1) / 2 + a) / 3 + b + w + 2 * a := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hk]
  have hpow : 2 ^ (2 * k + 1) * 4 ^ a = 2 * 4 ^ (k + a) := by
    rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, pow_add]
    ring
  rw [hpow, mul_assoc] at hmod
  have hcancel : 4 ^ (k + a) * (1 + 9 * (b + (2 * k + 1) + 2 * a)) ≡ 1 [MOD 27] := by
    have hcop : Nat.Coprime 27 2 := by decide
    exact Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one (by simpa using hmod)
  have hmod9 : 4 ^ (k + a) ≡ 1 [MOD 9] := by
    have h9 : 4 ^ (k + a) * (1 + 9 * (b + (2 * k + 1) + 2 * a)) ≡ 1 [MOD 9] :=
      hcancel.of_dvd (by decide : 9 ∣ 27)
    have h1 : 1 + 9 * (b + (2 * k + 1) + 2 * a) ≡ 1 [MOD 9] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    have h2 : 4 ^ (k + a) * (1 + 9 * (b + (2 * k + 1) + 2 * a)) ≡ 4 ^ (k + a) [MOD 9] := by
      simpa using h1.mul_left (4 ^ (k + a))
    exact h2.symm.trans h9
  have h3ka : 3 ∣ k + a := by
    have hdiv : k + a = 3 * ((k + a) / 3) + (k + a) % 3 := (Nat.div_add_mod (k + a) 3).symm
    have h43 : 4 ^ 3 ≡ 1 [MOD 9] := by decide
    have h4r : 4 ^ (k + a) ≡ 4 ^ ((k + a) % 3) [MOD 9] := by
      rw [hdiv, pow_add, pow_mul]
      simpa using (h43.pow ((k + a) / 3)).mul_right (4 ^ ((k + a) % 3))
    have hrem : 4 ^ ((k + a) % 3) ≡ 1 [MOD 9] := h4r.symm.trans hmod9
    have hlt : (k + a) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hzero : (k + a) % 3 = 0 := by
      interval_cases h : (k + a) % 3
      · rfl
      · exact absurd hrem (by decide)
      · exact absurd hrem (by decide)
    exact Nat.dvd_of_mod_eq_zero hzero
  refine ⟨h3ka, ?_⟩
  set t := (k + a) / 3
  have hka_eq : k + a = 3 * t := by omega
  have h64 : ∀ s : ℕ, 4 ^ (3 * s) ≡ 1 + 9 * s [MOD 27] := by
    intro s
    induction s with
    | zero => simp [Nat.ModEq]
    | succ s ih =>
      rw [show 3 * (s + 1) = 3 * s + 3 by ring, pow_add]
      have h64_1 : 4 ^ 3 ≡ 10 [MOD 27] := by decide
      have hprod := ih.mul h64_1
      have hlin : (1 + 9 * s) * 10 ≡ 1 + 9 * (s + 1) [MOD 27] := by
        rw [Nat.ModEq]
        have : (1 + 9 * s) * 10 = 1 + 9 * (s + 1) + 27 * (3 * s) := by ring
        rw [this, Nat.add_mul_mod_self_left]
      exact hprod.trans hlin
  rw [hka_eq] at hcancel
  have hprod27 : (1 + 9 * t) * (1 + 9 * (b + (2 * k + 1) + 2 * a)) ≡ 1 [MOD 27] :=
    ((h64 t).mul_right _).symm.trans hcancel
  have hexp : (1 + 9 * t) * (1 + 9 * (b + (2 * k + 1) + 2 * a)) ≡
      1 + 9 * (t + b + (2 * k + 1) + 2 * a) [MOD 27] := by
    rw [Nat.ModEq]
    have : (1 + 9 * t) * (1 + 9 * (b + (2 * k + 1) + 2 * a)) =
        1 + 9 * (t + b + (2 * k + 1) + 2 * a) + 27 * (3 * t * (b + (2 * k + 1) + 2 * a)) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  have hfin : 1 + 9 * (t + b + (2 * k + 1) + 2 * a) ≡ 1 [MOD 27] := hexp.symm.trans hprod27
  have hd27 : 27 ∣ 9 * (t + b + (2 * k + 1) + 2 * a) := by
    have := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hfin)
    simpa using this
  have hd3 : 3 ∣ t + b + (2 * k + 1) + 2 * a := by
    obtain ⟨u, hu⟩ := hd27
    exact ⟨u, by omega⟩
  simpa [add_assoc] using hd3

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro hgran hbase3 hcore n hn10 hodd hn1 hnp hdig hcub h3mod hrep hblk
  by_contra hneg
  push Not at hneg
  obtain ⟨hneg5, hneg3⟩ := hneg
  have hprimes :
      ∀ p : ℕ, p.Prime → p ∣ n →
        let m := n / p ^ n.factorization p
        (∀ d ∈ digits p m, 2 * d < p) ∧
        ((digits p m).map centralBinom).prod ≡ 2 [MOD p] ∧
        (5 ≤ p → centralBinom m ≡ 2 [MOD p ^ 3] ∧
          ((∏ i ∈ range (digits p m).length,
            let d := m / p ^ i % p
            let q : ZMod (p ^ 3) := (m / p ^ (i + 1) : ℕ)
            let A : ZMod (p ^ 3) := ∑ j ∈ Ico (d + 1) (2 * d + 1), (j : ZMod (p ^ 3))⁻¹
            let B : ZMod (p ^ 3) :=
              2 * A ^ 2 - 2 * ∑ j ∈ Ico 1 (2 * d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2 +
                ∑ j ∈ Ico 1 (d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2
            (centralBinom d : ZMod (p ^ 3)) *
              (1 + 2 * p * q * A + (p : ZMod (p ^ 3)) ^ 2 * q ^ 2 * B)) = 2) ∧
          (∀ L : List (ℕ × ℕ), (∀ d ∈ L, 0 < d.1 ∧ 2 * d.1 < p ^ d.2) →
            m = L.foldr (fun d u => p ^ (d.2 + 2) * u + d.1) 0 →
            let D := L.map Prod.fst
            17 ≤ D.sum ∧ (D.map centralBinom).prod ≡ 2 [MOD p ^ 3] ∧ p ^ 3 + 2 ≤ 4 ^ D.sum)) ∧
        (7 ≤ p → 2 ≤ n.factorization p →
          (centralBinom m : ZMod (p ^ 5)) *
            (1 + 2 * (m : ZMod (p ^ 5)) ^ 3 * p * ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹) = 2) := by
    intro p hp hpn
    dsimp only
    set m := n / p ^ n.factorization p
    refine ⟨(hdig p hp hpn).1, (hdig p hp hpn).2, ?_, fun hp7 hpe => hrep p hp hp7 hpe⟩
    intro hp5
    have hcb3 : (centralBinom m : ZMod (p ^ 3)) = 2 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hcub p hp hp5 hpn)
    refine ⟨hcub p hp hp5 hpn, (hgran p m hp hp5 (hdig p hp hpn).1).symm.trans hcb3,
      fun L hL hrepL => hblk p hp hp5 hpn L hL hrepL⟩
  have h5_n :
      5 ∣ n → 2 ≤ n.factorization 5 →
        let m := n / 5 ^ n.factorization 5
        centralBinom m * (1 + 750 * m ^ 3 + 2500 * m) ≡ 2 [MOD 3125] ∧
        ¬ centralBinom m ≡ 2 [MOD 625] := by
    intro h5n h5e
    dsimp only
    set e := n.factorization 5
    set m := n / 5 ^ e
    have h5mod : centralBinom (n / 5) ≡ 2 [MOD 5 ^ (3 * e)] :=
      hneg5 5 Nat.prime_five (by decide) h5n
    have hsplit : 5 ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n 5
    obtain ⟨j, hj⟩ : ∃ j, e = j + 2 := ⟨e - 2, by omega⟩
    have hdiv5 : n / 5 = 5 ^ (j + 1) * m := by
      rw [← hsplit, hj, show 5 ^ (j + 2) * m = 5 * (5 ^ (j + 1) * m) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
    have hdvd5 : 3125 ∣ 5 ^ (3 * e) := by
      rw [show (3125 : ℕ) = 5 ^ 5 by decide]
      exact pow_dvd_pow 5 (by omega)
    have hlift : centralBinom (5 * m) ≡ 2 [MOD 3125] := by
      have h1 := h5mod.of_dvd hdvd5
      rw [hdiv5] at h1
      have h2 := OMA.R_oeis_a246133_R1_H2_R1_H2_R1.cb_pow_succ_modEq_p5 5 Nat.prime_five (by decide) j m
      rw [show (5 : ℕ) ^ 5 = 3125 by decide] at h2
      exact h2.symm.trans h1
    have h3125 : centralBinom m * (1 + 750 * m ^ 3 + 2500 * m) ≡ 2 [MOD 3125] :=
      (cb_five_mod3125 m).symm.trans hlift
    refine ⟨h3125, ?_⟩
    intro h625
    have h625_1 : centralBinom m * (1 + 750 * m ^ 3 + 2500 * m) ≡ 2 [MOD 625] :=
      h3125.of_dvd (by decide : 625 ∣ 3125)
    have h625_2 : 2 * (1 + 750 * m ^ 3 + 2500 * m) ≡ 2 [MOD 625] :=
      (h625.mul_right _).symm.trans h625_1
    have hnd5 : ¬ 5 ∣ m := Nat.not_dvd_ordCompl Nat.prime_five (by omega)
    have hrem : 2 * (1 + 750 * m ^ 3 + 2500 * m) ≡ 2 + 250 * m ^ 3 [MOD 625] := by
      rw [Nat.ModEq]
      have : 2 * (1 + 750 * m ^ 3 + 2500 * m) = 2 + 250 * m ^ 3 + 625 * (2 * m ^ 3 + 8 * m) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    have hzero : 2 + 250 * m ^ 3 ≡ 2 [MOD 625] := hrem.symm.trans h625_2
    have hd625 : 625 ∣ 250 * m ^ 3 := by
      have := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hzero)
      simpa using this
    have h5m3 : 5 ∣ m ^ 3 := by
      obtain ⟨u, hu⟩ := hd625
      have h2m3 : 5 ∣ 2 * m ^ 3 := ⟨u, by omega⟩
      exact (Nat.prime_five.dvd_mul.mp h2m3).resolve_left (by decide)
    exact hnd5 (Nat.prime_five.dvd_of_dvd_pow h5m3)
  have h3_all :
      3 ∣ n →
        let m := n / 3 ^ n.factorization 3
        let L := (digits 3 m).length
        let w := (digits 3 m).sum
        let a := ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 1) % 3 = 1).card
        let b := ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 2) % 3 = 1).card
        centralBinom m * (1 + 9 * m ^ 3) ≡ 2 [MOD 27] ∧
        (2 ≤ n.factorization 3 → centralBinom m * (1 + 9 * m ^ 3) ≡ 2 [MOD 243]) ∧
        Odd w ∧ 3 ∣ (w - 1) / 2 + a ∧ 3 ∣ ((w - 1) / 2 + a) / 3 + b + w + 2 * a := by
    intro h3n
    dsimp only
    set e := n.factorization 3
    set m := n / 3 ^ e
    have hsplit : 3 ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
    have hnd3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three (by omega)
    have hle1 : ∀ d ∈ digits 3 m, d ≤ 1 := fun d hd => by
      have := (hdig 3 Nat.prime_three h3n).1 d hd
      omega
    have hodd_m : m % 2 = 1 := by
      have ho := Nat.odd_iff.mp hodd
      rw [← hsplit, Nat.mul_mod] at ho
      by_contra h
      rw [show m % 2 = 0 by omega, mul_zero] at ho
      omega
    have hodd_w : Odd (digits 3 m).sum := by
      rw [Nat.odd_iff, digits_three_sum_parity m]
      exact hodd_m
    have hmod27 := (hbase3 m hnd3 hle1).symm.trans (h3mod h3n)
    obtain ⟨hc1, hc2⟩ := base3_mod27_constraints hodd_w hmod27
    refine ⟨h3mod h3n, ?_, hodd_w, hc1, hc2⟩
    intro h3e
    have h3big : centralBinom (n / 3) * (1 + 9 * (n / 3) ^ 3) ≡ 2 [MOD 3 ^ (3 * e)] :=
      hneg3 h3n
    obtain ⟨j, hj⟩ : ∃ j, e = j + 2 := ⟨e - 2, by omega⟩
    have hdiv3 : n / 3 = 3 ^ (j + 1) * m := by
      rw [← hsplit, hj, show 3 ^ (j + 2) * m = 3 * (3 ^ (j + 1) * m) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
    have hdvd3 : 243 ∣ 3 ^ (3 * e) := by
      rw [show (243 : ℕ) = 3 ^ 5 by decide]
      exact pow_dvd_pow 3 (by omega)
    have h243_a : centralBinom (3 ^ (j + 1) * m) * (1 + 9 * (3 ^ (j + 1) * m) ^ 3) ≡ 2 [MOD 243] := by
      have := h3big.of_dvd hdvd3
      rwa [hdiv3] at this
    have hkill : 1 + 9 * (3 ^ (j + 1) * m) ^ 3 ≡ 1 [MOD 243] := by
      have hd : 3 ∣ 3 ^ (j + 1) * m := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) m
      obtain ⟨t, ht⟩ := hd
      rw [ht, Nat.ModEq]
      have : 1 + 9 * (3 * t) ^ 3 = 1 + 243 * t ^ 3 := by ring
      rw [this, Nat.add_mul_mod_self_left]
    have h243_b : centralBinom (3 ^ (j + 1) * m) ≡ 2 [MOD 243] := by
      have := hkill.mul_left (centralBinom (3 ^ (j + 1) * m))
      exact (by simpa using this.symm.trans h243_a)
    have h243_c : centralBinom (3 * m) ≡ 2 [MOD 243] :=
      (cb_three_pow_succ_mod243 j m).symm.trans h243_b
    have h243_d : centralBinom m * (1 + 9 * m ^ 3 + 81 * m + 162 * m ^ 2) ≡ 2 [MOD 243] :=
      (cb_three_mod243 m).symm.trans h243_c
    have hm_pos : 0 < m :=
      Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hsplit; omega
    have hm_mod3 : m % 3 = 1 := by
      have hhead : m % 3 ∈ digits 3 m := by
        rw [Nat.digits_def' (by decide : 1 < 3) hm_pos]
        exact List.mem_cons_self
      have hlt := hle1 _ hhead
      have hne0 : m % 3 ≠ 0 := fun h0 => hnd3 (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hpoly3 : 1 + 9 * m ^ 3 + 81 * m + 162 * m ^ 2 ≡ 1 + 9 * m ^ 3 [MOD 243] := by
      obtain ⟨t, ht⟩ : ∃ t, m = 3 * t + 1 := ⟨m / 3, by omega⟩
      rw [ht, Nat.ModEq]
      have : 1 + 9 * (3 * t + 1) ^ 3 + 81 * (3 * t + 1) + 162 * (3 * t + 1) ^ 2 =
          1 + 9 * (3 * t + 1) ^ 3 + 243 * (6 * t ^ 2 + 5 * t + 1) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    exact ((hpoly3.mul_left _).symm).trans h243_d
  have hres := hcore n hn10 hodd hn1 hnp hprimes h5_n h3_all
  rcases hres with ⟨p, hp, hp5, hpn, hbad⟩ | ⟨h3n, hbad⟩
  · exact hbad (hneg5 p hp hp5 hpn)
  · exact hbad (hneg3 h3n)

end OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
