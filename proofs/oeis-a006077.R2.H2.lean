import OMAReductions.R_oeis_a006077_R2
import Mathlib

/-!
# The Evans–Yeung cubic binomial congruence

The congruence is Theorem 5 of Cosgrave and Dilcher,
`Mod p³ analogues of theorems of Gauss and Jacobi on binomial coefficients`
(DOI 10.4064/aa142-2-1).
-/

open Finset

namespace OMA.CubicBinomial

variable {p : ℕ} [Fact p.Prime]

private abbrev red (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

omit [Fact p.Prime] in
private theorem lift_pow (a b : ZMod (p ^ 2)) (h : red p a = red p b) :
    a ^ p = b ^ p := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
  have hd : (p : ℤ) ∣ a - b :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub b a p).mp (by simpa using h.symm)
  have hh := mul_dvd_mul (dvd_geom_sum₂_self (n := p) (x := a) (y := b) hd) hd
  rw [geom_sum₂_mul, ← pow_two] at hh
  have he := (ZMod.intCast_eq_intCast_iff_dvd_sub (b ^ p) (a ^ p) (p ^ 2)).mpr
    (by simpa using hh)
  simpa using he.symm

private def liftRep (a : ZMod p) : ZMod (p ^ 2) := (a.val : ZMod (p ^ 2)) ^ p

private theorem liftRep_red (a : ZMod (p ^ 2)) : liftRep (red p a) = a ^ p := by
  apply lift_pow
  simp [ZMod.natCast_val]

/-- The Teichmüller lift modulo `p²` sends a residue to the `p`th power of any representative. -/
private def lift (p : ℕ) [Fact p.Prime] : ZMod p →*₀ ZMod (p ^ 2) where
  toFun := liftRep
  map_zero' := by simp [liftRep, (Fact.out : p.Prime).ne_zero]
  map_one' := by simp [liftRep, ZMod.val_one]
  map_mul' a b := by
    have h : red p ((a.val : ZMod (p ^ 2)) * b.val) = a * b := by
      simp only [map_mul, map_natCast, ZMod.natCast_zmod_val]
    rw [← h, liftRep_red, mul_pow]
    rfl

@[simp] private theorem red_lift (a : ZMod p) : red p (lift p a) = a := by
  change red p (liftRep a) = a
  simp only [liftRep, map_pow, map_natCast, ZMod.natCast_zmod_val, ZMod.pow_card]

private theorem lift_red (a : ZMod (p ^ 2)) : lift p (red p a) = a ^ p :=
  liftRep_red a

private theorem unit_of_red (a : ZMod (p ^ 2)) (ha : red p a ≠ 0) : IsUnit a := by
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have he : (a.val : ZMod (p ^ 2)) = a := by simp [ZMod.natCast_val]
  rw [← he]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
  intro hd
  apply ha
  rw [← he, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hd

private theorem power_sum (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) {m : ℕ}
    (hm : 0 < m) :
    (∑ a : ZMod p, (lift p a) ^ m) =
      if (p - 1) ∣ m then (p : ZMod (p ^ 2)) - 1 else 0 := by
  classical
  by_cases hd : (p - 1) ∣ m
  · rw [if_pos hd, sum_eq_sum_sdiff_singleton_add (mem_univ (0 : ZMod p))]
    have h (a : ZMod p) (ha : a ∈ (univ : Finset (ZMod p)) \ {0}) :
        (lift p a) ^ m = 1 := by
      have h0 : a ≠ 0 := by simpa using ha
      obtain ⟨k, rfl⟩ := hd
      rw [pow_mul, ← map_pow, ZMod.pow_card_sub_one_eq_one h0, map_one, one_pow]
    rw [sum_congr rfl h, map_zero, zero_pow hm.ne', add_zero, sum_const, nsmul_eq_mul, mul_one]
    rw [card_sdiff_of_subset (subset_univ _), card_singleton, card_univ, ZMod.card,
      Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  · rw [if_neg hd]
    have hg' : (g : ZMod p) ^ m ≠ 1 := by
      intro he
      apply hd
      rw [← hg, orderOf_dvd_iff_pow_eq_one]
      apply Units.ext
      simpa using he
    have hu : IsUnit ((lift p (g : ZMod p)) ^ m - 1) := by
      apply unit_of_red
      rwa [map_sub, map_pow, red_lift, map_one, sub_ne_zero]
    have hs := Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero)
      (fun a : ZMod p => (lift p a) ^ m)
    simp only [Equiv.mulLeft₀_apply, map_mul, mul_pow, ← mul_sum] at hs
    have he : ((lift p (g : ZMod p)) ^ m - 1) * (∑ a : ZMod p, (lift p a) ^ m) =
        ((lift p (g : ZMod p)) ^ m - 1) * 0 := by
      rw [sub_mul, one_mul, hs, sub_self, mul_zero]
    exact hu.mul_right_inj.mp he

/-- The norm identities bound both cross products `xY ± Xy` in absolute value by `p`. -/
private theorem rep_unique {x y X Y : ℤ} (h : 4 * (p : ℤ) = x ^ 2 + 27 * y ^ 2)
    (h' : 4 * (p : ℤ) = X ^ 2 + 27 * Y ^ 2) (hx : x % 3 = 1) (hX : X % 3 = 1) :
    x = X := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have vanish (t : ℤ) (ht : t ^ 2 < (p : ℤ) ^ 2) (hz : (t : ZMod p) = 0) :
      t = 0 := by
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp hz
    by_contra ht0
    have hk0 : k ≠ 0 := by
      intro e
      simp [e] at hk
      exact ht0 hk
    have hk2 : 1 ≤ k ^ 2 := by
      rcases lt_or_gt_of_ne hk0 with hn | hp'
      · have : k ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ k := by omega
        nlinarith
    have hmul := mul_le_mul_of_nonneg_left hk2 (sq_nonneg (p : ℤ))
    rw [hk, mul_pow] at ht
    linarith
  have hnorm (s : ℤ) (hs : s ^ 2 = 1) :
      (x * Y + s * X * y) ^ 2 < (p : ℤ) ^ 2 := by
    have he : (x * X - 27 * s * y * Y) ^ 2 + 27 * (x * Y + s * X * y) ^ 2 =
        16 * (p : ℤ) ^ 2 := by
      calc
        _ = (x ^ 2 + 27 * y ^ 2) * (X ^ 2 + 27 * Y ^ 2) := by
          linear_combination (27 * X ^ 2 * y ^ 2 + 27 ^ 2 * y ^ 2 * Y ^ 2) * hs
        _ = _ := by rw [← h, ← h']; ring
    nlinarith [sq_nonneg (x * X - 27 * s * y * Y)]
  have h1 := congrArg (Int.castRingHom (ZMod p)) h
  have h2 := congrArg (Int.castRingHom (ZMod p)) h'
  norm_num [ZMod.natCast_self] at h1 h2
  have hz : ((x * Y - X * y : ℤ) : ZMod p) * ((x * Y + X * y : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination (y : ZMod p) ^ 2 * h2 - (Y : ZMod p) ^ 2 * h1
  have hsq : (x * Y) ^ 2 = (X * y) ^ 2 := by
    rcases mul_eq_zero.mp hz with hz | hz
    · have ht := vanish _ (by simpa [sub_eq_add_neg] using hnorm (-1) (by norm_num)) hz
      have e : x * Y = X * y := sub_eq_zero.mp ht
      rw [e]
    · have ht := vanish _ (by simpa using hnorm 1 (by norm_num)) hz
      have e : x * Y = -(X * y) := eq_neg_of_add_eq_zero_left ht
      rw [e, neg_sq]
  have he : (4 * (p : ℤ)) * x ^ 2 = (4 * (p : ℤ)) * X ^ 2 := by
    linear_combination x ^ 2 * h' - X ^ 2 * h + 27 * hsq
  have hsq' := mul_left_cancel₀ (show 4 * (p : ℤ) ≠ 0 by positivity) he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with e | e
  · exact e
  · omega

private theorem cast_prime_sq (p : ℕ) : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- Reflection `j ↦ p - j` on `u + 1 ≤ j ≤ 2u` cancels the first-order shift of
the product of those integers by `p`. -/
private theorem shifted_choose {u : ℕ} (hpu : p = 3 * u + 1) (hu : 0 < u) :
    (2 * (u : ZMod (p ^ 2))) *
        (2 * ((5 * u).choose u : ZMod (p ^ 2)) - ((2 * u).choose u : ZMod (p ^ 2))) =
      (p : ZMod (p ^ 2)) * ((2 * u).choose u : ZMod (p ^ 2)) := by
  let R := ZMod (p ^ 2)
  let P : R := p
  let U : R := u
  let A (t : R) := ∏ i ∈ range u, (2 * U - (i : R) + t)
  have hP : P = 3 * U + 1 := by
    have h' := congrArg (fun n : ℕ => (n : R)) hpu
    change (p : R) = ((3 * u + 1 : ℕ) : R) at h'
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h'
  have hnil : P ^ 2 = 0 := cast_prime_sq p
  have reflect (t : R) : A t = ∏ i ∈ range u, (P - (2 * U - (i : R)) + t) := by
    unfold A
    rw [← Finset.prod_range_reflect (fun i : ℕ => 2 * U - (i : R) + t) u]
    apply prod_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [Nat.cast_sub (show i ≤ u - 1 by omega), Nat.cast_sub (show 1 ≤ u by omega),
      Nat.cast_one, hP]
    change (2 * U - (U - 1 - (i : R)) + t) = _
    ring
  have hsq : A P ^ 2 = A 0 ^ 2 := by
    rw [pow_two (A P), pow_two (A 0)]
    conv_lhs => arg 2; rw [reflect]
    conv_rhs => arg 2; rw [reflect]
    unfold A
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    linear_combination 2 * hnil
  have hAunit : IsUnit (A P + A 0) := by
    apply unit_of_red
    have hred (t : R) (ht : red p t = 0) :
        red p (A t) = ∏ i ∈ range u, (2 * (u : ZMod p) - (i : ZMod p)) := by
      simp only [A, map_prod, map_add, map_sub, map_mul, map_ofNat, U, map_natCast, ht, add_zero]
    have hprod : (∏ i ∈ range u, (2 * (u : ZMod p) - (i : ZMod p))) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i hi
      have h := mem_range.mp hi
      rw [← Nat.cast_ofNat (R := ZMod p) (n := 2), ← Nat.cast_mul,
        ← Nat.cast_sub (show i ≤ 2 * u by omega)]
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have hh := Nat.le_of_dvd (show 0 < 2 * u - i by omega) hd
      omega
    rw [map_add, hred _ (by simp [P]), hred _ (map_zero _), ← two_mul]
    apply mul_ne_zero _ hprod
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)
    have hh := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hA : A P = A 0 := by
    have he : (A P + A 0) * (A P - A 0) = (A P + A 0) * 0 := by
      linear_combination hsq
    exact sub_eq_zero.mp (hAunit.mul_right_inj.mp he)
  have hshift : (2 * U + P) * A (P - 1) = (U + P) * A P := by
    let f (i : ℕ) : R := 2 * U + P - (i : R)
    have h1 := prod_range_succ f u
    have h2 := prod_range_succ' f u
    have h3 := h2.symm.trans h1
    have hf : (∏ i ∈ range u, f (i + 1)) = A (P - 1) := by
      apply prod_congr rfl
      intro i _
      simp only [f, Nat.cast_add, Nat.cast_one]
      ring
    have hf' : (∏ i ∈ range u, f i) = A P := by
      apply prod_congr rfl
      intro i _
      dsimp [f]
      ring
    rw [hf, hf'] at h3
    dsimp [f] at h3
    simp only [Nat.cast_zero] at h3
    change A (P - 1) * (2 * U + P - 0) = A P * (2 * U + P - U) at h3
    linear_combination h3
  have desc (n : ℕ) (hn : u ≤ n) :
      (u.factorial : R) * (n.choose u : R) = ∏ i ∈ range u, ((n : R) - (i : R)) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod]
    apply prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (show i ≤ n from (Nat.le_of_lt (mem_range.mp hi)).trans hn)]
  have hB : A (P - 1) = (u.factorial : R) * ((5 * u).choose u : R) := by
    rw [desc _ (by omega)]
    apply prod_congr rfl
    intro i _
    rw [Nat.cast_mul, Nat.cast_ofNat, hP]
    change 2 * U - (i : R) + (3 * U + 1 - 1) = 5 * U - (i : R)
    ring
  have hC : A 0 = (u.factorial : R) * ((2 * u).choose u : R) := by
    rw [desc _ (by omega)]
    apply prod_congr rfl
    intro i _
    rw [Nat.cast_mul, Nat.cast_ofNat]
    change 2 * U - (i : R) + 0 = 2 * U - (i : R)
    rw [add_zero]
  have hfac : IsUnit (u.factorial : R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 2)).mpr
      (fun h => by have := (Fact.out : p.Prime).dvd_factorial.mp h; omega)
  let B : R := (5 * u).choose u
  let C : R := (2 * u).choose u
  have he : (2 * U + P) * B = (U + P) * C := by
    apply hfac.mul_right_inj.mp
    rw [hA, hB, hC] at hshift
    change (2 * U + P) * ((u.factorial : R) * B) = (U + P) * ((u.factorial : R) * C) at hshift
    linear_combination hshift
  have hunit : IsUnit (2 * U + P) := by
    apply unit_of_red
    simp only [map_add, map_mul, map_ofNat, U, P, map_natCast, ZMod.natCast_self, add_zero]
    intro hz
    have hz' : ((2 * u : ℕ) : ZMod p) = 0 := by exact_mod_cast hz
    have hh := Nat.le_of_dvd (show 0 < 2 * u by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz')
    omega
  change (2 * U) * (2 * B - C) = P * C
  apply hunit.mul_right_inj.mp
  linear_combination (2 * U) * (2 * he) - C * hnil

private theorem sq_zero_of_red_zero (a : ZMod (p ^ 2)) (ha : red p a = 0) : a ^ 2 = 0 := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  have hz : (n : ZMod p) = 0 := by simpa using ha
  obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hz
  simp only [Int.cast_mul, Int.cast_natCast, mul_pow, cast_prime_sq, zero_mul]

private theorem one_add_pow_of_sq_eq_zero {R : Type*} [CommRing R] {a : R}
    (ha : a ^ 2 = 0) (n : ℕ) : (1 + a) ^ n = 1 + (n : R) * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (n : R) * ha

private theorem lift_power {u : ℕ} (hpu : p = 3 * u + 1) (hu : 0 < u)
    (a : ZMod (p ^ 2)) :
    (a ^ p) ^ (2 * u) =
      (1 - 2 * (u : ZMod (p ^ 2))) * a ^ (2 * u) + 2 * (u : ZMod (p ^ 2)) * a ^ (5 * u) := by
  by_cases ha : red p a = 0
  · have hs := sq_zero_of_red_zero a ha
    rw [← pow_mul, pow_eq_zero_of_le (show 2 ≤ p * (2 * u) by nlinarith) hs,
      pow_eq_zero_of_le (show 2 ≤ 2 * u by omega) hs,
      pow_eq_zero_of_le (show 2 ≤ 5 * u by omega) hs, mul_zero, mul_zero, add_zero]
  · have hd : (a ^ (p - 1) - 1) ^ 2 = 0 := by
      apply sq_zero_of_red_zero
      rw [map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one ha, sub_self]
    have he : (a ^ (p - 1)) ^ (2 * u) =
        1 + ((2 * u : ℕ) : ZMod (p ^ 2)) * (a ^ (p - 1) - 1) := by
      simpa only [add_sub_cancel] using one_add_pow_of_sq_eq_zero hd (2 * u)
    have hp : 1 + (p - 1) = p := by have := (Fact.out : p.Prime).one_le; omega
    have hexp : p * (2 * u) = 2 * u + (p - 1) * (2 * u) := by
      conv_lhs => rw [← hp, Nat.add_mul, Nat.one_mul]
    rw [← pow_mul, hexp, pow_add, pow_mul a (p - 1) (2 * u), he, Nat.cast_mul, Nat.cast_ofNat,
      ← show a ^ (2 * u) * a ^ (p - 1) = a ^ (5 * u) by rw [← pow_add]; congr 1; omega]
    ring

private theorem binomial_power_sum (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) {u n : ℕ}
    (hpu : p = 3 * u + 1) (hu : 0 < u) (heu : Even u) (hn : u ≤ n) (hn' : n ≤ 5 * u) :
    (∑ a : ZMod p, (lift p a) ^ (2 * u) * (1 - lift p a) ^ n) =
      ((p : ZMod (p ^ 2)) - 1) * ((n.choose u : ZMod (p ^ 2)) + (n.choose (4 * u) : ZMod (p ^ 2))) := by
  let R := ZMod (p ^ 2)
  let P : R := p
  have indices (k : ℕ) (hk : k ≤ n) : (p - 1) ∣ 2 * u + k ↔ k = u ∨ k = 4 * u := by
    rw [show p - 1 = 3 * u by omega]
    constructor
    · rintro ⟨q, hq⟩
      have hq0 : 0 < q := by
        by_contra! h
        have : q = 0 := by omega
        simp [this] at hq
        omega
      have hq3 : q < 3 := by
        by_contra! hh
        have hm := Nat.mul_le_mul_left (3 * u) hh
        rw [show 3 * u * 3 = 9 * u by ring, ← hq] at hm
        omega
      interval_cases q <;> omega
    · rintro (rfl | rfl)
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
  have expand (t : R) : (1 - t) ^ n =
      ∑ k ∈ range (n + 1), (-1 : R) ^ k * t ^ k * (n.choose k : R) := by
    rw [show 1 - t = (-1 : R) * t + 1 by ring, add_pow]
    simp only [mul_pow, one_pow, mul_one]
  calc
    _ = ∑ a : ZMod p, ∑ k ∈ range (n + 1),
        ((-1 : R) ^ k * (n.choose k : R)) * (lift p a) ^ (2 * u + k) := by
      apply sum_congr rfl
      intro a _
      rw [expand, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [pow_add]
      ring
    _ = ∑ k ∈ range (n + 1), ((if k = u then (P - 1) * (n.choose u : R) else 0) +
        (if k = 4 * u then (P - 1) * (n.choose (4 * u) : R) else 0)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [← mul_sum, power_sum g hg (by omega : 0 < 2 * u + k)]
      simp only [indices k (by simpa using hk)]
      have hne : u ≠ 4 * u := by omega
      have h4 : Even (4 * u) := ⟨2 * u, by omega⟩
      obtain rfl | hk₁ := eq_or_ne k u
      · simp only [true_or, if_true, hne, if_false, add_zero, heu.neg_one_pow, one_mul]
        exact mul_comm _ _
      · obtain rfl | hk₂ := eq_or_ne k (4 * u)
        · simp only [hk₁, false_or, if_true, if_false, zero_add, h4.neg_one_pow, one_mul]
          exact mul_comm _ _
        · simp [hk₁, hk₂]
    _ = _ := by
      rw [sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      rw [if_pos (mem_range.mpr (by omega : u < n + 1))]
      by_cases h : 4 * u ≤ n
      · rw [if_pos (mem_range.mpr (by omega : 4 * u < n + 1)), ← mul_add]
      · rw [if_neg (by simpa only [mem_range, Nat.lt_succ_iff] using h),
          Nat.choose_eq_zero_of_lt (by omega : n < 4 * u), Nat.cast_zero, add_zero, add_zero]

private theorem jacobi_lift (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) {u : ℕ}
    (hpu : p = 3 * u + 1) (hu : 0 < u) (heu : Even u) :
    (∑ a : ZMod p, lift p ((a * (1 - a)) ^ (2 * u))) = -((2 * u).choose u : ZMod (p ^ 2)) := by
  let R := ZMod (p ^ 2)
  let P : R := p
  let U : R := u
  let C : R := (2 * u).choose u
  let B : R := (5 * u).choose u
  have hbin (a : ZMod p) :
      lift p ((a * (1 - a)) ^ (2 * u)) =
        (1 - 2 * U) * ((lift p a) ^ (2 * u) * (1 - lift p a) ^ (2 * u)) +
          2 * U * ((lift p a) ^ (2 * u) * (1 - lift p a) ^ (5 * u)) := by
    have he : lift p (1 - a) = (1 - lift p a) ^ p := by
      have h : red p (1 - lift p a) = 1 - a := by rw [map_sub, map_one, red_lift]
      exact (congrArg (lift p) h).symm.trans (lift_red _)
    rw [map_pow, map_mul, mul_pow, he, lift_power hpu hu]
    dsimp only [U]
    ring
  simp_rw [hbin, sum_add_distrib, ← mul_sum]
  rw [binomial_power_sum g hg hpu hu heu (by omega : u ≤ 2 * u) (by omega),
    binomial_power_sum g hg hpu hu heu (by omega : u ≤ 5 * u) (by omega),
    Nat.choose_eq_zero_of_lt (by omega : 2 * u < 4 * u), Nat.cast_zero, add_zero,
    ← show (5 * u).choose u = (5 * u).choose (4 * u) from
      (Nat.choose_symm (by omega : u ≤ 5 * u)).symm.trans (by rw [show 5 * u - u = 4 * u by omega])]
  change (1 - 2 * U) * ((P - 1) * C) + 2 * U * ((P - 1) * (B + B)) = -C
  have hc : (2 * U) * (2 * B - C) = P * C := shifted_choose hpu hu
  linear_combination (P - 1) * hc + C * cast_prime_sq p

private theorem product_mul_one_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (∏ a ∈ (univ : Finset F) \ {0, 1}, a * (1 - a)) = 1 := by
  let S : Finset F := univ \ {0, 1}
  have hsub : (∏ a ∈ S, (1 - a)) = ∏ a ∈ S, a := by
    refine prod_equiv (Equiv.subLeft (1 : F)) (fun a => ?_) (fun _ _ => rfl)
    change a ∈ S ↔ 1 - a ∈ S
    have h₀ : (1 - a = 0) ↔ a = 1 := sub_eq_zero.trans eq_comm
    have h₁ : (1 - a = 1) ↔ a = 0 := by
      constructor
      · intro h
        linear_combination -h
      · intro h
        simp [h]
    simp only [S, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, h₀, h₁, or_comm]
  have hinv : (∏ a ∈ S, a) = ∏ a ∈ S, a⁻¹ := by
    refine prod_equiv (Equiv.inv F) (fun a => ?_) (fun a _ => inv_inv a |>.symm)
    change a ∈ S ↔ a⁻¹ ∈ S
    simp [S]
  change (∏ a ∈ S, a * (1 - a)) = 1
  rw [prod_mul_distrib, hsub]
  calc
    _ = (∏ a ∈ S, a) * (∏ a ∈ S, a⁻¹) := congrArg _ hinv
    _ = ∏ a ∈ S, a * a⁻¹ := (prod_mul_distrib).symm
    _ = 1 := by
      apply prod_eq_one
      intro a ha
      apply mul_inv_cancel₀
      exact fun he => (mem_sdiff.mp ha).2 (by simp [he])

private theorem sum_three_fibers {α M : Type*} [AddCommMonoid M] (s : Finset α)
    (i : α → ℕ) (hi : ∀ a ∈ s, i a < 3) (f : ℕ → M) :
    (∑ a ∈ s, f (i a)) =
      (s.filter (fun a => i a = 0)).card • f 0 +
      (s.filter (fun a => i a = 1)).card • f 1 +
      (s.filter (fun a => i a = 2)).card • f 2 := by
  rw [← sum_fiberwise_of_maps_to' (t := range 3) (fun a ha => mem_range.mpr (hi a ha)) f]
  simp only [sum_range_succ, sum_range_zero, sum_const, zero_add]

private theorem cubic_relation {R : Type*} [CommRing R] {w : R} (h₃ : w ^ 3 = 1)
    (hw : IsUnit (w - 1)) : 1 + w + w ^ 2 = 0 := by
  apply hw.mul_right_inj.mp
  linear_combination h₃

private theorem sum_cubic_values {α R : Type*} [CommRing R] (s : Finset α)
    (i : α → ℕ) (hi : ∀ a ∈ s, i a < 3) (z : R) (hz : 1 + z + z ^ 2 = 0) :
    let N (k : ℕ) := (s.filter (fun a => i a = k)).card
    (∑ a ∈ s, z ^ (i a)) =
      (((N 0 : ℤ) - (N 2 : ℤ) : ℤ) : R) + (((N 1 : ℤ) - (N 2 : ℤ) : ℤ) : R) * z := by
  intro N
  rw [sum_three_fibers s i hi (fun k => z ^ k)]
  simp only [nsmul_eq_mul, pow_zero, pow_one, mul_one, Int.cast_sub, Int.cast_natCast]
  change (N 0 : R) + (N 1 : R) * z + (N 2 : R) * z ^ 2 =
    ((N 0 : R) - (N 2 : R)) + ((N 1 : R) - (N 2 : R)) * z
  linear_combination (N 2 : R) * hz

private theorem cubic_char {u : ℕ} (hpu : p = 3 * u + 1) (hu : 0 < u)
    (g : (ZMod p)ˣ) (hg : orderOf g = p - 1)
    (hgen : ∀ a, a ∈ Subgroup.zpowers g) :
    ∃ (ζ : ℂ) (χ : MulChar (ZMod p) ℂ),
      IsPrimitiveRoot ζ 3 ∧ IsPrimitiveRoot ((g : ZMod p) ^ (2 * u)) 3 ∧ χ g = ζ ∧
      ∀ a : ZMod p, a ≠ 0 → ∃ j < 3, a ^ (2 * u) = ((g : ZMod p) ^ (2 * u)) ^ j ∧ χ a = ζ ^ j := by
  have hgp : IsPrimitiveRoot (g : ZMod p) (p - 1) := by
    refine ⟨ZMod.pow_card_sub_one_eq_one g.ne_zero, fun n hn => ?_⟩
    rw [← hg, orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    simpa using hn
  have hgu : IsPrimitiveRoot ((g : ZMod p) ^ u) 3 := by
    have h : p - 1 = u * 3 := by omega
    have hr := hgp.pow_of_dvd hu.ne' (show u ∣ p - 1 from ⟨3, h⟩)
    rwa [h, Nat.mul_div_cancel_left _ hu] at hr
  let w : ZMod p := (g : ZMod p) ^ (2 * u)
  have hw : IsPrimitiveRoot w 3 := by
    rw [show w = ((g : ZMod p) ^ u) ^ 2 by simp only [w, ← pow_mul, Nat.mul_comm]]
    exact hgu.pow_of_coprime 2 (by decide)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let e : ℂˣ := Units.mk0 ζ (hζ.isUnit (by decide)).ne_zero
  have he : e ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) ℂ := by
    apply (mem_rootsOfUnity _ e).mpr
    rw [ZMod.card_units, show p - 1 = 3 * u by omega, pow_mul]
    have he₃ : e ^ 3 = 1 := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, e] using hζ.pow_eq_one
    rw [he₃, one_pow]
  let χ := MulChar.ofRootOfUnity he hgen
  have hχg : χ g = ζ := by
    simpa only [χ, e, Units.val_mk0] using MulChar.ofRootOfUnity_spec he hgen
  refine ⟨ζ, χ, hζ, hw, hχg, fun a ha => ?_⟩
  obtain ⟨n, hn⟩ :=
    (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hgen (Units.mk0 a ha)))
  have hna : (g : ZMod p) ^ n = a := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using
      congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hn
  refine ⟨n % 3, Nat.mod_lt _ (by decide), ?_, ?_⟩
  · have hwn : a ^ (2 * u) = w ^ n := by
      rw [← hna]
      exact pow_right_comm _ _ _
    exact hwn.trans (pow_eq_pow_mod n hw.pow_eq_one)
  · have hχn : χ a = ζ ^ n := by rw [← hna, map_pow, hχg]
    exact hχn.trans (pow_eq_pow_mod n hζ.pow_eq_one)

/-- The two evaluations of the cubic Jacobi sum have trace `x` and product `p`. -/
private theorem jacobi_quadratic {u : ℕ} (hpu : p = 3 * u + 1) (hu : 0 < u)
    (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) (hgen : ∀ a, a ∈ Subgroup.zpowers g)
    {x y : ℤ} (hrep : 4 * (p : ℤ) = x ^ 2 + 27 * y ^ 2) (hx : x % 3 = 1) :
    let J := ∑ a : ZMod p, lift p ((a * (1 - a)) ^ (2 * u))
    J ^ 2 - (x : ZMod (p ^ 2)) * J + (p : ZMod (p ^ 2)) = 0 := by
  intro J
  obtain ⟨ζ, χ, hζ, hw₀, hχg, hvalues⟩ := cubic_char hpu hu g hg hgen
  let w₀ : ZMod p := (g : ZMod p) ^ (2 * u)
  let S : Finset (ZMod p) := univ \ {0, 1}
  let c (a : ZMod p) := a * (1 - a)
  let i (a : ZMod p) := if (c a) ^ (2 * u) = 1 then 0 else if (c a) ^ (2 * u) = w₀ then 1 else 2
  let N (k : ℕ) := (S.filter (fun a => i a = k)).card
  let A : ℤ := (N 0 : ℤ) - N 2
  let B : ℤ := (N 1 : ℤ) - N 2
  have hw₁ : w₀ ≠ 1 := hw₀.ne_one (by decide)
  have hw₂ : w₀ ^ 2 ≠ 1 := hw₀.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hw₂₁ : w₀ ^ 2 ≠ w₀ := by
    intro he
    have h : (2 : ℕ) = 1 := hw₀.pow_inj (by decide) (by decide) (by simpa only [pow_one] using he)
    omega
  have hvals (a : ZMod p) (ha : a ∈ S) :
      i a < 3 ∧ (c a) ^ (2 * u) = w₀ ^ (i a) ∧ χ (c a) = ζ ^ (i a) := by
    have ha' : a ≠ 0 ∧ a ≠ 1 := by simpa [S] using ha
    obtain ⟨k, hk, hpow, hval⟩ :=
      hvalues (c a) (mul_ne_zero ha'.1 (sub_ne_zero.mpr (Ne.symm ha'.2)))
    change (c a) ^ (2 * u) = w₀ ^ k at hpow
    have he : i a = k := by
      interval_cases k <;> simp [i, hpow, hw₁, hw₂, hw₂₁]
    rw [he]
    exact ⟨hk, hpow, hval⟩
  have hi (a : ZMod p) (ha : a ∈ S) : i a < 3 := (hvals a ha).1
  have hcount : N 0 + N 1 + N 2 = p - 2 := by
    have h := sum_three_fibers S i hi (fun _ => (1 : ℕ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    change S.card = N 0 + N 1 + N 2 at h
    rw [← h]
    dsimp only [S]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_pair zero_ne_one]
  have hexp : (∑ a ∈ S, i a) = N 1 + 2 * N 2 := by
    have h := sum_three_fibers S i hi (fun k : ℕ => k)
    simp only [nsmul_eq_mul, mul_zero, mul_one, zero_add] at h
    exact h.trans (congrArg (fun k : ℕ => N 1 + k) (Nat.mul_comm _ _))
  have hpw : w₀ ^ (N 1 + 2 * N 2) = 1 := by
    rw [← hexp, ← prod_pow_eq_pow_sum]
    calc
      _ = ∏ a ∈ S, (c a) ^ (2 * u) :=
        prod_congr rfl (fun a ha => (hvals a ha).2.1.symm)
      _ = (∏ a ∈ S, c a) ^ (2 * u) := Finset.prod_pow S _ c
      _ = 1 := by rw [show (∏ a ∈ S, c a) = 1 from product_mul_one_sub, one_pow]
  obtain ⟨j, hj⟩ := hw₀.dvd_of_pow_eq_one _ hpw
  let X : ℤ := 2 * A - B
  let Y : ℤ := B / 3
  have hB : B = 3 * Y := by
    dsimp only [B, Y]
    omega
  have hXmod : X % 3 = 1 := by
    dsimp only [X, A, B]
    omega
  have hζrel : 1 + ζ + ζ ^ 2 = 0 :=
    cubic_relation hζ.pow_eq_one (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hζ.ne_one (by decide))))
  have hζmul : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ.pow_eq_one]
  have hζinv : ζ⁻¹ = ζ ^ 2 := (eq_inv_of_mul_eq_one_left hζmul).symm
  have hζalt : (ζ ^ 2) ^ 2 = ζ := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_add, hζ.pow_eq_one, one_mul, pow_one]
  have hζrel' : 1 + ζ ^ 2 + (ζ ^ 2) ^ 2 = 0 := by
    rw [hζalt, add_right_comm, hζrel]
  have hJ : jacobiSum χ χ = (A : ℂ) + (B : ℂ) * ζ := by
    rw [jacobiSum_eq_sum_sdiff]
    calc
      _ = ∑ a ∈ S, ζ ^ (i a) := by
        apply sum_congr rfl
        intro a ha
        exact (map_mul χ a (1 - a)).symm.trans (hvals a ha).2.2
      _ = _ := sum_cubic_values S i hi ζ hζrel
  have hJ' : jacobiSum χ⁻¹ χ⁻¹ = (A : ℂ) + (B : ℂ) * ζ ^ 2 := by
    rw [jacobiSum_eq_sum_sdiff]
    calc
      _ = ∑ a ∈ S, (ζ ^ 2) ^ (i a) := by
        apply sum_congr rfl
        intro a ha
        rw [← map_mul, MulChar.inv_apply_eq_inv', show a * (1 - a) = c a from rfl,
          (hvals a ha).2.2, ← inv_pow, hζinv]
      _ = _ := sum_cubic_values S i hi (ζ ^ 2) hζrel'
  have hχ : χ ≠ 1 := by
    intro h
    exact hζ.ne_one (by decide) (hχg.symm.trans (MulChar.eq_one_iff.mp h g))
  have hχ₂ : χ * χ ≠ 1 := by
    intro h
    have he := MulChar.eq_one_iff.mp h g
    rw [MulChar.mul_apply, hχg, ← pow_two ζ] at he
    exact hζ.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0) (by decide) he
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).ne_zero.symm
  have hn := jacobiSum_mul_jacobiSum_inv hchar hχ hχ hχ₂
  rw [hJ, hJ', ZMod.card] at hn
  have hnC : (A : ℂ) ^ 2 - (A : ℂ) * (B : ℂ) + (B : ℂ) ^ 2 = (p : ℂ) := by
    linear_combination hn - (A : ℂ) * (B : ℂ) * hζrel - (B : ℂ) ^ 2 * hζmul
  have hnZ : A ^ 2 - A * B + B ^ 2 = (p : ℤ) := by exact_mod_cast hnC
  have hrep' : 4 * (p : ℤ) = X ^ 2 + 27 * Y ^ 2 := by
    have h := congrArg (fun z : ℤ => z ^ 2) hB
    dsimp only [X]
    linear_combination -4 * hnZ + 3 * h
  have hX : x = X := rep_unique hrep hrep' hx hXmod
  let w := lift p w₀
  have hw₃ : w ^ 3 = 1 := by
    change (lift p w₀) ^ 3 = 1
    rw [← map_pow, show w₀ ^ 3 = 1 from hw₀.pow_eq_one, map_one]
  have hwrel : 1 + w + w ^ 2 = 0 := by
    apply cubic_relation hw₃
    apply unit_of_red
    change red p (lift p w₀ - 1) ≠ 0
    rw [map_sub, map_one, red_lift, sub_ne_zero]
    exact hw₁
  have hJlift : J = (A : ZMod (p ^ 2)) + (B : ZMod (p ^ 2)) * w := by
    have hz :
        (∑ a ∈ ({0, 1} : Finset (ZMod p)), lift p ((c a) ^ (2 * u))) = 0 := by
      rw [sum_pair zero_ne_one]
      simp [c, show 2 * u ≠ 0 by omega]
    have hr : J = ∑ a ∈ S, lift p ((c a) ^ (2 * u)) := by
      dsimp only [S]
      rw [sum_sdiff_eq_sub (subset_univ _), hz, sub_zero]
    calc
      J = ∑ a ∈ S, w ^ (i a) := by
        rw [hr]
        apply sum_congr rfl
        intro a ha
        rw [(hvals a ha).2.1, map_pow]
      _ = _ := sum_cubic_values S i hi w hwrel
  let J' : ZMod (p ^ 2) := (A : ZMod (p ^ 2)) + (B : ZMod (p ^ 2)) * w ^ 2
  have htrace : J + J' = (x : ZMod (p ^ 2)) := by
    have h := congrArg (Int.castRingHom (ZMod (p ^ 2))) hX
    change (x : ZMod (p ^ 2)) = (X : ZMod (p ^ 2)) at h
    rw [hJlift]
    change _ + ((A : ZMod (p ^ 2)) + (B : ZMod (p ^ 2)) * w ^ 2) = _
    push_cast [X] at h
    linear_combination (B : ZMod (p ^ 2)) * hwrel - h
  have hnorm : J * J' = (p : ZMod (p ^ 2)) := by
    have h := congrArg (Int.castRingHom (ZMod (p ^ 2))) hnZ
    change ((A ^ 2 - A * B + B ^ 2 : ℤ) : ZMod (p ^ 2)) = ((p : ℤ) : ZMod (p ^ 2)) at h
    push_cast at h
    have hm : w ^ 2 * w = 1 := by rw [← pow_succ, hw₃]
    rw [hJlift]
    dsimp only [J']
    linear_combination h + (A : ZMod (p ^ 2)) * (B : ZMod (p ^ 2)) * hwrel +
      (B : ZMod (p ^ 2)) ^ 2 * hm
  linear_combination J * htrace - hnorm

end OMA.CubicBinomial

theorem OMA.solution : OMA.R_oeis_a006077_R2.H2 := by
  intro p u x y hp hpu hrep hx
  have : Fact p.Prime := ⟨hp⟩
  have hu : 0 < u := by have := hp.two_le; omega
  have heu : Even u := by
    obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega)
    rw [Nat.even_iff]
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hgo : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hq := OMA.CubicBinomial.jacobi_quadratic hpu hu g hgo hg hrep hx
  dsimp only at hq
  rw [OMA.CubicBinomial.jacobi_lift g hgo hpu hu heu] at hq
  let R := ZMod (p ^ 2)
  let C : R := (2 * u).choose u
  let P : R := p
  let T : R := (x : R) + C
  have hC : IsUnit C := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
    intro h
    have hd : p ∣ (2 * u).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (show u ≤ 2 * u by omega)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    have := hp.dvd_factorial.mp hd
    omega
  have hct : C * T = -P := by
    change C * ((x : R) + C) = -P
    linear_combination hq
  have ht : T ^ 2 = 0 := by
    have hs := congrArg (fun z : R => z ^ 2) hct
    change (C * T) ^ 2 = (-P) ^ 2 at hs
    rw [mul_pow, neg_sq, show P ^ 2 = 0 from OMA.CubicBinomial.cast_prime_sq p] at hs
    exact (hC.pow 2).mul_right_inj.mp (hs.trans (mul_zero _).symm)
  apply (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mp
  push_cast
  change (x : R) * C = P - (x : R) ^ 2
  change ((x : R) + C) ^ 2 = 0 at ht
  change C * ((x : R) + C) = -P at hct
  linear_combination ht - hct
