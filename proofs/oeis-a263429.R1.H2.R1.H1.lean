import OMAReductions.R_oeis_a263429_R1_H2_R1

/-!
# Normalized Pascal entries modulo the prime cube

The paired central binomial product modulo the fifth power reduces the
congruence to sums of inverse squares and fourth powers in the prime field.
-/

-- Credit: @joce

open Finset
open scoped Nat

private theorem reduceMul {m a b : ℕ} (hm : 0 < m) (ha : 0 < a) (hmul : m = a * b)
    (x : ZMod m) : (a : ZMod m) * x = 0 ↔
      ZMod.castHom (show b ∣ m from ⟨a, hmul.trans (mul_comm a b)⟩) (ZMod b) x = 0 := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, map_natCast, ZMod.natCast_eq_zero_iff]
  conv_lhs => arg 1; rw [hmul]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left ha, Nat.mul_dvd_mul_left _⟩

private theorem castInverse {m n : ℕ} (f : ZMod m →+* ZMod n)
    (x : ZMod m) (hx : IsUnit x) : f x⁻¹ = (f x)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  rw [← map_mul, ZMod.mul_inv_of_unit x hx, map_one]

private theorem intervalUnit {p a k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    IsUnit (k : ZMod (p ^ a)) := by
  rw [ZMod.isUnit_iff_coprime]
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hk
  exact ((hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hhi)
    (Nat.le_of_dvd hlo hd))).symm).pow_right _

private theorem inversePowers {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hr : d < p - 1) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ d = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have cast_fin (k : Fin p) : (k.val : ZMod p) = ZMod.finEquiv p k := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    exact Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  have all : (∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ d) = 0 := calc
    _ = ∑ k : Fin p, ((k.val : ZMod p)⁻¹) ^ d := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ k : Fin p, ((ZMod.finEquiv p k)⁻¹) ^ d := by
      exact sum_congr rfl fun k _ => by rw [cast_fin]
    _ = ∑ x : ZMod p, x⁻¹ ^ d :=
      (ZMod.finEquiv p).toEquiv.sum_comp (fun x : ZMod p => x⁻¹ ^ d)
    _ = ∑ x : ZMod p, x ^ d := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x ^ d)
    _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa [ZMod.card] using hr)
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.pos] at all
  simpa [zero_pow hd.ne'] using all

-- Truncate the product after its quadratic term, keeping both sides integral.
private theorem quadraticProduct {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (a : ι → R) (t : R) (ht : t ^ 3 = 0) :
    2 * (∏ i ∈ s, (1 + t * a i)) =
      2 + 2 * t * (∑ i ∈ s, a i) + t ^ 2 * ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, sum_insert hi]
    have hmul := congrArg (fun x : R => (1 + t * a i) * x) ih
    linear_combination hmul + a i * ((∑ j ∈ s, a j) ^ 2 - ∑ j ∈ s, a j ^ 2) * ht

private theorem centralProduct {p m : ℕ} (hp : p.Prime)
    (hunit : ∀ k ∈ Ico 1 p, IsUnit (k : ZMod m)) :
    (∏ k ∈ Ico 1 p, (1 + (p : ZMod m) * (k : ZMod m)⁻¹)) =
      ((2 * p - 1).choose (p - 1) : ZMod m) := by
  have hp' : p - 1 + 1 = p := by have := hp.pos; omega
  let denom : ZMod m := ∏ k ∈ Ico 1 p, (k : ZMod m)
  have hun : IsUnit denom := IsUnit.prod_iff.mpr hunit
  have hdenom : denom = ((p - 1)! : ZMod m) := by
    change (∏ k ∈ Ico 1 p, (k : ZMod m)) = _
    rw [← Nat.cast_prod, ← prod_Ico_id_eq_factorial, hp']
  apply hun.mul_right_cancel
  rw [show denom = ∏ k ∈ Ico 1 p, (k : ZMod m) from rfl, ← prod_mul_distrib]
  calc
    _ = ∏ k ∈ Ico 1 p, ((p + k : ℕ) : ZMod m) := by
      apply prod_congr rfl
      intro k hk
      rw [add_mul, mul_assoc, ZMod.inv_mul_of_unit _ (hunit k hk)]
      push_cast
      ring
    _ = ((p + 1).ascFactorial (p - 1) : ZMod m) := by
      rw [← Nat.cast_prod, prod_Ico_eq_prod_range, Nat.ascFactorial_eq_prod_range]
      simp only [Nat.add_assoc]
    _ = _ := by
      change ((p + 1).ascFactorial (p - 1) : ZMod m) = _ * denom
      rw [Nat.ascFactorial_eq_factorial_mul_choose, hdenom,
        show p + (p - 1) = 2 * p - 1 by omega]
      push_cast
      ring

private theorem pairedCentral {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ((2 * p - 1).choose (p - 1) : ZMod (p ^ 5)) =
      1 - (p : ZMod (p ^ 5)) ^ 2 * (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 2) := by
  let : Fact p.Prime := ⟨hp⟩
  let R := ZMod (p ^ 5)
  let P : R := p
  let recip (k : ℕ) : R := (k : R)⁻¹
  let paired (k : ℕ) : R := recip k * recip (p - k)
  let c : R := ∑ k ∈ Ico 1 p, paired k
  let d : R := ∑ k ∈ Ico 1 p, paired k ^ 2
  let h : R := ∑ k ∈ Ico 1 p, recip k ^ 2
  let f (k : ℕ) : R := 1 + P * recip k
  let w : R := ∏ k ∈ Ico 1 p, f k
  have hp5 : P ^ 5 = 0 := by
    change (p : ZMod (p ^ 5)) ^ 5 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hunit (k : ℕ) (hk : k ∈ Ico 1 p) : IsUnit (k : R) := intervalUnit hp hk
  have htwo : IsUnit (2 : R) := by exact hunit 2 (mem_Ico.mpr (by omega))
  have reflect (k : ℕ) (hk : k ∈ Ico 1 p) : p - k ∈ Ico 1 p := by
    rw [mem_Ico] at hk ⊢
    omega
  have recip_add (k : ℕ) (hk : k ∈ Ico 1 p) :
      recip k + recip (p - k) = P * paired k := by
    have hu := ZMod.mul_inv_of_unit _ (hunit k hk)
    have hv := ZMod.mul_inv_of_unit _ (hunit (p - k) (reflect k hk))
    have hcast : (k : R) + ((p - k : ℕ) : R) = P := by
      rw [← Nat.cast_add, show k + (p - k) = p from by have := (mem_Ico.mp hk).2; omega]
    dsimp only [recip, paired]
    linear_combination - recip (p-k) * hu - recip k * hv + paired k * hcast
  let reduce : R →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) _
  have reduce_paired (k : ℕ) (hk : k ∈ Ico 1 p) :
      reduce (paired k) = -((k : ZMod p)⁻¹) ^ 2 := by
    have hcast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
      rw [Nat.cast_sub (mem_Ico.mp hk).2.le, ZMod.natCast_self, zero_sub]
    simp only [paired, recip, map_mul, castInverse _ _ (hunit k hk),
      castInverse _ _ (hunit (p-k) (reflect k hk)), map_natCast, hcast, inv_neg]
    ring
  have hc : reduce c = 0 := by
    rw [show c = ∑ k ∈ Ico 1 p, paired k from rfl, map_sum]
    rw [sum_congr rfl (fun k hk => reduce_paired k hk), sum_neg_distrib,
      inversePowers hp (by decide : 0 < 2) (by omega), neg_zero]
  have hd : reduce d = 0 := by
    rw [show d = ∑ k ∈ Ico 1 p, paired k ^ 2 from rfl, map_sum]
    calc
      _ = ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 4 := by
        apply sum_congr rfl
        intro k hk
        rw [map_pow, reduce_paired k hk]
        ring
      _ = 0 := inversePowers hp (by decide : 0 < 4) (by omega)
  have hc4 (a : R) (ha : reduce a = 0) : P ^ 4 * a = 0 := by
    rw [show P ^ 4 = ((p ^ 4 : ℕ) : R) from (Nat.cast_pow p 4).symm]
    exact (reduceMul (pow_pos hp.pos 5) (pow_pos hp.pos 4) rfl a).mpr ha
  have prod_pair : w ^ 2 = ∏ k ∈ Ico 1 p, (1 + P ^ 2 * (2 * paired k)) := by
    have hrefl : (∏ k ∈ Ico 1 p, f (p - k)) = w := by
      exact (prod_Ico_reflect f 1 (show p ≤ p + 1 by omega)).trans
        (by rw [show p + 1 - p = 1 by omega, show p + 1 - 1 = p by omega])
    rw [pow_two]
    conv_lhs => arg 2; rw [← hrefl]
    change ((∏ k ∈ Ico 1 p, f k) * (∏ k ∈ Ico 1 p, f (p - k))) = _
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro k hk
    dsimp only [f]
    change (1 + P * recip k) * (1 + P * recip (p - k)) = 1 + P ^ 2 * (2 * (recip k * recip (p-k)))
    linear_combination P * recip_add k hk
  have hw_square : w ^ 2 = 1 + 2 * P ^ 2 * c := by
    apply htwo.mul_left_cancel
    rw [prod_pair]
    have ht : (P ^ 2) ^ 3 = 0 := by linear_combination P * hp5
    have hquad := quadraticProduct (Ico 1 p) (fun k => 2 * paired k) (P ^ 2) ht
    have hsum : (∑ k ∈ Ico 1 p, (2 * paired k) ^ 2) = 4 * d := by
      rw [show d = ∑ k ∈ Ico 1 p, paired k ^ 2 from rfl, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [← mul_sum, hsum] at hquad
    change 2 * (∏ k ∈ Ico 1 p, (1 + P ^ 2 * (2 * paired k))) =
      2 + 2 * P ^ 2 * (2 * c) + (P ^ 2) ^ 2 * ((2 * c) ^ 2 - 4 * d) at hquad
    linear_combination hquad + 4 * c * hc4 c hc - 4 * hc4 d hd
  have hh_sum : 2 * h = P ^ 2 * d - 2 * c := calc
    _ = ∑ k ∈ Ico 1 p, (recip k ^ 2 + recip (p-k) ^ 2) := by
      rw [sum_add_distrib, sum_Ico_reflect (fun k => recip k ^ 2) 1 (show p ≤ p + 1 by omega),
        show p + 1 - p = 1 by omega, show p + 1 - 1 = p by omega]
      change 2 * h = h + h
      ring
    _ = ∑ k ∈ Ico 1 p, (P ^ 2 * paired k ^ 2 - 2 * paired k) := by
      apply sum_congr rfl
      intro k hk
      have hsum := recip_add k hk
      change recip k + recip (p-k) = P * (recip k * recip (p-k)) at hsum
      change _ = P ^ 2 * (recip k * recip (p-k)) ^ 2 - 2 * (recip k * recip (p-k))
      linear_combination (recip k + recip (p-k) + P * (recip k * recip (p-k))) * hsum
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  let goal : R := 1 - P ^ 2 * h
  have hsq : w ^ 2 = goal ^ 2 := by
    have hred : reduce h = 0 := by
      rw [show h = ∑ k ∈ Ico 1 p, recip k ^ 2 from rfl, map_sum]
      dsimp only [recip]
      simp_rw [map_pow]
      exact (sum_congr rfl fun k hk => by
        rw [castInverse _ _ (hunit k hk), map_natCast]).trans (inversePowers hp (by decide) (by omega))
    dsimp only [goal]
    linear_combination hw_square + P ^ 2 * hh_sum + hc4 d hd - h * hc4 h hred
  have hgood : IsUnit (w + goal) := by
    have hprod (s : Finset ℕ) : ∃ a : R, (∏ k ∈ s, f k) = 1 + P * a := by
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert k s hk ih =>
        obtain ⟨a, ha⟩ := ih
        refine ⟨recip k + a + P * recip k * a, ?_⟩
        rw [prod_insert hk, ha]
        dsimp [f]
        ring
    obtain ⟨a, ha⟩ := hprod (Ico 1 p)
    change w = 1 + P * a at ha
    have hn : IsNilpotent (P * (a - P * h)) := ⟨5, by rw [mul_pow, hp5, zero_mul]⟩
    have he : w + goal = 2 + P * (a - P * h) := by
      rw [ha]
      dsimp only [goal]
      ring
    rw [he]
    exact hn.isUnit_add_left_of_commute htwo (Commute.all _ _)
  have hw : w = goal := hgood.mul_right_cancel (by linear_combination hsq)
  exact (centralProduct hp hunit).symm.trans hw

-- Reproduce the reduction's normalized Vandermonde identity to use it modulo the fifth power.
private theorem vandermonde {p : ℕ} (hp : p.Prime) :
    2 * (2 * p - 1).choose (p - 1) =
      2 + p ^ 2 * ∑ k ∈ Ico 1 p, (p.choose k / p) ^ 2 := by
  have hsplit : (2 * p).choose p =
      (∑ k ∈ Ico 1 p, p ^ 2 * (p.choose k / p) ^ 2) + 2 := by
    rw [← Nat.sum_range_choose_sq, sum_range_succ, range_eq_Ico,
      sum_eq_sum_Ico_succ_bot hp.pos]
    rw [sum_congr rfl fun k hk => (show p.choose k ^ 2 = p ^ 2 * (p.choose k / p) ^ 2 by
      rw [← mul_pow, Nat.mul_div_cancel' (hp.dvd_choose_self
        (Nat.ne_of_gt (mem_Ico.mp hk).1) (mem_Ico.mp hk).2)])]
    simp
    ring
  rw [← mul_sum] at hsplit
  have hcentral : (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
      Nat.choose_succ_succ', Nat.choose_symm_half, Nat.add_sub_cancel]
    exact (two_mul _).symm
  rw [← hcentral, hsplit, add_comm]

theorem OMA.solution : OMA.R_oeis_a263429_R1_H2_R1.H1 := by
  intro p hp hp7
  let R := ZMod (p ^ 5)
  let s : R := ∑ k ∈ Ico 1 p, ((p.choose k / p : ℕ) : R) ^ 2
  let h : R := ∑ k ∈ Ico 1 p, ((k : R)⁻¹) ^ 2
  have hv : 2 * ((2 * p - 1).choose (p - 1) : R) = 2 + (p : R) ^ 2 * s := by
    have hv' := congrArg (Nat.castRingHom R) (vandermonde hp)
    rw [map_mul, map_add, map_mul, map_pow, map_sum] at hv'
    simp only [map_pow, map_ofNat] at hv'
    exact hv'
  have hc := pairedCentral hp hp7
  change ((2 * p - 1).choose (p - 1) : R) = 1 - (p : R) ^ 2 * h at hc
  have hz : (p : R) ^ 2 * (s + 2 * h) = 0 := by linear_combination 2 * hc - hv
  let reduce : R →+* ZMod (p ^ 3) := ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) _
  have hzero : reduce (s + 2 * h) = 0 := by
    apply (reduceMul (pow_pos hp.pos 5) (pow_pos hp.pos 2) (pow_add p 2 3) _).mp
    rwa [Nat.cast_pow]
  simp only [map_add, map_mul, map_ofNat] at hzero
  have hs : reduce s = ∑ k ∈ Ico 1 p, ((p.choose k / p : ℕ) : ZMod (p ^ 3)) ^ 2 := by
    simp only [s, map_sum, map_pow]
    exact sum_congr rfl fun k _ => congrArg (fun x => x ^ 2) (map_natCast reduce (p.choose k / p))
  have hh : reduce h = ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3))⁻¹) ^ 2 := by
    rw [show h = ∑ k ∈ Ico 1 p, ((k : R)⁻¹) ^ 2 from rfl, map_sum]
    apply sum_congr rfl
    intro k hk
    have hku : IsUnit (k : R) := intervalUnit hp hk
    rw [map_pow, castInverse _ _ hku, map_natCast]
  rw [hs, hh] at hzero
  linear_combination hzero
