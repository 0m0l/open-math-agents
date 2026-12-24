import OMAReductions.R_oeis_a263429_R1

/-!
For p ≥ 7 the binomial congruence forces a sum of inverse cubes to
vanish modulo p² on just the progression p−4, p−8, ... . For p ≡ 3
mod 4 these are the numbers 3 mod 4 below p. Thus only the carry
from a single short power sum and its Fermat correction need comparison.
-/
namespace OMA.R_oeis_a263429_R1_H2_R2

open Finset
open scoped Nat

-- Credit: @joce
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75a7f5fa0e1886d8f79c9243319b3e744cc4a6c7/proofs/oeis-a263429.R1.H2.R1.H1.lean#L15-L220 (via LTS Wiki)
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

-- Credit: @Eloitor
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75a7f5fa0e1886d8f79c9243319b3e744cc4a6c7/reductions/oeis-a263429.R1.H2.R1.H2.R1.lean#L35-L164 (via LTS Wiki)
-- Both k and 2*k, for 1 ≤ k ≤ p/2, give representatives up to sign.
lemma paired {M : Type*} [AddCommMonoid M] {p a : ℕ} (hodd : p % 2 = 1)
    (ha : a = 1 ∨ a = 2) (f : ℕ → M) :
    ∑ j ∈ Ico 1 p, f j =
      ∑ k ∈ Icc 1 (p / 2), (f (a * k) + f (p - a * k)) := by
  let s := Icc 1 (p / 2)
  have he : Ico 1 p = s.image (fun k => a * k) ∪ s.image (fun k => p - a * k) := by
    ext j
    simp only [s, mem_Ico, mem_union, mem_image, mem_Icc]
    constructor
    · intro hj
      rcases ha with rfl | rfl
      · by_cases h : j ≤ p / 2
        · exact Or.inl ⟨j, by omega⟩
        · exact Or.inr ⟨p - j, by omega⟩
      · by_cases h : j % 2 = 0
        · exact Or.inl ⟨j / 2, by omega⟩
        · exact Or.inr ⟨(p - j) / 2, by omega⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> rcases ha with rfl | rfl <;> omega
  have hd : Disjoint (s.image (fun k => a * k)) (s.image (fun k => p - a * k)) := by
    simp only [disjoint_left, s, mem_image, mem_Icc]
    rintro j ⟨k, hk, rfl⟩ ⟨l, hl, h⟩
    rcases ha with rfl | rfl <;> omega
  rw [he, sum_union hd, sum_image, sum_image, sum_add_distrib]
  all_goals
    intro k hk l hl h
    change k ∈ Icc 1 (p / 2) at hk
    change l ∈ Icc 1 (p / 2) at hl
    simp only [mem_Icc] at hk hl
    dsimp at h
    rcases ha with rfl | rfl <;> omega

lemma small_unit {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k < p) (e : ℕ) :
    IsUnit (k : ZMod (p ^ e)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hkp)).symm).pow_right e

lemma reflected {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k < p) :
    ((↑(p - k) : ZMod (p ^ 3))⁻¹) =
      -((k : ZMod (p ^ 3))⁻¹) - p * ((k : ZMod (p ^ 3))⁻¹) ^ 2 -
        (p : ZMod (p ^ 3)) ^ 2 * ((k : ZMod (p ^ 3))⁻¹) ^ 3 := by
  have hu := small_unit hp (Nat.sub_pos_of_lt hkp) (show p - k < p by omega) 3
  apply hu.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ hu, Nat.cast_sub hkp.le]
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hx := ZMod.mul_inv_of_unit _ (small_unit hp hk hkp 3)
  generalize (k : ZMod (p ^ 3))⁻¹ = x at *
  linear_combination -(1 + p * x + (p : ZMod (p ^ 3)) ^ 2 * x ^ 2) * hx + x ^ 3 * hz

/-- Scale the two sums by a⁴ to keep all coefficients integral.
Use the second equality at a = 1 and a = 2 to eliminate the fourth moment. -/
lemma moments {p a : ℕ} (hp : p.Prime) (h : 7 ≤ p) (ha : a = 1 ∨ a = 2) :
    let S := fun e : ℕ => ∑ j ∈ Ico 1 p, ((j : ZMod (p ^ 3))⁻¹) ^ e
    let A := fun e : ℕ => ∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 3))⁻¹) ^ e
    (a : ZMod (p ^ 3)) ^ 4 * S 2 =
        2 * a ^ 2 * A 2 + 2 * a * p * A 3 + 3 * (p : ZMod (p ^ 3)) ^ 2 * A 4 ∧
    (a : ZMod (p ^ 3)) ^ 4 * (p : ZMod (p ^ 3)) ^ 2 * S 4 = 2 * (p : ZMod (p ^ 3)) ^ 2 * A 4 := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have term (k : ℕ) (hk : k ∈ Icc 1 (p / 2)) :
      let x := ((k : ZMod (p ^ 3))⁻¹)
      let y := ((↑(a * k) : ZMod (p ^ 3))⁻¹)
      let z := ((↑(p - a * k) : ZMod (p ^ 3))⁻¹)
      (a : ZMod (p ^ 3)) ^ 4 * (y ^ 2 + z ^ 2) =
          2 * a ^ 2 * x ^ 2 + 2 * a * p * x ^ 3 + 3 * (p : ZMod (p ^ 3)) ^ 2 * x ^ 4 ∧
      (a : ZMod (p ^ 3)) ^ 4 * (p : ZMod (p ^ 3)) ^ 2 * (y ^ 4 + z ^ 4) =
          2 * (p : ZMod (p ^ 3)) ^ 2 * x ^ 4 := by
    rw [mem_Icc] at hk
    have hak : 0 < a * k ∧ a * k < p := by rcases ha with rfl | rfl <;> omega
    have he : (k : ZMod (p ^ 3))⁻¹ = a * (↑(a * k) : ZMod (p ^ 3))⁻¹ := by
      have hu := small_unit hp hk.1 (show k < p by omega) 3
      apply hu.mul_left_cancel
      rw [ZMod.mul_inv_of_unit _ hu, ← mul_assoc, mul_comm (k : ZMod (p ^ 3)), ← Nat.cast_mul,
        ZMod.mul_inv_of_unit _ (small_unit hp hak.1 hak.2 3)]
    dsimp only
    rw [reflected hp hak.1 hak.2, he]
    generalize (↑(a * k) : ZMod (p ^ 3))⁻¹ = y
    constructor <;> ring_nf <;> simp (disch := decide) only [show ∀ n : ℕ, 3 ≤ n → (p : ZMod (p ^ 3)) ^ n = 0 from
      fun n hn => pow_eq_zero_of_le hn hz] <;> ring
  dsimp only
  constructor
  · rw [paired ho ha, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k hk => (term k hk).1
  · rw [paired ho ha, mul_sum, mul_sum]
    exact sum_congr rfl fun k hk => (term k hk).2

/-- The inverse-square sum modulo p³ is determined by the half inverse-cube sum. -/
lemma cube_identity {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    3 * (∑ j ∈ Ico 1 p, ((j : ZMod (p ^ 3))⁻¹) ^ 2) =
      -(p : ZMod (p ^ 3)) * ∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 3))⁻¹) ^ 3 := by
  obtain ⟨h₁, g₁⟩ := moments (a := 1) hp h (.inl rfl)
  obtain ⟨h₂, g₂⟩ := moments (a := 2) hp h (.inr rfl)
  push_cast at h₁ h₂ g₁ g₂
  have u2 : IsUnit (2 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 2) (by omega) 3
  have u5 : IsUnit (5 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 5) (by omega) 3
  apply ((u2.pow 3).mul u5).mul_left_cancel
  linear_combination 10 * h₂ - 40 * h₁ + 48 * g₁ - 3 * g₂

lemma cube_test {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    (∑ j ∈ Ico 1 p, ((j : ZMod (p ^ 3))⁻¹) ^ 2) = 0 ↔
      (∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 2))⁻¹) ^ 3) = 0 := by
  let f := ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))
  have red (x : ZMod (p ^ 3)) : -(p : ZMod (p ^ 3)) * x = 0 ↔ f x = 0 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [neg_mul, neg_eq_zero, ← ZMod.natCast_zmod_val x, map_natCast, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
    generalize x.val = n
    rw [show p ^ 3 = p * p ^ 2 by ring]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos, Nat.mul_dvd_mul_left p⟩
  have u3 : IsUnit (3 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 3) (by omega) 3
  rw [← u3.mul_right_inj, mul_zero, cube_identity hp h, red, map_sum]
  refine Eq.congr_left (sum_congr rfl fun k hk => ?_)
  rw [mem_Icc] at hk
  have hk' : k < p := by omega
  rw [map_pow]
  congr 1
  apply (small_unit hp hk.1 hk' 2).mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ (small_unit hp hk.1 hk' 2), ← map_natCast f k, ← map_mul,
      ZMod.mul_inv_of_unit _ (small_unit hp hk.1 hk' 3), map_one]
lemma fourth_vanish {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    (p : ZMod (p ^ 3)) ^ 2 * (∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 3))⁻¹) ^ 4) = 0 := by
  have g₁ := (moments (a := 1) hp h (.inl rfl)).2
  have g₂ := (moments (a := 2) hp h (.inr rfl)).2
  push_cast at g₁ g₂
  have u2 : IsUnit (2 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 2) (by omega) 3
  have u3 : IsUnit (3 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 3) (by omega) 3
  have u5 : IsUnit (5 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 5) (by omega) 3
  apply (u2.mul (u3.mul u5)).mul_left_cancel
  linear_combination g₂ - 16 * g₁

lemma half_zero {p : ℕ} (hp : p.Prime) (h : 7 ≤ p)
    (test : (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 5]) :
    (∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 2))⁻¹) ^ 3) = 0 := by
  apply (cube_test hp h).mp
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr test
  rw [Nat.cast_one, pairedCentral hp h] at hc
  let f := ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) (ZMod (p ^ 3))
  have hz : f (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 2) = 0 := by
    apply (reduceMul (pow_pos hp.pos 5) (pow_pos hp.pos 2) (pow_add p 2 3) _).mp
    rw [Nat.cast_pow]
    linear_combination -hc
  rw [map_sum] at hz
  refine Eq.trans (sum_congr rfl fun k hk => ?_) hz
  rw [map_pow, castInverse _ _ (intervalUnit hp hk), map_natCast]

lemma fourth_zero {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    (p : ZMod (p ^ 2)) * (∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 2))⁻¹) ^ 4) = 0 := by
  let f := ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))
  have hz : f ((p : ZMod (p ^ 3)) *
      ∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 3))⁻¹) ^ 4) = 0 := by
    apply (reduceMul (pow_pos hp.pos 3) hp.pos (by ring : p ^ 3 = p * p ^ 2) _).mp
    rw [← mul_assoc, ← sq]
    exact fourth_vanish hp h
  rw [map_mul, map_natCast, map_sum] at hz
  refine Eq.trans (congrArg (fun x => (p : ZMod (p ^ 2)) * x) (sum_congr rfl fun k hk => ?_)) hz
  rw [mem_Icc] at hk
  rw [map_pow, castInverse _ _ (small_unit hp hk.1 (by omega) 3), map_natCast]

lemma mirror {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (lt : k < p) :
    ((↑(p-k) : ZMod (p ^ 2))⁻¹) ^ 3 =
      -((k : ZMod (p ^ 2))⁻¹)^3 - 3*p*((k : ZMod (p ^ 2))⁻¹)^4 := by
  have z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  let x := (k : ZMod (p ^ 2))⁻¹
  have aux : (↑(p-k) : ZMod (p ^ 2))⁻¹ = -x - p*x^2 := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [Nat.cast_sub lt.le]
    have h : (k : ZMod (p ^ 2))*x = 1 := ZMod.mul_inv_of_unit _ (small_unit hp hk lt 2)
    linear_combination (1+p*x)*h - x^2*z
  rw [aux]
  change (-x - p*x^2)^3 = -x^3 - 3*p*x^4
  linear_combination -(3*x^5+p*x^6)*z

lemma scale_two {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (lt : 2*k < p) :
    (k : ZMod (p ^ 2))⁻¹ = 2 * (↑(2*k) : ZMod (p ^ 2))⁻¹ := by
  symm
  have u := small_unit hp hk (by omega) 2
  apply u.mul_left_cancel
  rw [← mul_assoc, mul_comm (k : ZMod (p ^ 2)), ZMod.mul_inv_of_unit _ u]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    ZMod.mul_inv_of_unit _ (small_unit hp (by omega : 0 < 2*k) lt 2)

lemma odd_zero {p : ℕ} (hp : p.Prime) (h : 7 ≤ p)
    (hr : (∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 2))⁻¹) ^ 3) = 0) :
    (∑ k ∈ Icc 1 (p / 2), ((↑(p-2*k) : ZMod (p ^ 2))⁻¹) ^ 3) = 0 := by
  have u : IsUnit (2 : ZMod (p ^ 2)) := small_unit hp (by decide : 0 < 2) (by omega) 2
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  apply (u.pow 4).mul_left_cancel
  rw [mul_zero]
  have e : (2 : ZMod (p ^ 2))^4 * (∑ k ∈ Icc 1 (p / 2),
      ((↑(p-2*k) : ZMod (p ^ 2))⁻¹) ^ 3) =
      -2 * (∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 2))⁻¹) ^ 3) -
      3 * ((p : ZMod (p ^ 2)) * ∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 2))⁻¹) ^ 4) := by
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    rw [mem_Icc] at hk
    rw [mirror hp (by omega : 0 < 2*k) (by omega), scale_two hp hk.1 (by omega)]
    ring
  rw [e,hr,fourth_zero hp h]
  ring

lemma split_half {M : Type*} [AddCommGroup M] {p : ℕ} (h : p % 4 = 3) (f : ℕ → M) :
    (∑ j ∈ Icc 1 (p/2), f j) - (∑ k ∈ Icc 1 (p/2), f (p-2*k)) =
    ∑ k ∈ Icc 1 (p/4), (f (2*k) - f (p-2*k)) := by
  let L := Icc 1 (p/4)
  let U := Ioc (p/4) (p/2)
  have he : Icc 1 (p/2) = L.image (fun k => 2*k) ∪ U.image (fun k => p-2*k) := by
    ext j
    simp only [L,U,mem_Icc,mem_union,mem_image,mem_Ioc]
    constructor
    · intro hj
      by_cases even : j % 2 = 0
      · exact Or.inl ⟨j/2, by omega⟩
      · exact Or.inr ⟨(p-j)/2, by omega⟩
    · rintro (⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩) <;> omega
  have dis : Disjoint (L.image (fun k => 2*k)) (U.image (fun k => p-2*k)) := by
    simp only [disjoint_left,mem_image]
    rintro j ⟨x,_,rfl⟩ ⟨y,hy,eq⟩
    simp only [U,mem_Ioc] at hy
    omega
  have dec : Icc 1 (p/2) = L ∪ U := by
    ext
    simp only [mem_union,L,U,mem_Icc,mem_Ioc]
    omega
  have dis' : Disjoint L U := by
    simp only [disjoint_left,L,U,mem_Icc,mem_Ioc]
    intros
    omega
  have il : Set.InjOn (fun k : ℕ => 2*k) ↑L := by
    intro i _ j _ hij
    dsimp at hij
    omega
  have iu : Set.InjOn (fun k : ℕ => p-2*k) ↑U := by
    intro i hi j hj hij
    change i ∈ Ioc (p/4) (p/2) at hi
    change j ∈ Ioc (p/4) (p/2) at hj
    rw [mem_Ioc] at hi hj
    dsimp at hij
    omega
  conv_lhs => lhs; rw [he,sum_union dis,sum_image il,sum_image iu]
  conv_lhs => rhs; rw [dec,sum_union dis']
  rw [sum_sub_distrib]
  dsimp only [L]
  abel

lemma quarter_zero {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (h : 7 ≤ p)
    (test : (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 5]) :
    (∑ k ∈ Icc 1 (p/4), ((↑(p-4*k) : ZMod (p ^ 2))⁻¹) ^ 3) = 0 := by
  let f := fun j : ℕ => ((j : ZMod (p ^ 2))⁻¹)^3
  have hr := half_zero hp h test
  have ho := odd_zero hp h hr
  have u : IsUnit (2 : ZMod (p ^ 2)) := small_unit hp (by decide : 0 < 2) (by omega) 2
  have hx := split_half hp4 f
  change (∑ j ∈ Icc 1 (p/2), f j) = 0 at hr
  change (∑ k ∈ Icc 1 (p/2), f (p-2*k)) = 0 at ho
  rw [hr,ho,sub_zero] at hx
  apply (u.pow 4).neg.mul_left_cancel
  rw [mul_zero,mul_sum]
  refine Eq.trans (sum_congr rfl fun k hk => ?_) hx.symm
  rw [mem_Icc] at hk
  dsimp only [f]
  rw [mirror hp (by omega : 0 < 4*k) (by omega),
    mirror hp (by omega : 0 < 2*k) (by omega),
    scale_two hp (by omega : 0 < 2*k) (by omega), show 2*(2*k) = 4*k by omega]
  ring

lemma lift_term {p j : ℕ} (hp : p.Prime) (h : 7 ≤ p) (hj : 0 < j) (hlt : j < p) :
    ((j : ZMod (p ^ 2))⁻¹)^3 = (j : ZMod (p ^ 2))^(p-4) -
      p * ((j : ZMod (p ^ 2))^(p-4) * ↑((j^(p-1)-1)/p)) := by
  have cop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hlt)).symm
  have hd : p ∣ j^(p-1)-1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hj)).mp (Nat.ModEq.pow_card_sub_one_eq_one hp cop).symm
  let q := (j^(p-1)-1)/p
  have eq : j^(p-1) = 1 + p*q := by
    dsimp [q]
    rw [Nat.mul_div_cancel' hd]
    have := Nat.one_le_pow (p-1) j hj
    omega
  have he := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) eq
  push_cast at he
  have u := small_unit hp hj hlt 2
  apply (u.pow 3).mul_left_cancel
  rw [← mul_pow,ZMod.mul_inv_of_unit _ u,one_pow]
  have z : (p : ZMod (p ^ 2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have a : (j : ZMod (p ^ 2))^3 * (j : ZMod (p ^ 2))^(p-4) = 1 + p*q := by
    rw [← pow_add,show 3 + (p-4) = p-1 by omega,he]
  change 1 = (j : ZMod (p ^ 2))^3 * ((j : ZMod (p ^ 2))^(p-4) - p * ((j : ZMod (p ^ 2))^(p-4)*q))
  linear_combination (p*(q : ZMod (p ^ 2))-1)*a + (q : ZMod (p ^ 2))^2*z

/-- The two known exceptional fourth-power residues, with their next digits. -/
def H1 : Prop :=
  Nat.choose (2*16843-1) (16843-1) ≡ 1 + 3323 * 16843^4 [MOD 16843^5] ∧
  Nat.choose (2*2124679-1) (2124679-1) ≡ 1 + 1624374 * 2124679^4 [MOD 2124679^5]

/-- At every other candidate compare the carry in the short power sum with
its correction weighted by the ordinary Fermat quotient. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 3 → p ≠ 16843 → p ≠ 2124679 →
    let X := ∑ k ∈ Icc 1 (p/4), (p-4*k)^(p-4)
    let Y := ∑ k ∈ Icc 1 (p/4), (p-4*k)^(p-4) * (((p-4*k)^(p-1)-1)/p)
    p ∣ X → ¬ X/p ≡ Y [MOD p]

theorem main : H1 → H2 → OMA.R_oeis_a263429_R1.H2 := by
  intro cert digits p hp hp5 hp4 test
  have h : 7 ≤ p := by omega
  by_cases a : p = 16843
  · subst p
    have bad : ¬ 1 + 3323 * 16843^4 ≡ 1 [MOD 16843^5] := by decide +kernel
    exact bad (cert.1.symm.trans test)
  by_cases b : p = 2124679
  · subst p
    have bad : ¬ 1 + 1624374 * 2124679^4 ≡ 1 [MOD 2124679^5] := by decide +kernel
    exact bad (cert.2.symm.trans test)
  let X := ∑ k ∈ Icc 1 (p/4), (p-4*k)^(p-4)
  let Y := ∑ k ∈ Icc 1 (p/4), (p-4*k)^(p-4) * (((p-4*k)^(p-1)-1)/p)
  have he : (X : ZMod (p^2)) - p * (Y : ZMod (p^2)) = 0 := by
    refine Eq.trans ?_ (quarter_zero hp hp4 h test)
    simp only [X,Y,Nat.cast_sum,Nat.cast_pow,Nat.cast_mul,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    rw [mem_Icc] at hk
    exact (lift_term hp h (by omega : 0 < p-4*k) (by omega)).symm
  have eq : X ≡ p * Y [MOD p^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul]
    exact sub_eq_zero.mp he
  have div : p ∣ X := Nat.modEq_zero_iff_dvd.mp <|
    (eq.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p Y))
  apply digits p hp h hp4 a b div
  rw [sq] at eq
  have e : p * (X/p) ≡ p * Y [MOD p*p] := by rwa [Nat.mul_div_cancel' div]
  exact Nat.ModEq.mul_left_cancel' hp.ne_zero e

end OMA.R_oeis_a263429_R1_H2_R2

