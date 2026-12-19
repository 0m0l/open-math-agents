import OMAReductions.R_oeis_a176547_R1
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Analysis.Complex.Circle
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

-- Step H1 of reduction oeis-a176547.R1 (reductions/oeis-a176547.R1.lean)
-- Credit: @julianibarz

namespace OMA.CubicCriterion

open Finset

-- Comparing the two norm representations forces the second coordinate to be even.
private lemma normParity {p a b : ℕ} (hp : (6*p+1).Prime)
    (hab : 6*p+1 = a^2 + 27*b^2) {x y : ℤ}
    (h : x^2 - x*y + y^2 = (6*p+1 : ℕ)) (hy : 3 ∣ y) : 2 ∣ y := by
  let q : ℤ := (6*p+1 : ℕ)
  let r : ℤ := (a : ℤ) + 3*b
  let s : ℤ := 6*b
  change x^2 - x*y + y^2 = q at h
  have hq : q = 6*(p : ℤ)+1 := rfl
  have hqpos : 0 < q := by rw [hq]; positivity
  have hr : r^2 - r*s + s^2 = q := by
    dsimp [r,s,q]
    have hab' : (6*(p : ℤ)+1) = (a : ℤ)^2 + 27*(b : ℤ)^2 := by exact_mod_cast hab
    linarith only [hab', show ((a : ℤ) + 3*b)^2 - ((a : ℤ)+3*b)*(6*b)+(6*(b : ℤ))^2 =
      (a : ℤ)^2+27*(b : ℤ)^2 by ring]
  have hs : 2 ∣ s := ⟨3*b, by dsimp [s]; ring⟩
  have hodd : r % 2 = 1 := by
    have hs' : s % 2 = 0 := Int.emod_eq_zero_of_dvd hs
    have hh := congrArg (· % 2) hr
    simp only [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_two, hs', mul_zero,
      Int.zero_emod, sub_zero, add_zero, Int.emod_emod] at hh
    have hqq : q % 2 = 1 := by omega
    by_contra hn
    have hz : r % 2 = 0 := by omega
    simp [hz, hqq] at hh
  have hprime : Prime q := Nat.prime_iff_prime_int.mp hp
  have hprod : (y*r-x*s)*(y*r+x*s-y*s) = q * (y^2-s^2) := by
    linear_combination y^2 * hr - s^2 * h
  have hzero (R : ℤ) (hR : R^2 - R*s + s^2 = q) (hd : q ∣ y*R-x*s) :
      y*R-x*s = 0 := by
    obtain ⟨k,hk⟩ := hd
    have hd3 : 3 ∣ y*R-x*s := dvd_sub (dvd_mul_of_dvd_left hy _)
      (dvd_mul_of_dvd_right (show 3 ∣ s from ⟨2*b, by dsimp [s]; ring⟩) _)
    obtain ⟨l, hl⟩ := hd3
    have hk3 : 3 ∣ k := by
      refine ⟨l - 2*((p : ℤ)*k), ?_⟩
      have he : q * k = 6*((p : ℤ)*k)+k := by rw [hq]; ring
      omega
    have hbound : 3*(y*R-x*s)^2 ≤ 4*q^2 := by
      have hi : (2*x*R-x*s-y*R+2*y*s)^2 + 3*(y*R-x*s)^2 = 4*q^2 := by
        linear_combination 4*(R^2 - R*s + s^2)*h + 4*q*hR
      nlinarith only [hi, sq_nonneg (2*x*R-x*s-y*R+2*y*s)]
    have hk0 : k = 0 := by
      by_contra hn
      obtain ⟨j,hj⟩ := hk3
      have hj0 : j ≠ 0 := by omega
      have hj' : j ≤ -1 ∨ 1 ≤ j := by omega
      have hlarge : q ≤ q*j ∨ q*j ≤ -q := by
        rcases hj' with hneg | hpos
        · right
          simpa using (mul_le_mul_of_nonneg_left hneg hqpos.le)
        · left
          simpa using (mul_le_mul_of_nonneg_left hpos hqpos.le)
      have he : y*R-x*s = 3*(q*j) := by rw [hk,hj]; ring
      rcases hlarge with hlarge | hlarge
      · have h₁ : 0 ≤ (q*j-q)*(q*j+q) := mul_nonneg (by omega) (by omega)
        have h₂ := sq_pos_of_pos hqpos
        rw [he] at hbound
        nlinarith only [hbound, h₁, h₂]
      · have h₁ : 0 ≤ (-q-q*j)*(q-q*j) := mul_nonneg (by omega) (by omega)
        have h₂ := sq_pos_of_pos hqpos
        rw [he] at hbound
        nlinarith only [hbound, h₁, h₂]
    simp [hk,hk0]
  have hdiv : q ∣ (y*r-x*s)*(y*r+x*s-y*s) := ⟨_,hprod⟩
  have hpar (R : ℤ) (ho : R % 2 = 1) (he : y*R-x*s = 0) : 2 ∣ y := by
    have he' := congrArg (· % 2) (show y*R = x*s by omega)
    rw [Int.dvd_iff_emod_eq_zero]
    simpa [Int.mul_emod, ho, Int.emod_eq_zero_of_dvd hs] using he'
  rcases hprime.dvd_mul.mp hdiv with hd | hd
  · exact hpar r hodd (hzero r hr hd)
  · apply hpar (s-r) (by have := Int.emod_eq_zero_of_dvd hs; omega)
    apply hzero (s-r) (by linear_combination hr)
    have he : y*(s-r)-x*s = -(y*r+x*s-y*s) := by ring
    rw [he]
    exact dvd_neg.mpr hd

-- A noncube survives in the quotient of the unit group by its cubes.
private lemma separatingCharacter {F : Type*} [Field F] [Finite F] {c : F}
    (hc : c ≠ 0) (hn : ¬ ∃ u : F, u^3 = c) :
    ∃ χ : MulChar F ℂ, χ^3 = 1 ∧ χ c ≠ 1 := by
  let H : Subgroup Fˣ := (powMonoidHom 3).range
  let π := QuotientGroup.mk' H
  let u := Units.mk0 c hc
  have hu : π u ≠ 1 := by
    intro h
    have hm : u ∈ H := (QuotientGroup.eq_one_iff u).mp h
    obtain ⟨v,hv⟩ := hm
    exact hn ⟨↑v, congrArg Units.val hv⟩
  have hpow (a : Fˣ ⧸ H) : a ^ 3 = 1 := by
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective H a
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨v,rfl⟩
  obtain ⟨ψ,hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Fˣ ⧸ H) ℂ hu
  let φ : Fˣ →* ℂˣ := ψ.comp π
  let χ : MulChar F ℂ := MulChar.ofUnitHom φ
  have hval (v : Fˣ) : χ (v : F) = ψ (π v) := by
    rw [← MulChar.coe_equivToUnitHom]
    rw [show χ = MulChar.equivToUnitHom.symm φ from rfl, Equiv.apply_symm_apply]
    rfl
  refine ⟨χ, MulChar.ext (fun v ↦ ?_), ?_⟩
  · rw [MulChar.pow_apply_coe,hval,← Units.val_pow_eq_pow_val,← map_pow,hpow,map_one]
    simpa only [Units.val_one] using (MulChar.one_apply_coe (R' := ℂ) v).symm
  · exact fun he ↦ hψ (Units.ext ((hval u).symm.trans he))

private lemma rootQuadratic {w : ℂ} (hw : IsPrimitiveRoot w 3) : w^2 + w + 1 = 0 := by
  simpa [Polynomial.cyclotomic_three, Polynomial.IsRoot] using hw.isRoot_cyclotomic (by omega)

private lemma rootConj {w : ℂ} (hw : IsPrimitiveRoot w 3) : (starRingEnd ℂ) w = w^2 := by
  have hm := Complex.mul_conj w
  rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hw.pow_eq_one (by omega)] at hm
  have hw0 : w ≠ 0 := by
    intro hh
    simpa [hh] using hw.pow_eq_one
  apply mul_left_cancel₀ hw0
  calc
    w * (starRingEnd ℂ) w = 1 := by simpa using hm
    _ = w * w^2 := by rw [← pow_succ', hw.pow_eq_one]

private lemma coord_inj {w : ℂ} (hw : IsPrimitiveRoot w 3) {x y u v : ℤ}
    (h : (x : ℂ) + (y : ℂ)*w = (u : ℂ) + (v : ℂ)*w) : y = v := by
  have hi : w.im ≠ 0 := by
    intro hh
    have hc : (starRingEnd ℂ) w = w := by
      apply Complex.ext <;> simp [hh]
    have he : w^2 = w := (rootConj hw).symm.trans hc
    have h0 : w ≠ 0 := by
      intro hz
      simpa [hz] using hw.pow_eq_one
    apply hw.ne_one (by omega)
    apply mul_left_cancel₀ h0
    simpa [pow_two] using he
  have hc := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    zero_mul, add_zero, zero_add] at hc
  exact_mod_cast mul_right_cancel₀ hi hc

private lemma adjoinCoords {w z : ℂ} (hw : IsPrimitiveRoot w 3)
    (hz : z ∈ Algebra.adjoin ℤ ({w} : Set ℂ)) :
    ∃ u v : ℤ, z = (u : ℂ) + (v : ℂ)*w := by
  induction hz using Algebra.adjoin_induction with
  | mem a ha =>
    obtain rfl : a = w := ha
    exact ⟨0,1,by simp⟩
  | algebraMap a => exact ⟨a,0,by simp⟩
  | add a b ha hb h1 h2 =>
    obtain ⟨x,y,rfl⟩ := h1
    obtain ⟨u,v,rfl⟩ := h2
    refine ⟨x+u,y+v,?_⟩
    push_cast
    ring
  | mul a b ha hb h1 h2 =>
    obtain ⟨x,y,rfl⟩ := h1
    obtain ⟨u,v,rfl⟩ := h2
    refine ⟨x*u-y*v,x*v+y*u-y*v,?_⟩
    push_cast
    linear_combination (y : ℂ)*(v : ℂ) * rootQuadratic hw

private lemma jacobiNorm {F : Type*} [Field F] [Fintype F] (hchar : ringChar ℂ ≠ ringChar F)
    {χ : MulChar F ℂ} (hχ : χ^3 = 1) (hne : χ ≠ 1)
    {w : ℂ} (hw : IsPrimitiveRoot w 3) {x y : ℤ}
    (hxy : jacobiSum χ χ = (x : ℂ)+(y : ℂ)*w) :
    x^2-x*y+y^2 = (Fintype.card F : ℤ) := by
  have hsq : χ * χ ≠ 1 := by
    intro he
    apply hne
    calc
      χ = (χ * χ) * χ := by rw [he, one_mul]
      _ = χ^3 := by rw [pow_succ, pow_two]
      _ = 1 := hχ
  have hconj (a : F) : χ⁻¹ a = (starRingEnd ℂ) (χ a) := by
    by_cases ha : a = 0
    · rw [ha, (χ⁻¹).map_zero, χ.map_zero, map_zero]
    obtain ⟨k,_,hk⟩ := MulChar.exists_apply_eq_pow hχ hw ha
    rw [MulChar.inv_apply']
    apply mul_left_cancel₀ (a := χ a) (by
      rw [hk]
      exact pow_ne_zero _ (by intro hh; simpa [hh] using hw.pow_eq_one))
    calc
      χ a * χ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
      _ = χ a * (starRingEnd ℂ) (χ a) := by
        rw [hk, map_pow, rootConj hw, ← pow_mul, ← pow_add]
        rw [show k + 2*k = 3*k by omega, pow_mul, hw.pow_eq_one, one_pow]
  have hc : jacobiSum χ⁻¹ χ⁻¹ = (starRingEnd ℂ) (jacobiSum χ χ) := by
    simp only [jacobiSum, hconj, map_sum, map_mul]
  have hj := jacobiSum_mul_jacobiSum_inv hchar hne hne hsq
  rw [hc, hxy, map_add, map_mul, map_intCast, map_intCast, rootConj hw] at hj
  have he : ((x^2-x*y+y^2 : ℤ) : ℂ) = (Fintype.card F : ℂ) := by
    push_cast
    linear_combination hj - (x : ℂ)*(y : ℂ)*rootQuadratic hw -
      (y : ℂ)^2*(hw.pow_eq_one)
  exact_mod_cast he

private lemma jacobiThird {F : Type*} [Field F] [Fintype F] (hcard : 3 ∣ Fintype.card F - 1)
    {χ : MulChar F ℂ} (hχ : χ^3 = 1) {w : ℂ} (hw : IsPrimitiveRoot w 3) {x y : ℤ}
    (hxy : jacobiSum χ χ = (x : ℂ)+(y : ℂ)*w) : 3 ∣ y := by
  obtain ⟨z,hz,hJ⟩ := exists_jacobiSum_eq_neg_one_add (by omega) hχ hχ hcard hw
  obtain ⟨u,v,rfl⟩ := adjoinCoords hw hz
  have hscale : (w-1)^2 = -3*w := by linear_combination rootQuadratic hw
  have he : jacobiSum χ χ = ((-1+3*v : ℤ) : ℂ) + ((3*(v-u) : ℤ) : ℂ)*w := by
    rw [hJ,hscale]
    push_cast
    linear_combination (-3*(v : ℂ))*rootQuadratic hw
  exact ⟨v-u, coord_inj hw (hxy.symm.trans he)⟩

-- In characteristic two the involution cancels all terms except the one at one half.
private lemma jacobiParity {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) {χ : MulChar F ℂ} (hχ : χ^3 = 1) (hne : χ 2 ≠ 1)
    {w : ℂ} (hw : IsPrimitiveRoot w 3) :
    ∃ x y : ℤ, jacobiSum χ χ = (x : ℂ)+(y : ℂ)*w ∧ ¬ 2 ∣ y := by
  classical
  have hw0 : w ≠ 0 := by
    intro hz
    simpa [hz] using hw.pow_eq_one
  have hw1 : w ≠ 1 := hw.ne_one (by omega)
  have hww : w^2 ≠ w := by
    intro h
    apply hw1
    apply mul_left_cancel₀ hw0
    simpa [pow_two] using h
  have hw21 : w^2 ≠ 1 := fun h ↦ by
    have := (hw.pow_eq_one_iff_dvd 2).mp h
    omega
  let X (t : ℂ) : ℤ := if t = 0 ∨ t = w then 0 else if t = 1 then 1 else -1
  let Y (t : ℂ) : ℤ := if t = 0 ∨ t = 1 then 0 else if t = w then 1 else -1
  have hcoord (a : F) : χ a = (X (χ a) : ℂ) + (Y (χ a) : ℂ)*w := by
    by_cases ha : a = 0
    · simp [ha,χ.map_zero,X,Y]
    obtain ⟨k,hk,he⟩ := MulChar.exists_apply_eq_pow hχ hw ha
    rw [he]
    interval_cases k
    · simp [X,Y,hw1.symm]
    · simp [X,Y,hw0,hw1]
    · simp [X,Y,pow_ne_zero 2 hw0,hw21,hww]
      linear_combination rootQuadratic hw
  let f (a : F) : ℂ := χ (a*(1-a))
  let c : F := (2 : F)⁻¹
  have hc : (2 : F)*c = 1 := mul_inv_cancel₀ h2
  have hc' : 1-c = c := by linear_combination -hc
  have hcχ : f c = χ 2 := by
    dsimp [f]
    rw [hc']
    have htwo : χ (2 : F)^3 = 1 := by
      rw [← MulChar.pow_apply' χ (by omega), hχ, MulChar.one_apply (isUnit_iff_ne_zero.mpr h2)]
    have hinv : χ (c*c) * χ (2 : F)^2 = 1 := by
      rw [pow_two, ← map_mul, ← map_mul, show c*c*(2*2) = (2*c)^2 by ring, hc, one_pow, map_one]
    apply mul_right_cancel₀ (b := χ (2 : F)^2) (by
      apply pow_ne_zero
      intro hz
      simp [hz] at htwo)
    rw [hinv, ← pow_succ', htwo]
  refine ⟨∑ a, X (f a), ∑ a, Y (f a), ?_, ?_⟩
  · simp only [jacobiSum, ← map_mul]
    change ∑ a, f a = _
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ hcoord _
  · let g (a : F) : ZMod 2 := (Y (f a) : ZMod 2)
    have heven : ∑ a ∈ (univ \ {c} : Finset F), g a = 0 := by
      apply Finset.sum_involution (fun a _ ↦ 1-a)
      · intro a ha
        have he : f (1-a) = f a := by dsimp [f]; congr 1; ring
        change g a + (Y (f (1-a)) : ZMod 2) = 0
        rw [he]
        change (Y (f a) : ZMod 2) + (Y (f a) : ZMod 2) = 0
        rw [← two_mul]
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
      · intro a ha _ he
        have hca : a = c := by
          apply mul_left_cancel₀ h2
          rw [hc]
          linear_combination -he
        simp [hca] at ha
      · intro a _
        exact sub_sub_cancel 1 a
      · intro a ha
        simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at ha ⊢
        intro he
        apply ha
        linear_combination hc' - he
    have hval : (Y (χ (2 : F)) : ZMod 2) ≠ 0 := by
      obtain ⟨k,hk,he⟩ := MulChar.exists_apply_eq_pow hχ hw h2
      rw [he] at hne ⊢
      interval_cases k
      · simp at hne
      · simp [Y, hw0, hw1]
      · simp [Y,pow_ne_zero 2 hw0,hw21,hww]
    intro hd
    have he : (↑(∑ a, Y (f a)) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
    simp only [Int.cast_sum] at he
    change ∑ a, g a = 0 at he
    rw [sum_eq_sum_sdiff_singleton_add (mem_univ c), heven, zero_add] at he
    exact hval (by simpa only [g,hcχ] using he)


end OMA.CubicCriterion

open OMA.CubicCriterion in
theorem OMA.solution : OMA.R_oeis_a176547_R1.H1 := by
  intro p a b hp hab
  let q := 6*p+1
  have : Fact q.Prime := ⟨hp⟩
  have : NeZero q := ⟨hp.ne_zero⟩
  change ∃ u : ZMod q, u^3 = 2
  by_contra hn
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hd
    have hh := hp.two_le
    dsimp [q] at hle
    omega
  obtain ⟨χ,hχ,hne⟩ := separatingCharacter h2 hn
  have hχne : χ ≠ 1 := by
    intro h
    apply hne
    rw [h,MulChar.one_apply (isUnit_iff_ne_zero.mpr h2)]
  have hw := Complex.isPrimitiveRoot_exp 3 (by omega)
  obtain ⟨x,y,hJ,hy⟩ := jacobiParity h2 hχ hne hw
  have hchar : ringChar ℂ ≠ ringChar (ZMod q) := by
    rw [ringChar.eq ℂ 0, ringChar.eq (ZMod q) q]
    exact hp.ne_zero.symm
  have hnorm := jacobiNorm hchar hχ hχne hw hJ
  rw [ZMod.card q] at hnorm
  have hcard : 3 ∣ Fintype.card (ZMod q) - 1 := by rw [ZMod.card q]; dsimp [q]; omega
  exact hy (normParity hp hab hnorm (jacobiThird hcard hχ hw hJ))
