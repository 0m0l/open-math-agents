import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R1_H2_R1
import Mathlib

/-!
The valuation of a fifth-power difference at five is determined by the
valuation of the gap and the valuation of its gcd with the starting point.
If the gap exponents have opposite parity, the smaller exponent lies on the
branch where the starting point contains the whole power of five in the gap.
The gap exponents differ by three modulo four, with the larger at most five
times the smaller minus one. Their prime-to-five parts agree modulo five.
-/

namespace OMA.R_Erdos324_erdos_324_variants_quintic_R1_H2_R1_H1_R1

private theorem five_prime : Nat.Prime 5 := by decide

private def fifthFactor (a b : ℕ) : ℕ :=
  5 * a^4 + 10 * a^3 * b + 10 * a^2 * b^2 + 5 * a * b^3 + b^4

-- The primitive polynomial factorization is used in the upstream square case.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230866
private theorem primitive_five (a b : ℕ) (hab : Nat.Coprime a b) :
    (fifthFactor a b).factorization 5 = (if 5 ∣ b then 1 else 0) ∧
      ((ordCompl[5] (fifthFactor a b) : ℕ) : ZMod 5) = 1 := by
  letI : Fact (Nat.Prime 5) := ⟨five_prime⟩
  by_cases hb : 5 ∣ b
  · have ha : ¬ 5 ∣ a := by
      intro ha
      have h := Nat.dvd_gcd ha hb
      rw [hab.gcd_eq_one] at h
      exact five_prime.not_dvd_one h
    obtain ⟨c, hc⟩ := hb
    let w := a^4 + 10 * a^3 * c + 50 * a^2 * c^2 + 125 * a * c^3 + 125 * c^4
    have hfw : fifthFactor a b = 5 * w := by
      rw [hc]
      dsimp only [fifthFactor, w]
      ring
    have hunit : (w : ZMod 5) = 1 := by
      have ha0 : (a : ZMod 5) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a 5).mp ha
      have ha4 : (a : ZMod 5)^4 = 1 := ZMod.pow_card_sub_one_eq_one ha0
      have h10 : (10 : ZMod 5) = 0 := by decide
      have h50 : (50 : ZMod 5) = 0 := by decide
      have h125 : (125 : ZMod 5) = 0 := by decide
      dsimp only [w]
      push_cast
      simp [h10, h50, h125, ha4]
    have hw : ¬ 5 ∣ w := by
      intro hw
      exact one_ne_zero (hunit.symm.trans ((ZMod.natCast_eq_zero_iff w 5).mpr hw))
    have hw0 : w ≠ 0 := by
      intro hz
      exact hw (by rw [hz]; exact dvd_zero _)
    refine ⟨?_, ?_⟩
    · rw [if_pos (show 5 ∣ b from ⟨c, hc⟩), hfw,
        Nat.factorization_mul (by decide : (5 : ℕ) ≠ 0) hw0,
        Finsupp.add_apply, five_prime.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hw, add_zero]
    · have hcomp : ordCompl[5] (5 * w) = w := by
        simpa only [pow_one] using Nat.ordCompl_pow_mul_of_not_dvd 1 five_prime hw
      rw [hfw, hcomp, hunit]
  · have hb0 : (b : ZMod 5) ≠ 0 := mt (ZMod.natCast_eq_zero_iff b 5).mp hb
    have hb4 : (b : ZMod 5)^4 = 1 := ZMod.pow_card_sub_one_eq_one hb0
    have hunit : (fifthFactor a b : ZMod 5) = 1 := by
      have h5 : (5 : ZMod 5) = 0 := by decide
      have h10 : (10 : ZMod 5) = 0 := by decide
      dsimp only [fifthFactor]
      push_cast
      simp [h5, h10, hb4]
    have hf : ¬ 5 ∣ fifthFactor a b := by
      intro hf
      exact one_ne_zero (hunit.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hf))
    refine ⟨?_, ?_⟩
    · rw [if_neg hb, Nat.factorization_eq_zero_of_not_dvd hf]
    · rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd (fifthFactor a b) five_prime).mpr (Or.inr hf), hunit]

private theorem fifth_difference (x h : ℕ) (hh : 0 < h) :
    let a := h.factorization 5
    let r := (x.gcd h).factorization 5
    r ≤ a ∧
      ((x+h)^5-x^5).factorization 5 = (if r = a then 5*a else a+4*r+1) ∧
      ((ordCompl[5] ((x+h)^5-x^5) : ℕ) : ZMod 5) = ((ordCompl[5] h : ℕ) : ZMod 5) := by
  letI : Fact (Nat.Prime 5) := ⟨five_prime⟩
  let d := x.gcd h
  let a := x/d
  let b := h/d
  let f := fifthFactor a b
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hh
  have hxa : x = d*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x h)).symm
  have hhb : h = d*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x h)).symm
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hb0
    rw [hhb, hb0, mul_zero] at hh
    exact Nat.lt_irrefl 0 hh
  have hf : 0 < f := by dsimp only [f, fifthFactor]; positivity
  have hscaled : (x+h)^5-x^5 = d^5*(b*f) := by
    have hpoly : (x+h)^5 = x^5+d^5*(b*f) := by
      rw [hxa, hhb]
      dsimp only [f, fifthFactor]
      ring
    omega
  have hdiff : ((x+h)^5-x^5).factorization 5 =
      5*d.factorization 5+b.factorization 5+f.factorization 5 := by
    rw [hscaled, Nat.factorization_mul (pow_ne_zero _ hd.ne') (mul_ne_zero hb.ne' hf.ne'),
      Nat.factorization_pow, Nat.factorization_mul hb.ne' hf.ne']
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id, add_assoc]
  have hgap : h.factorization 5 = d.factorization 5+b.factorization 5 := by
    rw [hhb, Nat.factorization_mul hd.ne' hb.ne', Finsupp.add_apply]
  obtain ⟨hfp, hfu⟩ := primitive_five a b hab
  change f.factorization 5 = (if 5 ∣ b then 1 else 0) at hfp
  change ((ordCompl[5] f : ℕ) : ZMod 5) = 1 at hfu
  change d.factorization 5 ≤ h.factorization 5 ∧
    ((x+h)^5-x^5).factorization 5 =
      (if d.factorization 5 = h.factorization 5 then 5*h.factorization 5
       else h.factorization 5+4*d.factorization 5+1) ∧ _
  refine ⟨by omega, ?_, ?_⟩
  · by_cases hb5 : 5 ∣ b
    · rw [if_pos hb5] at hfp
      have hbv := five_prime.factorization_pos_of_dvd hb.ne' hb5
      rw [if_neg (show d.factorization 5 ≠ h.factorization 5 by omega)]
      omega
    · rw [if_neg hb5] at hfp
      have hbv := Nat.factorization_eq_zero_of_not_dvd hb5
      rw [if_pos (show d.factorization 5 = h.factorization 5 by omega)]
      omega
  · have hdpow : ordCompl[5] (d^5) = (ordCompl[5] d)^5 := by
      rw [show d^5 = d*d*d*d*d by ring]
      simp only [Nat.ordCompl_mul]
      ring
    have hdc : ((ordCompl[5] d : ℕ) : ZMod 5)^5 = ((ordCompl[5] d : ℕ) : ZMod 5) := ZMod.pow_card _
    calc
      _ = ((ordCompl[5] (d^5) : ℕ) : ZMod 5) * (((ordCompl[5] b : ℕ) : ZMod 5) * ((ordCompl[5] f : ℕ) : ZMod 5)) := by
        rw [hscaled, Nat.ordCompl_mul, Nat.ordCompl_mul b f 5, Nat.cast_mul, Nat.cast_mul]
      _ = ((ordCompl[5] d : ℕ) : ZMod 5) * ((ordCompl[5] b : ℕ) : ZMod 5) := by
        rw [hdpow, Nat.cast_pow, hdc, hfu, mul_one]
      _ = _ := by rw [hhb, Nat.ordCompl_mul, Nat.cast_mul]

/-- Local restrictions with the smaller gap exponent listed first. -/
private def orderedValuations (x h y k : ℕ) : Prop :=
  let a := h.factorization 5
  let b := k.factorization 5
  let r := (y.gcd k).factorization 5
  0 < a ∧ a < b ∧ (x.gcd h).factorization 5 = a ∧ r < a ∧ b + 4*r + 1 = 5*a

private theorem ordered_valuations (x h y k : ℕ) (hh : 0 < h) (hk : 0 < k)
    (heq : (x+h)^5-x^5 = (y+k)^5-y^5)
    (hord : h.factorization 5 < k.factorization 5)
    (hodd : Odd (h.factorization 5 + k.factorization 5)) :
    orderedValuations x h y k := by
  obtain ⟨hxle, hxv, _⟩ := fifth_difference x h hh
  obtain ⟨hyle, hyv, _⟩ := fifth_difference y k hk
  rw [heq] at hxv
  rw [Nat.odd_iff] at hodd
  change 0 < h.factorization 5 ∧ h.factorization 5 < k.factorization 5 ∧
    (x.gcd h).factorization 5 = h.factorization 5 ∧
    (y.gcd k).factorization 5 < h.factorization 5 ∧
    k.factorization 5 + 4*(y.gcd k).factorization 5 + 1 = 5*h.factorization 5
  have hyne : (y.gcd k).factorization 5 ≠ k.factorization 5 := by
    intro hy
    rw [if_pos hy] at hyv
    by_cases hx : (x.gcd h).factorization 5 = h.factorization 5
    · rw [if_pos hx] at hxv
      omega
    · rw [if_neg hx] at hxv
      omega
  have hxeq : (x.gcd h).factorization 5 = h.factorization 5 := by
    by_contra hxne
    rw [if_neg hxne] at hxv
    rw [if_neg hyne] at hyv
    omega
  rw [if_pos hxeq] at hxv
  rw [if_neg hyne] at hyv
  exact ⟨by omega, hord, hxeq, by omega, by omega⟩

/-- The gap of the first difference has the smaller five-adic exponent. -/
def H1 : Prop :=
  ∀ h k U V : ℤ, 0 < k → k < h → (h : ZMod 5) = k → (¬ ∃ m : ℤ, m^2 = h*k) →
    (∀ p : ℕ, p.Prime → p ≠ 5 → ¬ 5 ∣ p-1 →
      h.toNat.factorization p % 4 = k.toNat.factorization p % 4) →
    Odd (h.toNat.factorization 5+k.toNat.factorization 5) →
    ((ordCompl[5] h.toNat : ℕ) : ZMod 5) = ((ordCompl[5] k.toNat : ℕ) : ZMod 5) →
    (∃ x y : ℤ, 0 ≤ x ∧ x+h < y ∧ U = (x+h)^2+x^2 ∧ V = (y+k)^2+y^2 ∧
      orderedValuations x.toNat h.toNat y.toNat k.toNat) →
    5*h*U^2-5*k*V^2 ≠ h^5-k^5

/-- The gap of the second difference has the smaller five-adic exponent. -/
def H2 : Prop :=
  ∀ h k U V : ℤ, 0 < k → k < h → (h : ZMod 5) = k → (¬ ∃ m : ℤ, m^2 = h*k) →
    (∀ p : ℕ, p.Prime → p ≠ 5 → ¬ 5 ∣ p-1 →
      h.toNat.factorization p % 4 = k.toNat.factorization p % 4) →
    Odd (h.toNat.factorization 5+k.toNat.factorization 5) →
    ((ordCompl[5] h.toNat : ℕ) : ZMod 5) = ((ordCompl[5] k.toNat : ℕ) : ZMod 5) →
    (∃ x y : ℤ, 0 ≤ x ∧ x+h < y ∧ U = (x+h)^2+x^2 ∧ V = (y+k)^2+y^2 ∧
      orderedValuations y.toNat k.toNat x.toNat h.toNat) →
    5*h*U^2-5*k*V^2 ≠ h^5-k^5

theorem main : H1 → H2 → OMA.R_Erdos324_erdos_324_variants_quintic_R1_H2_R1.H1 := by
  intro h1 h2 h k U V hk hkh hmod hn hshape hv hodd he
  obtain ⟨x,y,hx,hxy,hU,hV⟩ := hshape
  have hC := he
  rw [hU, hV] at hC
  have hfour : 4*((x+h)^5-x^5) = 4*((y+k)^5-y^5) := by linear_combination hC
  have hEq := mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) hfour
  let hn' := h.toNat
  let kn' := k.toNat
  let xn := x.toNat
  let yn := y.toNat
  have ht : (hn' : ℤ) = h := Int.toNat_of_nonneg (by omega)
  have kt : (kn' : ℤ) = k := Int.toNat_of_nonneg hk.le
  have xt : (xn : ℤ) = x := Int.toNat_of_nonneg hx
  have yt : (yn : ℤ) = y := Int.toNat_of_nonneg (by omega)
  have hnp : 0 < hn' := by exact_mod_cast (show (0 : ℤ) < hn' by omega)
  have knp : 0 < kn' := by exact_mod_cast (show (0 : ℤ) < kn' by omega)
  have heqN : (xn+hn')^5+yn^5 = (yn+kn')^5+xn^5 := by
    exact_mod_cast (show ((xn : ℤ)+(hn' : ℤ))^5+(yn : ℤ)^5 =
      ((yn : ℤ)+(kn' : ℤ))^5+(xn : ℤ)^5 by
        rw [xt, yt, ht, kt]
        omega)
  have hdiff : (xn+hn')^5-xn^5 = (yn+kn')^5-yn^5 := by omega
  have hunit : ((ordCompl[5] hn' : ℕ) : ZMod 5) = ((ordCompl[5] kn' : ℕ) : ZMod 5) := by
    obtain ⟨_, _, hxu⟩ := fifth_difference xn hn' hnp
    obtain ⟨_, _, hyu⟩ := fifth_difference yn kn' knp
    rw [hdiff] at hxu
    exact hxu.symm.trans hyu
  change Odd (hn'.factorization 5 + kn'.factorization 5) at hodd
  have hne : hn'.factorization 5 ≠ kn'.factorization 5 := by
    intro h
    rw [h, Nat.odd_iff] at hodd
    omega
  rcases lt_or_gt_of_ne hne with hord | hord
  · have hp := ordered_valuations xn hn' yn kn' hnp knp hdiff hord hodd
    exact h1 h k U V hk hkh hmod hn hv hodd hunit ⟨x,y,hx,hxy,hU,hV,hp⟩ he
  · have hp := ordered_valuations yn kn' xn hn' knp hnp hdiff.symm hord
      (by simpa only [add_comm] using hodd)
    exact h2 h k U V hk hkh hmod hn hv hodd hunit ⟨x,y,hx,hxy,hU,hV,hp⟩ he

end OMA.R_Erdos324_erdos_324_variants_quintic_R1_H2_R1_H1_R1
