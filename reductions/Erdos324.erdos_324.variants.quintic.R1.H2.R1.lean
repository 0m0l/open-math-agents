import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R1
import Mathlib

/-!
When `p ≠ 5` and `5 ∤ p-1`, the exponent of `p` in a fifth-power
difference with gap `h` equals the exponent in `h` modulo four.
Thus a collision makes the two gap exponents congruent modulo four,
without any square assumption. If the gap product is nonsquare, an odd
prime exponent must occur at `5` or at a prime equal to `1` modulo `5`.
The local valuation argument was recorded by @ehsanmok and used in the
square-product reduction: https://github.com/lefttosolve2/open-math-agents/pull/230866
-/

namespace OMA.R_Erdos324_erdos_324_variants_quintic_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230866
private theorem fifth_power_injective (p : ℕ) [Fact p.Prime]
    (hc : Nat.Coprime 5 (p - 1)) : Function.Injective (fun a : ZMod p => a ^ 5) := by
  intro a b hab
  change a ^ 5 = b ^ 5 at hab
  by_cases hb : b = 0
  · subst b
    by_contra ha
    exact pow_ne_zero 5 ha (by simpa using hab)
  have hr : (a / b) ^ 5 = 1 := by
    rw [div_pow, hab, div_self (pow_ne_zero 5 hb)]
  have hr0 : a / b ≠ 0 := by
    intro hz
    rw [hz] at hr
    norm_num at hr
  have hd5 : orderOf (a / b) ∣ 5 := orderOf_dvd_of_pow_eq_one hr
  have hdp : orderOf (a / b) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hr0
  have hone : orderOf (a / b) = 1 := Nat.eq_one_of_dvd_coprimes hc hd5 hdp
  exact (div_eq_one_iff_eq hb).mp (orderOf_eq_one_iff.mp hone)

private theorem primitive_factor_prime_to_p (p a b f : ℕ) (hp : p.Prime) (hp₅ : p ≠ 5)
    (hc : Nat.Coprime 5 (p-1)) (hab : Nat.Coprime a b)
    (hf : f = 5*a^4+10*a^3*b+10*a^2*b^2+5*a*b^3+b^4) : ¬ p ∣ f := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hd
  have hf0 : (f : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff f p).mpr hd
  by_cases hpb : p ∣ b
  · have hpa : ¬ p ∣ a := by
      intro ha
      have h := Nat.dvd_gcd ha hpb
      rw [hab.gcd_eq_one] at h
      exact hp.not_dvd_one h
    have hfive : (5 : ZMod p) ≠ 0 := by
      intro h
      have hd' : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd' with hp1 | hp5
      · exact hp.ne_one hp1
      · exact hp₅ hp5
    have hpa0 : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp hpa
    have hpb0 : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hpb
    have hcast : (f : ZMod p) = (5 : ZMod p)*(a : ZMod p)^4 := by
      rw [hf]
      push_cast
      simp [hpb0]
    exact (mul_ne_zero hfive (pow_ne_zero 4 hpa0)) (hcast.symm.trans hf0)
  · have heq : ((a : ZMod p)+(b : ZMod p))^5-(a : ZMod p)^5 = (b : ZMod p)*(f : ZMod p) := by
      rw [hf]
      push_cast
      ring
    rw [hf0, mul_zero, sub_eq_zero] at heq
    have hsum : (a : ZMod p)+(b : ZMod p) = (a : ZMod p) := fifth_power_injective p hc heq
    have hb0 : (b : ZMod p) = 0 := add_left_cancel (hsum.trans (add_zero _).symm)
    exact hpb ((ZMod.natCast_eq_zero_iff b p).mp hb0)

private theorem difference_valuation_mod_four (p x h : ℕ) (hp : p.Prime) (hp₅ : p ≠ 5)
    (hc : Nat.Coprime 5 (p-1)) (hh : 0 < h) :
    ((x+h)^5-x^5).factorization p % 4 = h.factorization p % 4 := by
  let d := x.gcd h
  let a := x/d
  let b := h/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hh
  have hxa : x = d*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x h)).symm
  have hhb : h = d*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x h)).symm
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hb0
    rw [hhb, hb0, mul_zero] at hh
    exact Nat.lt_irrefl 0 hh
  let f := 5*a^4+10*a^3*b+10*a^2*b^2+5*a*b^3+b^4
  have hf : 0 < f := by dsimp only [f]; positivity
  have hfp : f.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
    (primitive_factor_prime_to_p p a b f hp hp₅ hc hab rfl)
  have hscaled : (x+h)^5-x^5 = d^5*(b*f) := by
    have heq : (x+h)^5 = x^5+d^5*(b*f) := by
      rw [hxa, hhb]
      dsimp only [f]
      ring
    omega
  have hdiff : ((x+h)^5-x^5).factorization p = 5*d.factorization p+b.factorization p := by
    rw [hscaled, Nat.factorization_mul (pow_ne_zero _ hd.ne') (mul_ne_zero hb.ne' hf.ne'),
      Nat.factorization_pow, Nat.factorization_mul hb.ne' hf.ne']
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id, hfp, add_zero]
  have hgap : h.factorization p = d.factorization p+b.factorization p := by
    rw [hhb, Nat.factorization_mul hd.ne' hb.ne', Finsupp.add_apply]
  rw [hdiff, hgap]
  omega

private theorem compatible_exponents (h k x y : ℤ) (hh : 0 < h) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (heq : (x+h)^5-x^5 = (y+k)^5-y^5) :
    ∀ p : ℕ, p.Prime → p ≠ 5 → ¬ 5 ∣ p-1 →
      h.toNat.factorization p % 4 = k.toNat.factorization p % 4 := by
  intro p hp hp₅ hpcong
  have hcop : Nat.Coprime 5 (p-1) := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hpcong
  let hn := h.toNat
  let kn := k.toNat
  let xn := x.toNat
  let yn := y.toNat
  have ht : (hn : ℤ) = h := Int.toNat_of_nonneg hh.le
  have kt : (kn : ℤ) = k := Int.toNat_of_nonneg hk.le
  have xt : (xn : ℤ) = x := Int.toNat_of_nonneg hx
  have yt : (yn : ℤ) = y := Int.toNat_of_nonneg hy
  have hnp : 0 < hn := by exact_mod_cast (show (0 : ℤ) < hn by rw [ht]; exact hh)
  have knp : 0 < kn := by exact_mod_cast (show (0 : ℤ) < kn by rw [kt]; exact hk)
  have heqN : (xn+hn)^5+yn^5 = (yn+kn)^5+xn^5 := by
    exact_mod_cast (show ((xn : ℤ)+(hn : ℤ))^5+(yn : ℤ)^5 =
      ((yn : ℤ)+(kn : ℤ))^5+(xn : ℤ)^5 by
        rw [xt, yt, ht, kt]
        omega)
  have hdiff : (xn+hn)^5-xn^5 = (yn+kn)^5-yn^5 := by omega
  have hvx := difference_valuation_mod_four p xn hn hp hp₅ hcop hnp
  rw [hdiff] at hvx
  exact hvx.symm.trans (difference_valuation_mod_four p yn kn hp hp₅ hcop knp)

private theorem odd_exponent_at_split_prime {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (hn : ¬ ∃ m : ℤ, m^2 = h*k)
    (hv : ∀ p : ℕ, p.Prime → p ≠ 5 → ¬ 5 ∣ p-1 →
      h.toNat.factorization p % 4 = k.toNat.factorization p % 4)
    (h5 : ¬ Odd (h.toNat.factorization 5+k.toNat.factorization 5)) :
    ∃ p : ℕ, p.Prime ∧ 5 ∣ p-1 ∧ Odd (h.toNat.factorization p+k.toNat.factorization p) := by
  classical
  have ht : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh.le
  have kt : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
  have hhpos : 0 < h.toNat := by exact_mod_cast (show (0 : ℤ) < h.toNat by rw [ht]; exact hh)
  have hkpos : 0 < k.toNat := by exact_mod_cast (show (0 : ℤ) < k.toNat by rw [kt]; exact hk)
  by_contra hnone
  apply hn
  let n := h.toNat*k.toNat
  have hn0 : n ≠ 0 := mul_ne_zero hhpos.ne' hkpos.ne'
  have hpar (p : ℕ) (hp : p.Prime) : n.factorization p % 2 = 0 := by
    change (h.toNat*k.toNat).factorization p % 2 = 0
    rw [Nat.factorization_mul hhpos.ne' hkpos.ne', Finsupp.add_apply]
    by_cases hp₅ : p = 5
    · subst p
      rw [Nat.odd_iff] at h5
      omega
    by_cases hres : 5 ∣ p-1
    · have hnot : ¬ Odd (h.toNat.factorization p+k.toNat.factorization p) :=
        fun ho => hnone ⟨p,hp,hres,ho⟩
      rw [Nat.odd_iff] at hnot
      omega
    · have hm := hv p hp hp₅ hres
      omega
  let m := ∏ p ∈ n.primeFactors, p^(n.factorization p/2)
  have hm : m*m = n := by
    calc
      m*m = ∏ p ∈ n.primeFactors, p^(n.factorization p/2)*p^(n.factorization p/2) := by
        dsimp only [m]
        rw [Finset.prod_mul_distrib]
      _ = ∏ p ∈ n.primeFactors, p^(n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        have he := hpar p (Nat.prime_of_mem_primeFactors hp)
        rw [← pow_add, show n.factorization p/2 + n.factorization p/2 = n.factorization p by omega]
      _ = n := by
        rw [← Nat.prod_factorization_eq_prod_primeFactors]
        exact Nat.prod_factorization_pow_eq_self hn0
  have hm' : m*m = h.toNat*k.toNat := hm
  have hcast : (m : ℤ)*(m : ℤ) = (h.toNat : ℤ)*(k.toNat : ℤ) := by exact_mod_cast hm'
  rw [ht, kt] at hcast
  exact ⟨(m : ℤ), by simpa only [pow_two] using hcast⟩

/-- The gap product has an odd valuation at five. -/
def H1 : Prop :=
  ∀ h k U V : ℤ, 0 < k → k < h → (h : ZMod 5) = k → (¬ ∃ m : ℤ, m^2 = h*k) →
    (∃ x y : ℤ, 0 ≤ x ∧ x+h < y ∧ U = (x+h)^2+x^2 ∧ V = (y+k)^2+y^2) →
    (∀ p : ℕ, p.Prime → p ≠ 5 → ¬ 5 ∣ p-1 →
      h.toNat.factorization p % 4 = k.toNat.factorization p % 4) →
    Odd (h.toNat.factorization 5+k.toNat.factorization 5) →
    5*h*U^2-5*k*V^2 ≠ h^5-k^5

/-- An odd valuation occurs at a prime equal to one modulo five. -/
def H2 : Prop :=
  ∀ h k U V : ℤ, 0 < k → k < h → (h : ZMod 5) = k → (¬ ∃ m : ℤ, m^2 = h*k) →
    (∃ x y : ℤ, 0 ≤ x ∧ x+h < y ∧ U = (x+h)^2+x^2 ∧ V = (y+k)^2+y^2) →
    (∀ p : ℕ, p.Prime → p ≠ 5 → ¬ 5 ∣ p-1 →
      h.toNat.factorization p % 4 = k.toNat.factorization p % 4) →
    ¬ Odd (h.toNat.factorization 5+k.toNat.factorization 5) →
    (∃ p : ℕ, p.Prime ∧ 5 ∣ p-1 ∧ Odd (h.toNat.factorization p+k.toNat.factorization p)) →
    5*h*U^2-5*k*V^2 ≠ h^5-k^5

theorem main : H1 → H2 → OMA.R_Erdos324_erdos_324_variants_quintic_R1.H2 := by
  intro h1 h2 h k U V hk hkh hmod hn hshape he
  obtain ⟨x,y,hx,hxy,hU,hV⟩ := hshape
  have hC := he
  rw [hU, hV] at hC
  have hfour : 4*((x+h)^5-x^5) = 4*((y+k)^5-y^5) := by linear_combination hC
  have hEq := mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) hfour
  have hh : 0 < h := by omega
  have hv := compatible_exponents h k x y hh hk hx (by omega) hEq
  by_cases h5 : Odd (h.toNat.factorization 5+k.toNat.factorization 5)
  · exact h1 h k U V hk hkh hmod hn ⟨x,y,hx,hxy,hU,hV⟩ hv h5 he
  · have hprime := odd_exponent_at_split_prime hh hk hn hv h5
    exact h2 h k U V hk hkh hmod hn ⟨x,y,hx,hxy,hU,hV⟩ hv h5 hprime he

end OMA.R_Erdos324_erdos_324_variants_quintic_R1_H2_R1

