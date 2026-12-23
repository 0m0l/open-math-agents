import OMAReductions.R_Transcendental_exp_exp_transcendental_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Root exclusion for exp(exp(1))

The two fractions bounding the value are Farey neighbors. They rule out every
rational representation with positive denominator below 4455977. Replacing the
variable by their fractional linear interpolation maps the positive ray onto this
interval. A real root there therefore forces both signs among the integer
coefficients after clearing denominators. The remaining steps concern rational
representations above the cutoff and higher-degree polynomials passing the sign test.
-/

namespace OMA.R_Transcendental_exp_exp_transcendental_R1_H2_R1
open Polynomial
open scoped BigOperators

set_option maxHeartbeats 1000000 in
private theorem exp_one_bounds :
    2.7182818284590452353 < Real.exp 1 ∧ Real.exp 1 < 2.7182818284590452354 := by
  obtain ⟨hUpper, hLower⟩ := abs_sub_le_iff.mp Real.exp_one_near_20
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
private theorem exp_lower_endpoint :
    (1.973030049165384 : ℝ) < Real.exp (2.7182818284590452353 / 4) := by
  have h := Real.sum_le_exp_of_nonneg
    (x := 2.7182818284590452353 / 4) (by norm_num) 16
  have hsum : (1.973030049165384 : ℝ) <
      ∑ m ∈ Finset.range 16, (2.7182818284590452353 / 4 : ℝ) ^ m / m.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hsum.trans_le h

set_option maxHeartbeats 1000000 in
private theorem exp_upper_endpoint :
    Real.exp (2.7182818284590452354 / 4) < (1.973030049165386 : ℝ) := by
  have h := Real.exp_bound'
    (x := 2.7182818284590452354 / 4) (by norm_num) (by norm_num) (n := 16) (by decide)
  refine h.trans_lt ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1000000 in
theorem dec03_exp_exp_interval_fine :
    (15.15426224147922 : ℝ) < Real.exp (Real.exp 1) ∧
      Real.exp (Real.exp 1) < (15.15426224147931 : ℝ) := by
  have hLower : (1.973030049165384 : ℝ) < Real.exp (Real.exp 1 / 4) := by
    refine exp_lower_endpoint.trans (Real.exp_lt_exp.mpr ?_)
    linarith only [exp_one_bounds.1]
  have hUpper : Real.exp (Real.exp 1 / 4) < (1.973030049165386 : ℝ) := by
    refine (Real.exp_lt_exp.mpr ?_).trans exp_upper_endpoint
    linarith only [exp_one_bounds.2]
  have hPower : Real.exp (Real.exp 1) = Real.exp (Real.exp 1 / 4) ^ 4 := by
    simpa only [Nat.cast_ofNat, show (4 : ℝ) * (Real.exp 1 / 4) = Real.exp 1 by ring]
      using Real.exp_nat_mul (Real.exp 1 / 4) 4
  rw [hPower]
  constructor
  · calc
      (15.15426224147922 : ℝ) < 1.973030049165384 ^ 4 := by norm_num
      _ < Real.exp (Real.exp 1 / 4) ^ 4 := by gcongr
  · calc
      Real.exp (Real.exp 1 / 4) ^ 4 < (1.973030049165386 : ℝ) ^ 4 := by gcongr
      _ < 15.15426224147931 := by norm_num

set_option maxHeartbeats 1000000 in
theorem dec03_exp_exp_farey :
    (60528639 : ℝ) < 3994166 * Real.exp (Real.exp 1) ∧
      461811 * Real.exp (Real.exp 1) < (6998405 : ℝ) := by
  constructor
  · calc
      (60528639 : ℝ) < 3994166 * 15.15426224147922 := by norm_num
      _ < 3994166 * Real.exp (Real.exp 1) :=
        mul_lt_mul_of_pos_left dec03_exp_exp_interval_fine.1 (by norm_num)
  · calc
      461811 * Real.exp (Real.exp 1) < 461811 * 15.15426224147931 :=
        mul_lt_mul_of_pos_left dec03_exp_exp_interval_fine.2 (by norm_num)
      _ < (6998405 : ℝ) := by norm_num


theorem eval_transform (p : Polynomial ℤ) (a b c d : ℤ) (t : ℝ)
    (hv : (b : ℝ) + d*t ≠ 0) :
    aeval t (∑ i ∈ Finset.range (p.natDegree + 1),
    C (p.coeff i) * (C a + C c * X)^i * (C b + C d * X)^(p.natDegree-i)) =
      ((b : ℝ) + d*t)^p.natDegree * aeval (((a : ℝ)+c*t)/(b+d*t)) p := by
  rw [aeval_eq_sum_range (p := p), Finset.mul_sum]
  simp only [map_sum, map_mul, map_add, map_pow, aeval_X, eq_intCast, map_intCast, zsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hdg : p.natDegree = p.natDegree - i + i := by omega
  let u : ℝ := a+c*t
  let v : ℝ := b+d*t
  change (p.coeff i : ℝ) * u^i * v^(p.natDegree-i) =
    v^p.natDegree * ((p.coeff i : ℝ) * (u/v)^i)
  have hc : (u/v)^i * v^i = u^i := by rw [← mul_pow, div_mul_cancel₀ _ hv]
  conv_rhs => lhs; rw [hdg, pow_add]
  linear_combination -(p.coeff i : ℝ) * v^(p.natDegree-i) * hc

theorem positive_at_positive (p : Polynomial ℤ) (h : ∀ i, 0 ≤ p.coeff i)
    (hn : p ≠ 0) {t : ℝ} (ht : 0 < t) : 0 < aeval t p := by
  rw [aeval_eq_sum_range]
  simp only [zsmul_eq_mul]
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (by exact_mod_cast h i) (pow_nonneg ht.le i)
  · refine ⟨p.natDegree, Finset.mem_range.mpr (by omega), ?_⟩
    have hlead : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
    exact mul_pos (by exact_mod_cast lt_of_le_of_ne (h _) (Ne.symm hlead)) (pow_pos ht _)

theorem exclude (p T : Polynomial ℤ) (a b c d : ℤ) (x : ℝ)
    (hb : 0 < b) (hd : 0 < d)
    (hl : (a : ℝ) < b*x) (hu : (d : ℝ)*x < c)
    (hT : T = ∑ i ∈ Finset.range (p.natDegree + 1),
    C (p.coeff i) * (C a + C c * X)^i * (C b + C d * X)^(p.natDegree-i))
    (hone : (∀ i, 0 ≤ T.coeff i) ∨
      (∀ i, T.coeff i ≤ 0))
    (hn : T ≠ 0) : aeval x p ≠ 0 := by
  let t : ℝ := (b*x-a)/(c-d*x)
  have ht : 0 < t := div_pos (sub_pos.mpr hl) (sub_pos.mpr hu)
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hv : 0 < (b : ℝ)+d*t := by positivity
  have hx : ((a : ℝ)+c*t)/(b+d*t)=x := by
    apply (div_eq_iff hv.ne').mpr
    have htdef : t*((c : ℝ)-d*x)=b*x-a := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
    linear_combination htdef
  intro hroot
  have hz := eval_transform p a b c d t hv.ne'
  rw [← hT, hx, hroot, mul_zero] at hz
  rcases hone with h | h
  · exact (positive_at_positive _ h hn ht).ne' hz
  · have hpos := positive_at_positive (-T)
      (fun i => by simpa using h i) (neg_ne_zero.mpr hn) ht
    simp [hz] at hpos

/-- For neighboring fractions a/b and c/d, the mediant has the smallest possible
positive denominator in their open interval. No coprimality of m and q is assumed. -/
theorem min_denominator (a b c d m q : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hdet : b*c-a*d = 1) (hl : a*q < b*m) (hu : d*m < c*q) : b+d ≤ q := by
  have h₁ : 1 ≤ b*m-a*q := by omega
  have h₂ : 1 ≤ c*q-d*m := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ hd.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hb.le
  have heq : d*(b*m-a*q)+b*(c*q-d*m)=q := by linear_combination q*hdet
  nlinarith only [h₃,h₄,heq]


theorem denominator_floor (m q : ℤ) (hq : 0 < q)
    (he : (q : ℝ) * Real.exp (Real.exp 1) = m) : 4455977 ≤ q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h₁ := mul_lt_mul_of_pos_right dec03_exp_exp_farey.1 hq'
  have h₂ := mul_lt_mul_of_pos_right dec03_exp_exp_farey.2 hq'
  have ha : (60528639 : ℝ) * q < 3994166 * m := by nlinarith only [h₁,he]
  have hb : (461811 : ℝ) * m < 6998405 * q := by nlinarith only [h₂,he]
  exact min_denominator 60528639 3994166 6998405 461811 m q (by decide) (by decide)
    (by decide) (by exact_mod_cast ha) (by exact_mod_cast hb)

theorem transformed_ne_zero (p T : Polynomial ℤ) (hp : p.eval 15 ≠ 0)
    (hT : T = ∑ i ∈ Finset.range (p.natDegree + 1),
    C (p.coeff i) * (C 60528639 + C 6998405 * X)^i * (C 3994166 + C 461811 * X)^(p.natDegree-i)) : T ≠ 0 := by
  intro hz
  let t : ℝ := (3994166*15-60528639)/(6998405-461811*15)
  have hv : (3994166 : ℝ)+461811*t ≠ 0 := by norm_num [t]
  have h := eval_transform p 60528639 3994166 6998405 461811 t (by norm_num [t])
  change aeval t (∑ i ∈ Finset.range (p.natDegree + 1),
    C (p.coeff i) * (C 60528639 + C 6998405 * X)^i * (C 3994166 + C 461811 * X)^(p.natDegree-i)) =
    ((3994166 : ℝ)+461811*t)^p.natDegree *
      aeval (((60528639 : ℝ)+6998405*t)/(3994166+461811*t)) p at h
  rw [← hT, hz, map_zero] at h
  have h15 : ((60528639 : ℝ)+6998405*t)/(3994166+461811*t)=15 := by norm_num [t]
  rw [h15] at h
  have hev : aeval (15 : ℝ) p = (p.eval 15 : ℤ) := by
    exact aeval_algebraMap_apply_eq_algebraMap_eval (R := ℤ) (A := ℝ) 15 p
  rw [hev] at h
  exact hp (by exact_mod_cast (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hv))

def H1 : Prop :=
  ∀ m q : ℤ, 4455977 ≤ q → (q : ℝ) * Real.exp (Real.exp 1) ≠ m

def H2 : Prop :=
  ∀ p : Polynomial ℤ, Irreducible p → 2 ≤ p.natDegree → 0 < p.leadingCoeff →
    (∀ m : ℤ, p.eval m ≠ 0) →
    let T : Polynomial ℤ := ∑ i ∈ Finset.range (p.natDegree + 1),
    C (p.coeff i) * (C 60528639 + C 6998405 * X)^i * (C 3994166 + C 461811 * X)^(p.natDegree-i)
    (∃ i, T.coeff i < 0) → (∃ j, 0 < T.coeff j) →
    aeval (Real.exp (Real.exp 1)) p ≠ 0

theorem main : H1 → H2 → OMA.R_Transcendental_exp_exp_transcendental_R1.H2 := by
  intro hlin hnon p hir hdeg hlead hnz
  let x := Real.exp (Real.exp 1)
  change aeval x p ≠ 0
  by_cases hd : p.natDegree = 1
  · intro hr
    have hl : 0 < p.coeff 1 := by simpa [Polynomial.leadingCoeff, hd] using hlead
    rw [aeval_eq_sum_range' (n := 2) (by omega) x] at hr
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      zsmul_eq_mul, mul_one] at hr
    have he : (p.coeff 1 : ℝ)*x = (-(p.coeff 0) : ℤ) := by push_cast; linarith
    exact hlin (-(p.coeff 0)) (p.coeff 1) (denominator_floor _ _ hl he) he
  · let T : Polynomial ℤ := ∑ i ∈ Finset.range (p.natDegree + 1),
    C (p.coeff i) * (C 60528639 + C 6998405 * X)^i * (C 3994166 + C 461811 * X)^(p.natDegree-i)
    have ht := transformed_ne_zero p T (hnz 15) rfl
    by_cases hm : ∃ i, T.coeff i < 0
    · by_cases hp : ∃ i, 0 < T.coeff i
      · exact hnon p hir (by omega) hlead hnz hm hp
      · push Not at hp
        exact exclude p T 60528639 3994166 6998405 461811 x (by decide) (by decide)
          dec03_exp_exp_farey.1 dec03_exp_exp_farey.2 rfl (Or.inr hp) ht
    · push Not at hm
      exact exclude p T 60528639 3994166 6998405 461811 x (by decide) (by decide)
        dec03_exp_exp_farey.1 dec03_exp_exp_farey.2 rfl (Or.inl hm) ht

end OMA.R_Transcendental_exp_exp_transcendental_R1_H2_R1
