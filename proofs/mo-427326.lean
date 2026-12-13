import OMAStatements.S_mo_427326
import Mathlib

-- The following block is adapted from Mathlib, Analysis/Real/Pi/Irrational.lean
-- (Copyright (c) 2022 Bhavik Mehta, Apache 2.0 license), Cartwright's proof,
-- extended below to show that pi squared is irrational.
namespace OMA.P427326Pi
noncomputable section
open intervalIntegral MeasureTheory.MeasureSpace Set Polynomial Real
open scoped Nat
variable {n : ℕ} {θ : ℝ}
def I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

variable {n : ℕ} {θ : ℝ}

lemma I_zero : I 0 θ * θ = 2 * sin θ := by
  rw [mul_comm, I]
  simp [mul_integral_comp_mul_right, two_mul]

lemma recursion' (n : ℕ) :
    I (n + 1) θ * θ ^ 2 = - (2 * 2 * ((n + 1) * (0 ^ n * cos θ))) +
      2 * (n + 1) * (2 * n + 1) * I n θ - 4 * (n + 1) * n * I (n - 1) θ := by
  rw [I]
  let f (x : ℝ) : ℝ := 1 - x ^ 2
  let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
  let u₁' (x : ℝ) : ℝ := - (2 * (n + 1) * x * f x ^ n)
  let v₁ (x : ℝ) : ℝ := sin (x * θ)
  let v₁' (x : ℝ) : ℝ := cos (x * θ) * θ
  let u₂ (x : ℝ) : ℝ := x * (f x) ^ n
  let u₂' (x : ℝ) : ℝ := (f x) ^ n - 2 * n * x ^ 2 * (f x) ^ (n - 1)
  let v₂ (x : ℝ) : ℝ := cos (x * θ)
  let v₂' (x : ℝ) : ℝ := -sin (x * θ) * θ
  have hfd : Continuous f := by fun_prop
  have hu₁d : Continuous u₁' := by fun_prop
  have hv₁d : Continuous v₁' := by fun_prop
  have hu₂d : Continuous u₂' := by fun_prop
  have hv₂d : Continuous v₂' := by fun_prop
  have hu₁_eval_one : u₁ 1 = 0 := by simp only [u₁, f]; simp
  have hu₁_eval_neg_one : u₁ (-1) = 0 := by simp only [u₁, f]; simp
  have t : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * cos θ) := by simp [u₂, v₂, f, ← two_mul]
  have hf (x) : HasDerivAt f (- 2 * x) x := by
    convert! (hasDerivAt_pow 2 x).const_sub 1 using 1
    simp
  have hu₁ (x) : HasDerivAt u₁ (u₁' x) x := by
    convert! (hf x).pow _ using 1
    simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]
    ring
  have hv₁ (x) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
  have hu₂ (x) : HasDerivAt u₂ (u₂' x) x := by
    convert! (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1
    simp only [u₂']
    ring
  have hv₂ (x) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
  convert_to (∫ (x : ℝ) in (-1)..1, u₁ x * v₁' x) * θ = _ using 1
  · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₁ x) (fun x _ => hv₁ x)
    (hu₁d.intervalIntegrable _ _) (hv₁d.intervalIntegrable _ _), hu₁_eval_one, hu₁_eval_neg_one,
    zero_mul, zero_mul, sub_zero, zero_sub, ← integral_neg, ← integral_mul_const]
  convert_to ((-2 : ℝ) * (n + 1)) * ∫ (x : ℝ) in (-1)..1, (u₂ x * v₂' x) = _ using 1
  · rw [← integral_const_mul]
    congr 1 with x
    dsimp [u₁', v₁, u₂, v₂']
    ring
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₂ x) (fun x _ => hv₂ x)
    (hu₂d.intervalIntegrable _ _) (hv₂d.intervalIntegrable _ _),
    mul_sub, t, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
  have (x : _) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
    cases n with
    | zero => simp [u₂']
    | succ n => ring!
  simp_rw [this, sub_mul, mul_assoc _ _ (v₂ _)]
  have : Continuous v₂ := by fun_prop
  rw [mul_mul_mul_comm, integral_sub, mul_sub, add_sub_assoc]
  · congr 1
    simp_rw [integral_const_mul]
    ring!
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma recursion (n : ℕ) :
    I (n + 2) θ * θ ^ 2 =
      2 * (n + 2) * (2 * n + 3) * I (n + 1) θ - 4 * (n + 2) * (n + 1) * I n θ := by
  rw [recursion' (n + 1)]
  push_cast
  ring

lemma I_one : I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
  rw [_root_.pow_succ, ← mul_assoc, recursion' 0, sub_mul, add_mul, mul_assoc _ (I 0 θ), I_zero]
  ring

def sinPoly : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => C 4
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • sinPoly (n + 1) + monomial 2 (-4) * sinPoly n

def cosPoly : ℕ → ℤ[X]
  | 0 => 0
  | 1 => monomial 1 (-4)
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • cosPoly (n + 1) + monomial 2 (-4) * cosPoly n

lemma sinPoly_natDegree_le : ∀ n : ℕ, (sinPoly n).natDegree ≤ n
  | 0
  | 1 => by simp [sinPoly]
  | n + 2 => by
    rw [sinPoly]
    refine natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans ?_) ?_
    · exact (sinPoly_natDegree_le (n + 1)).trans (by simp)
    refine natDegree_mul_le.trans ?_
    simpa [add_comm 2] using sinPoly_natDegree_le n

lemma cosPoly_natDegree_le : ∀ n : ℕ, (cosPoly n).natDegree ≤ n
  | 0 => by simp [cosPoly]
  | 1 => (natDegree_monomial_le _).trans (by simp)
  | n + 2 => by
      rw [cosPoly]
      refine natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans ?_) ?_
      · exact (cosPoly_natDegree_le (n + 1)).trans (by simp)
      exact natDegree_mul_le.trans (by simp [add_comm 2, cosPoly_natDegree_le n])

lemma sinPoly_add_cosPoly_eval (θ : ℝ) :
    ∀ n : ℕ,
      I n θ * θ ^ (2 * n + 1) = n ! * ((sinPoly n).eval₂ (Int.castRingHom _) θ * sin θ +
        (cosPoly n).eval₂ (Int.castRingHom _) θ * cos θ)
  | 0 => by simp [sinPoly, cosPoly, I_zero]
  | 1 => by simp [I_one, sinPoly, cosPoly, sub_eq_add_neg]
  | n + 2 => by
      calc I (n + 2) θ * θ ^ (2 * (n + 2) + 1) = I (n + 2) θ * θ ^ 2 * θ ^ (2 * n + 3) := by ring
        _ = 2 * (n + 2) * (2 * n + 3) * (I (n + 1) θ * θ ^ (2 * (n + 1) + 1)) -
            4 * (n + 2) * (n + 1) * θ ^ 2 * (I n θ * θ ^ (2 * n + 1)) := by rw [recursion]; ring
        _ = _ := by simp [sinPoly_add_cosPoly_eval, sinPoly, cosPoly, Nat.factorial_succ]; ring

lemma is_integer {p : ℤ[X]} (a b : ℤ) {k : ℕ} (hp : p.natDegree ≤ k) :
    ∃ z : ℤ, p.eval₂ (Int.castRingHom ℝ) (a / b) * b ^ k = z := by
  rcases eq_or_ne b 0 with rfl | hb
  · rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨p.coeff 0, by simp⟩
    exact ⟨0, by simp [hk.ne']⟩
  refine ⟨∑ i ∈ p.support, p.coeff i * a ^ i * b ^ (k - i), ?_⟩
  conv => lhs; rw [← sum_monomial_eq p]
  rw [eval₂_sum, sum, Finset.sum_mul, Int.cast_sum]
  simp only [eval₂_monomial, eq_intCast, div_pow, Int.cast_mul, Int.cast_pow]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have ik := (le_natDegree_of_mem_supp i hi).trans hp
  rw [mul_assoc, div_mul_comm, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_pow,
    ← pow_sub_mul_pow b ik, ← Int.cast_div_charZero, Int.mul_ediv_cancel _ (pow_ne_zero _ hb),
    ← mul_assoc, mul_right_comm, ← Int.cast_pow]
  exact dvd_mul_left _ _

open Filter

lemma I_pos : 0 < I n (π / 2) := by
  refine integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
  refine fun x hx => mul_nonneg (pow_nonneg ?_ _) ?_
  · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
  nlinarith [hx.1, hx.2, pi_pos]

lemma I_le (n : ℕ) : I n (π / 2) ≤ 2 := by
  rw [← norm_of_nonneg I_pos.le]
  refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
  intro x hx
  simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
  rw [norm_eq_abs, abs_mul, abs_pow]
  refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ?_) (abs_nonneg _) (abs_cos_le_one _)
  rw [abs_le]
  constructor <;> nlinarith

lemma tendsto_pow_div_factorial_at_top_aux (a : ℝ) :
    Tendsto (fun n => (a : ℝ) ^ (2 * n + 1) / n !) atTop (nhds 0) := by
  rw [← mul_zero a]
  refine ((FloorSemiring.tendsto_pow_div_factorial_atTop (a ^ 2)).const_mul a).congr (fun x => ?_)
  rw [← pow_mul, mul_div_assoc', _root_.pow_succ']

lemma not_irrational_exists_rep {x : ℝ} :
    ¬Irrational x → ∃ (a : ℤ) (b : ℕ), 0 < b ∧ x = a / b := by
  rw [Irrational, not_not, mem_range]
  rintro ⟨q, rfl⟩
  exact ⟨q.num, q.den, q.pos, by exact_mod_cast (Rat.num_div_den _).symm⟩


def Qpoly : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => C 4
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • Qpoly (n + 1) + monomial 1 (-4) * Qpoly n

lemma Qpoly_natDegree_le : ∀ n : ℕ, (Qpoly n).natDegree ≤ n
  | 0
  | 1 => by simp [Qpoly]
  | n + 2 => by
    rw [Qpoly]
    refine natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans ?_) ?_
    · exact (Qpoly_natDegree_le (n + 1)).trans (by simp)
    refine natDegree_mul_le.trans ?_
    have h1 : (monomial 1 (-4 : ℤ)).natDegree ≤ 1 := natDegree_monomial_le _
    have h2 := Qpoly_natDegree_le n
    omega

lemma sinPoly_eq_Q (θ : ℝ) : ∀ n : ℕ,
    (sinPoly n).eval₂ (Int.castRingHom ℝ) θ = (Qpoly n).eval₂ (Int.castRingHom ℝ) (θ ^ 2)
  | 0 => by simp [sinPoly, Qpoly]
  | 1 => by simp [sinPoly, Qpoly]
  | n + 2 => by
    rw [sinPoly, Qpoly, eval₂_add, eval₂_add, eval₂_smul, eval₂_smul, eval₂_mul, eval₂_mul,
      sinPoly_eq_Q θ (n + 1), sinPoly_eq_Q θ n, eval₂_monomial, eval₂_monomial]
    ring

theorem irrational_pi_sq : Irrational (π ^ 2) := by
  apply Irrational.of_div_natCast 4
  by_contra h'
  obtain ⟨a, b, hb, h⟩ := not_irrational_exists_rep h'
  have h4 : (π / 2) ^ 2 = (a : ℝ) / b := by rw [← h]; push_cast; ring
  have ha : (0 : ℝ) < a := by
    have : 0 < (a : ℝ) / b := h4 ▸ (by positivity)
    rwa [lt_div_iff₀ (by positivity), zero_mul] at this
  have hpi2 : π / 2 < 2 := by linarith [pi_lt_four]
  have hpi0 : 0 < π / 2 := by positivity
  have k (n : ℕ) : 0 < (a : ℝ) ^ n / n ! * (π / 2) * I n (π / 2) := by
    have := I_pos (n := n)
    positivity
  have j : ∀ᶠ n : ℕ in atTop, (a : ℝ) ^ n / n ! * (π / 2) * I n (π / 2) < 1 := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (a : ℝ)).eventually_lt_const
      (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [this] with n hn
    have hI := I_le n
    have hpos : 0 ≤ (a : ℝ) ^ n / n ! := by positivity
    have hIpos := (I_pos (n := n)).le
    calc (a : ℝ) ^ n / n ! * (π / 2) * I n (π / 2) ≤ (a : ℝ) ^ n / n ! * 2 * 2 := by
          gcongr
      _ < 1 := by nlinarith
  obtain ⟨n, hn⟩ := j.exists
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (Qpoly n).eval₂ (Int.castRingHom ℝ) (a / b) * b ^ n = z :=
    is_integer a b (Qpoly_natDegree_le n)
  have e := sinPoly_add_cosPoly_eval (π / 2) n
  rw [cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one, add_zero, sinPoly_eq_Q, h4] at e
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hpow : (π / 2) ^ (2 * n + 1) = (π / 2) * ((a : ℝ) / b) ^ n := by
    rw [pow_succ, pow_mul, h4]; ring
  rw [hpow] at e
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have : (a : ℝ) ^ n / n ! * (π / 2) * I n (π / 2) =
      eval₂ (Int.castRingHom ℝ) ((a : ℝ) / b) (Qpoly n) * b ^ n := by
    have e2 : eval₂ (Int.castRingHom ℝ) ((a : ℝ) / b) (Qpoly n) =
        I n (π / 2) * ((π / 2) * ((a : ℝ) / b) ^ n) / n ! := by
      rw [e]; field_simp
    rw [e2, div_pow]
    field_simp
  have : (0 : ℝ) < z ∧ (z : ℝ) < 1 := by
    rw [← hz, ← this]; exact ⟨k n, hn⟩
  norm_cast at this
  omega

end
end OMA.P427326Pi
namespace OMA.P427326
open OMA.S_mo_427326 PowerSeries
noncomputable section

section Gen
variable {R : Type*} [Field R] [CharZero R]

theorem expScaled_coeff (c : R) (n : ℕ) :
    coeff n (expScaled c) = c ^ n / (n.factorial : R) := by
  simp [expScaled, coeff_mk]

theorem rescale_expScaled (a c : R) : rescale a (expScaled c) = expScaled (a * c) := by
  ext n
  rw [coeff_rescale, expScaled_coeff, expScaled_coeff, mul_pow]
  ring

theorem rescale_twoSinh (a c : R) : rescale a (twoSinh c) = twoSinh (a * c) := by
  rw [twoSinh, twoSinh, map_sub, rescale_expScaled, rescale_expScaled, mul_neg]

theorem expScaled_eq (c : R) : expScaled c = rescale c (exp R) := by
  ext n
  rw [expScaled_coeff, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

theorem expScaled_mul (a b : R) : expScaled a * expScaled b = expScaled (a + b) := by
  rw [expScaled_eq, expScaled_eq, expScaled_eq, exp_mul_exp_eq_exp_add]

theorem constantCoeff_expScaled (c : R) : constantCoeff (expScaled c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, expScaled_coeff]; simp

theorem constantCoeff_twoSinh (c : R) : constantCoeff (twoSinh c) = 0 := by
  rw [twoSinh, map_sub, constantCoeff_expScaled, constantCoeff_expScaled, sub_self]

theorem hom_inv {K L : Type*} [Field K] [Field L] (φ : PowerSeries K →+* PowerSeries L)
    (f : PowerSeries K) (hf : constantCoeff f ≠ 0) (hφf : constantCoeff (φ f) ≠ 0) :
    φ f⁻¹ = (φ f)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one hφf, ← map_mul, PowerSeries.inv_mul_cancel _ hf, map_one]

theorem constantCoeff_aeval (p : Polynomial ℤ) (s : PowerSeries R) (hs : constantCoeff s = 0) :
    constantCoeff (Polynomial.aeval s p) = (p.coeff 0 : R) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hs, Polynomial.eval₂_at_zero]
  simp

end Gen

end
end OMA.P427326
namespace OMA.P427326
open OMA.S_mo_427326 PowerSeries
noncomputable section

theorem hom_aeval {K L : Type*} [Field K] [Field L] (φ : PowerSeries K →+* PowerSeries L)
    (s : PowerSeries K) (p : Polynomial ℤ) :
    φ (Polynomial.aeval s p) = Polynomial.aeval (φ s) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem cc_conway {R : Type*} [Field R] [CharZero R] (p : Polynomial ℤ) (hp : IsConwayPoly p)
    (c : R) : constantCoeff (evalPolySeries p (twoSinh c)) = 1 := by
  rw [evalPolySeries, constantCoeff_aeval _ _ (constantCoeff_twoSinh c), hp.1]
  simp

theorem map_expScaled (c : ℚ) :
    map (algebraMap ℚ ℂ) (expScaled c) = expScaled (c : ℂ) := by
  ext n
  rw [coeff_map, expScaled_coeff, expScaled_coeff]
  simp

theorem map_twoSinh (c : ℚ) :
    map (algebraMap ℚ ℂ) (twoSinh c) = twoSinh (c : ℂ) := by
  rw [twoSinh, twoSinh, map_sub, map_expScaled, map_expScaled]
  push_cast; rfl

theorem invConway_map (p : Polynomial ℤ) (hp : IsConwayPoly p) (c : ℚ) :
    map (algebraMap ℚ ℂ) (invConway p c) = invConway p (c : ℂ) := by
  unfold invConway
  rw [hom_inv (map (algebraMap ℚ ℂ)) _ (by rw [cc_conway p hp]; exact one_ne_zero)
    (by rw [evalPolySeries, hom_aeval, map_twoSinh, ← evalPolySeries, cc_conway p hp]; exact one_ne_zero)]
  rw [evalPolySeries, hom_aeval, map_twoSinh, evalPolySeries]

theorem invConway_rescale {R : Type*} [Field R] [CharZero R] (p : Polynomial ℤ)
    (hp : IsConwayPoly p) (a c : R) :
    rescale a (invConway p c) = invConway p (a * c) := by
  unfold invConway
  rw [hom_inv (rescale a) _ (by rw [cc_conway p hp]; exact one_ne_zero)
    (by rw [evalPolySeries, hom_aeval, rescale_twoSinh, ← evalPolySeries, cc_conway p hp]; exact one_ne_zero)]
  rw [evalPolySeries, hom_aeval, rescale_twoSinh, evalPolySeries]

theorem coeff_invConway_Ipi (p : Polynomial ℤ) (hp : IsConwayPoly p) (n : ℕ) :
    coeff n (invConway p (Complex.I * (Real.pi : ℂ))) =
      ((coeff n (invConway p (1 / 2 : ℚ)) : ℚ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ^ n := by
  have h1 := invConway_map p hp (1 / 2 : ℚ)
  have h2 := invConway_rescale p hp (2 * (Real.pi : ℂ) * Complex.I) (((1 / 2 : ℚ) : ℂ))
  have e : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℚ) : ℂ) = Complex.I * (Real.pi : ℂ) := by
    push_cast; ring
  rw [e, ← h1] at h2
  rw [← h2, coeff_rescale, coeff_map]
  simp only [eq_ratCast]
  ring

theorem aeval_neg_conway {R : Type*} [Field R] (p : Polynomial ℤ) (hp : IsConwayPoly p)
    (s : PowerSeries R) :
    Polynomial.aeval (-s) p = Polynomial.aeval s p := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, pow_mul, pow_mul, neg_sq]
  · have : p.coeff i = 0 := by rw [hk]; exact hp.2 k
    rw [this, Algebra.smul_def, Algebra.smul_def, map_zero, zero_mul, zero_mul]

theorem twoSinh_neg {R : Type*} [Field R] [CharZero R] (c : R) : twoSinh (-c) = -twoSinh c := by
  rw [twoSinh, twoSinh, neg_neg, neg_sub]

theorem odd_coeff_invConway (p : Polynomial ℤ) (hp : IsConwayPoly p) (k : ℕ) :
    coeff (2 * k + 1) (invConway p (1 / 2 : ℚ)) = 0 := by
  have h := invConway_rescale p hp (-1 : ℚ) (1 / 2)
  have e : invConway p ((-1 : ℚ) * (1 / 2)) = invConway p (1 / 2 : ℚ) := by
    unfold invConway
    rw [neg_one_mul, twoSinh_neg, evalPolySeries, evalPolySeries, aeval_neg_conway p hp]
  rw [e] at h
  have h2 := congrArg (coeff (2 * k + 1)) h
  rw [coeff_rescale, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h2
  linarith

end
end OMA.P427326
namespace OMA.P427326
open OMA.S_mo_427326 PowerSeries
noncomputable section

abbrev S2 : PowerSeries ℚ := twoSinh (1 / 2 : ℚ)

theorem S2_coeff (n : ℕ) : coeff n S2 = ((1 / 2 : ℚ) ^ n - (-(1 / 2) : ℚ) ^ n) / n.factorial := by
  rw [S2, twoSinh, map_sub, expScaled_coeff, expScaled_coeff, sub_div]

theorem conway_decomp (p : Polynomial ℤ) (hp : IsConwayPoly p) :
    ∃ r : Polynomial ℤ, p = 1 + Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 + Polynomial.X ^ 3 * r := by
  have h1 : p.coeff 1 = 0 := hp.2 0
  have hd : (Polynomial.X : Polynomial ℤ) ^ 3 ∣ p - (1 + Polynomial.C (p.coeff 2) * Polynomial.X ^ 2) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> simp [Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hp.1, h1]
  obtain ⟨r, hr⟩ := hd
  exact ⟨r, by rw [← hr]; ring⟩

theorem g_coeffs (p : Polynomial ℤ) (hp : IsConwayPoly p) :
    coeff 0 (evalPolySeries p S2) = 1 ∧ coeff 1 (evalPolySeries p S2) = 0 ∧
      coeff 2 (evalPolySeries p S2) = (p.coeff 2 : ℚ) := by
  obtain ⟨r, hr⟩ := conway_decomp p hp
  have hS : S2 = X * mk (fun n => coeff (n + 1) S2) := by
    ext n
    rcases n with _ | n
    · simp [S2_coeff]
    · rw [coeff_succ_X_mul, coeff_mk]
  set T := mk (fun n => coeff (n + 1) S2) with hT
  have hT0 : coeff 0 T = 1 := by rw [hT, coeff_mk, S2_coeff]; norm_num
  have e : evalPolySeries p S2 = 1 + X ^ 2 * (C (p.coeff 2 : ℚ) * T ^ 2) +
      X ^ 3 * (T ^ 3 * Polynomial.aeval S2 r) := by
    rw [evalPolySeries]
    conv_lhs => rw [hr]
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X, map_one,
      Polynomial.aeval_C, hS]
    simp only [eq_intCast, map_intCast]
    rw [← hS]
    rw [show ((p.coeff 2 : ℤ) : PowerSeries ℚ) = C (p.coeff 2 : ℚ) by simp]
    rw [hS]; ring
  have hc0 : coeff 0 (C (p.coeff 2 : ℚ) * T ^ 2) = (p.coeff 2 : ℚ) := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, constantCoeff_C,
      ← coeff_zero_eq_constantCoeff_apply, hT0]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', coeff_one]; norm_num
  · rw [e, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', coeff_one]; norm_num
  · rw [e, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', coeff_one]
    norm_num
    rw [← coeff_zero_eq_constantCoeff_apply, hT0]; ring

theorem inv_coeff2 (p : Polynomial ℤ) (hp : IsConwayPoly p) :
    coeff 2 (invConway p (1 / 2 : ℚ)) = -(p.coeff 2 : ℚ) := by
  obtain ⟨g0, g1, g2⟩ := g_coeffs p hp
  have hcc : constantCoeff (evalPolySeries p S2) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, g0]; exact one_ne_zero
  have hm := PowerSeries.mul_inv_cancel _ hcc
  have h0 := congrArg (coeff 0) hm
  have h2 := congrArg (coeff 2) hm
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0 h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, g0, g1, g2, coeff_one] at h0 h2
  norm_num at h0 h2
  rw [h0, inv_one, mul_one] at h2
  show coeff 2 (evalPolySeries p S2)⁻¹ = _
  linarith

end
end OMA.P427326
namespace OMA.P427326
open OMA.S_mo_427326 PowerSeries
noncomputable section

abbrev p0 : Polynomial ℤ := 1 + Polynomial.X ^ 2

abbrev g0s : PowerSeries ℚ := evalPolySeries p0 S2

theorem g0s_eq : g0s = 1 + S2 * S2 := by
  simp [g0s, evalPolySeries, pow_two]

theorem g0s_coeff (n : ℕ) : coeff n g0s =
    coeff n (1 : PowerSeries ℚ) + ∑ i ∈ Finset.range (n + 1), coeff i S2 * coeff (n - i) S2 := by
  rw [g0s_eq, map_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i S2 * coeff j S2)]

theorem gv0 : coeff 0 g0s = 1 := by
  rw [g0s_coeff]; simp [S2_coeff]
theorem gv1 : coeff 1 g0s = 0 := by
  rw [g0s_coeff]; simp [Finset.sum_range_succ, S2_coeff, coeff_one]
theorem gv2 : coeff 2 g0s = 1 := by
  rw [g0s_coeff]; simp [Finset.sum_range_succ, S2_coeff, coeff_one, Nat.factorial] <;> norm_num
theorem gv3 : coeff 3 g0s = 0 := by
  rw [g0s_coeff]; simp [Finset.sum_range_succ, S2_coeff, coeff_one, Nat.factorial] <;> norm_num
theorem gv4 : coeff 4 g0s = 1 / 12 := by
  rw [g0s_coeff]; simp [Finset.sum_range_succ, S2_coeff, coeff_one, Nat.factorial] <;> norm_num
theorem gv5 : coeff 5 g0s = 0 := by
  rw [g0s_coeff]; simp [Finset.sum_range_succ, S2_coeff, coeff_one, Nat.factorial] <;> norm_num
theorem gv6 : coeff 6 g0s = 1 / 360 := by
  rw [g0s_coeff]; simp [Finset.sum_range_succ, S2_coeff, coeff_one, Nat.factorial] <;> norm_num

theorem p0_coeffs :
    PowerSeries.coeff 0 (invConway p0 (1 / 2 : ℚ)) = 1 ∧
    PowerSeries.coeff 2 (invConway p0 (1 / 2 : ℚ)) = -1 ∧
    PowerSeries.coeff 4 (invConway p0 (1 / 2 : ℚ)) = 11 / 12 ∧
    PowerSeries.coeff 6 (invConway p0 (1 / 2 : ℚ)) = -301 / 360 := by
  have hcc : constantCoeff g0s ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, gv0]; exact one_ne_zero
  have hm := PowerSeries.mul_inv_cancel _ hcc
  have E : ∀ n, ∑ i ∈ Finset.range (n + 1), coeff i g0s * coeff (n - i) g0s⁻¹ =
      coeff n (1 : PowerSeries ℚ) := by
    intro n
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i g0s * coeff j g0s⁻¹),
      ← coeff_mul, hm]
  have E0 := E 0
  have E1 := E 1
  have E2 := E 2
  have E3 := E 3
  have E4 := E 4
  have E5 := E 5
  have E6 := E 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gv0, gv1, gv2, gv3, gv4, gv5, gv6,
    coeff_one] at E0 E1 E2 E3 E4 E5 E6
  norm_num at E0 E1 E2 E3 E4 E5 E6
  show coeff 0 g0s⁻¹ = 1 ∧ coeff 2 g0s⁻¹ = -1 ∧ coeff 4 g0s⁻¹ = 11 / 12 ∧ coeff 6 g0s⁻¹ = -301 / 360
  simp only [E0, inv_one, mul_one] at E2 E4 E6
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, E0, inv_one]

end
end OMA.P427326
namespace OMA.P427326
open OMA.S_mo_427326 PowerSeries
noncomputable section

theorem polyCoeff_even (a : ℕ → ℚ) (N j : ℕ) :
    (∑ m ∈ Finset.range N, Polynomial.C (a m) * Polynomial.X ^ (2 * m)).coeff (2 * j) =
      if j < N then a j else 0 := by
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  have : ∀ m ∈ Finset.range N, (if 2 * j = 2 * m then a m else 0) = if j = m then a m else 0 := by
    intro m _
    congr 1
    apply propext; omega
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem polyCoeff_odd (a : ℕ → ℚ) (N j : ℕ) :
    (∑ m ∈ Finset.range N, Polynomial.C (a m) * Polynomial.X ^ (2 * m)).coeff (2 * j + 1) = 0 := by
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro m _
  rw [if_neg (by omega)]

theorem V1_eq_V3 (D : ℕ → ℕ → ℚ) :
    seriesV1 D = seriesV3 D ↔ ∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0 := by
  constructor
  · intro h m n hmn hn
    have h1 := congrArg (fun s => (PowerSeries.coeff n s).coeff (2 * m)) h
    simp only [seriesV1, seriesV3, coeff_mk] at h1
    rw [polyCoeff_even, polyCoeff_even] at h1
    rw [if_pos (by omega), if_neg (by omega)] at h1
    exact h1
  · intro h
    ext n k
    simp only [seriesV1, seriesV3, coeff_mk]
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [show k = 2 * j by omega, polyCoeff_even, polyCoeff_even]
      by_cases h1 : j < n / 2 + 1
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : j < n + 1
        · rw [if_pos h2]; exact h (j) n (by omega) (by omega)
        · rw [if_neg h2]
    · rw [hj, polyCoeff_odd, polyCoeff_odd]

end
end OMA.P427326
namespace OMA.P427326
open OMA.S_mo_427326 PowerSeries
noncomputable section

abbrev Tser : PowerSeries (Polynomial ℚ) := expSubOne.map Polynomial.C

theorem expSubOne_cc : constantCoeff expSubOne = 0 := by
  rw [expSubOne, map_sub, constantCoeff_expScaled, map_one, sub_self]

theorem Tser_cc : constantCoeff Tser = 0 := by
  rw [Tser, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    expSubOne_cc, map_zero]

theorem Tser_hs : HasSubst Tser := HasSubst.of_constantCoeff_zero' Tser_cc

def eNJ (n j : ℕ) : ℚ := coeff j (expSubOne ^ n)

theorem coeff_Tser_pow (n j : ℕ) : coeff j (Tser ^ n) = Polynomial.C (eNJ n j) := by
  rw [Tser, ← map_pow, coeff_map, eNJ]

theorem expSubOne_eq : expSubOne = X * mk (fun n => coeff (n + 1) expSubOne) := by
  ext n
  rcases n with _ | n
  · simp [coeff_zero_eq_constantCoeff_apply, expSubOne_cc]
  · rw [coeff_succ_X_mul, coeff_mk]

theorem eNJ_lt (n j : ℕ) (h : j < n) : eNJ n j = 0 := by
  rw [eNJ, expSubOne_eq, mul_pow, coeff_X_pow_mul', if_neg (by omega)]

theorem eNJ_self (j : ℕ) : eNJ j j = 1 := by
  rw [eNJ, expSubOne_eq, mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  have : coeff 1 expSubOne = 1 := by
    rw [expSubOne, map_sub, expScaled_coeff, coeff_one]; simp
  rw [this, one_pow]

def V1c (D : ℕ → ℕ → ℚ) (i n : ℕ) : ℚ := (coeff n (seriesV1 D)).coeff i

theorem aCoeff_formula (D : ℕ → ℕ → ℚ) (i j : ℕ) :
    aCoeff D i j = ∑ n ∈ Finset.range (j + 1), V1c D i n * eNJ n j := by
  rw [aCoeff, seriesVhbar, coeff_subst' Tser_hs]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1))]
  · rw [Polynomial.finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro n _
    rw [coeff_Tser_pow, smul_eq_mul, Polynomial.coeff_mul_C, V1c]
  · intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    apply hn
    rw [coeff_Tser_pow, eNJ_lt n j (by omega), map_zero, smul_zero]

theorem V1c_even (D : ℕ → ℕ → ℚ) (m n : ℕ) : V1c D (2 * m) n = if m ≤ n then D m n else 0 := by
  rw [V1c, seriesV1, coeff_mk, polyCoeff_even]
  congr 1; apply propext; omega

theorem V1c_odd (D : ℕ → ℕ → ℚ) (m n : ℕ) : V1c D (2 * m + 1) n = 0 := by
  rw [V1c, seriesV1, coeff_mk, polyCoeff_odd]

theorem aCoeff_iff (D : ℕ → ℕ → ℚ) :
    (∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) ↔ (∀ i j : ℕ, j < i → aCoeff D i j = 0) := by
  constructor
  · intro h i j hij
    rw [aCoeff_formula]
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_range] at hn
    rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show i = 2 * m by omega, V1c_even]
      split_ifs with hmn
      · rw [h m n hmn (by omega), zero_mul]
      · rw [zero_mul]
    · rw [hm, V1c_odd, zero_mul]
  · intro h m
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hmn hn
    have h1 := h (2 * m) n hn
    rw [aCoeff_formula, Finset.sum_range_succ, eNJ_self, mul_one, V1c_even, if_pos hmn] at h1
    rw [Finset.sum_eq_zero] at h1
    · simpa using h1
    · intro n' hn'
      rw [Finset.mem_range] at hn'
      rw [V1c_even]
      split_ifs with h2
      · rw [ih n' hn' h2 (by omega), zero_mul]
      · rw [zero_mul]

theorem Hbar_eq_H (D : ℕ → ℕ → ℚ) (hD : ∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) :
    diagSeriesHbar D = diagSeriesH D := by
  ext i
  rw [diagSeriesHbar, diagSeriesH, coeff_mk, coeff_mk, aCoeff_formula]
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show i = 2 * m by omega, if_pos (by omega), Finset.sum_range_succ, eNJ_self, mul_one,
      V1c_even, if_pos (by omega), Finset.sum_eq_zero, zero_add]
    · congr 1; omega
    · intro n hn
      rw [Finset.mem_range] at hn
      rw [V1c_even]
      split_ifs with h2
      · rw [hD m n h2 (by omega), zero_mul]
      · rw [zero_mul]
  · rw [hm, if_neg (by omega)]
    apply Finset.sum_eq_zero
    intro n _
    rw [V1c_odd, zero_mul]

end
end OMA.P427326
namespace OMA.P427326
open OMA.S_mo_427326 PowerSeries
noncomputable section

abbrev Aser : PowerSeries ℚ := twoArsinhHalf
abbrev Dq := PowerSeries.derivative ℚ

def cK (k : ℕ) : ℚ := (-1 : ℚ) ^ k * ((2 * k).factorial : ℚ) / ((16 : ℚ) ^ k * (k.factorial : ℚ) ^ 2)

def Bser : PowerSeries ℚ := Dq Aser

theorem Bser_even (k : ℕ) : coeff (2 * k) Bser = cK k := by
  rw [Bser, coeff_derivative, Aser, twoArsinhHalf, coeff_mk, if_pos (by omega), cK]
  have h1 : (2 * k + 1) / 2 = k := by omega
  rw [h1]
  have h2 : ((2 * k + 1 : ℕ) : ℚ) = 2 * k + 1 := by push_cast; ring
  push_cast
  field_simp

theorem Bser_odd (k : ℕ) : coeff (2 * k + 1) Bser = 0 := by
  rw [Bser, coeff_derivative, Aser, twoArsinhHalf, coeff_mk, if_neg (by omega), zero_mul]

theorem cK_succ (k : ℕ) : cK (k + 1) * (2 * k + 2) + (2 * k + 1) / 4 * cK k = 0 := by
  rw [cK, cK, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem Aser_cc : constantCoeff Aser = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Aser, twoArsinhHalf, coeff_mk, if_neg (by omega)]

theorem Bser_cc : constantCoeff Bser = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 2 * 0 by rfl, Bser_even, cK]; simp

theorem ode : Dq Bser * (1 + C (1 / 4 : ℚ) * X ^ 2) + C (1 / 4 : ℚ) * X * Bser = 0 := by
  have e : Dq Bser * (1 + C (1 / 4 : ℚ) * X ^ 2) + C (1 / 4 : ℚ) * X * Bser =
      Dq Bser + C (1 / 4 : ℚ) * (X ^ 2 * Dq Bser) + C (1 / 4 : ℚ) * (X * Bser) := by ring
  rw [e]
  ext n
  rw [map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', map_zero]
  rcases n with _ | _ | n
  · rw [coeff_zero_X_mul, coeff_derivative Bser, show (0 + 1 : ℕ) = 2 * 0 + 1 by rfl, Bser_odd]
    simp
  · rw [coeff_succ_X_mul, coeff_derivative Bser, if_neg (by omega)]
    rw [show (0 + 1 + 1 : ℕ) = 2 * 1 by rfl, Bser_even, show (0 : ℕ) = 2 * 0 by rfl, Bser_even]
    have := cK_succ 0
    push_cast at this ⊢
    linarith
  · rw [coeff_succ_X_mul, coeff_derivative Bser, if_pos (by omega), coeff_derivative Bser,
      show n + 2 - 2 = n by omega]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show n + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega, Bser_odd,
        show n + 1 = 2 * k + 1 by omega, Bser_odd]
      ring
    · rw [show n + 1 + 1 + 1 = 2 * (k + 2) by omega, Bser_even,
        show n + 1 = 2 * (k + 1) by omega, Bser_even]
      have := cK_succ (k + 1)
      rw [hk]
      push_cast at this ⊢
      linarith

end
end OMA.P427326
namespace OMA.P427326
open OMA.S_mo_427326 PowerSeries
noncomputable section

theorem W_eq : Bser ^ 2 * (1 + C (1 / 4 : ℚ) * X ^ 2) = 1 := by
  apply derivative.ext
  · have h := ode
    have hX : Dq (1 + C (1 / 4 : ℚ) * X ^ 2) = C (1 / 4 : ℚ) * (2 * X) := by
      rw [map_add, derivative_one, zero_add, Derivation.leibniz, derivative_C, smul_zero,
        add_zero, derivative_pow, derivative_X, smul_eq_mul]
      simp
    rw [Derivation.leibniz, hX, derivative_pow, smul_eq_mul, smul_eq_mul, derivative_one]
    simp only [Nat.cast_ofNat, pow_one]
    linear_combination (2 * Bser) * h
  · rw [map_mul, map_pow, Bser_cc, map_add, map_one, map_mul, constantCoeff_C, map_pow,
      constantCoeff_X]
    simp

theorem derivative_expScaled (c : ℚ) : Dq (expScaled c) = C c * expScaled c := by
  ext n
  rw [coeff_derivative, coeff_C_mul, expScaled_coeff, expScaled_coeff, Nat.factorial_succ]
  push_cast
  field_simp
  ring

abbrev Ep : PowerSeries ℚ := expScaled (1 / 2 : ℚ)
abbrev Em : PowerSeries ℚ := expScaled (-(1 / 2) : ℚ)
abbrev Cc : PowerSeries ℚ := C (1 / 2 : ℚ) * (Ep + Em)

theorem S2_eq : S2 = Ep - Em := rfl

theorem Ep_Em : Ep * Em = 1 := by
  rw [Ep, Em, expScaled_mul, add_neg_cancel]
  ext n
  rw [expScaled_coeff, coeff_one]
  rcases n with _ | n <;> simp

theorem dS2 : Dq S2 = Cc := by
  rw [S2_eq, map_sub, derivative_expScaled, derivative_expScaled, map_neg]
  ring

theorem Cc_sq : Cc ^ 2 = 1 + C (1 / 4 : ℚ) * S2 ^ 2 := by
  have h1 : (C (1 / 2 : ℚ)) ^ 2 = C (1 / 4 : ℚ) := by rw [← map_pow]; norm_num
  have h2 : C (1 / 4 : ℚ) * 4 = 1 := by
    rw [← map_ofNat (C (R := ℚ)) 4, ← map_mul]; norm_num
  rw [S2_eq, Cc]
  linear_combination (Ep + Em) ^ 2 * h1 + Ep * Em * h2 + Ep_Em

theorem S2_cc : constantCoeff S2 = 0 := constantCoeff_twoSinh _

theorem S2_hs : HasSubst S2 := HasSubst.of_constantCoeff_zero' S2_cc

theorem Aser_hs : HasSubst Aser := HasSubst.of_constantCoeff_zero' Aser_cc

theorem cc_subst_of {a f : PowerSeries ℚ} (ha : constantCoeff a = 0) :
    constantCoeff (f.subst a) = constantCoeff f := by
  have h := constantCoeff_subst_eq_zero ha (f - C (constantCoeff f)) (by simp)
  have hs : HasSubst a := HasSubst.of_constantCoeff_zero' ha
  rw [subst_sub hs, subst_C] at h
  have h' : constantCoeff (f.subst a - (C (constantCoeff f) : PowerSeries ℚ)) = 0 := h
  rw [map_sub, constantCoeff_C, sub_eq_zero] at h'
  exact h'

theorem AS_eq : Aser.subst S2 = X := by
  set φ := substAlgHom (R := ℚ) S2_hs with hφ
  have hφf : ∀ f, φ f = f.subst S2 := fun f => by rw [hφ, coe_substAlgHom]
  have hy2 : (Bser.subst S2 * Cc) ^ 2 = 1 := by
    have hW := congrArg φ W_eq
    rw [map_mul, map_pow, map_add, map_one, map_mul, map_pow, substAlgHom_X] at hW
    have hC : φ (C (1 / 4 : ℚ)) = C (1 / 4 : ℚ) := by
      rw [show (C (1 / 4 : ℚ) : PowerSeries ℚ) = algebraMap ℚ (PowerSeries ℚ) (1 / 4) by
        simp]
      exact φ.commutes _
    rw [hC, hφf] at hW
    rw [mul_pow, Cc_sq]
    exact hW
  have hycc : constantCoeff (Bser.subst S2 * Cc) = 1 := by
    rw [map_mul, cc_subst_of S2_cc, Bser_cc, Cc, map_mul, constantCoeff_C, map_add,
      constantCoeff_expScaled, constantCoeff_expScaled]
    norm_num
  have hy : Bser.subst S2 * Cc = 1 := by
    have h0 : (Bser.subst S2 * Cc - 1) * (Bser.subst S2 * Cc + 1) = 0 := by
      linear_combination hy2
    rcases mul_eq_zero.mp h0 with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have := congrArg constantCoeff h
      rw [map_add, hycc, map_one, map_zero] at this
      norm_num at this
  apply derivative.ext
  · rw [derivative_subst S2_hs, dS2, derivative_X]
    exact hy
  · rw [cc_subst_of S2_cc, Aser_cc, constantCoeff_X]

theorem S2_coeff1 : coeff 1 S2 = 1 := by rw [S2_coeff]; norm_num

instance invS2 : Invertible (coeff 1 S2) := invertibleOfNonzero (by rw [S2_coeff1]; exact one_ne_zero)

theorem Aser_eq_inv : Aser = S2.substInv := by
  have hQ : HasSubst S2.substInv := HasSubst.substInv S2
  calc Aser = Aser.subst (X : PowerSeries ℚ) := (X_subst Aser).symm
    _ = PowerSeries.subst (PowerSeries.subst S2.substInv S2) Aser := by
        rw [subst_substInv_right S2 S2_cc]
    _ = PowerSeries.subst S2.substInv (PowerSeries.subst S2 Aser) := by
        rw [subst_comp_subst_apply S2_hs hQ]
    _ = S2.substInv := by
        rw [show PowerSeries.subst S2 Aser = (X : PowerSeries ℚ) from AS_eq, subst_X hQ]

theorem SA_eq : S2.subst Aser = X := by
  rw [Aser_eq_inv]; exact subst_substInv_right S2 S2_cc

theorem EA_eq : (Ep.subst Aser) ^ 2 - X * Ep.subst Aser - 1 = 0 := by
  have h1 : Ep.subst Aser * Em.subst Aser = 1 := by
    rw [← subst_mul Aser_hs, Ep_Em]
    have : ((1 : PowerSeries ℚ)).subst Aser = 1 := by
      rw [show (1 : PowerSeries ℚ) = C 1 by simp, subst_C]; simp
    exact this
  have h2 : Ep.subst Aser - Em.subst Aser = X := by
    rw [← subst_sub Aser_hs, ← S2_eq, SA_eq]
  rw [← h2]
  linear_combination h1

end
end OMA.P427326
namespace OMA.P427326
open OMA.S_mo_427326 PowerSeries
noncomputable section

theorem log1p_cc : constantCoeff log1pDivH = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, log1pDivH, coeff_mk]; norm_num

theorem Lpow_coeff0 (m : ℕ) : coeff 0 (log1pDivH⁻¹ ^ m) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, PowerSeries.constantCoeff_inv, log1p_cc]
  simp

theorem Aser_eq_X_mul : Aser = X * mk (fun n => coeff (n + 1) Aser) := by
  ext n
  rcases n with _ | n
  · simp [coeff_zero_eq_constantCoeff_apply, Aser_cc]
  · rw [coeff_succ_X_mul, coeff_mk]

theorem Apow_coeff_lt (k d : ℕ) (h : d < k) : coeff d (Aser ^ k) = 0 := by
  rw [Aser_eq_X_mul, mul_pow, coeff_X_pow_mul', if_neg (by omega)]

theorem sum_even (g : ℕ → ℚ) : ∀ d : ℕ,
    ∑ k ∈ Finset.range (d + 1), (if k % 2 = 0 then g (k / 2) else 0) =
      ∑ m ∈ Finset.range (d / 2 + 1), g m
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, sum_even g d]
    rcases Nat.even_or_odd (d + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [if_pos (by omega), show (d + 1) / 2 = d / 2 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
    · rw [if_neg (by omega), add_zero, show (d + 1) / 2 = d / 2 by omega]

theorem reshuffled_cc (D : ℕ → ℕ → ℚ) :
    PowerSeries.constantCoeff (reshuffledV D) = (diagSeriesH D).subst twoArsinhHalf := by
  ext d
  rw [← coeff_zero_eq_constantCoeff_apply, reshuffledV, coeff_mk, coeff_mk]
  rw [coeff_subst' Aser_hs]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (d + 1))]
  · simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Lpow_coeff0, mul_one,
      zero_add]
    have : ∀ k ∈ Finset.range (d + 1), coeff k (diagSeriesH D) • coeff d (twoArsinhHalf ^ k) =
        (if k % 2 = 0 then (fun m => D m (2 * m) * coeff d (twoArsinhHalf ^ (2 * m))) (k / 2)
          else 0) := by
      intro k _
      rw [diagSeriesH, coeff_mk, smul_eq_mul]
      split_ifs with hk
      · simp only
        rw [show 2 * (k / 2) = k by omega]
      · rw [zero_mul]
    rw [Finset.sum_congr rfl this]
    exact (sum_even (fun m => D m (2 * m) * coeff d (twoArsinhHalf ^ (2 * m))) d).symm
  · intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    apply hk
    rw [Apow_coeff_lt k d (by omega), smul_zero]

theorem one_subst {b : PowerSeries ℚ} : ((1 : PowerSeries ℚ)).subst b = (1 : PowerSeries ℚ) := by
  rw [show (1 : PowerSeries ℚ) = C 1 by simp, subst_C]; simp

def substHom {b : PowerSeries ℚ} (hb : constantCoeff b = 0) : PowerSeries ℚ →+* PowerSeries ℚ where
  toFun f := f.subst b
  map_one' := one_subst
  map_mul' f g := subst_mul (HasSubst.of_constantCoeff_zero' hb) f g
  map_zero' := by
    show (0 : PowerSeries ℚ).subst b = 0
    rw [show (0 : PowerSeries ℚ) = C 0 by simp, subst_C]; simp
  map_add' f g := subst_add (HasSubst.of_constantCoeff_zero' hb) f g

theorem substHom_apply {b : PowerSeries ℚ} (hb : constantCoeff b = 0) (f : PowerSeries ℚ) :
    substHom hb f = f.subst b := rfl

theorem subst_inv_of {b f : PowerSeries ℚ} (hb : constantCoeff b = 0) (hf : constantCoeff f ≠ 0) :
    (f⁻¹).subst b = (f.subst b)⁻¹ := by
  have h := hom_inv (substHom hb) f hf (by rw [substHom_apply, cc_subst_of hb]; exact hf)
  rw [substHom_apply, substHom_apply] at h
  exact h

theorem subst_evalPoly {b : PowerSeries ℚ} (hb : constantCoeff b = 0) (p : Polynomial ℤ) (s : PowerSeries ℚ) :
    (evalPolySeries p s).subst b = evalPolySeries p (s.subst b) := by
  have h := hom_aeval (substHom hb) s p
  rw [substHom_apply, substHom_apply] at h
  exact h

theorem reshuffled_iff (D : ℕ → ℕ → ℚ) (p : Polynomial ℤ) (hp : IsConwayPoly p) :
    PowerSeries.constantCoeff (reshuffledV D) =
        (evalPolySeries p (PowerSeries.X : PowerSeries ℚ))⁻¹ ↔
      diagSeriesH D = invConway p (1 / 2 : ℚ) := by
  rw [reshuffled_cc]
  have hpX : constantCoeff (evalPolySeries p (X : PowerSeries ℚ)) ≠ 0 := by
    rw [evalPolySeries, constantCoeff_aeval _ _ constantCoeff_X, hp.1]; simp
  have hpS : constantCoeff (evalPolySeries p S2) ≠ 0 := by
    rw [cc_conway p hp]; exact one_ne_zero
  constructor
  · intro h
    have h2 := congrArg (fun f : PowerSeries ℚ => f.subst S2) h
    rw [subst_comp_subst_apply Aser_hs S2_hs, show PowerSeries.subst S2 twoArsinhHalf =
      (X : PowerSeries ℚ) from AS_eq, X_subst, subst_inv_of S2_cc hpX, subst_evalPoly S2_cc,
      show (X : PowerSeries ℚ).subst S2 = S2 from subst_X S2_hs] at h2
    exact h2
  · intro h
    rw [h, invConway, subst_inv_of Aser_cc hpS, subst_evalPoly Aser_cc,
      show S2.subst Aser = (X : PowerSeries ℚ) from SA_eq]

end
end OMA.P427326
open OMA.S_mo_427326 OMA.P427326 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_427326.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp h2
    have hc : coeff 2 (invConway p (Complex.I * (Real.pi : ℂ))) =
        ((4 * (p.coeff 2 : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) := by
      rw [coeff_invConway_Ipi p hp 2, inv_coeff2 p hp]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    refine ⟨hc, ?_⟩
    rintro ⟨D, hD⟩
    have h := congrArg (coeff 2) hD
    rw [coeff_mk, if_pos (by norm_num), hc] at h
    have h' : ((D 1 : ℚ) : ℝ) = 4 * (p.coeff 2 : ℝ) * Real.pi ^ 2 := by
      have : (((D 1 : ℚ) : ℝ) : ℂ) = ((4 * (p.coeff 2 : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) := by
        rw [← h]; push_cast; rfl
      exact_mod_cast this
    have hp2 : (p.coeff 2 : ℝ) ≠ 0 := by exact_mod_cast h2
    apply OMA.P427326Pi.irrational_pi_sq.ne_rat (D 1 / (4 * (p.coeff 2 : ℚ)))
    push_cast
    rw [h']
    field_simp
  · intro p hp
    exact ⟨odd_coeff_invConway p hp, coeff_invConway_Ipi p hp⟩
  · exact p0_coeffs
  · exact V1_eq_V3
  · exact ⟨SA_eq, AS_eq, EA_eq⟩
  · exact reshuffled_cc
  · intro D p hp
    exact reshuffled_iff D p hp
  · intro D
    refine ⟨aCoeff_iff D, fun hD => ⟨Hbar_eq_H D hD, fun p _ => by rw [Hbar_eq_H D hD]⟩⟩
