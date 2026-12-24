import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- ===== EHP.RealSlices =====


section

noncomputable section

open Polynomial
open MeasureTheory

namespace EHP

/-- Taking imaginary parts coefficient by coefficient is real linear,
not a ring homomorphism. -/
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

/-- Restriction to the source line `u * (ℝ + i h)`. Taking its
imaginary part detects the inverse image of the target real axis. -/
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

theorem realSlice_top_coeff (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, hp.leadingCoeff, leadingCoeff_linear hu, one_mul] at hc
  exact congrArg Complex.im hc

theorem realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) (hd : (u ^ p.natDegree).im ≠ 0) :
    realSlice p u h ≠ 0 := by
  intro hz
  have := realSlice_top_coeff p hp hu h
  simp [hz] at this
  exact hd this.symm

/-- Distinct intersection parameters, with tangencies counted only once. -/
def sliceIntersectionParameters (p : ℂ[X]) (u : ℂ) (h : ℝ) : Set ℝ :=
  {x | (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}

theorem sliceIntersectionParameters_eq_roots (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    sliceIntersectionParameters p u h = ((realSlice p u h).roots.toFinset : Set ℝ) := by
  ext x
  simp [sliceIntersectionParameters, Multiset.mem_toFinset, Polynomial.mem_roots hs,
    Polynomial.IsRoot, realSlice_eval]

theorem sliceIntersection_count_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).roots.toFinset.card ≤ p.natDegree := by
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (realSlice_natDegree_le p u h))

/-- This statement counts the actual zero set, and therefore explicitly
excludes the identically zero slice. -/
theorem sliceIntersectionParameters_finite_and_ncard (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree := by
  rw [sliceIntersectionParameters_eq_roots p u h hs]
  exact ⟨Finset.finite_toSet _, by
    rw [Set.ncard_coe_finset]
    exact sliceIntersection_count_le p u h⟩

theorem realSlice_ncard_le_of_direction (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (hd : (u ^ p.natDegree).im ≠ 0) (h : ℝ) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree :=
  sliceIntersectionParameters_finite_and_ncard p u h (realSlice_ne_zero p hp hu h hd)

theorem countable_zero_slice_directions (n : ℕ) (hn : 0 < n) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  exact ⟨k, (div_eq_iff hnz).mpr (by simpa [mul_comm] using hk)⟩

/-- The exceptional directions are countable. Outside them every offset has
a nonzero slice and at most `natDegree p` distinct intersection parameters. -/
theorem ae_realSlice_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), ∀ h : ℝ,
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).Finite ∧
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).ncard ≤
        p.natDegree := by
  have hae : ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), Real.sin ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      Real.sin ((p.natDegree : ℝ) * θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul, mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree : ℝ) * θ)
  exact fun h => realSlice_ncard_le_of_direction p hp (Complex.exp_ne_zero _)
    (by rwa [he]) h

end EHP
end
end


namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology
def normalProjection (θ : ℝ) (z : ℂ) : ℝ :=
  (Complex.exp (-(θ : ℂ) * Complex.I) * z).im

def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)

def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end
end EHP
-- ===== EHP.IntersectionBounds =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem normalProjection_rotated_line (θ h x : ℝ) :
    normalProjection θ
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) = h := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem exists_rotated_line_parameter (θ h : ℝ) (z : ℂ)
    (hz : normalProjection θ z = h) :
    ∃ x : ℝ, Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I) = z := by
  let w := Complex.exp (-(θ : ℂ) * Complex.I) * z
  have him : w.im = h := hz
  refine ⟨w.re, ?_⟩
  rw [← him, Complex.re_add_im]
  dsimp [w]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- The geometric intersection set is exactly the injective image of
the real zeros of the corresponding real slice. -/
theorem polynomial_intersection_count_eq (p : ℂ[X]) (θ h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).encard :
        ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : Function.Injective g := by
    intro x y hxy
    exact Complex.ofReal_injective (add_right_cancel
      (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
  have heq : {z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h} =
      g '' sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [sliceIntersectionParameters, Set.mem_ofPred_eq, hx] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, hinj.encard_image]

theorem ae_polynomial_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_intersection_bound p hp hn] with θ hθ
  intro h
  obtain ⟨hfinite, hcard⟩ := hθ h
  rw [polynomial_intersection_count_eq, ← hfinite.cast_ncard_eq]
  exact_mod_cast hcard

theorem curveIntersectionCount_mono {S T : Set ℂ} (hST : S ⊆ T) (θ h : ℝ) :
    curveIntersectionCount S θ h ≤ curveIntersectionCount T θ h := by
  apply ENat.toENNReal_mono
  exact Set.encard_mono (fun z hz => ⟨hST hz.1, hz.2⟩)

theorem ae_polynomial_subset_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (S : Set ℂ)
    (hS : S ⊆ {z : ℂ | (p.eval z).im = 0}) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, curveIntersectionCount S θ h ≤ p.natDegree := by
  filter_upwards [ae_polynomial_intersection_bound p hp hn] with θ hθ
  exact fun h => (curveIntersectionCount_mono hS θ h).trans (hθ h)

end EHP
end
end

-- ===== EHP.SliceRolle =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

/-- Iterated Rolle's theorem counts distinct real roots, so it remains
valid in the presence of tangencies and repeated critical points. -/
theorem real_root_count_le_iterated_derivative (S : ℝ[X]) (k : ℕ) :
    S.roots.toFinset.card ≤ (derivative^[k] S).roots.toFinset.card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := (derivative^[k] S).card_roots_toFinset_le_derivative
    rw [Function.iterate_succ_apply']
    omega

/-- Two distinct real zeros of a cubic force a nonnegative discriminant.
The statement also allows a vanishing cubic coefficient. -/
theorem cubic_discr_nonneg_of_two_roots (P : Cubic ℝ) (x y : ℝ) (hxy : x ≠ y)
    (hx : P.toPoly.eval x = 0) (hy : P.toPoly.eval y = 0) : 0 ≤ P.discr := by
  have hx' : P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hx
  have hy' : P.a * y ^ 3 + P.b * y ^ 2 + P.c * y + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hy
  have hmul : (x - y) * (P.a * (x ^ 2 + x * y + y ^ 2) + P.b * (x + y) + P.c) = 0 := by
    nlinarith [hx', hy']
  have hc : P.c = -P.a * (x ^ 2 + x * y + y ^ 2) - P.b * (x + y) := by
    have hh := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hxy)
    linarith
  have hd : P.d = P.a * x * y * (x + y) + P.b * x * y := by
    rw [hc] at hx'
    nlinarith [hx']
  have hdis : P.discr = ((x - y) * (P.a * (2 * x + y) + P.b) *
      (P.a * (x + 2 * y) + P.b)) ^ 2 := by
    dsimp only [Cubic.discr]
    rw [hc, hd]
    ring
  rw [hdis]
  exact sq_nonneg _

theorem cubic_real_root_count_le_one_of_discr_neg (P : Cubic ℝ) (hd : P.discr < 0) :
    P.toPoly.roots.toFinset.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hh := cubic_discr_nonneg_of_two_roots P x y hxy
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
  linarith

theorem real_root_count_le_of_cubic_derivative (S : ℝ[X]) (k : ℕ) (P : Cubic ℝ)
    (hderiv : derivative^[k] S = P.toPoly) (hd : P.discr < 0) :
    S.roots.toFinset.card ≤ k + 1 := by
  have hR := real_root_count_le_iterated_derivative S k
  rw [hderiv] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  omega

theorem polynomial_intersection_count_eq_root_card (p : ℂ[X]) (θ h : ℝ)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomial_intersection_count_eq, sliceIntersectionParameters_eq_roots _ _ _ hs]
  simp

/-- The cubic test forces two missing geometric intersections when
the number of differentiations is `natDegree p - 3`. -/
theorem intersection_count_le_of_cubic_derivative (p : ℂ[X]) (θ h : ℝ) (k : ℕ)
    (P : Cubic ℝ) (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hderiv : derivative^[k] (realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h) = P.toPoly)
    (hd : P.discr < 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (k + 1 : ℕ) := by
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast real_root_count_le_of_cubic_derivative _ k P hderiv hd

end EHP
end
end

-- ===== EHP.SliceCubic =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, Complex.mul_im]

theorem imaginaryPart_iterated_derivative (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (imaginaryPart p) = imaginaryPart (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, imaginaryPart_derivative]

theorem iterated_derivative_comp_linear (p : ℂ[X]) (u v : ℂ) (k : ℕ) :
    derivative^[k] (p.comp (C u * X + C v)) =
      C (u ^ k) * (derivative^[k] p).comp (C u * X + C v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_comp,
      derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero, pow_succ, C_mul]
    ring

theorem realSlice_iterated_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ) :
    derivative^[k] (realSlice p u h) =
      imaginaryPart (C (u ^ k) * (derivative^[k] p).comp
        (C u * X + C (u * (h : ℂ) * Complex.I))) := by
  rw [realSlice, imaginaryPart_iterated_derivative, iterated_derivative_comp_linear]

/-- The actual cubic left by differentiating a real slice `n-3` times.
No numerical surrogate for its coefficients is used. -/
def sliceCubic (p : ℂ[X]) (u : ℂ) (h : ℝ) : Cubic ℝ :=
  let S := derivative^[p.natDegree - 3] (realSlice p u h)
  ⟨S.coeff 3, S.coeff 2, S.coeff 1, S.coeff 0⟩

theorem sliceCubic_toPoly (p : ℂ[X]) (u : ℂ) (h : ℝ) (hn : 3 ≤ p.natDegree) :
    (sliceCubic p u h).toPoly = derivative^[p.natDegree - 3] (realSlice p u h) := by
  have hdeg : (derivative^[p.natDegree - 3] (realSlice p u h)).natDegree ≤ 3 := by
    have hi := natDegree_iterate_derivative (realSlice p u h) (p.natDegree - 3)
    have hs := realSlice_natDegree_le p u h
    omega
  ext j
  by_cases hj : j ≤ 3
  · interval_cases j <;> simp [sliceCubic]
  · rw [Cubic.coeff_eq_zero (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem sliceCubic_discr_neg_intersection_bound (p : ℂ[X]) (θ h : ℝ)
    (hn : 3 ≤ p.natDegree)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hd : (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h).discr < 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree - 2 : ℕ) := by
  have hh := intersection_count_le_of_cubic_derivative p θ h (p.natDegree - 3)
    (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h) hs
    (sliceCubic_toPoly p _ h hn).symm hd
  have heq : p.natDegree - 3 + 1 = p.natDegree - 2 := by omega
  simpa only [heq] using hh

/-- The manuscript's expanded discriminant identity is an exact real
polynomial identity, including degenerate coefficient configurations. -/
theorem cubic_slice_discriminant_identity (X₀ Y j₀ j₁ c h : ℝ)
    (hunit : X₀ ^ 2 + Y ^ 2 = 1) :
    (Cubic.mk Y (3 * h * X₀) (j₁ - 3 * h ^ 2 * Y)
      (c + h * j₀ - h ^ 3 * X₀)).discr =
    -27 * ((h * (Y * j₀ - X₀ * j₁) + Y * c) ^ 2 +
      (4 / 27 : ℝ) * Y * j₁ ^ 3 + h ^ 2 *
        (4 * h * X₀ * c - (4 / 3 : ℝ) * j₁ ^ 2 +
          4 * h ^ 2 * (X₀ * j₀ + Y * j₁ - h ^ 2))) := by
  dsimp only [Cubic.discr]
  linear_combination 108 * h ^ 6 * (X₀ ^ 2 + Y ^ 2 + 1) * hunit -
    108 * h ^ 4 * (X₀ * j₀ + Y * j₁) * hunit -
    108 * h ^ 3 * X₀ * c * hunit + 36 * h ^ 2 * j₁ ^ 2 * hunit

end EHP
end
end


namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology
def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (Complex.exp (-(φ : ℂ) * Complex.I) * f x).im = 0}.encard : ℝ≥0∞)

def polynomialAngularCount (P : ℂ[X]) (φ θ h : ℝ) : ℝ≥0∞ :=
  targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I))) φ

theorem angle_count_zero_eq (P : ℂ[X]) (θ h : ℝ) :
    polynomialAngularCount P 0 θ h = curveIntersectionCount {z : ℂ | (P.eval z).im = 0} θ h := by
  rw [polynomial_intersection_count_eq]
  simp only [polynomialAngularCount,targetAngleCount,sliceIntersectionParameters,
    Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul]

end
end EHP
open EHP Polynomial MeasureTheory Set Filter
open scoped ENNReal

/-! Draft verifier for the outward-rounded midpoint screen. Not kernel checked. -/


namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem point_mem (a : ℤ) : (point a).Contains (a:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def realPoint (a : ℤ) : IntRectangle := ⟨.point a,.point 0⟩
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
def normSq (I : IntRectangle) : IntSpan := I.re.square.add I.im.square
def det (I J : IntRectangle) : IntSpan := (I.re.mul J.im).sub (I.im.mul J.re)

theorem realPoint_mem (a : ℤ) : (realPoint a).Contains (a:ℂ) := by
  simpa only [Contains,realPoint,Complex.intCast_re,Complex.intCast_im,Int.cast_zero] using
    And.intro (IntSpan.point_mem a) (IntSpan.point_mem 0)

theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

theorem normSq_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact IntSpan.add_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)

theorem det_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.det J).Contains (z.re*w.im-z.im*w.re) :=
  IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)

end IntRectangle
end EHP.Certificates


noncomputable section

open scoped BigOperators

namespace EHP

/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)

theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)

def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)

/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y|  ≤  1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)|  ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ)  ≠  x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ)  ≤  _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)

theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))

theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))

/-- Rational data enclose a sine value once the polynomial and remainder
bounds have been checked. -/
theorem sin_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  sinTaylor n x) (hb : sinTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.sin x ∈ Set.Icc a b := by
  have H := abs_le.mp ((sinTaylor_error n x).trans he)
  constructor <;> linarith

theorem cos_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  cosTaylor n x) (hb : cosTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.cos x ∈ Set.Icc a b := by
  have H := abs_le.mp ((cosTaylor_error n x).trans he)
  constructor <;> linarith

/-- Evaluation at a rational center also encloses a nearby irrational
argument. The displacement is controlled by the exact Lipschitz constant. -/
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  sinTaylor n y) (hb : sinTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith

theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  cosTaylor n y) (hb : cosTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith

end EHP


namespace EHP.Certificates.QuinticSineGrid

noncomputable def angle (k : ℕ) : ℝ := k*Real.pi/512

/-- Numerator of the degree-eleven Taylor polynomial of sine at 355k/57856,
with common denominator 11! · 57856¹¹. -/
def numerator (k : ℕ) : ℤ :=
  let x : ℤ := 355*k
  let d : ℤ := 57856
  x*(39916800*d^10 - 6652800*x^2*d^8 + 332640*x^4*d^6 -
      7920*x^6*d^4 + 110*x^8*d^2 - x^10)

def denominator : ℤ := 39916800*57856^11

def quarterCheck (a : ℕ → ℤ) (k : ℕ) : Bool :=
  decide (|denominator * a k - 65536*numerator k|  ≤  denominator)

private theorem taylor_numerator (k : ℕ) :
    (denominator:ℝ) * EHP.sinTaylor 12 (355*(k:ℝ)/57856) = (numerator k:ℝ) := by
  simp only [numerator,denominator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow]
  norm_num [EHP.sinTaylor, Finset.sum_range_succ,EHP.trigZeroCoeff,Nat.factorial]
  ring

private theorem quarter_correct (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) (hc : quarterCheck a k=true) :
    |65536 * Real.sin (angle k) - (a k:ℝ)|  ≤  2 := by
  let x := 355*(k:ℝ)/57856
  have hk₀ : (0:ℝ)  ≤  k := Nat.cast_nonneg k
  have hk₁ : (k:ℝ)  ≤  256 := by exact_mod_cast hk
  have hdist : |angle k - x|  ≤  1/1000000 := by
    have hπ : |Real.pi-355/113|  ≤  1/1000000 := by
      rw [abs_le]; constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have hform : angle k - x = ((k:ℝ)/512) * (Real.pi-355/113) := by dsimp [angle,x]; ring
    rw [hform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/512)]
    calc
      _  ≤  (k:ℝ)/512*(1/1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _  ≤  _ := by linarith only [hk₁]
  have hnear := (Real.abs_sin_sub_sin_le (angle k) x).trans hdist
  have hx : |x|  ≤  2 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    dsimp [x]; linarith only [hk₁]
  have hT := EHP.sinTaylor_error 12 x
  have htail : |Real.sin x-EHP.sinTaylor 12 x|  ≤  (1/100000:ℝ) := by
    refine hT.trans ?_
    have hb := pow_le_pow_left₀ (abs_nonneg x) hx 13
    norm_num [Nat.factorial] at hb ⊢
    linarith only [hb]
  have hnum : |denominator*a k - 65536*numerator k|  ≤  denominator := of_decide_eq_true hc
  have hr : |(denominator:ℝ)*(a k:ℝ)-65536*(numerator k:ℝ)|  ≤  (denominator:ℝ) := by
    exact_mod_cast hnum
  rw [←taylor_numerator k] at hr
  change |(denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x)|  ≤  _ at hr
  have hpos : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hfactor : (denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x) =
      (denominator:ℝ)*((a k:ℝ)-65536*EHP.sinTaylor 12 x) := by ring
  rw [hfactor,abs_mul,abs_of_pos hpos] at hr
  have herr : |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr :
      (denominator:ℝ) * |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  (denominator:ℝ)*1) hpos
  rcases abs_le.mp hnear with ⟨ha,hb⟩
  rcases abs_le.mp htail with ⟨hc,hd⟩
  rcases abs_le.mp herr with ⟨he,hf⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

private theorem sin_mod_angle (k : ℕ) :
    Real.sin (angle k)=Real.sin (angle (k%1024)) := by
  have hk : (k : ℝ)=(k%1024 : ℕ)+1024*(k/1024 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 1024).symm
  have he : angle k=angle (k%1024)+((k/1024:ℕ):ℝ)*(2*Real.pi) := by
    unfold angle
    conv_lhs => rw [hk]
    ring
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_correct (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    |65536*Real.sin (angle k)-(sample a k:ℝ)|  ≤  2 := by
  have hQ (j : ℕ) (hj : j ≤ 256) := quarter_correct a j hj
    (List.all_eq_true.mp hv j (List.mem_range.mpr (by omega)))
  let r := k%1024
  have hr : r<1024 := Nat.mod_lt k (by decide)
  rw [sin_mod_angle]
  change |65536*Real.sin (angle r)-((if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
    else if r ≤ 768 then -a (r-512) else -a (1024-r):ℤ):ℝ)| ≤ 2
  split_ifs with h₁ h₂ h₃
  · exact hQ r h₁
  · have H := hQ (512-r) (by omega)
    have he : angle (512-r)=Real.pi-angle r := by
      unfold angle; rw [Nat.cast_sub h₂]; norm_num; ring
    simpa only [he,Real.sin_pi_sub] using H
  · have hn : 512 ≤ r := by omega
    have H := hQ (r-512) (by omega)
    have he : angle r=angle (r-512)+Real.pi := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_add_pi,Int.cast_neg,show
      65536*(-Real.sin (angle (r-512)))- -(a (r-512):ℝ) =
      -(65536*Real.sin (angle (r-512))-(a (r-512):ℝ)) by ring,abs_neg]
    exact H
  · have hn : r ≤ 1024 := hr.le
    have H := hQ (1024-r) (by omega)
    have he : angle r=2*Real.pi-angle (1024-r) := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_two_pi_sub,Int.cast_neg,show
      65536*(-Real.sin (angle (1024-r)))- -(a (1024-r):ℝ) =
      -(65536*Real.sin (angle (1024-r))-(a (1024-r):ℝ)) by ring,abs_neg]
    exact H

def span (a : ℕ → ℤ) (k : ℕ) : IntSpan := ⟨sample a k - 2,sample a k + 2⟩

theorem sin_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a k).Contains (65536*Real.sin (angle k)) := by
  have hh := abs_le.mp (sample_correct a hv k)
  simp only [IntSpan.Contains,span,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [hh.1,hh.2]

theorem cos_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a (k+256)).Contains (65536*Real.cos (angle k)) := by
  have h := sin_mem a hv (k+256)
  rw [show angle (k+256)=angle k+Real.pi/2 by unfold angle; push_cast; ring,Real.sin_add_pi_div_two] at h
  exact h

end EHP.Certificates.QuinticSineGrid

namespace EHP.Certificates.QuinticPaired

def packedQuarter : ℕ → ℕ
  | 0 => 0xbc3857d828cc12d508a203ec81c420c8f057f025b00fb40648025b00c9003240000
  | 1 => 0x18330bb6c5aa02bc4151b8a2a84e3a25901201089cc41ca1f560ee3870dc354e1917
  | 2 => 0x246711d348b9444472161904f87f723e331e568ec98733e38171b470d41466f631f1
  | 3 => 0x304197c38bb305c222d55164c4af70563e2a6194d1ca394504d27679354097a04a50
  | 4 => 0x3ba51d794e900731938d89c124ddbe6d7436041aa6cd25a67bd332699370c6d461f7
  | 5 => 0x467522e69149088f543d0a192d09e8839c41212039cff167e2e3e681edc0f41e78ad
  | 6 => 0x5097a7fd93d789d7f4e2126c093384987f4b9e257d929609368490f2434d1f0e8e39
  | 7 => 0x59f3acb216350b08557b0ab8ed5a28abeb55602a65150cca7365302a9349473aa267
  | 8 => 0x6271b0f8985bcc1d860682ff1d7d78bdae5e502ee3d74f8b9685c292dce96c40b504
  | 9 => 0x69fd34c61a466d14d683233de99d1acd9f665732eed958ec9d1646c31f798dc4c5e4
  | 10 => 0x708338119bf06debe6efb374b5b8c2db946d62367c9b23cd8486bb835a55ab72d4db
  | 11 => 0x75f43ad2dd556ea0974b2ba2fdd02ce76b735f3983dcabce4aa71fa38cf1c504e1c5
  | 12 => 0x7a423d02de722f314794a3c84de31ef10978403bfd5ded0eed877233b6c9da38ec83
  | 13 => 0x7d62be9cdf43cf9c77cb73e449f168f8537bf8bde2dee48f6ba7b26bd779eadaf4fa
  | 14 => 0x7f4dbf9c1fc86fe137ef03f6adfae8fd3a7e7f3f2fdf8fcfc3b7dfabeeb1f6c2fb14
  | 15 => 0x7fff3ffedffe8ffec7ff0bff4dff86ffb17fce3fe11fed4ff4e7f97bfc39fdd4fec4
  | 16 => 0xffff
  | _ => 0

def quarter (k : ℕ) : ℤ :=
  (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072 : ℕ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem quarter_valid : (List.range 257).all (QuinticSineGrid.quarterCheck quarter) = true := by
  decide +kernel

end EHP.Certificates.QuinticPaired



noncomputable section

open Polynomial

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem centered_cubic_derivative_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hn : 3  ≤  p.natDegree) (hc : IsCentered p) :
    derivative^[p.natDegree - 3] p =
      (Cubic.mk (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) 0
        (((p.natDegree - 2).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 2))
        (((p.natDegree - 3).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 3))).toPoly := by
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hdeg : (derivative^[p.natDegree - 3] p).natDegree  ≤  3 := by
    have hh := natDegree_iterate_derivative p (p.natDegree - 3)
    omega
  have h3 : 3 + (p.natDegree - 3) = p.natDegree := by omega
  have h2 : 2 + (p.natDegree - 3) = p.natDegree - 1 := by omega
  have h1 : 1 + (p.natDegree - 3) = p.natDegree - 2 := by omega
  ext j
  by_cases hj : j  ≤  3
  · interval_cases j
    · simp [coeff_iterate_derivative, nsmul_eq_mul]
    · simp [coeff_iterate_derivative, h1, nsmul_eq_mul]
    · simp [coeff_iterate_derivative, h2, hc]
    · simp [coeff_iterate_derivative, h3, hp.coeff_natDegree, nsmul_eq_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Cubic.coeff_eq_zero (by omega)]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_C_ofReal_mul (L : ℝ) (p : ℂ[X]) :
    imaginaryPart (C (L : ℂ) * p) = C L * imaginaryPart p := by
  ext j
  simp [coeff_C_mul, Complex.mul_im]

/- Expanding a translated complex cubic and taking imaginary parts
produces the real cubic used by the discriminant certificate. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_translated_cubic (E J K : ℂ) (h : ℝ) :
    imaginaryPart (C E * (X + C ((h : ℂ) * Complex.I)) ^ 3 +
      C J * (X + C ((h : ℂ) * Complex.I)) + C K) =
    (Cubic.mk E.im (3 * h * E.re) (J.im - 3 * h ^ 2 * E.im)
      (K.im + h * J.re - h ^ 3 * E.re)).toPoly := by
  apply Polynomial.funext
  intro x
  rw [imaginaryPart_eval]
  simp only [Cubic.toPoly, eval_add, eval_mul, eval_C, eval_X, eval_one,
    pow_succ, pow_zero, mul_one, Complex.add_im, Complex.add_re, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realSlice_normalized_cubic_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ)
    (L : ℝ) (A B : ℂ)
    (hder : derivative^[k] p = C (L : ℂ) * (X ^ 3 + C A * X + C B)) :
    derivative^[k] (realSlice p u h) =
      C L * (Cubic.mk (u ^ k * u ^ 3).im (3 * h * (u ^ k * u ^ 3).re)
        ((u ^ k * A * u).im - 3 * h ^ 2 * (u ^ k * u ^ 3).im)
        ((u ^ k * B).im + h * (u ^ k * A * u).re -
          h ^ 3 * (u ^ k * u ^ 3).re)).toPoly := by
  rw [realSlice_iterated_derivative, hder]
  have heq : C (u ^ k) * (C (L : ℂ) * (X ^ 3 + C A * X + C B)).comp
      (C u * X + C (u * (h : ℂ) * Complex.I)) =
      C (L : ℂ) * (C (u ^ k * u ^ 3) * (X + C ((h : ℂ) * Complex.I)) ^ 3 +
        C (u ^ k * A * u) * (X + C ((h : ℂ) * Complex.I)) + C (u ^ k * B)) := by
    simp only [mul_comp, add_comp, pow_comp, C_comp, X_comp, C_mul, C_pow]
    ring
  rw [heq, imaginaryPart_C_ofReal_mul, imaginaryPart_translated_cubic]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_normalized_cubic_derivative (p : ℂ[X]) (hp : p.Monic)
    (hn : 3  ≤  p.natDegree) (hc : IsCentered p) :
    ∃ (L : ℝ) (A B : ℂ), 0  <  L ∧
      derivative^[p.natDegree - 3] p = C (L : ℂ) * (X ^ 3 + C A * X + C B) := by
  let l := p.natDegree.descFactorial (p.natDegree - 3)
  have hl : 0  <  l := Nat.descFactorial_pos.mpr (by omega)
  have hlC : (l : ℂ)  ≠  0 := Nat.cast_ne_zero.mpr hl.ne'
  let A₀ := ((p.natDegree - 2).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 2)
  let B₀ := ((p.natDegree - 3).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 3)
  refine ⟨(l : ℝ), A₀ / (l : ℂ), B₀ / (l : ℂ), by exact_mod_cast hl, ?_⟩
  have hA : (l : ℂ) * (A₀ / (l : ℂ)) = A₀ := by field_simp
  have hB : (l : ℂ) * (B₀ / (l : ℂ)) = B₀ := by field_simp
  rw [centered_cubic_derivative_coefficients p hp hn hc]
  simp only [Complex.ofReal_natCast, Cubic.toPoly, C_0, zero_mul, add_zero]
  change C (l : ℂ) * X ^ 3 + C A₀ * X + C B₀ = _
  rw [mul_add, mul_add, ← mul_assoc (C (l : ℂ)), ← C_mul, ← C_mul, hA, hB]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cubic_discr_real_scale (P : Cubic ℝ) (L : ℝ) :
    (Cubic.mk (L * P.a) (L * P.b) (L * P.c) (L * P.d)).discr = L ^ 4 * P.discr := by
  dsimp only [Cubic.discr]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cubic_toPoly_real_scale (P : Cubic ℝ) (L : ℝ) :
    (Cubic.mk (L * P.a) (L * P.b) (L * P.c) (L * P.d)).toPoly = C L * P.toPoly := by
  simp only [Cubic.toPoly, C_mul]
  ring

end EHP

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def cubicSliceTest (E J : ℂ) (c h : ℝ) : ℝ :=
  (h * (E * star J).im + E.im * c) ^ 2 + (4 / 27 : ℝ) * E.im * J.im ^ 3 +
    h ^ 2 * (4 * h * E.re * c - (4 / 3 : ℝ) * J.im ^ 2 +
      4 * h ^ 2 * ((E * star J).re - h ^ 2))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cubicSliceTest_discriminant (E J : ℂ) (c h : ℝ) (hE : ‖E‖ = 1) :
    (Cubic.mk E.im (3 * h * E.re) (J.im - 3 * h ^ 2 * E.im)
      (c + h * J.re - h ^ 3 * E.re)).discr = -27 * cubicSliceTest E J c h := by
  have hu : E.re ^ 2 + E.im ^ 2 = 1 := by
    have hh := Complex.sq_norm E
    rw [hE, Complex.normSq_apply] at hh
    nlinarith
  rw [cubic_slice_discriminant_identity E.re E.im J.re J.im c h hu]
  simp only [cubicSliceTest, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add]
  ring

/- Positivity of the explicit test gives two missing intersections for
the original slice, without replacing it by an assumed root count. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem intersection_bound_of_cubicSliceTest (p : ℂ[X]) (θ h : ℝ)
    (hn : 3  ≤  p.natDegree) (L : ℝ) (A B : ℂ) (hL : L  ≠  0)
    (hder : derivative^[p.natDegree - 3] p = C (L : ℂ) * (X ^ 3 + C A * X + C B))
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h  ≠  0)
    (hpos : 0  <  cubicSliceTest
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) *
        Complex.exp ((θ : ℂ) * Complex.I) ^ 3)
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * A *
        Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * B).im h) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h  ≤  (p.natDegree - 2 : ℕ) := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let E := u ^ (p.natDegree - 3) * u ^ 3
  let J := u ^ (p.natDegree - 3) * A * u
  let c := (u ^ (p.natDegree - 3) * B).im
  let P : Cubic ℝ := ⟨E.im, 3 * h * E.re, J.im - 3 * h ^ 2 * E.im,
    c + h * J.re - h ^ 3 * E.re⟩
  have hE : ‖E‖ = 1 := by
    simp [E, u, norm_pow, Complex.norm_exp_ofReal_mul_I]
  have hd : P.discr  <  0 := by
    rw [show P.discr = -27 * cubicSliceTest E J c h from cubicSliceTest_discriminant E J c h hE]
    exact mul_neg_of_neg_of_pos (by norm_num) hpos
  have hR := real_root_count_le_iterated_derivative (realSlice p u h) (p.natDegree - 3)
  have hpoly : derivative^[p.natDegree - 3] (realSlice p u h) = C L * P.toPoly :=
    realSlice_normalized_cubic_derivative p u h (p.natDegree - 3) L A B hder
  rw [hpoly, roots_C_mul _ hL] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  have hcard : (realSlice p u h).roots.toFinset.card  ≤  p.natDegree - 2 := by omega
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast hcard


end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cubic_derivative_factorials (n : ℕ) (hn : 3  ≤  n) :
    3 * n.descFactorial (n - 3) = n.choose 2 * (n - 2).descFactorial (n - 3) ∧
    n.descFactorial (n - 3) = n.choose 3 * (n - 3).descFactorial (n - 3) := by
  have hL := Nat.factorial_mul_descFactorial (show n - 3  ≤  n by omega)
  have hd₂ := Nat.factorial_mul_descFactorial (show n - 3  ≤  n - 2 by omega)
  have hk : n - (n - 3) = 3 := by omega
  have hk₂ : n - 2 - (n - 3) = 1 := by omega
  rw [hk] at hL
  rw [hk₂] at hd₂
  norm_num at hL hd₂
  have hchoose₂ := Nat.choose_mul_factorial_mul_factorial (show 2  ≤  n by omega)
  have hchoose₃ := Nat.choose_mul_factorial_mul_factorial hn
  rw [← hd₂] at hchoose₂
  norm_num at hchoose₂ hchoose₃
  constructor
  · nlinarith
  · rw [Nat.descFactorial_self]
    nlinarith

/- The actual coefficients of the cubic derivative, with precisely the
binomial normalizations used in the manuscript. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem centered_cubic_derivative_choose (p : ℂ[X]) (hp : p.Monic)
    (hn : 3  ≤  p.natDegree) (hc : IsCentered p) :
    derivative^[p.natDegree - 3] p =
      C (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
        (X ^ 3 + C (3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)) * X +
          C (p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ))) := by
  have H := cubic_derivative_factorials p.natDegree hn
  have htwo : (p.natDegree.choose 2 : ℂ)  ≠  0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hthree : (p.natDegree.choose 3 : ℂ)  ≠  0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  have hA : (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
      (3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)) =
      ((p.natDegree - 2).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 2) := by
    have hrel : (3 : ℂ) * p.natDegree.descFactorial (p.natDegree - 3) =
        (p.natDegree.choose 2 : ℂ) * (p.natDegree - 2).descFactorial (p.natDegree - 3) := by
      exact_mod_cast H.1
    calc
      ((p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
        (3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ))) =
        ((3 : ℂ) * p.natDegree.descFactorial (p.natDegree - 3) * p.coeff (p.natDegree - 2)) /
          (p.natDegree.choose 2 : ℂ) := by ring
      _ = _ := by rw [hrel]; field_simp
  have hB : (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
      (p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)) =
      ((p.natDegree - 3).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 3) := by
    have hrel : (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) =
        (p.natDegree.choose 3 : ℂ) * (p.natDegree - 3).descFactorial (p.natDegree - 3) := by
      exact_mod_cast H.2
    rw [hrel]
    field_simp
  rw [centered_cubic_derivative_coefficients p hp hn hc]
  simp only [Cubic.toPoly, C_0, zero_mul, add_zero]
  rw [mul_add, mul_add, ← mul_assoc (C (p.natDegree.descFactorial (p.natDegree - 3) : ℂ)),
    ← C_mul, ← C_mul, hA, hB]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def cubicLineTest (p : ℂ[X]) (u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  let A := 3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)
  let B := p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)
  cubicSliceTest (u⁻¹ * v ^ p.natDegree) (u⁻¹ * A * v ^ (p.natDegree - 2))
    (u⁻¹ * B * v ^ (p.natDegree - 3)).im h


end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def missingSlicePair (p : ℂ[X]) (θ h : ℝ) : ℝ≥0∞ := if polynomialAngularCount p 0 θ h  ≤  (p.natDegree-2:ℕ) then 1 else 0
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem missingSlicePair_of_cubicLineTest (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hc : IsCentered p) (θ h : ℝ)
    (test : 0 < cubicLineTest p 1 θ h) : missingSlicePair p θ h=1 := by
  let v := exp ((θ:ℂ)*I)
  let d := p.natDegree-3
  let A := 3*p.coeff (p.natDegree-2)/(p.natDegree.choose 2:ℂ)
  let B := p.coeff d/(p.natDegree.choose 3:ℂ)
  let L : ℝ := p.natDegree.descFactorial d
  have hL : L ≠ 0 := Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by dsimp [d]; omega)).ne'
  have der : derivative^[d] p = C (L:ℂ)*(X^3+C A*X+C B) := by
    simpa only [L,d,A,B,ofReal_natCast] using centered_cubic_derivative_choose p hp hn hc
  let E := v^d*v^3
  let J := v^d*A*v
  let c := (v^d*B).im
  have e : E=v^p.natDegree := by
    dsimp only [E]
    rw [←pow_add, show d+3=p.natDegree by dsimp [d]; omega]
  have j : J=A*v^(p.natDegree-2) := by
    rw [show p.natDegree-2=d+1 by dsimp [d]; omega,pow_succ]
    dsimp only [J]
    ring
  have pos : 0 < cubicSliceTest E J c h := by
    rw [e,j]
    simpa only [cubicLineTest,inv_one,one_mul,v,A,B,d,c,mul_comm (v^d) B] using test
  let Q : Cubic ℝ := ⟨E.im, 3*h*E.re, J.im-3*h^2*E.im, c+h*J.re-h^3*E.re⟩
  have normE : ‖E‖=1 := by rw [e]; simp [v,norm_pow,norm_exp_ofReal_mul_I]
  have disc : Q.discr  <  0 := by
    rw [show Q.discr = -27*cubicSliceTest E J c h from
      cubicSliceTest_discriminant E J c h normE]
    exact mul_neg_of_neg_of_pos (by norm_num) pos
  have nonzero : realSlice p v h  ≠  0 := by
    intro hz
    have deriv : derivative^[d] (realSlice p v h)=C L*Q.toPoly :=
      realSlice_normalized_cubic_derivative p v h d L A B der
    rw [hz,iterate_map_zero] at deriv
    have hzQ : Q=0 := (Cubic.toPoly_eq_zero_iff Q).mp
      ((mul_eq_zero.mp deriv.symm).resolve_left (fun h => hL (C_eq_zero.mp h)))
    rw [hzQ] at disc
    change (Cubic.mk (0:ℝ) 0 0 0).discr  <  0 at disc
    norm_num [Cubic.discr] at disc
  apply if_pos
  rw [angle_count_zero_eq]
  exact intersection_bound_of_cubicSliceTest p θ h hn L A B hL der nonzero pos


end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cubicSliceTest_projected_identity (E J : ℂ) (r h : ℝ) (hE : ‖E‖ = 1) :
    E.im^2 * cubicSliceTest E J r h =
      (E.im^2*r + h*E.im*(E*star J).im + 2*h^3*E.re)^2 -
      4*(h^2-E.im*J.im/3)^3 := by
  have unit : E.re^2 + E.im^2 = 1 := by
    have sq := Complex.sq_norm E
    rw [hE, Complex.normSq_apply] at sq
    nlinarith only [sq]
  simp only [cubicSliceTest, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  linear_combination (4*h^4*(E.im*J.im-h^2))*unit

/- If the line does not lose a pair of intersections, the same projected
constant must lie inside the interval dictated by this height. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem projected_bound_of_no_missing_pair (p : ℂ[X]) (hp : p.Monic)
    (hn : 3  ≤  p.natDegree) (hc : IsCentered p) (θ h : ℝ) (E J : ℂ) (r : ℝ)
    (hE : ‖E‖ = 1) (coord : cubicLineTest p 1 θ h = cubicSliceTest E J r h)
    (keep : missingSlicePair p θ h  ≠  1) :
    (E.im^2*r + h*E.im*(E*star J).im + 2*h^3*E.re)^2  ≤  4*(h^2-E.im*J.im/3)^3 := by
  have nonpos : cubicSliceTest E J r h  ≤  0 := by
    apply le_of_not_gt
    intro pos
    exact keep (missingSlicePair_of_cubicLineTest p hp hn hc θ h (coord ▸ pos))
  have scaled := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg E.im) nonpos
  rwa [cubicSliceTest_projected_identity E J r h hE, sub_nonpos] at scaled

/- Closed bounds for the center and radius give one interval containing
every compatible projected constant. A negative upper bound for the cube
argument already forces the loss of a pair. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem projected_interval_conditions (T c u a lo hi ρ : ℝ)
    (necessary : (T+c)^2  ≤  4*u^3) (ha : u  ≤  a)
    (hlo : lo  ≤  c) (hhi : c  ≤  hi) (hr : 0  ≤  ρ) (hρ : 4*a^3  ≤  ρ^2) :
    0  ≤  a ∧ T ∈ Icc (-hi-ρ) (-lo+ρ) := by
  have hu : 0  ≤  u := by
    by_contra! h
    have cu := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h.ne) h
    nlinarith only [necessary, sq_nonneg (T+c), cu]
  have powBound := pow_le_pow_left₀ hu ha 3
  have limit : (T+c)^2  ≤  ρ^2 := necessary.trans ((mul_le_mul_of_nonneg_left powBound (by norm_num)).trans hρ)
  have bound : |T+c|  ≤  ρ := by
    simpa only [abs_of_nonneg hr] using sq_le_sq.mp limit
  have both := abs_le.mp bound
  exact ⟨hu.trans ha, by constructor <;> linarith only [both.1,both.2,hlo,hhi]⟩


end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem source_rotation_pow (θ : ℝ) (n : ℕ) :
    exp ((θ:ℂ)*I)^n = exp (((n:ℝ)*θ:ℝ)*I) := by
  rw [←exp_nat_mul]
  congr 1
  push_cast
  ring


end
end EHP

noncomputable section
open Complex Polynomial

namespace EHP

/- Coordinates of the cubic Hasse derivative of a monic centered sextic,
with the two coefficient phases referred to the original source direction. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sextic_slice_in_phase_coordinates (p : ℂ[X]) (hd : p.natDegree = 6)
    (φ θ h : ℝ) (top : p.coeff 4 = (‖p.coeff 4‖ : ℂ) * exp ((φ:ℂ)*I)) :
    cubicLineTest p 1 θ h = cubicSliceTest
      (exp (((6*θ:ℝ):ℂ)*I))
      (((‖p.coeff 4‖/5:ℝ):ℂ) * exp (((4*θ+φ:ℝ):ℂ)*I))
      ((p.coeff 3 * exp (((3*θ:ℝ):ℂ)*I)).im/20) h := by
  let v := exp ((θ:ℂ)*I)
  let t (j : ℕ) := exp ((((j:ℝ)*θ:ℝ):ℂ)*I)
  have hpow (j : ℕ) : v^j=t j := source_rotation_pow θ j
  have hphase : exp ((φ:ℂ)*I) * t 4 = exp (((4*θ+φ:ℝ):ℂ)*I) := by
    dsimp only [t]
    rw [← exp_add]
    congr 1
    push_cast <;> ring
  have eqJ : 3 * p.coeff 4 / 15 * v^4 =
      ((‖p.coeff 4‖/5:ℝ):ℂ) * exp (((4*θ+φ:ℝ):ℂ)*I) := by
    rw [hpow, ←hphase, Complex.ofReal_div, Complex.ofReal_ofNat]
    conv_lhs => rw [top]
    ring
  have eqR : (p.coeff 3 / 20 * v^3).im =
      (p.coeff 3 * exp (((3*θ:ℝ):ℂ)*I)).im/20 := by
    rw [hpow]
    change (p.coeff 3 / 20 * t 3).im = (p.coeff 3 * t 3).im /20
    rw [show p.coeff 3 / 20 * t 3 = (p.coeff 3 * t 3) * ((1/20:ℝ):ℂ) by push_cast; ring,
      Complex.im_mul_ofReal]
    ring
  simp only [cubicLineTest,hd,show (6-2:ℕ)=4 by decide,show (6-3:ℕ)=3 by decide,
    show Nat.choose 6 2=15 by decide,show Nat.choose 6 3=20 by decide,inv_one,one_mul,
    Nat.cast_ofNat]
  change cubicSliceTest (v^6) (3*p.coeff 4/15*v^4) ((p.coeff 3/20*v^3).im) h = _
  rw [hpow,eqJ,eqR] <;> rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem polar_cubic_height_coordinates (f θ φ : ℝ) :
    let E := exp (((6*θ:ℝ):ℂ)*I)
    let J := (f:ℂ)*exp (((4*θ+φ:ℝ):ℂ)*I)
    E.im = Real.sin (6*θ) ∧ E.re = Real.cos (6*θ) ∧
      J.im = f * Real.sin (4*θ+φ) ∧
      (E*star J).im = f * Real.sin (2*θ-φ) ∧
      (E*star J).re = f * Real.cos (2*θ-φ) := by
  dsimp only
  have hd : 2*θ-φ = 6*θ-(4*θ+φ) := by ring
  rw [hd,Real.sin_sub,Real.cos_sub]
  simp only [Complex.star_def,Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    zero_mul,add_zero,sub_zero,true_and]
  constructor <;> ring

end EHP

namespace EHP.Certificates
namespace FineStrip

/- Index of the sine sample nearest the midpoint. Soundness only uses
the distances to that sample at the two ends of the angular interval. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def center (N l w : ℕ) := ((2*l+w)*512+N)/(2*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def gap (a b : ℕ) := (a-b)+(b-a)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def reach (N l w k : ℕ) := max (gap (512*l) (N*k)) (gap (512*(l+w)) (N*k))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def padding (N e : ℕ) := 3 + 2816*e/(7*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sinBox (N l w : ℕ) : IntSpan :=
  let k := center N l w
  let p : ℤ := padding N (reach N l w k)
  let v := QuinticSineGrid.sample QuinticPaired.quarter k
  ⟨max (-65536) (v-p), min 65536 (v+p)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cast_gap (a b : ℕ) : |(a:ℝ)-(b:ℝ)|=(gap a b:ℝ) := by
  rcases le_total b a with h|h
  · simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (b:ℝ) ≤ a by exact_mod_cast h))]
  · rw [abs_sub_comm]
    simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast h))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem endpoint_distance (N j k : ℕ) (hN : 0 < N) :
    |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| =
      (gap (512*j) (N*k):ℝ)*(Real.pi/(512*(N:ℝ))) := by
  rw [←cast_gap,←abs_of_nonneg (by positivity : 0 ≤ Real.pi/(512*(N:ℝ))),←abs_mul]
  congr 1
  unfold QuinticSineGrid.angle
  push_cast
  field_simp

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem pad_ge (N e : ℕ) (hN : 0 < N) :
    2+65536*((e:ℝ)*(Real.pi/(512*(N:ℝ))))  ≤  (padding N e:ℝ) := by
  have hd : 0 < 7*N := by omega
  have hmod := Nat.mod_lt (2816*e) hd
  have heq := Nat.mod_add_div (2816*e) (7*N)
  have hint : 2816*e ≤ (7*N)*(2816*e/(7*N)+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hrat : (2816:ℝ)*e  ≤  (7*(N:ℝ))*((2816*e/(7*N):ℕ)+1) := by exact_mod_cast hint
  have hπ : Real.pi  ≤  22/7 := by linarith only [Real.pi_lt_d4]
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg e : 0 ≤ (e:ℝ))
  simp only [padding,Nat.cast_add,Nat.cast_ofNat]
  field_simp [hN'.ne']
  nlinarith only [hrat,hh]

/- A rational enclosure for sine on the entire closed cell in units of π/N. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sinBox_mem (N l w : ℕ) (hN : 0 < N) (t : ℝ)
    (hl : (l:ℝ)*(Real.pi/N) ≤ t) (hu : t ≤ ((l+w:ℕ):ℝ)*(Real.pi/N)) :
    (sinBox N l w).Contains (65536*Real.sin t) := by
  let k := center N l w
  let e := reach N l w k
  let d := (e:ℝ)*(Real.pi/(512*(N:ℝ)))
  have dist (j : ℕ) (le : gap (512*j) (N*k) ≤ e) :
      |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| ≤ d := by
    rw [endpoint_distance N j k hN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  have L := (abs_le.mp (dist l (le_max_left ..))).1
  have U := (abs_le.mp (dist (l+w) (le_max_right ..))).2
  have hd : |t-QuinticSineGrid.angle k| ≤ d := abs_le.mpr ⟨by linarith only [hl,L],by linarith only [hu,U]⟩
  have hsin := (Real.abs_sin_sub_sin_le t (QuinticSineGrid.angle k)).trans hd
  have old := QuinticSineGrid.sample_correct _ QuinticPaired.quarter_valid k
  have near := abs_le.mp hsin
  have sample := abs_le.mp old
  have pad : 2+65536*d ≤ (padding N e:ℝ) := pad_ge N e hN
  have lower := Real.neg_one_le_sin t
  have upper := Real.sin_le_one t
  change ((max (-65536) (QuinticSineGrid.sample QuinticPaired.quarter k-(padding N e:ℤ)):ℤ):ℝ) ≤ _ ∧
    _ ≤ ((min 65536 (QuinticSineGrid.sample QuinticPaired.quarter k+(padding N e:ℤ)):ℤ):ℝ)
  push_cast
  constructor
  · apply max_le <;> linarith only [near.1,sample.1,pad,lower]
  · apply le_min <;> linarith only [near.2,sample.2,pad,upper]

end FineStrip
end EHP.Certificates



namespace EHP.Certificates.FineStrip

/- A point of maximum or minimum sine has angle sπ/2 + 2kπ.
Use the last such point at or before the right endpoint. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasPeak (N l w : ℕ) (s : ℤ) : Bool :=
  let m := 4*(N:ℤ)
  let off := s*N
  decide (2*(l:ℤ)  ≤  m*((2*((l+w:ℕ):ℤ)-off)/m)+off)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sineRange (N l w : ℕ) : IntSpan :=
  let a := sinBox N l 0
  let b := sinBox N (l+w) 0
  ⟨if hasPeak N l w (-1) then -65536 else min a.lo b.lo,
   if hasPeak N l w 1 then 65536 else max a.hi b.hi⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem hasPeak_of_mem (N l w : ℕ) (hN : 0 < N) (s k : ℤ)
    (ht : (s:ℝ)*Real.pi/2 + (k:ℝ)*(2*Real.pi) ∈
      Set.Icc ((l:ℝ)*(Real.pi/N)) (((l+w:ℕ):ℝ)*(Real.pi/N))) : hasPeak N l w s=true := by
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have step : 0 < Real.pi/(N:ℝ) := div_pos Real.pi_pos hNr
  have coord : (s:ℝ)*Real.pi/2 + (k:ℝ)*(2*Real.pi) =
      ((4*(N:ℝ)*k+s*N)/2)*(Real.pi/N) := by field_simp; ring
  rw [coord] at ht
  have a := (mul_le_mul_iff_left₀ step).mp ht.1
  have b := (mul_le_mul_iff_left₀ step).mp ht.2
  have low : 2*(l:ℤ) ≤ 4*(N:ℤ)*k+s*N := by
    exact_mod_cast (show 2*(l:ℝ) ≤ 4*(N:ℝ)*k+s*N by linarith only [a])
  have high : 4*(N:ℤ)*k+s*N ≤ 2*((l+w:ℕ):ℤ) := by
    exact_mod_cast (show 4*(N:ℝ)*k+s*N ≤ 2*((l+w:ℕ):ℝ) by linarith only [b])
  have mpos : 0 < 4*(N:ℤ) := by exact_mod_cast (show 0 < 4*N by omega)
  have divBound : k  ≤  (2*((l+w:ℕ):ℤ)-s*N)/(4*N) := by
    apply (Int.le_ediv_iff_mul_le mpos).mpr
    rw [mul_comm k]
    omega
  apply decide_eq_true
  exact low.trans (add_le_add_left (mul_le_mul_of_nonneg_left divBound mpos.le) _)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem sine_lower (a b t : ℝ) (ht : t∈Set.Icc a b)
    (avoids : ∀ z∈Set.Icc a b, Real.sin z ≠  -1) :
    min (Real.sin a) (Real.sin b)  ≤  Real.sin t := by
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht⟩ Real.continuous_sin.continuousOn
  apply le_trans _ (hmin ht)
  rcases eq_or_lt_of_le hz.1 with h|ha
  · rw [←h]; exact min_le_left .. 
  rcases eq_or_lt_of_le hz.2 with h|hb
  · rw [h]; exact min_le_right ..
  have zero := (hmin.isLocalMin (Icc_mem_nhds ha hb)).hasDerivAt_eq_zero (Real.hasDerivAt_sin z)
  rcases Real.cos_eq_zero_iff_sin_eq.mp zero with one|neg
  · rw [one]; exact (min_le_left ..).trans (Real.sin_le_one a)
  · exact (avoids z hz neg).elim

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem sine_upper (a b t : ℝ) (ht : t∈Set.Icc a b)
    (avoids : ∀ z∈Set.Icc a b, Real.sin z ≠ 1) :
    Real.sin t  ≤  max (Real.sin a) (Real.sin b) := by
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ Real.continuous_sin.continuousOn
  apply le_trans (hmax ht)
  rcases eq_or_lt_of_le hz.1 with h|ha
  · rw [←h]; exact le_max_left ..
  rcases eq_or_lt_of_le hz.2 with h|hb
  · rw [h]; exact le_max_right ..
  have zero := (hmax.isLocalMax (Icc_mem_nhds ha hb)).hasDerivAt_eq_zero (Real.hasDerivAt_sin z)
  rcases Real.cos_eq_zero_iff_sin_eq.mp zero with one|neg
  · exact (avoids z hz one).elim
  · rw [neg]; exact (Real.neg_one_le_sin a).trans (le_max_left ..)

/- Except where an actual extremum lies in the interval, the two endpoint
enclosures suffice, independently of the width of the angle box. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sineRange_mem (N l w : ℕ) (hN : 0 < N) (t : ℝ)
    (hl : (l:ℝ)*(Real.pi/N) ≤ t) (hu : t ≤ ((l+w:ℕ):ℝ)*(Real.pi/N)) :
    (sineRange N l w).Contains (65536*Real.sin t) := by
  let a := (l:ℝ)*(Real.pi/N)
  let b := ((l+w:ℕ):ℝ)*(Real.pi/N)
  have left := sinBox_mem N l 0 hN a le_rfl (by simp [a])
  have right := sinBox_mem N (l+w) 0 hN b le_rfl (by simp [b])
  constructor
  · change ((if hasPeak N l w (-1) then (-65536:ℤ) else min _ _ : ℤ):ℝ)  ≤  _
    split_ifs with peak
    · push_cast; linarith only [Real.neg_one_le_sin t]
    · push_cast
      have h := sine_lower a b t ⟨hl,hu⟩ (by
        intro z hz eq
        obtain ⟨k,hk⟩ := Real.sin_eq_neg_one_iff.mp eq
        apply peak
        apply hasPeak_of_mem N l w hN (-1) k
        simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,neg_div,hk] using hz)
      have lower := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 65536)
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 65536)] at lower
      exact (min_le_min left.1 right.1).trans lower
  · change _  ≤  ((if hasPeak N l w 1 then (65536:ℤ) else max _ _ : ℤ):ℝ)
    split_ifs with peak
    · push_cast; linarith only [Real.sin_le_one t]
    · push_cast
      have h := sine_upper a b t ⟨hl,hu⟩ (by
        intro z hz eq
        obtain ⟨k,hk⟩ := Real.sin_eq_one_iff.mp eq
        apply peak
        apply hasPeak_of_mem N l w hN 1 k
        simpa only [Int.cast_one,one_mul,hk] using hz)
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 65536)).trans (by
        rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 65536)]
        exact max_le_max left.2 right.2)

end EHP.Certificates.FineStrip

namespace EHP.Certificates
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
structure CubicHeightColumn where
  den : ℕ
  y : IntSpan
  x : IntSpan
  j : IntSpan
  s : IntSpan
  k : IntSpan
  r : IntSpan


end
end EHP.Certificates

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
open EHP.Certificates
structure CubicHeightEnclosure (c : CubicHeightColumn) (E J : ℂ) (r : ℝ) : Prop where
  y : c.y.Contains (c.den*E.im)
  x : c.x.Contains (c.den*E.re)
  j : c.j.Contains (c.den*J.im)
  s : c.s.Contains (c.den*(E*star J).im)
  k : c.k.Contains (c.den*(E*star J).re)
  rmag : c.r.Contains (c.den * |r|)


end
end EHP

namespace EHP.Certificates.SexticCubic
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def angleCell (N start width : ℕ) : Set ℝ :=
  Icc ((start:ℝ)*(Real.pi/N)) (((start+width:ℕ):ℝ)*(Real.pi/N))


end
end EHP.Certificates.SexticCubic


namespace EHP.Certificates.IntervalOverlap

/- Merge two lists of endpoints. The structural recursion bound allows
the Lean kernel to evaluate this operation on numerical certificates. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def mergeEndpoints : ℕ → List ℤ → List ℤ → List ℤ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | k+1, x::xs, y::ys =>
    if x  ≤  y then x :: mergeEndpoints k xs (y::ys)
    else y :: mergeEndpoints k (x::xs) ys

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem mergeEndpoints_count (f : ℤ → Bool) (fuel : ℕ) (xs ys : List ℤ) :
    (mergeEndpoints fuel xs ys).countP f = xs.countP f + ys.countP f := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeEndpoints]
  | succ k ih =>
    cases xs with
    | nil => simp [mergeEndpoints]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeEndpoints]
      | cons y ys =>
        simp only [mergeEndpoints]
        split <;> simp only [List.countP_cons, ih] <;> omega

/- The overlap argument only requires preservation of the endpoints.
The sort uses one binary subdivision per recursion level. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sortEndpointLevels : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | k+1, x::y::tail =>
    let xs := x::y::tail
    let m := xs.length / 2
    mergeEndpoints xs.length (sortEndpointLevels k (xs.take m))
      (sortEndpointLevels k (xs.drop m))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sortEndpointLevels_count (f : ℤ → Bool) (depth : ℕ) (xs : List ℤ) :
    (sortEndpointLevels depth xs).countP f = xs.countP f := by
  induction depth generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y tail =>
        simp only [sortEndpointLevels, mergeEndpoints_count, ih, ←List.countP_append,
          List.take_append_drop]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sortedEndpoints (xs : List ℤ) : List ℤ := sortEndpointLevels (xs.length.log2+1) xs

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sortedEndpoints_count (f : ℤ → Bool) (xs : List ℤ) :
    (sortedEndpoints xs).countP f = xs.countP f := sortEndpointLevels_count f _ xs

end EHP.Certificates.IntervalOverlap


namespace EHP.Certificates.IntervalOverlap

/- An ending strictly before a starting point makes the two events
disjoint even when closed intervals share other endpoints. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def earlier : List ℤ → List ℤ → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => decide (b < a) && earlier as bs

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def check (k : ℕ) (xs : List IntSpan) : Bool :=
  if xs.length  ≤  k then true else
    let starts := sortedEndpoints (xs.map IntSpan.lo)
    let ends := sortedEndpoints (xs.map IntSpan.hi)
    xs.all (fun s => decide (s.lo ≤ s.hi)) && earlier (starts.drop k) ends

noncomputable def active (t : ℝ) (s : IntSpan) : Bool :=
  decide ((s.lo:ℝ) ≤ t) && decide (t ≤ (s.hi:ℝ))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem active_iff (t : ℝ) (s : IntSpan) : active t s = true ↔ s.Contains t := by
  simp [active, IntSpan.Contains]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem earlier_count (t : ℝ) (starts ends : List ℤ)
    (ok : earlier starts ends = true) :
    starts.countP (fun a : ℤ => decide ((a:ℝ) ≤ t))  ≤ 
      ends.countP (fun b : ℤ => decide ((b:ℝ) < t)) := by
  induction starts generalizing ends with
  | nil => simp
  | cons a starts ih =>
    cases ends with
    | nil => simp [earlier] at ok
    | cons b ends =>
      obtain ⟨lt,tail⟩ := Bool.and_eq_true_iff.mp ok
      have lt' : (b:ℝ) < (a:ℝ) := by exact_mod_cast of_decide_eq_true lt
      have rest := ih ends tail
      simp only [List.countP_cons]
      by_cases ha : (a:ℝ) ≤ t
      · simpa only [ha, lt'.trans_le ha, decide_true, if_true, Nat.add_le_add_iff_right] using rest
      · by_cases hb : (b:ℝ) < t <;>
          simp only [ha, hb, decide_true, decide_false, Bool.false_eq_true,
            if_true, if_false, Nat.add_zero] <;> omega

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem one_balance (t : ℝ) (s : IntSpan) (hs : s.lo  ≤  s.hi) :
    (if active t s then 1 else 0 : ℕ) + (if decide ((s.hi:ℝ) < t) then 1 else 0) =
      (if decide ((s.lo:ℝ) ≤ t) then 1 else 0) := by
  have order : (s.lo:ℝ)  ≤  (s.hi:ℝ) := by exact_mod_cast hs
  by_cases started : (s.lo:ℝ)  ≤  t
  · by_cases ended : (s.hi:ℝ)  <  t
    · simp [active, started, ended, not_le.mpr ended]
    · simp [active, started, ended, le_of_not_gt ended]
  · have survives : ¬ (s.hi:ℝ)  <  t := fun h => started (order.trans h.le)
    simp [active, started, survives]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem balance (t : ℝ) (xs : List IntSpan)
    (ok : xs.all (fun s => decide (s.lo ≤ s.hi)) = true) :
    xs.countP (active t) + (xs.map IntSpan.hi).countP (fun b : ℤ => decide ((b:ℝ) < t)) =
      (xs.map IntSpan.lo).countP (fun a : ℤ => decide ((a:ℝ) ≤ t)) := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    have both := Bool.and_eq_true_iff.mp ok
    have rest := ih both.2
    have step := one_balance t s (of_decide_eq_true both.1)
    simp only [List.map_cons, List.countP_cons]
    omega

/- No real parameter belongs to more than k of these closed intervals.
Sorting supplies a matching of all but k starting points to earlier ends.
Only the permutation property of the two sorted lists is used. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem count_le (k : ℕ) (xs : List IntSpan) (ok : check k xs = true) (t : ℝ) :
    xs.countP (active t)  ≤  k := by
  by_cases short : xs.length  ≤  k
  · exact List.countP_le_length.trans short
  rw [check, if_neg short] at ok
  let a := sortedEndpoints (xs.map IntSpan.lo)
  let b := sortedEndpoints (xs.map IntSpan.hi)
  let start (u : ℤ) := decide ((u:ℝ) ≤ t)
  let stop (u : ℤ) := decide ((u:ℝ) < t)
  obtain ⟨valid,hmatch⟩ := Bool.and_eq_true_iff.mp ok
  have counted := balance t xs valid
  have sa : a.countP start = (xs.map IntSpan.lo).countP start :=
    sortedEndpoints_count start _
  have sb : b.countP stop = (xs.map IntSpan.hi).countP stop :=
    sortedEndpoints_count stop _
  have tail : (a.drop k).countP start  ≤  b.countP stop := earlier_count t _ _ hmatch
  have head : (a.take k).countP start  ≤  k := List.countP_le_length.trans (List.length_take_le k a)
  have parts : (a.take k).countP start + (a.drop k).countP start = a.countP start := by
    rw [← List.countP_append, List.take_append_drop]
  change xs.countP (active t) + (xs.map IntSpan.hi).countP stop =
    (xs.map IntSpan.lo).countP start at counted
  omega

end EHP.Certificates.IntervalOverlap

noncomputable section

open Polynomial Finset Set
open scoped ENNReal
open EHP.Certificates

namespace EHP.Certificates.IntervalOverlap

/- The possible values of a common parameter at the two signs of each
height. An empty window rules out that sign throughout the height cell. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def signedWindows (pos neg : ℕ → Option IntSpan) : ℕ → List IntSpan
  | 0 => []
  | j+1 => (pos j).toList ++ ((neg j).toList ++ signedWindows pos neg j)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def excluded (T : ℝ) (o : Option IntSpan) : ℕ :=
  if o.any (active T) then 0 else 1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem excluded_count (T : ℝ) (o : Option IntSpan) :
    excluded T o + o.toList.countP (active T) = 1 := by
  cases o with
  | none => rfl
  | some s =>
    cases hit : active T s <;> simp [excluded, List.countP_cons, hit]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signed_excluded_count (T : ℝ) (pos neg : ℕ → Option IntSpan) (H : ℕ) :
    (∑ j ∈ range H, (excluded T (pos j) + excluded T (neg j))) +
      (signedWindows pos neg H).countP (active T) = 2*H := by
  induction H with
  | zero => simp [signedWindows]
  | succ j ih =>
    rw [sum_range_succ, signedWindows, List.countP_append, List.countP_append]
    have hpos := excluded_count T (pos j)
    have hneg := excluded_count T (neg j)
    omega

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem excluded_le (T : ℝ) (o : Option IntSpan) (v : ℝ≥0∞)
    (necessary : v  ≠  1 → o.any (active T) = true) :
    (excluded T o : ℝ≥0∞)  ≤  v := by
  by_cases h : o.any (active T) = true
  · simp [excluded, h]
  · have equal : v = 1 := by
      by_contra ne
      exact h (necessary ne)
    simp [excluded, h, equal]


end EHP.Certificates.IntervalOverlap


open Set Complex Polynomial
open EHP.Certificates.IntervalOverlap

namespace EHP.Certificates.CubicHeightColumn

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def cubeUpper (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : ℤ :=
  3*(c.den:ℤ)^2*t.square.hi - (H:ℤ)^2*(c.y.mul c.j).lo

/- The projected constant is measured in units of 1/(D² H³), where D
is the coordinate denominator. In these units the center uses no division. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def centerSpan (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : IntSpan :=
  (IntSpan.scale (H^2) (t.mul (c.y.mul c.s))).add
    (IntSpan.scale (2*c.den) ((t.mul t.square).mul c.x))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def cubeRadius (D : ℕ) (a : ℤ) : ℕ :=
  Nat.sqrt (4*a.toNat^3/(27*D^2))+1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def parameterWindow (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : Option IntSpan :=
  let a := c.cubeUpper H t
  let s := c.centerSpan H t
  let R : ℤ := cubeRadius c.den a
  if a  <  0 then none else some ⟨-s.hi-R, -s.lo+R⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cubeRadius_bound (D : ℕ) (hd : 0 < D) (a : ℤ) (ha : 0 ≤ a) :
    4*(a:ℝ)^3  ≤  (27*(D:ℝ)^2)*(cubeRadius D a:ℝ)^2 := by
  have den : 0 < 27*D^2 := by positivity
  have bound : 4*a.toNat^3  <  (cubeRadius D a)^2*(27*D^2) :=
    (Nat.div_lt_iff_lt_mul den).mp (Nat.lt_succ_sqrt' _)
  have realbound : (4:ℝ)*(a.toNat:ℝ)^3  ≤  (cubeRadius D a:ℝ)^2*(27*(D:ℝ)^2) := by
    exact_mod_cast bound.le
  have cast : (a.toNat:ℝ)=(a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha
  simpa only [cast,mul_comm ((cubeRadius D a:ℝ)^2)] using realbound

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem column_bounds (c : CubicHeightColumn) (H : ℕ) (t : IntSpan)
    (E J : ℂ) (r h : ℝ) (enc : CubicHeightEnclosure c E J r)
    (height : t.Contains ((H:ℝ)*h)) :
    3*(c.den:ℝ)^2*H^2*(h^2-E.im*J.im/3)  ≤  (c.cubeUpper H t:ℝ) ∧
    (c.centerSpan H t).Contains
      ((c.den:ℝ)^2*H^3*(h*E.im*(E*star J).im+2*h^3*E.re)) := by
  have t₂ := IntSpan.square_mem height
  have prod := IntSpan.mul_mem enc.y enc.j
  constructor
  · have a := mul_le_mul_of_nonneg_left t₂.2 (show 0 ≤ 3*(c.den:ℝ)^2 by positivity)
    have b := mul_le_mul_of_nonneg_left prod.1 (show 0 ≤ (H:ℝ)^2 by positivity)
    unfold cubeUpper
    push_cast
    linarith only [a,b]
  · have main := IntSpan.add_mem
      (IntSpan.scale_mem (H^2) (IntSpan.mul_mem height (IntSpan.mul_mem enc.y enc.s)))
      (IntSpan.scale_mem (2*c.den) (IntSpan.mul_mem (IntSpan.mul_mem height t₂) enc.x))
    unfold centerSpan
    convert main using 1 <;> push_cast <;> ring

/- A height at which the slice could still contain the full number of real
intersections gives a closed interval containing the same scalar T as every
other such height at that direction. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem parameterWindow_necessary (c : CubicHeightColumn) (hD : 0 < c.den)
    (H : ℕ) (t : IntSpan) (p : ℂ[X]) (hp : p.Monic)
    (hn : 3  ≤  p.natDegree) (hc : IsCentered p) (θ h : ℝ) (E J : ℂ) (r : ℝ)
    (hE : ‖E‖=1) (coord : cubicLineTest p 1 θ h = cubicSliceTest E J r h)
    (enc : CubicHeightEnclosure c E J r) (height : t.Contains ((H:ℝ)*h))
    (keep : missingSlicePair p θ h  ≠  1) :
    (c.parameterWindow H t).any (active ((c.den:ℝ)^2*H^3*(E.im^2*r))) = true := by
  let T := (c.den:ℝ)^2*H^3*(E.im^2*r)
  let C := (c.den:ℝ)^2*H^3*(h*E.im*(E*star J).im+2*h^3*E.re)
  let U := 3*(c.den:ℝ)^2*H^2*(h^2-E.im*J.im/3)
  let A := c.cubeUpper H t
  let S := c.centerSpan H t
  let R := cubeRadius c.den A
  obtain ⟨upper,center⟩ := column_bounds c H t E J r h enc height
  have hfactor : 0  <  27*(c.den:ℝ)^2 := by positivity
  have raw := projected_bound_of_no_missing_pair p hp hn hc θ h E J r hE coord keep
  have inequality : 27*(c.den:ℝ)^2*(T+C)^2  ≤  4*U^3 := by
    have hmul := mul_le_mul_of_nonneg_left raw (show 0 ≤ 27*(c.den:ℝ)^6*H^6 by positivity)
    dsimp only [T,C,U]
    nlinarith only [hmul]
  have hU : 0  ≤  U := by
    by_contra! neg
    have neg₃ := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero neg.ne) neg
    nlinarith only [neg₃, inequality, mul_nonneg hfactor.le (sq_nonneg (T+C))]
  have hA : 0 ≤ A := by exact_mod_cast (hU.trans upper : 0 ≤ (A:ℝ))
  have cube := pow_le_pow_left₀ hU upper 3
  have hsq : (T+C)^2  ≤  (R:ℝ)^2 := by
    apply (mul_le_mul_iff_right₀ hfactor).mp
    exact inequality.trans ((mul_le_mul_of_nonneg_left cube (by norm_num)).trans
      (cubeRadius_bound c.den hD A hA))
  have radius : |T+C|  ≤  (R:ℝ) :=
    (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (Nat.cast_nonneg R))
  have shiftLo : (S.lo:ℝ)  ≤  C := center.1
  have shiftHi : C  ≤  (S.hi:ℝ) := center.2
  change (if A  <  0 then none else some (⟨-S.hi-(R:ℤ),-S.lo+(R:ℤ)⟩:IntSpan)).any (active T) = true
  rw [if_neg (not_lt.mpr hA)]
  apply (active_iff ..).mpr
  unfold IntSpan.Contains
  push_cast
  obtain ⟨l,u⟩ := abs_le.mp radius
  constructor <;> linarith only [l,u,shiftLo,shiftHi]

/- The height index is nonnegative. Its reflection supplies the corresponding
interval on the other side of the source line through the origin. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def gridHeight (j : ℕ) : IntSpan := ⟨j,(j:ℤ)+1⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def windowRow (c : CubicHeightColumn) (H cap : ℕ) : List IntSpan :=
  signedWindows (fun j => c.parameterWindow H (gridHeight j))
    (fun j => c.parameterWindow H (gridHeight j).neg) cap


end EHP.Certificates.CubicHeightColumn

noncomputable section
open Complex Polynomial Set
open EHP.Certificates EHP.Certificates.FineStrip EHP.Certificates.SexticCubic

namespace EHP.Certificates.SexticWindows

/- The last interval bounds the modulus of the projected coefficient at
order three. The signed-window test only reads the first five coordinates. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def column (N i a w : ℕ) (fourth : IntSpan) (rbound : ℕ) : CubicHeightColumn :=
  let f (l v : ℕ) := IntSpan.scale 4 (fourth.mul (sineRange N l v))
  let diff := 2*i+2*N-a-w
  ⟨20000*65536, IntSpan.scale 20000 (sineRange N (6*i) 6),
    IntSpan.scale 20000 (sineRange N (6*i+N/2) 6),
    f (4*i+a) (4+w), f diff (2+w), f (diff+N/2) (2+w), ⟨0,(20000*65536:ℤ)*rbound⟩⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem halfShift (N l w : ℕ) (hn : 0 < N) (heven : 2*(N/2)=N) (t : ℝ)
    (ht : t ∈ angleCell N l w) :
    (sineRange N (l+N/2) w).Contains (65536*Real.cos t) := by
  let s := Real.pi/N
  have period : (N:ℝ)*s = Real.pi := by dsimp [s]; field_simp
  have half : ((N/2:ℕ):ℝ)*s = Real.pi/2 := by
    have h : 2*((N/2:ℕ):ℝ)=(N:ℝ) := by exact_mod_cast heven
    nlinarith only [congrArg (fun x:ℝ => x*s) h, period]
  have shifted : t+Real.pi/2 ∈ angleCell N (l+N/2) w := by
    change (l:ℝ)*s  ≤  t ∧ t  ≤  ((l+w:ℕ):ℝ)*s at ht
    change ((l+N/2:ℕ):ℝ)*s  ≤  _ ∧ _  ≤  ((l+N/2+w:ℕ):ℝ)*s
    push_cast at ht ⊢
    constructor <;> linarith only [ht.1,ht.2,half]
  simpa only [Real.sin_add_pi_div_two] using
    sineRange_mem N (l+N/2) w hn _ shifted.1 shifted.2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem column_encloses (N i a w : ℕ) (hN : 0 < N) (heven : 2*(N/2)=N)
    (endphase : a+w ≤ 2*N) (fourth : IntSpan) (rbound : ℕ) (f r θ φ : ℝ)
    (hf : fourth.Contains (1000*f)) (hr : |r| ≤ rbound)
    (t : θ ∈ angleCell N i 1) (phase : φ ∈ angleCell N a w) :
    CubicHeightEnclosure (column N i a w fourth rbound)
      (exp (((6*θ:ℝ):ℂ)*I)) (((f/5:ℝ):ℂ)*exp (((4*θ+φ:ℝ):ℂ)*I)) r := by
  let s := Real.pi/N
  have period : (N:ℝ)*s=Real.pi := by dsimp [s]; field_simp
  have left : a  ≤  2*i+2*N := by omega
  have right : w  ≤  2*i+2*N-a := by omega
  have cut : ((2*i+2*N-a-w:ℕ):ℝ)=2*(i:ℝ)+2*N-a-w := by
    push_cast [Nat.cast_sub right, Nat.cast_sub left]
    ring
  change (i:ℝ)*s  ≤  θ ∧ θ  ≤  ((i+1:ℕ):ℝ)*s at t
  change (a:ℝ)*s  ≤  φ ∧ φ  ≤  ((a+w:ℕ):ℝ)*s at phase
  push_cast at t phase
  have lead : 6*θ ∈ angleCell N (6*i) 6 := by
    change ((6*i:ℕ):ℝ)*s  ≤  _ ∧ _  ≤  ((6*i+6:ℕ):ℝ)*s
    push_cast
    constructor <;> linarith only [t.1,t.2]
  have mid : 4*θ+φ ∈ angleCell N (4*i+a) (4+w) := by
    change ((4*i+a:ℕ):ℝ)*s  ≤  _ ∧ _  ≤  ((4*i+a+(4+w):ℕ):ℝ)*s
    push_cast
    constructor <;> linarith only [t.1,t.2,phase.1,phase.2]
  have last : 2*θ-φ+2*Real.pi ∈ angleCell N (2*i+2*N-a-w) (2+w) := by
    change ((2*i+2*N-a-w:ℕ):ℝ)*s  ≤  _ ∧ _  ≤  ((2*i+2*N-a-w+(2+w):ℕ):ℝ)*s
    rw [Nat.cast_add,cut]
    push_cast
    constructor <;> linarith only [t.1,t.2,phase.1,phase.2,period]
  have sy := sineRange_mem _ _ _ hN _ lead.1 lead.2
  have sx := halfShift _ _ _ hN heven _ lead
  have sj := sineRange_mem _ _ _ hN _ mid.1 mid.2
  have ss := sineRange_mem _ _ _ hN _ last.1 last.2
  have sk := halfShift _ _ _ hN heven _ last
  simp only [Real.sin_add_two_pi,Real.cos_add_two_pi] at ss sk
  obtain ⟨y,x,j,b,k⟩ := EHP.polar_cubic_height_coordinates (f/5) θ φ
  constructor
  · rw [y]; convert IntSpan.scale_mem 20000 sy using 1 <;> norm_num [column] <;> ring
  · rw [x]; convert IntSpan.scale_mem 20000 sx using 1 <;> norm_num [column] <;> ring
  · rw [j]; convert IntSpan.scale_mem 4 (IntSpan.mul_mem hf sj) using 1 <;> norm_num [column] <;> ring
  · rw [b]; convert IntSpan.scale_mem 4 (IntSpan.mul_mem hf ss) using 1 <;> norm_num [column] <;> ring
  · rw [k]; convert IntSpan.scale_mem 4 (IntSpan.mul_mem hf sk) using 1 <;> norm_num [column] <;> ring
  · simp only [column, IntSpan.Contains, Int.cast_zero, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left hr (by norm_num)⟩

/- Every source direction has the required enclosure, without any upper
bound on the modulus of the third coefficient. Its magnitude is absorbed
by rbound and is absent from the overlap checks. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem polynomial_column (N i a w : ℕ) (hN : 0 < N) (heven : 2*(N/2)=N)
    (endphase : a+w ≤ 2*N) (fourth : IntSpan) (p : ℂ[X]) (hd : p.natDegree=6)
    (φ θ : ℝ) (top : p.coeff 4=(‖p.coeff 4‖:ℂ)*exp ((φ:ℂ)*I))
    (hf : fourth.Contains (1000*‖p.coeff 4‖)) (t : θ ∈ angleCell N i 1)
    (phase : φ ∈ angleCell N a w) :
    ∃ E J : ℂ, ∃ r : ℝ, ‖E‖=1 ∧
      CubicHeightEnclosure (column N i a w fourth ⌈‖p.coeff 3‖⌉₊) E J r ∧
      ∀ h : ℝ, cubicLineTest p 1 θ h = cubicSliceTest E J r h := by
  let unit := exp (((3*θ:ℝ):ℂ)*I)
  let r := (p.coeff 3 * unit).im/20
  have norm_unit : ‖unit‖=1 := norm_exp_ofReal_mul_I _
  have hr : |r|  ≤  (⌈‖p.coeff 3‖⌉₊:ℝ) := by
    have bound := abs_im_le_norm (p.coeff 3 * unit)
    rw [norm_mul, norm_unit, mul_one] at bound
    rw [show |r|=|(p.coeff 3*unit).im|/20 by simp [r,abs_div]]
    linarith only [bound, norm_nonneg (p.coeff 3), Nat.le_ceil ‖p.coeff 3‖]
  exact ⟨_,_,r, norm_exp_ofReal_mul_I _,
    column_encloses N i a w hN heven endphase fourth _ _ r θ φ hf hr t phase,
    fun h => sextic_slice_in_phase_coordinates p hd φ θ h top⟩

end EHP.Certificates.SexticWindows


namespace EHP.Certificates.QuinticPaired

structure Band where
  lo : ℕ
  hi : ℕ
  deriving Inhabited

structure Column where
  slopeEnd : ℕ
  bands : List Band
  deriving Inhabited

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Cubic.eval (p : Cubic) (t : ℤ) : ℤ := p.a+t*(p.b+t*(p.c+t*p.d))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Cubic.deriv (p : Cubic) (t : ℤ) : ℤ := p.b+t*(2*p.c+3*p.d*t)

/- The four Bernstein coefficients multiplied by three. The polynomial's
argument is the square of the height in grid units. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Cubic.positive (p : Cubic) (w : Band) : Bool :=
  let l : ℤ := (w.lo:ℤ)^2
  let r : ℤ := (w.hi:ℤ)^2
  let v := 3*p.eval l
  let u := 3*p.eval r
  decide (0 < v ∧ 0 < v+(r-l)*p.deriv l ∧ 0 < u-(r-l)*p.deriv r ∧ 0 < u)

structure Vertex where
  poly : Cubic
  slopeLo : ℤ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def scale : ℤ := 27*65536^4*60000

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def vertex (samples : ℕ→ℤ) (i k : ℕ) : Vertex :=
  let y := QuinticSineGrid.span samples (5*k+2*i)
  let j := QuinticSineGrid.span samples (3*k+2*i)
  let z := QuinticSineGrid.span samples (2*k)
  let c := QuinticSineGrid.span samples (2*k+256)
  let j₂ := j.square
  let a₀ := 4*60000*(y.mul (j.mul j₂)).lo-12*27*65536^4
  let a₁ := 9*65536^2*60000*(3*z.square.lo-4*j₂.hi)-30*27*65536^4
  let a₂ := 4*27*65536^3*60000*c.lo-5*27*65536^4
  ⟨⟨a₀*512^6,a₁*512^4,a₂*512^2,-4*scale⟩,(y.mul j).lo⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def vertices (samples : ℕ→ℤ) (i k : ℕ) : List Vertex :=
  [vertex samples i k,vertex samples (i+1) k,vertex samples i (k+1),vertex samples (i+1) (k+1)]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Vertex.slopeCheck (v : Vertex) (m : ℕ) : Bool :=
  decide (7500*65536^2*(m:ℤ)^2  <  512^2*(2500*v.slopeLo-65536^2))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def bandsCheck (vs : List Vertex) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws =>
    decide (prev ≤ w.lo ∧ w.lo < w.hi) && vs.all (fun v=>v.poly.positive w) && bandsCheck vs w.hi ws

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def columnCheck (samples : ℕ→ℤ) (i k : ℕ) (c : Column) : Bool :=
  let vs := vertices samples i k
  (c.slopeEnd==0 || vs.all (fun v=>v.slopeCheck c.slopeEnd)) && bandsCheck vs 0 c.bands

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def blockCheck (samples : ℕ→ℤ) (i k : ℕ) : List Column → Bool
  | [] => true
  | c :: cs => columnCheck samples i k c && blockCheck samples i (k+1) cs

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def bandUnits (ws : List Band) := (ws.map (fun w=>w.hi-w.lo)).sum
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def columnUnits (c : Column) := c.slopeEnd + bandUnits c.bands
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def blockUnits (cs : List Column) := (cs.map columnUnits).sum

/- Each leaf checks adjacent angular columns; joins concatenate contiguous
segments and add their independently certified amounts of area. -/
inductive Segment (samples : ℕ→ℤ) (i : ℕ) : ℕ→ℕ→ℕ→Prop where
  | checked (k n u : ℕ) (cs : List Column) (ok : blockCheck samples i k cs=true)
      (endpoint : k+cs.length=n) (width : blockUnits cs=u) : Segment samples i k n u
  | join {k m n u v : ℕ} : Segment samples i k m u → Segment samples i m n v →
      Segment samples i k n (u+v)

end EHP.Certificates.QuinticPaired

noncomputable section
open Set
namespace EHP.Certificates.QuinticPaired

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Cubic.value (p : Cubic) (t : ℝ) : ℝ := p.a+t*(p.b+t*(p.c+t*p.d))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Cubic.slope (p : Cubic) (t : ℝ) : ℝ := p.b+t*(2*p.c+3*p.d*t)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cast_eval (p : Cubic) (l : ℤ) : ((p.eval l:ℤ):ℝ)=p.value l := by
  simp [Cubic.eval,Cubic.value]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cast_deriv (p : Cubic) (l : ℤ) : ((p.deriv l:ℤ):ℝ)=p.slope l := by
  simp [Cubic.deriv,Cubic.slope]

/- A positive Bernstein expansion certifies the whole interval, including
both endpoints. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Cubic.positive_sound (p : Cubic) (w : Band) (hw : w.lo < w.hi)
    (hp : p.positive w=true) {x : ℝ} (hx : x∈Icc ((w.lo:ℝ)^2) ((w.hi:ℝ)^2)) :
    0 < p.value x := by
  let l : ℤ := (w.lo:ℤ)^2
  let r : ℤ := (w.hi:ℤ)^2
  have hv : 0 < 3*p.eval l ∧ 0 < 3*p.eval l+(r-l)*p.deriv l ∧
      0 < 3*p.eval r-(r-l)*p.deriv r ∧ 0 < 3*p.eval r := of_decide_eq_true hp
  have H : 0 < 3*p.value (l:ℝ) ∧ 0 < 3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ) ∧
      0 < 3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ) ∧ 0 < 3*p.value (r:ℝ) := by
    simp only [←cast_eval,←cast_deriv]
    exact_mod_cast hv
  have hx' : x∈Icc (l:ℝ) (r:ℝ) := by simpa only [l,r,Int.cast_pow,Int.cast_natCast] using hx
  have hrl : (l:ℝ) < r := by
    simp only [l,r,Int.cast_pow,Int.cast_natCast]
    exact pow_lt_pow_left₀ (by exact_mod_cast hw) (by positivity) (by decide)
  rcases H with ⟨v₀,v₁,v₂,v₃⟩
  rcases hx'.2.lt_or_eq with hr | rfl
  · have hu := sub_pos.mpr hr
    have ht := sub_nonneg.mpr hx'.1
    have V : 0  <  3*p.value (l:ℝ)*((r:ℝ)-x)^3 +
        3*(3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ))*((r:ℝ)-x)^2*(x-l) +
        3*(3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ))*((r:ℝ)-x)*(x-l)^2 +
        3*p.value (r:ℝ)*(x-l)^3 := by positivity
    have he : 3*((r:ℝ)-l)^3*p.value x =
        3*p.value (l:ℝ)*((r:ℝ)-x)^3 +
        3*(3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ))*((r:ℝ)-x)^2*(x-l) +
        3*(3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ))*((r:ℝ)-x)*(x-l)^2 +
        3*p.value (r:ℝ)*(x-l)^3 := by
      simp only [Cubic.slope,Cubic.value]; ring
    rw [←he] at V
    by_contra! hn
    exact V.not_ge (mul_nonpos_of_nonneg_of_nonpos (by have := sub_pos.mpr hrl; positivity) hn)
  · linarith only [v₃]

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates
noncomputable section
open Set QuinticPaired
open scoped ENNReal
namespace CubicHeightColumn

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def evenNumerator (D y j s k t : ℝ) : ℝ :=
  4*D^2*y*j^3 + D^2*(27*s^2-36*j^2)*t^2 + 108*D*k*t^4 - 108*t^6

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def oddNumerator (D x y s t : ℝ) : ℝ := 2*D*t*y*s + 4*t^3*x

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def evenPoly (c : CubicHeightColumn) : Cubic :=
  let D : ℤ := c.den
  let j3 := c.j.mul c.j.square
  ⟨4*D^2*(c.y.mul j3).lo, D^2*(27*c.s.square.lo-36*c.j.square.hi),
    108*D*c.k.lo, -108⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def oddSpan (c : CubicHeightColumn) (band : Band) : IntSpan :=
  let t : IntSpan := ⟨band.lo,band.hi⟩
  t.mul ((IntSpan.scale (2*c.den) (c.y.mul c.s)).add
    (IntSpan.scale 4 (c.x.mul t.square)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem evenPoly_le (c : CubicHeightColumn) {y j s k : ℝ} (hy : c.y.Contains y)
    (hj : c.j.Contains j) (hs : c.s.Contains s) (hk : c.k.Contains k) (t : ℝ) :
    c.evenPoly.value (t^2)  ≤  evenNumerator c.den y j s k t := by
  have hj₃ := IntSpan.mul_mem hj (IntSpan.square_mem hj)
  have product := (IntSpan.mul_mem hy hj₃).1
  have const : 4*(c.den:ℝ)^2*(c.y.mul (c.j.mul c.j.square)).lo  ≤ 
      4*(c.den:ℝ)^2*(y*(j*j^2)) := by gcongr
  have quad : (c.den:ℝ)^2*(27*(c.s.square.lo:ℝ)-36*c.j.square.hi)*t^2  ≤ 
      (c.den:ℝ)^2*(27*s^2-36*j^2)*t^2 := by
    have sLo := (IntSpan.square_mem hs).1
    have jHi := (IntSpan.square_mem hj).2
    gcongr
  have quart : 108*(c.den:ℝ)*c.k.lo*t^4  ≤  108*(c.den:ℝ)*k*t^4 := by
    have := hk.1
    gcongr
  dsimp only [evenPoly,Cubic.value,evenNumerator]
  push_cast
  linarith only [const,quad,quart]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem oddSpan_mem (c : CubicHeightColumn) (band : Band) {x y s t : ℝ}
    (hx : c.x.Contains x) (hy : c.y.Contains y) (hs : c.s.Contains s)
    (ht : t ∈ Icc (band.lo:ℝ) (band.hi:ℝ)) :
    (c.oddSpan band).Contains (oddNumerator c.den x y s t) := by
  let it : IntSpan := ⟨band.lo,band.hi⟩
  have hit : it.Contains t := by simpa [it,IntSpan.Contains] using ht
  have H := IntSpan.mul_mem hit (IntSpan.add_mem
    (IntSpan.scale_mem (2*c.den) (IntSpan.mul_mem hy hs))
    (IntSpan.scale_mem 4 (IntSpan.mul_mem hx (IntSpan.square_mem hit))))
  convert H using 1 <;> first | rfl | (unfold oddNumerator; push_cast; ring)

/- After the common rescaling, the signed numerator is 27 D^6 times
the corresponding discriminant test in the physical coordinates. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem physical_scale (D y x j s k r h : ℝ) :
    evenNumerator D (D*y) (D*j) (D*s) (D*k) (D*h) +
        27*(D*(D*r)*(D*y))^2 + 27*D*(D*r)*oddNumerator D (D*x) (D*y) (D*s) (D*h) =
      27*D^6*(4/27*y*j^3 + h^2*(s^2-4/3*j^2) + 4*k*h^4 - 4*h^6 +
        (r*y)^2 + r*(2*h*y*s+4*h^3*x)) := by
  unfold evenNumerator oddNumerator
  ring

end CubicHeightColumn


end
end EHP.Certificates

noncomputable section
open Polynomial Complex Set
open scoped ENNReal

namespace EHP

/- Lower bounds for the number of opposite heights that lose intersections.
The first flag certifies both signs and the second certifies at least one sign. -/
structure HeightPairCertificate (p : ℂ[X]) (θ h : ℝ) (both one : Bool) : Prop where
  two : both = true → missingSlicePair p θ h = 1 ∧ missingSlicePair p θ (-h) = 1
  someSign : one = true → missingSlicePair p θ h = 1 ∨ missingSlicePair p θ (-h) = 1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem HeightPairCertificate.combine {p : ℂ[X]} {θ h : ℝ} {b₁ o₁ b₂ o₂ : Bool}
    (c₁ : HeightPairCertificate p θ h b₁ o₁) (c₂ : HeightPairCertificate p θ h b₂ o₂) :
    HeightPairCertificate p θ h (b₁ || b₂) (o₁ || o₂) := by
  constructor
  · intro he
    exact (Bool.or_eq_true_iff.mp he).elim c₁.two c₂.two
  · intro he
    exact (Bool.or_eq_true_iff.mp he).elim c₁.someSign c₂.someSign

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem HeightPairCertificate.count_le {p : ℂ[X]} {θ h : ℝ} {b o : Bool}
    (c : HeightPairCertificate p θ h b o) :
    ((b.toNat + o.toNat : ℕ) : ℝ≥0∞)  ≤  missingSlicePair p θ h + missingSlicePair p θ (-h) := by
  cases b <;> cases o
  · simp
  · rcases c.someSign rfl with h₁ | h₂
    · simpa [h₁] using (le_self_add : (1:ℝ≥0∞)  ≤  1 + missingSlicePair p θ (-h))
    · simpa [h₂] using (le_add_self : (1:ℝ≥0∞)  ≤  missingSlicePair p θ h + 1)
  · obtain ⟨h₁,h₂⟩ := c.two rfl
    norm_num [h₁,h₂]
  · obtain ⟨h₁,h₂⟩ := c.two rfl
    norm_num [h₁,h₂]

/- A nonsplit derivative at a height is a certificate for the original slice.
Each sign and each derivative may be certified by a different test. -/
/- Bounds for the even and odd parts of the cubic discriminant.
The free parameter `anchor` selects a supporting line for a quadratic on [l,u].
The conclusion applies to both signs of any r in the stated magnitude range. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem paired_quadratic_bounds (e y r w E Y l u v V anchor : ℝ)
    (hE : E  ≤  e) (hY : 0  ≤  Y) (hy : Y  ≤  |y|)
    (hl : 0  ≤  l) (hr : l  ≤  |r|) (hu : |r|  ≤  u)
    (hv : 0  ≤  v) (hw : v  ≤  |w|) (hV : |w|  ≤  V) :
    E + min ((2*Y^2*anchor-V)*l) ((2*Y^2*anchor-V)*u) - (Y*anchor)^2  ≤ 
        e + (r*y)^2 - |r*w| ∧
    E + (l*Y)^2 + l*v  ≤  e + (r*y)^2 + |r*w| := by
  have hy₂ : (|r| * Y)^2  ≤  (r*y)^2 := by
    rw [←sq_abs (r*y),abs_mul]
    gcongr
  have hl₂ : (l*Y)^2  ≤  (r*y)^2 := by
    refine le_trans ?_ hy₂
    gcongr
  have hmin : min ((2*Y^2*anchor-V)*l) ((2*Y^2*anchor-V)*u)  ≤ 
      (2*Y^2*anchor-V) * |r| := by
    by_cases hc : 0  ≤  2*Y^2*anchor-V
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left hr hc)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left hu (le_of_not_ge hc))
  have upper : |r*w|  ≤  |r| * V := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
  have lower : l*v  ≤  |r*w| := by rw [abs_mul]; exact mul_le_mul hr hw hv (abs_nonneg _)
  constructor
  · nlinarith only [hE,hmin,hy₂,upper,sq_nonneg (Y*(|r| - anchor))]
  · linarith only [hE,hl₂,lower]

/- Two evaluations with opposite heights have the same even part and opposite
odd parts. In particular the magnitude of the projected cubic coefficient suffices. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem heightPairCertificate_of_cubic {p : ℂ[X]} (hp : p.Monic) (hn : 3  ≤  p.natDegree)
    (hc : IsCentered p) (θ h e w y r : ℝ) (b o : Bool)
    (plus : cubicLineTest p 1 θ h = e + (r*y)^2 + r*w)
    (minus : cubicLineTest p 1 θ (-h) = e + (r*y)^2 - r*w)
    (both : b = true → 0  <  e + (r*y)^2 - |r*w|)
    (one : o = true → 0  <  e + (r*y)^2 + |r*w|) :
    HeightPairCertificate p θ h b o := by
  have hit := missingSlicePair_of_cubicLineTest p hp hn hc θ
  constructor
  · intro yes
    constructor
    · apply hit
      rw [plus]
      linarith only [both yes,neg_abs_le (r*w)]
    · apply hit
      rw [minus]
      linarith only [both yes,le_abs_self (r*w)]
  · intro yes
    rcases le_total 0 (r*w) with hw | hw
    · left
      apply hit
      rw [plus]
      simpa only [abs_of_nonneg hw] using one yes
    · right
      apply hit
      rw [minus]
      simpa only [abs_of_nonpos hw,sub_eq_add_neg] using one yes

end EHP

noncomputable section
namespace EHP.Certificates
open Set QuinticPaired

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem abs_span_bounds {I : IntSpan} {x : ℝ} (h : I.Contains x) :
    0  ≤  (I.absLo:ℝ) ∧ (I.absLo:ℝ)  ≤  |x| ∧ |x|  ≤  (I.absHi:ℝ) := by
  constructor
  · simp only [IntSpan.absLo,Int.cast_max,Int.cast_zero]
    exact le_max_left .. 
  constructor
  · simp only [IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,h.1.trans (le_abs_self _),(neg_le_neg h.2).trans (neg_le_abs _)⟩
  · simp only [IntSpan.absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using h.1),h.2.trans (le_max_right _ _)⟩

namespace CubicHeightColumn

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def bothTerm (c : CubicHeightColumn) (band : Band) (anchor : ℤ) : ℤ :=
  let Y : ℤ := c.den*c.y.absLo
  let V : ℤ := c.den*(c.oddSpan band).absHi
  let slope := 2*Y^2*anchor - V
  min (slope*c.r.absLo) (slope*c.r.absHi) - (Y*anchor)^2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def oneTerm (c : CubicHeightColumn) (band : Band) : ℤ :=
  (c.r.absLo*((c.den:ℤ)*c.y.absLo))^2 +
    c.r.absLo*((c.den:ℤ)*(c.oddSpan band).absLo)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def adjusted (p : Cubic) (adjustment : ℤ) : Cubic := {p with a := p.a+27*adjustment}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem adjusted_value (p : Cubic) (a : ℤ) (t : ℝ) :
    (adjusted p a).value t = p.value t + 27*a := by
  push_cast [adjusted,Cubic.value]
  ring

/- Combine bounds for the projected constant coefficient with the even and
odd parts. The two bounds apply to the smaller and larger discriminants. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem terms_le (c : CubicHeightColumn) (band : Band) (anchor : ℤ)
    {x y s r t : ℝ} (hx : c.x.Contains x) (hy : c.y.Contains y)
    (hs : c.s.Contains s) (hr : c.r.Contains |r|) (ht : t ∈ Icc (band.lo:ℝ) (band.hi:ℝ)) :
    let D := (c.den:ℝ)
    let W := oddNumerator D x y s t
    ((c.bothTerm band anchor : ℤ):ℝ)  ≤  (r*(D*y))^2 - |r*(D*W)| ∧
    ((c.oneTerm band : ℤ):ℝ)  ≤  (r*(D*y))^2 + |r*(D*W)| := by
  dsimp only
  let D : ℝ := c.den
  let W := oddNumerator D x y s t
  have hD : 0 ≤ D := Nat.cast_nonneg _
  obtain ⟨hyl,ylo,yhi⟩ := abs_span_bounds hy
  obtain ⟨hrl,rlo,rhi⟩ := abs_span_bounds hr
  simp only [abs_abs] at rlo rhi
  obtain ⟨hol,olo,ohi⟩ := abs_span_bounds (c.oddSpan_mem band hx hy hs ht)
  have hyl' : D*c.y.absLo  ≤  |D*y| := by
    rw [abs_mul,abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left ylo hD
  have wol : D*(c.oddSpan band).absLo  ≤  |D*W| := by
    rw [abs_mul,abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left olo hD
  have woh : |D*W|  ≤  D*(c.oddSpan band).absHi := by
    rw [abs_mul,abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left ohi hD
  have H := EHP.paired_quadratic_bounds 0 (D*y) r (D*W) 0 (D*c.y.absLo)
    c.r.absLo c.r.absHi (D*(c.oddSpan band).absLo) (D*(c.oddSpan band).absHi)
    anchor le_rfl (mul_nonneg hD hyl) hyl' hrl rlo rhi (mul_nonneg hD hol) wol woh
  simpa only [bothTerm,oneTerm,Int.cast_sub,Int.cast_min,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,Int.cast_ofNat,Int.cast_add,zero_add,D,W] using H

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def bothPass (c : CubicHeightColumn) (band : Band) (anchor : ℤ) : Bool :=
  (adjusted c.evenPoly (c.bothTerm band anchor)).positive band

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def onePass (c : CubicHeightColumn) (band : Band) : Bool :=
  (adjusted c.evenPoly (c.oneTerm band)).positive band

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem band_sound (c : CubicHeightColumn) (band : Band) (anchor : ℤ)
    (hw : band.lo  <  band.hi) {x y j s k r t : ℝ} (hx : c.x.Contains x) (hy : c.y.Contains y)
    (hj : c.j.Contains j) (hs : c.s.Contains s) (hk : c.k.Contains k)
    (hr : c.r.Contains |r|) (ht : t ∈ Icc (band.lo:ℝ) (band.hi:ℝ)) :
    let D := (c.den:ℝ)
    let E := evenNumerator D y j s k t
    let W := oddNumerator D x y s t
    (c.bothPass band anchor = true → 0  <  E + 27*((r*(D*y))^2 - |r*(D*W)|)) ∧
    (c.onePass band = true → 0  <  E + 27*((r*(D*y))^2 + |r*(D*W)|)) := by
  dsimp only
  have t2 : t^2 ∈ Icc ((band.lo:ℝ)^2) ((band.hi:ℝ)^2) :=
    ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) ht.1 _,pow_le_pow_left₀ ((Nat.cast_nonneg _).trans ht.1) ht.2 _⟩
  have even := c.evenPoly_le hy hj hs hk t
  obtain ⟨ll,gg⟩ := c.terms_le band anchor hx hy hs hr ht
  constructor
  · intro h
    have hpos := Cubic.positive_sound (adjusted c.evenPoly (c.bothTerm band anchor)) band hw h t2
    rw [adjusted_value] at hpos
    linarith only [hpos,even,ll]
  · intro h
    have hpos := Cubic.positive_sound (adjusted c.evenPoly (c.oneTerm band)) band hw h t2
    rw [adjusted_value] at hpos
    linarith only [hpos,even,gg]

end CubicHeightColumn
end EHP.Certificates

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped ENNReal
open EHP.Certificates EHP.Certificates.QuinticPaired
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cubic_height_band_for_polynomial (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hc : IsCentered p) (θ h : ℝ) (E J : ℂ) (r : ℝ)
    (coord : ∀ t, cubicLineTest p 1 θ t = cubicSliceTest E J r t)
    (c : CubicHeightColumn) (hD : 0 < c.den) (enc : CubicHeightEnclosure c E J r)
    (band : Band) (hw : band.lo < band.hi) (anchor : ℤ)
    (height : (c.den:ℝ)*h ∈ Icc (band.lo:ℝ) (band.hi:ℝ)) :
    HeightPairCertificate p θ h (c.bothPass band anchor) (c.onePass band) := by
  let D : ℝ := c.den
  let y := E.im
  let x := E.re
  let j := J.im
  let s := (E*star J).im
  let k := (E*star J).re
  let e := 4/27*y*j^3 + h^2*(s^2-4/3*j^2) + 4*k*h^4 - 4*h^6
  let w := 2*h*y*s+4*h^3*x
  have denpos : 0  <  D := by
    dsimp only [D]
    exact_mod_cast hD
  have pos : 0 < 27*D^6 := by positivity
  have rmag : c.r.Contains |D*r| := by
    rw [abs_mul,abs_of_pos denpos]
    exact enc.rmag
  have test := c.band_sound band anchor hw enc.x enc.y enc.j enc.s enc.k rmag height
  have escale : CubicHeightColumn.evenNumerator D (D*y) (D*j) (D*s) (D*k) (D*h) =
      27*D^6*e := by unfold CubicHeightColumn.evenNumerator; dsimp only [e]; ring
  have wscale : CubicHeightColumn.oddNumerator D (D*x) (D*y) (D*s) (D*h) = D^4*w := by
    unfold CubicHeightColumn.oddNumerator; dsimp only [w]; ring
  have sqscale : (D*r*(D*(D*y)))^2 = D^6*(r*y)^2 := by ring
  have ascale : |D*r*(D*(D^4*w))| = D^6 * |r*w| := by
    rw [show D*r*(D*(D^4*w))=D^6*(r*w) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ D^6)]
  change (_ → 0  <  CubicHeightColumn.evenNumerator D (D*y) (D*j) (D*s) (D*k) (D*h) +
    27*((D*r*(D*(D*y)))^2 - |D*r*(D*CubicHeightColumn.oddNumerator D (D*x) (D*y) (D*s) (D*h))|)) ∧
    (_ → 0  <  CubicHeightColumn.evenNumerator D (D*y) (D*j) (D*s) (D*k) (D*h) +
    27*((D*r*(D*(D*y)))^2 + |D*r*(D*CubicHeightColumn.oddNumerator D (D*x) (D*y) (D*s) (D*h))|)) at test
  rw [escale,wscale,sqscale,ascale] at test
  apply heightPairCertificate_of_cubic hp hn hc θ h e w y r
  · rw [coord]
    dsimp [cubicSliceTest,e,w,x,y,s,j,k]
    ring
  · rw [coord]
    dsimp [cubicSliceTest,e,w,x,y,s,j,k]
    ring
  · intro yes
    apply (mul_pos_iff_of_pos_left pos).mp
    linarith only [test.1 yes]
  · intro yes
    apply (mul_pos_iff_of_pos_left pos).mp
    linarith only [test.2 yes]


end
end EHP

noncomputable section
open Polynomial MeasureTheory Set Finset
open scoped ENNReal
open EHP.Certificates.QuinticPaired

namespace EHP.HeightBands

/- Different tests may certify either sign of a height. Within each list
the intervals are disjoint. The two lists may overlap. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def ordered (cap previous : ℕ) : List Band → Bool
  | [] => true
  | w::ws => decide (previous ≤ w.lo ∧ w.lo < w.hi ∧ w.hi ≤ cap) && ordered cap w.hi ws

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def cells : List Band → Finset ℕ
  | [] => ∅
  | w::ws => Finset.Ico w.lo w.hi ∪ cells ws

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem mem_cells {j : ℕ} {ws : List Band} (hj : j∈cells ws) :
    ∃ w∈ws, w.lo ≤ j ∧ j < w.hi := by
  induction ws with
  | nil => simp [cells] at hj
  | cons w ws ih =>
    rcases Finset.mem_union.mp hj with head|tail
    · exact ⟨w,List.mem_cons_self,Finset.mem_Ico.mp head⟩
    · obtain ⟨u,hu,hit⟩ := ih tail
      exact ⟨u,List.mem_cons_of_mem w hu,hit⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem bounds (cap : ℕ) (ws : List Band) (previous : ℕ)
    (ok : ordered cap previous ws=true) :
    (cells ws ⊆ Finset.Ico previous cap) ∧ (cells ws).card=bandUnits ws := by
  induction ws generalizing previous with
  | nil => simp [cells,bandUnits]
  | cons w ws ih =>
    obtain ⟨⟨lo,hw,hi⟩,rest⟩ : (previous ≤ w.lo ∧ w.lo < w.hi ∧ w.hi ≤ cap) ∧ ordered cap w.hi ws=true := by
      simpa only [ordered,Bool.and_eq_true,decide_eq_true_eq] using ok
    obtain ⟨sub,card⟩ := ih w.hi rest
    have disj : Disjoint (Finset.Ico w.lo w.hi) (cells ws) := by
      apply Finset.disjoint_left.mpr
      intro j a b
      exact (not_lt_of_ge (Finset.mem_Ico.mp (sub b)).1) (Finset.mem_Ico.mp a).2
    constructor
    · intro j hj
      rcases Finset.mem_union.mp hj with h|h
      · obtain ⟨l,r⟩ := Finset.mem_Ico.mp h
        exact Finset.mem_Ico.mpr ⟨lo.trans l,r.trans_le hi⟩
      · obtain ⟨l,r⟩ := Finset.mem_Ico.mp (sub h)
        exact Finset.mem_Ico.mpr ⟨lo.trans (hw.le.trans l),r⟩
    · simp only [cells,Finset.card_union_of_disjoint disj,Nat.card_Ico,card,
        bandUnits,List.map_cons,List.sum_cons]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sum_hits (cap : ℕ) (ws : List Band) (ok : ordered cap 0 ws=true) :
    ∑ j ∈ range cap, (if j∈cells ws then 1 else 0 : ℕ) = bandUnits ws := by
  obtain ⟨sub,card⟩ := bounds cap ws 0 ok
  have s : cells ws ⊆ range cap := fun j hj => mem_range.mpr (Finset.mem_Ico.mp (sub hj)).2
  rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr s]
  exact card

end EHP.HeightBands

noncomputable section
open Polynomial Complex

namespace EHP.Certificates.CubicHeightColumn

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def magnitude (s : IntSpan) : IntSpan := ⟨s.absLo,s.absHi⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem magnitude_mem {s : IntSpan} {x : ℝ} (h : s.Contains x) :
    (magnitude s).Contains |x| := by
  constructor
  · simp only [magnitude,IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,h.1.trans (le_abs_self _),(neg_le_neg h.2).trans (neg_le_abs _)⟩
  · simp only [magnitude,IntSpan.absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(s.lo:ℝ)) (s.hi:ℝ))).trans
      (by simpa using h.1),h.2.trans (le_max_right _ _)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def projectedMagnitude (c : CubicHeightColumn) (H : ℕ) : IntSpan :=
  IntSpan.scale (H^3) (c.y.square.mul c.r)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def centerMagnitude (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : IntSpan :=
  IntSpan.scale c.den (magnitude (c.centerSpan H t))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def squareGap (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : ℤ :=
  ((c.projectedMagnitude H).sub (c.centerMagnitude H t)).absLo

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def squareSum (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : ℤ :=
  max 0 ((c.projectedMagnitude H).lo+(c.centerMagnitude H t).lo)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def squareBothPass (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : Bool :=
  decide (4*(c.cubeUpper H t)^3  <  27*(c.squareGap H t)^2)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def squareOnePass (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : Bool :=
  decide (4*(c.cubeUpper H t)^3  <  27*(c.squareSum H t)^2)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem opposite_squares (x y : ℝ) :
    (|x|-|y|)^2  ≤  (x+y)^2 ∧ (|x|-|y|)^2  ≤  (x-y)^2 ∧
    ((|x|+|y|)^2=(x+y)^2 ∨ (|x|+|y|)^2=(x-y)^2) := by
  constructor
  · apply sq_le_sq.mpr
    simpa only [Real.dist_eq,sub_zero,abs_neg,sub_neg_eq_add] using abs_dist_sub_le x (-y) 0
  constructor
  · apply sq_le_sq.mpr
    simpa only [Real.dist_eq,sub_zero] using abs_dist_sub_le x y 0
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · left; rw [abs_of_nonneg hx,abs_of_nonneg hy]
  · right; rw [abs_of_nonneg hx,abs_of_nonpos hy]; ring
  · right; rw [abs_of_nonpos hx,abs_of_nonneg hy]; ring
  · left; rw [abs_of_nonpos hx,abs_of_nonpos hy]; ring

/- Squaring the two necessary inequalities at opposite heights gives
integer tests without square roots. The constant projected at a direction
may be enclosed independently of the height band. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem square_height_certificate (c : CubicHeightColumn) (H : ℕ) (t : IntSpan)
    (p : ℂ[X]) (hp : p.Monic) (hn : 3 ≤ p.natDegree) (hc : IsCentered p)
    (θ h : ℝ) (E J : ℂ) (r : ℝ) (hE : ‖E‖=1)
    (coord : ∀ z, cubicLineTest p 1 θ z = cubicSliceTest E J r z)
    (enc : CubicHeightEnclosure c E J r) (height : t.Contains ((H:ℝ)*h)) :
    HeightPairCertificate p θ h (c.squareBothPass H t) (c.squareOnePass H t) := by
  let D : ℝ := c.den
  let P := D^3*(H:ℝ)^3*(E.im^2*r)
  let K := D^3*(H:ℝ)^3*(h*E.im*(E*star J).im+2*h^3*E.re)
  let A : ℝ := c.cubeUpper H t
  obtain ⟨upper,center⟩ := column_bounds c H t E J r h enc height
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hP : (c.projectedMagnitude H).Contains |P| := by
    have mem := IntSpan.scale_mem (H^3) (IntSpan.mul_mem (IntSpan.square_mem enc.y) enc.rmag)
    have repr : |P|=(H:ℝ)^3*((D*E.im)^2*(D*|r|)) := by
      dsimp only [P]
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ D^3*(H:ℝ)^3),
        abs_mul, abs_of_nonneg (sq_nonneg _)]
      ring
    rw [repr]
    simpa only [projectedMagnitude,Nat.cast_pow,D] using mem
  have hK : (c.centerMagnitude H t).Contains |K| := by
    let k := D^2*(H:ℝ)^3*(h*E.im*(E*star J).im+2*h^3*E.re)
    have repr : K=D*k := by dsimp only [K,k]; ring
    rw [repr,abs_mul,abs_of_nonneg hD]
    exact IntSpan.scale_mem c.den (magnitude_mem center)
  have gapBounds := (magnitude_mem (IntSpan.sub_mem hP hK)).1
  change (c.squareGap H t:ℝ)  ≤  abs (|P|-|K|) at gapBounds
  have gap₀ : (0:ℝ)  ≤  (c.squareGap H t:ℝ) := by
    simp only [squareGap,IntSpan.absLo,Int.cast_max,Int.cast_zero]
    exact le_max_left .. 
  have sum₀ : (0:ℝ)  ≤  (c.squareSum H t:ℝ) := by
    simp only [squareSum,Int.cast_max,Int.cast_zero]
    exact le_max_left ..
  have sumBounds : (c.squareSum H t:ℝ)  ≤  |P|+|K| := by
    simp only [squareSum,Int.cast_max,Int.cast_zero,Int.cast_add,max_le_iff]
    exact ⟨add_nonneg (abs_nonneg _) (abs_nonneg _),add_le_add hP.1 hK.1⟩
  have necessary (z : ℝ) (same : z^2=h^2) (keep : missingSlicePair p θ z ≠ 1) :
      27*(D^3*(H:ℝ)^3*(E.im^2*r + z*E.im*(E*star J).im+2*z^3*E.re))^2  ≤  4*A^3 := by
    have raw := projected_bound_of_no_missing_pair p hp hn hc θ z E J r hE (coord z) keep
    have scaled := mul_le_mul_of_nonneg_left raw
      (show 0 ≤ 27*D^6*(H:ℝ)^6 by positivity)
    have bound : 3*D^2*(H:ℝ)^2*(z^2-E.im*J.im/3)  ≤  A := by simpa only [same] using upper
    have cubed := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow_le_pow.mpr bound
    calc _  ≤  4*(3*D^2*(H:ℝ)^2*(z^2-E.im*J.im/3))^3 := by
                nlinarith only [scaled]
         _  ≤  4*A^3 := mul_le_mul_of_nonneg_left cubed (by norm_num)
  have plus (keep : missingSlicePair p θ h ≠ 1) : 27*(P+K)^2  ≤  4*A^3 := by
    convert necessary h rfl keep using 1 <;> dsimp only [P,K] <;> ring
  have minus (keep : missingSlicePair p θ (-h) ≠ 1) : 27*(P-K)^2  ≤  4*A^3 := by
    convert necessary (-h) (by ring) keep using 1 <;> dsimp only [P,K] <;> ring
  obtain ⟨sgPlus,sgMinus,lg⟩ := opposite_squares P K
  have sg : (c.squareGap H t:ℝ)^2  ≤  (|P|-|K|)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ gap₀ gapBounds 2
  constructor
  · intro yes
    have strict : 4*A^3  <  27*(c.squareGap H t:ℝ)^2 := by
      dsimp only [A]
      exact_mod_cast (of_decide_eq_true yes : 4*(c.cubeUpper H t)^3  <  27*(c.squareGap H t)^2)
    constructor
    · by_contra keep
      linarith only [strict, sg, sgPlus, plus keep]
    · by_contra keep
      linarith only [strict, sg, sgMinus, minus keep]
  · intro yes
    have strict : 4*A^3  <  27*(c.squareSum H t:ℝ)^2 := by
      dsimp only [A]
      exact_mod_cast (of_decide_eq_true yes : 4*(c.cubeUpper H t)^3  <  27*(c.squareSum H t)^2)
    by_contra! none
    have l := pow_le_pow_left₀ sum₀ sumBounds 2
    rcases lg with eqn|eqn
    · rw [eqn] at l
      linarith only [strict,l,plus none.1]
    · rw [eqn] at l
      linarith only [strict,l,minus none.2]

end EHP.Certificates.CubicHeightColumn

namespace EHP.Certificates.SexticCubic
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped ENNReal
open EHP.Certificates.QuinticPaired
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def scaled (scale : ℕ) (w : Band) : Band := ⟨w.lo*scale,w.hi*scale⟩
end
end EHP.Certificates.SexticCubic

noncomputable section
open Set Polynomial
open EHP.Certificates.QuinticPaired

namespace EHP.Certificates.SexticBands

/- A height interval together with the choice of discriminant test and,
for the Cartesian test at both signs, the tangent point of the quadratic. -/
structure Mark where
  band : Band
  squared : Bool
  anchor : ℤ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def heightSpan (w : Band) : IntSpan := ⟨w.lo,w.hi⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Mark.twoPass (c : CubicHeightColumn) (H scale : ℕ) (m : Mark) : Bool :=
  if m.squared then c.squareBothPass H (heightSpan m.band)
  else c.bothPass (SexticCubic.scaled scale m.band) m.anchor

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Mark.onePass (c : CubicHeightColumn) (H scale : ℕ) (m : Mark) : Bool :=
  if m.squared then c.squareOnePass H (heightSpan m.band)
  else c.onePass (SexticCubic.scaled scale m.band)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem grid_height (H : ℕ) (pos : 0  <  H) (w : Band) (h : ℝ)
    (inside : h ∈ Ioo ((w.lo : ℝ)*(1/H)) ((w.hi : ℝ)*(1/H))) :
    (H:ℝ)*h ∈ Ioo (w.lo:ℝ) (w.hi:ℝ) := by
  have hH : (0:ℝ) < H := by exact_mod_cast pos
  have endpoint (i : ℕ) : (H:ℝ)*((i:ℝ)*(1/H))=i := by field_simp
  exact ⟨endpoint w.lo ▸ mul_lt_mul_of_pos_left inside.1 hH,
    endpoint w.hi ▸ mul_lt_mul_of_pos_left inside.2 hH⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Mark.sound (c : CubicHeightColumn) (H scale : ℕ) (hH : 0 < H)
    (hD : 0 < c.den) (prod : H*scale=c.den) (m : Mark)
    (p : ℂ[X]) (hp : p.Monic) (hn : 3 ≤ p.natDegree) (hc : IsCentered p)
    (θ h : ℝ) (E J : ℂ) (r : ℝ) (hE : ‖E‖=1)
    (coord : ∀ t, cubicLineTest p 1 θ t = cubicSliceTest E J r t)
    (enc : CubicHeightEnclosure c E J r)
    (inside : h∈Ioo ((m.band.lo:ℝ)*(1/H)) ((m.band.hi:ℝ)*(1/H))) :
    HeightPairCertificate p θ h (m.twoPass c H scale) (m.onePass c H scale) := by
  have ht := grid_height H hH m.band h inside
  cases test : m.squared with
  | true =>
    have height : (heightSpan m.band).Contains ((H:ℝ)*h) :=
      ⟨by exact_mod_cast ht.1.le,by exact_mod_cast ht.2.le⟩
    simpa only [Mark.twoPass,Mark.onePass,test,ite_true] using
      c.square_height_certificate H _ p hp hn hc θ h E J r hE coord enc height
  | false =>
    have hs : 0 < scale := by
      by_contra! hz
      have := Nat.eq_zero_of_le_zero hz
      simp [this] at prod
      omega
    have repr : ((c.den:ℝ)*h)=((H:ℝ)*h)*scale := by rw [←prod,Nat.cast_mul]; ring
    have width : m.band.lo  <  m.band.hi := by exact_mod_cast ht.1.trans ht.2
    have lower := mul_le_mul_of_nonneg_right ht.1.le (Nat.cast_nonneg scale : (0:ℝ) ≤ scale)
    have upper := mul_le_mul_of_nonneg_right ht.2.le (Nat.cast_nonneg scale : (0:ℝ) ≤ scale)
    have height : (c.den:ℝ)*h ∈ Icc
        ((SexticCubic.scaled scale m.band).lo:ℝ) ((SexticCubic.scaled scale m.band).hi:ℝ) := by
      simpa only [repr,SexticCubic.scaled,Nat.cast_mul,Set.mem_Icc] using And.intro lower upper
    have wide : (SexticCubic.scaled scale m.band).lo  <  (SexticCubic.scaled scale m.band).hi :=
      Nat.mul_lt_mul_of_pos_right width hs
    simpa only [Mark.twoPass,Mark.onePass,test,Bool.false_eq_true,ite_false] using
      cubic_height_band_for_polynomial p hp hn hc θ h E J r coord c hD enc _ wide m.anchor height

/- A partition in the magnitude of the projected third coefficient.
The left endpoint of each piece is the right endpoint of the preceding one. -/
structure Piece where
  stop : ℤ
  both : List Mark
  one : List Mark

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def withMagnitude (c : CubicHeightColumn) (l u : ℤ) : CubicHeightColumn :=
  {c with r:=⟨l,u⟩}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Piece.check (c : CubicHeightColumn) (H scale cap mass : ℕ) (start : ℤ)
    (s : Piece) : Bool :=
  let b := s.both.map Mark.band
  let a := s.one.map Mark.band
  let col := withMagnitude c start s.stop
  ((HeightBands.ordered cap 0 b && HeightBands.ordered cap 0 a) &&
    decide (mass  ≤  bandUnits b+bandUnits a)) &&
  (s.both.all (Mark.twoPass col H scale) && s.one.all (Mark.onePass col H scale))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def piecesPass (c : CubicHeightColumn) (H scale cap mass : ℕ) (top : ℤ) :
    ℤ → List Piece → Bool
  | _, [] => false
  | l, s :: ss =>
    s.check c H scale cap mass l &&
      (decide (top ≤ s.stop) || piecesPass c H scale cap mass top s.stop ss)

/- Only the single value of the projection at the chosen direction is used
to select the height bands; its value is then fixed throughout the integration. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem locate_piece (c : CubicHeightColumn) (H scale cap mass : ℕ) (l u : ℤ)
    (parts : List Piece) (x : ℝ) (hl : (l:ℝ) ≤ x) (hu : x ≤ (u:ℝ))
    (ok : piecesPass c H scale cap mass u l parts = true) :
    ∃ a : ℤ, ∃ s : Piece, (⟨a,s.stop⟩:IntSpan).Contains x ∧
      s.check c H scale cap mass a = true := by
  induction parts generalizing l with
  | nil => simp [piecesPass] at ok
  | cons s ss ih =>
    obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp ok
    by_cases hit : x ≤ (s.stop:ℝ)
    · exact ⟨l,s,⟨hl,hit⟩,valid⟩
    · have cut : ¬ u ≤ s.stop := fun v => hit (hu.trans (by exact_mod_cast v))
      have tail : piecesPass c H scale cap mass u s.stop ss=true := by
        simpa only [cut,decide_false,Bool.false_or] using rest
      exact ih s.stop (le_of_lt (lt_of_not_ge hit)) tail

/- The two lists witness a lower bound for the height integral in this
direction. Their overlap contributes once for each missing sign. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def HeightWitness (p : ℂ[X]) (θ : ℝ) (H cap mass : ℕ) : Prop :=
  ∃ two one : List Band,
    HeightBands.ordered cap 0 two = true ∧ HeightBands.ordered cap 0 one = true ∧
    mass  ≤  bandUnits two+bandUnits one ∧
    (∀ w∈two, ∀ h∈Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)),
      missingSlicePair p θ h=1 ∧ missingSlicePair p θ (-h)=1) ∧
    (∀ w∈one, ∀ h∈Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)),
      missingSlicePair p θ h=1 ∨ missingSlicePair p θ (-h)=1)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Piece.witness (base : CubicHeightColumn) (H scale cap mass : ℕ)
    (hH : 0 < H) (hD : 0 < base.den) (prod : H*scale=base.den) (l : ℤ) (s : Piece)
    (p : ℂ[X]) (hp : p.Monic) (hn : 3 ≤ p.natDegree) (hc : IsCentered p)
    (θ : ℝ) (E J : ℂ) (r : ℝ) (hE : ‖E‖=1)
    (coord : ∀ t, cubicLineTest p 1 θ t = cubicSliceTest E J r t)
    (enc : CubicHeightEnclosure (withMagnitude base l s.stop) E J r)
    (ok : s.check base H scale cap mass l=true) : HeightWitness p θ H cap mass := by
  obtain ⟨bounds,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨orders,width⟩ := Bool.and_eq_true_iff.mp bounds
  obtain ⟨orderedBoth,orderedOne⟩ := Bool.and_eq_true_iff.mp orders
  obtain ⟨both,one⟩ := Bool.and_eq_true_iff.mp tests
  refine ⟨s.both.map Mark.band,s.one.map Mark.band,orderedBoth,orderedOne,
    of_decide_eq_true width,?_,?_⟩
  · intro w hw h hh
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
    exact (m.sound (withMagnitude base l s.stop) H scale hH hD prod
      p hp hn hc θ h E J r hE coord enc hh).two
      (List.all_eq_true.mp both m hm)
  · intro w hw h hh
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
    exact (m.sound (withMagnitude base l s.stop) H scale hH hD prod
      p hp hn hc θ h E J r hE coord enc hh).someSign
      (List.all_eq_true.mp one m hm)

end EHP.Certificates.SexticBands

noncomputable section
open Set Polynomial Complex Finset
open EHP.Certificates.SexticCubic

namespace EHP.Certificates.SexticBands

structure Grid where
  N : ℕ
  H : ℕ
  scale : ℕ
  cap : ℕ
  fourth : IntSpan
  third : ℕ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.col (g : Grid) (a w i : ℕ) : CubicHeightColumn :=
  SexticWindows.column g.N i a w g.fourth 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def RowBound (g : Grid) (a w i mass : ℕ) : Prop :=
  ∃ parts : List Piece, piecesPass (g.col a w i) g.H g.scale g.cap mass
    ((g.third:ℤ)*65536) 0 parts=true

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def allRows (P : ℕ→ℕ→Prop) : ℕ → List ℕ → Prop
  | _, [] => True
  | j, m::ms => P j m ∧ allRows P (j+1) ms

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Block (g : Grid) (a w start stop mass : ℕ) : Prop :=
  ∃ ms : List ℕ, start+ms.length=stop ∧ ms.sum=mass ∧ allRows (RowBound g a w) start ms

/- The geometric column is computed once per angular cell. Its equality
to the supplied integer column and all the tests on it are kernel-checked. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem single (g : Grid) (a w i mass : ℕ) (c : CubicHeightColumn)
    (eqCol : g.col a w i=c) (parts : List Piece)
    (ok : piecesPass c g.H g.scale g.cap mass ((g.third:ℤ)*65536) 0 parts=true) :
    Block g a w i (i+1) mass := by
  refine ⟨[mass],rfl,by simp,⟨⟨parts,?_⟩,trivial⟩⟩
  rwa [eqCol]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem append_rows (P : ℕ→ℕ→Prop) (xs ys : List ℕ) (i : ℕ)
    (hx : allRows P i xs) (hy : allRows P (i+xs.length) ys) :
    allRows P i (xs++ys) := by
  induction xs generalizing i with
  | nil => simpa using hy
  | cons x xs ih =>
    refine ⟨hx.1, ih (i+1) hx.2 ?_⟩
    rwa [show i+1+xs.length=i+(x::xs).length by simp; omega]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem join {g : Grid} {a w i j k u v : ℕ} (left : Block g a w i j u)
    (right : Block g a w j k v) : Block g a w i k (u+v) := by
  obtain ⟨xs,l,s,hx⟩ := left
  obtain ⟨ys,r,t,hy⟩ := right
  exact ⟨xs++ys,by rw [List.length_append]; omega,by simp [s,t],
    append_rows _ _ _ _ hx (l.symm ▸ hy)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem rows_at (P : ℕ→ℕ→Prop) (ms : List ℕ) (j i : ℕ)
    (hi : i < ms.length) (proof : allRows P j ms) : P (j+i) (ms[i]?.getD 0) := by
  induction ms generalizing j i with
  | nil => simp at hi
  | cons m ms ih =>
    cases i with
    | zero => simpa using proof.1
    | succ i =>
      have tail := ih (j+1) i (by simpa using hi) proof.2
      rwa [show j+1+i=j+(i+1) by omega] at tail

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem mass_sum (ms : List ℕ) : (∑ i∈range ms.length, ms[i]?.getD 0)=ms.sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.length_cons,sum_range_succ']
    simpa [add_comm] using congrArg (fun t:ℕ => t+m) ih

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem RowBound.witness {g : Grid} {a w i mass : ℕ}
    (hN : 0 < g.N) (hH : 0 < g.H) (prod : g.H*g.scale=20000*65536)
    (heven : 2*(g.N/2)=g.N) (hend : a+w ≤ 2*g.N) (row : RowBound g a w i mass)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (φ θ : ℝ) (top : p.coeff 4=(‖p.coeff 4‖:ℂ)*exp ((φ:ℂ)*I))
    (hf : g.fourth.Contains (1000*‖p.coeff 4‖)) (hg : 1000*‖p.coeff 3‖ ≤ g.third)
    (ang : θ∈angleCell g.N i 1) (phase : φ∈angleCell g.N a w) :
    HeightWitness p θ g.H g.cap mass := by
  let v := exp (((3*θ:ℝ):ℂ)*I)
  let r := (p.coeff 3*v).im/20
  have unit : ‖v‖=1 := norm_exp_ofReal_mul_I _
  have proj := abs_im_le_norm (p.coeff 3*v)
  rw [norm_mul,unit,mul_one] at proj
  have scaled : 20000*|r|  ≤  (g.third:ℝ) := by
    rw [show |r|=|(p.coeff 3*v).im|/20 by simp [r,abs_div]]
    linarith only [proj,hg]
  have limited : |r| ≤ (g.third:ℝ) := by linarith only [scaled,abs_nonneg r]
  obtain ⟨parts,ok⟩ := row
  let c := g.col a w i
  have denom : c.den=20000*65536 := rfl
  have hD : 0 < c.den := by rw [denom]; decide
  have upper : (c.den:ℝ)*|r| ≤ (((g.third:ℤ)*65536:ℤ):ℝ) := by
    rw [denom]
    push_cast
    linarith only [scaled]
  obtain ⟨l,s,rangeR,passed⟩ := locate_piece c g.H g.scale g.cap mass 0
    ((g.third:ℤ)*65536) parts ((c.den:ℝ)*|r|) (by simp only [Int.cast_zero]; positivity) upper ok
  have enc := SexticWindows.column_encloses g.N i a w hN heven hend g.fourth
    g.third ‖p.coeff 4‖ r θ φ hf limited ang phase
  refine s.witness c g.H g.scale g.cap mass hH hD (prod.trans denom.symm) l
    p hp (by omega) hc θ (exp (((6*θ:ℝ):ℂ)*I))
    (((‖p.coeff 4‖/5:ℝ):ℂ)*exp (((4*θ+φ:ℝ):ℂ)*I)) r
    (norm_exp_ofReal_mul_I _) (fun h => ?_) ?_ passed
  · exact sextic_slice_in_phase_coordinates p hd φ θ h top
  · exact ⟨enc.y,enc.x,enc.j,enc.s,enc.k,rangeR⟩


end EHP.Certificates.SexticBands


namespace EHP.Certificates.SexticBands
open EHP.Certificates.QuinticPaired Polynomial Set Finset
open scoped ENNReal
noncomputable section
theorem witness_counts {p : ℂ[X]} {θ : ℝ} {H cap mass : ℕ}
    (hH : 0 < H) (witness : HeightWitness p θ H cap mass) :
    ∃ c : ℕ → ℕ, mass ≤ ∑ j ∈ range cap, c j ∧
      ∀ (j : ℕ), j < cap → ∀ h ∈ Ioo ((j:ℝ)*(1/H)) (((j+1:ℕ):ℝ)*(1/H)),
      (c j:ℝ≥0∞) ≤ missingSlicePair p θ h + missingSlicePair p θ (-h) := by
  obtain ⟨two,one,ord₂,ord₁,units,both,either⟩ := witness
  let c (j : ℕ) := (if j ∈ HeightBands.cells two then 1 else 0 : ℕ) +
    (if j ∈ HeightBands.cells one then 1 else 0 : ℕ)
  refine ⟨c,?_,?_⟩
  · simpa only [c,sum_add_distrib,HeightBands.sum_hits cap two ord₂,HeightBands.sum_hits cap one ord₁] using units
  · intro j hj h hh
    have bpos : 0 ≤ (1/(H:ℝ)) := by positivity
    have inside (w : Band) (l : w.lo ≤ j) (r : j < w.hi) :
        h ∈ Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)) :=
      ⟨(mul_le_mul_of_nonneg_right (by exact_mod_cast l) bpos).trans_lt hh.1,
       hh.2.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt r) bpos)⟩
    have cert : HeightPairCertificate p θ h (decide (j ∈ HeightBands.cells two))
        (decide (j ∈ HeightBands.cells one)) := by
      constructor
      · intro yes
        obtain ⟨w,hw,l,r⟩ := HeightBands.mem_cells (of_decide_eq_true yes)
        exact both w hw h (inside w l r)
      · intro yes
        obtain ⟨w,hw,l,r⟩ := HeightBands.mem_cells (of_decide_eq_true yes)
        exact either w hw h (inside w l r)
    have counted := cert.count_le
    by_cases b₂ : j ∈ HeightBands.cells two <;> by_cases b₁ : j ∈ HeightBands.cells one <;>
      simpa [c,b₂,b₁] using counted
end
end EHP.Certificates.SexticBands

noncomputable section
open Complex Polynomial Set
open EHP.Certificates.SexticBands EHP.Certificates.SexticCubic

namespace EHP.Certificates.SexticPhase

/- At a fixed interval for the phase of the quartic coefficient, the table
depends on the direction and the magnitude bin of the projected cubic coefficient. -/
structure Table where
  bins : ℕ
  stride : ℕ
  score : ℕ → ℕ → ℕ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Table.edge (t : Table) (k : ℕ) : ℤ := (k:ℤ)*t.stride

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Table.meets (t : Table) (s : IntSpan) (k : ℕ) : Prop :=
  s.lo  ≤  t.edge (k+1) ∧ t.edge k  ≤  s.hi

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (t : Table) (s : IntSpan) (k : ℕ) : Decidable (t.meets s k) := by
  unfold Table.meets
  infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Table.lower (t : Table) (i : ℕ) (s : IntSpan) (cap : ℕ) : ℕ → ℕ
  | 0 => cap
  | k+1 => let prev := t.lower i s cap k
           if t.meets s k then min prev (t.score i k) else prev

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Table.lower_le (t : Table) (i : ℕ) (s : IntSpan) (cap k n : ℕ)
    (lt : k < n) (touch : t.meets s k) : t.lower i s cap n  ≤  t.score i k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases atEnd : k=n
    · subst k
      simpa only [Table.lower,if_pos touch] using min_le_right (t.lower i s cap n) (t.score i n)
    · have prev := ih (by omega)
      by_cases here : t.meets s n
      · exact (show t.lower i s cap (n+1)  ≤  t.lower i s cap n by
          simpa only [Table.lower,if_pos here] using min_le_left (t.lower i s cap n) (t.score i n)).trans prev
      · simpa only [Table.lower,if_neg here] using prev

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_uniform_cell (m : ℕ) (hm : 0 < m) (x d : ℝ) (nonneg : 0 ≤ x)
    (upper : x  ≤  (m:ℝ)*d) :
    ∃ k : Fin m, (k.val:ℝ)*d  ≤  x ∧ x  ≤  ((k.val+1:ℕ):ℝ)*d := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases last : (n:ℝ)*d ≤ x
    · exact ⟨⟨n,Nat.lt_succ_self n⟩,last,upper⟩
    · have hn : 0 < n := by
        by_contra! h
        have hn : n=0 := by omega
        simp only [hn,Nat.cast_zero,zero_mul] at last
        exact last nonneg
      obtain ⟨k,lo,hi⟩ := ih hn (le_of_lt (lt_of_not_ge last))
      exact ⟨⟨k.val,k.isLt.trans (Nat.lt_succ_self n)⟩,lo,hi⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def projectionRange (g : Grid) (i c h : ℕ) : IntSpan :=
  let s := FineStrip.sineRange g.N (3*i+c) (3+h)
  ⟨(g.third:ℤ)*s.absLo, (g.third:ℤ)*s.absHi⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem mem_projectionRange (g : Grid) (hN : 0 < g.N) (i c h : ℕ)
    (θ β : ℝ) (theta : θ∈angleCell g.N i 1) (beta : β∈angleCell g.N c h) :
    (projectionRange g i c h).Contains ((g.third:ℝ)*|65536*Real.sin (3*θ+β)|) := by
  have angles : 3*θ+β ∈ angleCell g.N (3*i+c) (3+h) := by
    constructor
    · have l := add_le_add (mul_le_mul_of_nonneg_left theta.1 (by norm_num : (0:ℝ) ≤ 3)) beta.1
      convert l using 1 <;> push_cast <;> ring
    · have u := add_le_add (mul_le_mul_of_nonneg_left theta.2 (by norm_num : (0:ℝ) ≤ 3)) beta.2
      convert u using 1 <;> push_cast <;> ring
  let s := FineStrip.sineRange g.N (3*i+c) (3+h)
  have inside : s.Contains (65536*Real.sin (3*θ+β)) :=
    FineStrip.sineRange_mem _ _ _ hN _ angles.1 angles.2
  have lo : (s.absLo:ℝ)  ≤  |65536*Real.sin (3*θ+β)| := by
    simp only [IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,inside.1.trans (le_abs_self _),(neg_le_neg inside.2).trans (neg_le_abs _)⟩
  have hi : |65536*Real.sin (3*θ+β)|  ≤  (s.absHi:ℝ) := by
    simp only [IntSpan.absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(s.lo:ℝ)) (s.hi:ℝ))).trans
      (by simpa using inside.1),inside.2.trans (le_max_right _ _)⟩
  constructor
  · simpa [projectionRange,s] using mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg g.third : (0:ℝ) ≤ g.third)
  · simpa [projectionRange,s] using mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg g.third : (0:ℝ) ≤ g.third)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def GoodRow (g : Grid) (t : Table) (a w i : ℕ) : Prop :=
  ∀ k : Fin t.bins, ∃ s : Piece, s.stop=t.edge (k.val+1) ∧
    s.check (g.col a w i) g.H g.scale g.cap (t.score i k.val) (t.edge k.val)=true

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem checked_row (g : Grid) (t : Table) (a w i : ℕ) (col : CubicHeightColumn)
    (columnEq : g.col a w i = col) (ps : Array Piece)
    (ok : ∀ k : Fin t.bins, let s := ps[k.val]?.getD ⟨0,[],[]⟩
      s.stop=t.edge (k.val+1) ∧ s.check col g.H g.scale g.cap (t.score i k.val) (t.edge k.val)=true) :
    GoodRow g t a w i := by
  intro k
  exact ⟨_,(ok k).1,columnEq ▸ (ok k).2⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Rows (g : Grid) (t : Table) (a w l u : ℕ) : Prop :=
  ∀ i : ℕ, l  ≤  i → i  <  u → GoodRow g t a w i

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rows_single {g : Grid} {t : Table} {a w i : ℕ} (ok : GoodRow g t a w i) :
    Rows g t a w i (i+1) := by
  intro j lo hi
  have e : j=i := by omega
  exact e ▸ ok

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rows_join {g : Grid} {t : Table} {a w l m u : ℕ}
    (left : Rows g t a w l m) (right : Rows g t a w m u) : Rows g t a w l u := by
  intro i lo hi
  rcases lt_or_ge i m with h|h
  · exact left i lo h
  · exact right i h hi

/- The table entry selected by the phase of the cubic coefficient gives
a bound for the integral in height at every direction in the source cell. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem GoodRow.witness {g : Grid} {t : Table} {a w i c h : ℕ}
    (hN : 0 < g.N) (hH : 0 < g.H) (prod : g.H*g.scale=20000*65536)
    (heven : 2*(g.N/2)=g.N) (hend : a+w ≤ 2*g.N) (bins : 0 < t.bins)
    (extent : t.bins*t.stride=g.third*65536) (row : GoodRow g t a w i)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (φ β θ : ℝ) (top : p.coeff 4=(‖p.coeff 4‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ v : ℝ, |(p.coeff 3*exp ((v:ℂ)*I)).im|=‖p.coeff 3‖*|Real.sin (v+β)|)
    (hf : g.fourth.Contains (1000*‖p.coeff 4‖)) (hg : 1000*‖p.coeff 3‖=g.third)
    (ang : θ∈angleCell g.N i 1) (ph : φ∈angleCell g.N a w) (lb : β∈angleCell g.N c h) :
    HeightWitness p θ g.H g.cap (t.lower i (projectionRange g i c h) (2*g.cap) t.bins) := by
  let r := (p.coeff 3*exp (((3*θ:ℝ):ℂ)*I)).im/20
  have exactR : |r|=‖p.coeff 3‖*|Real.sin (3*θ+β)|/20 := by
    dsimp only [r]
    rw [abs_div, low (3*θ), abs_of_pos (by norm_num : (0:ℝ) < 20)]
  let proj := (20000*65536:ℝ)*|r|
  have value : proj=(g.third:ℝ)*|65536*Real.sin (3*θ+β)| := by
    rw [←hg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 65536)]
    dsimp only [proj]
    rw [exactR]
    ring
  have inside : (projectionRange g i c h).Contains proj := value ▸ mem_projectionRange g hN i c h θ β ang lb
  have e : (t.bins:ℝ)*t.stride=(g.third:ℝ)*65536 := by exact_mod_cast extent
  have factor : |65536*Real.sin (3*θ+β)|  ≤  65536 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 65536)]
    linarith only [abs_le.mpr (And.intro (Real.neg_one_le_sin (3*θ+β)) (Real.sin_le_one (3*θ+β)))]
  have upper : proj  ≤  (t.bins:ℝ)*t.stride := by rw [e,value]; gcongr
  obtain ⟨k,lo,hi⟩ := exists_uniform_cell t.bins bins proj t.stride
    (by dsimp only [proj]; positivity) upper
  have lo' : (t.edge k.val : ℝ)  ≤  proj := by simpa [Table.edge] using lo
  have hi' : proj  ≤  (t.edge (k.val+1) : ℝ) := by simpa [Table.edge] using hi
  have touch : t.meets (projectionRange g i c h) k.val := by
    constructor
    · exact_mod_cast inside.1.trans hi'
    · exact_mod_cast lo'.trans inside.2
  obtain ⟨piece,stop,passed⟩ := row k
  have limited : |r|  ≤  (g.third:ℝ) := by
    have hp' : proj  ≤  (g.third:ℝ)*65536 := upper.trans_eq e
    dsimp only [proj] at hp'
    linarith only [hp',abs_nonneg r]
  have enc := SexticWindows.column_encloses g.N i a w hN heven hend g.fourth
    g.third ‖p.coeff 4‖ r θ φ hf limited ang ph
  have denom : (g.col a w i).den = 20000*65536 := rfl
  have exactBand : (⟨t.edge k.val,piece.stop⟩:IntSpan).Contains
      (((g.col a w i).den:ℝ)*|r|) := by
    have scaleReal : ((20000*65536:ℕ):ℝ) = (20000*65536:ℝ) := by norm_num
    rw [denom,stop,scaleReal]
    exact ⟨lo',hi'⟩
  have certified := piece.witness (g.col a w i) g.H g.scale g.cap (t.score i k.val)
    hH (by rw [denom]; decide) (prod.trans denom.symm) (t.edge k.val) p hp (by omega) hc θ
    (exp (((6*θ:ℝ):ℂ)*I)) (((‖p.coeff 4‖/5:ℝ):ℂ)*exp (((4*θ+φ:ℝ):ℂ)*I)) r
    (norm_exp_ofReal_mul_I _) (fun h => sextic_slice_in_phase_coordinates p hd φ θ h top)
    ⟨enc.y,enc.x,enc.j,enc.s,enc.k,exactBand⟩ passed
  obtain ⟨two,one,h₂,h₁,mass,both,either⟩ := certified
  exact ⟨two,one,h₂,h₁,(t.lower_le _ _ _ _ _ k.isLt touch).trans mass,both,either⟩

end EHP.Certificates.SexticPhase


namespace EHP.Certificates.SexticPhase.Local
open Polynomial Complex Set Finset EHP.Certificates EHP.Certificates.SexticBands
open scoped ENNReal
def grid : SexticBands.Grid := ⟨256,128,10240000,64,⟨350,475⟩,600⟩
def scores : Array ℕ := #[0x25242322211e1d1a18151009,0x2d2c2a27262422201d19140a,0x3332302e2b282622201c150a,0x363534322f2d2926201c140c,0x3736353332312c28231b100e,0x3938363533312f2b241a1412,0x3b3937363432302e27191614,0x3c3a39363533312d261d1916,0x3c3b39383534312d24201b18,0x3e3c3a383634312c27231e1a,0x3e3d3b383734302c2926211c,0x3e3d3b3a3734312e2b28221c,0x403e3c3a373532302d2a241e,0x403e3d3a383634312e2b2620,0x40403e3c39373532302b2822,0x41413f3d3a383633312d2822,0x42413f3d3b393734322e2924,0x4442403e3c3a3835322f2924,0x4543413f3d3b3836332f2924,0x444341403d3b3936332f2a26,0x454442403e3c3937332f2a26,0x464442413e3c3a3834312b26,0x464443413f3d3b3834312b26,0x444342403e3c3a3734302b26,0x4442413f3d3b383633302b26,0x4341403e3c3a3735312f2a24,0x42403f3d3b393634312d2924,0x413f3d3c3a383533302b2722,0x403e3c3b393734322f2a2622,0x3e3d3b39383533302d2a2520,0x3e3c3a383634312f2c282320,0x3e3c3a373432302d2a26211e,0x3d3b393734302e2b28231f1c,0x3c3a393634312a2825211d1a,0x3b3a373633312c25221f1b18,0x3b38373533302d211d1a1916,0x3938363432302b231b181614,0x38373433322e282216151412,0x363533322e2c27211a121110,0x3534302d2b25231f1a100e0c,0x2f2b2a282624211e1a140b0a,0x2a29252423211e1c18130906,0x242321201e1c1a1815100900,0x27252423211e1d1a17130d00,0x2c2b2a282622201c1a150f06,0x2e2d2b2a292725221d18120a,0x302e2d2b2a282624211b160d,0x32302e2d2b292725221e1810,0x3332302e2d2b282623211a13,0x353332302e2c292724211d15,0x363533312f2d2a2825221e1b,0x38363432312e2b2926231f1f,0x38363433312f2c2a27242023,0x3937363432302d2b27242025,0x3a39373533312e2b28242129,0x3b39373533312e2c2925202b,0x3c3a383634322f2c2925212b,0x3c3a383635312f2c2925222f,0x3d3b393734322f2d2925222f,0x3d3b393634322f2c29252330,0x3d3a39373532302c2825242f,0x3d3b393735322f2c2826282f,0x3d3b393734322f2c28272b30,0x3d3b3a3735322f2c29272d30,0x3d3b393734322f2b29282c2f,0x3d3b393635322f2b29272c2e,0x3c3a383634312e2a29282b2e,0x3c39373633302d2928272b2c,0x3b393735322f2c2a2927292c,0x3a383634312e2c292827292a,0x39373433302d2b2827262829,0x383634312f2c292726252628,0x373533302d2a282625242426,0x3534312f2d2a262524232325,0x3432302d2b28252423222123,0x322f2e2b2826232221201f22,0x302d2c2926222221201f1e20,0x2c2b282523201f1f1e1d1c1d,0x282724221f1f1e1d1c1c1b1b,0x2322201e1d1c1b1b1a191919,0x1e1d1a1a1a19191817171617,0x181717171616161515141413,0x131312121212111111101010,0x120e0e0e0e0e0d0d0d0d0c0c,0x110b06060606060606060606,0x100b04000000000000000000,0x120f0a000000000000000000,0x16120e050000000000000000,0x1d19130c0000000000000000,0x1f1d19130800000000000000,0x201e1b161000000000000000,0x221f1c191409000000000000,0x23201e1a1710000000000000,0x24221f1c1813060000000000,0x2523201d1a150c0000000000,0x2624211e1a160f0000000000,0x2725221f1b18120400000000,0x282623201d18130a00000000,0x292724211e1a150e00000000,0x2a2825221f1b161100000000,0x2b292623201c181104000000,0x2c292724201d18130a000000,0x2c2a2725211d19140c000000,0x2d2b2825221e1a160f000000,0x2e2b2926231f1b1610000000,0x2d2b292624201c1711050000,0x2e2c2a2723201c18120a0000,0x2f2d292724211d18140c0000,0x2e2c2a2724201d19140d0000,0x2e2b292624211d19150f0000,0x2e2c292724211d1a150f0300,0x2d2b292623201d1915100700,0x2d2a282624201d1a15100a00,0x2c2a282523201d1915110b00,0x2c292725221f1c1916110b00,0x2b282624211f1c1815100c00,0x2b282623211e1b1815110c03,0x29272522201d1a1714110c06,0x282623221f1d1a1613100d07,0x262422211e1b191613100c07,0x2422201f1c1a1715120f0c07,0x20201e1c1a181513100d0b0a,0x1e1c1a19171613110e0c0b0a,0x1a1817151412110f0d0c0b0a,0x15141311100e0e0c0c0b0a09,0xf0f0d0c0c0a0a0a09090807,0xc0707070707070606060505,0x90300000000000000000000,0xd0900000000000000000000,0x140b03000000000000000000,0x15130f060000000000000000,0x1715110c0800000000000000,0x1916120f0b05000000000000,0x1a1715110d08000000000000,0x1c1a16130e09020000000000,0x1d1b18140f0b030000000000,0x1f1c1914110c050000000000,0x201d1a16120d050000000000,0x211e1a17130d050000000000,0x211e1b18130e060000000000,0x221f1c19140f070000000000,0x23201d19150f070000000000,0x24211d1a1610080000000000,0x25221e1b1610080000000000,0x25221f1b1610080000000000,0x25221f1c1711090000000000,0x2623201c1712090000000000,0x2723211d1913090000000000,0x2723211d1913090000000000,0x2724201d18120a0000000000,0x2624201c1812090000000000,0x25231f1b1711080000000000,0x26221f1b1711080000000000,0x25221f1a1610070000000000,0x24211e1b1610060000000000,0x23201e19150f050000000000,0x23201d18140e040000000000,0x221f1c18140d030000000000,0x211f1b17130d000000000000,0x201d1a16110c000000000000,0x1f1c1915110a000000000000,0x1e1b1815100a000000000000,0x1d1a17130e08000000000000,0x1c1915120d07000000000000,0x1b1714100c05000000000000,0x1816120e0900000000000000,0x1713100b0600000000000000,0x16120e060000000000000000,0x141000000000000000000000,0xb0300000000000000000000,0x80000000000000000000000,0x50505050504040404040404,0xa0a0a0a0909090908080707,0x1110100e0d0d0c0c0b0b0a0a,0x1715141312110f0f0e0d0c0c,0x1c1a1917161312100f0e0e0d,0x201e1d1b1817151210100f0e,0x22211f1e1c1917141111100e,0x262421201e1b181613100f0e,0x282624221f1d1a1714110f0d,0x2a272624211e1c1916120f0c,0x2b29272522201d1a17130f0a,0x2c2a282523201e1b1813100a,0x2d2b292624211e1b18141009,0x2d2b292725221f1c19140f08,0x2e2c2a272523201c18140f07,0x2f2d2a282522201c18140e05,0x2f2e2b292623201c19140e00,0x302d2b292623201d18140d00,0x302e2b292624211c18130c00,0x312e2c2a2723201c17120a00,0x302e2c292624201c17120700,0x312e2c2a26231f1c16100000,0x302e2b2926221f1b150f0000,0x302e2a2825221f1a150d0000,0x2f2d2b2725221e1a140a0000,0x2e2c2a2724211d1812070000,0x2d2b292623201c1711000000,0x2d2b2826221f1a160f000000,0x2c2a2725211d1a150c000000,0x2b292624201d191408000000,0x2a2825231f1c181100000000,0x292724221e1b160f00000000,0x282623211e19140b00000000,0x272522201c18120000000000,0x2624211e1b160f0000000000,0x2523201d1a15090000000000,0x23221f1c1711000000000000,0x22201e19140a000000000000,0x211e1a160e00000000000000,0x1e1a15100800000000000000,0x1815110c0000000000000000,0x15120e080000000000000000,0x120f0b000000000000000000,0x17130b090909090909080808,0x1a100f0f0f0f0e0e0e0e0d0d,0x161514141414131312121111,0x1b1818181717161615151415,0x211f1d1c1b1b1a1a19181817,0x262522201e1e1d1d1c1b1a1a,0x2a292725221f1f1e1d1c1b1d,0x2e2c2b28262221201f1e1e1f,0x30302d2b2825232322212020,0x3432302d2b27252422222122,0x3633322f2c29272525242324,0x373634312e2b272626252426,0x39363532302d292727262527,0x3a383534312e2a2828272628,0x3b393634322f2c292827282a,0x3b3a373533302d2a2928292b,0x3c3b383634312e2b2a292b2c,0x3d3b393734322f2b2a292b2e,0x3d3c3a373532302c2a292c2e,0x3e3c3a383633302c2b2a2d2f,0x3e3c3a393634312d2b292e30,0x3f3d3a383633302d2a292e30,0x3e3c3b383634312e2a292d31,0x3e3c3a383533302d2a282c31,0x3e3c3a383633312e29272831,0x3d3b3a383634302d2a272531,0x3d3b39373533302e29272531,0x3d3c3a383533312d2a272532,0x3c3b39373532302d2a262331,0x3c3a39373532302d2a272332,0x3b39383634322f2d2a26222f,0x3b39373634322f2c2926222d,0x3a38363433312e2c2926222a,0x38373533312f2d2b28252128,0x38363533312f2c2a28242027,0x36353332302e2b2927232025,0x353332302e2d2b2826231f21,0x3332302f2d2b292725221d1d,0x31302e2d2b2a282624201a17,0x2f2e2c2b2a282625201c1712,0x2d2c2b2a2825221f1c19150f,0x2827262423221f1d1a17130c]
def table : Table := ⟨12,3276800,fun i k => ((scores[i]?.getD 0) >>> (8*k))%256⟩
def mass : Fin 32 → ℕ → ℕ := fun k i => (((#[0x90910181a1d1e2122222324242525252525252524232322211e1d1a18151009,0xa0a14191d20222426272a2c2c2d2d2d2d2d2d2d2c2c2a27262624201d19140a,0xa0a151c202226282b2e30303233333333333333323230302e2b282622201c0a,0xc0c0c141c26292d2f323234353536363636363636353534322f2d2926201c14,0xe0e0e101b23282c31323335363637373737373737363635333332312c281b10,0x141212121a242b2f31333536363838393939393939393836363533312f2b241a,0x161414141619272e323434363739393b3b3b3b3b3b3b393937363432302e2719,0x19161616191d262d3133353639393a3c3c3c3c3c3c3c3a3a3936363533312d26,0x201b1818181b242d3134353838393b3b3c3c3c3c3c3c3c3b3939383534312d24,0x231e1a1a1a1e23272c313436383a3c3c3e3e3e3e3e3e3e3c3c3a383636342c27,0x29261c1c1c2126292c303437383b3b3d3e3e3e3e3e3e3e3d3d3b3b383734302c,0x2b28221c1c1c22282e3134373a3a3b3d3d3e3e3e3e3e3e3e3d3d3b3a3734312e,0x302a241e1e1e242a2d303235373a3c3e3e404040404040403e3e3c3a3a373532,0x312e2b262020202b2e313436383a3d3d3e3e404040404040403e3d3d3a383634,0x32302b28222222282b30323739393c3e40404040404040404040403e3c393735,0x36333128222222282d313336383a3d3f3f414141414141414141413f3d3d3a38,0x3734322e2924242429323437393b3d3d3f414142424242424242413f3f3d3b39,0x3a35322f29242424292f3235383a3c3e404242444444444444444242403e3c3c,0x3b3836332f242424292f3336383b3d3f41414345454545454545434341413f3d,0x3b3936332f2a2626262a2f36393b3d404041434344444444444444434341403d,0x3e3c39372f2a2626262a2f3337393c3e40424444454545454545454444424040,0x3e3c3a3834312b2626263134383a3c3e41424244444646464646464644424241,0x3f3d3b3834312b2626262b3134383d3f3f414344444646464646464644444341,0x403e3c3a37342b2626262b3034373a3c3e404242434444444444444443434240,0x3f3d3b383633302b2626262b3336383b3d3f3f41424244444444444444424141,0x3e3c3c3a35312f2a2424242a2f3135373a3c3e40414143434343434343414140,0x3f3d3b393634312d242424292d313436393b3d3f3f404242424242424240403f,0x3d3c3a383533302b27222222272b3335383a3c3c3d3f3f414141414141413f3f,0x3c3b3b393734322a26222222262a2f323437393b3c3e3e404040404040403e3e,0x3b3b39383533302d2a252020202a2d30333538393b3b3d3d3e3e3e3e3e3e3e3d,0x3c3a383634312f2c282320202023282c2f343636383a3c3c3e3e3e3e3e3e3e3c,0x3c3a37373432302d2a211e1e1e21262a2d303234373a3a3c3e3e3e3e3e3e3e3c,0x3b39393734302e2b28231f1c1c1c1f282b2e30343737393b3b3d3d3d3d3d3d3d,0x3a3a39363434312825211d1a1a1a1d2125282a313436393a3a3c3c3c3c3c3c3c,0x3a3a37373633312c25221f1818181b1f22252c31333637373a3b3b3b3b3b3b3b,0x3b3838373533302d211d1a19161616191a212d303335353738383b3b3b3b3b3b,0x39383836343432302b23181614141416181b232b303234363838393939393939,0x383837343433322e2822161514121212151622282e3233343437373838383838,0x3636353533322e2c27211a121110101011121a212c2e2e323335353636363636,0x35353434302d2d2b25231f1a0e0c0c0c0e101a1f23252b2d3030343535353535,0x2f2f2f2b2a2a282624211e1a140b0a0a0a0b1a1e21242628282a2b2b2f2f2f2f,0x2a2a2a292925242323211c1813090606060913181c1e2123242529292a2a2a2a,0x24242423232121201e1c1a181510000000091015181a1c1e2021212324242424,0x2727272725252423211e1d1a17130d0000000d131a1d1e212323242525272727,0x2c2c2c2c2b2b2a28282622201c150f0606060f151a1c202226282a2b2b2c2c2c,0x2e2e2e2e2e2d2b2b2a292725221d18120a0a0a181d222527292a2b2b2d2d2e2e,0x30303030302e2e2d2b2a282624211b160d0d0d161b2124282a2a2b2d2e2e3030,0x323232323230302e2d2d2b2927252218101010181e222527292b2d2e2e303232,0x3333333333333230302e2d2b282623211a1313131a2326282b2d2e2e30323233,0x353535353535333332302e2e2c2724211d1515151d212427292c2e3032333335,0x36363636363635353333312f2d2a2825221b1b1b1e2225282a2d2f3133333536,0x3838383838383836363432312e2b2926231f1f1f1f1f23292b2e313232343636,0x383838383838383636343333312f2c2a24202020202024272a2c2f3133343636,0x37393939393939393736363432302d2b27242020202024272b2d303234363637,0x393a3a3a3a3a3a3a3939373533312e2b2824212129212124282b313333353739,0x393b3b3b3b3b3b3b393937353533312e2c29202020202025292c2e3133353737,0x3a3a3c3c3c3c3c3c3c3a38383634322f2c29252121212121292c2f3234363638,0x3a3a3c3c3c3c3c3c3c3a3a38363535312c292522222f222225292c2f31353638,0x393b3d3d3d3d3d3d3d3b3b39393734322f2d29252222222225292d2f32343739,0x393b3b3d3d3d3d3d3d3d3b3b393634322f2c29252323232323252c2f32343636,0x393a3a3d3d3d3d3d3d3d3a3a3937373532302c25242424242425282c30323537,0x39393b3b3d3d3d3d3d3d3d3b39393735322f2c28262628282626282c2f323537,0x37393b3b3d3d3d3d3d3d3d3b3b393734322f2c2827272b30272727282c323434,0x373a3a3b3d3d3d3d3d3d3d3b3b3a373735322f2c2927272d2d2727292c2f3235,0x3737393b3b3d3d3d3d3d3d3d3b39393734322f2b2928282c2c2828292b2f3234,0x3536393b3b3d3d3d3d3d3d3d3b3b39363535322b292727272e2c2727292b2f32,0x343638383a3c3c3c3c3c3c3c3a3a38383634312e2a2928282b2b2828292a2e31,0x3336363739393c3c3c3c3c3c3c3939373633302d292827272b2b272727292d30,0x2f32353739393b3b3b3b3b3b3b3939373535322f2c2a27272729292727292a2c,0x2e3134363638383a3a3a3a3a3a3a38363634312e2c292827272929272728292c,0x2d3030333437373939393939393937373433302d2b2827262628292626262728,0x292c2f313434363838383838383836363431312f2c2927262525262625252627,0x282a2d303033353537373737373737353333302d2a2826252424242424242526,0x25262a2d2f313434353535353535353434312f2d2d2a25242323232523232324,0x2425282b2d30303234343434343434323230302d2b2825242322212121212223,0x222326282b2b2e2f2f323232323232322f2f2e2b2826232221201f1f1f1f1f20,0x2021222226292c2d2d303030303030302d2d2c2929262222211f1e1e1e1e1e1f,0x1e1f1f20232528282b2b2c2c2c2c2c2c2c2b28282523201f1f1e1d1c1c1c1c1d,0x1c1c1d1f1f1f2224272728282828282828272724221f1f1e1d1c1c1b1b1b1b1b,0x191a1b1b1c1d1e202022232323232323232222201e1e1d1c1b1b1a1919191919,0x16171819191a1a1a1a1d1d1e1e1e1e1e1e1e1d1a1a1a1a191918171716161616,0x1414151516161617171717181818181818181717171716161615151414131313,0x1010111111121212121213131313131313131313121212121211111110101010,0xc0c0d0d0d0e0e0e0e0e0e0e121212121212120e0e0e0e0e0e0d0d0d0d0c0c0c,0x60606060606060606060b0b111111111111110b0b0606060606060606060606,0x4040b0b101010101010100b0404000000000000000000,0xa0f0f121212121212120f0f0a000000000000000000,0x50e0e121616161616161612120e050500000000000000,0xc0c1319191d1d1d1d1d1d1d1913130c00000000000000,0x813191d1d1f1f1f1f1f1f1f1d1d191308080000000000,0x10161b1b1e202020202020201e1e1b1b16100000000000,0x91419191c1f1f222222222222221f1f1c19140900000000,0x10171a1e20202323232323232320201e1a1a1710000000,0x613181c1f1f222224242424242424221f1f1c1813060000,0x151a1a1d202323252525252525252323201d1a150c0000,0xf161a1e212124262626262626262424211e1e1a160f00,0x412181b1f1f222525272727272727272522221f1b181204,0xa13181d2023262628282828282828262623201d1d180a,0xe00000000000000000e151a1e212424272929292929292927272424211e1a15,0x11000000000000000011161b1f22222528282a2a2a2a2a2a2a282825221f1b16,0x1811000000000000000411181c20232629292b2b2b2b2b2b2b2929262323201c,0x18130a0000000000000a13181d2024272729292c2c2c2c2c2c2c29272724201d,0x19140c000000000000000c141d212125272a2a2c2c2c2c2c2c2c2a2a2725211d,0x1e1a160f0000000000000f161a1e222528282b2d2d2d2d2d2d2d2b2b28252522,0x1f1b161000000000000010161b1f232626292b2b2e2e2e2e2e2e2e2b29292623,0x242017110500000000000511171c202426292b2b2d2d2d2d2d2d2d2b2b292624,0x23201c18120a000000000a12181c2023272a2a2c2e2e2e2e2e2e2e2c2c2a2a27,0x24211d18140c00000000000c181d21242727292d2d2f2f2f2f2f2f2f2d2d2927,0x2724201d190d00000000000d14191d2024272a2c2c2e2e2e2e2e2e2e2c2c2a27,0x2624211d19150f000000000f15191d21242629292b2b2e2e2e2e2e2e2e2b2929,0x2724211d1a150f03000000030f151a21242427292c2c2e2e2e2e2e2e2e2c2c29,0x262623201d191507000000071015191d20232629292b2d2d2d2d2d2d2d2b2b29,0x282624201d1a15100a0000000a151a1d20242626282a2a2d2d2d2d2d2d2d2a28,0x28252323201915110b0000000b1115191d202325282a2a2c2c2c2c2c2c2c2a2a,0x272725221f1c1916110000000b1116191c1f22252727292c2c2c2c2c2c2c2929,0x282624211f1c1815100c0000000c10181c1f2124242628282b2b2b2b2b2b2b28,0x28262323211e1b18110c0303030c1115181b1e21232628282b2b2b2b2b2b2b28,0x27252522201d1a1714110c0606061114171a1d20222525272729292929292929,0x262623221f1d1a1613100d0707070d1013161d1f1f2223262628282828282828,0x24242221211e1b1916130c0707070c101316191b1e2122222426262626262626,0x242220201f1c1a1715120f0c0707070c1215171a1c1f1f202222242424242424,0x2020201e1c1a1a1813100d0b0a0a0a0b0d101315181a1c1e2020202020202020,0x1e1c1c1a1a19171613110e0c0a0a0a0b0c0e11131617191a1a1c1e1e1e1e1e1e,0x1a1a181817151412110f0d0c0b0a0a0a0b0c0f11121415151718181a1a1a1a1a,0x15151414131111100e0e0c0b0a0909090a0b0c0c0e0e10111314141515151515,0xf0f0f0f0d0d0c0c0a0a0a09090807070709090a0a0a0c0c0d0d0f0f0f0f0f0f,0xc0c0c070707070707070606060505050505060606070707070707070c0c0c0c,0x909090303000000000000000000000000000000000000000000000309090909,0xd0d0d0d090000000000000000000000000000000000000000000009090d0d0d,0x141414140b0b0300000000000000000000000000000000000000030b0b141414,0x1515151513130f0f0600000000000000000000000000000000060f0f13151515,0x17171717171515110c080000000000000000000000000000080c0c1115151717,0x19191919191616120f0f0b05000000000000000000000000050b0f1216161919,0x1a1a1a1a1a1a171515110d08000000000000000000000000080d11151517171a,0x1c1c1c1c1c1c1a1a16130e09020000000000000000000000090e0e13161a1a1c,0x1d1d1d1d1d1d1b1b1814140f0b0300000000000000000000030b0f1418181b1d,0x1f1f1f1f1f1f1f1c191914110c0500000000000000000000050c111414191c1c,0x202020202020201d1d1a1612120d0000000000000000000000050d12161a1d1d,0x212121212121211e1e1a1a17130d0500000000000000000000050d13171a1a1e,0x1e212121212121211e1e1b18130e0600000000000000000000060e1318181b1e,0x1f222222222222221f1f1c1919140f0700000000000000000000070f14191c1f,0x202023232323232323201d1d19150f0700000000000000000000070f15191d1d,0x21212424242424242421211d1a16100800000000000000000000001016161a1d,0x1e222525252525252522221e1b1b161008000000000000000000000810161b1e,0x1f222225252525252525221f1f1b161008000000000000000000000810161b1b,0x1f22222525252525252522221f1c17171100000000000000000000000911171c,0x20202326262626262626232320201c171209000000000000000000000912171c,0x1d212323272727272727272323211d191309000000000000000000000913191d,0x1d212323272727272727272323211d1d19130900000000000000000000091319,0x1d20202424272727272727272420201d18120a000000000000000000000a1218,0x181c202424262626262626262424201c18120900000000000000000000001218,0x171b1f1f232525252525252523231f1b1b171108000000000000000000000811,0x171b1b1f222226262626262626221f1f1b171108000000000000000000000811,0x10161a1f22222525252525252522221f1a161610000000000000000000000007,0x10161b1e1e212424242424242421211e1e1b1610060000000000000000000006,0xf1519191e20202323232323232320201e19150f050000000000000000000005,0x40e14181d20202323232323232320201d1818140e0400000000000000000000,0x30d14181c1c1f1f222222222222221f1c1c18140d0300000000000000000000,0xd1313171b1f1f212121212121211f1f1b17130d0000000000000000000000,0xc11161a1a1d202020202020201d1d1a1616110c00000000000000000000,0xa111515191c1c1f1f1f1f1f1f1f1c191915110a00000000000000000000,0xa1015181b1b1e1e1e1e1e1e1e1b1b181510100a000000000000000000,0x80e1317171a1d1d1d1d1d1d1d1a1a1717130e08000000000000000000,0x70d12121519191c1c1c1c1c1c1c191915120d07000000000000000000,0x50c101417171b1b1b1b1b1b1b17171410100c050000000000000000,0x90e12121616181818181818181612120e09000000000000000000,0x6060b101313171717171717171313100b06000000000000000000,0x60e0e121616161616161612120e0606000000000000000000,0x10101414141414141410000000000000000000000000,0x3030b0b0b0b0b0b0b03030000000000000000000000,0x808080808080800000000000000000000000000,0x404040404040405050505050505050505050505050505050504040404040404,0x707070808090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a09090909080707,0xa0a0a0b0b0c0c0d0d0e10101010111111111111111010100e0d0d0c0c0b0b0a,0xc0c0c0c0d0e0f11121213141515171717171717171515141312110f0f0e0d0c,0xd0d0d0e0e0f101213161719191a1c1c1c1c1c1c1c1a1a191717161312100f0e,0xf0e0e0e0f10121517181b1b1d1e1e202020202020201e1d1d1b181715121010,0x100e0e0e1011111417191c1e1f21212222222222222221211f1e1c1c19141111,0x100e0e0e0f101316181b1e202121242626262626262624242121201e1b181613,0x110f0d0d0d0f11171a1d1f222224262628282828282828262624221f1d1a1714,0x120f0c0c0c0f1216191c1e21242627272a2a2a2a2a2a2a2727262424211e1c19,0x17130f0a0a0a13171a1d202225272729292b2b2b2b2b2b2b2927272522201d1a,0x1813100a0a0a1013181b20232325282a2a2c2c2c2c2c2c2c2a2a282523201e1b,0x1b18100909091014181b1e21242629292b2d2d2d2d2d2d2d2b2b29262624211e,0x1c19140f0808080f191c1f22252727292b2b2d2d2d2d2d2d2d2b29292725221f,0x1c18140f0707070f14181c202325272a2c2c2e2e2e2e2e2e2e2c2c2a27252523,0x201c18140505050e14181c202225282a2a2d2f2f2f2f2f2f2f2d2d2a2a282522,0x201c19140e0000000e141c20232629292b2e2e2f2f2f2f2f2f2f2e2e2b292623,0x23201d140d0000000d14181d202326292b2d2d303030303030302d2d2b292926,0x24211c18130c00000013181c212426292b2b2e2e303030303030302e2b2b2926,0x23201c17120a0000000a12171c2327272a2c2e2e313131313131312e2e2c2a27,0x2624201c17070000000712171c202426292c2c2e303030303030302e2e2c2929,0x26231f1c16100000000000161c1f23262a2a2c2e2e313131313131312e2c2c2a,0x2626221b150f00000000000f151b1f2226292b2e2e303030303030302e2e2b29,0x2825221f1a150d000000000d151a1f2225282a2a2e303030303030302e2e2a2a,0x2725221e1a140a00000000000a1a1e222527272b2d2d2f2f2f2f2f2f2f2d2d2b,0x272724211d180700000000000712181d2124272a2c2c2e2e2e2e2e2e2e2c2c2a,0x292623201c171100000000000011171c20232629292b2b2d2d2d2d2d2d2d2b29,0x2826221f1a160f000000000000000f161f222226282b2b2d2d2d2d2d2d2d2b2b,0x272525211d1a150c0000000000000c151a1d212527272a2c2c2c2c2c2c2c2a2a,0x262624201d1914080000000000000814191d2024242629292b2b2b2b2b2b2b29,0x2825231f1f1c1100000000000000000011181c1f232528282a2a2a2a2a2a2a28,0x272424221e1b160f00000000000000000f161b1e222424272929292929292927,0x262623211e19140b00000000000000000b14191e212123262628282828282828,0x25252220201c18120000000000000000000012181c2022252527272727272727,0x262421211e1b160f000000000000000000000f161b1e21212424262626262626,0x252323201d1a15090000000000000000000000151a1a1d202323252525252525,0x2322221f1c1c171100000000000000000000000011171c1f1f22232323232323,0x2222201e1e19140a0000000000000000000000000a1419191e20202222222222,0x21211e1e1a160e0e00000000000000000000000000000e161a1e1e2121212121,0x1e1e1a1a151510080000000000000000000000000000081015151a1e1e1e1e1e,0x1818181515110c000000000000000000000000000000000c0c11151518181818,0x15151512120e080800000000000000000000000000000000080e121215151515,0x121212120f0b0b0000000000000000000000000000000000000b0b0f0f121212,0x1717171713130b090909090909080808080808080909090909090b1313171717,0x1a1a1a1a10100f0f0f0f0f0e0e0e0d0d0d0d0d0e0e0e0e0f0f0f0f0f101a1a1a,0x1616161616151414141414131312121111111111121313141414141415151616,0x1b1b1b1b1b181818181717171615151414151414151516161717181818181b1b,0x21212121211f1f1d1d1c1b1b1a1a19181717171818191a1a1b1b1c1d1d1f2121,0x262626262626252522201e1e1d1d1c1b1a1a1a1a1a1b1d1d1e1e202022252526,0x2a2a2a2a2a2a2929272525221f1f1e1c1b1b1b1b1b1c1d1e1f1f22252729292a,0x2e2e2e2e2e2e2e2c2b2b28262221201f1e1e1e1e1e1e1f20212226282b2b2c2c,0x3030303030303030302d2b28252323222120202020202122232528282b2d3030,0x343434343434343232302d2d2b27252422212121212122222425272b2d303032,0x33363636363636363332322f2c29272525242323232323252527292c2f2f3233,0x3637373737373737363634312e2e2b2626252424262424252626272b2e313436,0x36393939393939393636353532302d2927272625252525262727292d30323535,0x38383a3a3a3a3a3a3a38383534312e2a282827262626262627282a2e31343435,0x39393b3b3b3b3b3b3b3939363434322f2c292727272828272728292c2f323436,0x373a3a3b3b3b3b3b3b3b3a37373533302d2a29282829292828292a2d30333537,0x383b3b3c3c3c3c3c3c3c3b3b383634312e2b2a29292b2c2929292a2b31343436,0x39393b3d3d3d3d3d3d3d3b3b39373734322f2b2a29292b2b29292a2b2f323437,0x373a3c3c3d3d3d3d3d3d3d3c3a3a373532302c2a29292c2c29292a2c30323537,0x383a3c3c3e3e3e3e3e3e3e3c3c3a383636332c2b2a2a2a2f2d2a2a2b2c303336,0x393a3a3c3e3e3e3e3e3e3e3c3c3a3a393634312d2b29292e2e29292b2d313436,0x38383a3d3d3f3f3f3f3f3f3f3d3d3a383633302d2a29292e2e2929292d303336,0x36383b3c3c3e3e3e3e3e3e3e3c3c3b38383634312e2929292d2d29292a2e3134,0x35383a3a3c3c3e3e3e3e3e3e3e3c3a3a383533302d2a28282c2c28282a2d3033,0x3636383a3c3c3e3e3e3e3e3e3e3c3c3a383633312e2927272831272727292e33,0x3436383a3a3b3d3d3d3d3d3d3d3b3b3a38383634302d2a2525252525272a2d30,0x33353737393b3b3d3d3d3d3d3d3d3b3939373533302e29272525252525292e30,0x313335383a3c3c3d3d3d3d3d3d3d3c3c3a383535332d2a272525322525272a2d,0x3032353739393b3c3c3c3c3c3c3c3b3b3939373532302d2a2623232323262a2d,0x3032353737393a3a3c3c3c3c3c3c3c3a3a39373532302d2a272323232323272d,0x2d2f3234363839393b3b3b3b3b3b3b393938363634322f2d262222222222262a,0x2c2f323436373739393b3b3b3b3b3b3b3937373634322f2c2926222222222629,0x292c313333343638383a3a3a3a3a3a3a3838363433312e2c292622222a222226,0x282b2d2f3133353537383838383838383737353333312f2d2b28212121212125,0x282a2c2f3133333536363838383838383836353533312f2c2a28242020202020,0x2327292b2e3032333535363636363636363535333230302e2927232020252020,0x2326282b2d2e303232333535353535353533333232302e2d2b2826231f1f1f1f,0x1d2227292b2d2f2f303232333333333333333232302f2d2b292725221d1d1d1d,0x1a202426282a2b2d2e30303131313131313130302e2d2d2b2a2826201a171717,0x121c202526282a2b2c2c2e2e2f2f2f2f2f2f2f2e2c2c2b2a282625201c171212,0xf15191c1f2528282a2b2c2c2d2d2d2d2d2d2d2c2c2b2a2825221f1c19150f0f,0xc13171a1d1f22232426262728282828282828272726242423221f1d1a130c0c] : Array ℕ)[i]?.getD 0) >>> (8*k.val))%256

def rA032W011I000Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨17,26⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨14,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨12,22⟩,false,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨11,23⟩,false,0⟩,⟨⟨23,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨10,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨9,12⟩,false,0⟩,⟨⟨12,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,30⟩,false,0⟩,⟨⟨30,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨9,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,31⟩,false,0⟩,⟨⟨31,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,32⟩,false,0⟩,⟨⟨32,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨8,12⟩,false,0⟩,⟨⟨12,16⟩,false,0⟩,⟨⟨16,25⟩,false,0⟩,⟨⟨25,33⟩,false,0⟩,⟨⟨33,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨8,12⟩,false,0⟩,⟨⟨12,16⟩,false,0⟩,⟨⟨16,25⟩,false,0⟩,⟨⟨25,34⟩,false,0⟩,⟨⟨34,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨8,12⟩,false,0⟩,⟨⟨12,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,35⟩,false,0⟩,⟨⟨35,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨8,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,35⟩,false,0⟩,⟨⟨35,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row0 : GoodRow grid table 32 11 0 :=
  checked_row grid table 32 11 0 ⟨1310720000,⟨-60000,96480000⟩,⟨1307100000,1310720000⟩,⟨35106400,67907900⟩,⟨-62703800,-33016200⟩,⟨79265200,116179300⟩,⟨0,0⟩⟩ (by rfl) rA032W011I000Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound0 : ∀ k : Fin 32, mass k 0 ≤ table.lower 0 (projectionRange grid 0 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I001Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨20,24⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨14,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,28⟩,false,0⟩,⟨⟨28,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨12,24⟩,false,0⟩,⟨⟨24,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨11,25⟩,false,0⟩,⟨⟨25,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,32⟩,false,0⟩,⟨⟨32,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨10,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,33⟩,false,0⟩,⟨⟨33,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨10,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,34⟩,false,0⟩,⟨⟨34,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,35⟩,false,0⟩,⟨⟨35,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,36⟩,false,0⟩,⟨⟨36,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row1 : GoodRow grid table 32 11 1 :=
  checked_row grid table 32 11 1 ⟨1310720000,⟨96360000,192380000⟩,⟨1296460000,1307220000⟩,⟨39223800,72946700⟩,⟨-60045700,-30905000⟩,⟨80375400,117245200⟩,⟨0,0⟩⟩ (by rfl) rA032W011I001Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound1 : ∀ k : Fin 32, mass k 1 ≤ table.lower 1 (projectionRange grid 1 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I002Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨18,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨14,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,32⟩,false,0⟩,⟨⟨32,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨11,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,33⟩,false,0⟩,⟨⟨33,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,34⟩,false,0⟩,⟨⟨34,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,34⟩,false,0⟩,⟨⟨34,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨10,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,35⟩,false,0⟩,⟨⟨35,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row2 : GoodRow grid table 32 11 2 :=
  checked_row grid table 32 11 2 ⟨1310720000,⟨192260000,287240000⟩,⟨1278800000,1296580000⟩,⟨43246000,77810700⟩,⟨-57349600,-28775600⟩,⟨81436600,118238900⟩,⟨0,0⟩⟩ (by rfl) rA032W011I002Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound2 : ∀ k : Fin 32, mass k 2 ≤ table.lower 2 (projectionRange grid 2 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I003Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,25⟩,false,0⟩,⟨⟨25,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,25⟩,false,0⟩,⟨⟨25,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,10⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row3 : GoodRow grid table 32 11 3 :=
  checked_row grid table 32 11 3 ⟨1310720000,⟨287120000,380540000⟩,⟨1254220000,1278920000⟩,⟨47164600,82488500⟩,⟨-54621200,-26629400⟩,⟨82448800,119162300⟩,⟨0,0⟩⟩ (by rfl) rA032W011I003Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound3 : ∀ k : Fin 32, mass k 3 ≤ table.lower 3 (projectionRange grid 3 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I004Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,12⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row4 : GoodRow grid table 32 11 4 :=
  checked_row grid table 32 11 4 ⟨1310720000,⟨380420000,471780000⟩,⟨1222820000,1254340000⟩,⟨50968400,86964900⟩,⟨-51858600,-24466400⟩,⟨83412000,120013500⟩,⟨0,0⟩⟩ (by rfl) rA032W011I004Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound4 : ∀ k : Fin 32, mass k 4 ≤ table.lower 4 (projectionRange grid 4 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I005Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,12⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row5 : GoodRow grid table 32 11 5 :=
  checked_row grid table 32 11 5 ⟨1310720000,⟨471660000,560460000⟩,⟨1184800000,1222940000⟩,⟨54650400,91234200⟩,⟨-49063700,-22288000⟩,⟨84324800,120790600⟩,⟨0,0⟩⟩ (by rfl) rA032W011I005Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound5 : ∀ k : Fin 32, mass k 5 ≤ table.lower 5 (projectionRange grid 5 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I006Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row6 : GoodRow grid table 32 11 6 :=
  checked_row grid table 32 11 6 ⟨1310720000,⟨560340000,646100000⟩,⟨1140380000,1184920000⟩,⟨58200800,95283100⟩,⟨-46240300,-20098400⟩,⟨85185800,121497400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I006Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound6 : ∀ k : Fin 32, mass k 6 ≤ table.lower 6 (projectionRange grid 6 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I007Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row7 : GoodRow grid table 32 11 7 :=
  checked_row grid table 32 11 7 ⟨1310720000,⟨645980000,728240000⟩,⟨1089760000,1140500000⟩,⟨61611200,99100200⟩,⟨-43388400,-17894800⟩,⟨85996400,122130100⟩,⟨0,0⟩⟩ (by rfl) rA032W011I007Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound7 : ∀ k : Fin 32, mass k 7 ≤ table.lower 7 (projectionRange grid 7 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I008Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,20⟩,true,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row8 : GoodRow grid table 32 11 8 :=
  checked_row grid table 32 11 8 ⟨1310720000,⟨728120000,806440000⟩,⟨1033240000,1089880000⟩,⟨64871800,102681700⟩,⟨-40511800,-15681400⟩,⟨86755200,122690600⟩,⟨0,0⟩⟩ (by rfl) rA032W011I008Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound8 : ∀ k : Fin 32, mass k 8 ≤ table.lower 8 (projectionRange grid 8 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I009Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row9 : GoodRow grid table 32 11 9 :=
  checked_row grid table 32 11 9 ⟨1310720000,⟨806320000,880280000⟩,⟨971100000,1033360000⟩,⟨67977000,106014300⟩,⟨-37610500,-13458200⟩,⟨87460800,123175100⟩,⟨0,0⟩⟩ (by rfl) rA032W011I009Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound9 : ∀ k : Fin 32, mass k 9 ≤ table.lower 9 (projectionRange grid 9 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I010Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,20⟩,true,0⟩,⟨⟨20,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,21⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row10 : GoodRow grid table 32 11 10 :=
  checked_row grid table 32 11 10 ⟨1310720000,⟨880160000,949340000⟩,⟨903720000,971220000⟩,⟨70919800,109092300⟩,⟨-34686400,-11226600⟩,⟨88114600,123587400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I010Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound10 : ∀ k : Fin 32, mass k 10 ≤ table.lower 10 (projectionRange grid 10 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I011Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row11 : GoodRow grid table 32 11 11 :=
  checked_row grid table 32 11 11 ⟨1310720000,⟨949220000,1013260000⟩,⟨831440000,903840000⟩,⟨73690400,111906200⟩,⟨-31739500,-8988000⟩,⟨88715200,123923700⟩,⟨0,0⟩⟩ (by rfl) rA032W011I011Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound11 : ∀ k : Fin 32, mass k 11 ≤ table.lower 11 (projectionRange grid 11 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I012Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,25⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row12 : GoodRow grid table 32 11 12 :=
  checked_row grid table 32 11 12 ⟨1310720000,⟨1013140000,1071680000⟩,⟨754660000,831560000⟩,⟨76283200,114452200⟩,⟨-28775500,-6745200⟩,⟨89262600,124185900⟩,⟨0,0⟩⟩ (by rfl) rA032W011I012Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound12 : ∀ k : Fin 32, mass k 12 ≤ table.lower 12 (projectionRange grid 12 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I013Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row13 : GoodRow grid table 32 11 13 :=
  checked_row grid table 32 11 13 ⟨1310720000,⟨1071560000,1124300000⟩,⟨673780000,754780000⟩,⟨78692600,116720800⟩,⟨-25794400,-4496800⟩,⟨89756800,124374000⟩,⟨0,0⟩⟩ (by rfl) rA032W011I013Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound13 : ∀ k : Fin 32, mass k 13 ≤ table.lower 13 (projectionRange grid 13 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I014Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row14 : GoodRow grid table 32 11 14 :=
  checked_row grid table 32 11 14 ⟨1310720000,⟨1124180000,1170820000⟩,⟨589240000,673900000⟩,⟨80911600,118708200⟩,⟨-22796200,-2247000⟩,⟨90195000,124486100⟩,⟨0,0⟩⟩ (by rfl) rA032W011I014Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound14 : ∀ k : Fin 32, mass k 14 ≤ table.lower 14 (projectionRange grid 14 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I015Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row15 : GoodRow grid table 32 11 15 :=
  checked_row grid table 32 11 15 ⟨1310720000,⟨1170700000,1211000000⟩,⟨501520000,589360000⟩,⟨82936000,120410600⟩,⟨-19784700,5700⟩,⟨90580000,124518400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I015Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound15 : ∀ k : Fin 32, mass k 15 ≤ table.lower 15 (projectionRange grid 15 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I016Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row16 : GoodRow grid table 32 11 16 :=
  checked_row grid table 32 11 16 ⟨1310720000,⟨1210880000,1244620000⟩,⟨411080000,501640000⟩,⟨84761600,121824200⟩,⟨-16761800,3060900⟩,⟨90910400,124518400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I016Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound16 : ∀ k : Fin 32, mass k 16 ≤ table.lower 16 (projectionRange grid 16 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I017Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row17 : GoodRow grid table 32 11 17 :=
  checked_row grid table 32 11 17 ⟨1310720000,⟨1244500000,1271480000⟩,⟨318400000,411200000⟩,⟨86382800,122941400⟩,⟨-13729400,6114200⟩,⟨91186200,124518400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I017Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound17 : ∀ k : Fin 32, mass k 17 ≤ table.lower 17 (projectionRange grid 17 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I018Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row18 : GoodRow grid table 32 11 18 :=
  checked_row grid table 32 11 18 ⟨1310720000,⟨1271360000,1291480000⟩,⟨224020000,318520000⟩,⟨87795400,123764100⟩,⟨-10687500,9165600⟩,⟨91407400,124518400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I018Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound18 : ∀ k : Fin 32, mass k 18 ≤ table.lower 18 (projectionRange grid 18 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I019Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row19 : GoodRow grid table 32 11 19 :=
  checked_row grid table 32 11 19 ⟨1310720000,⟨1291360000,1304460000⟩,⟨128400000,224140000⟩,⟨88995200,124288500⟩,⟨-7639900,12209400⟩,⟨91303800,124518400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I019Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound19 : ∀ k : Fin 32, mass k 19 ≤ table.lower 19 (projectionRange grid 19 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I020Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row20 : GoodRow grid table 32 11 20 :=
  checked_row grid table 32 11 20 ⟨1310720000,⟨1304340000,1310380000⟩,⟨32100000,128520000⟩,⟨89982200,124514600⟩,⟨-4588500,15247500⟩,⟨91056000,124518400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I020Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound20 : ∀ k : Fin 32, mass k 20 ≤ table.lower 20 (projectionRange grid 20 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I021Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row21 : GoodRow grid table 32 11 21 :=
  checked_row grid table 32 11 21 ⟨1310720000,⟨1309080000,1310720000⟩,⟨-64360000,32220000⟩,⟨90752200,124518400⟩,⟨-1533300,18276100⟩,⟨90752200,124518400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I021Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound21 : ∀ k : Fin 32, mass k 21 ≤ table.lower 21 (projectionRange grid 21 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I022Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,31⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,32⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,33⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row22 : GoodRow grid table 32 11 22 :=
  checked_row grid table 32 11 22 ⟨1310720000,⟨1300800000,1309200000⟩,⟨-160500000,-64240000⟩,⟨91303800,124518400⟩,⟨1121400,21293300⟩,⟨90395200,124514600⟩,⟨0,0⟩⟩ (by rfl) rA032W011I022Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound22 : ∀ k : Fin 32, mass k 22 ≤ table.lower 22 (projectionRange grid 22 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I023Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,28⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,32⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row23 : GoodRow grid table 32 11 23 :=
  checked_row grid table 32 11 23 ⟨1310720000,⟨1285460000,1300920000⟩,⟨-255760000,-160380000⟩,⟨90910400,124518400⟩,⟨3372600,24297200⟩,⟨89982200,124438600⟩,⟨0,0⟩⟩ (by rfl) rA032W011I023Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound23 : ∀ k : Fin 32, mass k 23 ≤ table.lower 23 (projectionRange grid 23 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I024Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,26⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,30⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,31⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row24 : GoodRow grid table 32 11 24 :=
  checked_row grid table 32 11 24 ⟨1310720000,⟨1263180000,1285580000⟩,⟨-349640000,-255640000⟩,⟨90195000,124518400⟩,⟨5621000,27287800⟩,⟨89516000,124288500⟩,⟨0,0⟩⟩ (by rfl) rA032W011I024Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound24 : ∀ k : Fin 32, mass k 24 ≤ table.lower 24 (projectionRange grid 24 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I025Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,25⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,28⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,29⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row25 : GoodRow grid table 32 11 25 :=
  checked_row grid table 32 11 25 ⟨1310720000,⟨1234040000,1263300000⟩,⟨-441620000,-349520000⟩,⟨89262600,124374000⟩,⟨7866600,30259400⟩,⟨88995200,124064300⟩,⟨0,0⟩⟩ (by rfl) rA032W011I025Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound25 : ∀ k : Fin 32, mass k 25 ≤ table.lower 25 (projectionRange grid 25 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I026Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,25⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,30⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row26 : GoodRow grid table 32 11 26 :=
  checked_row grid table 32 11 26 ⟨1310720000,⟨1198200000,1234160000⟩,⟨-531200000,-441500000⟩,⟨88114600,123923700⟩,⟨10108000,33215800⟩,⟨88422600,123764100⟩,⟨0,0⟩⟩ (by rfl) rA032W011I026Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound26 : ∀ k : Fin 32, mass k 26 ≤ table.lower 26 (projectionRange grid 26 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I027Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,25⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row27 : GoodRow grid table 32 11 27 :=
  checked_row grid table 32 11 27 ⟨1310720000,⟨1155880000,1198320000⟩,⟨-617920000,-531080000⟩,⟨86755200,123175100⟩,⟨12342400,36151300⟩,⟨87795400,123389800⟩,⟨0,0⟩⟩ (by rfl) rA032W011I027Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound27 : ∀ k : Fin 32, mass k 27 ≤ table.lower 27 (projectionRange grid 27 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I028Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,22⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row28 : GoodRow grid table 32 11 28 :=
  checked_row grid table 32 11 28 ⟨1310720000,⟨1107300000,1156000000⟩,⟨-701280000,-617800000⟩,⟨85185800,122130100⟩,⟨14569800,39064000⟩,⟨87115000,122941400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I028Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound28 : ∀ k : Fin 32, mass k 28 ≤ table.lower 28 (projectionRange grid 28 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I029Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,21⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,22⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,25⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,26⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row29 : GoodRow grid table 32 11 29 :=
  checked_row grid table 32 11 29 ⟨1310720000,⟨1052720000,1107420000⟩,⟨-780840000,-701160000⟩,⟨83412000,120790600⟩,⟨16788800,41953900⟩,⟨86382800,122418900⟩,⟨0,0⟩⟩ (by rfl) rA032W011I029Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound29 : ∀ k : Fin 32, mass k 29 ≤ table.lower 29 (projectionRange grid 29 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I030Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,23⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,25⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row30 : GoodRow grid table 32 11 30 :=
  checked_row grid table 32 11 30 ⟨1310720000,⟨992420000,1052840000⟩,⟨-856180000,-780720000⟩,⟨81436600,119162300⟩,⟨18998000,44819100⟩,⟨85597400,121824200⟩,⟨0,0⟩⟩ (by rfl) rA032W011I030Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound30 : ∀ k : Fin 32, mass k 30 ≤ table.lower 30 (projectionRange grid 30 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I031Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,21⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row31 : GoodRow grid table 32 11 31 :=
  checked_row grid table 32 11 31 ⟨1310720000,⟨926740000,992540000⟩,⟨-926860000,-856060000⟩,⟨79265200,117245200⟩,⟨21194600,47655800⟩,⟨84761600,121153500⟩,⟨0,0⟩⟩ (by rfl) rA032W011I031Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound31 : ∀ k : Fin 32, mass k 31 ≤ table.lower 31 (projectionRange grid 31 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I032Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,20⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,21⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,24⟩,true,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row32 : GoodRow grid table 32 11 32 :=
  checked_row grid table 32 11 32 ⟨1310720000,⟨856060000,926860000⟩,⟨-992540000,-926740000⟩,⟨76902000,115045000⟩,⟨23378600,50464000⟩,⟨83874000,120410600⟩,⟨0,0⟩⟩ (by rfl) rA032W011I032Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound32 : ∀ k : Fin 32, mass k 32 ≤ table.lower 32 (projectionRange grid 32 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I033Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,20⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,23⟩,true,0⟩,⟨⟨23,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,24⟩,true,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row33 : GoodRow grid table 32 11 33 :=
  checked_row grid table 32 11 33 ⟨1310720000,⟨780720000,856180000⟩,⟨-1052840000,-992420000⟩,⟨74355400,112567400⟩,⟨25550000,53243700⟩,⟨82936000,119595500⟩,⟨0,0⟩⟩ (by rfl) rA032W011I033Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound33 : ∀ k : Fin 32, mass k 33 ≤ table.lower 33 (projectionRange grid 33 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I034Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row34 : GoodRow grid table 32 11 34 :=
  checked_row grid table 32 11 34 ⟨1310720000,⟨701160000,780840000⟩,⟨-1107420000,-1052720000⟩,⟨71628200,109820000⟩,⟨27704600,55989200⟩,⟨81949000,118708200⟩,⟨0,0⟩⟩ (by rfl) rA032W011I034Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound34 : ∀ k : Fin 32, mass k 34 ≤ table.lower 34 (projectionRange grid 34 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I035Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row35 : GoodRow grid table 32 11 35 :=
  checked_row grid table 32 11 35 ⟨1310720000,⟨617800000,701280000⟩,⟨-1156000000,-1107300000⟩,⟨68728800,106808500⟩,⟨29842400,58702400⟩,⟨80911600,117750600⟩,⟨0,0⟩⟩ (by rfl) rA032W011I035Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound35 : ∀ k : Fin 32, mass k 35 ≤ table.lower 35 (projectionRange grid 35 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I036Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row36 : GoodRow grid table 32 11 36 :=
  checked_row grid table 32 11 36 ⟨1310720000,⟨531080000,617920000⟩,⟨-1198320000,-1155880000⟩,⟨65664200,103538600⟩,⟨31962000,61379500⟩,⟨79826600,116720800⟩,⟨0,0⟩⟩ (by rfl) rA032W011I036Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound36 : ∀ k : Fin 32, mass k 36 ≤ table.lower 36 (projectionRange grid 36 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I037Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,26⟩,false,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row37 : GoodRow grid table 32 11 37 :=
  checked_row grid table 32 11 37 ⟨1310720000,⟨441500000,531200000⟩,⟨-1234160000,-1198200000⟩,⟨62440000,100019800⟩,⟨34063400,64020500⟩,⟨78692600,115620700⟩,⟨0,0⟩⟩ (by rfl) rA032W011I037Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound37 : ∀ k : Fin 32, mass k 37 ≤ table.lower 37 (projectionRange grid 37 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I038Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,26⟩,false,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,26⟩,false,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,26⟩,false,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row38 : GoodRow grid table 32 11 38 :=
  checked_row grid table 32 11 38 ⟨1310720000,⟨349520000,441620000⟩,⟨-1263300000,-1234040000⟩,⟨59067400,96259700⟩,⟨36143800,66621600⟩,⟨77511000,114452200⟩,⟨0,0⟩⟩ (by rfl) rA032W011I038Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound38 : ∀ k : Fin 32, mass k 38 ≤ table.lower 38 (projectionRange grid 38 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I039Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,26⟩,false,0⟩,⟨⟨26,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,26⟩,false,0⟩,⟨⟨26,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,27⟩,false,0⟩,⟨⟨27,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,26⟩,false,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,26⟩,false,0⟩,⟨⟨26,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row39 : GoodRow grid table 32 11 39 :=
  checked_row grid table 32 11 39 ⟨1310720000,⟨255640000,349640000⟩,⟨-1285580000,-1263180000⟩,⟨55550600,92265900⟩,⟨38203200,69182800⟩,⟨76283200,113213400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I039Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound39 : ∀ k : Fin 32, mass k 39 ≤ table.lower 39 (projectionRange grid 39 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I040Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,25⟩,false,0⟩,⟨⟨25,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,25⟩,false,0⟩,⟨⟨25,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,33⟩,false,0⟩,⟨⟨33,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,34⟩,false,0⟩,⟨⟨34,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,35⟩,false,0⟩,⟨⟨35,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row40 : GoodRow grid table 32 11 40 :=
  checked_row grid table 32 11 40 ⟨1310720000,⟨160380000,255760000⟩,⟨-1300920000,-1285460000⟩,⟨51900800,88051700⟩,⟨40238800,71704100⟩,⟨75009200,111906200⟩,⟨0,0⟩⟩ (by rfl) rA032W011I040Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound40 : ∀ k : Fin 32, mass k 40 ≤ table.lower 40 (projectionRange grid 40 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I041Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,23⟩,false,0⟩,⟨⟨23,28⟩,false,0⟩,⟨⟨28,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,32⟩,false,0⟩,⟨⟨32,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨11,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,33⟩,false,0⟩,⟨⟨33,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,34⟩,false,0⟩,⟨⟨34,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,35⟩,false,0⟩,⟨⟨35,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row41 : GoodRow grid table 32 11 41 :=
  checked_row grid table 32 11 41 ⟨1310720000,⟨64240000,160500000⟩,⟨-1309200000,-1300800000⟩,⟨48126400,83626600⟩,⟨42249200,74179800⟩,⟨73690400,110532500⟩,⟨0,0⟩⟩ (by rfl) rA032W011I041Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound41 : ∀ k : Fin 32, mass k 41 ≤ table.lower 41 (projectionRange grid 41 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I042Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨17,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨14,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨12,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,22⟩,false,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨11,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,29⟩,false,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨10,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,31⟩,false,0⟩,⟨⟨31,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,33⟩,false,0⟩,⟨⟨33,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨9,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,33⟩,false,0⟩,⟨⟨33,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,16⟩,false,0⟩,⟨⟨16,25⟩,false,0⟩,⟨⟨25,34⟩,false,0⟩,⟨⟨34,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,35⟩,false,0⟩,⟨⟨35,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row42 : GoodRow grid table 32 11 42 :=
  checked_row grid table 32 11 42 ⟨1310720000,⟨-32220000,64360000⟩,⟨-1310720000,-1309080000⟩,⟨44235800,78998200⟩,⟨44235800,76611800⟩,⟨72326800,109092300⟩,⟨0,0⟩⟩ (by rfl) rA032W011I042Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound42 : ∀ k : Fin 32, mass k 42 ≤ table.lower 42 (projectionRange grid 42 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I043Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨15,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨12,21⟩,false,0⟩,⟨⟨21,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,27⟩,false,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,28⟩,false,0⟩,⟨⟨28,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,29⟩,false,0⟩,⟨⟨29,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨8,11⟩,false,0⟩,⟨⟨11,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,30⟩,false,0⟩,⟨⟨30,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,31⟩,false,0⟩,⟨⟨31,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,23⟩,false,0⟩,⟨⟨23,32⟩,false,0⟩,⟨⟨32,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,24⟩,false,0⟩,⟨⟨24,33⟩,false,0⟩,⟨⟨33,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨6,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,24⟩,false,0⟩,⟨⟨24,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,14⟩,false,0⟩,⟨⟨14,24⟩,false,0⟩,⟨⟨24,34⟩,false,0⟩,⟨⟨34,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row43 : GoodRow grid table 32 11 43 :=
  checked_row grid table 32 11 43 ⟨1310720000,⟨-128520000,-32100000⟩,⟨-1310380000,-1304340000⟩,⟨40238800,74179800⟩,⟨46194400,78998200⟩,⟨70919800,107585600⟩,⟨0,0⟩⟩ (by rfl) rA032W011I043Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound43 : ∀ k : Fin 32, mass k 43 ≤ table.lower 43 (projectionRange grid 43 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I044Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨18,24⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨13,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨10,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,27⟩,false,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨7,10⟩,false,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,28⟩,false,0⟩,⟨⟨28,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,21⟩,false,0⟩,⟨⟨21,29⟩,false,0⟩,⟨⟨29,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,21⟩,false,0⟩,⟨⟨21,29⟩,false,0⟩,⟨⟨29,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,11⟩,false,0⟩,⟨⟨11,21⟩,false,0⟩,⟨⟨21,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨1,3⟩,false,0⟩,⟨⟨3,6⟩,false,0⟩,⟨⟨6,11⟩,false,0⟩,⟨⟨11,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,5⟩,false,0⟩,⟨⟨5,10⟩,false,0⟩,⟨⟨10,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,5⟩,false,0⟩,⟨⟨5,10⟩,false,0⟩,⟨⟨10,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,11⟩,false,0⟩,⟨⟨11,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row44 : GoodRow grid table 32 11 44 :=
  checked_row grid table 32 11 44 ⟨1310720000,⟨-224140000,-128400000⟩,⟨-1304460000,-1291360000⟩,⟨36143800,69182800⟩,⟨48126400,81337100⟩,⟨69469400,106014300⟩,⟨0,0⟩⟩ (by rfl) rA032W011I044Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound44 : ∀ k : Fin 32, mass k 44 ≤ table.lower 44 (projectionRange grid 44 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I045Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨15,25⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨11,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨8,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,19⟩,false,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row45 : GoodRow grid table 32 11 45 :=
  checked_row grid table 32 11 45 ⟨1310720000,⟨-318520000,-224020000⟩,⟨-1291480000,-1271360000⟩,⟨31962000,64020500⟩,⟨50029000,83626600⟩,⟨67977000,104378400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I045Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound45 : ∀ k : Fin 32, mass k 45 ≤ table.lower 45 (projectionRange grid 45 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I046Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨13,26⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨8,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨5,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,9⟩,false,0⟩,⟨⟨9,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row46 : GoodRow grid table 32 11 46 :=
  checked_row grid table 32 11 46 ⟨1310720000,⟨-411200000,-318400000⟩,⟨-1271480000,-1244500000⟩,⟨27704600,58702400⟩,⟨51900800,85864800⟩,⟨66445400,102681700⟩,⟨0,0⟩⟩ (by rfl) rA032W011I046Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound46 : ∀ k : Fin 32, mass k 46 ≤ table.lower 46 (projectionRange grid 46 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I047Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨11,27⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨6,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,30⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨2,5⟩,false,0⟩,⟨⟨5,9⟩,false,0⟩,⟨⟨9,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row47 : GoodRow grid table 32 11 47 :=
  checked_row grid table 32 11 47 ⟨1310720000,⟨-501640000,-411080000⟩,⟨-1244620000,-1210880000⟩,⟨23378600,53243700⟩,⟨53741800,88051700⟩,⟨64871800,100922300⟩,⟨0,0⟩⟩ (by rfl) rA032W011I047Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound47 : ∀ k : Fin 32, mass k 47 ≤ table.lower 47 (projectionRange grid 47 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I048Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨9,28⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨4,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row48 : GoodRow grid table 32 11 48 :=
  checked_row grid table 32 11 48 ⟨1310720000,⟨-589360000,-501520000⟩,⟨-1211000000,-1170700000⟩,⟨18998000,47655800⟩,⟨55550600,90187300⟩,⟨63260400,99100200⟩,⟨0,0⟩⟩ (by rfl) rA032W011I048Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound48 : ∀ k : Fin 32, mass k 48 ≤ table.lower 48 (projectionRange grid 48 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I049Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨7,28⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨2,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row49 : GoodRow grid table 32 11 49 :=
  checked_row grid table 32 11 49 ⟨1310720000,⟨-673900000,-589240000⟩,⟨-1170820000,-1124180000⟩,⟨14569800,41953900⟩,⟨57325800,92265900⟩,⟨61611200,97221100⟩,⟨0,0⟩⟩ (by rfl) rA032W011I049Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound49 : ∀ k : Fin 32, mass k 49 ≤ table.lower 49 (projectionRange grid 49 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I050Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨18,19⟩,false,3276800⟩,⟨⟨19,20⟩,false,3276800⟩,⟨⟨20,21⟩,false,3276800⟩,⟨⟨21,22⟩,false,3276800⟩],[⟨⟨5,28⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨1,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row50 : GoodRow grid table 32 11 50 :=
  checked_row grid table 32 11 50 ⟨1310720000,⟨-754780000,-673780000⟩,⟨-1124300000,-1071560000⟩,⟨10108000,36151300⟩,⟨59067400,94291300⟩,⟨59924200,95283100⟩,⟨0,0⟩⟩ (by rfl) rA032W011I050Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound50 : ∀ k : Fin 32, mass k 50 ≤ table.lower 50 (projectionRange grid 50 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I051Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨16,17⟩,false,3276800⟩,⟨⟨17,18⟩,false,3276800⟩,⟨⟨18,19⟩,false,3276800⟩,⟨⟨19,21⟩,false,3276800⟩,⟨⟨21,23⟩,false,3276800⟩],[⟨⟨4,28⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row51 : GoodRow grid table 32 11 51 :=
  checked_row grid table 32 11 51 ⟨1310720000,⟨-831560000,-754660000⟩,⟨-1071680000,-1013140000⟩,⟨5621000,30259400⟩,⟨60772600,96259700⟩,⟨58200800,93286200⟩,⟨0,0⟩⟩ (by rfl) rA032W011I051Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound51 : ∀ k : Fin 32, mass k 51 ≤ table.lower 51 (projectionRange grid 51 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I052Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨15,16⟩,false,3276800⟩,⟨⟨16,17⟩,false,3276800⟩,⟨⟨17,19⟩,false,3276800⟩,⟨⟨19,21⟩,false,3276800⟩,⟨⟨21,22⟩,false,3276800⟩,⟨⟨22,24⟩,false,3276800⟩],[⟨⟨3,29⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row52 : GoodRow grid table 32 11 52 :=
  checked_row grid table 32 11 52 ⟨1310720000,⟨-903840000,-831440000⟩,⟨-1013260000,-949220000⟩,⟨1121400,24297200⟩,⟨62440000,98169200⟩,⟨56442400,91234200⟩,⟨0,0⟩⟩ (by rfl) rA032W011I052Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound52 : ∀ k : Fin 32, mass k 52 ≤ table.lower 52 (projectionRange grid 52 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I053Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨14,15⟩,false,3276800⟩,⟨⟨15,16⟩,false,3276800⟩,⟨⟨16,17⟩,false,3276800⟩,⟨⟨17,19⟩,false,3276800⟩,⟨⟨19,21⟩,false,3276800⟩,⟨⟨21,24⟩,false,3276800⟩],[⟨⟨2,29⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row53 : GoodRow grid table 32 11 53 :=
  checked_row grid table 32 11 53 ⟨1310720000,⟨-971220000,-903720000⟩,⟨-949340000,-880160000⟩,⟨-4588500,18276100⟩,⟨64071000,100019800⟩,⟨54650400,89127100⟩,⟨0,0⟩⟩ (by rfl) rA032W011I053Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound53 : ∀ k : Fin 32, mass k 53 ≤ table.lower 53 (projectionRange grid 53 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I054Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,false,3276800⟩,⟨⟨15,16⟩,false,3276800⟩,⟨⟨16,17⟩,false,3276800⟩,⟨⟨17,20⟩,false,3276800⟩,⟨⟨20,22⟩,false,3276800⟩,⟨⟨22,24⟩,false,3276800⟩],[⟨⟨1,29⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row54 : GoodRow grid table 32 11 54 :=
  checked_row grid table 32 11 54 ⟨1310720000,⟨-1033360000,-971100000⟩,⟨-880280000,-806320000⟩,⟨-10687500,12209400⟩,⟨65664200,101809600⟩,⟨52826200,86964900⟩,⟨0,0⟩⟩ (by rfl) rA032W011I054Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound54 : ∀ k : Fin 32, mass k 54 ≤ table.lower 54 (projectionRange grid 54 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I055Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,false,3276800⟩,⟨⟨18,20⟩,false,3276800⟩,⟨⟨20,22⟩,false,3276800⟩,⟨⟨22,24⟩,false,3276800⟩],[⟨⟨1,28⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,30⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row55 : GoodRow grid table 32 11 55 :=
  checked_row grid table 32 11 55 ⟨1310720000,⟨-1089880000,-1033240000⟩,⟨-806440000,-728120000⟩,⟨-16761800,6114200⟩,⟨67216800,103538600⟩,⟨50968400,84751400⟩,⟨0,0⟩⟩ (by rfl) rA032W011I055Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound55 : ∀ k : Fin 32, mass k 55 ≤ table.lower 55 (projectionRange grid 55 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I056Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,19⟩,false,3276800⟩,⟨⟨19,21⟩,false,3276800⟩,⟨⟨21,23⟩,false,3276800⟩],[⟨⟨1,28⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row56 : GoodRow grid table 32 11 56 :=
  checked_row grid table 32 11 56 ⟨1310720000,⟨-1140500000,-1089760000⟩,⟨-728240000,-645980000⟩,⟨-22796200,5700⟩,⟨68728800,105204900⟩,⟨49081200,82488500⟩,⟨0,0⟩⟩ (by rfl) rA032W011I056Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound56 : ∀ k : Fin 32, mass k 56 ≤ table.lower 56 (projectionRange grid 56 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I057Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,false,3276800⟩],[⟨⟨0,27⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row57 : GoodRow grid table 32 11 57 :=
  checked_row grid table 32 11 57 ⟨1310720000,⟨-1184920000,-1140380000⟩,⟨-646100000,-560340000⟩,⟨-28775500,-4496800⟩,⟨70200200,106808500⟩,⟨47164600,80174300⟩,⟨0,0⟩⟩ (by rfl) rA032W011I057Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound57 : ∀ k : Fin 32, mass k 57 ≤ table.lower 57 (projectionRange grid 57 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I058Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row58 : GoodRow grid table 32 11 58 :=
  checked_row grid table 32 11 58 ⟨1310720000,⟨-1222940000,-1184800000⟩,⟨-560460000,-471660000⟩,⟨-34686400,-8988000⟩,⟨71628200,108347500⟩,⟨45218600,77810700⟩,⟨0,0⟩⟩ (by rfl) rA032W011I058Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound58 : ∀ k : Fin 32, mass k 58 ≤ table.lower 58 (projectionRange grid 58 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I059Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,26⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row59 : GoodRow grid table 32 11 59 :=
  checked_row grid table 32 11 59 ⟨1310720000,⟨-1254340000,-1222820000⟩,⟨-471780000,-380420000⟩,⟨-40511800,-13458200⟩,⟨73012800,109820000⟩,⟨43246000,75401500⟩,⟨0,0⟩⟩ (by rfl) rA032W011I059Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound59 : ∀ k : Fin 32, mass k 59 ≤ table.lower 59 (projectionRange grid 59 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I060Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row60 : GoodRow grid table 32 11 60 :=
  checked_row grid table 32 11 60 ⟨1310720000,⟨-1278920000,-1254220000⟩,⟨-380540000,-287120000⟩,⟨-46240300,-17894800⟩,⟨74355400,111227900⟩,⟨41246800,72946700⟩,⟨0,0⟩⟩ (by rfl) rA032W011I060Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound60 : ∀ k : Fin 32, mass k 60 ≤ table.lower 60 (projectionRange grid 60 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I061Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row61 : GoodRow grid table 32 11 61 :=
  checked_row grid table 32 11 61 ⟨1310720000,⟨-1296580000,-1278800000⟩,⟨-287240000,-192260000⟩,⟨-51858600,-22288000⟩,⟨75651800,112567400⟩,⟨39223800,70448200⟩,⟨0,0⟩⟩ (by rfl) rA032W011I061Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound61 : ∀ k : Fin 32, mass k 61 ≤ table.lower 61 (projectionRange grid 61 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I062Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,10⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row62 : GoodRow grid table 32 11 62 :=
  checked_row grid table 32 11 62 ⟨1310720000,⟨-1307220000,-1296460000⟩,⟨-192380000,-96360000⟩,⟨-57349600,-26629400⟩,⟨76902000,113840400⟩,⟨37175600,67907900⟩,⟨0,0⟩⟩ (by rfl) rA032W011I062Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound62 : ∀ k : Fin 32, mass k 62 ≤ table.lower 62 (projectionRange grid 62 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA032W011I063Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row63 : GoodRow grid table 32 11 63 :=
  checked_row grid table 32 11 63 ⟨1310720000,⟨-1310720000,-1307100000⟩,⟨-96480000,60000⟩,⟨-62703800,-30905000⟩,⟨78107400,115045000⟩,⟨35106400,65325800⟩,⟨0,0⟩⟩ (by rfl) rA032W011I063Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound63 : ∀ k : Fin 32, mass k 63 ≤ table.lower 63 (projectionRange grid 63 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem blockMass : ∀ k : Fin 32, ((#[3207,3321,3382,3403,3402,3394,3356,3328,3287,3221,3170,3094,2994,2906,2808,2796,2816,2823,2820,2831,2830,2817,2845,2867,2900,2913,2914,2945,2996,3042,3082,3143] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 0 64, mass k i := by decide +kernel

end EHP.Certificates.SexticPhase.Local
open EHP EHP.Certificates EHP.Certificates.SexticPhase EHP.Certificates.SexticPhase.Local EHP.Certificates.SexticBands Polynomial Complex Set Finset
open scoped ENNReal
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro F hF hd hc c3 lo hi φ hφ phase β hβ low k hk
  refine ⟨mass k,blockMass k,?_⟩
  intro i hl hu θ hθ
  have row : GoodRow grid table 32 11 i := by
    interval_cases i
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
    · exact row21
    · exact row22
    · exact row23
    · exact row24
    · exact row25
    · exact row26
    · exact row27
    · exact row28
    · exact row29
    · exact row30
    · exact row31
    · exact row32
    · exact row33
    · exact row34
    · exact row35
    · exact row36
    · exact row37
    · exact row38
    · exact row39
    · exact row40
    · exact row41
    · exact row42
    · exact row43
    · exact row44
    · exact row45
    · exact row46
    · exact row47
    · exact row48
    · exact row49
    · exact row50
    · exact row51
    · exact row52
    · exact row53
    · exact row54
    · exact row55
    · exact row56
    · exact row57
    · exact row58
    · exact row59
    · exact row60
    · exact row61
    · exact row62
    · exact row63
  have bound : mass k i ≤ table.lower i (projectionRange grid i (k.val*8) 8) (2*grid.cap) table.bins := by
    interval_cases i
    · exact bound0 k
    · exact bound1 k
    · exact bound2 k
    · exact bound3 k
    · exact bound4 k
    · exact bound5 k
    · exact bound6 k
    · exact bound7 k
    · exact bound8 k
    · exact bound9 k
    · exact bound10 k
    · exact bound11 k
    · exact bound12 k
    · exact bound13 k
    · exact bound14 k
    · exact bound15 k
    · exact bound16 k
    · exact bound17 k
    · exact bound18 k
    · exact bound19 k
    · exact bound20 k
    · exact bound21 k
    · exact bound22 k
    · exact bound23 k
    · exact bound24 k
    · exact bound25 k
    · exact bound26 k
    · exact bound27 k
    · exact bound28 k
    · exact bound29 k
    · exact bound30 k
    · exact bound31 k
    · exact bound32 k
    · exact bound33 k
    · exact bound34 k
    · exact bound35 k
    · exact bound36 k
    · exact bound37 k
    · exact bound38 k
    · exact bound39 k
    · exact bound40 k
    · exact bound41 k
    · exact bound42 k
    · exact bound43 k
    · exact bound44 k
    · exact bound45 k
    · exact bound46 k
    · exact bound47 k
    · exact bound48 k
    · exact bound49 k
    · exact bound50 k
    · exact bound51 k
    · exact bound52 k
    · exact bound53 k
    · exact bound54 k
    · exact bound55 k
    · exact bound56 k
    · exact bound57 k
    · exact bound58 k
    · exact bound59 k
    · exact bound60 k
    · exact bound61 k
    · exact bound62 k
    · exact bound63 k
  have hcent : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have hf : grid.fourth.Contains (1000*‖F.coeff 4‖) := by simpa [grid,IntSpan.Contains] using And.intro lo hi
  have hg : 1000*‖F.coeff 3‖ = (grid.third:ℝ) := by norm_num [grid,c3]
  have ph : SexticCubic.angleCell 256 32 11 φ := by norm_num [SexticCubic.angleCell] at hφ ⊢; exact hφ
  have th : θ ∈ SexticCubic.angleCell 256 i 1 := ⟨hθ.1.le,hθ.2.le⟩
  have lb : β ∈ SexticCubic.angleCell 256 (k.val*8) 8 := by exact hk
  have w := row.witness (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    F hF hd hcent φ β θ phase low hf hg th ph lb
  obtain ⟨c,hm,hr⟩ := witness_counts (by decide) w
  refine ⟨c,?_,?_⟩
  · exact bound.trans hm
  · simpa only [grid,missingSlicePair,angle_count_zero_eq,curveIntersectionCount,normalProjection,Set.mem_setOf_eq,hd,Nat.reduceSub,Nat.cast_ofNat] using hr
