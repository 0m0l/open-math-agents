import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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

namespace EHP.Certificates.SexticBands.ThreeQuarters
open Polynomial Complex Set Finset EHP.Certificates
open scoped ENNReal
def grid : Grid := ⟨512,256,5120000,128,⟨750,750⟩,1073⟩

def r078_008_064Parts : List Piece := [⟨4395008,[⟨⟨0,43⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,55⟩,true,0⟩,⟨⟨55,74⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,49⟩,true,0⟩,⟨⟨49,54⟩,true,0⟩,⟨⟨54,59⟩,false,0⟩,⟨⟨59,69⟩,false,0⟩,⟨⟨69,74⟩,false,0⟩,⟨⟨74,76⟩,false,0⟩,⟨⟨77,79⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,51⟩,true,0⟩,⟨⟨51,62⟩,false,0⟩,⟨⟨62,72⟩,false,0⟩,⟨⟨72,77⟩,false,0⟩,⟨⟨77,80⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,83⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row64 : RowBound grid 78 8 64 120 := by
  refine ⟨r078_008_064Parts,?_⟩
  decide +kernel

def r078_008_065Parts : List Piece := [⟨4395008,[⟨⟨0,42⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,56⟩,false,0⟩,⟨⟨56,75⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,45⟩,true,0⟩,⟨⟨45,50⟩,true,0⟩,⟨⟨50,60⟩,false,0⟩,⟨⟨60,70⟩,false,0⟩,⟨⟨70,75⟩,false,0⟩,⟨⟨75,77⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,47⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,63⟩,false,0⟩,⟨⟨63,73⟩,false,0⟩,⟨⟨73,78⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,false,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row65 : RowBound grid 78 8 65 119 := by
  refine ⟨r078_008_065Parts,?_⟩
  decide +kernel

def r078_008_066Parts : List Piece := [⟨70320128,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩,⟨⟨40,42⟩,true,0⟩,⟨⟨42,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,57⟩,false,0⟩,⟨⟨57,76⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row66 : RowBound grid 78 8 66 117 := by
  refine ⟨r078_008_066Parts,?_⟩
  decide +kernel

def r078_008_067Parts : List Piece := [⟨4395008,[⟨⟨0,39⟩,true,0⟩,⟨⟨62,64⟩,false,4395008⟩,⟨⟨64,66⟩,false,4395008⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,true,0⟩,⟨⟨42,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,57⟩,false,0⟩,⟨⟨57,77⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,45⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,60⟩,false,0⟩,⟨⟨60,70⟩,false,0⟩,⟨⟨70,75⟩,false,0⟩,⟨⟨75,78⟩,false,0⟩,⟨⟨78,81⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,47⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,63⟩,false,0⟩,⟨⟨63,74⟩,false,0⟩,⟨⟨74,79⟩,false,0⟩,⟨⟨79,82⟩,false,0⟩,⟨⟨82,85⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row67 : RowBound grid 78 8 67 120 := by
  refine ⟨r078_008_067Parts,?_⟩
  decide +kernel

def r078_008_068Parts : List Piece := [⟨4395008,[⟨⟨0,38⟩,true,0⟩,⟨⟨60,63⟩,false,4395008⟩,⟨⟨63,66⟩,false,4395008⟩,⟨⟨66,70⟩,false,4395008⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨42,44⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,52⟩,false,0⟩,⟨⟨52,57⟩,false,0⟩,⟨⟨57,77⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,51⟩,false,0⟩,⟨⟨51,61⟩,false,0⟩,⟨⟨61,71⟩,false,0⟩,⟨⟨71,76⟩,false,0⟩,⟨⟨76,79⟩,false,0⟩,⟨⟨79,82⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,false,0⟩,⟨⟨64,75⟩,false,0⟩,⟨⟨75,80⟩,false,0⟩,⟨⟨80,83⟩,false,0⟩,⟨⟨84,86⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row68 : RowBound grid 78 8 68 119 := by
  refine ⟨r078_008_068Parts,?_⟩
  decide +kernel

def r078_008_069Parts : List Piece := [⟨4395008,[⟨⟨0,36⟩,true,0⟩,⟨⟨59,63⟩,false,4395008⟩,⟨⟨63,67⟩,false,4395008⟩,⟨⟨67,71⟩,false,4395008⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩,⟨⟨43,45⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨48,58⟩,false,0⟩,⟨⟨58,78⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,51⟩,false,0⟩,⟨⟨51,62⟩,false,0⟩,⟨⟨62,72⟩,false,0⟩,⟨⟨72,77⟩,false,0⟩,⟨⟨77,80⟩,false,0⟩,⟨⟨80,81⟩,false,0⟩,⟨⟨81,83⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,false,0⟩,⟨⟨65,76⟩,false,0⟩,⟨⟨76,81⟩,false,0⟩,⟨⟨81,84⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row69 : RowBound grid 78 8 69 119 := by
  refine ⟨r078_008_069Parts,?_⟩
  decide +kernel

def r078_008_070Parts : List Piece := [⟨4395008,[⟨⟨0,35⟩,true,0⟩,⟨⟨57,62⟩,false,4395008⟩,⟨⟨62,67⟩,false,4395008⟩,⟨⟨67,72⟩,false,4395008⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨44,46⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨48,51⟩,false,0⟩,⟨⟨51,57⟩,false,0⟩,⟨⟨57,79⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,52⟩,false,0⟩,⟨⟨52,63⟩,false,0⟩,⟨⟨63,73⟩,false,0⟩,⟨⟨73,78⟩,false,0⟩,⟨⟨78,81⟩,false,0⟩,⟨⟨81,82⟩,false,0⟩,⟨⟨82,83⟩,false,0⟩,⟨⟨83,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,false,0⟩,⟨⟨65,76⟩,false,0⟩,⟨⟨76,81⟩,false,0⟩,⟨⟨81,84⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨34,39⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row70 : RowBound grid 78 8 70 119 := by
  refine ⟨r078_008_070Parts,?_⟩
  decide +kernel

def r078_008_071Parts : List Piece := [⟨4395008,[⟨⟨0,34⟩,true,0⟩,⟨⟨56,62⟩,false,4395008⟩,⟨⟨62,68⟩,false,4395008⟩,⟨⟨68,74⟩,false,4395008⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨46,57⟩,false,0⟩,⟨⟨57,80⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,44⟩,true,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,52⟩,false,0⟩,⟨⟨52,63⟩,false,0⟩,⟨⟨63,73⟩,false,0⟩,⟨⟨73,78⟩,false,0⟩,⟨⟨78,81⟩,false,0⟩,⟨⟨81,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,82⟩,false,0⟩,⟨⟨82,85⟩,false,0⟩,⟨⟨86,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩],[⟨⟨0,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row71 : RowBound grid 78 8 71 118 := by
  refine ⟨r078_008_071Parts,?_⟩
  decide +kernel

def r078_008_072Parts : List Piece := [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨56,62⟩,false,4395008⟩,⟨⟨62,68⟩,false,4395008⟩,⟨⟨68,75⟩,false,4395008⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨46,58⟩,false,0⟩,⟨⟨58,81⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,true,0⟩,⟨⟨42,63⟩,false,0⟩,⟨⟨63,74⟩,false,0⟩,⟨⟨74,79⟩,false,0⟩,⟨⟨79,82⟩,false,0⟩,⟨⟨82,85⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,82⟩,false,0⟩,⟨⟨82,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩],[⟨⟨0,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row72 : RowBound grid 78 8 72 117 := by
  refine ⟨r078_008_072Parts,?_⟩
  decide +kernel

def r078_008_073Parts : List Piece := [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨55,62⟩,false,4395008⟩,⟨⟨62,76⟩,false,4395008⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨47,58⟩,false,0⟩,⟨⟨58,81⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,64⟩,false,0⟩,⟨⟨64,75⟩,false,0⟩,⟨⟨75,80⟩,false,0⟩,⟨⟨80,83⟩,false,0⟩,⟨⟨83,84⟩,false,0⟩,⟨⟨84,85⟩,false,0⟩,⟨⟨85,86⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row73 : RowBound grid 78 8 73 115 := by
  refine ⟨r078_008_073Parts,?_⟩
  decide +kernel

def r078_008_074Parts : List Piece := [⟨4395008,[⟨⟨0,29⟩,true,0⟩,⟨⟨53,61⟩,false,4395008⟩,⟨⟨61,77⟩,false,4395008⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨41,82⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,29⟩,true,0⟩,⟨⟨62,64⟩,false,8790016⟩,⟨⟨64,65⟩,false,8790016⟩,⟨⟨65,66⟩,false,8790016⟩,⟨⟨66,67⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,64⟩,false,0⟩,⟨⟨64,75⟩,false,0⟩,⟨⟨75,80⟩,false,0⟩,⟨⟨80,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,true,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,67⟩,false,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩,⟨⟨87,88⟩,false,0⟩,⟨⟨88,89⟩,false,0⟩,⟨⟨89,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row74 : RowBound grid 78 8 74 120 := by
  refine ⟨r078_008_074Parts,?_⟩
  decide +kernel

def r078_008_075Parts : List Piece := [⟨4395008,[⟨⟨0,27⟩,true,0⟩,⟨⟨53,61⟩,false,4395008⟩,⟨⟨61,77⟩,false,4395008⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨40,83⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,27⟩,true,0⟩,⟨⟨55,57⟩,false,8790016⟩,⟨⟨57,59⟩,false,8790016⟩,⟨⟨59,61⟩,false,8790016⟩,⟨⟨61,63⟩,false,8790016⟩,⟨⟨63,65⟩,false,8790016⟩,⟨⟨65,67⟩,false,8790016⟩,⟨⟨67,69⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,29⟩,true,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,65⟩,false,0⟩,⟨⟨65,76⟩,false,0⟩,⟨⟨76,81⟩,false,0⟩,⟨⟨81,84⟩,false,0⟩,⟨⟨84,85⟩,false,0⟩,⟨⟨85,87⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,67⟩,false,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row75 : RowBound grid 78 8 75 119 := by
  refine ⟨r078_008_075Parts,?_⟩
  decide +kernel

def r078_008_076Parts : List Piece := [⟨4395008,[⟨⟨0,25⟩,true,0⟩,⟨⟨51,60⟩,false,4395008⟩,⟨⟨60,78⟩,false,4395008⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨39,83⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,25⟩,true,0⟩,⟨⟨56,58⟩,false,8790016⟩,⟨⟨58,61⟩,false,8790016⟩,⟨⟨61,63⟩,false,8790016⟩,⟨⟨63,66⟩,false,8790016⟩,⟨⟨66,68⟩,false,8790016⟩,⟨⟨69,71⟩,false,8790016⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨36,61⟩,false,0⟩,⟨⟨61,74⟩,false,0⟩,⟨⟨74,80⟩,false,0⟩,⟨⟨80,83⟩,false,0⟩,⟨⟨83,87⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,27⟩,true,0⟩,⟨⟨27,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩,⟨⟨88,89⟩,false,0⟩,⟨⟨89,90⟩,false,0⟩,⟨⟨90,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row76 : RowBound grid 78 8 76 118 := by
  refine ⟨r078_008_076Parts,?_⟩
  decide +kernel

def r078_008_077Parts : List Piece := [⟨8790016,[⟨⟨0,23⟩,true,0⟩,⟨⟨51,52⟩,false,8790016⟩,⟨⟨52,54⟩,false,8790016⟩,⟨⟨54,57⟩,false,8790016⟩,⟨⟨57,60⟩,false,8790016⟩,⟨⟨60,63⟩,false,8790016⟩,⟨⟨63,66⟩,false,8790016⟩,⟨⟨66,69⟩,false,8790016⟩,⟨⟨69,72⟩,false,8790016⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨37,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,45⟩,false,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row77 : RowBound grid 78 8 77 114 := by
  refine ⟨r078_008_077Parts,?_⟩
  decide +kernel

def r078_008_078Parts : List Piece := [⟨8790016,[⟨⟨0,21⟩,true,0⟩,⟨⟨56,60⟩,false,8790016⟩,⟨⟨60,66⟩,false,8790016⟩,⟨⟨66,69⟩,false,8790016⟩,⟨⟨69,73⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨35,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨31,61⟩,false,0⟩,⟨⟨61,76⟩,false,0⟩,⟨⟨76,84⟩,false,0⟩,⟨⟨84,88⟩,false,0⟩,⟨⟨88,90⟩,false,0⟩,⟨⟨91,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,27⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row78 : RowBound grid 78 8 78 107 := by
  refine ⟨r078_008_078Parts,?_⟩
  decide +kernel

def r078_008_079Parts : List Piece := [⟨8790016,[⟨⟨0,19⟩,true,0⟩,⟨⟨59,66⟩,false,8790016⟩,⟨⟨66,70⟩,false,8790016⟩,⟨⟨70,74⟩,false,8790016⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨34,85⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨30,61⟩,false,0⟩,⟨⟨61,76⟩,false,0⟩,⟨⟨76,84⟩,false,0⟩,⟨⟨84,88⟩,false,0⟩,⟨⟨88,90⟩,false,0⟩,⟨⟨90,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row79 : RowBound grid 78 8 79 104 := by
  refine ⟨r078_008_079Parts,?_⟩
  decide +kernel

def r078_008_080Parts : List Piece := [⟨8790016,[⟨⟨0,17⟩,true,0⟩,⟨⟨59,67⟩,false,8790016⟩,⟨⟨67,75⟩,false,8790016⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨32,86⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨28,60⟩,false,0⟩,⟨⟨60,76⟩,false,0⟩,⟨⟨76,84⟩,false,0⟩,⟨⟨84,88⟩,false,0⟩,⟨⟨88,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨26,62⟩,false,0⟩,⟨⟨62,80⟩,false,0⟩,⟨⟨80,89⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row80 : RowBound grid 78 8 80 101 := by
  refine ⟨r078_008_080Parts,?_⟩
  decide +kernel

def r078_008_081Parts : List Piece := [⟨8790016,[⟨⟨0,15⟩,true,0⟩,⟨⟨58,67⟩,false,8790016⟩,⟨⟨67,76⟩,false,8790016⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨30,86⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,15⟩,true,0⟩,⟨⟨59,60⟩,false,13185024⟩,⟨⟨60,61⟩,false,13185024⟩,⟨⟨61,62⟩,false,13185024⟩,⟨⟨62,63⟩,false,13185024⟩,⟨⟨63,64⟩,false,13185024⟩,⟨⟨64,65⟩,false,13185024⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨27,60⟩,false,0⟩,⟨⟨60,76⟩,false,0⟩,⟨⟨76,84⟩,false,0⟩,⟨⟨84,88⟩,false,0⟩,⟨⟨88,90⟩,false,0⟩,⟨⟨90,91⟩,false,0⟩,⟨⟨91,93⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨25,60⟩,false,0⟩,⟨⟨60,78⟩,false,0⟩,⟨⟨78,87⟩,false,0⟩,⟨⟨87,91⟩,false,0⟩,⟨⟨91,93⟩,false,0⟩,⟨⟨93,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨24,61⟩,false,0⟩,⟨⟨61,80⟩,false,0⟩,⟨⟨80,89⟩,false,0⟩,⟨⟨89,94⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row81 : RowBound grid 78 8 81 104 := by
  refine ⟨r078_008_081Parts,?_⟩
  decide +kernel

def r078_008_082Parts : List Piece := [⟨8790016,[⟨⟨0,12⟩,true,0⟩,⟨⟨48,52⟩,false,8790016⟩,⟨⟨52,57⟩,false,8790016⟩,⟨⟨57,66⟩,false,8790016⟩,⟨⟨66,76⟩,false,8790016⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨29,86⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,12⟩,true,0⟩,⟨⟨58,60⟩,false,13185024⟩,⟨⟨60,62⟩,false,13185024⟩,⟨⟨62,64⟩,false,13185024⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨25,59⟩,false,0⟩,⟨⟨59,76⟩,false,0⟩,⟨⟨76,84⟩,false,0⟩,⟨⟨84,88⟩,false,0⟩,⟨⟨88,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨23,59⟩,false,0⟩,⟨⟨59,77⟩,false,0⟩,⟨⟨77,86⟩,false,0⟩,⟨⟨86,91⟩,false,0⟩,⟨⟨91,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨22,60⟩,false,0⟩,⟨⟨60,79⟩,false,0⟩,⟨⟨79,89⟩,false,0⟩,⟨⟨89,94⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨20,42⟩,false,0⟩,⟨⟨42,64⟩,false,0⟩,⟨⟨64,86⟩,false,0⟩,⟨⟨86,97⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row82 : RowBound grid 78 8 82 100 := by
  refine ⟨r078_008_082Parts,?_⟩
  decide +kernel

def r078_008_083Parts : List Piece := [⟨8790016,[⟨⟨0,9⟩,true,0⟩,⟨⟨57,67⟩,false,8790016⟩,⟨⟨67,77⟩,false,8790016⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨27,87⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,9⟩,true,0⟩,⟨⟨57,59⟩,false,13185024⟩,⟨⟨59,62⟩,false,13185024⟩,⟨⟨62,65⟩,false,13185024⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨23,58⟩,false,0⟩,⟨⟨58,76⟩,false,0⟩,⟨⟨76,85⟩,false,0⟩,⟨⟨85,89⟩,false,0⟩,⟨⟨89,91⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨21,58⟩,false,0⟩,⟨⟨58,77⟩,false,0⟩,⟨⟨77,86⟩,false,0⟩,⟨⟨86,91⟩,false,0⟩,⟨⟨91,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨20,59⟩,false,0⟩,⟨⟨59,79⟩,false,0⟩,⟨⟨79,89⟩,false,0⟩,⟨⟨89,94⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨18,29⟩,false,0⟩,⟨⟨29,40⟩,false,0⟩,⟨⟨40,63⟩,false,0⟩,⟨⟨63,85⟩,false,0⟩,⟨⟨85,96⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row83 : RowBound grid 78 8 83 94 := by
  refine ⟨r078_008_083Parts,?_⟩
  decide +kernel

def r078_008_084Parts : List Piece := [⟨8790016,[⟨⟨51,57⟩,false,8790016⟩,⟨⟨57,67⟩,false,8790016⟩,⟨⟨67,78⟩,false,8790016⟩],[⟨⟨25,87⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,4⟩,true,0⟩,⟨⟨60,63⟩,false,13185024⟩,⟨⟨63,66⟩,false,13185024⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨20,57⟩,false,0⟩,⟨⟨57,75⟩,false,0⟩,⟨⟨75,84⟩,false,0⟩,⟨⟨84,89⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨19,58⟩,false,0⟩,⟨⟨58,77⟩,false,0⟩,⟨⟨77,87⟩,false,0⟩,⟨⟨87,92⟩,false,0⟩,⟨⟨92,94⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨18,58⟩,false,0⟩,⟨⟨58,78⟩,false,0⟩,⟨⟨78,88⟩,false,0⟩,⟨⟨88,93⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨0,5⟩,true,0⟩,⟨⟨20,26⟩,false,0⟩,⟨⟨26,38⟩,false,0⟩,⟨⟨38,61⟩,false,0⟩,⟨⟨61,84⟩,false,0⟩,⟨⟨84,96⟩,false,0⟩,⟨⟨96,102⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row84 : RowBound grid 78 8 84 86 := by
  refine ⟨r078_008_084Parts,?_⟩
  decide +kernel

def r078_008_085Parts : List Piece := [⟨8790016,[⟨⟨56,67⟩,false,8790016⟩,⟨⟨67,78⟩,false,8790016⟩],[⟨⟨23,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨53,57⟩,false,13185024⟩,⟨⟨60,64⟩,false,13185024⟩],[⟨⟨18,56⟩,false,0⟩,⟨⟨56,75⟩,false,0⟩,⟨⟨75,84⟩,false,0⟩,⟨⟨84,89⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨16,56⟩,false,0⟩,⟨⟨56,76⟩,false,0⟩,⟨⟨76,86⟩,false,0⟩,⟨⟨86,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨15,36⟩,false,0⟩,⟨⟨36,57⟩,false,0⟩,⟨⟨57,78⟩,false,0⟩,⟨⟨78,89⟩,false,0⟩,⟨⟨89,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨18,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,60⟩,false,0⟩,⟨⟨60,84⟩,false,0⟩,⟨⟨84,96⟩,false,0⟩,⟨⟨96,102⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row85 : RowBound grid 78 8 85 81 := by
  refine ⟨r078_008_085Parts,?_⟩
  decide +kernel

def r078_008_086Parts : List Piece := [⟨8790016,[⟨⟨56,67⟩,false,8790016⟩,⟨⟨67,79⟩,false,8790016⟩],[⟨⟨22,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨60,64⟩,false,13185024⟩,⟨⟨64,68⟩,false,13185024⟩],[⟨⟨16,55⟩,false,0⟩,⟨⟨55,74⟩,false,0⟩,⟨⟨74,84⟩,false,0⟩,⟨⟨84,89⟩,false,0⟩,⟨⟨89,94⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨14,55⟩,false,0⟩,⟨⟨55,76⟩,false,0⟩,⟨⟨76,86⟩,false,0⟩,⟨⟨86,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨14,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,56⟩,false,0⟩,⟨⟨56,78⟩,false,0⟩,⟨⟨78,89⟩,false,0⟩,⟨⟨89,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨15,21⟩,false,0⟩,⟨⟨21,34⟩,false,0⟩,⟨⟨34,59⟩,false,0⟩,⟨⟨59,84⟩,false,0⟩,⟨⟨84,96⟩,false,0⟩,⟨⟨96,102⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row86 : RowBound grid 78 8 86 83 := by
  refine ⟨r078_008_086Parts,?_⟩
  decide +kernel

def r078_008_087Parts : List Piece := [⟨8790016,[⟨⟨55,67⟩,false,8790016⟩,⟨⟨67,79⟩,false,8790016⟩],[⟨⟨20,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨56,60⟩,false,13185024⟩,⟨⟨60,64⟩,false,13185024⟩,⟨⟨64,68⟩,false,13185024⟩],[⟨⟨14,54⟩,false,0⟩,⟨⟨54,74⟩,false,0⟩,⟨⟨74,84⟩,false,0⟩,⟨⟨84,89⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨12,55⟩,false,0⟩,⟨⟨55,76⟩,false,0⟩,⟨⟨76,87⟩,false,0⟩,⟨⟨87,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,96⟩,false,0⟩,⟨⟨96,97⟩,false,0⟩,⟨⟨97,98⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨10,32⟩,false,0⟩,⟨⟨32,55⟩,false,0⟩,⟨⟨55,77⟩,false,0⟩,⟨⟨77,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨10,17⟩,false,0⟩,⟨⟨17,30⟩,false,0⟩,⟨⟨30,56⟩,false,0⟩,⟨⟨56,82⟩,false,0⟩,⟨⟨82,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row87 : RowBound grid 78 8 87 86 := by
  refine ⟨r078_008_087Parts,?_⟩
  decide +kernel

def r078_008_088Parts : List Piece := [⟨8790016,[⟨⟨55,67⟩,false,8790016⟩,⟨⟨67,80⟩,false,8790016⟩],[⟨⟨18,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨51,56⟩,false,13185024⟩,⟨⟨60,64⟩,false,13185024⟩,⟨⟨64,68⟩,false,13185024⟩],[⟨⟨12,53⟩,false,0⟩,⟨⟨53,74⟩,false,0⟩,⟨⟨74,84⟩,false,0⟩,⟨⟨84,89⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨9,53⟩,false,0⟩,⟨⟨53,75⟩,false,0⟩,⟨⟨75,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,96⟩,false,0⟩,⟨⟨96,97⟩,false,0⟩,⟨⟨97,98⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨7,30⟩,false,0⟩,⟨⟨30,53⟩,false,0⟩,⟨⟨53,76⟩,false,0⟩,⟨⟨76,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨1,14⟩,false,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,95⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row88 : RowBound grid 78 8 88 89 := by
  refine ⟨r078_008_088Parts,?_⟩
  decide +kernel

def r078_008_089Parts : List Piece := [⟨8790016,[⟨⟨55,67⟩,false,8790016⟩,⟨⟨67,80⟩,false,8790016⟩],[⟨⟨17,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨51,56⟩,false,13185024⟩,⟨⟨60,65⟩,false,13185024⟩,⟨⟨65,69⟩,false,13185024⟩],[⟨⟨10,52⟩,false,0⟩,⟨⟨52,73⟩,false,0⟩,⟨⟨73,84⟩,false,0⟩,⟨⟨84,89⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨7,52⟩,false,0⟩,⟨⟨52,75⟩,false,0⟩,⟨⟨75,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨5,52⟩,false,0⟩,⟨⟨52,76⟩,false,0⟩,⟨⟨76,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row89 : RowBound grid 78 8 89 91 := by
  refine ⟨r078_008_089Parts,?_⟩
  decide +kernel

def r078_008_090Parts : List Piece := [⟨8790016,[⟨⟨54,67⟩,false,8790016⟩,⟨⟨67,80⟩,false,8790016⟩],[⟨⟨16,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨50,55⟩,false,13185024⟩,⟨⟨59,64⟩,false,13185024⟩,⟨⟨64,69⟩,false,13185024⟩,⟨⟨69,74⟩,false,13185024⟩],[⟨⟨8,51⟩,false,0⟩,⟨⟨51,73⟩,false,0⟩,⟨⟨73,84⟩,false,0⟩,⟨⟨84,89⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨56,57⟩,false,17580032⟩,⟨⟨57,58⟩,false,17580032⟩,⟨⟨58,59⟩,false,17580032⟩,⟨⟨59,60⟩,false,17580032⟩,⟨⟨60,61⟩,false,17580032⟩],[⟨⟨5,51⟩,false,0⟩,⟨⟨51,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨3,52⟩,false,0⟩,⟨⟨52,76⟩,false,0⟩,⟨⟨76,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨99,100⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row90 : RowBound grid 78 8 90 98 := by
  refine ⟨r078_008_090Parts,?_⟩
  decide +kernel

def r078_008_091Parts : List Piece := [⟨8790016,[⟨⟨54,67⟩,false,8790016⟩,⟨⟨67,81⟩,false,8790016⟩],[⟨⟨14,89⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨53,54⟩,false,17580032⟩,⟨⟨54,55⟩,false,17580032⟩,⟨⟨55,56⟩,false,17580032⟩,⟨⟨56,57⟩,false,17580032⟩,⟨⟨57,58⟩,false,17580032⟩,⟨⟨58,59⟩,false,17580032⟩,⟨⟨59,60⟩,false,17580032⟩,⟨⟨60,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩,⟨⟨62,63⟩,false,17580032⟩],[⟨⟨6,50⟩,false,0⟩,⟨⟨50,72⟩,false,0⟩,⟨⟨72,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨1,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row91 : RowBound grid 78 8 91 99 := by
  refine ⟨r078_008_091Parts,?_⟩
  decide +kernel

def r078_008_092Parts : List Piece := [⟨8790016,[⟨⟨54,67⟩,false,8790016⟩,⟨⟨67,81⟩,false,8790016⟩],[⟨⟨13,89⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨54,56⟩,false,17580032⟩,⟨⟨56,58⟩,false,17580032⟩,⟨⟨58,60⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩,⟨⟨62,63⟩,false,17580032⟩,⟨⟨63,64⟩,false,17580032⟩,⟨⟨64,65⟩,false,17580032⟩],[⟨⟨5,50⟩,false,0⟩,⟨⟨50,73⟩,false,0⟩,⟨⟨73,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,94⟩,false,0⟩,⟨⟨94,95⟩,false,0⟩,⟨⟨95,96⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨99,100⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row92 : RowBound grid 78 8 92 101 := by
  refine ⟨r078_008_092Parts,?_⟩
  decide +kernel

def r078_008_093Parts : List Piece := [⟨8790016,[⟨⟨53,67⟩,false,8790016⟩,⟨⟨67,81⟩,false,8790016⟩],[⟨⟨12,90⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨51,53⟩,false,17580032⟩,⟨⟨54,56⟩,false,17580032⟩,⟨⟨56,58⟩,false,17580032⟩,⟨⟨59,61⟩,false,17580032⟩,⟨⟨61,63⟩,false,17580032⟩],[⟨⟨4,50⟩,false,0⟩,⟨⟨50,73⟩,false,0⟩,⟨⟨73,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,94⟩,false,0⟩,⟨⟨94,95⟩,false,0⟩,⟨⟨95,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨99,100⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row93 : RowBound grid 78 8 93 102 := by
  refine ⟨r078_008_093Parts,?_⟩
  decide +kernel

def r078_008_094Parts : List Piece := [⟨8790016,[⟨⟨53,67⟩,false,8790016⟩,⟨⟨67,81⟩,false,8790016⟩],[⟨⟨11,90⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨51,53⟩,false,17580032⟩,⟨⟨54,56⟩,false,17580032⟩,⟨⟨56,58⟩,false,17580032⟩,⟨⟨59,61⟩,false,17580032⟩,⟨⟨62,64⟩,false,17580032⟩],[⟨⟨2,49⟩,false,0⟩,⟨⟨49,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,94⟩,false,0⟩,⟨⟨94,95⟩,false,0⟩,⟨⟨95,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,1⟩,true,0⟩,⟨⟨1,2⟩,true,0⟩,⟨⟨2,3⟩,false,17580032⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨99,100⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row94 : RowBound grid 78 8 94 104 := by
  refine ⟨r078_008_094Parts,?_⟩
  decide +kernel

def r078_008_095Parts : List Piece := [⟨17580032,[⟨⟨44,45⟩,false,17580032⟩,⟨⟨45,46⟩,false,17580032⟩,⟨⟨46,47⟩,false,17580032⟩,⟨⟨47,49⟩,false,17580032⟩,⟨⟨49,50⟩,false,17580032⟩,⟨⟨50,52⟩,false,17580032⟩,⟨⟨52,55⟩,false,17580032⟩,⟨⟨55,58⟩,false,17580032⟩,⟨⟨58,61⟩,false,17580032⟩,⟨⟨61,64⟩,false,17580032⟩,⟨⟨64,66⟩,false,17580032⟩,⟨⟨66,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩],[⟨⟨9,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨99,100⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row95 : RowBound grid 78 8 95 105 := by
  refine ⟨r078_008_095Parts,?_⟩
  decide +kernel

def r078_008_096Parts : List Piece := [⟨17580032,[⟨⟨45,46⟩,false,17580032⟩,⟨⟨46,48⟩,false,17580032⟩,⟨⟨48,49⟩,false,17580032⟩,⟨⟨49,51⟩,false,17580032⟩,⟨⟨51,53⟩,false,17580032⟩,⟨⟨53,55⟩,false,17580032⟩,⟨⟨55,58⟩,false,17580032⟩,⟨⟨58,60⟩,false,17580032⟩,⟨⟨60,62⟩,false,17580032⟩,⟨⟨62,65⟩,false,17580032⟩,⟨⟨65,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩],[⟨⟨8,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨99,100⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row96 : RowBound grid 78 8 96 106 := by
  refine ⟨r078_008_096Parts,?_⟩
  decide +kernel

def r078_008_097Parts : List Piece := [⟨17580032,[⟨⟨46,48⟩,false,17580032⟩,⟨⟨48,51⟩,false,17580032⟩,⟨⟨51,53⟩,false,17580032⟩,⟨⟨53,55⟩,false,17580032⟩,⟨⟨55,58⟩,false,17580032⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨62,65⟩,false,17580032⟩,⟨⟨65,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩],[⟨⟨7,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row97 : RowBound grid 78 8 97 106 := by
  refine ⟨r078_008_097Parts,?_⟩
  decide +kernel

def r078_008_098Parts : List Piece := [⟨17580032,[⟨⟨45,47⟩,false,17580032⟩,⟨⟨47,49⟩,false,17580032⟩,⟨⟨49,51⟩,false,17580032⟩,⟨⟨51,53⟩,false,17580032⟩,⟨⟨53,55⟩,false,17580032⟩,⟨⟨55,58⟩,false,17580032⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨62,64⟩,false,17580032⟩,⟨⟨64,66⟩,false,17580032⟩,⟨⟨66,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩,⟨⟨69,70⟩,false,17580032⟩],[⟨⟨7,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨99,100⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row98 : RowBound grid 78 8 98 108 := by
  refine ⟨r078_008_098Parts,?_⟩
  decide +kernel

def r078_008_099Parts : List Piece := [⟨17580032,[⟨⟨45,47⟩,false,17580032⟩,⟨⟨47,49⟩,false,17580032⟩,⟨⟨49,51⟩,false,17580032⟩,⟨⟨51,55⟩,false,17580032⟩,⟨⟨55,58⟩,false,17580032⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨62,66⟩,false,17580032⟩,⟨⟨66,68⟩,false,17580032⟩,⟨⟨68,70⟩,false,17580032⟩],[⟨⟨6,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row99 : RowBound grid 78 8 99 108 := by
  refine ⟨r078_008_099Parts,?_⟩
  decide +kernel

def r078_008_100Parts : List Piece := [⟨17580032,[⟨⟨43,45⟩,false,17580032⟩,⟨⟨45,47⟩,false,17580032⟩,⟨⟨47,49⟩,false,17580032⟩,⟨⟨49,51⟩,false,17580032⟩,⟨⟨51,55⟩,false,17580032⟩,⟨⟨55,59⟩,false,17580032⟩,⟨⟨59,63⟩,false,17580032⟩,⟨⟨63,67⟩,false,17580032⟩,⟨⟨67,69⟩,false,17580032⟩],[⟨⟨5,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row100 : RowBound grid 78 8 100 110 := by
  refine ⟨r078_008_100Parts,?_⟩
  decide +kernel

def r078_008_101Parts : List Piece := [⟨17580032,[⟨⟨44,46⟩,false,17580032⟩,⟨⟨46,48⟩,false,17580032⟩,⟨⟨48,50⟩,false,17580032⟩,⟨⟨50,54⟩,false,17580032⟩,⟨⟨54,58⟩,false,17580032⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨62,66⟩,false,17580032⟩,⟨⟨66,68⟩,false,17580032⟩,⟨⟨69,71⟩,false,17580032⟩],[⟨⟨4,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row101 : RowBound grid 78 8 101 111 := by
  refine ⟨r078_008_101Parts,?_⟩
  decide +kernel

def r078_008_102Parts : List Piece := [⟨17580032,[⟨⟨46,48⟩,false,17580032⟩,⟨⟨48,50⟩,false,17580032⟩,⟨⟨50,54⟩,false,17580032⟩,⟨⟨54,58⟩,false,17580032⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨62,66⟩,false,17580032⟩,⟨⟨66,68⟩,false,17580032⟩,⟨⟨69,71⟩,false,17580032⟩],[⟨⟨3,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row102 : RowBound grid 78 8 102 111 := by
  refine ⟨r078_008_102Parts,?_⟩
  decide +kernel

def r078_008_103Parts : List Piece := [⟨17580032,[⟨⟨45,47⟩,false,17580032⟩,⟨⟨47,49⟩,false,17580032⟩,⟨⟨49,51⟩,false,17580032⟩,⟨⟨51,54⟩,false,17580032⟩,⟨⟨54,58⟩,false,17580032⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨62,66⟩,false,17580032⟩,⟨⟨66,68⟩,false,17580032⟩,⟨⟨68,71⟩,false,17580032⟩],[⟨⟨3,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row103 : RowBound grid 78 8 103 113 := by
  refine ⟨r078_008_103Parts,?_⟩
  decide +kernel

def r078_008_104Parts : List Piece := [⟨17580032,[⟨⟨43,45⟩,false,17580032⟩,⟨⟨45,47⟩,false,17580032⟩,⟨⟨47,49⟩,false,17580032⟩,⟨⟨49,54⟩,false,17580032⟩,⟨⟨54,58⟩,false,17580032⟩,⟨⟨58,63⟩,false,17580032⟩,⟨⟨63,67⟩,false,17580032⟩,⟨⟨67,69⟩,false,17580032⟩],[⟨⟨2,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩,⟨⟨98,99⟩,false,0⟩,⟨⟨99,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row104 : RowBound grid 78 8 104 114 := by
  refine ⟨r078_008_104Parts,?_⟩
  decide +kernel

def r078_008_105Parts : List Piece := [⟨17580032,[⟨⟨41,43⟩,false,17580032⟩,⟨⟨43,45⟩,false,17580032⟩,⟨⟨45,49⟩,false,17580032⟩,⟨⟨49,54⟩,false,17580032⟩,⟨⟨54,58⟩,false,17580032⟩,⟨⟨58,63⟩,false,17580032⟩,⟨⟨63,67⟩,false,17580032⟩,⟨⟨67,69⟩,false,17580032⟩,⟨⟨70,72⟩,false,17580032⟩],[⟨⟨2,89⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,15⟩,true,0⟩,⟨⟨54,55⟩,false,21975040⟩,⟨⟨55,56⟩,false,21975040⟩,⟨⟨56,57⟩,false,21975040⟩],[⟨⟨0,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,99⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,101⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨99,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row105 : RowBound grid 78 8 105 117 := by
  refine ⟨r078_008_105Parts,?_⟩
  decide +kernel

def r078_008_106Parts : List Piece := [⟨17580032,[⟨⟨39,41⟩,false,17580032⟩,⟨⟨42,44⟩,false,17580032⟩,⟨⟨44,46⟩,false,17580032⟩,⟨⟨46,48⟩,false,17580032⟩,⟨⟨48,53⟩,false,17580032⟩,⟨⟨53,57⟩,false,17580032⟩,⟨⟨57,62⟩,false,17580032⟩,⟨⟨62,67⟩,false,17580032⟩,⟨⟨67,69⟩,false,17580032⟩,⟨⟨69,72⟩,false,17580032⟩],[⟨⟨1,89⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,16⟩,true,0⟩,⟨⟨54,55⟩,false,21975040⟩,⟨⟨55,56⟩,false,21975040⟩,⟨⟨56,57⟩,false,21975040⟩,⟨⟨57,58⟩,false,21975040⟩,⟨⟨58,59⟩,false,21975040⟩],[⟨⟨0,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row106 : RowBound grid 78 8 106 120 := by
  refine ⟨r078_008_106Parts,?_⟩
  decide +kernel

def r078_008_107Parts : List Piece := [⟨17580032,[⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,true,0⟩,⟨⟨42,44⟩,true,0⟩,⟨⟨44,47⟩,false,17580032⟩,⟨⟨47,52⟩,false,17580032⟩,⟨⟨52,57⟩,false,17580032⟩,⟨⟨57,62⟩,false,17580032⟩,⟨⟨62,67⟩,false,17580032⟩,⟨⟨67,69⟩,false,17580032⟩,⟨⟨69,72⟩,false,17580032⟩],[⟨⟨1,89⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,17⟩,true,0⟩,⟨⟨55,56⟩,false,21975040⟩,⟨⟨56,57⟩,false,21975040⟩,⟨⟨57,58⟩,false,21975040⟩,⟨⟨58,59⟩,false,21975040⟩,⟨⟨59,60⟩,false,21975040⟩],[⟨⟨0,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row107 : RowBound grid 78 8 107 121 := by
  refine ⟨r078_008_107Parts,?_⟩
  decide +kernel

def r078_008_108Parts : List Piece := [⟨17580032,[⟨⟨40,42⟩,true,0⟩,⟨⟨42,44⟩,true,0⟩,⟨⟨44,47⟩,false,17580032⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,52⟩,false,17580032⟩,⟨⟨52,57⟩,false,17580032⟩,⟨⟨57,62⟩,false,17580032⟩,⟨⟨62,67⟩,false,17580032⟩,⟨⟨67,69⟩,false,17580032⟩,⟨⟨69,72⟩,false,17580032⟩],[⟨⟨1,89⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,17⟩,true,0⟩,⟨⟨55,56⟩,false,21975040⟩,⟨⟨56,57⟩,false,21975040⟩,⟨⟨57,58⟩,false,21975040⟩,⟨⟨58,59⟩,false,21975040⟩,⟨⟨59,60⟩,false,21975040⟩],[⟨⟨0,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,98⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,100⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨98,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row108 : RowBound grid 78 8 108 120 := by
  refine ⟨r078_008_108Parts,?_⟩
  decide +kernel

def r078_008_109Parts : List Piece := [⟨17580032,[⟨⟨0,5⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,48⟩,true,0⟩,⟨⟨48,51⟩,false,17580032⟩,⟨⟨51,56⟩,false,17580032⟩,⟨⟨56,61⟩,false,17580032⟩,⟨⟨61,66⟩,false,17580032⟩,⟨⟨66,69⟩,false,17580032⟩,⟨⟨69,72⟩,false,17580032⟩],[⟨⟨0,88⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,18⟩,true,0⟩,⟨⟨54,55⟩,false,21975040⟩,⟨⟨55,56⟩,false,21975040⟩,⟨⟨56,57⟩,false,21975040⟩,⟨⟨57,58⟩,false,21975040⟩,⟨⟨58,59⟩,false,21975040⟩,⟨⟨59,60⟩,false,21975040⟩],[⟨⟨0,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row109 : RowBound grid 78 8 109 122 := by
  refine ⟨r078_008_109Parts,?_⟩
  decide +kernel

def r078_008_110Parts : List Piece := [⟨17580032,[⟨⟨0,9⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,55⟩,false,17580032⟩,⟨⟨55,60⟩,false,17580032⟩,⟨⟨60,65⟩,false,17580032⟩,⟨⟨65,68⟩,false,17580032⟩,⟨⟨68,71⟩,false,17580032⟩],[⟨⟨0,88⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,19⟩,true,0⟩,⟨⟨54,55⟩,false,21975040⟩,⟨⟨55,56⟩,false,21975040⟩,⟨⟨56,57⟩,false,21975040⟩,⟨⟨57,58⟩,false,21975040⟩,⟨⟨58,59⟩,false,21975040⟩,⟨⟨59,60⟩,false,21975040⟩],[⟨⟨0,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨96,97⟩,false,0⟩,⟨⟨97,98⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩,⟨⟨98,99⟩,false,0⟩,⟨⟨99,100⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨97,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row110 : RowBound grid 78 8 110 123 := by
  refine ⟨r078_008_110Parts,?_⟩
  decide +kernel

def r078_008_111Parts : List Piece := [⟨17580032,[⟨⟨0,12⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,55⟩,false,17580032⟩,⟨⟨55,60⟩,false,17580032⟩,⟨⟨60,65⟩,false,17580032⟩,⟨⟨65,68⟩,false,17580032⟩,⟨⟨68,71⟩,false,17580032⟩],[⟨⟨0,88⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,20⟩,true,0⟩,⟨⟨54,55⟩,false,21975040⟩,⟨⟨55,56⟩,false,21975040⟩,⟨⟨56,57⟩,false,21975040⟩,⟨⟨57,58⟩,false,21975040⟩,⟨⟨58,59⟩,false,21975040⟩],[⟨⟨0,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,97⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row111 : RowBound grid 78 8 111 122 := by
  refine ⟨r078_008_111Parts,?_⟩
  decide +kernel

def r078_008_112Parts : List Piece := [⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨49,54⟩,false,17580032⟩,⟨⟨54,60⟩,false,17580032⟩,⟨⟨60,65⟩,false,17580032⟩,⟨⟨65,68⟩,false,17580032⟩,⟨⟨68,71⟩,false,17580032⟩],[⟨⟨0,87⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,21⟩,true,0⟩,⟨⟨54,55⟩,false,21975040⟩,⟨⟨55,56⟩,false,21975040⟩,⟨⟨56,57⟩,false,21975040⟩,⟨⟨57,58⟩,false,21975040⟩,⟨⟨58,59⟩,false,21975040⟩],[⟨⟨0,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,95⟩,false,0⟩,⟨⟨95,96⟩,false,0⟩,⟨⟨96,97⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩,⟨⟨97,98⟩,false,0⟩,⟨⟨98,99⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨96,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row112 : RowBound grid 78 8 112 123 := by
  refine ⟨r078_008_112Parts,?_⟩
  decide +kernel

def r078_008_113Parts : List Piece := [⟨17580032,[⟨⟨0,17⟩,true,0⟩,⟨⟨38,43⟩,true,0⟩,⟨⟨49,54⟩,false,17580032⟩,⟨⟨54,60⟩,false,17580032⟩,⟨⟨60,65⟩,false,17580032⟩],[⟨⟨0,87⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,21⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,false,21975040⟩,⟨⟨56,57⟩,false,21975040⟩,⟨⟨57,58⟩,false,21975040⟩],[⟨⟨0,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row113 : RowBound grid 78 8 113 122 := by
  refine ⟨r078_008_113Parts,?_⟩
  decide +kernel

def r078_008_114Parts : List Piece := [⟨17580032,[⟨⟨0,19⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,42⟩,true,0⟩,⟨⟨53,59⟩,false,17580032⟩,⟨⟨59,64⟩,false,17580032⟩],[⟨⟨0,86⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,22⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,94⟩,false,0⟩,⟨⟨94,95⟩,false,0⟩,⟨⟨95,96⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨95,99⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row114 : RowBound grid 78 8 114 123 := by
  refine ⟨r078_008_114Parts,?_⟩
  decide +kernel

def r078_008_115Parts : List Piece := [⟨17580032,[⟨⟨0,21⟩,true,0⟩,⟨⟨37,42⟩,true,0⟩,⟨⟨42,48⟩,true,0⟩,⟨⟨48,53⟩,true,0⟩,⟨⟨59,64⟩,false,17580032⟩],[⟨⟨0,86⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,22⟩,true,0⟩,⟨⟨42,44⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,76⟩,true,0⟩,⟨⟨76,89⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row115 : RowBound grid 78 8 115 124 := by
  refine ⟨r078_008_115Parts,?_⟩
  decide +kernel

def r078_008_116Parts : List Piece := [⟨17580032,[⟨⟨0,23⟩,true,0⟩,⟨⟨42,48⟩,true,0⟩,⟨⟨53,58⟩,false,17580032⟩,⟨⟨58,63⟩,false,17580032⟩],[⟨⟨0,85⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,23⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨94,98⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,88⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row116 : RowBound grid 78 8 116 123 := by
  refine ⟨r078_008_116Parts,?_⟩
  decide +kernel

def r078_008_117Parts : List Piece := [⟨17580032,[⟨⟨0,24⟩,true,0⟩,⟨⟨42,48⟩,true,0⟩,⟨⟨53,58⟩,true,0⟩,⟨⟨58,63⟩,false,17580032⟩],[⟨⟨0,85⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,24⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩,⟨⟨84,90⟩,true,0⟩,⟨⟨93,97⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,88⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row117 : RowBound grid 78 8 117 124 := by
  refine ⟨r078_008_117Parts,?_⟩
  decide +kernel

def r078_008_118Parts : List Piece := [⟨17580032,[⟨⟨0,26⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,57⟩,true,0⟩,⟨⟨57,62⟩,false,17580032⟩],[⟨⟨0,84⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,26⟩,true,0⟩,⟨⟨50,53⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,true,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩,⟨⟨71,83⟩,true,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩,⟨⟨84,90⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,87⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row118 : RowBound grid 78 8 118 122 := by
  refine ⟨r078_008_118Parts,?_⟩
  decide +kernel

def r078_008_119Parts : List Piece := [⟨17580032,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,42⟩,true,0⟩,⟨⟨46,51⟩,true,0⟩],[⟨⟨0,84⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,28⟩,true,0⟩,⟨⟨43,47⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,80⟩,true,0⟩,⟨⟨80,86⟩,true,0⟩,⟨⟨86,92⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,true,0⟩,⟨⟨82,88⟩,true,0⟩,⟨⟨88,94⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩,⟨⟨84,90⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,true,0⟩,⟨⟨74,86⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row119 : RowBound grid 78 8 119 123 := by
  refine ⟨r078_008_119Parts,?_⟩
  decide +kernel

def r078_008_120Parts : List Piece := [⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨33,41⟩,true,0⟩,⟨⟨41,50⟩,true,0⟩],[⟨⟨0,83⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,29⟩,true,0⟩,⟨⟨43,47⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,80⟩,true,0⟩,⟨⟨80,86⟩,true,0⟩,⟨⟨86,89⟩,true,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,true,0⟩,⟨⟨82,88⟩,true,0⟩,⟨⟨88,91⟩,true,0⟩,⟨⟨91,92⟩,true,0⟩,⟨⟨92,93⟩,false,0⟩,⟨⟨93,94⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩,⟨⟨71,83⟩,true,0⟩,⟨⟨83,89⟩,true,0⟩,⟨⟨89,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,true,0⟩,⟨⟨74,86⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row120 : RowBound grid 78 8 120 124 := by
  refine ⟨r078_008_120Parts,?_⟩
  decide +kernel

def r078_008_121Parts : List Piece := [⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨33,41⟩,true,0⟩,⟨⟨41,50⟩,true,0⟩],[⟨⟨0,82⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,30⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,true,0⟩,⟨⟨79,85⟩,true,0⟩,⟨⟨85,91⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,true,0⟩,⟨⟨81,87⟩,true,0⟩,⟨⟨87,90⟩,true,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩,⟨⟨71,83⟩,true,0⟩,⟨⟨83,89⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩,⟨⟨73,85⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row121 : RowBound grid 78 8 121 123 := by
  refine ⟨r078_008_121Parts,?_⟩
  decide +kernel

def r078_008_122Parts : List Piece := [⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,41⟩,true,0⟩,⟨⟨41,50⟩,true,0⟩],[⟨⟨0,82⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,32⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,84⟩,true,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,80⟩,true,0⟩,⟨⟨80,86⟩,true,0⟩,⟨⟨86,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,true,0⟩,⟨⟨82,88⟩,true,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row122 : RowBound grid 78 8 122 124 := by
  refine ⟨r078_008_122Parts,?_⟩
  decide +kernel

def r078_008_123Parts : List Piece := [⟨17580032,[⟨⟨0,33⟩,true,0⟩,⟨⟨41,50⟩,true,0⟩],[⟨⟨0,81⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,84⟩,true,0⟩,⟨⟨84,87⟩,true,0⟩,⟨⟨87,88⟩,true,0⟩,⟨⟨88,89⟩,true,0⟩,⟨⟨89,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row123 : RowBound grid 78 8 123 123 := by
  refine ⟨r078_008_123Parts,?_⟩
  decide +kernel

def r078_008_124Parts : List Piece := [⟨17580032,[⟨⟨0,33⟩,true,0⟩,⟨⟨41,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩],[⟨⟨0,80⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,30⟩,true,0⟩,⟨⟨45,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,83⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,true,0⟩,⟨⟨79,85⟩,true,0⟩,⟨⟨85,88⟩,true,0⟩,⟨⟨88,89⟩,true,0⟩,⟨⟨89,90⟩,true,0⟩,⟨⟨90,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,80⟩,true,0⟩,⟨⟨80,86⟩,true,0⟩,⟨⟨86,92⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩,⟨⟨71,83⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row124 : RowBound grid 78 8 124 125 := by
  refine ⟨r078_008_124Parts,?_⟩
  decide +kernel

def r078_008_125Parts : List Piece := [⟨17580032,[⟨⟨0,33⟩,true,0⟩,⟨⟨41,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩],[⟨⟨0,80⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,35⟩,true,0⟩,⟨⟨45,46⟩,true,0⟩,⟨⟨46,47⟩,true,0⟩,⟨⟨47,48⟩,true,0⟩,⟨⟨48,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,82⟩,true,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,true,0⟩,⟨⟨79,85⟩,true,0⟩,⟨⟨85,91⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,true,0⟩,⟨⟨88,94⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row125 : RowBound grid 78 8 125 128 := by
  refine ⟨r078_008_125Parts,?_⟩
  decide +kernel

def r078_008_126Parts : List Piece := [⟨17580032,[⟨⟨0,33⟩,true,0⟩,⟨⟨41,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩],[⟨⟨0,79⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,36⟩,true,0⟩,⟨⟨47,48⟩,true,0⟩,⟨⟨48,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩,⟨⟨76,81⟩,true,0⟩,⟨⟨81,87⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row126 : RowBound grid 78 8 126 127 := by
  refine ⟨r078_008_126Parts,?_⟩
  decide +kernel

def r078_008_127Parts : List Piece := [⟨17580032,[⟨⟨0,33⟩,true,0⟩,⟨⟨41,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩],[⟨⟨0,78⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,37⟩,true,0⟩,⟨⟨48,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨75,86⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,84⟩,true,0⟩,⟨⟨84,87⟩,true,0⟩,⟨⟨88,89⟩,true,0⟩,⟨⟨89,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row127 : RowBound grid 78 8 127 127 := by
  refine ⟨r078_008_127Parts,?_⟩
  decide +kernel

def localMass : ℕ→ℕ := fun i => (#[80,95,100,104,108,111,117,116,118,119,120,120,122,123,120,120,120,122,123,123,123,123,124,125,125,125,124,124,124,120,118,118,118,118,118,118,116,117,116,115,113,113,114,114,114,112,112,111,112,113,115,115,115,115,115,116,115,114,114,114,114,115,115,116,120,119,117,120,119,119,119,118,117,115,120,119,118,114,107,104,101,104,100,94,86,81,83,86,89,91,98,99,101,102,104,105,106,106,108,108,110,111,111,113,114,117,120,121,120,122,123,122,123,122,123,124,123,124,122,123,124,123,124,123,125,128,127,127,127,127,127,127,125,126,126,125,124,122,122,120,120,118,116,116,114,112,111,109,106,105,102,101,98,95,92,90,87,84,80,77,73,69,65,61,56,51,44,38,30,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,14,17,20,22,24,26,27,29,29,40,42,42,42,42,42,42,41,40,41,45,45,46,46,45,45,44,43,41,40,38,35,32,29,25,21,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,20,25,30,33,36,38,41,43,45,47,47,48,49,50,50,49,49,48,48,50,46,45,45,45,45,45,45,44,45,41,31,30,27,26,25,22,19,16,13,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,26,35,42,49,55,60,64,69,71,76,80,83,87,89,92,95,97,100,103,105,107,108,111,113,114,115,118,118,120,120,122,123,123,126,127,127,128,127,129,129,129,127,128,129,129,126,125,126,125,124,125,124,124,125,125,124,123,124,124,123,123,121,122,121,120,120,118,118,112,111,110,109,108,107,106,105,104,101,101,99,96,93,91,84]:Array ℕ)[i]?.getD 0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem blockMass : 7206 ≤ ∑ i ∈ Ico 64 128, localMass i := by decide +kernel

end EHP.Certificates.SexticBands.ThreeQuarters
open EHP EHP.Certificates EHP.Certificates.SexticBands EHP.Certificates.SexticBands.ThreeQuarters Polynomial Complex Set Finset
open scoped ENNReal
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro F hF hd hc c4 c3 φ hφ phase
  refine ⟨localMass,blockMass,?_⟩
  intro i hl hu θ hθ
  have row : RowBound grid 78 8 i (localMass i) := by
    interval_cases i
    · exact row64
    · exact row65
    · exact row66
    · exact row67
    · exact row68
    · exact row69
    · exact row70
    · exact row71
    · exact row72
    · exact row73
    · exact row74
    · exact row75
    · exact row76
    · exact row77
    · exact row78
    · exact row79
    · exact row80
    · exact row81
    · exact row82
    · exact row83
    · exact row84
    · exact row85
    · exact row86
    · exact row87
    · exact row88
    · exact row89
    · exact row90
    · exact row91
    · exact row92
    · exact row93
    · exact row94
    · exact row95
    · exact row96
    · exact row97
    · exact row98
    · exact row99
    · exact row100
    · exact row101
    · exact row102
    · exact row103
    · exact row104
    · exact row105
    · exact row106
    · exact row107
    · exact row108
    · exact row109
    · exact row110
    · exact row111
    · exact row112
    · exact row113
    · exact row114
    · exact row115
    · exact row116
    · exact row117
    · exact row118
    · exact row119
    · exact row120
    · exact row121
    · exact row122
    · exact row123
    · exact row124
    · exact row125
    · exact row126
    · exact row127
  have hcent : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have hf : grid.fourth.Contains (1000*‖F.coeff 4‖) := by norm_num [grid,IntSpan.Contains,c4]
  have hg : 1000*‖F.coeff 3‖ ≤ (grid.third:ℝ) := by norm_num [grid]; linarith
  have ph : SexticCubic.angleCell 512 78 8 φ := by norm_num [SexticCubic.angleCell] at hφ ⊢; exact hφ
  have th : θ ∈ SexticCubic.angleCell 512 i 1 := ⟨hθ.1.le,hθ.2.le⟩
  have w := row.witness (by decide) (by decide) (by decide) (by decide) (by decide)
    F hF hd hcent φ θ phase hf hg th ph
  have ww := witness_counts (by decide) w
  simpa only [grid,missingSlicePair,angle_count_zero_eq,curveIntersectionCount,normalProjection,Set.mem_setOf_eq,hd,Nat.reduceSub,Nat.cast_ofNat] using ww
