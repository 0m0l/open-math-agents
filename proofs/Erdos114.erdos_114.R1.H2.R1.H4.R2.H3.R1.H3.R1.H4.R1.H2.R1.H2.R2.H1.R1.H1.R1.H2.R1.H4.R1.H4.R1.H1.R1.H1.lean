import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
def grid : SexticBands.Grid := ⟨256,128,10240000,64,⟨675,750⟩,600⟩
def scores : Array ℕ := #[0x2a2929282625242220222b2d,0x343332302e2e2b2a28252d32,0x3937353432312e2d2b272b30,0x3f3d3b393634312f2c2b262d,0x41403f3d3c3a36322f2c2829,0x4241403e3d3c3a37312d2924,0x434342403f3d3b39372e2920,0x454442413f3e3c3a38332820,0x46444342403e3d3a37332922,0x46454442413f3d3b382f2d24,0x47474543413f3d3a3433302c,0x4947454341403d393635322f,0x49474643423f3d3a38363431,0x4948464442403e3c39383633,0x4a48464543413f3d3a383633,0x4b4948464442403e3b393734,0x4b4a49474544423f3c3a3835,0x4c4b49474745423f3d393734,0x4d4c4a48474543403e3a3835,0x4e4c4a48484644403e3b3834,0x4e4d4b49484644413f3c3834,0x4f4e4c4a49474442403d3936,0x4e4e4c4a48464442403e3834,0x4d4c4b49474543413f3c3834,0x4d4b4a48464442403d3a3734,0x4c4a49484644413f3d393632,0x4b4a48474543413e3c383532,0x4a4947454442403d3b373530,0x4947464442413f3c3a373430,0x4846444341403e3b3936332e,0x48464443403d3b3a3734312c,0x47454442403d3a3734322f2a,0x46454342403e3b3532302d28,0x46444341403d3c38302c2724,0x454342413f3e3b3932282422,0x444341403f3d3b3831282220,0x4342413f3e3b3a362e29211c,0x41403f3d3c3a35312e29251a,0x403f3d3a3834312f2c28241f,0x3b38373633322f2c2a272321,0x36353331302e2d2a27252127,0x302f2d2d2c2a282625221f29,0x2a292827252422211f1c2427,0x2d2c2b2928262523211f292c,0x32302f2d2b2a272623262f31,0x35333231302e2c29272d3337,0x3635333331302e2c2934373a,0x3836343432312f2e2b373b3e,0x393836353432302e303b3f41,0x3b3938373533312f343d4143,0x3c3b393736343230383f4446,0x3d3c3a38373634313b414548,0x3e3c3c3a383635323c42474b,0x3f3e3c3b393735323e454a4c,0x403f3d3b3a38353340474a4c,0x413f3e3c3a38363443484c4f,0x41403e3c3b383633444a4e4f,0x42403e3d3a38363a464b4e4e,0x42403f3c3a39363f454b4c4d,0x42413e3c3b383641474a4b4c,0x43403e3d3a3837444748494a,0x42403f3d3a383d4547474849,0x42403f3c39393f4546464747,0x42403e3c3b3a424446464747,0x42403e3b3a39414344454545,0x41403d3b3a39404243434545,0x403f3c3b3a393f4141434343,0x3f3e3b3a39383d3f41414141,0x3e3d3a3a39383c3d3f3f3f3f,0x3d3b393838373a3c3d3e3e3e,0x3c3a38373736383a3b3c3c3d,0x3a38363636353638393a3a3b,0x393535353434333637383838,0x363434333332323335353636,0x343232323131313133333433,0x3130302f2f2e2e2f30313031,0x2f2f2e2e2d2d2d2c2d2d2e2e,0x2c2c2b2b2a2a2a292a2b2b2b,0x2a2929282827272727282828,0x262626252524242424242525,0x222221212120202020202121,0x1e1e1e1d1d1d1d1c1c1c1d1d,0x191919181818181818171718,0x121212121211111111111112,0x80808080808080808080808,0x0,0x0,0x40000000000000000000000,0xb0000000000000000000000,0x110900000000000000000000,0x150f05000000000000000000,0x17130d000000000000000000,0x1a1611080000000000000000,0x1c19140e0000000000000000,0x1e1b17110900000000000000,0x201d19140e00000000000000,0x221e1b171107000000000000,0x231f1d19130d000000000000,0x24211e1a1610040000000000,0x25221f1c17130a0000000000,0x2623201d1a150f0000000000,0x2724221e1b17120800000000,0x2825231f1d19130c00000000,0x292624201e1a150f02000000,0x2a2725211f1b171209000000,0x2b282522201c19130d000000,0x2b282623211d1a150f050000,0x2b292624211e1b1612090000,0x2b292724211e1b17130c0000,0x2b292724221f1c18140f0600,0x2b292725221f1c1915100900,0x2a292724221f1c1915120c00,0x2b282624221f1d1a16130e06,0x2a282624211f1c1917140f09,0x29272623211f1d1a1713100b,0x28272522211f1c191714110c,0x27262422201e1b191714100e,0x262423211f1d1a1916131114,0x2523221f1e1c1a1815131015,0x23211f1e1c1a181714121018,0x21201e1c1a19171513121218,0x1f1d1c1a1816151313121217,0x1b1a18171514141313121315,0x191716141312121211111013,0x1312121111111010100f0f11,0xf0f0e0e0e0e0d0d0d0c0c0d,0xa0a0a0a0a0a0a0909090909,0x0,0x0,0x0,0x0,0x0,0x70000000000000000000000,0xa0200000000000000000000,0xb0600000000000000000000,0xc0700000000000000000000,0xd0800000000000000000000,0xf0900000000000000000000,0xf0900000000000000000000,0x100900000000000000000000,0x100a00000000000000000000,0x110a00000000000000000000,0x110b00000000000000000000,0x110b00000000000000000000,0x120c00000000000000000000,0x120c00000000000000000000,0x130d00000000000000000000,0x130d00000000000000000000,0x140d00000000000000000000,0x130d01000000000000000000,0x130d00000000000000000000,0x130c00000000000000000000,0x130b00000000000000000000,0x120b00000000000000000000,0x110a00000000000000000000,0x110a00000000000000000000,0x100900000000000000000000,0xf0900000000000000000000,0xf0800000000000000000000,0xd0700000000000000000000,0xd0600000000000000000000,0xc0600000000000000000000,0xb0200000000000000000000,0xa0000000000000000000000,0x80000000000000000000000,0x40000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x50505050505050505050504,0xd0d0d0c0c0c0c0c0b0b0b0b,0x1111111010100f0f0f0f0e0f,0x161414141313121212111213,0x1a1817151514141413131515,0x1d1c1a191616161515141717,0x201e1d1b1a18171716161819,0x22211f1e1b1a181716161a1b,0x2423221f1e1c1a1816161a1c,0x262423211f1d1b191615171d,0x28262423211e1d1a17151219,0x29282524221f1e1b18161319,0x2a28262522201d1c19161317,0x2b29272523211e1b19161312,0x2b2a282523211f1c1915120d,0x2c2a282624211e1c1916110c,0x2d2a282724221f1c1815100a,0x2d2b292624211e1b17140f07,0x2d2a292724211e1b18130d00,0x2d2b292624211e1a17110a00,0x2d2a282523201d1915100700,0x2d2b2826231f1c18140d0000,0x2c2a2725221e1b17120a0000,0x2b292624211d1b1610050000,0x2b282523201c19140d000000,0x2a2824221f1c171109000000,0x292723211d1b150f00000000,0x282622201c18130b00000000,0x2725211f1b17110600000000,0x2623201d19140e0000000000,0x25221f1c1712090000000000,0x23211d19150e000000000000,0x22201c18120a000000000000,0x211d19150f00000000000000,0x1e1b18120a00000000000000,0x1c19140e0000000000000000,0x191611090000000000000000,0x17120c000000000000000000,0x130e04000000000000000000,0xf0800000000000000000000,0xa0000000000000000000000,0x20000000000000000000000,0x0,0xc0c0c0c0b0b0b0b0b0b0b0c,0x151414141414141313131314,0x1a1a1a1a191919191819191a,0x1f1f1f1e1e1e1d1d1d1e1f1e,0x242423232322222121222222,0x272727262625252425262626,0x2a2a29292928282728292929,0x2d2d2c2c2b2b2a2a2c2b2c2c,0x302f2f2e2e2d2d2d2e2f2f2f,0x333231313030302f31313232,0x363333323232313333343435,0x383635353434333535363637,0x3a3737363635353638383939,0x3c393838373736383a3a3b3b,0x3d3b39393838383b3c3c3d3d,0x3e3d3a3a39393a3d3e3e3f3f,0x403e3c3b3b3a3c3f3f404141,0x413f3d3b3b3a3e4041414243,0x423f3e3c3c3b3f4243434343,0x43403f3c3b3b414244454545,0x43413f3d3b3b424445464747,0x42413f3d3b3a424546474747,0x43423f3d3b3a3f4547484848,0x4342403d3c3a3d4647484849,0x4341403d3b3a394548494a4b,0x4341403e3b393943484a4c4c,0x43413f3e3c393741484c4d4e,0x42413f3d3c3a373d474d4e4f,0x42403f3d3b393735484e5050,0x41403e3c3b393734454a4f51,0x413f3e3c3a383735444a4d51,0x403f3d3b3a3836343f484c4e,0x3f3e3c3b3937353340444a4d,0x3e3c3c3a383634334043484b,0x3d3c3a39373534323d434648,0x3b3b3937363533313c424547,0x3b3937363533323039404345,0x393736343432312f363c4142,0x373634333331302d30393c3e,0x36343332302f2d2b2934383b,0x33312f2e2c2a292725303436,0x2e2d2c2a29282624232a2f32]
def table : Table := ⟨12,3276800,fun i k => ((scores[i]?.getD 0) >>> (8*k))%256⟩
def mass : Fin 32 → ℕ → ℕ := fun k i => (((#[0x2b2220202224252628282929292a2a2a2a2a2a2a29292928262524222020222b,0x322d2525282a2b2e2e3032333334343434343434333332302e2e2e2a28252525,0x2b2b27272b2d2e31323435353739393939393939373735353432312e2d2b2727,0x262626262b2f31343639393b3d3d3f3f3f3f3f3f3f3d3d3b393634312f2c2b26,0x282828282c2f32363a3c3d3f40404141414141414140403f3d3d3c3a36322c28,0x292424242d31373a3c3d3e40404141424242424242424140403e3d3c3a37312d,0x29202020292e37393d3f3f4042434343434343434343434342403f3d3b39372e,0x282020202833383a3c3e3f414242444545454545454544444241413f3e3c3a38,0x332922222229373a3d3e4042424344444646464646464644434342403e3d3a37,0x2f2d2424242d2f383b3d3f4142444545464646464646464545444241413f3b38,0x34332c2c2c3033343a3d3f4143454547474747474747474747454543413f3d3a,0x3635322f2f2f3235393d40414343454747494949494949494747454341403d39,0x3a36343131313436383a3d3f4243464747494949494949494747464343423f3d,0x3c39383633333338393c3e40424446464848494949494949494846464442403e,0x3d3a383633333336383a3d414343454648484a4a4a4a4a4a4a4848464543413f,0x403e3b3734343437393b3e404244464848494b4b4b4b4b4b4b49494846464442,0x423f3c3a38353535383c3f4244454747494a4a4b4b4b4b4b4b4b4a4949474544,0x453f3d393734343437393d3f42454747494b4b4c4c4c4c4c4c4c4b4b49474747,0x4543403e3a353535383a3e40434547484a4a4c4d4d4d4d4d4d4d4c4c4a4a4847,0x4644403e3b38343434383b4044464848484a4c4c4e4e4e4e4e4e4e4c4c4a4848,0x484644413c38343434383c3f41444648494b4d4d4e4e4e4e4e4e4e4d4d4b4949,0x49474442403d393636363d40424447494a4c4c4e4e4f4f4f4f4f4f4f4e4c4c4a,0x48464442403e38343434383e40424648484a4c4e4e4e4e4e4e4e4e4e4e4e4c4a,0x49474543413f38343434383c3f41434547494b4b4c4d4d4d4d4d4d4d4c4c4b49,0x48464442403d3a37343434373d4042444648484a4b4b4d4d4d4d4d4d4d4b4a4a,0x484646443f3d393632323236393d3f41444648494a4a4c4c4c4c4c4c4c4a4a49,0x48474543413e3c3832323235383c3e4143454748484a4b4b4b4b4b4b4b4a4a48,0x47454442403d3b373530303035373d40424445454749494a4a4a4a4a4a4a4949,0x46444442413f3c373430303034373a3c3f414244464747494949494949494747,0x44444341403e3b3936332e2e2e36393b3e404143444446464848484848484846,0x464443403d3b3a3734312c2c2c3134373a3d4040434446464848484848484846,0x45444242403d3a37342f2a2a2a2f3234373a3d40424444454747474747474745,0x45434342403e3b3532302d2828282d32353b3e40424243454546464646464646,0x4444434140403d38302c27242424272c30383c3d404143444446464646464646,0x43434242413f3e3b393228222222242832393b3e3f4142424345454545454545,0x44434341403f3d3b383128222020202228383b3d3f4040414343444444444444,0x434242413f3f3e3b3a3629211c1c1c21292e363a3b3e3f414242434343434343,0x4141403f3f3d3c3a35312e29251a1a1a292e31353a3c3d3f3f40404141414141,0x40403f3f3d3a3834312f2c28241f1f1f24282c2f3438383a3d3f3f4040404040,0x3b3b383837363633322f2c2a2321212123272a2c2f3233363737383b3b3b3b3b,0x36363635333331302e2d2a27252121212121272a2d2e30313133353536363636,0x3030302f2f2d2d2c2c2a2625221f1f291f1f222526282a2c2d2d2f2f30303030,0x2a2a2a2929282827252422211f1c1c24241c1c1f21222425272828292a2a2a2a,0x2d2d2d2d2c2c2b2928262523211f1f29291f1f1f2325262829292b2c2c2d2d2d,0x3232323230302f2d2d2b2a27262323262f2f26232326272a2b2d2f3030323232,0x353535353533323231302e2c2927272d33332d2727292c2e3031323233333535,0x36363636363535333331302e2c292929373a342929292c303131333335353636,0x3838383838363634343432312f2e2b2b373b3b372b2b2e2f3132343434363838,0x393939393939383636353432302e2e303b3f3f3b302e2e303234353536383839,0x3b3b3b3b3b3b393938373535332f2f2f343d4341342f2f2f313335373839393b,0x3c3c3c3c3c3c3b3b3939373634323030383f44443f3830303234363739393b3c,0x3d3d3d3d3d3d3d3c3c3a38373634313131414545413b313134363738383a3c3c,0x3e3e3e3e3e3e3e3c3c3c3a3a38363532323c424747423232323536383a3c3c3c,0x3e3f3f3f3f3f3f3f3e3c3c3b39373532323e454a4a453e32323537393b3c3c3e,0x3f404040404040403f3f3d3b3a3835333333404a4c4740333333383a3a3b3d3f,0x3f414141414141413f3f3e3c3c3a3836343443484c4c4843343436383a3c3e3e,0x404041414141414141403e3e3c3b38363333444a4e4e4a44333336383b3c3c3e,0x40404242424242424240403e3d3a3a3836363a464b4e4e463a363636383a3d3e,0x3f404242424242424240403f3f3c3a3936363f454b4c4c4b453f3636393a3c3f,0x3e41414242424242424241413e3c3b38363636414a4b4b4a47413636383b3c3c,0x3e40404343434343434340403e3d3d3a38373744474849494844373737383a3d,0x3f3f404042424242424242403f3f3d3a38383d45474748484747453d38383a3d,0x3c3f40404242424242424240403f3c393939393f454647474646453f39393939,0x3c3e3e404242424242424240403e3c3c3b3a3a4244464647474646443a3a3a3b,0x3b3b3e404042424242424242403e3e3b3a39393943444545454544434139393a,0x3a3b3d40404141414141414140403d3b3a3a3939404243434545434240393939,0x3a3b3c3c3f404040404040403f3f3c3c3b3a39393f41414343434341413f3939,0x393a3a3b3e3e3f3f3f3f3f3f3f3e3e3b3a393838383d3f41414141413f3d3838,0x38393a3a3d3d3e3e3e3e3e3e3e3d3d3a3a3a3938383c3d3f3f3f3f3f3d3c3838,0x37383839393b3b3d3d3d3d3d3d3d3b3939383837373a3c3d3e3e3e3e3d3c3a37,0x36373737383a3a3c3c3c3c3c3c3c3a3a383737363636383a3b3c3d3c3b3a3836,0x353536363636383a3a3a3a3a3a3a38383636363635353638393a3a3a3a393835,0x3334343535353535393939393939393535353534343333363738383838373633,0x3232323333343434363636363636363434343333333232323335353636353332,0x3131313132323232343434343434343232323232313131313133333333333331,0x2e2e2e2f2f2f303030313131313131313030302f2f2e2e2e2e2f30303030302f,0x2c2c2d2d2d2e2e2f2f2f2f2f2f2f2f2f2f2f2e2e2e2d2d2d2c2c2d2d2e2e2d2c,0x29292a2a2a2b2b2b2c2c2c2c2c2c2c2c2c2c2b2b2b2a2a2a29292a2b2b2b2b2a,0x272727272828282929292a2a2a2a2a2a2a292929282827272727272728282827,0x2424242424252526262626262626262626262626252525242424242424252524,0x2020202020212121212222222222222222222221212121202020202020212120,0x1c1c1c1c1d1d1d1d1e1e1e1e1e1e1e1e1e1e1e1e1e1d1d1d1d1c1c1c1c1c1d1d,0x1717181818181818191919191919191919191919191918181818181817171717,0x1111111111111212121212121212121212121212121212121111111111111111,0x808080808080808080808080808080808080808080808080808080808080808,0x0,0x0,0x4040404040404000000000000000000000000,0xb0b0b0b0b0b0b0000000000000000000000,0x909111111111111110909000000000000000000,0x5050f151515151515150f0f050500000000000000,0xd13131717171717171713130d00000000000000,0x81116161a1a1a1a1a1a1a16161108080000000000,0xe141419191c1c1c1c1c1c1c1914140e0000000000,0x90911171b1b1e1e1e1e1e1e1e1b1b17110900000000,0xe1419191d202020202020201d1d1914140e000000,0x71117171b1e1e222222222222221e1b1b1711070000,0xd13191d1f1f232323232323231f1f1d1913130d00,0x410161a1e1e212424242424242421211e1e1a161004,0xa13171c1c1f22222525252525252522221f1c17130a,0xf000000000000000000000f151a1d202323262626262626262323201d1d1a15,0x120800000000000000000812171b1e22222424272727272727272422221e1b17,0x130c0000000000000000000c191d1d1f232525282828282828282525231f1d19,0x1a150f02000000000000020f151a1e202424262929292929292926262420201e,0x1b1712090000000000000912171b1f21212527272a2a2a2a2a2a2a272525211f,0x201c130d000000000000000d13191c20222528282b2b2b2b2b2b2b2828252220,0x211d1a150f0500000000050f151a1d21232626282b2b2b2b2b2b2b2828262623,0x211e1b161209000000000009161b1e2124242629292b2b2b2b2b2b2b29292624,0x24211e1b170c00000000000c13171b1e21242729292b2b2b2b2b2b2b29292724,0x24221f1c18140f060000000f14181c1f2224272729292b2b2b2b2b2b2b292727,0x25221f1c19151009000000091015191f2222252729292b2b2b2b2b2b2b292927,0x2424221f1c19150c0000000c1215191c1f22242727292a2a2a2a2a2a2a292927,0x2624221f1d1a16130e0606060e161a1d1f2224242628282b2b2b2b2b2b2b2826,0x262421211f1917140f0909090f1417191c1f21242628282a2a2a2a2a2a2a2828,0x262623211f1d1a17130b0b0b1013171a1d1f2123262627292929292929292727,0x272522211f1c191714110c0c0c1114191c1f2122222527272828282828282827,0x26242222201e1b1914100e0e0e101417191b1e20222426262727272727272726,0x242323211f1d1a191613111111111316191a1d1f212323242426262626262626,0x2323221f1e1c1a18151310101510101315181c1e1e1f22232325252525252525,0x21211f1e1e1c1a1817141010101010121417181a1c1e1f1f2123232323232323,0x21201e1e1c1a19171513121212121212131517191a1c1c1e2020212121212121,0x1f1d1d1c1a18181613131212121712121213131516181a1c1d1d1f1f1f1f1f1f,0x1b1a1a181817151414131312121313121213131414151718181a1b1b1b1b1b1b,0x1919171716141312121211111010101010111212121314141617171919191919,0x13131212121111111110100f0f0f0f0f0f0f1010101111111212121313131313,0xf0f0f0f0e0e0e0e0e0d0d0d0c0c0c0c0c0c0d0d0d0e0e0e0e0e0f0f0f0f0f0f,0xa0a0a0a0a0a0a0a0a0a09090909090909090909090a0a0a0a0a0a0a0a0a0a0a,0x0,0x0,0x0,0x0,0x0,0x707070707000000000000000000000000000000000000000000000000000707,0xa0a0a0a0a0a020000000000000000000000000000000000000000000002020a,0xb0b0b0b0b0b060600000000000000000000000000000000000000000006060b,0xc0c0c0c0c0c070700000000000000000000000000000000000000000000070c,0xd0d0d0d0d0d0d08000000000000000000000000000000000000000000000808,0xf0f0f0f0f0f0f09090000000000000000000000000000000000000000000909,0xf0f0f0f0f0f0f09090000000000000000000000000000000000000000000009,0x910101010101010090900000000000000000000000000000000000000000009,0xa101010101010100a0a0000000000000000000000000000000000000000000a,0xa0a111111111111110a00000000000000000000000000000000000000000000,0xb0b111111111111110b0b000000000000000000000000000000000000000000,0xb111111111111110b0b000000000000000000000000000000000000000000,0xc0c121212121212120c000000000000000000000000000000000000000000,0xc0c121212121212120c0c0000000000000000000000000000000000000000,0xd131313131313130d0d0000000000000000000000000000000000000000,0xd0d131313131313130d0d00000000000000000000000000000000000000,0xd0d141414141414140d0d00000000000000000000000000000000000000,0x1010d0d131313131313130d01010000000000000000000000000000000000,0xd0d131313131313130d0d000000000000000000000000000000000000,0xc131313131313130c0c000000000000000000000000000000000000,0xb0b131313131313130b000000000000000000000000000000000000,0xb0b121212121212120b0b0000000000000000000000000000000000,0xa111111111111110a0a0000000000000000000000000000000000,0xa0a111111111111110a0a00000000000000000000000000000000,0x90910101010101010090900000000000000000000000000000000,0x9090f0f0f0f0f0f0f0900000000000000000000000000000000,0x8080f0f0f0f0f0f0f0808000000000000000000000000000000,0x70d0d0d0d0d0d0d0707000000000000000000000000000000,0x6060d0d0d0d0d0d0d06000000000000000000000000000000,0x6060c0c0c0c0c0c0c06060000000000000000000000000000,0x20b0b0b0b0b0b0b02020000000000000000000000000000,0xa0a0a0a0a0a0a000000000000000000000000000000,0x8080808080808000000000000000000000000000000,0x40404040404040000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x404050505050505050505050505050505050505050505050505050505050504,0xb0b0b0b0b0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0c0c0c0c0c0c0b0b0b,0xe0e0e0f0f0f0f10101011111111111111111111111111111010100f0f0f0f0e,0x1213111111121213131314141414161616161616161414141413131212121111,0x13151513131314141415151717181a1a1a1a1a1a1a1818171515151414141313,0x1417171414151516161619191a1c1c1d1d1d1d1d1d1d1c1a1a19161616151514,0x161619181616161717181a1b1d1e1e202020202020201e1e1d1b1a1a18171616,0x16161a1a16161617181a1b1e1f1f212222222222222221211f1f1e1b1a181716,0x16161a1a161616181a1c1e1f1f222323242424242424242323221f1e1c1a1816,0x1515151717151516191b1d1f212324242626262626262624242321211f1d1b19,0x17151212121215171a1d1e2123242426262828282828282826242423211e1d1a,0x1816131319131316181b1f2222242528282929292929292928282524221f1e1b,0x1c19131313131316191c1d2022252626282a2a2a2a2a2a2a282826252522201d,0x1b19161312121213191b1e212325252729292b2b2b2b2b2b2b2927272523211e,0x1c1915120d0d0d1215191c1f212325282a2a2b2b2b2b2b2b2b2a2a2825232321,0x1e1c19160c0c0c1116191c1e21242628282a2c2c2c2c2c2c2c2a2a2828262421,0x1f1c1815100a0a0a10151c1f22242727282a2a2d2d2d2d2d2d2d2a2a28272422,0x211e1b140f0707070f14171b1e212426292b2b2d2d2d2d2d2d2d2b2b29262624,0x211e1b18130d00000013181b1e21242729292a2a2d2d2d2d2d2d2d2a29292724,0x211e1a17110a0000000a11171a21242426292b2b2d2d2d2d2d2d2d2b2b292624,0x23201d191507000000071015191d20232528282a2d2d2d2d2d2d2d2a2a282525,0x231f1c18140d000000000014181c1f232626282b2b2d2d2d2d2d2d2d2b282826,0x22221e17120a00000000000a12171b1e2225272a2a2c2c2c2c2c2c2c2a2a2725,0x24211d1b161005000000000510161b1d21242626292b2b2b2b2b2b2b29292626,0x23201c19140d0000000000000014191c2023232528282b2b2b2b2b2b2b282825,0x22221f1c1711000000000000000911171c1f222428282a2a2a2a2a2a2a282824,0x23211d1b150f00000000000000000f151b1d2123232727292929292929292723,0x22201c18130b0000000000000000000b181c1c20222626282828282828282626,0x211f1f1b17110600000000000000000611171b1f212125272727272727272525,0x20201d19140e000000000000000000000e14191d1d2023232626262626262623,0x221f1c17171200000000000000000000000912171c1f22222525252525252522,0x211d1d19150e0000000000000000000000000e15191d1d212323232323232321,0x20201c18120a0000000000000000000000000a1218181c202022222222222222,0x1d1d1915150f00000000000000000000000000000f15191d1d21212121212121,0x1e1b1818120a00000000000000000000000000000a1218181b1b1e1e1e1e1e1e,0x1c1919140e00000000000000000000000000000000000e1419191c1c1c1c1c1c,0x1916161109090000000000000000000000000000000009111116191919191919,0x1717120c0c000000000000000000000000000000000000000c12121717171717,0x13130e0e0400000000000000000000000000000000000000040e0e1313131313,0xf0f080800000000000000000000000000000000000000000000080f0f0f0f0f,0xa0a0a000000000000000000000000000000000000000000000000000a0a0a0a,0x202020000000000000000000000000000000000000000000000000002020202,0x0,0xc0c0c0c0c0c0c0c0b0b0b0b0b0b0b0b0c0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c,0x1515151514141414141414141313131313131313131314141414141414151515,0x1a1a1a1a1a1a1a1a1a191919191818191919191818191919191a1a1a1a1a1a1a,0x1f1f1f1f1f1f1f1f1e1e1e1e1d1d1d1d1e1e1e1d1d1d1d1d1e1e1e1f1f1f1f1f,0x2424242424242423232323222221212122222222212121222223232323242424,0x2727272727272727272626252524242426262626252424252526262627272727,0x2a2a2a2a2a2a2a2a2929292928282727282929292927272728282929292a2a2a,0x2d2d2d2d2d2d2d2d2c2c2c2b2b2a2a2a2b2b2c2c2b2b2a2a2a2b2b2c2c2c2d2d,0x303030303030302f2f2f2e2e2d2d2d2d2d2e2f2f2f2e2d2d2d2d2e2e2e2f2f2f,0x3333333333333332323131313030302f2f3131323231312f2f30303031313132,0x3336363636363636333333323232313133333434343433333131323232323333,0x3638383838383838363635353434343333353536373635353333333434353536,0x373a3a3a3a3a3a3a373737373636353535363838393938383635353536363737,0x39393c3c3c3c3c3c3c393938383737363636383a3b3b3a3a3836363737383838,0x3b3b3d3d3d3d3d3d3d3b3b393939383838383b3c3c3d3d3c3b38383838383939,0x3a3d3d3e3e3e3e3e3e3e3d3a3a3a3939393a3d3e3e3f3f3e3e3d3a3939393a3a,0x3c3e3e404040404040403e3e3c3b3b3a3a3a3c3f3f4141403f3f3c3a3a3b3b3b,0x3d3d3f414141414141413f3f3d3b3b3b3a3a3e40414142424141403a3a3a3b3b,0x3c3e3f3f424242424242423f3e3e3c3c3b3b3b42434343434343423f3b3b3c3c,0x3c3f40404343434343434340403f3c3b3b3b3b4142444545454442413b3b3b3b,0x3d3f3f414343434343434341413f3f3d3b3b3b424445464747464544423b3b3b,0x3d3d3f41414242424242424241413f3d3b3a3a3a4245474747474645423a3a3b,0x3b3d3f42424343434343434342423f3d3d3b3a3a3f454748484848453f3a3a3a,0x3c3d40404242434343434343434240403d3c3a3a3d46474848484847463d3a3a,0x3b3b3d404141434343434343434141403d3b3a39393945484a4b49484539393a,0x393b3e404041434343434343434141403e3e3b39393943484a4c4c4a48433939,0x393c3e3e3f414143434343434343413f3f3e3c39373741484c4d4d4c48413737,0x373a3c3d3f41414242424242424241413f3d3c3c3a37373d474d4f4e473d3737,0x37393b3d3f3f404242424242424240403f3f3d3b39373535484e50504e483535,0x37393b3c3c3e40404141414141414140403e3c3b39373434344a4f4f4a453434,0x3537383a3c3e3f3f414141414141413f3f3e3c3c3a38373535444a4d4d4a3535,0x3436383a3b3d3d3f3f404040404040403f3d3d3b3a383634343f484c4c483f34,0x33333739393b3c3e3e3f3f3f3f3f3f3f3e3e3c3b393735333333404a4d444033,0x33333436383a3c3c3c3e3e3e3e3e3e3e3c3c3c3a3a3836343333404348484340,0x323234353739393a3c3c3d3d3d3d3d3d3d3c3a3a3937353432323d434646433d,0x31313133353637393b3b3b3b3b3b3b3b3b3b3b39373636353131313c4247453c,0x393030323335363737393b3b3b3b3b3b3b393937373635333230303940434340,0x362f2f313234343436373739393939393939373736343432312f2f2f3c41413c,0x392d2d2d303133333436363737373737373736363433333331302d2d30393c3c,0x3429292b2d2f3032333334343636363636363634333332302f2d2b2929343838,0x30252525272a2c2c2e2f31313333333333333331312f2e2c2a29272525253436,0x2f2a2323242628292a2c2c2d2e2e2e2e2e2e2e2d2d2c2a2a2928262423232a2f] : Array ℕ)[i]?.getD 0) >>> (8*k.val))%256

def rA037W006I000Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨18,19⟩,false,3276800⟩,⟨⟨19,20⟩,false,3276800⟩,⟨⟨20,23⟩,false,3276800⟩,⟨⟨23,28⟩,false,3276800⟩,⟨⟨28,39⟩,false,3276800⟩],[⟨⟨16,40⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨21,22⟩,false,6553600⟩,⟨⟨22,24⟩,false,6553600⟩,⟨⟨24,26⟩,false,6553600⟩,⟨⟨26,28⟩,false,6553600⟩,⟨⟨28,32⟩,false,6553600⟩,⟨⟨32,36⟩,false,6553600⟩],[⟨⟨14,28⟩,false,0⟩,⟨⟨28,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,42⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨27,28⟩,false,9830400⟩,⟨⟨28,29⟩,false,9830400⟩,⟨⟨29,30⟩,false,9830400⟩,⟨⟨30,31⟩,false,9830400⟩],[⟨⟨13,28⟩,false,0⟩,⟨⟨28,35⟩,false,0⟩,⟨⟨35,39⟩,false,0⟩,⟨⟨39,43⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨13,29⟩,false,0⟩,⟨⟨29,37⟩,false,0⟩,⟨⟨37,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨12,29⟩,false,0⟩,⟨⟨29,37⟩,false,0⟩,⟨⟨37,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨11,29⟩,false,0⟩,⟨⟨29,38⟩,false,0⟩,⟨⟨38,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨11,29⟩,false,0⟩,⟨⟨29,38⟩,false,0⟩,⟨⟨38,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨11,30⟩,false,0⟩,⟨⟨30,39⟩,false,0⟩,⟨⟨39,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨10,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,40⟩,false,0⟩,⟨⟨40,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨10,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,40⟩,false,0⟩,⟨⟨40,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨10,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,40⟩,false,0⟩,⟨⟨40,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨10,31⟩,false,0⟩,⟨⟨31,41⟩,false,0⟩,⟨⟨41,46⟩,false,0⟩,⟨⟨46,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩,⟨⟨50,52⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row0 : GoodRow grid table 37 6 0 :=
  checked_row grid table 37 6 0 ⟨1310720000,⟨-60000,96480000⟩,⟨1307100000,1310720000⟩,⟨77603400,107223000⟩,⟨-99006000,-73677600⟩,⟨152868600,178758000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I000Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound0 : ∀ k : Fin 32, mass k 0 ≤ table.lower 0 (projectionRange grid 0 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I001Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨20,21⟩,false,3276800⟩,⟨⟨21,22⟩,false,3276800⟩,⟨⟨22,24⟩,false,3276800⟩,⟨⟨24,29⟩,false,3276800⟩,⟨⟨29,38⟩,false,3276800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨18,40⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩,⟨⟨24,25⟩,false,6553600⟩,⟨⟨25,26⟩,false,6553600⟩,⟨⟨26,27⟩,false,6553600⟩,⟨⟨27,29⟩,false,6553600⟩,⟨⟨29,32⟩,false,6553600⟩,⟨⟨32,35⟩,false,6553600⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨17,29⟩,false,0⟩,⟨⟨29,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨16,29⟩,false,0⟩,⟨⟨29,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨15,29⟩,false,0⟩,⟨⟨29,36⟩,false,0⟩,⟨⟨36,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨14,29⟩,false,0⟩,⟨⟨29,37⟩,false,0⟩,⟨⟨37,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨14,30⟩,false,0⟩,⟨⟨30,38⟩,false,0⟩,⟨⟨38,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨13,30⟩,false,0⟩,⟨⟨30,39⟩,false,0⟩,⟨⟨39,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨13,30⟩,false,0⟩,⟨⟨30,39⟩,false,0⟩,⟨⟨39,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨13,31⟩,false,0⟩,⟨⟨31,40⟩,false,0⟩,⟨⟨40,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,49⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨12,31⟩,false,0⟩,⟨⟨31,40⟩,false,0⟩,⟨⟨40,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨12,31⟩,false,0⟩,⟨⟨31,41⟩,false,0⟩,⟨⟨41,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨12,32⟩,false,0⟩,⟨⟨32,42⟩,false,0⟩,⟨⟨42,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩,⟨⟨51,52⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row1 : GoodRow grid table 37 6 1 :=
  checked_row grid table 37 6 1 ⟨1310720000,⟨96360000,192380000⟩,⟨1296460000,1307220000⟩,⟨85311900,115179000⟩,⟨-94809000,-69705900⟩,⟨155009700,180714000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I001Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound1 : ∀ k : Fin 32, mass k 1 ≤ table.lower 1 (projectionRange grid 1 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I002Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,7⟩,true,0⟩,⟨⟨22,23⟩,false,3276800⟩,⟨⟨23,25⟩,false,3276800⟩,⟨⟨25,29⟩,false,3276800⟩,⟨⟨29,37⟩,false,3276800⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨20,39⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩,⟨⟨27,28⟩,false,6553600⟩,⟨⟨28,29⟩,false,6553600⟩,⟨⟨29,30⟩,false,6553600⟩,⟨⟨30,31⟩,false,6553600⟩,⟨⟨31,32⟩,false,6553600⟩,⟨⟨32,33⟩,false,6553600⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨19,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨18,30⟩,false,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨17,30⟩,false,0⟩,⟨⟨30,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨16,30⟩,false,0⟩,⟨⟨30,37⟩,false,0⟩,⟨⟨37,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨16,31⟩,false,0⟩,⟨⟨31,38⟩,false,0⟩,⟨⟨38,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨15,31⟩,false,0⟩,⟨⟨31,39⟩,false,0⟩,⟨⟨39,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨15,31⟩,false,0⟩,⟨⟨31,39⟩,false,0⟩,⟨⟨39,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨14,31⟩,false,0⟩,⟨⟨31,40⟩,false,0⟩,⟨⟨40,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨14,32⟩,false,0⟩,⟨⟨32,41⟩,false,0⟩,⟨⟨41,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨14,32⟩,false,0⟩,⟨⟨32,41⟩,false,0⟩,⟨⟨41,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,22⟩,false,0⟩,⟨⟨22,32⟩,false,0⟩,⟨⟨32,42⟩,false,0⟩,⟨⟨42,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩,⟨⟨51,52⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row2 : GoodRow grid table 37 6 2 :=
  checked_row grid table 37 6 2 ⟨1310720000,⟨192260000,287240000⟩,⟨1278800000,1296580000⟩,⟨92815200,122859000⟩,⟨-90552000,-65693700⟩,⟨157056300,182559000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I002Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound2 : ∀ k : Fin 32, mass k 2 ≤ table.lower 2 (projectionRange grid 2 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I003Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩,⟨⟨25,27⟩,false,3276800⟩,⟨⟨27,30⟩,false,3276800⟩,⟨⟨30,36⟩,false,3276800⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨22,38⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨21,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,40⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨19,30⟩,false,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨19,31⟩,false,0⟩,⟨⟨31,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨18,31⟩,false,0⟩,⟨⟨31,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨17,31⟩,false,0⟩,⟨⟨31,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨17,32⟩,false,0⟩,⟨⟨32,39⟩,false,0⟩,⟨⟨39,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨16,32⟩,false,0⟩,⟨⟨32,40⟩,false,0⟩,⟨⟨40,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨16,32⟩,false,0⟩,⟨⟨32,40⟩,false,0⟩,⟨⟨40,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨15,32⟩,false,0⟩,⟨⟨32,40⟩,false,0⟩,⟨⟨40,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨15,32⟩,false,0⟩,⟨⟨32,41⟩,false,0⟩,⟨⟨41,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row3 : GoodRow grid table 37 6 3 :=
  checked_row grid table 37 6 3 ⟨1310720000,⟨287120000,380540000⟩,⟨1254220000,1278920000⟩,⟨100094400,130245000⟩,⟨-86244000,-61641000⟩,⟨159008400,184296000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I003Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound3 : ∀ k : Fin 32, mass k 3 ≤ table.lower 3 (projectionRange grid 3 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I004Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩,⟨⟨28,29⟩,false,3276800⟩,⟨⟨29,31⟩,false,3276800⟩,⟨⟨31,32⟩,false,3276800⟩,⟨⟨32,34⟩,false,3276800⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨24,37⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨22,30⟩,false,0⟩,⟨⟨30,34⟩,false,0⟩,⟨⟨34,39⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨20,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨19,31⟩,false,0⟩,⟨⟨31,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨19,32⟩,false,0⟩,⟨⟨32,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨18,32⟩,false,0⟩,⟨⟨32,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row4 : GoodRow grid table 37 6 4 :=
  checked_row grid table 37 6 4 ⟨1310720000,⟨380420000,471780000⟩,⟨1222820000,1254340000⟩,⟨107133300,137313000⟩,⟨-81882000,-57553200⟩,⟨160866000,185922000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I004Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound4 : ∀ k : Fin 32, mass k 4 ≤ table.lower 4 (projectionRange grid 4 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I005Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨26,36⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨24,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,38⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨23,31⟩,false,0⟩,⟨⟨31,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨22,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row5 : GoodRow grid table 37 6 5 :=
  checked_row grid table 37 6 5 ⟨1310720000,⟨471660000,560460000⟩,⟨1184800000,1222940000⟩,⟨113915700,144054000⟩,⟨-77469000,-53430300⟩,⟨162626400,187434000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I005Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound5 : ∀ k : Fin 32, mass k 5 ≤ table.lower 5 (projectionRange grid 5 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I006Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨30,34⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨25,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨23,32⟩,false,0⟩,⟨⟨32,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row6 : GoodRow grid table 37 6 6 :=
  checked_row grid table 37 6 6 ⟨1310720000,⟨560340000,646100000⟩,⟨1140380000,1184920000⟩,⟨120420000,150447000⟩,⟨-73011000,-49275000⟩,⟨164286900,188835000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I006Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound6 : ∀ k : Fin 32, mass k 6 ≤ table.lower 6 (projectionRange grid 6 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I007Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row7 : GoodRow grid table 37 6 7 :=
  checked_row grid table 37 6 7 ⟨1310720000,⟨645980000,728240000⟩,⟨1089760000,1140500000⟩,⟨126638100,156474000⟩,⟨-68508000,-45087300⟩,⟨165850200,190122000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I007Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound7 : ∀ k : Fin 32, mass k 7 ≤ table.lower 7 (projectionRange grid 7 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I008Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,26⟩,true,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,26⟩,true,0⟩,⟨⟨26,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row8 : GoodRow grid table 37 6 8 :=
  checked_row grid table 37 6 8 ⟨1310720000,⟨728120000,806440000⟩,⟨1033240000,1089880000⟩,⟨132548400,162129000⟩,⟨-63966000,-40875300⟩,⟨167313600,191295000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I008Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound8 : ∀ k : Fin 32, mass k 8 ≤ table.lower 8 (projectionRange grid 8 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I009Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,25⟩,true,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,23⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row9 : GoodRow grid table 37 6 9 :=
  checked_row grid table 37 6 9 ⟨1310720000,⟨806320000,880280000⟩,⟨971100000,1033360000⟩,⟨138140100,167391000⟩,⟨-59385000,-36639000⟩,⟨168674400,192354000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I009Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound9 : ∀ k : Fin 32, mass k 9 ≤ table.lower 9 (projectionRange grid 9 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I010Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,25⟩,true,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row10 : GoodRow grid table 37 6 10 :=
  checked_row grid table 37 6 10 ⟨1310720000,⟨880160000,949340000⟩,⟨903720000,971220000⟩,⟨143399700,172251000⟩,⟨-54768000,-32378400⟩,⟨169935300,193293000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I010Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound10 : ∀ k : Fin 32, mass k 10 ≤ table.lower 10 (projectionRange grid 10 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I011Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,25⟩,true,0⟩,⟨⟨25,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,24⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,25⟩,true,0⟩,⟨⟨25,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,31⟩,true,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,25⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,26⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row11 : GoodRow grid table 37 6 11 :=
  checked_row grid table 37 6 11 ⟨1310720000,⟨949220000,1013260000⟩,⟨831440000,903840000⟩,⟨148311000,176694000⟩,⟨-50115000,-28098900⟩,⟨171093600,194118000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I011Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound11 : ∀ k : Fin 32, mass k 11 ≤ table.lower 11 (projectionRange grid 11 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I012Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row12 : GoodRow grid table 37 6 12 :=
  checked_row grid table 37 6 12 ⟨1310720000,⟨1013140000,1071680000⟩,⟨754660000,831560000⟩,⟨152868600,180714000⟩,⟨-45435000,-23803200⟩,⟨172149300,194826000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I012Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound12 : ∀ k : Fin 32, mass k 12 ≤ table.lower 12 (projectionRange grid 12 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I013Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,25⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,28⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,29⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row13 : GoodRow grid table 37 6 13 :=
  checked_row grid table 37 6 13 ⟨1310720000,⟨1071560000,1124300000⟩,⟨673780000,754780000⟩,⟨157056300,184296000⟩,⟨-40728000,-19494000⟩,⟨173102400,195417000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I013Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound13 : ∀ k : Fin 32, mass k 13 ≤ table.lower 13 (projectionRange grid 13 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I014Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,25⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,28⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,30⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,31⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row14 : GoodRow grid table 37 6 14 :=
  checked_row grid table 37 6 14 ⟨1310720000,⟨1124180000,1170820000⟩,⟨589240000,673900000⟩,⟨160866000,187434000⟩,⟨-35994000,-15171300⟩,⟨173947500,195891000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I014Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound14 : ∀ k : Fin 32, mass k 14 ≤ table.lower 14 (projectionRange grid 14 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I015Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,30⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,31⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,32⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row15 : GoodRow grid table 37 6 15 :=
  checked_row grid table 37 6 15 ⟨1310720000,⟨1170700000,1211000000⟩,⟨501520000,589360000⟩,⟨164286900,190122000⟩,⟨-31239000,-10840500⟩,⟨174690000,196245000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I015Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound15 : ∀ k : Fin 32, mass k 15 ≤ table.lower 15 (projectionRange grid 15 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I016Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,33⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row16 : GoodRow grid table 37 6 16 :=
  checked_row grid table 37 6 16 ⟨1310720000,⟨1210880000,1244620000⟩,⟨411080000,501640000⟩,⟨167313600,192354000⟩,⟨-26466000,-6504300⟩,⟨175327200,196482000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I016Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound16 : ∀ k : Fin 32, mass k 16 ≤ table.lower 16 (projectionRange grid 16 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I017Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,30⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,31⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row17 : GoodRow grid table 37 6 17 :=
  checked_row grid table 37 6 17 ⟨1310720000,⟨1244500000,1271480000⟩,⟨318400000,411200000⟩,⟨169935300,194118000⟩,⟨-21678000,-2162700⟩,⟨175859100,196602000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I017Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound17 : ∀ k : Fin 32, mass k 17 ≤ table.lower 17 (projectionRange grid 17 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I018Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row18 : GoodRow grid table 37 6 18 :=
  checked_row grid table 37 6 18 ⟨1310720000,⟨1271360000,1291480000⟩,⟨224020000,318520000⟩,⟨172149300,195417000⟩,⟨-16875000,2421000⟩,⟨176285700,196608000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I018Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound18 : ∀ k : Fin 32, mass k 18 ≤ table.lower 18 (projectionRange grid 18 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I019Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,39⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row19 : GoodRow grid table 37 6 19 :=
  checked_row grid table 37 6 19 ⟨1310720000,⟨1291360000,1304460000⟩,⟨128400000,224140000⟩,⟨173947500,196245000⟩,⟨-12063000,7245000⟩,⟨176604300,196608000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I019Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound19 : ∀ k : Fin 32, mass k 19 ≤ table.lower 19 (projectionRange grid 19 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I020Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row20 : GoodRow grid table 37 6 20 :=
  checked_row grid table 37 6 20 ⟨1310720000,⟨1304340000,1310380000⟩,⟨32100000,128520000⟩,⟨175327200,196602000⟩,⟨-7245000,12063000⟩,⟨176604300,196608000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I020Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound20 : ∀ k : Fin 32, mass k 20 ≤ table.lower 20 (projectionRange grid 20 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I021Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row21 : GoodRow grid table 37 6 21 :=
  checked_row grid table 37 6 21 ⟨1310720000,⟨1309080000,1310720000⟩,⟨-64360000,32220000⟩,⟨176285700,196608000⟩,⟨-2421000,16875000⟩,⟨176285700,196608000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I021Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound21 : ∀ k : Fin 32, mass k 21 ≤ table.lower 21 (projectionRange grid 21 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I022Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,38⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row22 : GoodRow grid table 37 6 22 :=
  checked_row grid table 37 6 22 ⟨1310720000,⟨1300800000,1309200000⟩,⟨-160500000,-64240000⟩,⟨176285700,196608000⟩,⟨2162700,21678000⟩,⟨175859100,196602000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I022Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound22 : ∀ k : Fin 32, mass k 22 ≤ table.lower 22 (projectionRange grid 22 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I023Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,30⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,36⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row23 : GoodRow grid table 37 6 23 :=
  checked_row grid table 37 6 23 ⟨1310720000,⟨1285460000,1300920000⟩,⟨-255760000,-160380000⟩,⟨175327200,196602000⟩,⟨6504300,26466000⟩,⟨175327200,196482000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I023Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound23 : ∀ k : Fin 32, mass k 23 ≤ table.lower 23 (projectionRange grid 23 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I024Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,29⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,31⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,32⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,33⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,34⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,35⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,36⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row24 : GoodRow grid table 37 6 24 :=
  checked_row grid table 37 6 24 ⟨1310720000,⟨1263180000,1285580000⟩,⟨-349640000,-255640000⟩,⟨173947500,196245000⟩,⟨10840500,31239000⟩,⟨174690000,196245000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I024Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound24 : ∀ k : Fin 32, mass k 24 ≤ table.lower 24 (projectionRange grid 24 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I025Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,26⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,29⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,31⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,32⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,33⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,34⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,35⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row25 : GoodRow grid table 37 6 25 :=
  checked_row grid table 37 6 25 ⟨1310720000,⟨1234040000,1263300000⟩,⟨-441620000,-349520000⟩,⟨172149300,195417000⟩,⟨15171300,35994000⟩,⟨173947500,195891000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I025Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound25 : ∀ k : Fin 32, mass k 25 ≤ table.lower 25 (projectionRange grid 25 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I026Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,31⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,32⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,33⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row26 : GoodRow grid table 37 6 26 :=
  checked_row grid table 37 6 26 ⟨1310720000,⟨1198200000,1234160000⟩,⟨-531200000,-441500000⟩,⟨169935300,194118000⟩,⟨19494000,40728000⟩,⟨173102400,195417000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I026Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound26 : ∀ k : Fin 32, mass k 26 ≤ table.lower 26 (projectionRange grid 26 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I027Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,30⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,31⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,32⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row27 : GoodRow grid table 37 6 27 :=
  checked_row grid table 37 6 27 ⟨1310720000,⟨1155880000,1198320000⟩,⟨-617920000,-531080000⟩,⟨167313600,192354000⟩,⟨23803200,45435000⟩,⟨172149300,194826000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I027Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound27 : ∀ k : Fin 32, mass k 27 ≤ table.lower 27 (projectionRange grid 27 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I028Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,28⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,30⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,31⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row28 : GoodRow grid table 37 6 28 :=
  checked_row grid table 37 6 28 ⟨1310720000,⟨1107300000,1156000000⟩,⟨-701280000,-617800000⟩,⟨164286900,190122000⟩,⟨28098900,50115000⟩,⟨171093600,194118000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I028Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound28 : ∀ k : Fin 32, mass k 28 ≤ table.lower 28 (projectionRange grid 28 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I029Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,28⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row29 : GoodRow grid table 37 6 29 :=
  checked_row grid table 37 6 29 ⟨1310720000,⟨1052720000,1107420000⟩,⟨-780840000,-701160000⟩,⟨160866000,187434000⟩,⟨32378400,54768000⟩,⟨169935300,193293000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I029Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound29 : ∀ k : Fin 32, mass k 29 ≤ table.lower 29 (projectionRange grid 29 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I030Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row30 : GoodRow grid table 37 6 30 :=
  checked_row grid table 37 6 30 ⟨1310720000,⟨992420000,1052840000⟩,⟨-856180000,-780720000⟩,⟨157056300,184296000⟩,⟨36639000,59385000⟩,⟨168674400,192354000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I030Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound30 : ∀ k : Fin 32, mass k 30 ≤ table.lower 30 (projectionRange grid 30 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I031Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,26⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,32⟩,true,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row31 : GoodRow grid table 37 6 31 :=
  checked_row grid table 37 6 31 ⟨1310720000,⟨926740000,992540000⟩,⟨-926860000,-856060000⟩,⟨152868600,180714000⟩,⟨40875300,63966000⟩,⟨167313600,191295000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I031Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound31 : ∀ k : Fin 32, mass k 31 ≤ table.lower 31 (projectionRange grid 31 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I032Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,27⟩,true,0⟩,⟨⟨27,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row32 : GoodRow grid table 37 6 32 :=
  checked_row grid table 37 6 32 ⟨1310720000,⟨856060000,926860000⟩,⟨-992540000,-926740000⟩,⟨148311000,176694000⟩,⟨45087300,68508000⟩,⟨165850200,190122000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I032Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound32 : ∀ k : Fin 32, mass k 32 ≤ table.lower 32 (projectionRange grid 32 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I033Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,27⟩,true,0⟩,⟨⟨27,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row33 : GoodRow grid table 37 6 33 :=
  checked_row grid table 37 6 33 ⟨1310720000,⟨780720000,856180000⟩,⟨-1052840000,-992420000⟩,⟨143399700,172251000⟩,⟨49275000,73011000⟩,⟨164286900,188835000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I033Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound33 : ∀ k : Fin 32, mass k 33 ≤ table.lower 33 (projectionRange grid 33 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I034Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,26⟩,true,0⟩,⟨⟨26,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,27⟩,false,0⟩,⟨⟨27,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row34 : GoodRow grid table 37 6 34 :=
  checked_row grid table 37 6 34 ⟨1310720000,⟨701160000,780840000⟩,⟨-1107420000,-1052720000⟩,⟨138140100,167391000⟩,⟨53430300,77469000⟩,⟨162626400,187434000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I034Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound34 : ∀ k : Fin 32, mass k 34 ≤ table.lower 34 (projectionRange grid 34 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I035Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row35 : GoodRow grid table 37 6 35 :=
  checked_row grid table 37 6 35 ⟨1310720000,⟨617800000,701280000⟩,⟨-1156000000,-1107300000⟩,⟨132548400,162129000⟩,⟨57553200,81882000⟩,⟨160866000,185922000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I035Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound35 : ∀ k : Fin 32, mass k 35 ≤ table.lower 35 (projectionRange grid 35 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I036Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨25,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨24,32⟩,false,0⟩,⟨⟨32,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row36 : GoodRow grid table 37 6 36 :=
  checked_row grid table 37 6 36 ⟨1310720000,⟨531080000,617920000⟩,⟨-1198320000,-1155880000⟩,⟨126638100,156474000⟩,⟨61641000,86244000⟩,⟨159008400,184296000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I036Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound36 : ∀ k : Fin 32, mass k 36 ≤ table.lower 36 (projectionRange grid 36 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I037Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨26,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨25,31⟩,false,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨23,31⟩,false,0⟩,⟨⟨31,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨22,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨20,32⟩,false,0⟩,⟨⟨32,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row37 : GoodRow grid table 37 6 37 :=
  checked_row grid table 37 6 37 ⟨1310720000,⟨441500000,531200000⟩,⟨-1234160000,-1198200000⟩,⟨120420000,150447000⟩,⟨65693700,90552000⟩,⟨157056300,182559000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I037Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound37 : ∀ k : Fin 32, mass k 37 ≤ table.lower 37 (projectionRange grid 37 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I038Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨26,35⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨24,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩,⟨⟨33,37⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨23,31⟩,false,0⟩,⟨⟨31,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨20,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨20,32⟩,false,0⟩,⟨⟨32,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨19,32⟩,false,0⟩,⟨⟨32,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨18,32⟩,false,0⟩,⟨⟨32,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨18,32⟩,false,0⟩,⟨⟨32,39⟩,false,0⟩,⟨⟨39,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row38 : GoodRow grid table 37 6 38 :=
  checked_row grid table 37 6 38 ⟨1310720000,⟨349520000,441620000⟩,⟨-1263300000,-1234040000⟩,⟨113915700,144054000⟩,⟨69705900,94809000⟩,⟨155009700,180714000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I038Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound38 : ∀ k : Fin 32, mass k 38 ≤ table.lower 38 (projectionRange grid 38 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I039Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩,⟨⟨29,30⟩,false,3276800⟩,⟨⟨30,31⟩,false,3276800⟩,⟨⟨31,32⟩,false,3276800⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨24,36⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨22,30⟩,false,0⟩,⟨⟨30,34⟩,false,0⟩,⟨⟨34,38⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨21,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨20,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨19,31⟩,false,0⟩,⟨⟨31,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨18,31⟩,false,0⟩,⟨⟨31,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨17,31⟩,false,0⟩,⟨⟨31,38⟩,false,0⟩,⟨⟨38,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨17,32⟩,false,0⟩,⟨⟨32,39⟩,false,0⟩,⟨⟨39,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨16,32⟩,false,0⟩,⟨⟨32,40⟩,false,0⟩,⟨⟨40,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨16,32⟩,false,0⟩,⟨⟨32,40⟩,false,0⟩,⟨⟨40,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨16,32⟩,false,0⟩,⟨⟨32,40⟩,false,0⟩,⟨⟨40,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,32⟩,false,0⟩,⟨⟨32,41⟩,false,0⟩,⟨⟨41,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row39 : GoodRow grid table 37 6 39 :=
  checked_row grid table 37 6 39 ⟨1310720000,⟨255640000,349640000⟩,⟨-1285580000,-1263180000⟩,⟨107133300,137313000⟩,⟨73677600,99006000⟩,⟨152868600,178758000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I039Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound39 : ∀ k : Fin 32, mass k 39 ≤ table.lower 39 (projectionRange grid 39 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I040Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,7⟩,true,0⟩,⟨⟨25,27⟩,false,3276800⟩,⟨⟨27,29⟩,false,3276800⟩,⟨⟨29,34⟩,false,3276800⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨21,37⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨20,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,39⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨19,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨18,30⟩,false,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨17,30⟩,false,0⟩,⟨⟨30,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨16,30⟩,false,0⟩,⟨⟨30,37⟩,false,0⟩,⟨⟨37,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨16,31⟩,false,0⟩,⟨⟨31,38⟩,false,0⟩,⟨⟨38,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨15,31⟩,false,0⟩,⟨⟨31,39⟩,false,0⟩,⟨⟨39,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨15,31⟩,false,0⟩,⟨⟨31,39⟩,false,0⟩,⟨⟨39,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨15,32⟩,false,0⟩,⟨⟨32,40⟩,false,0⟩,⟨⟨40,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨14,23⟩,false,0⟩,⟨⟨23,32⟩,false,0⟩,⟨⟨32,41⟩,false,0⟩,⟨⟨41,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨14,32⟩,false,0⟩,⟨⟨32,41⟩,false,0⟩,⟨⟨41,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row40 : GoodRow grid table 37 6 40 :=
  checked_row grid table 37 6 40 ⟨1310720000,⟨160380000,255760000⟩,⟨-1300920000,-1285460000⟩,⟨100094400,130245000⟩,⟨77603400,103146000⟩,⟨150635700,176694000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I040Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound40 : ∀ k : Fin 32, mass k 40 ≤ table.lower 40 (projectionRange grid 40 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I041Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨22,23⟩,false,3276800⟩,⟨⟨23,25⟩,false,3276800⟩,⟨⟨25,29⟩,false,3276800⟩,⟨⟨29,36⟩,false,3276800⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨19,38⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩,⟨⟨29,30⟩,false,6553600⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨18,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨16,29⟩,false,0⟩,⟨⟨29,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨15,29⟩,false,0⟩,⟨⟨29,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨15,29⟩,false,0⟩,⟨⟨29,36⟩,false,0⟩,⟨⟨36,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨14,29⟩,false,0⟩,⟨⟨29,37⟩,false,0⟩,⟨⟨37,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨14,30⟩,false,0⟩,⟨⟨30,38⟩,false,0⟩,⟨⟨38,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨13,30⟩,false,0⟩,⟨⟨30,39⟩,false,0⟩,⟨⟨39,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨13,31⟩,false,0⟩,⟨⟨31,40⟩,false,0⟩,⟨⟨40,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨13,31⟩,false,0⟩,⟨⟨31,40⟩,false,0⟩,⟨⟨40,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨12,16⟩,false,0⟩,⟨⟨16,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,40⟩,false,0⟩,⟨⟨40,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨12,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,41⟩,false,0⟩,⟨⟨41,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row41 : GoodRow grid table 37 6 41 :=
  checked_row grid table 37 6 41 ⟨1310720000,⟨64240000,160500000⟩,⟨-1309200000,-1300800000⟩,⟨92815200,122859000⟩,⟨81480600,107223000⟩,⟨148311000,174525000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I041Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound41 : ∀ k : Fin 32, mass k 41 ≤ table.lower 41 (projectionRange grid 41 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I042Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨20,22⟩,false,3276800⟩,⟨⟨22,24⟩,false,3276800⟩,⟨⟨24,28⟩,false,3276800⟩,⟨⟨28,37⟩,false,3276800⟩],[⟨⟨17,39⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨24,25⟩,false,6553600⟩,⟨⟨25,26⟩,false,6553600⟩,⟨⟨26,27⟩,false,6553600⟩,⟨⟨27,29⟩,false,6553600⟩,⟨⟨29,31⟩,false,6553600⟩,⟨⟨31,32⟩,false,6553600⟩,⟨⟨32,34⟩,false,6553600⟩],[⟨⟨15,28⟩,false,0⟩,⟨⟨28,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨14,28⟩,false,0⟩,⟨⟨28,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,42⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨13,28⟩,false,0⟩,⟨⟨28,36⟩,false,0⟩,⟨⟨36,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨12,28⟩,false,0⟩,⟨⟨28,36⟩,false,0⟩,⟨⟨36,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨12,29⟩,false,0⟩,⟨⟨29,37⟩,false,0⟩,⟨⟨37,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨11,29⟩,false,0⟩,⟨⟨29,38⟩,false,0⟩,⟨⟨38,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨11,29⟩,false,0⟩,⟨⟨29,38⟩,false,0⟩,⟨⟨38,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,39⟩,false,0⟩,⟨⟨39,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨10,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,40⟩,false,0⟩,⟨⟨40,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨10,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,40⟩,false,0⟩,⟨⟨40,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨10,20⟩,false,0⟩,⟨⟨20,31⟩,false,0⟩,⟨⟨31,41⟩,false,0⟩,⟨⟨41,46⟩,false,0⟩,⟨⟨46,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩,⟨⟨51,52⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row42 : GoodRow grid table 37 6 42 :=
  checked_row grid table 37 6 42 ⟨1310720000,⟨-32220000,64360000⟩,⟨-1310720000,-1309080000⟩,⟨85311900,115179000⟩,⟨85311900,111234000⟩,⟨145899900,172251000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I042Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound42 : ∀ k : Fin 32, mass k 42 ≤ table.lower 42 (projectionRange grid 42 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I043Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨18,20⟩,false,3276800⟩,⟨⟨20,22⟩,false,3276800⟩,⟨⟨22,27⟩,false,3276800⟩,⟨⟨27,37⟩,false,3276800⟩],[⟨⟨15,40⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨22,23⟩,false,6553600⟩,⟨⟨23,25⟩,false,6553600⟩,⟨⟨25,28⟩,false,6553600⟩,⟨⟨28,31⟩,false,6553600⟩,⟨⟨31,35⟩,false,6553600⟩],[⟨⟨13,27⟩,false,0⟩,⟨⟨27,34⟩,false,0⟩,⟨⟨34,41⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨12,27⟩,false,0⟩,⟨⟨27,35⟩,false,0⟩,⟨⟨35,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨11,27⟩,false,0⟩,⟨⟨27,35⟩,false,0⟩,⟨⟨35,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨10,27⟩,false,0⟩,⟨⟨27,36⟩,false,0⟩,⟨⟨36,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨9,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,36⟩,false,0⟩,⟨⟨36,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨9,28⟩,false,0⟩,⟨⟨28,37⟩,false,0⟩,⟨⟨37,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨8,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,28⟩,false,0⟩,⟨⟨28,38⟩,false,0⟩,⟨⟨38,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨8,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,28⟩,false,0⟩,⟨⟨28,38⟩,false,0⟩,⟨⟨38,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨7,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,17⟩,false,0⟩,⟨⟨17,28⟩,false,0⟩,⟨⟨28,39⟩,false,0⟩,⟨⟨39,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨7,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,29⟩,false,0⟩,⟨⟨29,40⟩,false,0⟩,⟨⟨40,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨7,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,29⟩,false,0⟩,⟨⟨29,40⟩,false,0⟩,⟨⟨40,46⟩,false,0⟩,⟨⟨46,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩,⟨⟨51,52⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row43 : GoodRow grid table 37 6 43 :=
  checked_row grid table 37 6 43 ⟨1310720000,⟨-128520000,-32100000⟩,⟨-1310380000,-1304340000⟩,⟨77603400,107223000⟩,⟨89089200,115179000⟩,⟨143399700,169872000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I043Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound43 : ∀ k : Fin 32, mass k 43 ≤ table.lower 43 (projectionRange grid 43 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I044Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨16,17⟩,false,3276800⟩,⟨⟨17,18⟩,false,3276800⟩,⟨⟨18,21⟩,false,3276800⟩,⟨⟨21,27⟩,false,3276800⟩,⟨⟨27,38⟩,false,3276800⟩],[⟨⟨13,40⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨20,21⟩,false,6553600⟩,⟨⟨21,22⟩,false,6553600⟩,⟨⟨22,24⟩,false,6553600⟩,⟨⟨24,28⟩,false,6553600⟩,⟨⟨28,32⟩,false,6553600⟩,⟨⟨32,36⟩,false,6553600⟩],[⟨⟨11,26⟩,false,0⟩,⟨⟨26,34⟩,false,0⟩,⟨⟨34,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨26,27⟩,false,9830400⟩,⟨⟨27,28⟩,false,9830400⟩,⟨⟨28,29⟩,false,9830400⟩,⟨⟨29,30⟩,false,9830400⟩,⟨⟨30,31⟩,false,9830400⟩],[⟨⟨10,26⟩,false,0⟩,⟨⟨26,34⟩,false,0⟩,⟨⟨34,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨9,26⟩,false,0⟩,⟨⟨26,35⟩,false,0⟩,⟨⟨35,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,16⟩,false,0⟩,⟨⟨16,26⟩,false,0⟩,⟨⟨26,35⟩,false,0⟩,⟨⟨35,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨7,26⟩,false,0⟩,⟨⟨26,36⟩,false,0⟩,⟨⟨36,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨6,16⟩,false,0⟩,⟨⟨16,27⟩,false,0⟩,⟨⟨27,37⟩,false,0⟩,⟨⟨37,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨5,10⟩,false,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,26⟩,false,0⟩,⟨⟨26,37⟩,false,0⟩,⟨⟨37,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨4,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,15⟩,false,0⟩,⟨⟨15,26⟩,false,0⟩,⟨⟨26,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,49⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,14⟩,false,0⟩,⟨⟨14,26⟩,false,0⟩,⟨⟨26,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨3,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,15⟩,false,0⟩,⟨⟨15,27⟩,false,0⟩,⟨⟨27,39⟩,false,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,14⟩,false,0⟩,⟨⟨14,27⟩,false,0⟩,⟨⟨27,39⟩,false,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩,⟨⟨51,52⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row44 : GoodRow grid table 37 6 44 :=
  checked_row grid table 37 6 44 ⟨1310720000,⟨-224140000,-128400000⟩,⟨-1304460000,-1291360000⟩,⟨69705900,99006000⟩,⟨92815200,119055000⟩,⟨140810400,167391000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I044Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound44 : ∀ k : Fin 32, mass k 44 ≤ table.lower 44 (projectionRange grid 44 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I045Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨14,15⟩,false,3276800⟩,⟨⟨15,17⟩,false,3276800⟩,⟨⟨17,20⟩,false,3276800⟩,⟨⟨20,26⟩,false,3276800⟩,⟨⟨26,39⟩,false,3276800⟩],[⟨⟨11,41⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨18,19⟩,false,6553600⟩,⟨⟨19,20⟩,false,6553600⟩,⟨⟨20,22⟩,false,6553600⟩,⟨⟨22,24⟩,false,6553600⟩,⟨⟨24,27⟩,false,6553600⟩,⟨⟨27,31⟩,false,6553600⟩,⟨⟨31,36⟩,false,6553600⟩],[⟨⟨9,25⟩,false,0⟩,⟨⟨25,33⟩,false,0⟩,⟨⟨33,37⟩,false,0⟩,⟨⟨37,42⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨23,24⟩,false,9830400⟩,⟨⟨24,25⟩,false,9830400⟩,⟨⟨25,26⟩,false,9830400⟩,⟨⟨26,28⟩,false,9830400⟩,⟨⟨28,30⟩,false,9830400⟩,⟨⟨30,31⟩,false,9830400⟩,⟨⟨31,32⟩,false,9830400⟩,⟨⟨32,33⟩,false,9830400⟩],[⟨⟨8,25⟩,false,0⟩,⟨⟨25,34⟩,false,0⟩,⟨⟨34,38⟩,false,0⟩,⟨⟨38,43⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨6,25⟩,false,0⟩,⟨⟨25,35⟩,false,0⟩,⟨⟨35,40⟩,false,0⟩,⟨⟨40,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨5,25⟩,false,0⟩,⟨⟨25,35⟩,false,0⟩,⟨⟨35,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨3,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,14⟩,false,0⟩,⟨⟨14,25⟩,false,0⟩,⟨⟨25,36⟩,false,0⟩,⟨⟨36,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨2,4⟩,false,0⟩,⟨⟨4,7⟩,false,0⟩,⟨⟨7,13⟩,false,0⟩,⟨⟨13,25⟩,false,0⟩,⟨⟨25,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨1,4⟩,false,0⟩,⟨⟨4,7⟩,false,0⟩,⟨⟨7,13⟩,false,0⟩,⟨⟨13,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨1,13⟩,false,0⟩,⟨⟨13,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,25⟩,false,0⟩,⟨⟨25,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,26⟩,false,0⟩,⟨⟨26,39⟩,false,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩,⟨⟨51,52⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row45 : GoodRow grid table 37 6 45 :=
  checked_row grid table 37 6 45 ⟨1310720000,⟨-318520000,-224020000⟩,⟨-1291480000,-1271360000⟩,⟨61641000,90552000⟩,⟨96484500,122859000⟩,⟨138140100,164808000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I045Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound45 : ∀ k : Fin 32, mass k 45 ≤ table.lower 45 (projectionRange grid 45 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I046Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨13,14⟩,false,3276800⟩,⟨⟨14,16⟩,false,3276800⟩,⟨⟨16,19⟩,false,3276800⟩,⟨⟨19,26⟩,false,3276800⟩,⟨⟨26,39⟩,false,3276800⟩],[⟨⟨9,41⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨17,18⟩,false,6553600⟩,⟨⟨18,19⟩,false,6553600⟩,⟨⟨19,22⟩,false,6553600⟩,⟨⟨22,27⟩,false,6553600⟩,⟨⟨27,32⟩,false,6553600⟩,⟨⟨32,37⟩,false,6553600⟩],[⟨⟨7,24⟩,false,0⟩,⟨⟨24,33⟩,false,0⟩,⟨⟨33,42⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨21,22⟩,false,9830400⟩,⟨⟨22,23⟩,false,9830400⟩,⟨⟨23,24⟩,false,9830400⟩,⟨⟨24,25⟩,false,9830400⟩,⟨⟨25,27⟩,false,9830400⟩,⟨⟨27,30⟩,false,9830400⟩,⟨⟨30,32⟩,false,9830400⟩,⟨⟨32,34⟩,false,9830400⟩],[⟨⟨5,24⟩,false,0⟩,⟨⟨24,34⟩,false,0⟩,⟨⟨34,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨4,24⟩,false,0⟩,⟨⟨24,34⟩,false,0⟩,⟨⟨34,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨2,24⟩,false,0⟩,⟨⟨24,35⟩,false,0⟩,⟨⟨35,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨1,24⟩,false,0⟩,⟨⟨24,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,26⟩,false,0⟩,⟨⟨26,39⟩,false,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩,⟨⟨50,52⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row46 : GoodRow grid table 37 6 46 :=
  checked_row grid table 37 6 46 ⟨1310720000,⟨-411200000,-318400000⟩,⟨-1271480000,-1244500000⟩,⟨53430300,81882000⟩,⟨100094400,126591000⟩,⟨135386100,162129000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I046Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound46 : ∀ k : Fin 32, mass k 46 ≤ table.lower 46 (projectionRange grid 46 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I047Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨11,12⟩,false,3276800⟩,⟨⟨12,14⟩,false,3276800⟩,⟨⟨14,18⟩,false,3276800⟩,⟨⟨18,25⟩,false,3276800⟩,⟨⟨25,39⟩,false,3276800⟩],[⟨⟨7,41⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨15,16⟩,false,6553600⟩,⟨⟨16,17⟩,false,6553600⟩,⟨⟨17,20⟩,false,6553600⟩,⟨⟨20,23⟩,false,6553600⟩,⟨⟨23,26⟩,false,6553600⟩,⟨⟨26,31⟩,false,6553600⟩,⟨⟨31,37⟩,false,6553600⟩],[⟨⟨5,23⟩,false,0⟩,⟨⟨23,32⟩,false,0⟩,⟨⟨32,42⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨20,21⟩,false,9830400⟩,⟨⟨21,22⟩,false,9830400⟩,⟨⟨22,23⟩,false,9830400⟩,⟨⟨23,25⟩,false,9830400⟩,⟨⟨25,27⟩,false,9830400⟩,⟨⟨27,29⟩,false,9830400⟩,⟨⟨29,31⟩,false,9830400⟩,⟨⟨31,33⟩,false,9830400⟩,⟨⟨33,35⟩,false,9830400⟩],[⟨⟨4,24⟩,false,0⟩,⟨⟨24,34⟩,false,0⟩,⟨⟨34,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨2,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,26⟩,false,0⟩,⟨⟨26,39⟩,false,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩,⟨⟨50,52⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row47 : GoodRow grid table 37 6 47 :=
  checked_row grid table 37 6 47 ⟨1310720000,⟨-501640000,-411080000⟩,⟨-1244620000,-1210880000⟩,⟨45087300,73011000⟩,⟨103644900,130245000⟩,⟨132548400,159351000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I047Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound47 : ∀ k : Fin 32, mass k 47 ≤ table.lower 47 (projectionRange grid 47 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I048Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨10,11⟩,false,3276800⟩,⟨⟨11,13⟩,false,3276800⟩,⟨⟨13,17⟩,false,3276800⟩,⟨⟨17,25⟩,false,3276800⟩,⟨⟨25,40⟩,false,3276800⟩],[⟨⟨6,41⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨14,15⟩,false,6553600⟩,⟨⟨15,17⟩,false,6553600⟩,⟨⟨17,20⟩,false,6553600⟩,⟨⟨20,26⟩,false,6553600⟩,⟨⟨26,32⟩,false,6553600⟩,⟨⟨32,38⟩,false,6553600⟩],[⟨⟨4,23⟩,false,0⟩,⟨⟨23,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,43⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨18,19⟩,false,9830400⟩,⟨⟨19,20⟩,false,9830400⟩,⟨⟨20,22⟩,false,9830400⟩,⟨⟨22,24⟩,false,9830400⟩,⟨⟨24,26⟩,false,9830400⟩,⟨⟨26,30⟩,false,9830400⟩,⟨⟨30,32⟩,false,9830400⟩,⟨⟨32,35⟩,false,9830400⟩],[⟨⟨2,23⟩,false,0⟩,⟨⟨23,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨26,27⟩,false,13107200⟩,⟨⟨27,28⟩,false,13107200⟩,⟨⟨28,29⟩,false,13107200⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,26⟩,false,0⟩,⟨⟨26,39⟩,false,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩,⟨⟨50,52⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row48 : GoodRow grid table 37 6 48 :=
  checked_row grid table 37 6 48 ⟨1310720000,⟨-589360000,-501520000⟩,⟨-1211000000,-1170700000⟩,⟨36639000,63966000⟩,⟨107133300,133818000⟩,⟨129632400,156474000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I048Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound48 : ∀ k : Fin 32, mass k 48 ≤ table.lower 48 (projectionRange grid 48 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I049Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨9,10⟩,false,3276800⟩,⟨⟨10,12⟩,false,3276800⟩,⟨⟨12,16⟩,false,3276800⟩,⟨⟨16,24⟩,false,3276800⟩,⟨⟨24,40⟩,false,3276800⟩],[⟨⟨5,41⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨13,14⟩,false,6553600⟩,⟨⟨14,16⟩,false,6553600⟩,⟨⟨16,19⟩,false,6553600⟩,⟨⟨19,25⟩,false,6553600⟩,⟨⟨25,31⟩,false,6553600⟩,⟨⟨31,38⟩,false,6553600⟩],[⟨⟨3,23⟩,false,0⟩,⟨⟨23,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨17,18⟩,false,9830400⟩,⟨⟨18,19⟩,false,9830400⟩,⟨⟨19,21⟩,false,9830400⟩,⟨⟨21,23⟩,false,9830400⟩,⟨⟨23,26⟩,false,9830400⟩,⟨⟨26,30⟩,false,9830400⟩,⟨⟨30,35⟩,false,9830400⟩],[⟨⟨1,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨24,25⟩,false,13107200⟩,⟨⟨25,26⟩,false,13107200⟩,⟨⟨26,27⟩,false,13107200⟩,⟨⟨27,28⟩,false,13107200⟩,⟨⟨28,29⟩,false,13107200⟩,⟨⟨29,30⟩,false,13107200⟩,⟨⟨30,31⟩,false,13107200⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,26⟩,false,0⟩,⟨⟨26,39⟩,false,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩,⟨⟨51,52⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row49 : GoodRow grid table 37 6 49 :=
  checked_row grid table 37 6 49 ⟨1310720000,⟨-673900000,-589240000⟩,⟨-1170820000,-1124180000⟩,⟨28098900,54768000⟩,⟨110556900,137313000⟩,⟨126638100,153507000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I049Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound49 : ∀ k : Fin 32, mass k 49 ≤ table.lower 49 (projectionRange grid 49 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I050Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨8,9⟩,false,3276800⟩,⟨⟨9,10⟩,false,3276800⟩,⟨⟨10,12⟩,false,3276800⟩,⟨⟨12,16⟩,false,3276800⟩,⟨⟨16,24⟩,false,3276800⟩,⟨⟨24,40⟩,false,3276800⟩],[⟨⟨4,42⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨12,13⟩,false,6553600⟩,⟨⟨13,15⟩,false,6553600⟩,⟨⟨15,18⟩,false,6553600⟩,⟨⟨18,21⟩,false,6553600⟩,⟨⟨21,25⟩,false,6553600⟩,⟨⟨25,31⟩,false,6553600⟩,⟨⟨31,38⟩,false,6553600⟩],[⟨⟨1,22⟩,false,0⟩,⟨⟨22,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨17,18⟩,false,9830400⟩,⟨⟨18,19⟩,false,9830400⟩,⟨⟨19,21⟩,false,9830400⟩,⟨⟨21,23⟩,false,9830400⟩,⟨⟨23,26⟩,false,9830400⟩,⟨⟨26,31⟩,false,9830400⟩,⟨⟨31,36⟩,false,9830400⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩,⟨⟨22,23⟩,false,13107200⟩,⟨⟨23,24⟩,false,13107200⟩,⟨⟨24,25⟩,false,13107200⟩,⟨⟨25,26⟩,false,13107200⟩,⟨⟨26,27⟩,false,13107200⟩,⟨⟨27,29⟩,false,13107200⟩,⟨⟨29,30⟩,false,13107200⟩,⟨⟨30,31⟩,false,13107200⟩,⟨⟨31,32⟩,false,13107200⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,26⟩,false,0⟩,⟨⟨26,39⟩,false,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩,⟨⟨51,52⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row50 : GoodRow grid table 37 6 50 :=
  checked_row grid table 37 6 50 ⟨1310720000,⟨-754780000,-673780000⟩,⟨-1124300000,-1071560000⟩,⟨19494000,45435000⟩,⟨113915700,140727000⟩,⟨123565500,150447000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I050Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound50 : ∀ k : Fin 32, mass k 50 ≤ table.lower 50 (projectionRange grid 50 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I051Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,15⟩,false,3276800⟩,⟨⟨15,23⟩,false,3276800⟩,⟨⟨23,40⟩,false,3276800⟩],[⟨⟨3,42⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨12,13⟩,false,6553600⟩,⟨⟨13,15⟩,false,6553600⟩,⟨⟨15,18⟩,false,6553600⟩,⟨⟨18,21⟩,false,6553600⟩,⟨⟨21,25⟩,false,6553600⟩,⟨⟨25,31⟩,false,6553600⟩,⟨⟨31,38⟩,false,6553600⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩,⟨⟨16,17⟩,false,9830400⟩,⟨⟨17,18⟩,false,9830400⟩,⟨⟨18,19⟩,false,9830400⟩,⟨⟨19,21⟩,false,9830400⟩,⟨⟨21,23⟩,false,9830400⟩,⟨⟨23,26⟩,false,9830400⟩,⟨⟨26,31⟩,false,9830400⟩,⟨⟨31,36⟩,false,9830400⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩,⟨⟨21,22⟩,false,13107200⟩,⟨⟨22,23⟩,false,13107200⟩,⟨⟨23,24⟩,false,13107200⟩,⟨⟨24,25⟩,false,13107200⟩,⟨⟨25,27⟩,false,13107200⟩,⟨⟨27,28⟩,false,13107200⟩,⟨⟨28,30⟩,false,13107200⟩,⟨⟨30,31⟩,false,13107200⟩,⟨⟨31,32⟩,false,13107200⟩,⟨⟨32,33⟩,false,13107200⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩,⟨⟨50,51⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row51 : GoodRow grid table 37 6 51 :=
  checked_row grid table 37 6 51 ⟨1310720000,⟨-831560000,-754660000⟩,⟨-1071680000,-1013140000⟩,⟨10840500,35994000⟩,⟨117204300,144054000⟩,⟨120420000,147294000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I051Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound51 : ∀ k : Fin 32, mass k 51 ≤ table.lower 51 (projectionRange grid 51 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I052Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩,⟨⟨9,13⟩,false,3276800⟩,⟨⟨13,22⟩,false,3276800⟩,⟨⟨22,40⟩,false,3276800⟩],[⟨⟨2,42⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,false,6553600⟩,⟨⟨20,24⟩,false,6553600⟩,⟨⟨24,31⟩,false,6553600⟩,⟨⟨31,38⟩,false,6553600⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩,⟨⟨16,17⟩,false,9830400⟩,⟨⟨17,18⟩,false,9830400⟩,⟨⟨18,19⟩,false,9830400⟩,⟨⟨19,21⟩,false,9830400⟩,⟨⟨21,23⟩,false,9830400⟩,⟨⟨23,26⟩,false,9830400⟩,⟨⟨26,31⟩,false,9830400⟩,⟨⟨31,36⟩,false,9830400⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩,⟨⟨21,22⟩,false,13107200⟩,⟨⟨22,23⟩,false,13107200⟩,⟨⟨23,24⟩,false,13107200⟩,⟨⟨24,25⟩,false,13107200⟩,⟨⟨25,27⟩,false,13107200⟩,⟨⟨27,28⟩,false,13107200⟩,⟨⟨28,30⟩,false,13107200⟩,⟨⟨30,31⟩,false,13107200⟩,⟨⟨31,32⟩,false,13107200⟩,⟨⟨32,33⟩,false,13107200⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row52 : GoodRow grid table 37 6 52 :=
  checked_row grid table 37 6 52 ⟨1310720000,⟨-903840000,-831440000⟩,⟨-1013260000,-949220000⟩,⟨2162700,26466000⟩,⟨120420000,147294000⟩,⟨117204300,144054000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I052Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound52 : ∀ k : Fin 32, mass k 52 ≤ table.lower 52 (projectionRange grid 52 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I053Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩,⟨⟨10,13⟩,true,0⟩,⟨⟨13,22⟩,false,3276800⟩,⟨⟨22,40⟩,false,3276800⟩],[⟨⟨1,41⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,19⟩,false,6553600⟩,⟨⟨19,23⟩,false,6553600⟩,⟨⟨23,30⟩,false,6553600⟩,⟨⟨30,38⟩,false,6553600⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,false,9830400⟩,⟨⟨21,24⟩,false,9830400⟩,⟨⟨24,30⟩,false,9830400⟩,⟨⟨30,36⟩,false,9830400⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩,⟨⟨20,21⟩,false,13107200⟩,⟨⟨21,22⟩,false,13107200⟩,⟨⟨22,23⟩,false,13107200⟩,⟨⟨23,24⟩,false,13107200⟩,⟨⟨24,26⟩,false,13107200⟩,⟨⟨26,27⟩,false,13107200⟩,⟨⟨27,29⟩,false,13107200⟩,⟨⟨29,31⟩,false,13107200⟩,⟨⟨31,33⟩,false,13107200⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,45⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,49⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩,⟨⟨49,51⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row53 : GoodRow grid table 37 6 53 :=
  checked_row grid table 37 6 53 ⟨1310720000,⟨-971220000,-903720000⟩,⟨-949340000,-880160000⟩,⟨-7245000,16875000⟩,⟨123565500,150447000⟩,⟨113915700,140727000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I053Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound53 : ∀ k : Fin 32, mass k 53 ≤ table.lower 53 (projectionRange grid 53 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I054Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩,⟨⟨8,13⟩,true,0⟩,⟨⟨13,22⟩,false,3276800⟩,⟨⟨22,40⟩,false,3276800⟩],[⟨⟨1,41⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,18⟩,true,0⟩,⟨⟨18,22⟩,false,6553600⟩,⟨⟨22,30⟩,false,6553600⟩,⟨⟨30,38⟩,false,6553600⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,42⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩,⟨⟨20,23⟩,false,9830400⟩,⟨⟨23,26⟩,false,9830400⟩,⟨⟨26,29⟩,false,9830400⟩,⟨⟨29,36⟩,false,9830400⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,false,13107200⟩,⟨⟨23,25⟩,false,13107200⟩,⟨⟨25,27⟩,false,13107200⟩,⟨⟨27,29⟩,false,13107200⟩,⟨⟨29,31⟩,false,13107200⟩,⟨⟨31,33⟩,false,13107200⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩,⟨⟨49,50⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,50⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row54 : GoodRow grid table 37 6 54 :=
  checked_row grid table 37 6 54 ⟨1310720000,⟨-1033360000,-971100000⟩,⟨-880280000,-806320000⟩,⟨-16875000,7245000⟩,⟨126638100,153507000⟩,⟨110556900,137313000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I054Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound54 : ∀ k : Fin 32, mass k 54 ≤ table.lower 54 (projectionRange grid 54 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I055Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,2⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩,⟨⟨16,21⟩,true,0⟩,⟨⟨21,39⟩,false,3276800⟩],[⟨⟨0,41⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩,⟨⟨14,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,30⟩,false,6553600⟩,⟨⟨30,38⟩,false,6553600⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,26⟩,false,9830400⟩,⟨⟨26,29⟩,false,9830400⟩,⟨⟨29,36⟩,false,9830400⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,26⟩,false,13107200⟩,⟨⟨26,28⟩,false,13107200⟩,⟨⟨28,30⟩,false,13107200⟩,⟨⟨30,31⟩,false,13107200⟩,⟨⟨31,32⟩,false,13107200⟩,⟨⟨32,33⟩,false,13107200⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,24⟩,false,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩,⟨⟨46,48⟩,false,0⟩,⟨⟨48,50⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row55 : GoodRow grid table 37 6 55 :=
  checked_row grid table 37 6 55 ⟨1310720000,⟨-1089880000,-1033240000⟩,⟨-806440000,-728120000⟩,⟨-26466000,-2162700⟩,⟨129632400,156474000⟩,⟨107133300,133818000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I055Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound55 : ∀ k : Fin 32, mass k 55 ≤ table.lower 55 (projectionRange grid 55 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I056Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩,⟨⟨19,39⟩,false,3276800⟩],[⟨⟨0,40⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,27⟩,false,6553600⟩,⟨⟨27,37⟩,false,6553600⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,41⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,25⟩,true,0⟩,⟨⟨25,28⟩,false,9830400⟩,⟨⟨28,31⟩,false,9830400⟩,⟨⟨31,35⟩,false,9830400⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,42⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,27⟩,false,13107200⟩,⟨⟨27,29⟩,false,13107200⟩,⟨⟨29,30⟩,false,13107200⟩,⟨⟨30,31⟩,false,13107200⟩,⟨⟨31,32⟩,false,13107200⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,43⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩,⟨⟨23,34⟩,false,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,46⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,48⟩,false,0⟩,⟨⟨48,49⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,49⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row56 : GoodRow grid table 37 6 56 :=
  checked_row grid table 37 6 56 ⟨1310720000,⟨-1140500000,-1089760000⟩,⟨-728240000,-645980000⟩,⟨-35994000,-10840500⟩,⟨132548400,159351000⟩,⟨103644900,130245000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I056Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound56 : ∀ k : Fin 32, mass k 56 ≤ table.lower 56 (projectionRange grid 56 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I057Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩,⟨⟨19,38⟩,false,3276800⟩],[⟨⟨0,40⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,27⟩,false,6553600⟩,⟨⟨27,37⟩,false,6553600⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,27⟩,true,0⟩,⟨⟨27,30⟩,false,9830400⟩,⟨⟨30,34⟩,false,9830400⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,false,13107200⟩,⟨⟨30,31⟩,false,13107200⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,32⟩,false,0⟩,⟨⟨32,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,22⟩,false,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,false,0⟩,⟨⟨33,38⟩,false,0⟩,⟨⟨38,44⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,false,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,false,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,47⟩,false,0⟩,⟨⟨47,49⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row57 : GoodRow grid table 37 6 57 :=
  checked_row grid table 37 6 57 ⟨1310720000,⟨-1184920000,-1140380000⟩,⟨-646100000,-560340000⟩,⟨-45435000,-19494000⟩,⟨135386100,162129000⟩,⟨100094400,126591000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I057Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound57 : ∀ k : Fin 32, mass k 57 ≤ table.lower 57 (projectionRange grid 57 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I058Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,true,0⟩,⟨⟨19,38⟩,false,3276800⟩],[⟨⟨0,39⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,27⟩,true,0⟩,⟨⟨27,36⟩,false,6553600⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,40⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,false,9830400⟩,⟨⟨29,34⟩,false,9830400⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,41⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,10⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,false,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,false,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,false,0⟩,⟨⟨43,44⟩,false,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,45⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,false,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,45⟩,true,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,44⟩,false,0⟩,⟨⟨44,47⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,false,0⟩,⟨⟨45,48⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row58 : GoodRow grid table 37 6 58 :=
  checked_row grid table 37 6 58 ⟨1310720000,⟨-1222940000,-1184800000⟩,⟨-560460000,-471660000⟩,⟨-54768000,-28098900⟩,⟨138140100,164808000⟩,⟨96484500,122859000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I058Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound58 : ∀ k : Fin 32, mass k 58 ≤ table.lower 58 (projectionRange grid 58 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I059Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩,⟨⟨18,27⟩,false,3276800⟩,⟨⟨27,37⟩,false,3276800⟩],[⟨⟨0,39⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨26,35⟩,false,6553600⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩,⟨⟨16,20⟩,true,0⟩,⟨⟨20,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,false,9830400⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,43⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,45⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,45⟩,true,0⟩,⟨⟨45,47⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,47⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row59 : GoodRow grid table 37 6 59 :=
  checked_row grid table 37 6 59 ⟨1310720000,⟨-1254340000,-1222820000⟩,⟨-471780000,-380420000⟩,⟨-63966000,-36639000⟩,⟨140810400,167391000⟩,⟨92815200,119055000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I059Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound59 : ∀ k : Fin 32, mass k 59 ≤ table.lower 59 (projectionRange grid 59 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I060Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,36⟩,false,3276800⟩],[⟨⟨0,38⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,34⟩,false,6553600⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,39⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩,⟨⟨16,20⟩,true,0⟩,⟨⟨20,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,9830400⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,43⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,45⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,46⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩,⟨⟨44,45⟩,true,0⟩,⟨⟨45,46⟩,false,0⟩,⟨⟨46,47⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row60 : GoodRow grid table 37 6 60 :=
  checked_row grid table 37 6 60 ⟨1310720000,⟨-1278920000,-1254220000⟩,⟨-380540000,-287120000⟩,⟨-73011000,-45087300⟩,⟨143399700,169872000⟩,⟨89089200,115179000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I060Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound60 : ∀ k : Fin 32, mass k 60 ≤ table.lower 60 (projectionRange grid 60 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I061Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,36⟩,false,3276800⟩],[⟨⟨0,37⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,34⟩,false,6553600⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,38⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,39⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,19⟩,true,0⟩,⟨⟨19,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,43⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,44⟩,true,0⟩,⟨⟨44,45⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,46⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row61 : GoodRow grid table 37 6 61 :=
  checked_row grid table 37 6 61 ⟨1310720000,⟨-1296580000,-1278800000⟩,⟨-287240000,-192260000⟩,⟨-81882000,-53430300⟩,⟨145899900,172251000⟩,⟨85311900,111234000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I061Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound61 : ∀ k : Fin 32, mass k 61 ≤ table.lower 61 (projectionRange grid 61 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I062Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,35⟩,false,3276800⟩],[⟨⟨0,36⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,37⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,38⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,19⟩,true,0⟩,⟨⟨19,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,39⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,15⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,44⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,44⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,45⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row62 : GoodRow grid table 37 6 62 :=
  checked_row grid table 37 6 62 ⟨1310720000,⟨-1307220000,-1296460000⟩,⟨-192380000,-96360000⟩,⟨-90552000,-61641000⟩,⟨148311000,174525000⟩,⟨81480600,107223000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I062Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound62 : ∀ k : Fin 32, mass k 62 ≤ table.lower 62 (projectionRange grid 62 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def rA037W006I063Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,19⟩,true,0⟩,⟨⟨19,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,17⟩,true,0⟩,⟨⟨17,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,39⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,43⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,44⟩,false,0⟩]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row63 : GoodRow grid table 37 6 63 :=
  checked_row grid table 37 6 63 ⟨1310720000,⟨-1310720000,-1307100000⟩,⟨-96480000,60000⟩,⟨-99006000,-69705900⟩,⟨150635700,176694000⟩,⟨77603400,103146000⟩,⟨0,0⟩⟩ (by rfl) rA037W006I063Parts (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem bound63 : ∀ k : Fin 32, mass k 63 ≤ table.lower 63 (projectionRange grid 63 (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem blockMass : ∀ k : Fin 32, ((#[3872,3904,3936,3957,3985,4015,4034,4045,4085,4105,4130,4122,4080,3967,3830,3694,3565,3494,3452,3455,3451,3458,3496,3522,3539,3571,3586,3597,3611,3663,3741,3825] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 0 64, mass k i := by decide +kernel

end EHP.Certificates.SexticPhase.Local
open EHP EHP.Certificates EHP.Certificates.SexticPhase EHP.Certificates.SexticPhase.Local EHP.Certificates.SexticBands Polynomial Complex Set Finset
open scoped ENNReal
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro F hF hd hc c3 lo hi φ hφ phase β hβ low k hk
  refine ⟨mass k,blockMass k,?_⟩
  intro i hl hu θ hθ
  have row : GoodRow grid table 37 6 i := by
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
  have ph : SexticCubic.angleCell 256 37 6 φ := by norm_num [SexticCubic.angleCell] at hφ ⊢; exact hφ
  have th : θ ∈ SexticCubic.angleCell 256 i 1 := ⟨hθ.1.le,hθ.2.le⟩
  have lb : β ∈ SexticCubic.angleCell 256 (k.val*8) 8 := by exact hk
  have w := row.witness (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    F hF hd hcent φ β θ phase low hf hg th ph lb
  obtain ⟨c,hm,hr⟩ := witness_counts (by decide) w
  refine ⟨c,?_,?_⟩
  · exact bound.trans hm
  · simpa only [grid,missingSlicePair,angle_count_zero_eq,curveIntersectionCount,normalProjection,Set.mem_setOf_eq,hd,Nat.reduceSub,Nat.cast_ofNat] using hr
