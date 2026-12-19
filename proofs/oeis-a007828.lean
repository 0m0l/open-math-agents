import OMAStatements.S_oeis_a007828

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

namespace OMA.SphereDesign62

open OMA.S_oeis_a007828 (S2 σ)

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem memSphere_iff (v : E) :
    v ∈ Metric.sphere (0 : E) 1 ↔ ‖v‖ = 1 := by
  simp

noncomputable def sphereIso (U : E ≃ₗᵢ[ℝ] E) : S2 ≃ₜ S2 where
  toFun p := ⟨U p.val, (memSphere_iff _).2 (by
    rw [U.norm_map]
    exact (memSphere_iff _).1 p.property)⟩
  invFun p := ⟨U.symm p.val, (memSphere_iff _).2 (by
    rw [U.symm.norm_map]
    exact (memSphere_iff _).1 p.property)⟩
  left_inv p := by apply Subtype.ext; exact U.symm_apply_apply p.val
  right_inv p := by apply Subtype.ext; exact U.apply_symm_apply p.val
  continuous_toFun := (U.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (U.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem sphereIso_val (U : E ≃ₗᵢ[ℝ] E) (p : S2) :
    (sphereIso U p).val = U p.val := rfl

@[simp] theorem sphereIso_symm_val (U : E ≃ₗᵢ[ℝ] E) (p : S2) :
    ((sphereIso U).symm p).val = U.symm p.val := rfl

theorem sphereIso_measurePreserving (U : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereIso U) σ σ := by
  refine ⟨(sphereIso U).continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (sphereIso U).continuous.measurable hs]
  rw [Measure.toSphere_apply' _ ((sphereIso U).continuous.measurable hs),
    Measure.toSphere_apply' _ hs]
  have hcone :
      Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereIso U ⁻¹' s)) =
        U ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext v
    constructor
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨r, hr, U w.val, ⟨sphereIso U w, hw, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, heq⟩
      refine ⟨r, hr, U.symm w.val, ⟨(sphereIso U).symm w, ?_, rfl⟩, ?_⟩
      · change sphereIso U ((sphereIso U).symm w) ∈ s
        rwa [Homeomorph.apply_symm_apply]
      · apply U.injective
        simpa using heq
  rw [hcone, U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding]

noncomputable def sphereAverage (f : S2 → ℝ) : ℝ :=
  (σ univ).toReal⁻¹ * ∫ p, f p ∂σ

theorem sphereAverage_comp (U : E ≃ₗᵢ[ℝ] E) (f : S2 → ℝ) :
    sphereAverage (fun x => f (sphereIso U x)) = sphereAverage f := by
  unfold sphereAverage
  rw [show (∫ p, f (sphereIso U p) ∂σ) = ∫ p, f p ∂σ from
    (sphereIso_measurePreserving U).integral_comp' (f := (sphereIso U).toMeasurableEquiv) f]

theorem sphereMass_pos : 0 < (σ univ).toReal := by
  apply ENNReal.toReal_pos
  · intro hzero
    exact (Measure.toSphere_ne_zero (volume : Measure E)) (Measure.measure_univ_eq_zero.mp hzero)
  · exact measure_ne_top σ univ


theorem sphereAverage_const_mul (r : ℝ) (f : S2 → ℝ) :
    sphereAverage (fun p => r * f p) = r * sphereAverage f := by
  unfold sphereAverage
  rw [integral_const_mul]
  ring

theorem sphereAverage_one : sphereAverage (fun _ => 1) = 1 := by
  unfold sphereAverage
  rw [integral_const, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (ne_of_gt sphereMass_pos)

noncomputable abbrev axis (i : Fin 3) : E := EuclideanSpace.single i 1

theorem axisNorm (i : Fin 3) : ‖axis i‖ = 1 := by
  simp [axis]

theorem axisInner (i : Fin 3) (a : E) : ⟪axis i, a⟫ = a i := by
  simp [axis, EuclideanSpace.inner_single_left]

theorem sphereAverage_directional (i : Fin 3) (a : E) (n : ℕ) (ha : a ≠ 0) :
    sphereAverage (fun p => ⟪a, p.val⟫ ^ n) =
      ‖a‖ ^ n * sphereAverage (fun p => p.val i ^ n) := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let w := ‖a‖⁻¹ • a
  have hw : ‖w‖ = 1 := by
    change ‖‖a‖⁻¹ • a‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ (ne_of_gt hpos)]
  let U := Submodule.reflection (ℝ ∙ (axis i - w))ᗮ
  have hU : U (axis i) = w := Submodule.reflection_sub ((axisNorm i).trans hw.symm)
  have hscale : ‖a‖ • U (axis i) = a := by
    rw [hU]
    change ‖a‖ • (‖a‖⁻¹ • a) = a
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
  have hfun : (fun p : S2 => ⟪a, (sphereIso U p).val⟫ ^ n) =
      (fun p => ‖a‖ ^ n * p.val i ^ n) := by
    funext p
    rw [sphereIso_val]
    calc
      ⟪a, U p.val⟫ ^ n = ⟪‖a‖ • U (axis i), U p.val⟫ ^ n := by rw [hscale]
      _ = ‖a‖ ^ n * p.val i ^ n := by
        rw [real_inner_smul_left, U.inner_map_map, axisInner, mul_pow]
  rw [← sphereAverage_comp U (fun p => ⟪a, p.val⟫ ^ n), hfun,
    sphereAverage_const_mul]

theorem sphereAverage_axis_eq (i j : Fin 3) (n : ℕ) :
    sphereAverage (fun p => p.val j ^ n) = sphereAverage (fun p => p.val i ^ n) := by
  have ha : axis j ≠ 0 := by
    intro h
    simpa [h] using axisNorm j
  simpa only [axisInner, axisNorm, one_pow, one_mul] using
    sphereAverage_directional i (axis j) n ha

theorem sphereAverage_blend (i j : Fin 3) (hij : i ≠ j) (k : ℕ) (t : ℝ) :
    sphereAverage (fun p => (p.val i + t * p.val j) ^ (2 * k)) =
      (1 + t ^ 2) ^ k * sphereAverage (fun p => p.val i ^ (2 * k)) := by
  have hnorm : ‖axis i + t • axis j‖ ^ 2 = 1 + t ^ 2 := by
    rw [norm_add_sq_real, axisNorm, real_inner_smul_right, axisInner, norm_smul, axisNorm]
    simp [axis, hij, Real.norm_eq_abs, sq_abs]
  have ha : axis i + t • axis j ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    nlinarith [sq_nonneg t]
  have hdir := sphereAverage_directional i (axis i + t • axis j) (2 * k) ha
  rw [show ‖axis i + t • axis j‖ ^ (2 * k) = (1 + t ^ 2) ^ k by rw [pow_mul, hnorm]] at hdir
  simpa only [inner_add_left, real_inner_smul_left, axisInner] using hdir


open scoped BigOperators

private theorem sphereSecondCoeff {R : Type*} [CommRing R] [Algebra ℝ R]
    (avg : R →ₗ[ℝ] ℝ) (z y : R) (k : ℕ) (hk : 0 < k)
    (h : ∀ t : ℝ, avg ((z + t • y) ^ (2 * k)) =
      (1 + t ^ 2) ^ k * avg (z ^ (2 * k))) :
    ((2 * k).choose 2 : ℝ) * avg (z ^ (2 * k - 2) * y ^ 2) =
      (k : ℝ) * avg (z ^ (2 * k)) := by
  let f : ℕ → ℝ := fun i =>
    ((2 * k).choose i : ℝ) * avg (z ^ (2 * k - i) * y ^ i)
  let g : ℕ → ℝ := fun i =>
    (k.choose i : ℝ) * avg (z ^ (2 * k))
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (2 * k + 1), Polynomial.monomial i (f i)
  let Q : Polynomial ℝ := ∑ i ∈ Finset.range (k + 1), Polynomial.monomial (2 * i) (g i)
  have hP (t : ℝ) : P.eval t = avg ((z + t • y) ^ (2 * k)) := by
    rw [show z + t • y = t • y + z from add_comm _ _, add_pow, map_sum]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro i _
    have hterm :
        (t • y) ^ i * z ^ (2 * k - i) * ((2 * k).choose i : R) =
          (t ^ i * ((2 * k).choose i : ℝ)) • (z ^ (2 * k - i) * y ^ i) := by
      simp only [Algebra.smul_def, mul_pow, map_mul, map_pow, map_natCast]
      ring
    rw [hterm, map_smul]
    change f i * t ^ i =
      (t ^ i * ((2 * k).choose i : ℝ)) * avg (z ^ (2 * k - i) * y ^ i)
    dsimp only [f]
    ring
  have hQ (t : ℝ) : Q.eval t = (1 + t ^ 2) ^ k * avg (z ^ (2 * k)) := by
    rw [show (1 : ℝ) + t ^ 2 = t ^ 2 + 1 from add_comm _ _, add_pow, Finset.sum_mul]
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro i _
    simp only [g, pow_mul, one_pow, mul_one]
    ring
  have heq : P = Q := Polynomial.funext fun t => (hP t).trans ((h t).trans (hQ t).symm)
  have hP2 : P.coeff 2 = f 2 := by
    simp only [P, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single_of_mem 2 (Finset.mem_range.mpr (by omega))]
    · exact Polynomial.coeff_monomial_same _ _
    · intro i _ hi
      exact Polynomial.coeff_monomial_of_ne (f i) hi.symm
  have hQ2 : Q.coeff 2 = g 1 := by
    simp only [Q, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
    · simp
    · intro i _ hi
      exact Polynomial.coeff_monomial_of_ne (g i) (by omega)
  have hc : f 2 = g 1 := calc
    f 2 = P.coeff 2 := hP2.symm
    _ = Q.coeff 2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) heq
    _ = g 1 := hQ2
  simpa [f, g, Nat.choose_one_right] using hc


local instance : CompactSpace S2 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)

noncomputable def sphereAvgLinear : C(S2, ℝ) →ₗ[ℝ] ℝ where
  toFun f := sphereAverage f
  map_add' f g := by
    change sphereAverage (fun p => f p + g p) = sphereAverage f + sphereAverage g
    unfold sphereAverage
    rw [integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      mul_add]
  map_smul' r f := by
    change sphereAverage (fun p => r * f p) = r * sphereAverage f
    exact sphereAverage_const_mul r f

noncomputable def coord (i : Fin 3) : C(S2, ℝ) :=
  ⟨fun p => p.val i, by fun_prop⟩

@[simp] theorem coord_apply (i : Fin 3) (p : S2) : coord i p = p.val i := rfl

@[simp] theorem sphereAvgLinear_apply (f : C(S2, ℝ)) :
    sphereAvgLinear f = sphereAverage f := rfl

theorem sphereSecondMoment (i j : Fin 3) (hij : i ≠ j) (k : ℕ) (hk : 0 < k) :
    ((2 * k).choose 2 : ℝ) * sphereAvgLinear (coord i ^ (2 * k - 2) * coord j ^ 2) =
      (k : ℝ) * sphereAvgLinear (coord i ^ (2 * k)) := by
  apply sphereSecondCoeff sphereAvgLinear (coord i) (coord j) k hk
  intro t
  change sphereAverage (fun p => (p.val i + t * p.val j) ^ (2 * k)) =
    (1 + t ^ 2) ^ k * sphereAverage (fun p => p.val i ^ (2 * k))
  exact sphereAverage_blend i j hij k t


theorem coord_square_sum : coord 0 ^ 2 + coord 1 ^ 2 + coord 2 ^ 2 = 1 := by
  ext p
  have hp := EuclideanSpace.real_norm_sq_eq p.val
  rw [(memSphere_iff _).1 p.property, Fin.sum_univ_three] at hp
  simpa using hp.symm

theorem sphereMoment_z_linear (k : ℕ) :
    sphereAvgLinear (coord 2 ^ (2 * k)) = ((2 : ℝ) * k + 1)⁻¹ := by
  induction k with
  | zero =>
      have h : sphereAvgLinear (1 : C(S2, ℝ)) = 1 := by
        change sphereAverage (fun _ : S2 => (1 : ℝ)) = 1
        exact sphereAverage_one
      simpa only [Nat.cast_zero, mul_zero, pow_zero, zero_add, inv_one] using h
  | succ k ih =>
      have hsub : 2 * (k + 1) - 2 = 2 * k := by omega
      have hchoose : (2 * (k + 1)).choose 2 = (k + 1) * (2 * k + 1) := by
        rw [Nat.choose_two_right, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.mul_assoc]
        omega
      have hx := sphereSecondMoment (2 : Fin 3) 0 (by decide) (k + 1) (by omega)
      have hy := sphereSecondMoment (2 : Fin 3) 1 (by decide) (k + 1) (by omega)
      rw [hsub, hchoose] at hx hy
      push_cast at hx hy
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      have hxx : ((2 : ℝ) * k + 1) * sphereAvgLinear (coord 2 ^ (2 * k) * coord 0 ^ 2) =
          sphereAvgLinear (coord 2 ^ (2 * (k + 1))) := by
        apply mul_left_cancel₀ hk
        nlinarith only [hx]
      have hyy : ((2 : ℝ) * k + 1) * sphereAvgLinear (coord 2 ^ (2 * k) * coord 1 ^ 2) =
          sphereAvgLinear (coord 2 ^ (2 * (k + 1))) := by
        apply mul_left_cancel₀ hk
        nlinarith only [hy]
      have hsplit : coord 2 ^ (2 * k) =
          coord 2 ^ (2 * k) * coord 0 ^ 2 + coord 2 ^ (2 * k) * coord 1 ^ 2 +
          coord 2 ^ (2 * (k + 1)) := by
        conv_rhs => rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        rw [← mul_add, ← mul_add, coord_square_sum, mul_one]
      have havg := congrArg sphereAvgLinear hsplit
      simp only [map_add] at havg
      have hprev : ((2 : ℝ) * k + 1) * sphereAvgLinear (coord 2 ^ (2 * k)) = 1 := by
        rw [ih, mul_inv_cancel₀ (by positivity)]
      have hnext : ((2 : ℝ) * k + 3) * sphereAvgLinear (coord 2 ^ (2 * (k + 1))) = 1 := by
        nlinarith only [hprev, havg, hxx, hyy,
          congrArg (fun z : ℝ => z * ((2 : ℝ) * k + 1)) havg]
      have hd : (2 : ℝ) * (↑k + 1) + 1 = 2 * ↑k + 3 := by ring
      rw [Nat.cast_succ, hd]
      apply mul_left_cancel₀ (show (2 : ℝ) * k + 3 ≠ 0 by positivity)
      rw [hnext, mul_inv_cancel₀ (by positivity)]

theorem sphereMoment_z (k : ℕ) :
    sphereAverage (fun p => p.val 2 ^ (2 * k)) = ((2 : ℝ) * k + 1)⁻¹ :=
  sphereMoment_z_linear k

theorem sphereMoment_z_odd (k : ℕ) :
    sphereAverage (fun p => p.val 2 ^ (2 * k + 1)) = 0 := by
  let U : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hneg : (fun p : S2 => (sphereIso U p).val 2 ^ (2 * k + 1)) =
      fun p => -(p.val 2 ^ (2 * k + 1)) := by
    funext p
    change (-p.val 2) ^ (2 * k + 1) = -(p.val 2 ^ (2 * k + 1))
    simp only [pow_succ _ (2 * k), pow_mul _ 2 k, neg_sq, mul_neg]
  have h := sphereAverage_comp U (fun p => p.val 2 ^ (2 * k + 1))
  rw [hneg] at h
  have hn := sphereAverage_const_mul (-1) (fun p => p.val 2 ^ (2 * k + 1))
  simp only [neg_one_mul] at hn
  linarith only [h, hn]

private noncomputable def sampleAverage (X : Finset S2) : C(S2, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (X.card : ℝ)⁻¹ * ∑ p ∈ X, f p
  map_add' f g := by
    simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' r f := by
    change (X.card : ℝ)⁻¹ * (∑ p ∈ X, r * f p) = r * ((X.card : ℝ)⁻¹ * ∑ p ∈ X, f p)
    rw [← Finset.mul_sum, mul_left_comm]

theorem design_of_monomials {X : Finset S2} {t : ℕ}
    (h : ∀ i j k : ℕ, i + j + k ≤ t →
      (X.card : ℝ)⁻¹ * ∑ p ∈ X, (p.val 0) ^ i * (p.val 1) ^ j * (p.val 2) ^ k =
        sphereAverage (fun p => (p.val 0) ^ i * (p.val 1) ^ j * (p.val 2) ^ k)) :
    OMA.S_oeis_a007828.IsDesign t X := by
  classical
  intro f hf
  let term (d : Fin 3 →₀ ℕ) : C(S2, ℝ) :=
    coord 0 ^ (d 0) * coord 1 ^ (d 1) * coord 2 ^ (d 2)
  let F : C(S2, ℝ) := ∑ d ∈ f.support, f.coeff d • term d
  have hF : (fun p => OMA.S_oeis_a007828.ev f p) = (F : S2 → ℝ) := by
    funext p
    unfold OMA.S_oeis_a007828.ev
    calc
      MvPolynomial.eval (fun i => p.val i) f =
          MvPolynomial.eval (fun i => p.val i)
            (∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d)) :=
        congrArg (MvPolynomial.eval (fun i => p.val i)) (MvPolynomial.as_sum f)
      _ = F p := by
        rw [map_sum]
        conv_rhs => simp [F, term]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three]
  change (X.card : ℝ)⁻¹ * ∑ p ∈ X, (fun q => OMA.S_oeis_a007828.ev f q) p =
    sphereAverage (fun p => OMA.S_oeis_a007828.ev f p)
  rw [hF]
  change sampleAverage X F = sphereAvgLinear F
  simp only [F, map_sum, map_smul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegree := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hdegree
  have hterm : sampleAverage X (term d) = sphereAvgLinear (term d) :=
    h (d 0) (d 1) (d 2) (hdegree.trans hf)
  rw [hterm]

end OMA.SphereDesign62

namespace OMA.S_oeis_a007828
namespace CertifiedOrbitEquations

/-!
The design consists of the two poles and ten six-point orbits. The horizontal coordinates
are encoded by a complex number, and each orbit is closed under rotation by one third of a
turn and conjugation followed by reflection in the equator.

The search for approximate orbit representatives was seeded with the Hardin–Sloane data at
https://neilsloane.com/sphdesigns/dim3/des.3.62.10.txt . The integers below certify existence
independently of the precision of that numerical file. We enclose the difference of the
twenty invariant moments at any two parameter vectors in a small box. After multiplying by
a rational preconditioner, the resulting fixed-point iteration is a contraction of the box.
-/

open scoped BigOperators Matrix NNReal
open Set

private abbrev scale : ℤ := 10 ^ 46
private abbrev realScale : ℝ := scale

private theorem scale_pos : (0 : ℤ) < scale := by norm_num
private theorem realScale_pos : (0 : ℝ) < realScale := by
  change (0 : ℝ) < (scale : ℝ)
  exact_mod_cast scale_pos

private structure Bounds where
  lo : ℤ
  hi : ℤ

private def Bounds.Holds (a : Bounds) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ realScale * x ∧ realScale * x ≤ (a.hi : ℝ)

private def Bounds.num (a : ℤ) : Bounds := ⟨scale * a, scale * a⟩
private def Bounds.add (a b : Bounds) : Bounds := ⟨a.lo + b.lo, a.hi + b.hi⟩
private def Bounds.neg (a : Bounds) : Bounds := ⟨-a.hi, -a.lo⟩

private def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

private def lowerCorner (l h u v : ℤ) : ℤ := min (min (l*u) (l*v)) (min (h*u) (h*v))
private def upperCorner (l h u v : ℤ) : ℤ := max (max (l*u) (l*v)) (max (h*u) (h*v))

private def Bounds.mul (a b : Bounds) : Bounds :=
  ⟨lowerCorner a.lo a.hi b.lo b.hi / scale, ceilDiv (upperCorner a.lo a.hi b.lo b.hi) scale⟩

private def Bounds.inv (a : Bounds) : Bounds :=
  ⟨scale ^ 2 / a.hi, ceilDiv (scale ^ 2) a.lo⟩

private def Bounds.frac (a b : ℤ) : Bounds := ⟨(scale * a) / b, ceilDiv (scale * a) b⟩

private def Bounds.absolute (a : Bounds) : ℤ := max |a.lo| |a.hi|

private theorem floor_mul_le (a b : ℤ) (hb : 0 < b) : a / b * b ≤ a :=
  Int.ediv_mul_le a hb.ne'

private theorem le_ceil_mul (a b : ℤ) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have h := floor_mul_le (-a) b hb
  simp only [ceilDiv, neg_mul]
  omega

private theorem Bounds.num_sound (n : ℤ) : (Bounds.num n).Holds (n : ℝ) := by
  simp [Bounds.num, Bounds.Holds, realScale]

private theorem Bounds.add_sound {a b : Bounds} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.add b).Holds (x+y) := by
  constructor <;> simp only [Bounds.add, Int.cast_add, mul_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem Bounds.neg_sound {a : Bounds} {x : ℝ} (h : a.Holds x) : (a.neg).Holds (-x) := by
  constructor <;> simp only [Bounds.neg, Int.cast_neg, mul_neg] <;> linarith [h.1, h.2]

private theorem mul_between {x y l h u v : ℝ} (hl : l ≤ x) (hh : x ≤ h) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (l*u) (l*v)) (min (h*u) (h*v)) ≤ x*y ∧
      x*y ≤ max (max (l*u) (l*v)) (max (h*u) (h*v)) := by
  have endpoints (r : ℝ) : min (r*u) (r*v) ≤ r*y ∧ r*y ≤ max (r*u) (r*v) := by
    rcases le_total 0 r with hr | hr
    · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left hu hr),
        (mul_le_mul_of_nonneg_left hv hr).trans (le_max_right ..)⟩
    · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left hv hr),
        (mul_le_mul_of_nonpos_left hu hr).trans (le_max_left ..)⟩
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left ..).trans ((endpoints l).1.trans (mul_le_mul_of_nonneg_right hl hy)),
      (mul_le_mul_of_nonneg_right hh hy).trans ((endpoints h).2.trans (le_max_right ..))⟩
  · exact ⟨(min_le_right ..).trans ((endpoints h).1.trans (mul_le_mul_of_nonpos_right hh hy)),
      (mul_le_mul_of_nonpos_right hl hy).trans ((endpoints l).2.trans (le_max_left ..))⟩

private theorem Bounds.mul_sound {a b : Bounds} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.mul b).Holds (x*y) := by
  have ⟨hlo, hhi⟩ := mul_between hx.1 hx.2 hy.1 hy.2
  have ha : ((lowerCorner a.lo a.hi b.lo b.hi / scale : ℤ) : ℝ) * realScale ≤
      (lowerCorner a.lo a.hi b.lo b.hi : ℝ) := by
    exact_mod_cast floor_mul_le (lowerCorner a.lo a.hi b.lo b.hi) scale scale_pos
  have hb : (upperCorner a.lo a.hi b.lo b.hi : ℝ) ≤
      (ceilDiv (upperCorner a.lo a.hi b.lo b.hi) scale : ℝ) * realScale := by
    exact_mod_cast le_ceil_mul (upperCorner a.lo a.hi b.lo b.hi) scale scale_pos
  have hlo' : (lowerCorner a.lo a.hi b.lo b.hi : ℝ) ≤ (realScale * (x*y)) * realScale := by
    rw [show (realScale * (x*y)) * realScale = realScale*x*(realScale*y) by ring]
    simpa only [lowerCorner, Int.cast_min, Int.cast_mul] using hlo
  have hhi' : (realScale * (x*y)) * realScale ≤ (upperCorner a.lo a.hi b.lo b.hi : ℝ) := by
    rw [show (realScale * (x*y)) * realScale = realScale*x*(realScale*y) by ring]
    simpa only [upperCorner, Int.cast_max, Int.cast_mul] using hhi
  constructor
  · apply le_of_mul_le_mul_right _ realScale_pos
    change ((lowerCorner a.lo a.hi b.lo b.hi / scale : ℤ) : ℝ) * realScale ≤ _
    exact ha.trans hlo'
  · apply le_of_mul_le_mul_right _ realScale_pos
    change _ ≤ (ceilDiv (upperCorner a.lo a.hi b.lo b.hi) scale : ℝ) * realScale
    exact hhi'.trans hb

private theorem Bounds.inv_sound {a : Bounds} {x : ℝ} (hx : a.Holds x) (ha : 0 < a.lo) :
    a.inv.Holds x⁻¹ := by
  have hlo : (0 : ℝ) < a.lo := by exact_mod_cast ha
  have hx' : 0 < x := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos realScale_pos.le hn)) (hlo.trans_le hx.1)
  have hhi : (0 : ℝ) < a.hi := hlo.trans_le (hx.1.trans hx.2)
  have hhi' : 0 < a.hi := by exact_mod_cast hhi
  have ha1 : (((scale ^ 2 / a.hi : ℤ) : ℝ) * (a.hi : ℝ)) ≤ realScale ^ 2 := by
    change _ ≤ (scale : ℝ) ^ (2 : ℕ)
    have h := floor_mul_le (scale ^ (2 : ℕ)) a.hi hhi'
    exact_mod_cast h
  have ha2 : realScale ^ 2 ≤ (ceilDiv (scale ^ 2) a.lo : ℝ) * (a.lo : ℝ) := by
    change (scale : ℝ) ^ (2 : ℕ) ≤ _
    have h := le_ceil_mul (scale ^ (2 : ℕ)) a.lo ha
    exact_mod_cast h
  have h1 := (le_div_iff₀ hhi).2 ha1
  have h2 := (div_le_iff₀ hlo).2 ha2
  have hscaled : 0 < realScale * x := mul_pos realScale_pos hx'
  have hsq : 0 ≤ realScale ^ 2 := sq_nonneg _
  have hdiv : realScale ^ 2 / (realScale * x) = realScale * x⁻¹ := by
    field_simp [realScale_pos.ne', hx'.ne']
  constructor
  · exact h1.trans (hdiv ▸ div_le_div_of_nonneg_left hsq hscaled hx.2)
  · exact hdiv ▸ (div_le_div_of_nonneg_left hsq hlo hx.1).trans h2

private theorem Bounds.frac_sound (a b : ℤ) (hb : 0 < b) :
    (Bounds.frac a b).Holds ((a : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ha1 : (((scale*a)/b : ℤ) : ℝ) * (b : ℝ) ≤ realScale * (a : ℝ) := by
    exact_mod_cast floor_mul_le (scale*a) b hb
  have ha2 : realScale * (a : ℝ) ≤ (ceilDiv (scale*a) b : ℝ) * (b : ℝ) := by
    exact_mod_cast le_ceil_mul (scale*a) b hb
  constructor
  · exact (le_div_iff₀ hb').2 ha1 |>.trans (by rw [mul_div_assoc])
  · exact (by rw [mul_div_assoc] : realScale * ((a : ℝ) / b) ≤ realScale * a / b).trans
      ((div_le_iff₀ hb').2 ha2)

private theorem Bounds.absolute_sound {a : Bounds} {x : ℝ} (hx : a.Holds x) :
    realScale * |x| ≤ a.absolute := by
  rw [← abs_of_pos realScale_pos, ← abs_mul]
  rw [abs_le]
  simp only [Bounds.absolute, Int.cast_max, Int.cast_abs]
  exact ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans hx.1),
    hx.2.trans ((le_abs_self (a.hi : ℝ)).trans (le_max_right ..))⟩

private def denominator (t : ℝ × ℝ) : ℝ := 1 + t.1*t.1 + 3*t.2*t.2

private theorem denominator_pos (t : ℝ × ℝ) : 0 < denominator t := by
  dsimp [denominator]
  nlinarith [sq_nonneg t.1, sq_nonneg t.2]

private def denominatorBounds (a b : Bounds) : Bounds :=
  ((Bounds.num 1).add (a.mul a)).add (((Bounds.num 3).mul b).mul b)

private theorem denominatorBounds_sound {a b : Bounds} {t : ℝ × ℝ}
    (ha : a.Holds t.1) (hb : b.Holds t.2) :
    (denominatorBounds a b).Holds (denominator t) := by
  simpa only [denominator, denominatorBounds, Int.cast_one, Int.cast_ofNat] using
    Bounds.add_sound (Bounds.add_sound (Bounds.num_sound 1) (Bounds.mul_sound ha ha))
      (Bounds.mul_sound (Bounds.mul_sound (Bounds.num_sound 3) hb) hb)

/-- The coordinate expressions and their exact two-point differences use the same arithmetic. -/
private inductive Expr where
  | number (n : ℤ)
  | first
  | second
  | reciprocal
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)

private instance : Add Expr := ⟨Expr.add⟩
private instance : Mul Expr := ⟨Expr.mul⟩
private instance : Neg Expr := ⟨Expr.neg⟩
private instance : Sub Expr := ⟨fun a b => .add a (.neg b)⟩
private instance (n : ℕ) : OfNat Expr n := ⟨.number n⟩

private def Expr.pow (e : Expr) : ℕ → Expr
  | 0 => 1
  | n+1 => e * e.pow n

private instance : Pow Expr ℕ := ⟨Expr.pow⟩

private noncomputable def Expr.eval (t : ℝ × ℝ) : Expr → ℝ
  | .number n => n
  | .first => t.1
  | .second => t.2
  | .reciprocal => (denominator t)⁻¹
  | .add a b => a.eval t + b.eval t
  | .mul a b => a.eval t * b.eval t
  | .neg a => -(a.eval t)

private noncomputable def Expr.diff (x y : ℝ × ℝ) : Expr → ℝ × ℝ
  | .number _ => (0, 0)
  | .first => (1, 0)
  | .second => (0, 1)
  | .reciprocal =>
      let d := (denominator x)⁻¹ * (denominator y)⁻¹
      (-((x.1 + y.1) * d), -((3 * (x.2 + y.2)) * d))
  | .add a b => ((a.diff x y).1 + (b.diff x y).1, (a.diff x y).2 + (b.diff x y).2)
  | .mul a b => ((a.diff x y).1*b.eval x + a.eval y*(b.diff x y).1,
      (a.diff x y).2*b.eval x + a.eval y*(b.diff x y).2)
  | .neg a => (-(a.diff x y).1, -(a.diff x y).2)

private theorem Expr.diff_eq (x y : ℝ × ℝ) (e : Expr) :
    e.eval x - e.eval y = (e.diff x y).1*(x.1-y.1) + (e.diff x y).2*(x.2-y.2) := by
  induction e with
  | number n => simp [Expr.eval, Expr.diff]
  | first => simp [Expr.eval, Expr.diff]
  | second => simp [Expr.eval, Expr.diff]
  | reciprocal =>
    simp only [Expr.eval, Expr.diff]
    field_simp [(denominator_pos x).ne', (denominator_pos y).ne']
    unfold denominator
    ring
  | add a b ha hb =>
    simp only [Expr.eval, Expr.diff]
    linear_combination ha + hb
  | mul a b ha hb =>
    simp only [Expr.eval, Expr.diff]
    calc
      _ = (a.eval x - a.eval y) * b.eval x + a.eval y * (b.eval x - b.eval y) := by ring
      _ = _ := by rw [ha, hb]; ring
  | neg a ha =>
    simp only [Expr.eval, Expr.diff]
    linear_combination -ha

private structure IntervalJet where
  val : Bounds
  du : Bounds
  dv : Bounds

private def Expr.enclose (u v : Bounds) : Expr → IntervalJet
  | .number n => ⟨Bounds.num n, Bounds.num 0, Bounds.num 0⟩
  | .first => ⟨u, Bounds.num 1, Bounds.num 0⟩
  | .second => ⟨v, Bounds.num 0, Bounds.num 1⟩
  | .reciprocal =>
      let i := (denominatorBounds u v).inv
      let d := i.mul i
      ⟨i, ((u.add u).mul d).neg, (((Bounds.num 3).mul (v.add v)).mul d).neg⟩
  | .add a b =>
      let a' := a.enclose u v
      let b' := b.enclose u v
      ⟨a'.val.add b'.val, a'.du.add b'.du, a'.dv.add b'.dv⟩
  | .mul a b =>
      let a' := a.enclose u v
      let b' := b.enclose u v
      ⟨a'.val.mul b'.val, (a'.du.mul b'.val).add (a'.val.mul b'.du),
        (a'.dv.mul b'.val).add (a'.val.mul b'.dv)⟩
  | .neg a =>
      let a' := a.enclose u v
      ⟨a'.val.neg, a'.du.neg, a'.dv.neg⟩

private theorem Expr.enclose_sound {u v : Bounds} {x y : ℝ × ℝ}
    (hxu : u.Holds x.1) (hxv : v.Holds x.2) (hyu : u.Holds y.1) (hyv : v.Holds y.2)
    (hp : 0 < (denominatorBounds u v).lo) (e : Expr) :
    let b := e.enclose u v
    b.val.Holds (e.eval x) ∧ b.val.Holds (e.eval y) ∧
      b.du.Holds (e.diff x y).1 ∧ b.dv.Holds (e.diff x y).2 := by
  have h0 : (Bounds.num 0).Holds (0 : ℝ) := by simpa using Bounds.num_sound 0
  have h1 : (Bounds.num 1).Holds (1 : ℝ) := by simpa using Bounds.num_sound 1
  have h3 : (Bounds.num 3).Holds (3 : ℝ) := by simpa using Bounds.num_sound 3
  induction e with
  | number n => exact ⟨Bounds.num_sound n, Bounds.num_sound n, h0, h0⟩
  | first => exact ⟨hxu, hyu, h1, h0⟩
  | second => exact ⟨hxv, hyv, h0, h1⟩
  | reciprocal =>
    have hx := Bounds.inv_sound (denominatorBounds_sound hxu hxv) hp
    have hy := Bounds.inv_sound (denominatorBounds_sound hyu hyv) hp
    have hd := Bounds.mul_sound hx hy
    exact ⟨hx, hy, Bounds.neg_sound (Bounds.mul_sound (Bounds.add_sound hxu hyu) hd),
      Bounds.neg_sound (Bounds.mul_sound (Bounds.mul_sound h3 (Bounds.add_sound hxv hyv)) hd)⟩
  | add a b ha hb =>
    exact ⟨Bounds.add_sound ha.1 hb.1, Bounds.add_sound ha.2.1 hb.2.1,
      Bounds.add_sound ha.2.2.1 hb.2.2.1, Bounds.add_sound ha.2.2.2 hb.2.2.2⟩
  | mul a b ha hb =>
    exact ⟨Bounds.mul_sound ha.1 hb.1, Bounds.mul_sound ha.2.1 hb.2.1,
      Bounds.add_sound (Bounds.mul_sound ha.2.2.1 hb.1) (Bounds.mul_sound ha.2.1 hb.2.2.1),
      Bounds.add_sound (Bounds.mul_sound ha.2.2.2 hb.1) (Bounds.mul_sound ha.2.1 hb.2.2.2)⟩
  | neg a ha =>
    exact ⟨Bounds.neg_sound ha.1, Bounds.neg_sound ha.2.1,
      Bounds.neg_sound ha.2.2.1, Bounds.neg_sound ha.2.2.2⟩

private def zExpression : Expr := 2 * .reciprocal - 1
private def wExpression : Expr × Expr := (2 * .first * .reciprocal, 2 * .second * .reciprocal)

private def cmul (x y : Expr × Expr) : Expr × Expr :=
  (x.1*y.1 - 3*x.2*y.2, x.1*y.2 + x.2*y.1)

private def wpow3 (m : ℕ) : Expr × Expr :=
  let cube := cmul (cmul wExpression wExpression) wExpression
  let cubeSq := cmul cube cube
  match m with
  | 0 => (1, 0)
  | 1 => cube
  | 2 => cubeSq
  | _ => cmul cube cubeSq

private def moment (m a : ℕ) : Expr :=
  zExpression ^ a * (if a % 2 = 0 then (wpow3 m).1 else (wpow3 m).2)

private def centerNumerator : Fin 20 → ℤ :=
  ![10747018140796400196903454606194045, -27760829975776348067113854502715024, -40483951172285544172048015651465850, 22894622380892492298160071628726006, 39123948412447826076476034649793025, -29176624840148030284889182387719430, -12805267615920109650111793659417175, 20993559086208867477051624277881788, -6015838658638138387718257081157607, -52521896469451157101504993481152330, -44931089032385355338663237470057481, -38600484880988055378361134782641314, 28221393116237112163790345222909999, -49876004757702354901526975428006685, -2217798641873378682448515235539701, -12409481631057919502581878798250007, -3122611497794377327131254621151103, 37246293050905316659203609510060181, -29721518299532497602572970462058567, -3979248572377837441930782783130728]

private def preconditionerNumerator : Fin 20 → Fin 20 → ℤ :=
  ![![-244223594, 1075221218, 736999000, -3417051924, 1922340636, -51150338, 34057820, 353753863, 2649765186, 928966770, -13638085072, -1490218975, 13191817479, -51201409, 102961619, -757861130, -1088448933, 2364270167, -23671745, 287748148],
    ![-160233354, 587385735, -266219654, -661648662, 514163781, -15551488, 86244150, 135992646, -332555804, 11877322, -240305854, -199117353, 610270343, -15721897, 15921154, -133783902, -157173850, 418896371, -8234106, 73979456],
    ![689871413, -3015847531, 2079174580, 1784157274, -1626026147, 89280800, -253465640, -768523694, -2509868224, -602157464, 17225755385, 1528414298, -18129166157, 90267769, -113942520, 1065063996, 1189182087, -3128867517, 44775519, -469507778],
    ![53239882, -324041994, -612984923, 1906337276, -1068011074, 19978844, 20909938, -131847561, -1456956475, -421389729, 6177781618, 634614196, -5625591975, 19733095, -47357122, 343934890, 536185216, -986815057, 8649668, -120141220],
    ![-65483289, -159080701, 3685806534, -6513543887, 3153514657, -39863076, -51813057, 312302434, 2774369926, 876184066, -13450603916, -1290095126, 13395307383, -38672579, 84029729, -731003509, -964740857, 2044832919, -16878028, 251993604],
    ![-71555771, 509057930, -975239543, 854480150, -319738326, -8861996, 15610137, 146796268, 237826631, -131387129, -1445035352, -87472338, 1249434561, -7817106, -8981959, -198075546, -14969850, 537030615, -4103104, 66676060],
    ![663057318, -2966263098, 1985603790, 1957176993, -1733003853, 84807006, -233848806, -688940725, -2649152132, -1052247616, 17362402552, 2003431852, -18027465428, 86321685, -109893562, 1020386568, 1021680838, -3157788029, 42829728, -443378943],
    ![113512624, -394352629, -667956310, 1868362043, -966307432, 21138760, -13581036, -172139552, -1494498669, -341505020, 7539313094, 540925639, -7581045288, 21658127, -31987208, 296445719, 292673272, -905952417, 10263106, -116871394],
    ![-315273836, 1366941467, -2317765867, 1816396023, -573962175, -34967816, 158682179, 338844839, -808992268, -513175821, 854109102, 112029882, -346533732, -12787151, -67075972, -213242436, 169114943, 568771903, -4790158, 94386037],
    ![389414230, -1778138653, 1139884819, 1227546314, -1053139288, 51710201, -49227186, -443579365, -2363313254, -467730019, 12984706619, 937269176, -13462692258, 52758319, -55059116, 633728896, 747631033, -1821687207, 24475547, -306365565],
    ![-175034955, 907380916, 1433799551, -4597956687, 2544459590, -58748969, -4385483, 585292215, 3768294475, 452272895, -17142803213, -1163795260, 16214005558, -53838081, 131547713, -880699227, -1316024555, 2529602403, -22717537, 376928905],
    ![125536172, -538323321, 514168284, 83392679, -190085265, 7174008, -32822281, -85051681, -292701241, -73114592, 1809371765, 206184904, -1726930500, 4505215, -4165053, 179341514, 157894441, -466228243, 2158910, -66014515],
    ![-123826565, 776122161, -2060971699, 2398770515, -1020952070, -16049568, 23588016, 193718119, -232073404, -470860582, 889619693, 224240167, -1150023507, 6398501, -24667975, -127312957, 178806600, 272615003, -4016006, 32473729],
    ![-51545381, -13285000, 1260714055, -2326859251, 1162935590, -18670683, 59090318, 150033480, 119237669, 175848928, -2223432717, -373740685, 2677699468, -14878736, -25024131, -275415046, -121587365, 690270838, -9032492, 130779982],
    ![-426219683, 1856400712, -472905905, -2548115016, 1666778549, -60592436, 119226833, 477608098, 2852138425, 1061779757, -15810678803, -1987989207, 15625181495, -62035540, 83567220, -774259121, -734194544, 2392373869, -30300262, 322336095],
    ![22630167, -145080998, 353303342, -452542472, 240746355, 2147194, -9589883, -15399061, 629116, -41521366, 146399169, 87772091, -130386140, 2173865, -2501537, 23935051, 22557619, -76137513, 1121208, -10800336],
    ![287352082, -1165510272, -901575811, 3883122279, -2188160316, 47302049, -30319449, -534282440, -3040187248, -408056559, 14992853375, 1094832042, -14485030107, 45169220, -40197645, 839941738, 964907141, -2415047584, 21776171, -302231509],
    ![168937711, -805015774, 404772038, 725596551, -544185350, 24118737, -48528193, -162665558, -1139715522, -436796916, 7168105383, 574725749, -7866274974, 24843772, -43457138, 284856790, 412112921, -840112042, 11965963, -123130308],
    ![-137049847, 833923450, -2081797585, 2411794356, -1051055009, -9948417, 74639416, 75821965, -567168488, 90144292, 1465157787, -278487284, -1473978761, -9969983, 8061907, -79920357, -77717207, 261139234, -5468876, 45684058],
    ![352608062, -1530204531, 820525305, 1389835364, -1072950013, 44454535, -126733683, -362006092, -1359935031, -583018319, 8864504924, 1155131629, -8811364302, 45355553, -56094316, 526303540, 504180188, -1627038729, 22576034, -230991987]]

abbrev SeedIndex := Fin 10
abbrev MomentIndex := Fin 20
private abbrev ParamIndex := SeedIndex × Fin 2
private abbrev Params := ParamIndex → ℝ
private abbrev Values := MomentIndex → ℝ

private def momentIndex : MomentIndex → ℕ × ℕ :=
  ![(0,2), (0,4), (0,6), (0,8), (0,10), (1,0), (1,1), (1,2), (1,3), (1,4),
    (1,5), (1,6), (1,7), (2,0), (2,1), (2,2), (2,3), (2,4), (3,0), (3,1)]

private def exprAt (k : MomentIndex) : Expr := moment (momentIndex k).1 (momentIndex k).2

private def targetNum (k : MomentIndex) : ℤ :=
  if (momentIndex k).1 = 0 then 60 - 2*(momentIndex k).2 else 0
private def targetDen (k : MomentIndex) : ℤ := 6*((momentIndex k).2+1)
private noncomputable def target (k : MomentIndex) : ℝ := (targetNum k : ℝ) / (targetDen k : ℝ)

private theorem targetDen_pos (k : MomentIndex) : 0 < targetDen k := by
  unfold targetDen
  positivity

private noncomputable def center (i : ParamIndex) : ℝ :=
  (centerNumerator (finProdFinEquiv i) : ℝ) / (10 : ℝ)^35
private noncomputable def radius : ℝ := 1 / (10 : ℝ)^20
private abbrev scaledRadius : ℤ := 10^26
private noncomputable def box : Set Params := Metric.closedBall center radius

private theorem radius_pos : 0 < radius := by unfold radius; positivity

private def boundAt (r : ℤ) (i : ParamIndex) : Bounds :=
  let c := centerNumerator (finProdFinEquiv i) * 10^11
  ⟨c-r, c+r⟩

private theorem center_scaled (i : ParamIndex) :
    realScale * center i = (centerNumerator (finProdFinEquiv i) : ℝ) * (10 : ℝ)^11 := by
  dsimp [center, realScale, scale]
  ring

private theorem radius_scaled : realScale * radius = (scaledRadius : ℝ) := by
  norm_num [realScale, scale, radius]

private theorem boundAt_center (i : ParamIndex) : (boundAt 0 i).Holds (center i) := by
  unfold Bounds.Holds
  rw [center_scaled]
  norm_num [boundAt, Int.cast_mul, Int.cast_pow]

private theorem boundAt_box {x : Params} (hx : x ∈ box) (i : ParamIndex) :
    (boundAt scaledRadius i).Holds (x i) := by
  have hnorm : ‖x-center‖ ≤ radius := by simpa [box, Metric.mem_closedBall, dist_eq_norm] using hx
  have hi : |x i-center i| ≤ radius := by
    simpa using (pi_norm_le_iff_of_nonneg radius_pos.le).1 hnorm i
  rcases abs_le.mp hi with ⟨hlo,hhi⟩
  have ha := mul_le_mul_of_nonneg_left hlo realScale_pos.le
  have hb := mul_le_mul_of_nonneg_left hhi realScale_pos.le
  simp only [mul_neg, mul_sub] at ha hb
  rw [radius_scaled, center_scaled] at ha hb
  constructor <;> simp only [boundAt, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat] <;> norm_num [realScale, scale, scaledRadius] at ha hb ⊢ <;> linarith only [ha, hb]

private def intervalPre (i : ParamIndex) (k : MomentIndex) : Bounds :=
  Bounds.frac (preconditionerNumerator (finProdFinEquiv i) k) (10^8)

private noncomputable def pre (i : ParamIndex) (k : MomentIndex) : ℝ :=
  (preconditionerNumerator (finProdFinEquiv i) k : ℝ) / (((10 : ℤ)^8 : ℤ) : ℝ)

private theorem intervalPre_sound (i : ParamIndex) (k : MomentIndex) :
    (intervalPre i k).Holds (pre i k) := by
  exact Bounds.frac_sound (preconditionerNumerator (finProdFinEquiv i) k) (10^8) (by decide)

private def Bounds.total {ι : Type*} [Fintype ι] (f : ι → Bounds) : Bounds :=
  ⟨∑ i, (f i).lo, ∑ i, (f i).hi⟩

private theorem Bounds.total_sound {ι : Type*} [Fintype ι] {b : ι → Bounds} {f : ι → ℝ}
    (h : ∀ i, (b i).Holds (f i)) : (Bounds.total b).Holds (∑ i, f i) := by
  constructor <;> simp only [Bounds.total, Int.cast_sum, Finset.mul_sum]
  · exact Finset.sum_le_sum (fun i _ => (h i).1)
  · exact Finset.sum_le_sum (fun i _ => (h i).2)

private def arg (x : Params) (i : SeedIndex) : ℝ × ℝ := (x (i,0), x (i,1))

private noncomputable def equations (x : Params) (k : MomentIndex) : ℝ :=
  (∑ i, (exprAt k).eval (arg x i)) - target k

private def enclosing (r : ℤ) (k : MomentIndex) (i : SeedIndex) : IntervalJet :=
  (exprAt k).enclose (boundAt r (i,0)) (boundAt r (i,1))

private def jacobianInterval (k : MomentIndex) (j : ParamIndex) : Bounds :=
  let j' := enclosing scaledRadius k j.1
  if j.2 = 0 then j'.du else j'.dv

private noncomputable def divided (x y : Params) (k : MomentIndex) (j : ParamIndex) : ℝ :=
  let d := (exprAt k).diff (arg x j.1) (arg y j.1)
  if j.2 = 0 then d.1 else d.2

set_option maxRecDepth 100000 in
private theorem denomBox_pos (i : SeedIndex) :
    0 < (denominatorBounds (boundAt scaledRadius (i,0)) (boundAt scaledRadius (i,1))).lo := by
  let : Decidable (∀ i : SeedIndex,
      0 < (denominatorBounds (boundAt scaledRadius (i,0)) (boundAt scaledRadius (i,1))).lo) :=
    Fintype.decidableForallFintype
  exact (by decide : ∀ i : SeedIndex,
      0 < (denominatorBounds (boundAt scaledRadius (i,0)) (boundAt scaledRadius (i,1))).lo) i

private theorem jacobianInterval_sound {x y : Params} (hx : x ∈ box) (hy : y ∈ box)
    (k : MomentIndex) (j : ParamIndex) : (jacobianInterval k j).Holds (divided x y k j) := by
  rcases Expr.enclose_sound (x := arg x j.1) (y := arg y j.1)
    (boundAt_box hx (j.1,0)) (boundAt_box hx (j.1,1))
    (boundAt_box hy (j.1,0)) (boundAt_box hy (j.1,1)) (denomBox_pos j.1) (exprAt k) with
    ⟨_, _, hu, hv⟩
  by_cases hh : j.2 = 0
  · simpa only [jacobianInterval, enclosing, divided, hh, if_true] using hu
  · simpa only [jacobianInterval, enclosing, divided, hh, if_false] using hv

private theorem equations_difference (x y : Params) (k : MomentIndex) :
    equations x k - equations y k = ∑ j, divided x y k j * (x j - y j) := by
  simp only [equations, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  apply Finset.sum_congr rfl
  intro i hi
  simpa [divided, arg] using Expr.diff_eq (arg x i) (arg y i) (exprAt k)

private def centerBounds (k : MomentIndex) : Bounds :=
  (Bounds.total (fun i : SeedIndex => (enclosing 0 k i).val)).add
    (Bounds.frac (targetNum k) (targetDen k)).neg

private theorem centerBounds_sound (k : MomentIndex) : (centerBounds k).Holds (equations center k) := by
  have h (i : SeedIndex) : ((enclosing 0 k i).val).Holds ((exprAt k).eval (arg center i)) := by
    have hd : 0 < (denominatorBounds (boundAt 0 (i,0)) (boundAt 0 (i,1))).lo := by
      let : Decidable (∀ i : SeedIndex,
          0 < (denominatorBounds (boundAt 0 (i,0)) (boundAt 0 (i,1))).lo) :=
        Fintype.decidableForallFintype
      exact (by decide : ∀ i : SeedIndex,
          0 < (denominatorBounds (boundAt 0 (i,0)) (boundAt 0 (i,1))).lo) i
    exact (Expr.enclose_sound (x := arg center i) (y := arg center i) (boundAt_center (i,0)) (boundAt_center (i,1))
      (boundAt_center (i,0)) (boundAt_center (i,1)) hd (exprAt k)).1
  simpa only [centerBounds, equations, target, sub_eq_add_neg] using
    Bounds.add_sound (Bounds.total_sound h) (Bounds.neg_sound (Bounds.frac_sound _ _ (targetDen_pos k)))

private def roundedJacobianData : Fin 20 → Fin 20 → ℤ × ℤ := ![
  ![(-339209219786, -339209219783), (2628653646979, 2628653646982), (953454176231, 953454176234), (-1617601989696, -1617601989693), (-662671388111, -662671388108), (1482558530085, 1482558530088), (575544593373, 575544593376), (-2830724774404, -2830724774401), (13231348238, 13231348241), (346552928939, 346552928942), (281531082523, 281531082526), (725593560842, 725593560845), (-64556760775, -64556760772), (342275800581, 342275800584), (147499750964, 147499750967), (2475962536399, 2475962536402), (51156286699, 51156286702), (-1830565903444, -1830565903441), (1651057121816, 1651057121819), (663152530972, 663152530975)],
  ![(-251889818242, -251889818239), (1951984352825, 1951984352828), (503482682911, 503482682914), (-854193740989, -854193740986), (-233790172965, -233790172962), (523045994434, 523045994437), (632425840989, 632425840992), (-3110486166798, -3110486166795), (224904330, 224904333), (5890651003, 5890651006), (25532354343, 25532354346), (65804854437, 65804854440), (-1173422197, -1173422194), (6221409135, 6221409138), (244710540156, 244710540159), (4107763746906, 4107763746909), (17305648857, 17305648860), (-619261732644, -619261732641), (2273073904433, 2273073904436), (912987620413, 912987620416)],
  ![(-140286164481, -140286164478), (1087127696925, 1087127696928), (199402460792, 199402460795), (-338300282669, -338300282666), (-61860802303, -61860802300), (138397796819, 138397796822), (521196509735, 521196509738), (-2563422347165, -2563422347162), (2867164, 2867167), (75096253, 75096256), (1736667348, 1736667351), (4475934359, 4475934362), (-15996618, -15996615), (84813031, 84813034), (304491607979, 304491607982), (5111261606043, 5111261606046), (4390743078, 4390743081), (-157117435433, -157117435430), (2347071267285, 2347071267288), (942708904923, 942708904926)],
  ![(-69449088079, -69449088076), (538185839319, 538185839322), (70197875221, 70197875224), (-119095626684, -119095626681), (-14549642483, -14549642480), (32551121049, 32551121052), (381804346452, 381804346455), (-1877844106126, -1877844106123), (32489, 32492), (850981, 850984), (105000142, 105000145), (270618175, 270618178), (-193844, -193841), (1027740, 1027743), (336779352166, 336779352169), (5653250622762, 5653250622765), (990228999, 990229002), (-35434148211, -35434148208), (2154202249785, 2154202249788), (865242428803, 865242428806)],
  ![(-32232168882, -32232168879), (249778612539, 249778612542), (23168008116, 23168008119), (-39306153315, -39306153312), (-3208192151, -3208192148), (7177513202, 7177513205), (262211366502, 262211366505), (-1289645007245, -1289645007242), (344, 347), (9039, 9042), (5951608, 5951611), (15339156, 15339159), (-2204, -2201), (11674, 11677), (349210153929, 349210153932), (5861916734140, 5861916734143), (209365216, 209365219), (-7491881328, -7491881325), (1853608233081, 1853608233084), (744507851943, 744507851946)],
  ![(-2588045564861, -2588045564858), (1009906121291, 1009906121294), (864135732281, 864135732284), (4439280438983, 4439280438986), (265794578718, 265794578721), (3322333823687, 3322333823690), (-1662370984911, -1662370984908), (1708836277600, 1708836277603), (-3182131439436, -3182131439433), (262164347765, 262164347768), (181038515087, 181038515090), (-1722320827244, -1722320827241), (-1885549661853, -1885549661850), (-607723465817, -607723465814), (-953896742108, -953896742105), (-300007109885, -300007109882), (-3486767198421, -3486767198418), (70413693781, 70413693784), (1315932635512, 1315932635515), (-1392356972073, -1392356972070)],
  ![(-589848091155, -589848091152), (-625809593059, -625809593056), (-493961317190, -493961317187), (-808341233268, -808341233265), (-570127227815, -570127227812), (-936316270639, -936316270636), (-712510014438, -712510014435), (-959550226281, -959550226278), (73030004283, 73030004286), (1019509119477, 1019509119480), (285157306671, 285157306674), (-563674975238, -563674975235), (-247794333209, -247794333206), (502276914274, 502276914277), (112543168569, 112543168572), (-743384200020, -743384200017), (-131102673279, -131102673276), (364693894641, 364693894644), (211645444966, 211645444969), (1214525804314, 1214525804317)],
  ![(-857278961714, -857278961711), (-428143491344, -428143491341), (640412185334, 640412185337), (472689790196, 472689790199), (502002547153, 502002547156), (-432148224650, -432148224647), (-765382736142, -765382736139), (211196505286, 211196505289), (-24473785603, -24473785600), (69564471348, 69564471351), (265346548561, 265346548564), (584623502876, 584623502879), (34559090267, 34559090270), (-279609542388, -279609542385), (-788132912637, -788132912634), (-195958219581, -195958219578), (-584167164785, -584167164782), (-188539431531, -188539431528), (683160926942, 683160926945), (-1047898544256, -1047898544253)],
  ![(-266012199293, -266012199290), (131922367187, 131922367190), (-280375080, -280375077), (-434219823217, -434219823214), (-53178983472, -53178983469), (-271192027458, -271192027455), (-430718939958, -430718939955), (-334121246717, -334121246714), (1302366496, 1302366499), (26519428882, 26519428885), (6379322526, 6379322529), (-42444857863, -42444857860), (-4298571906, -4298571903), (15415482491, 15415482494), (98559259192, 98559259195), (-529345402848, -529345402845), (-31278001254, -31278001251), (387413587584, 387413587587), (58792703537, 58792703540), (801139544546, 801139544549)],
  ![(-279819968661, -279819968658), (-457152290046, -457152290043), (277936288240, 277936288243), (-59863066555, -59863066552), (168835578295, 168835578298), (-255842372522, -255842372519), (-339227410741, -339227410738), (-283755088559, -283755088556), (-186150919, -186150916), (1163509146, 1163509149), (23692307136, 23692307139), (56561595516, 56561595519), (783907697, 783907700), (-5032153610, -5032153607), (-651164352403, -651164352400), (-118665687338, -118665687335), (-97861393697, -97861393694), (-65795497708, -65795497705), (316976343508, 316976343511), (-782910821624, -782910821621)],
  ![(-116221061965, -116221061962), (184234507640, 184234507643), (34287125917, 34287125920), (-172943551269, -172943551266), (-1020940164, -1020940161), (-66541184506, -66541184503), (-258210881749, -258210881746), (-77495589412, -77495589409), (16862338, 16862341), (377132179, 377132182), (-7797855, -7797852), (-2690331157, -2690331154), (-57666299, -57666296), (238714355, 238714358), (86072503059, 86072503062), (-366678467612, -366678467609), (-6830181472, -6830181469), (120624166511, 120624166514), (-19346486346, -19346486343), (527453900967, 527453900970)],
  ![(-89607456000, -89607455997), (-280449740996, -280449740993), (102122914713, 102122914716), (-64563689944, -64563689941), (43944363374, 43944363377), (-76813970656, -76813970653), (-141717215140, -141717215137), (-375549836011, -375549836008), (-1396383, -1396380), (14752385, 14752388), (1603070423, 1603070426), (3927518431, 3927518434), (11394290, 11394293), (-68372472, -68372469), (-537990701214, -537990701211), (-62030839110, -62030839107), (-16392490377, -16392490374), (-16863832400, -16863832397), (112676210959, 112676210962), (-581314414080, -581314414077)],
  ![(-49631979747, -49631979744), (118622470525, 118622470528), (18125265380, 18125265383), (-61054410597, -61054410594), (1294576917, 1294576920), (-15037050161, -15037050158), (-153714410666, -153714410663), (15702338278, 15702338281), (192550, 192553), (4494889, 4494892), (-13824471, -13824468), (-156713149, -156713146), (-693129, -693126), (3065738, 3065741), (74978835826, 74978835829), (-244088603593, -244088603590), (-1415717163, -1415717160), (29722022283, 29722022286), (-54494105907, -54494105904), (346544337255, 346544337258)],
  ![(2760574157982, 2760574157985), (1882941779082, 1882941779085), (3043853906062, 3043853906065), (5049283523251, 5049283523254), (-2078685259457, -2078685259454), (-6110054393619, -6110054393616), (-1358758707733, -1358758707730), (32950641156, 32950641159), (-2434171621798, -2434171621795), (1225819460899, 1225819460902), (1431141139670, 1431141139673), (-4308505565386, -4308505565383), (5849448379093, 5849448379096), (2954850330663, 2954850330666), (-68672079226, -68672079223), (190215811709, 190215811712), (-1421281044831, -1421281044828), (-3760188352757, -3760188352754), (-228925709042, -228925709039), (944381251077, 944381251080)],
  ![(-356880141397, -356880141394), (662302850816, 662302850819), (-191258626495, -191258626492), (512849532726, 512849532729), (745099065386, 745099065389), (810909009122, 810909009125), (-139549870303, -139549870300), (-726425643421, -726425643418), (-299512324054, -299512324051), (423201716397, 423201716400), (512472957508, 512472957511), (-949510927640, -949510927637), (277306362581, 277306362584), (-842954393200, -842954393197), (-62467370967, -62467370964), (-52928294786, -52928294783), (1212145836184, 1212145836187), (54810429100, 54810429103), (-195610294071, -195610294068), (-181055281275, -181055281272)],
  ![(1045945249788, 1045945249791), (536594838311, 536594838314), (780088022630, 780088022633), (1373177631550, 1373177631553), (-621609436763, -621609436760), (-507471680922, -507471680919), (-723110517248, -723110517245), (-97045143984, -97045143981), (-32585613823, -32585613820), (-301206349644, -301206349641), (289667069969, 289667069972), (383934154645, 383934154648), (33180993592, 33180993595), (132790090879, 132790090882), (-57561474435, -57561474432), (147784598722, 147784598725), (-268516638704, -268516638701), (370016545412, 370016545415), (-147482586834, -147482586831), (654140848914, 654140848917)],
  ![(-103782210523, -103782210520), (23315794956, 23315794959), (62042027202, 62042027205), (-55524260595, -55524260592), (66339471143, 66339471146), (288679538848, 288679538851), (-96852609288, -96852609285), (-299848293631, -299848293628), (-2280621888, -2280621885), (10535210658, 10535210661), (11271083079, 11271083082), (-73899490678, -73899490675), (5797889600, 5797889603), (-25038893126, -25038893123), (-51596184355, -51596184352), (-40174131393, -40174131390), (203034765831, 203034765834), (80606140604, 80606140607), (-111211475261, -111211475258), (-115217879434, -115217879431)],
  ![(396135573246, 396135573249), (138889354516, 138889354519), (199740580687, 199740580690), (373125400593, 373125400596), (-154621330595, -154621330592), (11090057163, 11090057166), (-384424909669, -384424909666), (-116582527156, -116582527153), (-378060832, -378060829), (-5208400081, -5208400078), (23327478385, 23327478388), (43678622446, 43678622449), (119969676, 119969679), (2169609645, 2169609648), (-48243305582, -48243305579), (114292234933, 114292234936), (-50173592672, -50173592669), (232751778993, 232751778996), (-94567998940, -94567998937), (453083734667, 453083734670)],
  ![(-600747711020, -600747711017), (-2478768646094, -2478768646091), (2914864322800, 2914864322803), (1240615475645, 1240615475648), (3837395901237, 3837395901240), (7020794772589, 7020794772592), (-591619689040, -591619689037), (-443566105009, -443566105006), (7886152684589, 7886152684592), (-52067879843, -52067879840), (3448879582210, 3448879582213), (-7310101633158, -7310101633155), (-8548481502261, -8548481502258), (-5324610644887, -5324610644884), (9774606002, 9774606005), (16652259809, 16652259812), (5532672737223, 5532672737226), (-1356396388484, -1356396388481), (-26845475063, -26845475060), (-255707487938, -255707487935)],
  ![(747215783224, 747215783227), (11764886169, 11764886172), (446986765064, 446986765067), (1454922772886, 1454922772889), (-556286998292, -556286998289), (-153800548459, -153800548456), (86110207877, 86110207880), (-287935912981, -287935912978), (-312986787653, -312986787650), (-766121041488, -766121041485), (654736551939, 654736551942), (-1143798380654, -1143798380651), (-17585287385, -17585287382), (955002481826, 955002481829), (-5648810393, -5648810390), (8128598073, 8128598076), (593558187892, 593558187895), (471912133574, 471912133577), (58409480669, 58409480672), (-37620366352, -37620366349)]]

private def roundedCenterData : Fin 20 → ℤ × ℤ := ![(672041, 672044), (129014, 129017), (387310, 387313), (800926, 800929), (1148318, 1148321), (-2228530, -2228527), (-2225869, -2225866), (-381892, -381889), (-1037408, -1037405), (-194190, -194187), (-500603, -500600), (-47007, -47004), (-256704, -256701), (-1190255, -1190252), (-98788, -98785), (-216339, -216336), (-17226, -17223), (-138480, -138477), (-1826992, -1826989), (-460305, -460302)]
private def roundedJacobian (k : MomentIndex) (j : ParamIndex) : Bounds :=
  let a := roundedJacobianData k (finProdFinEquiv j)
  ⟨a.1 * 10^34, a.2 * 10^34⟩

private def roundedCenter (k : MomentIndex) : Bounds :=
  let a := roundedCenterData k
  ⟨a.1 * 10^5, a.2 * 10^5⟩

private def Bounds.Covers (wide fine : Bounds) : Prop := wide.lo ≤ fine.lo ∧ fine.hi ≤ wide.hi

private instance (a b : Bounds) : Decidable (a.Covers b) := by
  unfold Bounds.Covers
  infer_instance

private theorem Bounds.widen {wide fine : Bounds} {x : ℝ}
    (h : wide.Covers fine) (hx : fine.Holds x) : wide.Holds x := by
  exact ⟨(by exact_mod_cast h.1 : (wide.lo : ℝ) ≤ (fine.lo : ℝ)).trans hx.1,
    hx.2.trans (by exact_mod_cast h.2 : (fine.hi : ℝ) ≤ (wide.hi : ℝ))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem roundedJacobian_covers (k : MomentIndex) (j : ParamIndex) :
    (roundedJacobian k j).Covers (jacobianInterval k j) := by
  rcases j with ⟨i,b⟩
  fin_cases k <;> fin_cases i <;> fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem roundedCenter_covers (k : MomentIndex) :
    (roundedCenter k).Covers (centerBounds k) := by
  fin_cases k <;> decide +kernel

private theorem roundedJacobian_sound {x y : Params} (hx : x ∈ box) (hy : y ∈ box)
    (k : MomentIndex) (j : ParamIndex) : (roundedJacobian k j).Holds (divided x y k j) :=
  Bounds.widen (roundedJacobian_covers k j) (jacobianInterval_sound hx hy k j)

private theorem roundedCenter_sound (k : MomentIndex) : (roundedCenter k).Holds (equations center k) :=
  Bounds.widen (roundedCenter_covers k) (centerBounds_sound k)

private def resLeft (i j : ParamIndex) : Bounds :=
  (Bounds.num (if i = j then 1 else 0)).add
    (Bounds.total (fun k : MomentIndex => (intervalPre i k).mul (roundedJacobian k j))).neg

private def stepCenter (i : ParamIndex) : Bounds :=
  Bounds.total (fun k : MomentIndex => (intervalPre i k).mul (roundedCenter k))

private noncomputable def preMatrix : Matrix ParamIndex MomentIndex ℝ := pre
private noncomputable def diffMatrix (x y : Params) : Matrix MomentIndex ParamIndex ℝ := divided x y

private noncomputable def leftMatrix (x y : Params) : Matrix ParamIndex ParamIndex ℝ :=
  1 - preMatrix * diffMatrix x y
private theorem identity_sound {ι : Type*} [DecidableEq ι] (i j : ι) :
    (Bounds.num (if i = j then 1 else 0)).Holds ((1 : Matrix ι ι ℝ) i j) := by
  by_cases h : i = j
  · simpa only [Matrix.one_apply, h, if_true, Int.cast_one] using Bounds.num_sound 1
  · simpa only [Matrix.one_apply, h, if_false, Int.cast_zero] using Bounds.num_sound 0

private theorem resLeft_sound {x y : Params} (hx : x ∈ box) (hy : y ∈ box) (i j : ParamIndex) :
    (resLeft i j).Holds (leftMatrix x y i j) := by
  simp only [leftMatrix, Matrix.sub_apply, Matrix.mul_apply, sub_eq_add_neg]
  exact Bounds.add_sound (identity_sound i j) (Bounds.neg_sound (Bounds.total_sound fun k =>
    Bounds.mul_sound (intervalPre_sound i k) (roundedJacobian_sound hx hy k j)))

private theorem stepCenter_sound (i : ParamIndex) :
    (stepCenter i).Holds ((preMatrix *ᵥ equations center) i) := by
  exact Bounds.total_sound fun k => Bounds.mul_sound (intervalPre_sound i k) (roundedCenter_sound k)

private theorem row_bound {ι κ : Type*} [Fintype κ] {a : Matrix ι κ ℝ} {bounds : ι → κ → Bounds}
    {s : ℤ} {c : ℝ} (hs : (s : ℝ) ≤ realScale*c)
    (h : ∀ i j, (bounds i j).Holds (a i j))
    (hnum : ∀ i, (∑ j, (bounds i j).absolute) ≤ s) (i : ι) :
    (∑ j, |a i j|) ≤ c := by
  apply le_of_mul_le_mul_left _ realScale_pos
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun j _ => Bounds.absolute_sound (h i j)).trans
    (by exact (by exact_mod_cast hnum i : (∑ j, ((bounds i j).absolute : ℝ)) ≤ (s : ℝ)).trans hs)

private theorem matrix_norm_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i, (∑ j, |A i j|) ≤ c) (x : κ → ℝ) :
    ‖A *ᵥ x‖ ≤ c * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg x))).2
  intro i
  change ‖∑ j, A i j * x j‖ ≤ c * ‖x‖
  calc
    _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |A i j| * ‖x‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).1 le_rfl j) (abs_nonneg _)
    _ ≤ c * ‖x‖ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hA i) (norm_nonneg x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkLeft : ∀ i : ParamIndex, (∑ j : ParamIndex, (resLeft i j).absolute) ≤ scale / 2 := by
  intro i
  rcases i with ⟨i,b⟩
  fin_cases i <;> fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkCenter : ∀ i : ParamIndex, (stepCenter i).absolute ≤ scaledRadius / 2 := by
  intro i
  rcases i with ⟨i,b⟩
  fin_cases i <;> fin_cases b <;> decide +kernel

private noncomputable def iteration (x : Params) : Params := x - preMatrix *ᵥ equations x

private theorem difference_vector (x y : Params) : diffMatrix x y *ᵥ (x-y) = equations x - equations y := by
  funext k
  exact (equations_difference x y k).symm

private theorem iteration_difference (x y : Params) :
    iteration x - iteration y = leftMatrix x y *ᵥ (x-y) := by
  rw [leftMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    difference_vector, Matrix.mulVec_sub]
  unfold iteration
  abel

private theorem inside_center : center ∈ box := Metric.mem_closedBall_self radius_pos.le

private theorem iteration_contracts {x y : Params} (hx : x ∈ box) (hy : y ∈ box) :
    dist (iteration x) (iteration y) ≤ (1/2 : ℝ) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, iteration_difference]
  apply matrix_norm_bound (by norm_num)
  exact row_bound (by norm_num [realScale, scale]) (resLeft_sound hx hy) checkLeft

private theorem iteration_center : dist (iteration center) center ≤ radius / 2 := by
  rw [dist_eq_norm]
  have he : iteration center - center = -(preMatrix *ᵥ equations center) := by unfold iteration; abel
  rw [he, norm_neg]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg radius_pos.le (by norm_num))).2 fun i => ?_
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ realScale_pos
  refine (Bounds.absolute_sound (stepCenter_sound i)).trans ?_
  calc
    _ ≤ ((scaledRadius / 2 : ℤ) : ℝ) := by exact_mod_cast checkCenter i
    _ = _ := by rw [← mul_div_assoc, radius_scaled]; norm_num

private theorem iteration_maps : MapsTo iteration box box := by
  intro x hx
  apply Metric.mem_closedBall.2
  calc
    dist (iteration x) center ≤ dist (iteration x) (iteration center) + dist (iteration center) center :=
      dist_triangle ..
    _ ≤ (1/2 : ℝ) * dist x center + radius / 2 := by
      exact add_le_add (iteration_contracts hx inside_center) iteration_center
    _ ≤ radius := by linarith [Metric.mem_closedBall.1 hx]

private theorem preMatrix_injective : Function.Injective (fun v => preMatrix *ᵥ v) := by
  let J := Matrix.mulVecLin (diffMatrix center center)
  let P := Matrix.mulVecLin preMatrix
  have hPJ : Function.Injective (P.comp J) := by
    rw [← LinearMap.ker_eq_bot]
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hzero : preMatrix *ᵥ (diffMatrix center center *ᵥ v) = 0 := hv
    have heq : leftMatrix center center *ᵥ v = v := by
      rw [leftMatrix, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hzero, sub_zero]
    have h := matrix_norm_bound (A := leftMatrix center center) (c := 1/2) (by norm_num)
      (row_bound (by norm_num [realScale, scale]) (resLeft_sound inside_center inside_center) checkLeft) v
    rw [heq] at h
    exact norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
  have hsPJ := LinearMap.surjective_of_injective hPJ
  have hsP : Function.Surjective P := by
    intro x
    obtain ⟨y, hy⟩ := hsPJ x
    exact ⟨J y, hy⟩
  let reindex : Params ≃ₗ[ℝ] Values :=
    LinearEquiv.piCongrLeft' ℝ (fun _ : ParamIndex => ℝ) finProdFinEquiv
  have hp := (LinearMap.injective_iff_surjective
    (f := P.comp reindex.toLinearMap)).2 (hsP.comp reindex.surjective)
  intro a b hab
  change P a = P b at hab
  have he : (P.comp reindex.toLinearMap) (reindex.symm a) =
      (P.comp reindex.toLinearMap) (reindex.symm b) := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hab
  exact reindex.symm.injective (hp he)

private theorem existsParameters : ∃ x ∈ box, equations x = 0 := by
  have hcomplete : IsComplete box := Metric.isClosed_closedBall.isComplete
  have hcontract : ContractingWith (1/2 : ℝ≥0) (iteration_maps.restrict iteration box box) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    exact iteration_contracts x.property y.property
  obtain ⟨x, hx, hfix, _, _⟩ := ContractingWith.exists_fixedPoint' hcomplete iteration_maps hcontract
    inside_center (edist_ne_top _ _)
  refine ⟨x, hx, preMatrix_injective ?_⟩
  have he : iteration x = x := hfix
  rw [iteration] at he
  change preMatrix *ᵥ equations x = preMatrix *ᵥ (0 : Values)
  rw [Matrix.mulVec_zero]
  exact sub_eq_self.mp he


open Complex

private noncomputable def height (t : ℝ × ℝ) : ℝ := zExpression.eval t

private noncomputable def liftPair (a : Expr × Expr) (t : ℝ × ℝ) : ℂ :=
  ⟨a.1.eval t, Real.sqrt 3 * a.2.eval t⟩

private noncomputable def horizontal (t : ℝ × ℝ) : ℂ := liftPair wExpression t

private theorem liftPair_mul (a b : Expr × Expr) (t : ℝ × ℝ) :
    liftPair (cmul a b) t = liftPair a t * liftPair b t := by
  apply Complex.ext
  · change a.1.eval t * b.1.eval t - ((3 : ℤ) : ℝ) * a.2.eval t * b.2.eval t =
      a.1.eval t * b.1.eval t - (Real.sqrt 3 * a.2.eval t) * (Real.sqrt 3 * b.2.eval t)
    push_cast
    have hs : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) :=
      Real.mul_self_sqrt (by norm_num)
    calc
      _ = a.1.eval t * b.1.eval t -
          (Real.sqrt 3 * Real.sqrt 3) * a.2.eval t * b.2.eval t := by rw [hs]
      _ = _ := by ring
  · change Real.sqrt 3 * (a.1.eval t * b.2.eval t + a.2.eval t * b.1.eval t) =
      a.1.eval t * (Real.sqrt 3 * b.2.eval t) + (Real.sqrt 3 * a.2.eval t) * b.1.eval t
    ring

private theorem liftPair_wpow3 (t : ℝ × ℝ) (m : ℕ) (hm : m ≤ 3) :
    liftPair (wpow3 m) t = horizontal t ^ (3*m) := by
  interval_cases m
  · apply Complex.ext <;> norm_num [wpow3, liftPair, Expr.eval]
  all_goals simp only [wpow3, liftPair_mul, horizontal] <;> ring

private theorem eval_expression_pow (e : Expr) (t : ℝ × ℝ) (n : ℕ) :
    (e ^ n).eval t = e.eval t ^ n := by
  induction n with
  | zero => change ((1 : ℤ) : ℝ) = _; simp
  | succ n ih =>
    change e.eval t * (e ^ n).eval t = _
    rw [ih, pow_succ, mul_comm]

private theorem height_horizontal_normSq (t : ℝ × ℝ) :
    Complex.normSq (horizontal t) + height t ^ 2 = 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hd : denominator t ≠ 0 := (denominator_pos t).ne'
  have hv : (horizontal t).re = 2 * t.1 * (denominator t)⁻¹ := by
    change (((2 : ℤ) : ℝ) * t.1 * (denominator t)⁻¹) = _
    norm_num
  have hw : (horizontal t).im = Real.sqrt 3 * (2 * t.2 * (denominator t)⁻¹) := by
    change Real.sqrt 3 * (((2 : ℤ) : ℝ) * t.2 * (denominator t)⁻¹) = _
    norm_num
  have hz : height t = 2 * (denominator t)⁻¹ - 1 := by
    change ((2 : ℤ) : ℝ) * (denominator t)⁻¹ + -((1 : ℤ) : ℝ) = _
    norm_num [sub_eq_add_neg]
  rw [Complex.normSq_apply, hv, hw, hz]
  change
    (2 * t.1 * (denominator t)⁻¹) * (2 * t.1 * (denominator t)⁻¹) +
      (Real.sqrt 3 * (2 * t.2 * (denominator t)⁻¹)) *
      (Real.sqrt 3 * (2 * t.2 * (denominator t)⁻¹)) +
      (2 * (denominator t)⁻¹ - 1) ^ 2 = 1
  rw [show (Real.sqrt 3 * (2 * t.2 * (denominator t)⁻¹)) *
      (Real.sqrt 3 * (2 * t.2 * (denominator t)⁻¹)) =
      (Real.sqrt 3 * Real.sqrt 3) * (2 * t.2 * (denominator t)⁻¹)^2 by ring, hs]
  field_simp
  simp only [denominator]
  ring

private def rawZBounds (i : SeedIndex) : Bounds :=
  (zExpression.enclose (boundAt scaledRadius (i,0)) (boundAt scaledRadius (i,1))).val

private theorem rawZBounds_sound {x : Params} (hx : x ∈ box) (i : SeedIndex) :
    (rawZBounds i).Holds (height (arg x i)) :=
  (Expr.enclose_sound (x := arg x i) (y := arg x i)
    (boundAt_box hx (i,0)) (boundAt_box hx (i,1))
    (boundAt_box hx (i,0)) (boundAt_box hx (i,1)) (denomBox_pos i) zExpression).1

private def roundedHeightData : Fin 10 → ℤ × ℤ := ![(609334, 609337), (513838, 513841), (419998, 420001), (741224, 741227), (92188, 92191), (212943, 212946), (95331, 95334), (910783, 910786), (411271, 411274), (829679, 829682)]

private def zBounds (i : SeedIndex) : Bounds :=
  let a := roundedHeightData i
  ⟨a.1 * 10^40, a.2 * 10^40⟩

set_option maxHeartbeats 0 in
private theorem zBounds_covers (i : SeedIndex) : (zBounds i).Covers (rawZBounds i) := by
  fin_cases i <;> decide +kernel

private theorem zBounds_sound {x : Params} (hx : x ∈ box) (i : SeedIndex) :
    (zBounds i).Holds (height (arg x i)) :=
  Bounds.widen (zBounds_covers i) (rawZBounds_sound hx i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zBounds_positive : ∀ i : SeedIndex, 0 < (zBounds i).lo ∧ (zBounds i).hi < scale := by
  let : Decidable (∀ i : SeedIndex, 0 < (zBounds i).lo ∧ (zBounds i).hi < scale) :=
    Fintype.decidableForallFintype
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zBounds_separated : ∀ i j : SeedIndex, i ≠ j →
    (zBounds i).hi < (zBounds j).lo ∨ (zBounds j).hi < (zBounds i).lo := by
  let _ (i : SeedIndex) : Decidable (∀ j : SeedIndex, i ≠ j →
      (zBounds i).hi < (zBounds j).lo ∨ (zBounds j).hi < (zBounds i).lo) :=
    Fintype.decidableForallFintype
  let : Decidable (∀ i j : SeedIndex, i ≠ j →
      (zBounds i).hi < (zBounds j).lo ∨ (zBounds j).hi < (zBounds i).lo) :=
    Fintype.decidableForallFintype
  decide

private theorem height_unit {x : Params} (hx : x ∈ box) (i : SeedIndex) :
    0 < height (arg x i) ∧ height (arg x i) < 1 := by
  obtain ⟨lo, hi⟩ := zBounds_sound hx i
  have hlo : (0 : ℝ) < ((zBounds i).lo : ℝ) := by exact_mod_cast (zBounds_positive i).1
  have hhi : ((zBounds i).hi : ℝ) < realScale := by exact_mod_cast (zBounds_positive i).2
  exact ⟨pos_of_mul_pos_right (hlo.trans_le lo) realScale_pos.le,
    (mul_lt_mul_iff_right₀ realScale_pos).mp (by simpa [mul_comm (height (arg x i))] using hi.trans_lt hhi)⟩

private theorem height_injective {x : Params} (hx : x ∈ box) :
    Function.Injective (fun i => height (arg x i)) := by
  intro i j he
  by_contra hne
  obtain ⟨li, ui⟩ := zBounds_sound hx i
  obtain ⟨lj, uj⟩ := zBounds_sound hx j
  change height (arg x i) = height (arg x j) at he
  rw [he] at li ui
  rcases zBounds_separated i j hne with h | h
  · have h' : ((zBounds i).hi : ℝ) < ((zBounds j).lo : ℝ) := by exact_mod_cast h
    exact h'.not_ge (lj.trans ui)
  · have h' : ((zBounds j).hi : ℝ) < ((zBounds i).lo : ℝ) := by exact_mod_cast h
    exact h'.not_ge (li.trans uj)

private theorem horizontal_ne_zero {x : Params} (hx : x ∈ box) (i : SeedIndex) :
    horizontal (arg x i) ≠ 0 := by
  intro h
  have he := height_horizontal_normSq (arg x i)
  rw [h, Complex.normSq_zero, zero_add] at he
  rcases height_unit hx i with ⟨hpos,hlt⟩
  nlinarith only [he, mul_pos (show 0 < 1 - height (arg x i) by linarith)
    (show 0 < 1 + height (arg x i) by linarith)]

private noncomputable def phase : ℂ := ⟨-1/2, Real.sqrt 3/2⟩

private theorem phase_normSq : phase.normSq = 1 := by
  have hs : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [phase, Complex.normSq_mk]
  nlinarith only [hs]

private theorem phase_cube : phase ^ 3 = 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;>
    simp only [pow_succ, pow_zero, one_mul, phase, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im] <;>
    nlinarith only [hs, congrArg (· * Real.sqrt 3) hs]

private theorem phase_power_injective : Function.Injective (fun r : Fin 3 => phase ^ r.val) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h01 : phase ^ (0 : ℕ) ≠ phase ^ (1 : ℕ) := by
    intro h
    have he := congrArg Complex.re h
    norm_num [phase] at he
  have h02 : phase ^ (0 : ℕ) ≠ phase ^ (2 : ℕ) := by
    intro h
    have he := congrArg Complex.re h
    norm_num [phase, pow_succ, Complex.mul_re] at he
    nlinarith [he]
  have h12 : phase ^ (1 : ℕ) ≠ phase ^ (2 : ℕ) := by
    intro h
    have he := congrArg Complex.im h
    norm_num [phase, pow_succ, Complex.mul_im] at he
    linarith only [hs,he]
  intro a b h
  fin_cases a <;> fin_cases b <;> try rfl
  · exact (h01 h).elim
  · exact (h02 h).elim
  · exact (h01 h.symm).elim
  · exact (h12 h).elim
  · exact (h02 h.symm).elim
  · exact (h12 h.symm).elim


private def sign (s : Fin 2) : ℝ := if s = 0 then 1 else -1

@[simp] private theorem sign_zero : sign (0 : Fin 2) = 1 := rfl
@[simp] private theorem sign_one : sign (1 : Fin 2) = -1 := rfl

private theorem sign_sq (s : Fin 2) : sign s ^ 2 = 1 := by
  fin_cases s <;> norm_num [sign, Fin.ext_iff]

private noncomputable def signedHorizontal (s : Fin 2) (w : ℂ) : ℂ :=
  if s = 0 then w else star w

@[simp] private theorem signedHorizontal_zero (w : ℂ) : signedHorizontal 0 w = w := rfl
@[simp] private theorem signedHorizontal_one (w : ℂ) : signedHorizontal 1 w = star w := rfl

private theorem signedHorizontal_normSq (s : Fin 2) (w : ℂ) :
    (signedHorizontal s w).normSq = w.normSq := by
  by_cases hs : s = 0 <;> simp [signedHorizontal, hs, Complex.normSq_conj]

private theorem signedHorizontal_nonzero (s : Fin 2) {w : ℂ} (h : w ≠ 0) :
    signedHorizontal s w ≠ 0 := by
  intro he
  apply h
  apply Complex.normSq_eq_zero.mp
  rw [← signedHorizontal_normSq s, he, Complex.normSq_zero]

private noncomputable def spherePoint (w : ℂ) (z : ℝ) (hn : w.normSq + z^2 = 1) : S2 := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![w.im, w.re, z]
  refine ⟨x, ?_⟩
  have hn' : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [x, Fin.sum_univ_three]
    rw [Complex.normSq_apply] at hn
    nlinarith only [hn]
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith only [hn', norm_nonneg x]

private def vheight (p : S2) : ℝ := p.val 2
private def vhorizontal (p : S2) : ℂ := ⟨p.val 1, p.val 0⟩

@[simp] private theorem spherePoint_height (w : ℂ) (z : ℝ) (h) :
    vheight (spherePoint w z h) = z := rfl

@[simp] private theorem spherePoint_horizontal (w : ℂ) (z : ℝ) (h) :
    vhorizontal (spherePoint w z h) = w := by
  apply Complex.ext <;> rfl

private noncomputable def orbitPoint (x : Params) (i : SeedIndex) (s : Fin 2) (r : Fin 3) : S2 :=
  spherePoint ((phase ^ r.val) * signedHorizontal s (horizontal (arg x i))) (sign s * height (arg x i))
    (by rw [Complex.normSq_mul, map_pow, phase_normSq, one_pow, one_mul,
      signedHorizontal_normSq, mul_pow, sign_sq, one_mul]
        exact height_horizontal_normSq (arg x i))

private noncomputable def pole (s : Fin 2) : S2 :=
  spherePoint 0 (sign s) (by rw [Complex.normSq_zero, zero_add, sign_sq])

private abbrev PointIndex := Fin 2 ⊕ (SeedIndex × Fin 2 × Fin 3)

private noncomputable def pointFamily (x : Params) : PointIndex → S2
  | .inl s => pole s
  | .inr (i,s,r) => orbitPoint x i s r

private theorem sign_injective {s t : Fin 2} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : sign s * a = sign t * b) : s = t := by
  fin_cases s <;> fin_cases t <;> try rfl
  · change 1*a = (-1)*b at he
    linarith only [ha,hb,he]
  · change (-1)*a = 1*b at he
    linarith only [ha,hb,he]

private theorem pointFamily_injective {x : Params} (hx : x ∈ box) :
    Function.Injective (pointFamily x) := by
  intro a b he
  cases a with
  | inl s =>
    cases b with
    | inl t =>
      apply congrArg Sum.inl
      have hh := congrArg vheight he
      simp only [pointFamily, pole, spherePoint_height] at hh
      exact sign_injective (a := 1) (b := 1) (by norm_num) (by norm_num) (by simpa using hh)
    | inr q =>
      obtain ⟨i,t,r⟩ := q
      have hh := congrArg vheight he
      simp only [pointFamily, pole, orbitPoint, spherePoint_height] at hh
      have ht := height_unit hx i
      fin_cases s <;> fin_cases t <;> norm_num [sign, Fin.ext_iff] at hh <;> linarith only [ht.1, ht.2,hh]
  | inr q =>
    obtain ⟨i,s,r⟩ := q
    cases b with
    | inl t =>
      have hh := congrArg vheight he
      simp only [pointFamily, pole, orbitPoint, spherePoint_height] at hh
      have hi := height_unit hx i
      fin_cases s <;> fin_cases t <;> norm_num [sign, Fin.ext_iff] at hh <;> linarith only [hi.1,hi.2,hh]
    | inr q =>
      obtain ⟨j,t,r'⟩ := q
      have hh := congrArg vheight he
      simp only [pointFamily, orbitPoint, spherePoint_height] at hh
      have hst : s = t := sign_injective (height_unit hx i).1 (height_unit hx j).1 hh
      subst t
      have hs : sign s ≠ 0 := by fin_cases s <;> norm_num [sign, Fin.ext_iff]
      have hij := height_injective hx (mul_left_cancel₀ hs hh)
      subst j
      have hw := congrArg vhorizontal he
      simp only [pointFamily, orbitPoint, spherePoint_horizontal] at hw
      have hr : r = r' := phase_power_injective
        (mul_right_cancel₀ (signedHorizontal_nonzero s (horizontal_ne_zero hx i)) hw)
      subst r'
      rfl

private noncomputable def designSet {x : Params} (hx : x ∈ box) : Finset S2 :=
  Finset.univ.map ⟨pointFamily x, pointFamily_injective hx⟩

private theorem designSet_card {x : Params} (hx : x ∈ box) : (designSet hx).card = 62 := by
  simp only [designSet, Finset.card_map, Finset.card_univ]
  decide



private def horizontalOf (p : OMA.SphereDesign62.E) : ℂ := ⟨p 1, p 0⟩

private noncomputable def rotateVector (c : ℂ) :
    OMA.SphereDesign62.E →ₗ[ℝ] OMA.SphereDesign62.E where
  toFun p := WithLp.toLp 2 ![(c * horizontalOf p).im,(c * horizontalOf p).re,p 2]
  map_add' p q := by
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp [horizontalOf, PiLp.toLp_apply, Complex.mul_re, Complex.mul_im] <;> ring
  map_smul' r p := by
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp [horizontalOf, PiLp.toLp_apply, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring

@[simp] private theorem rotateVector_horizontal (c : ℂ) (p : OMA.SphereDesign62.E) :
    horizontalOf (rotateVector c p) = c * horizontalOf p := by
  apply Complex.ext <;> rfl

@[simp] private theorem rotateVector_height (c : ℂ) (p : OMA.SphereDesign62.E) :
    rotateVector c p 2 = p 2 := rfl

private theorem norm_formula (p : OMA.SphereDesign62.E) :
    ‖p‖ ^ 2 = (horizontalOf p).normSq + p 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  dsimp [horizontalOf, Complex.normSq_apply]
  ring

private noncomputable def rotateIsometry (c : ℂ) (hc : c.normSq = 1) :
    OMA.SphereDesign62.E →ₗᵢ[ℝ] OMA.SphereDesign62.E where
  toLinearMap := rotateVector c
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [norm_formula, norm_formula, rotateVector_horizontal, rotateVector_height,
      Complex.normSq_mul, hc, one_mul]

private noncomputable def rotateIso (c : ℂ) (hc : c.normSq = 1) :
    OMA.SphereDesign62.E ≃ₗᵢ[ℝ] OMA.SphereDesign62.E :=
  LinearIsometryEquiv.ofSurjective (rotateIsometry c hc)
    (LinearMap.surjective_of_injective (rotateIsometry c hc).injective)

private theorem angular_average (a d : ℕ) (hd : 0 < d) (q : ℂ) :
    OMA.SphereDesign62.sphereAverage
      (fun p => (vheight p)^a * ((vhorizontal p)^d * q).re) = 0 := by
  let t : ℝ := Real.pi / d
  let c : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hc : c.normSq = 1 := by
    simp [c, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  have hcd : c ^ d = -1 := by
    dsimp only [c]
    rw [← Complex.exp_nat_mul]
    have htd : (d : ℂ) * (t : ℂ) = (Real.pi : ℂ) := by
      norm_cast
      have hdn : (d : ℝ) ≠ 0 := by positivity
      dsimp [t]
      field_simp
    rw [← mul_assoc, htd, Complex.exp_pi_mul_I]
  let f : S2 → ℝ := fun p => (vheight p)^a * (vhorizontal p ^ d * q).re
  have hs : ∀ p, f (OMA.SphereDesign62.sphereIso (rotateIso c hc) p) = (-1 : ℝ) * f p := by
    intro p
    change p.val 2 ^ a * (((c * vhorizontal p)^d) * q).re = _
    simp only [mul_pow, hcd, neg_one_mul, neg_mul, Complex.neg_re, neg_mul_comm, one_mul, f, vheight, mul_neg]
  have he := OMA.SphereDesign62.sphereAverage_comp (rotateIso c hc) f
  simp_rw [hs] at he
  rw [OMA.SphereDesign62.sphereAverage_const_mul] at he
  change OMA.SphereDesign62.sphereAverage f = 0
  linarith



private noncomputable def finiteAverage (x : Params) (f : S2 → ℝ) : ℝ :=
  (62 : ℝ)⁻¹ * ∑ p : PointIndex, f (pointFamily x p)

private theorem finiteAverage_eq {x : Params} (hx : x ∈ box) (f : S2 → ℝ) :
    finiteAverage x f = ((designSet hx).card : ℝ)⁻¹ * ∑ p ∈ designSet hx, f p := by
  rw [designSet_card hx]
  simp [finiteAverage, designSet, Finset.sum_map]

private noncomputable def angular (a d : ℕ) (q : ℂ) (p : S2) : ℝ :=
  vheight p ^ a * ((vhorizontal p)^d * q).re

private instance (a : ℕ × ℕ) : Decidable (∃ k : MomentIndex, momentIndex k = a) :=
  Fintype.decidableExistsFintype

private theorem findMoment (m a : ℕ)
    (h : (m = 0 ∧ a % 2 = 0 ∧ 0 < a ∧ a ≤ 10) ∨ (0 < m ∧ 3*m+a ≤ 10)) :
    ∃ k : MomentIndex, momentIndex k = (m, a) := by
  have hm : m ≤ 3 := by omega
  have ha : a ≤ 10 := by omega
  interval_cases m <;> interval_cases a <;> first | omega | decide


private theorem sum_expression {x : Params} (hx : equations x = 0) (k : MomentIndex) :
    (∑ i : SeedIndex, (exprAt k).eval (arg x i)) = target k := by
  exact sub_eq_zero.mp (congrFun hx k)

private theorem sum_vertical {x : Params} (hx : equations x = 0) {a : ℕ}
    (ha : 0 < a) (he : a % 2 = 0) (hk : a ≤ 10) :
    (∑ i : SeedIndex, height (arg x i) ^ a) = (60 - 2*(a : ℝ))/(6*((a : ℝ)+1)) := by
  obtain ⟨k,hk'⟩ := findMoment 0 a (Or.inl ⟨rfl,he,ha,hk⟩)
  have h := sum_expression hx k
  simp [exprAt, hk', moment, he, height, wpow3, Expr.eval, eval_expression_pow,
    target, targetNum, targetDen] at h
  exact h

private theorem sum_angular_even {x : Params} (hx : equations x = 0) {m a : ℕ}
    (hm : 0 < m) (ha : 3*m+a ≤ 10) (he : a % 2 = 0) :
    (∑ i : SeedIndex, height (arg x i) ^ a * (horizontal (arg x i) ^ (3*m)).re) = 0 := by
  obtain ⟨k,hk⟩ := findMoment m a (Or.inr ⟨hm,ha⟩)
  have hw (t : ℝ × ℝ) : (horizontal t ^ (3*m)).re = (wpow3 m).1.eval t :=
    (congrArg Complex.re (liftPair_wpow3 t m (by omega))).symm
  have h := sum_expression hx k
  simpa [exprAt, hk, moment, he, height, Expr.eval, eval_expression_pow,
    target, targetNum, targetDen, hm.ne', hw] using h

private theorem sum_angular_odd {x : Params} (hx : equations x = 0) {m a : ℕ}
    (hm : 0 < m) (ha : 3*m+a ≤ 10) (he : a % 2 ≠ 0) :
    (∑ i : SeedIndex, height (arg x i) ^ a * (horizontal (arg x i) ^ (3*m)).im) = 0 := by
  obtain ⟨k,hk⟩ := findMoment m a (Or.inr ⟨hm,ha⟩)
  have hw (t : ℝ × ℝ) : (horizontal t ^ (3*m)).im = Real.sqrt 3 * (wpow3 m).2.eval t :=
    (congrArg Complex.im (liftPair_wpow3 t m (by omega))).symm
  have h := sum_expression hx k
  have h' (t : ℝ × ℝ) :
      height t ^ a * (horizontal t ^ (3*m)).im =
      Real.sqrt 3 * (height t ^ a * (wpow3 m).2.eval t) := by rw [hw]; ring
  simp_rw [h', ← Finset.mul_sum]
  have hz : (∑ i : SeedIndex, height (arg x i) ^ a * (wpow3 m).2.eval (arg x i)) = 0 := by
    simpa [exprAt, hk, moment, he, height, Expr.eval, eval_expression_pow,
      target, targetNum, targetDen, hm.ne'] using h
  rw [hz, mul_zero]

private theorem phase_pow_eq_iff (d : ℕ) : phase ^ d = 1 ↔ 3 ∣ d := by
  have hsplit : d = d % 3 + 3*(d/3) := (Nat.mod_add_div d 3).symm
  have hp : phase ^ d = phase ^ (d % 3) := by
    conv_lhs => rw [hsplit, pow_add, pow_mul, phase_cube, one_pow, mul_one]
  rw [hp, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    let r : Fin 3 := ⟨d%3, Nat.mod_lt _ (by decide)⟩
    have hr : r = 0 := phase_power_injective (by simpa [r] using h)
    exact (congrArg Fin.val hr)
  · intro h
    rw [h,pow_zero]

private theorem phase_sum (d : ℕ) :
    (∑ r : Fin 3, (phase ^ r.val) ^ d) = if 3 ∣ d then (3 : ℂ) else 0 := by
  have he (r : Fin 3) : (phase ^ r.val) ^ d = (phase ^ d) ^ r.val := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [he, Fin.sum_univ_three]
  change 1 + (phase^d)^1 + (phase^d)^2 = _
  by_cases h : 3 ∣ d
  · simp [(phase_pow_eq_iff d).2 h, h]
    norm_num
  · rw [if_neg h, pow_one]
    have h' : (phase ^ d) ^ 3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, phase_cube, one_pow]
    have heq : (phase^d-1)*(1+phase^d+(phase^d)^2) = 0 := by
      calc
        _ = (phase^d)^3-1 := by ring
        _ = _ := by rw [h', sub_self]
    exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr (mt (phase_pow_eq_iff d).mp h))

private theorem orbitAngleSum (x : Params) (i : SeedIndex) (s : Fin 2) (a d : ℕ) (q : ℂ) :
    (∑ r : Fin 3, angular a d q (orbitPoint x i s r)) =
      (sign s * height (arg x i)) ^ a *
        (((if 3 ∣ d then 3 else 0) : ℂ) * (signedHorizontal s (horizontal (arg x i)))^d * q).re := by
  simp only [angular, orbitPoint, spherePoint_height, spherePoint_horizontal, mul_pow]
  rw [← Finset.mul_sum]
  congr 1
  simp only [mul_assoc]
  rw [← Complex.re_sum, ← Finset.sum_mul, phase_sum]

private theorem pairAngleSum (w q : ℂ) (z : ℝ) (a d : ℕ) :
    (∑ s : Fin 2, (sign s * z)^a * ((3 : ℂ) * (signedHorizontal s w)^d * q).re) =
      if a % 2 = 0 then 6*q.re*(z^a * (w^d).re) else -6*q.im*(z^a*(w^d).im) := by
  rw [Fin.sum_univ_two]
  have hr : (3 : ℂ).re = 3 := Complex.natCast_re 3
  have hi : (3 : ℂ).im = 0 := Complex.natCast_im 3
  have hr' (v : ℂ) : (star v).re = v.re := rfl
  have hi' (v : ℂ) : (star v).im = -v.im := rfl
  simp only [sign_zero, sign_one, signedHorizontal_zero, signedHorizontal_one, one_mul,
    neg_one_mul, ← star_pow, Complex.mul_re, Complex.mul_im, hr, hi, hr', hi',
    zero_mul, sub_zero, zero_add]
  by_cases he : a % 2 = 0
  · rw [if_pos he, (Nat.even_iff.mpr he).neg_pow]
    ring
  · have ho : Odd a := Nat.odd_iff.mpr (by omega)
    rw [if_neg he, ho.neg_pow]
    ring

private theorem angular_finite_zero {x : Params} (hx : equations x = 0)
    (a d : ℕ) (hd : 0 < d) (ha : a+d ≤ 10) (q : ℂ) :
    finiteAverage x (angular a d q) = 0 := by
  unfold finiteAverage
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, pointFamily]
  have hp (s : Fin 2) : angular a d q (pole s) = 0 := by
    simp [angular, pole, zero_pow hd.ne']
  simp only [hp, Finset.sum_const_zero, zero_add, orbitAngleSum]
  by_cases hdiv : 3 ∣ d
  · obtain ⟨m,rfl⟩ := hdiv
    have hm : 0 < m := by omega
    have hh : 3*m+a ≤ 10 := by omega
    simp only [dvd_mul_right, if_true, pairAngleSum]
    split_ifs with he
    · rw [← Finset.mul_sum, sum_angular_even hx hm hh he, mul_zero, mul_zero]
    · rw [← Finset.mul_sum, sum_angular_odd hx hm hh he, mul_zero, mul_zero]
  · simp [hdiv]

private theorem vertical_finite_zero {x : Params} {a : ℕ} (ha : Odd a) :
    finiteAverage x (fun p => vheight p ^ a) = 0 := by
  have hs (z : ℝ) : (∑ s : Fin 2, (sign s * z)^a) = 0 := by
    simp [Fin.sum_univ_two, sign, ha.neg_pow]
  have hp : (∑ s : Fin 2, sign s ^ a) = 0 := by simpa using hs 1
  unfold finiteAverage
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, pointFamily]
  simp only [pole, orbitPoint, spherePoint_height, hp, zero_add]
  simp only [Fin.sum_univ_three, ← add_mul] 
  have h (i : SeedIndex) :
      (∑ s : Fin 2, ((sign s * height (arg x i))^a + (sign s * height (arg x i))^a +
        (sign s * height (arg x i))^a)) = 0 := by
    simp only [Finset.sum_add_distrib, hs, zero_add]
  simp [h]

private theorem vertical_finite_even {x : Params} (hx : equations x = 0)
    (k : ℕ) (hk : 2*k ≤ 10) :
    finiteAverage x (fun p => vheight p ^ (2*k)) = ((2 : ℝ)*k+1)⁻¹ := by
  by_cases hz : k = 0
  · subst k
    norm_num [finiteAverage, PointIndex]
  have he : Even (2*k) := ⟨k, by omega⟩
  have h := sum_vertical hx (a := 2*k) (by omega) (by omega) hk
  unfold finiteAverage
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, pointFamily, pole, orbitPoint,
    spherePoint_height]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, sign_zero, sign_one,
    one_pow, one_mul, neg_one_mul, he.neg_one_pow, he.neg_pow]
  simp only [Finset.sum_add_distrib]
  rw [h]
  push_cast
  have hk' : (2 : ℝ) * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  <;> ring



open OMA.SphereDesign62 (sphereAverage sphereAvgLinear)

private theorem vheight_continuous : Continuous vheight := by
  unfold vheight
  fun_prop

private theorem vhorizontal_continuous : Continuous vhorizontal := by
  have he : vhorizontal = fun p : S2 =>
      (p.val 1 : ℂ) + (p.val 0 : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [vhorizontal]
  rw [he]
  fun_prop

private def Agrees (x : Params) (f : S2 → ℝ) : Prop :=
  finiteAverage x f = sphereAverage f

private theorem agrees_add {x : Params} {f g : S2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ha : Agrees x f) (hb : Agrees x g) :
    Agrees x (fun p => f p + g p) := by
  let F : C(S2,ℝ) := ⟨f,hf⟩
  let G : C(S2,ℝ) := ⟨g,hg⟩
  have hs : sphereAverage (fun p => f p + g p) = sphereAverage f + sphereAverage g :=
    map_add sphereAvgLinear F G
  unfold Agrees finiteAverage at ha hb ⊢
  rw [Finset.sum_add_distrib, mul_add, ha, hb, hs]

private theorem agrees_sub {x : Params} {f g : S2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ha : Agrees x f) (hb : Agrees x g) :
    Agrees x (fun p => f p - g p) := by
  let F : C(S2,ℝ) := ⟨f,hf⟩
  let G : C(S2,ℝ) := ⟨g,hg⟩
  have hs : sphereAverage (fun p => f p - g p) = sphereAverage f - sphereAverage g :=
    map_sub sphereAvgLinear F G
  unfold Agrees finiteAverage at ha hb ⊢
  rw [Finset.sum_sub_distrib, mul_sub, ha, hb, hs]

private theorem agrees_mul_const {x : Params} {f : S2 → ℝ}
    (r : ℝ) (h : Agrees x f) : Agrees x (fun p => r * f p) := by
  unfold Agrees finiteAverage at h ⊢
  rw [← Finset.mul_sum, mul_left_comm, h, OMA.SphereDesign62.sphereAverage_const_mul]

private theorem agrees_angle {x : Params} (hx : equations x = 0)
    (a d : ℕ) (h : a+d ≤ 10) (q : ℂ) : Agrees x (angular a d q) := by
  by_cases hd : d = 0
  · subst d
    have hz : Agrees x (fun p => vheight p ^ a) := by
      unfold Agrees
      rcases Nat.even_or_odd a with he | ho
      · obtain ⟨k,hk⟩ := he
        have heq : a = 2*k := by omega
        rw [heq]
        rw [vertical_finite_even hx k (by omega)]
        exact (OMA.SphereDesign62.sphereMoment_z k).symm
      · rw [vertical_finite_zero ho]
        obtain ⟨k,hk⟩ := ho
        have heq : a = 2*k+1 := by omega
        rw [heq]
        exact (OMA.SphereDesign62.sphereMoment_z_odd k).symm
    have heq : angular a 0 q = fun p => q.re * vheight p ^ a := by
      funext p
      simp [angular,mul_comm]
    rw [heq]
    exact agrees_mul_const _ hz
  · exact (angular_finite_zero hx a d (by omega) h q).trans (angular_average a d (by omega) q).symm

private noncomputable def mixed (a b c : ℕ) (q : ℂ) (p : S2) : ℝ :=
  vheight p ^ a * ((vhorizontal p)^b * (star (vhorizontal p))^c * q).re

private theorem mixed_continuous (a b c : ℕ) (q : ℂ) : Continuous (mixed a b c q) := by
  unfold mixed
  exact (vheight_continuous.pow a).mul (Complex.continuous_re.comp
    (((vhorizontal_continuous.pow b).mul ((continuous_star.comp vhorizontal_continuous).pow c)).mul continuous_const))

private theorem mixed_symmetry (a b c : ℕ) (q : ℂ) :
    mixed a b c q = mixed a c b (star q) := by
  funext p
  unfold mixed
  congr 1
  calc
    _ = (star ((vhorizontal p)^b * (star (vhorizontal p))^c * q)).re := rfl
    _ = _ := by rw [star_mul,star_mul,star_pow,star_pow,star_star]; ring_nf

private theorem normSq_horizontal (p : S2) :
    (vhorizontal p).normSq = 1 - (vheight p)^2 := by
  have h := norm_formula p.val
  rw [(OMA.SphereDesign62.memSphere_iff _).mp p.property, one_pow] at h
  change 1 = (vhorizontal p).normSq + vheight p ^ 2 at h
  linarith only [h]

private theorem mixed_reduce (a b c : ℕ) (q : ℂ) (p : S2) :
    mixed a (b+1) (c+1) q p = mixed a b c q p - mixed (a+2) b c q p := by
  unfold mixed
  have hw : vhorizontal p * star (vhorizontal p) = ((1 - (vheight p)^2 : ℝ) : ℂ) := by
    rw [← normSq_horizontal, Complex.normSq_eq_conj_mul_self, mul_comm]
    rfl
  rw [pow_succ (vhorizontal p) b, pow_succ (star (vhorizontal p)) c]
  rw [show (vhorizontal p ^ b * vhorizontal p) *
      (star (vhorizontal p) ^ c * star (vhorizontal p)) * q =
      (vhorizontal p * star (vhorizontal p)) * (vhorizontal p ^ b * star (vhorizontal p) ^ c * q) by ring, hw]
  rw [Complex.re_ofReal_mul, pow_add]
  ring

private theorem agrees_mixed {x : Params} (hx : equations x = 0)
    (a b c : ℕ) (h : a+b+c ≤ 10) (q : ℂ) : Agrees x (mixed a b c q) := by
  induction b generalizing a c q with
  | zero =>
    rw [mixed_symmetry]
    have heq : mixed a c 0 (star q) = angular a c (star q) := by
      funext p
      simp [mixed,angular]
    rw [heq]
    exact agrees_angle hx a c (by omega) _
  | succ b ih =>
    cases c with
    | zero =>
      have heq : mixed a (b+1) 0 q = angular a (b+1) q := by
        funext p
        simp [mixed,angular]
      rw [heq]
      exact agrees_angle hx a (b+1) (by omega) _
    | succ c =>
      simp_rw [show mixed a (b+1) (c+1) q =
          fun p => mixed a b c q p - mixed (a+2) b c q p from funext (mixed_reduce a b c q)]
      exact agrees_sub (mixed_continuous _ _ _ _) (mixed_continuous _ _ _ _) (ih a c (by omega) q) (ih (a+2) c (by omega) q)

private noncomputable def cartesian (i j a b c : ℕ) (q : ℂ) (p : S2) : ℝ :=
  p.val 0 ^ i * p.val 1 ^ j * mixed a b c q p

private theorem cartesian_continuous (i j a b c : ℕ) (q : ℂ) :
    Continuous (cartesian i j a b c q) := by
  unfold cartesian
  have h0 : Continuous (fun p : S2 => p.val 0) := by fun_prop
  have h1 : Continuous (fun p : S2 => p.val 1) := by fun_prop
  exact ((h0.pow i).mul (h1.pow j)).mul (mixed_continuous a b c q)

private theorem cartesian_reduce_x (i j a b c : ℕ) (q : ℂ) (p : S2) :
    cartesian (i+1) j a b c q p =
      cartesian i j a (b+1) c (-Complex.I/2*q) p +
        cartesian i j a b (c+1) (Complex.I/2*q) p := by
  have he : (p.val 0 : ℂ) = vhorizontal p * (-Complex.I/2) + star (vhorizontal p) * (Complex.I/2) := by
    apply Complex.ext <;> simp [vhorizontal,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im] <;> ring
  have hw (A : ℂ) : p.val 0 * A.re =
      (vhorizontal p * (-Complex.I/2)*A).re + (star (vhorizontal p) * (Complex.I/2)*A).re := by
    rw [← Complex.re_ofReal_mul, he, add_mul, Complex.add_re]
  unfold cartesian mixed
  rw [pow_succ (p.val 0) i, pow_succ (vhorizontal p) b, pow_succ (star (vhorizontal p)) c]
  rw [show (p.val 0 ^ i * p.val 0) * p.val 1 ^ j *
      (vheight p ^ a * (vhorizontal p ^ b * star (vhorizontal p) ^ c * q).re) =
      p.val 0 ^ i * p.val 1 ^ j * vheight p ^ a *
        (p.val 0 * (vhorizontal p ^ b * star (vhorizontal p) ^ c * q).re) by ring, hw]
  let w := vhorizontal p
  let A := w^b * (star w)^c * q
  have hA₁ : w * (-Complex.I/2) * A =
      (w ^ b * w) * (star w)^c * (-Complex.I/2*q) := by
    dsimp [A]
    ring
  have hA₂ : star w * (Complex.I/2) * A =
      w^b * ((star w)^c * star w) * (Complex.I/2*q) := by
    dsimp [A]
    ring
  change _ * ((w * (-Complex.I/2) * A).re + (star w * (Complex.I/2) * A).re) = _
  rw [hA₁,hA₂]
  dsimp only [w]
  ring

private theorem cartesian_reduce_y (i j a b c : ℕ) (q : ℂ) (p : S2) :
    cartesian i (j+1) a b c q p =
      cartesian i j a (b+1) c (q/2) p +
        cartesian i j a b (c+1) (q/2) p := by
  have he : (p.val 1 : ℂ) = vhorizontal p * (1/2) + star (vhorizontal p) * (1/2) := by
    apply Complex.ext <;> simp [vhorizontal, Complex.div_re, Complex.div_im] <;> ring
  have hw (A : ℂ) : p.val 1 * A.re =
      (vhorizontal p * (1/2) * A).re + (star (vhorizontal p) * (1/2) * A).re := by
    rw [← Complex.re_ofReal_mul, he, add_mul, Complex.add_re]
  unfold cartesian mixed
  rw [pow_succ (p.val 1) j, pow_succ (vhorizontal p) b, pow_succ (star (vhorizontal p)) c]
  rw [show p.val 0 ^ i * (p.val 1 ^ j * p.val 1) *
      (vheight p ^ a * (vhorizontal p ^ b * star (vhorizontal p) ^ c * q).re) =
      p.val 0 ^ i * p.val 1 ^ j * vheight p ^ a *
        (p.val 1 * (vhorizontal p ^ b * star (vhorizontal p) ^ c * q).re) by ring, hw]
  let w := vhorizontal p
  let A := w^b * (star w)^c * q
  have hA₁ : w * ((1/2 : ℂ)) * A =
      (w ^ b * w) * (star w)^c * (q/2) := by
    dsimp [A]
    ring
  have hA₂ : star w * ((1/2 : ℂ)) * A =
      w^b * ((star w)^c * star w) * (q/2) := by
    dsimp [A]
    ring
  change _ * ((w * ((1/2 : ℂ)) * A).re + (star w * ((1/2 : ℂ)) * A).re) = _
  rw [hA₁,hA₂]
  dsimp only [w]
  ring

private theorem agrees_cartesian {x : Params} (hx : equations x = 0)
    (i j a b c : ℕ) (h : i+j+a+b+c ≤ 10) (q : ℂ) :
    Agrees x (cartesian i j a b c q) := by
  induction i generalizing j a b c q with
  | zero =>
    induction j generalizing a b c q with
    | zero =>
      have he : cartesian 0 0 a b c q = mixed a b c q := by
        funext p
        simp [cartesian]
      rw [he]
      exact agrees_mixed hx a b c (by omega) q
    | succ j ih =>
      simp_rw [show cartesian 0 (j+1) a b c q =
          fun p => cartesian 0 j a (b+1) c (q/2) p + cartesian 0 j a b (c+1) (q/2) p from
        funext (cartesian_reduce_y 0 j a b c q)]
      exact agrees_add (cartesian_continuous _ _ _ _ _ _) (cartesian_continuous _ _ _ _ _ _) (ih a (b+1) c (by omega) _) (ih a b (c+1) (by omega) _)
  | succ i ih =>
    simp_rw [show cartesian (i+1) j a b c q =
        fun p => cartesian i j a (b+1) c (-Complex.I/2*q) p +
          cartesian i j a b (c+1) (Complex.I/2*q) p from
      funext (cartesian_reduce_x i j a b c q)]
    exact agrees_add (cartesian_continuous _ _ _ _ _ _) (cartesian_continuous _ _ _ _ _ _) (ih j a (b+1) c (by omega) _) (ih j a b (c+1) (by omega) _)

private theorem design_moments {x : Params} (hx : x ∈ box) (hroot : equations x = 0) :
    ∀ i j k : ℕ, i+j+k ≤ 10 →
      ((designSet hx).card : ℝ)⁻¹ * ∑ p ∈ designSet hx, p.val 0 ^ i * p.val 1 ^ j * p.val 2 ^ k =
      sphereAverage (fun p => p.val 0 ^ i * p.val 1 ^ j * p.val 2 ^ k) := by
  intro i j k hk
  have he (p : S2) : cartesian i j k 0 0 1 p = p.val 0 ^ i * p.val 1 ^ j * p.val 2 ^ k := by
    simp [cartesian, mixed, vheight]
  have h := agrees_cartesian hroot i j k 0 0 (by omega) 1
  unfold Agrees at h
  rw [show cartesian i j k 0 0 1 = _ from funext he] at h
  exact (finiteAverage_eq hx _).symm.trans h


private theorem existsDesign62 : ∃ X : Finset S2, X.card = 62 ∧ IsDesign 10 X := by
  obtain ⟨x,hx,he⟩ := existsParameters
  exact ⟨designSet hx, designSet_card hx,
    OMA.SphereDesign62.design_of_monomials (design_moments hx he)⟩

end CertifiedOrbitEquations
end OMA.S_oeis_a007828

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a007828.main) := by
  intro h
  obtain ⟨X,hcard,hdesign⟩ := OMA.S_oeis_a007828.CertifiedOrbitEquations.existsDesign62
  exact (h (61 : Fin 64)).2 ⟨X, hcard, hdesign⟩
