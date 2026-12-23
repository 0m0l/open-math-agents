import OMAStatements.S_mo_474290
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Polynomial
open OMA.S_mo_474290

namespace WeylProof

noncomputable section

private def jac {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) : R[X] :=
  (1 + (X : R[X]) • A.map C).det

private lemma jac_eval₂ {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (f : R →+* S) (t : S) :
    (jac A).eval₂ f t = (1 + t • A.map f).det := by
  classical
  change (eval₂RingHom f t) _ = _
  rw [jac, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, apply_ite]
  exact mul_comm _ _

private lemma jac_zero {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) : (jac A).coeff 0 = 1 := by
  simpa [eval₂_at_zero] using jac_eval₂ A (RingHom.id R) 0

private lemma jac_one {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) : (jac A).coeff 1 = A.trace :=
  Matrix.coeff_det_one_add_X_smul_one A

private lemma det_deriv {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0 := by
  have he (t : ℝ) : (jac A).eval t = (1 + t • A).det := by
    change (jac A).eval₂ (RingHom.id ℝ) t = _
    simpa using jac_eval₂ A (RingHom.id ℝ) t
  have hd : (jac A).derivative.eval 0 = A.trace := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp [jac_one]
  simpa only [he, hd] using (jac A).hasDerivAt 0

private def bounded {M : Type*} [MeasurableSpace M] (μ : Measure M) :
    Subring (M → ℝ) where
  carrier := {f | AEStronglyMeasurable f μ ∧ ∃ c : ℝ, ∀ p, |f p| ≤ c}
  zero_mem' := ⟨aestronglyMeasurable_const, 0, by simp⟩
  one_mem' := ⟨aestronglyMeasurable_const, 1, by simp⟩
  neg_mem' := by
    rintro f ⟨hf, c, hc⟩
    exact ⟨hf.neg, c, fun p => by simpa using hc p⟩
  add_mem' := by
    rintro f g ⟨hf, c, hc⟩ ⟨hg, d, hd⟩
    exact ⟨hf.add hg, c + d, fun p => (abs_add_le (f p) (g p)).trans
      (add_le_add (hc p) (hd p))⟩
  mul_mem' := by
    rintro f g ⟨hf, c, hc⟩ ⟨hg, d, hd⟩
    refine ⟨hf.mul hg, c * d, fun p => ?_⟩
    change |f p * g p| ≤ c * d
    rw [abs_mul]
    exact mul_le_mul (hc p) (hd p) (abs_nonneg _) ((abs_nonneg _).trans (hc p))

private def atPoint {M : Type*} [MeasurableSpace M] (μ : Measure M) (p : M) :
    bounded μ →+* ℝ where
  toFun f := f.val p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private lemma bounded_integrable {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsFiniteMeasure μ] (f : bounded μ) : Integrable f.val μ := by
  obtain ⟨hf, c, hc⟩ := f.property
  exact Integrable.of_bound hf c (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hc p)

private def integratePoly {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (q : (bounded μ)[X]) : ℝ[X] :=
  ∑ n ∈ q.support, monomial n (∫ p, (q.coeff n).val p ∂μ)

private lemma integratePoly_coeff {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (q : (bounded μ)[X]) (n : ℕ) :
    (integratePoly μ q).coeff n = ∫ p, (q.coeff n).val p ∂μ := by
  classical
  rw [integratePoly, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hn : n ∈ q.support
  · rw [Finset.sum_eq_single_of_mem n hn (fun i _ hi => if_neg hi), if_pos rfl]
  · rw [Finset.sum_eq_zero, notMem_support_iff.mp hn]
    · simp
    · intro i hi
      exact if_neg (by intro h; subst i; exact hn hi)

private lemma integratePoly_eval {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsFiniteMeasure μ] (q : (bounded μ)[X]) (t : ℝ) :
    (integratePoly μ q).eval t = ∫ p, q.eval₂ (atPoint μ p) t ∂μ := by
  simp only [integratePoly, eval_finsetSum, eval_monomial, eval₂_eq_sum, sum_def, atPoint,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [integral_finsetSum q.support (fun i _ => (bounded_integrable μ (q.coeff i)).mul_const _)]
  simp only [integral_mul_const]

private def liftField {M : Type*} [MeasurableSpace M] {m : ℕ} (μ : Measure M)
    (A : M → Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ i j, AEStronglyMeasurable (fun p => A p i j) μ)
    (b : ∃ c : ℝ, ∀ p i j, |A p i j| ≤ c) :
    Matrix (Fin m) (Fin m) (bounded μ) :=
  fun i j => ⟨fun p => A p i j, h i j, b.imp fun _ hc p => hc p i j⟩

private lemma atPoint_trace {M : Type*} [MeasurableSpace M] {m : ℕ} (μ : Measure M)
    (B : Matrix (Fin m) (Fin m) (bounded μ)) (p : M) :
    atPoint μ p B.trace = (B.map (atPoint μ p)).trace := by
  simp [Matrix.trace, map_sum]

private lemma tube_derivatives {M : Type*} [MeasurableSpace M] {m : ℕ}
    (μ : Measure M) [IsFiniteMeasure μ] (V : ℝ) (A : M → Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ i j, AEStronglyMeasurable (fun p => A p i j) μ)
    (b : ∃ c : ℝ, ∀ p i j, |A p i j| ≤ c) :
    HasDerivAt (tubeVolume V μ A) (μ.real Set.univ) 0 ∧
    HasDerivAt (tubeArea μ A) (∫ p, (A p).trace ∂μ) 0 := by
  let B := liftField μ A h b
  let P := integratePoly μ (jac B)
  have he (t : ℝ) : P.eval t = tubeArea μ A t := by
    rw [show P = integratePoly μ (jac B) from rfl, integratePoly_eval, tubeArea]
    simp_rw [jac_eval₂]
    rfl
  have hc : Continuous (tubeArea μ A) := by
    simpa only [he] using P.continuous
  have h0 : tubeArea μ A 0 = μ.real Set.univ := by
    simp [tubeArea, integral_const, smul_eq_mul]
  constructor
  · rw [← h0]
    change HasDerivAt (fun r => V + ∫ t in (0 : ℝ)..r, tubeArea μ A t) _ 0
    apply HasDerivAt.const_add
    exact intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt
  · have hd : P.derivative.eval 0 = ∫ p, (A p).trace ∂μ := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      simp only [Nat.cast_zero, zero_add, mul_one]
      rw [show P = integratePoly μ (jac B) from rfl, integratePoly_coeff, jac_one]
      exact congrArg (fun f : M → ℝ => ∫ p, f p ∂μ) (funext (atPoint_trace μ B))
    simpa only [he, hd] using P.hasDerivAt 0

private lemma det_two (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (1 + t • A).det = 1 + A.trace * t + A.det * t ^ 2 := by
  norm_num [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

private lemma tube_cubic {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (V : ℝ) (A : M → Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i j, AEStronglyMeasurable (fun p => A p i j) μ)
    (b : ∃ c : ℝ, ∀ p i j, |A p i j| ≤ c) (r : ℝ) :
    tubeVolume V μ A r =
      V + μ.real Set.univ * r + (∫ p, (A p).trace ∂μ) / 2 * r ^ 2 +
        (∫ p, (A p).det ∂μ) / 3 * r ^ 3 := by
  let B := liftField μ A h b
  have ht : Integrable (fun p => (A p).trace) μ := by
    have eq : B.trace.val = fun p => (A p).trace := funext (atPoint_trace μ B)
    rw [← eq]
    exact bounded_integrable μ B.trace
  have hd : Integrable (fun p => (A p).det) μ := by
    have eq : B.det.val = fun p => (A p).det := funext fun p => (atPoint μ p).map_det B
    rw [← eq]
    exact bounded_integrable μ B.det
  let c := μ.real Set.univ
  let d := ∫ p, (A p).trace ∂μ
  let e := ∫ p, (A p).det ∂μ
  have ha (t : ℝ) : tubeArea μ A t = c + d * t + e * t ^ 2 := by
    simp only [tubeArea, det_two]
    have hsum := integral_add ((integrable_const 1).add (ht.mul_const t))
      (hd.mul_const (t ^ 2))
    have hlin := integral_add (integrable_const (1 : ℝ)) (ht.mul_const t)
    simp only [Pi.add_apply] at hsum hlin
    rw [hsum, hlin]
    simp [c, d, e, integral_const, smul_eq_mul, integral_mul_const]
  have h₁ : IntervalIntegrable (fun t : ℝ => d * t) volume 0 r :=
    (show Continuous (fun t : ℝ => d * t) by fun_prop).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t : ℝ => e * t ^ 2) volume 0 r :=
    (show Continuous (fun t : ℝ => e * t ^ 2) by fun_prop).intervalIntegrable _ _
  change V + (∫ t in (0 : ℝ)..r, tubeArea μ A t) =
    V + c * r + d / 2 * r ^ 2 + e / 3 * r ^ 3
  simp only [ha]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add h₁) h₂,
    intervalIntegral.integral_add intervalIntegrable_const h₁,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num [smul_eq_mul]
  ring

private lemma cubic_third (a b c d : ℝ) :
    HasDerivAt (deriv (deriv (fun x : ℝ => a + b * x + c * x ^ 2 + d * x ^ 3)))
      (6 * d) 0 := by
  have h₁ (x : ℝ) :
      HasDerivAt (fun y : ℝ => a + b * y + c * y ^ 2 + d * y ^ 3)
        (b + 2 * c * x + 3 * d * x ^ 2) x := by
    convert (((hasDerivAt_id x).const_mul b).const_add a).add
      (((hasDerivAt_id x).pow 2).const_mul c) |>.add
      (((hasDerivAt_id x).pow 3).const_mul d) using 1 <;> (try rfl) <;> (try simp only [id_eq]) <;> ring
  have h₂ (x : ℝ) :
      HasDerivAt (fun y : ℝ => b + 2 * c * y + 3 * d * y ^ 2)
        (2 * c + 6 * d * x) x := by
    convert (((hasDerivAt_id x).const_mul (2 * c)).const_add b).add
      (((hasDerivAt_id x).pow 2).const_mul (3 * d)) using 1 <;> (try rfl) <;> (try simp only [id_eq]) <;> ring
  rw [show deriv (fun x : ℝ => a + b * x + c * x ^ 2 + d * x ^ 3) =
    (fun x => b + 2 * c * x + 3 * d * x ^ 2) from funext fun x => (h₁ x).deriv,
    show deriv (fun x : ℝ => b + 2 * c * x + 3 * d * x ^ 2) =
    (fun x => 2 * c + 6 * d * x) from funext fun x => (h₂ x).deriv]
  simpa [id] using ((hasDerivAt_id (0 : ℝ)).const_mul (6 * d)).const_add (2 * c)

private lemma disk (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.pi * x ^ 2) (2 * Real.pi * r) r := by
  convert ((hasDerivAt_id r).pow 2).const_mul Real.pi using 1 <;>
    (try rfl) <;> (try simp only [id_eq]) <;> ring

private lemma sphere (R : ℝ) :
    HasDerivAt (fun r : ℝ => (4 / 3 : ℝ) * Real.pi * (R + r) ^ 3)
      (4 * Real.pi * R ^ 2) 0 ∧
    HasDerivAt (deriv (deriv (fun r : ℝ => (4 / 3 : ℝ) * Real.pi * (R + r) ^ 3)))
      (8 * Real.pi * (1 - (0 : ℕ))) 0 := by
  constructor
  · convert ((((hasDerivAt_id (0 : ℝ)).const_add R).pow 3).const_mul
      ((4 / 3 : ℝ) * Real.pi)) using 1 <;> (try rfl) <;> simp [id] <;> ring
  · have eq : (fun r : ℝ => (4 / 3 : ℝ) * Real.pi * (R + r) ^ 3) =
        (fun r => (4 / 3 : ℝ) * Real.pi * R ^ 3 + (4 * Real.pi * R ^ 2) * r +
          (4 * Real.pi * R) * r ^ 2 + ((4 / 3 : ℝ) * Real.pi) * r ^ 3) := by
      funext r
      ring
    rw [eq]
    convert cubic_third _ _ _ _ using 1 <;> (try rfl) <;> norm_num <;> ring

private lemma torus (R r₀ : ℝ) :
    HasDerivAt (fun r : ℝ => 2 * Real.pi ^ 2 * R * (r₀ + r) ^ 2)
      (4 * Real.pi ^ 2 * R * r₀) 0 ∧
    HasDerivAt (deriv (deriv (fun r : ℝ => 2 * Real.pi ^ 2 * R * (r₀ + r) ^ 2)))
      (8 * Real.pi * (1 - (1 : ℕ))) 0 := by
  constructor
  · convert ((((hasDerivAt_id (0 : ℝ)).const_add r₀).pow 2).const_mul
      (2 * Real.pi ^ 2 * R)) using 1 <;> (try rfl) <;> simp [id] <;> ring
  · have eq : (fun r : ℝ => 2 * Real.pi ^ 2 * R * (r₀ + r) ^ 2) =
        (fun r => 2 * Real.pi ^ 2 * R * r₀ ^ 2 + (4 * Real.pi ^ 2 * R * r₀) * r +
          (2 * Real.pi ^ 2 * R) * r ^ 2 + 0 * r ^ 3) := by
      funext r
      ring
    rw [eq]
    convert cubic_third _ _ _ _ using 1 <;> (try rfl) <;> norm_num

private lemma scaling (n : ℕ) (V : ℝ) :
    HasDerivAt (fun r : ℝ => r ^ n * V) ((n : ℝ) * V) 1 := by
  simpa [id] using (((hasDerivAt_id (1 : ℝ)).pow n).mul_const V)

end

end WeylProof

theorem OMA.solution : type_of% @OMA.S_mo_474290.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m A
    exact ⟨by simp, WeylProof.det_deriv A⟩
  · intro M _ m μ _ V A h b
    exact WeylProof.tube_derivatives μ V A h b
  · intro M _ μ _ V A h b
    have hc := WeylProof.tube_cubic μ V A h b
    refine ⟨hc, ?_⟩
    intro g hg
    rw [funext hc]
    convert WeylProof.cubic_third V (μ.real Set.univ)
      ((∫ p, (A p).trace ∂μ) / 2) ((∫ p, (A p).det ∂μ) / 3) using 1
    rw [hg]
    ring
  · exact ⟨WeylProof.disk, WeylProof.sphere, WeylProof.torus, WeylProof.scaling⟩
