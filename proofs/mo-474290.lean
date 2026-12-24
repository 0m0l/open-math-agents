import OMAStatements.S_mo_474290
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Polynomial

open OMA.S_mo_474290 MeasureTheory Polynomial
open scoped BigOperators Polynomial

namespace OMA.P_mo_474290

lemma evalJac {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    ((1 + (X : ℝ[X]) • A.map C).det).eval t = (1 + t • A).det := by
  rw [show (1 + (X : ℝ[X]) • A.map C).det.eval t =
    evalRingHom t (1 + (X : ℝ[X]) • A.map C).det from rfl, RingHom.map_det]
  congr 1
  change (evalRingHom t).mapMatrix (1 + (X : ℝ[X]) • A.map C) = 1 + t • A
  rw [map_add, map_one]
  congr 1
  ext i j
  change eval t (X * C (A i j)) = t * A i j
  rw [eval_mul, eval_X, eval_C]

lemma intDet {M ι : Type*} [MeasurableSpace M] [Fintype ι] [DecidableEq ι]
    (μ : Measure M) [IsFiniteMeasure μ] (A : M → Matrix ι ι ℝ)
    (hm : ∀ i j, AEStronglyMeasurable (fun p => A p i j) μ)
    (B : ℝ) (hb : ∀ p i j, |A p i j| ≤ B) :
    Integrable (fun p => (A p).det) μ := by
  have hA : AEMeasurable (fun (p : M) (i j : ι) => A p i j) μ :=
    aemeasurable_pi_lambda _ fun i =>
      aemeasurable_pi_lambda _ fun j => (hm i j).aemeasurable
  have hc : Continuous (fun B : ι → ι → ℝ => Matrix.det B) :=
    Continuous.matrix_det (A := fun B : ι → ι → ℝ => B) continuous_id
  apply Integrable.of_bound
    (hc.measurable.comp_aemeasurable hA).aestronglyMeasurable
    (∑ σ : Equiv.Perm ι, ∏ _i : ι, B)
  apply Filter.Eventually.of_forall
  intro p
  change ‖(A p).det‖ ≤ _
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    rw [h] <;> simp only [Units.neg_smul, one_smul, norm_neg, norm_prod] <;>
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb p (σ i) i)

lemma areaPoly {M : Type} [MeasurableSpace M] {m : ℕ}
    (μ : Measure M) [IsFiniteMeasure μ] (A : M → Matrix (Fin m) (Fin m) ℝ)
    (hm : ∀ i j, AEStronglyMeasurable (fun p => A p i j) μ)
    (B : ℝ) (hb : ∀ p i j, |A p i j| ≤ B) :
    ∃ Q : ℝ[X], tubeArea μ A = (fun t => Q.eval t) ∧
      Q.coeff 1 = ∫ p, (A p).trace ∂μ := by
  classical
  let P (p : M) := (1 + (X : ℝ[X]) • (A p).map C).det
  have hi (k : ℕ) : Integrable (fun p => (P p).coeff k) μ := by
    simp only [P, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    exact integrable_finsetSum _ fun (s : Finset (Fin m)) _ =>
      intDet μ (fun p => (A p).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m))
        (fun i j => hm i.val j.val) B (fun p i j => hb p i.val j.val)
  let Q : ℝ[X] := ∑ k ∈ Finset.range (m + 2), C (∫ p, (P p).coeff k ∂μ) * X ^ k
  refine ⟨Q, ?_, ?_⟩
  · funext t
    have hdeg (p : M) : (P p).natDegree < m + 2 := by
      have h := natDegree_det_X_add_C_le (A p) (1 : Matrix (Fin m) (Fin m) ℝ)
      rw [Matrix.map_one C (map_zero _) (map_one _), add_comm] at h
      have h' : (P p).natDegree ≤ m := by simpa [P] using h
      omega
    simp only [tubeArea, ← evalJac, show ∀ p t, ((1 + (X : ℝ[X]) •
      (A p).map C).det).eval t = (P p).eval t from fun _ _ => rfl]
    simp_rw [Polynomial.eval_eq_sum_range' (hdeg _)]
    rw [integral_finsetSum _ (fun k _ => (hi k).mul_const (t ^ k))]
    simp [Q, integral_mul_const, Polynomial.eval_finsetSum]
  · simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single 1]
    · simp [P, Matrix.coeff_det_one_add_X_smul_one]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp [Finset.mem_range]

lemma cubicD (a b c d x : ℝ) :
    HasDerivAt (fun t : ℝ => a + b * t + c * t^2 + d * t^3)
      (b + 2*c*x + 3*d*x^2) x := by
  have hx := hasDerivAt_id' x
  exact ((((hx.const_mul b).const_add a).add ((hx.pow 2).const_mul c)).add
    ((hx.pow 3).const_mul d)).congr_deriv (by norm_num <;> ring)

lemma cubicD3 (a b c d x : ℝ) :
    HasDerivAt (deriv (deriv (fun t : ℝ => a + b * t + c * t^2 + d * t^3))) (6*d) x := by
  have h₁ : deriv (fun t : ℝ => a + b * t + c * t^2 + d * t^3) =
      fun t => b + 2*c*t + 3*d*t^2 := funext fun t => (cubicD a b c d t).deriv
  have h₂ : deriv (fun t : ℝ => b + 2*c*t + 3*d*t^2) = fun t => 2*c + 6*d*t := by
    funext t
    have hx := hasDerivAt_id' t
    have h : HasDerivAt (fun t => b + 2*c*t + 3*d*t^2) (2*c + 6*d*t) t :=
      ((((hx.const_mul (2*c)).const_add b).add ((hx.pow 2).const_mul (3*d)))).congr_deriv
        (by norm_num <;> ring)
    exact h.deriv
  rw [h₁, h₂]
  simpa using ((hasDerivAt_id x).const_mul (6*d)).const_add (2*c)

end OMA.P_mo_474290

open OMA.P_mo_474290

theorem OMA.solution : type_of% @OMA.S_mo_474290.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m A
    refine ⟨by simp, ?_⟩
    simpa only [evalJac, Matrix.derivative_det_one_add_X_smul] using
      (Polynomial.hasDerivAt (1 + (X : ℝ[X]) • A.map C).det 0)
  · intro M _ m μ _ V A hm hB
    obtain ⟨B, hb⟩ := hB
    obtain ⟨Q, hQ, hcoeff⟩ := areaPoly μ A hm B hb
    have hc : Continuous (tubeArea μ A) := hQ.symm ▸ Q.continuous
    have h0 : tubeArea μ A 0 = μ.real Set.univ := by simp [tubeArea, smul_eq_mul]
    constructor
    · rw [← h0]
      change HasDerivAt (fun r : ℝ => V + ∫ t in (0 : ℝ)..r, tubeArea μ A t) _ 0
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add V
    · rw [hQ, ← hcoeff]
      simpa [← coeff_zero_eq_eval_zero, coeff_derivative] using Q.hasDerivAt 0
  · intro M _ μ _ V A hm hB
    obtain ⟨B, hb⟩ := hB
    have hT : Integrable (fun p => (A p).trace) μ := by
      simp only [Matrix.trace_fin_two]
      exact (Integrable.of_bound (hm 0 0) B (Filter.Eventually.of_forall fun p => hb p 0 0)).add
        (Integrable.of_bound (hm 1 1) B (Filter.Eventually.of_forall fun p => hb p 1 1))
    have hD := intDet μ A hm B hb
    let T := ∫ p, (A p).trace ∂μ
    let D := ∫ p, (A p).det ∂μ
    have harea (t : ℝ) : tubeArea μ A t = μ.real Set.univ + T*t + D*t^2 := by
      have expand (p : M) : (1 + t • A p).det =
          1 + (A p).trace*t + (A p).det*t^2 := by
        simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul] <;> ring
      simp only [tubeArea, expand]
      have hi : Integrable (fun p => 1 + (A p).trace*t) μ :=
        (integrable_const (1 : ℝ)).add (hT.mul_const t)
      rw [integral_add hi (hD.mul_const (t^2)),
        integral_add (integrable_const (1 : ℝ)) (hT.mul_const t)]
      simp [T, D, integral_mul_const, smul_eq_mul]
    have hv (r : ℝ) : tubeVolume V μ A r =
        V + μ.real Set.univ*r + T/2*r^2 + D/3*r^3 := by
      have hd (x : ℝ) : HasDerivAt (fun t => 0 + μ.real Set.univ*t + T/2*t^2 + D/3*t^3)
          (tubeArea μ A x) x := by
        rw [harea]
        convert cubicD 0 (μ.real Set.univ) (T/2) (D/3) x using 1 <;> ring
      have hc : Continuous (tubeArea μ A) := by
        rw [funext harea]
        fun_prop
      rw [tubeVolume, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (hc.intervalIntegrable 0 r)]
      ring
    refine ⟨hv, ?_⟩
    intro g hg
    rw [funext hv]
    convert cubicD3 V (μ.real Set.univ) (T/2) (D/3) 0 using 1
    dsimp [D]
    rw [hg]
    ring
  · intro r
    exact (((hasDerivAt_id' r).pow 2).const_mul Real.pi).congr_deriv
      (by norm_num <;> ring)
  · intro R
    let k : ℝ := 4/3 * Real.pi
    have h : (fun r : ℝ => k*(R+r)^3) =
        fun r => k*R^3 + (3*k*R^2)*r + (3*k*R)*r^2 + k*r^3 := by
      funext r
      ring
    change HasDerivAt (fun r : ℝ => k*(R+r)^3) _ 0 ∧
      HasDerivAt (deriv (deriv (fun r : ℝ => k*(R+r)^3))) _ 0
    rw [h]
    constructor
    · exact (cubicD (k*R^3) (3*k*R^2) (3*k*R) k 0).congr_deriv (by simp; dsimp [k]; ring <;> simp)
    · convert cubicD3 (k*R^3) (3*k*R^2) (3*k*R) k 0 using 1 <;>
        norm_num [k] <;> ring
  · intro R r₀
    let k : ℝ := 2 * Real.pi^2 * R
    have h : (fun r : ℝ => k*(r₀+r)^2) =
        fun r => k*r₀^2 + (2*k*r₀)*r + k*r^2 + 0*r^3 := by
      funext r
      ring
    change HasDerivAt (fun r : ℝ => k*(r₀+r)^2) _ 0 ∧
      HasDerivAt (deriv (deriv (fun r : ℝ => k*(r₀+r)^2))) _ 0
    rw [h]
    constructor
    · exact (cubicD (k*r₀^2) (2*k*r₀) k 0 0).congr_deriv (by simp; dsimp [k]; ring <;> simp)
    · convert cubicD3 (k*r₀^2) (2*k*r₀) k 0 0 using 1 <;> norm_num
  · intro n V
    simpa using ((hasDerivAt_id (1 : ℝ)).pow n).mul_const V
