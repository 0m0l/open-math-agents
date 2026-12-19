import OMAStatements.S_arxiv_1909_02546
import Mathlib

namespace OMA.P_arxiv_1909_02546

open MeasureTheory ProbabilityTheory OMA.S_arxiv_1909_02546

lemma arg_deriv (θ T t : ℝ) : HasDerivAt (fun s => θ * (T - s)) (-θ) t := by
  have h := ((hasDerivAt_id' t).const_sub T).const_mul θ
  exact h.congr_deriv (by ring)

lemma tanh_deriv (θ T t : ℝ) :
    HasDerivAt (fun s => Real.tanh (θ * (T - s)))
      (-θ * (1 - Real.tanh (θ * (T - t)) ^ 2)) t := by
  have hg := arg_deriv θ T t
  have hs := (Real.hasDerivAt_sinh (θ * (T - t))).comp t hg
  have hc := (Real.hasDerivAt_cosh (θ * (T - t))).comp t hg
  have hpos := Real.cosh_pos (θ * (T - t))
  have h := hs.div hc hpos.ne'
  have hf : (fun s => Real.tanh (θ * (T - s))) =
      fun s => (Real.sinh ∘ fun s => θ * (T - s)) s / (Real.cosh ∘ fun s => θ * (T - s)) s := by
    funext s
    simp [Real.tanh_eq_sinh_div_cosh]
  rw [hf]
  refine h.congr_deriv ?_
  simp only [Function.comp, Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

lemma part_one (θ z T : ℝ) (hθ : 0 < θ) :
    (∀ t, HasDerivAt (Vf θ T) (Vf θ T t ^ 2 - θ ^ 2) t) ∧
      (∀ t, HasDerivAt (bf θ z T) (Vf θ T t * bf θ z T t - z) t) ∧
      (∀ t, HasDerivAt (fun s => 2 * γf θ z T s) (bf θ z T t ^ 2 - Vf θ T t) t) ∧
      Vf θ T T = 0 ∧ bf θ z T T = 0 ∧ γf θ z T T = 0 := by
  have hθ' : θ ≠ 0 := hθ.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have h := (tanh_deriv θ T t).const_mul θ
    have h' := h.congr_deriv (show _ = Vf θ T t ^ 2 - θ ^ 2 by simp only [Vf]; ring)
    exact h'
  · intro t
    have h := (tanh_deriv θ T t).const_mul (z / θ)
    have h' := h.congr_deriv (show _ = Vf θ T t * bf θ z T t - z by
      simp only [Vf, bf]
      field_simp
      ring)
    exact h'
  · intro t
    have hg := arg_deriv θ T t
    have hc := (Real.hasDerivAt_cosh (θ * (T - t))).comp t hg
    have hpos := Real.cosh_pos (θ * (T - t))
    have hl := hc.log hpos.ne'
    have h2 := (hg.neg.add (tanh_deriv θ T t)).const_mul (z ^ 2 / θ ^ 3)
    have h := hl.add h2
    have hf : (fun s => 2 * γf θ z T s) = fun s =>
        Real.log ((Real.cosh ∘ fun s => θ * (T - s)) s) +
          z ^ 2 / θ ^ 3 * (-(θ * (T - s)) + Real.tanh (θ * (T - s))) := by
      funext s
      simp only [γf, Function.comp]
      ring
    rw [hf]
    refine h.congr_deriv ?_
    simp only [Vf, bf, Function.comp, Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · simp [Vf]
  · simp [bf]
  · simp [γf]

lemma exp_neg_half_log (A : ℝ) (hA : 0 < A) :
    Real.exp (-(Real.log A) / 2) = Real.sqrt A⁻¹ := by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]
  rw [show -Real.log A / 2 + -Real.log A / 2 = -Real.log A by ring, Real.exp_neg,
    Real.exp_log hA]

lemma part_two (θ T : ℝ) (hθ : 0 < θ) (hT : 0 < T) :
    ∫ z, Real.exp (-(γf θ z T 0)) ∂(gaussianReal 0 (θ ^ 2 / T).toNNReal) =
      Real.sqrt (θ * T / Real.sinh (θ * T)) := by
  set v : NNReal := (θ ^ 2 / T).toNNReal with hv
  have hvpos : 0 < θ ^ 2 / T := by positivity
  have hvr : (v : ℝ) = θ ^ 2 / T := by
    rw [hv, Real.coe_toNNReal _ hvpos.le]
  have hv0 : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := by rw [h0]; rfl
    rw [hvr] at this
    exact hvpos.ne' this
  set u := θ * T with hu
  have hupos : 0 < u := by positivity
  set A := Real.cosh u with hA
  have hApos : 0 < A := Real.cosh_pos u
  set c := (u - Real.tanh u) / (2 * θ ^ 3) with hc
  set B := (2 * (v : ℝ))⁻¹ - c with hB
  set K := (Real.sqrt (2 * Real.pi * v))⁻¹ with hK
  rw [integral_gaussianReal_eq_integral_smul hv0]
  have hpt : ∀ z : ℝ, gaussianPDFReal 0 v z • Real.exp (-(γf θ z T 0)) =
      (K * Real.exp (-(Real.log A) / 2)) * Real.exp (-B * z ^ 2) := by
    intro z
    rw [gaussianPDFReal_def, smul_eq_mul]
    simp only [γf, sub_zero]
    rw [mul_assoc, ← Real.exp_add, mul_assoc K, ← Real.exp_add, hK, hB, hc, hA, hu]
    congr 2
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_gaussian]
  have hsinh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hupos
  have hBval : B = Real.sinh u / (A * (2 * θ ^ 3)) := by
    rw [hB, hc, hvr, hA, Real.tanh_eq_sinh_div_cosh, hu]
    have := Real.cosh_pos (θ * T)
    field_simp
    ring
  rw [exp_neg_half_log A hApos, hK, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [hBval, hvr]
  field_simp
  ring

theorem solution_main : type_of% @OMA.S_arxiv_1909_02546.main :=
  ⟨fun θ z T hθ => part_one θ z T hθ, fun θ T hθ hT => part_two θ T hθ hT⟩

end OMA.P_arxiv_1909_02546

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_02546.main :=
  OMA.P_arxiv_1909_02546.solution_main
