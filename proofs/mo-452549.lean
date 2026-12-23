import OMAStatements.S_mo_452549
import Mathlib

-- Credit: @joaonevess, original Lean proof in #83756.
-- Source: https://mathoverflow.net/questions/452549
-- Christian Remling's answer gives the gluing argument, https://mathoverflow.net/a/452620.

open MeasureTheory Complex Set

namespace ZetaAux

noncomputable def transform (μ : Measure ℝ) (S : Set ℝ) (z : ℂ) : ℂ :=
  ∫ ξ in S, cexp (-I * z * ξ) ∂μ

lemma norm_exp_eq (z : ℂ) (ξ : ℝ) : ‖cexp (-I * z * ξ)‖ = Real.exp (z.im * ξ) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- The same exponential bound works on both half-planes, including the real axis. -/
lemma transform_regular (μ : Measure ℝ) [IsFiniteMeasure μ] (S T : Set ℝ)
    (hS : MeasurableSet S) (hsign : ∀ t ∈ T, ∀ ξ ∈ S, t * ξ ≤ 0) :
    ContinuousOn (transform μ S) {z | z.im ∈ T} ∧
    ∀ z : ℂ, z.im ∈ interior T → DifferentiableAt ℂ (transform μ S) z := by
  have hbound (t : ℝ) (ht : t ∈ T) :
      ∀ᵐ ξ ∂μ.restrict S, Real.exp (t * ξ) ≤ 1 := by
    rw [ae_restrict_iff' hS]
    exact Filter.Eventually.of_forall fun ξ hξ => Real.exp_le_one_iff.mpr (hsign t ht ξ hξ)
  constructor
  · apply continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
    · intro z _
      exact (by fun_prop : Continuous fun ξ : ℝ => cexp (-I * z * ξ)).aestronglyMeasurable
    · intro z hz
      simpa only [norm_exp_eq] using hbound z.im hz
    · exact integrable_const 1
    · exact Filter.Eventually.of_forall fun ξ =>
        (by fun_prop : Continuous fun z : ℂ => cexp (-I * z * ξ)).continuousOn
  · have hset : T ⊆ ProbabilityTheory.integrableExpSet id (μ.restrict S) := by
      intro t ht
      simp only [ProbabilityTheory.integrableExpSet, mem_ofPred_eq, id]
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hbound t ht
    intro z hz
    have h : (-I * z).re ∈ interior (ProbabilityTheory.integrableExpSet id (μ.restrict S)) := by
      apply interior_mono hset
      simpa using hz
    change DifferentiableAt ℂ
      (ProbabilityTheory.complexMGF id (μ.restrict S) ∘ fun w : ℂ => -I * w) z
    exact (ProbabilityTheory.hasDerivAt_complexMGF h).differentiableAt.comp z
      (by fun_prop : DifferentiableAt ℂ (fun w => -I * w) z)

/-- Continuous on ℂ and holomorphic off the real axis implies entire. -/
lemma entire_of_off_real (G : ℂ → ℂ) (hc : Continuous G)
    (hd : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℂ G z) : Differentiable ℂ G := by
  have hcons : IsConservativeOn G univ := by
    intro z w _
    rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
    -- Split at height zero. Each oriented rectangle then has a side on the real axis.
    have hsplit (a b : ℂ) (h : a.im = 0 ∨ b.im = 0) :=
      Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn G a b
        hc.continuousOn (by
          intro u hu
          refine (hd u ?_).differentiableWithinAt
          intro h0
          have hy : u.im ∈ Ioo (min a.im b.im) (max a.im b.im) := hu.2
          simp only [mem_Ioo, min_lt_iff, lt_max_iff] at hy
          rcases h with h | h <;> rcases hy with ⟨h₁ | h₁, h₂ | h₂⟩ <;> linarith)
    have e1 := hsplit z ⟨w.re, 0⟩ (Or.inr rfl)
    have e2 := hsplit ⟨z.re, 0⟩ w (Or.inl rfl)
    simp only at e1 e2
    have i1 : ∀ c : ℝ, ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => G (c + y * I))
        MeasureSpace.volume a b := fun c a b =>
      (hc.comp (by fun_prop)).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1 w.re z.im 0) (i1 w.re 0 w.im),
      ← intervalIntegral.integral_add_adjacent_intervals (i1 z.re z.im 0) (i1 z.re 0 w.im)]
    simp only [ofReal_zero, zero_mul, add_zero] at e1 e2 ⊢
    rw [smul_add, smul_add]
    linear_combination e1 + e2
  exact differentiableOn_univ.mp ((hcons.isExactOn_univ hc).differentiableOn isOpen_univ)

end ZetaAux

open ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_452549.main := by
  intro μ hμ f hf hfx
  classical
  obtain ⟨cg, dg⟩ := transform_regular μ (Ici 0) (Iic 0) measurableSet_Ici
    (fun _ ht _ hξ => mul_nonpos_of_nonpos_of_nonneg ht hξ)
  obtain ⟨ch, dh⟩ := transform_regular μ (Iio 0) (Ici 0) measurableSet_Iio
    (fun _ ht _ hξ => mul_nonpos_of_nonneg_of_nonpos ht (le_of_lt hξ))
  rw [interior_Iic] at dg
  rw [interior_Ici] at dh
  let gm := transform μ (Ici 0)
  let hp := transform μ (Iio 0)
  let G : ℂ → ℂ := fun z => if z.im ≤ 0 then gm z else f z - hp z
  have hagree : ∀ z : ℂ, z.im = 0 → gm z = f z - hp z := by
    intro z hz
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
    unfold gm hp transform
    rw [eq_sub_iff_add_eq, hz', hfx z.re, ← Set.compl_Ici]
    apply integral_add_compl measurableSet_Ici
    refine Integrable.mono' (integrable_const (1:ℝ))
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine Filter.Eventually.of_forall fun ξ => ?_
    rw [norm_exp_eq]
    simp
  have hGc : Continuous G := by
    apply continuous_if_le Complex.continuous_im continuous_const
    · exact cg
    · exact hf.continuous.continuousOn.sub ch
    · exact hagree
  have hGd : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℂ G z := by
    intro z hz
    rcases lt_or_gt_of_ne hz with h | h
    · refine (dg z h).congr_of_eventuallyEq ?_
      have hopen : IsOpen {u : ℂ | u.im < 0} := isOpen_lt Complex.continuous_im continuous_const
      filter_upwards [hopen.mem_nhds h] with u hu
      simp [G, gm, hu.le]
    · refine ((hf z).sub (dh z h)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [hopen.mem_nhds h] with u hu
      simp [G, hp, not_le.mpr hu]
  refine ⟨G, entire_of_off_real G hGc hGd, fun x => ?_⟩
  simp [G, gm, transform]
