import OMAStatements.S_mo_380901
import Mathlib

open MeasureTheory Set Filter
namespace OMA_H_S

lemma dexp (r t : ℝ) : HasDerivAt (fun s => Real.exp (r * s)) (r * Real.exp (r * t)) t := by
  have := ((hasDerivAt_id t).const_mul r).exp
  simpa [mul_comm] using this

lemma dneg (t : ℝ) : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
  have := (hasDerivAt_neg t).exp
  simpa using this

lemma expint (c T : ℝ) (hc : c < 0) : IntegrableOn (fun s => Real.exp (c * s)) (Ioi T) ∧
    ∫ s in Ioi T, Real.exp (c * s) = -Real.exp (c * T) / c :=
  ⟨integrableOn_exp_mul_Ioi hc T, integral_exp_mul_Ioi hc T⟩

lemma notint (c T : ℝ) (hc : 0 ≤ c) : ¬ IntegrableOn (fun s => Real.exp (c * s)) (Ioi T) := by
  intro h
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioi (max T 0)) := by
    refine Integrable.mono' (h.mono_set (Ioi_subset_Ioi (le_max_left _ _))) aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have : 0 ≤ x := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx)
    simpa using Real.one_le_exp (mul_nonneg hc this)
  rw [integrableOn_const_iff] at h1
  simp at h1

lemma lin (T : ℝ) : Tendsto (fun R : ℝ => ∫ _ in T..R, (1 : ℝ)) atTop atTop := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  exact tendsto_atTop_add_const_right _ (-T) tendsto_id

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_380901.main := by
  refine ⟨fun t θ => ?_, fun t θ => ?_, fun T α => ?_, fun u a b hu hab ha => ?_, fun T r ξ t => ?_⟩
  · have h00 : OMA.S_mo_380901.cuspMetric t 0 0 = 1 := by simp [OMA.S_mo_380901.cuspMetric]
    have h11 : ∀ s, OMA.S_mo_380901.cuspMetric s 1 1 = Real.exp (-2 * s) := by
      intro s; simp [OMA.S_mo_380901.cuspMetric]
    have hdet : (OMA.S_mo_380901.cuspMetric t).det = Real.exp (-2 * t) := by
      simp [OMA.S_mo_380901.cuspMetric, Matrix.det_fin_two]
    have hinv : ∀ s : ℝ, (Real.exp (-2 * s))⁻¹ = Real.exp (2 * s) := by
      intro s; rw [← Real.exp_neg]; ring_nf
    have hi : IntegrableOn (fun s => Real.exp (-s)) (Ioi t) := by
      simpa using (OMA_H_S.expint (-1) t (by norm_num)).1
    refine ⟨⟨?_, ?_, h00, ?_⟩, ?_, ?_, hi.const_mul _, ?_, OMA_H_S.lin 0⟩
    · rw [hdet]; positivity
    · rw [hdet, show -2 * t = -t + -t by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    · rw [h11, hinv]
    · simp only [h11, hinv]
      exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)
    · have e : deriv (fun s => Real.exp (-s)) = fun s => -Real.exp (-s) :=
        funext fun s => (OMA_H_S.dneg s).deriv
      rw [e, (show HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t by
        simpa using (OMA_H_S.dneg t).fun_neg).deriv, neg_div, div_self (Real.exp_pos _).ne']
    · rw [integral_const_mul, integral_exp_neg_Ioi]
  · simp only [OMA.S_mo_380901.uhpMap, OMA.S_mo_380901.diskMap]
    have a1 : deriv (fun _ : ℝ => θ) t = 0 := deriv_const _ _
    have a2 : deriv (fun s : ℝ => Real.exp s) t = Real.exp t := (Real.hasDerivAt_exp t).deriv
    have a3 : deriv (fun φ : ℝ => φ) θ = 1 := deriv_id _
    have a4 : deriv (fun _ : ℝ => Real.exp t) θ = 0 := deriv_const _ _
    have b1 : deriv (fun s => Real.exp (-s) * Real.cos θ) t = -Real.exp (-t) * Real.cos θ :=
      ((OMA_H_S.dneg t).mul_const _).deriv
    have b2 : deriv (fun s => Real.exp (-s) * Real.sin θ) t = -Real.exp (-t) * Real.sin θ :=
      ((OMA_H_S.dneg t).mul_const _).deriv
    have b3 : deriv (fun φ => Real.exp (-t) * Real.cos φ) θ = Real.exp (-t) * -Real.sin θ :=
      ((Real.hasDerivAt_cos θ).const_mul _).deriv
    have b4 : deriv (fun φ => Real.exp (-t) * Real.sin φ) θ = Real.exp (-t) * Real.cos θ :=
      ((Real.hasDerivAt_sin θ).const_mul _).deriv
    rw [a1, a2, a3, a4, b1, b2, b3, b4]
    have h2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hp := Real.sin_sq_add_cos_sq θ
    have n : (Real.exp (-t) * Real.cos θ) ^ 2 + (Real.exp (-t) * Real.sin θ) ^ 2 = Real.exp (-t) ^ 2 := by
      linear_combination (Real.exp (-t)) ^ 2 * hp
    have d : (-Real.exp (-t) * Real.cos θ) ^ 2 + (-Real.exp (-t) * Real.sin θ) ^ 2 = Real.exp (-t) ^ 2 := by
      linear_combination (Real.exp (-t)) ^ 2 * hp
    refine ⟨?_, ?_, by ring, by rw [h2, n], by rw [h2, d], ?_, by ring, fun ht => ?_⟩
    · have := (Real.exp_pos t).ne'
      field_simp
      ring
    · rw [h2, Real.exp_neg]
      have := (Real.exp_pos t).ne'
      field_simp
      ring
    · rw [h2]; linear_combination (Real.exp (-t)) ^ 2 * hp
    · rw [d, n, Real.sqrt_sq (Real.exp_pos _).le, Real.log_exp]
      have := (Real.exp_pos (-t)).ne'
      have := ht.ne'
      field_simp
  · have e : (fun s => Real.exp (α * s) * Real.exp (-s)) = fun s => Real.exp ((α - 1) * s) := by
      funext s; rw [← Real.exp_add]; ring_nf
    rw [e]
    refine ⟨OMA_H_S.lin T, fun h => ?_, fun h => OMA_H_S.notint _ _ (by linarith)⟩
    have := OMA_H_S.expint (α - 1) T (by linarith)
    refine ⟨this.1, ?_⟩
    rw [this.2, neg_div, ← div_neg, neg_sub]
  · have hc : Continuous u := hu.continuous
    have hd : Continuous (deriv u) := hu.continuous_deriv le_rfl
    have hD : ∀ s, HasDerivAt u (deriv u s) s := fun s => (hu.differentiable one_ne_zero s).hasDerivAt
    refine ⟨fun hpos => ?_, ?_⟩
    · have h0 : ∀ s ∈ uIcc a b, s ≠ 0 := by
        intro s hs
        rw [uIcc_of_le hab] at hs
        exact (lt_of_lt_of_le hpos hs.1).ne'
      have c1 : ContinuousOn (fun s => u s / s) (uIcc a b) := hc.continuousOn.div continuousOn_id h0
      have i1 : IntervalIntegrable (fun s => (u s / s) ^ 2) volume a b := (c1.pow 2).intervalIntegrable
      have i2 : IntervalIntegrable (fun s => (u s / s) * deriv u s) volume a b :=
        (c1.mul hd.continuousOn).intervalIntegrable
      have i3 : IntervalIntegrable (fun s => (deriv u s) ^ 2) volume a b :=
        (hd.pow 2).intervalIntegrable _ _
      have key : ∫ s in a..b, ((u s / s) ^ 2 - 2 * ((u s / s) * deriv u s)) = -(u b) ^ 2 / b - -(u a) ^ 2 / a := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -(u s) ^ 2 / s) (fun s hs => ?_) (i1.sub (i2.const_mul 2))
        have hs0 := h0 s hs
        have := (((hD s).fun_pow 2).fun_neg).fun_div (hasDerivAt_id s) hs0
        refine this.congr_deriv ?_
        simp only [id]
        field_simp
        push_cast
        ring
      rw [intervalIntegral.integral_sub i1 (i2.const_mul 2), intervalIntegral.integral_const_mul, ha] at key
      simp at key
      have hI : ∫ s in a..b, (u s / s) ^ 2 = -(u b) ^ 2 / b + 2 * ∫ s in a..b, (u s / s) * deriv u s := by
        linarith
      refine ⟨hI, ?_⟩
      have nn : 0 ≤ ∫ s in a..b, ((u s / s) ^ 2 - 4 * ((u s / s) * deriv u s) + 4 * (deriv u s) ^ 2) :=
        intervalIntegral.integral_nonneg hab fun s _ => by
          nlinarith [sq_nonneg (u s / s - 2 * deriv u s)]
      rw [intervalIntegral.integral_add (i1.sub (i2.const_mul 4)) (i3.const_mul 4),
        intervalIntegral.integral_sub i1 (i2.const_mul 4), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at nn
      have : -(u b) ^ 2 / b ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by linarith)
      linarith
    · have i1 : IntervalIntegrable (fun s => Real.exp (-s) * (u s) ^ 2) volume a b :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have i2 : IntervalIntegrable (fun s => Real.exp (-s) * u s * deriv u s) volume a b :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have i3 : IntervalIntegrable (fun s => Real.exp (-s) * (deriv u s) ^ 2) volume a b :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have key : ∫ s in a..b, (2 * (Real.exp (-s) * u s * deriv u s) - Real.exp (-s) * (u s) ^ 2)
          = Real.exp (-b) * (u b) ^ 2 - Real.exp (-a) * (u a) ^ 2 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.exp (-s) * (u s) ^ 2) (fun s _ => ?_) ((i2.const_mul 2).sub i1)
        refine ((OMA_H_S.dneg s).fun_mul ((hD s).fun_pow 2)).congr_deriv ?_
        push_cast
        ring
      rw [intervalIntegral.integral_sub (i2.const_mul 2) i1, intervalIntegral.integral_const_mul, ha] at key
      simp at key
      have hI : ∫ s in a..b, Real.exp (-s) * (u s) ^ 2 = -Real.exp (-b) * (u b) ^ 2 + 2 * ∫ s in a..b, Real.exp (-s) * u s * deriv u s := by
        linarith
      refine ⟨hI, ?_⟩
      have nn : 0 ≤ ∫ s in a..b, (Real.exp (-s) * (u s) ^ 2 - 4 * (Real.exp (-s) * u s * deriv u s) + 4 * (Real.exp (-s) * (deriv u s) ^ 2)) :=
        intervalIntegral.integral_nonneg hab fun s _ => by
          nlinarith [mul_nonneg (Real.exp_pos (-s)).le (sq_nonneg (u s - 2 * deriv u s))]
      rw [intervalIntegral.integral_add (i1.sub (i2.const_mul 4)) (i3.const_mul 4),
        intervalIntegral.integral_sub i1 (i2.const_mul 4), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at nn
      have : 0 ≤ Real.exp (-b) * (u b) ^ 2 := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      linarith
  · have e : (fun s => Real.exp (-s) * (Real.exp (r * s)) ^ 2) = fun s => Real.exp ((2 * r - 1) * s) := by
      funext s; rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    refine ⟨?_, ?_, ?_, fun h => ?_⟩
    · unfold OMA.S_mo_380901.cuspLap
      have d1 : deriv (fun s => Real.exp (r * s)) = fun s => r * Real.exp (r * s) :=
        funext fun s => (OMA_H_S.dexp r s).deriv
      rw [d1, ((OMA_H_S.dexp r t).const_mul r).deriv]
      ring
    · unfold OMA.S_mo_380901.cuspLap
      have he : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (s / 2) * (1 / 2)) s :=
        fun s => ((hasDerivAt_id s).div_const 2).exp
      have hx : ∀ s : ℝ, HasDerivAt (fun s => ξ * s) ξ s := fun s => by
        simpa using (hasDerivAt_id s).const_mul ξ
      have d1 : deriv (fun s => Real.exp (s / 2) * Real.cos (ξ * s)) = fun s =>
          Real.exp (s / 2) * (1 / 2) * Real.cos (ξ * s) + Real.exp (s / 2) * (-Real.sin (ξ * s) * ξ) :=
        funext fun s => ((he s).mul (hx s).cos).deriv
      have d2 := ((((he t).mul_const (1/2)).fun_mul (hx t).cos).fun_add
        ((he t).fun_mul (((hx t).sin.fun_neg).mul_const ξ))).deriv
      rw [d1, d2]
      ring
    · rw [e]
      constructor
      · intro h
        by_contra hr
        exact OMA_H_S.notint _ _ (by linarith) h
      · intro h
        exact (OMA_H_S.expint _ T (by linarith)).1
    · rw [e, (OMA_H_S.expint _ T (by linarith)).2, neg_div, ← div_neg, neg_sub]
