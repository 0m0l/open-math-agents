import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2
-- Credit: @Whamp

/-! The normalized theta series at log scale t has kernel exp(t) exp(-z exp(t)-v).
Its j-th derivative at zero inserts a polynomial P_j(z), starting with 1 and
iterating P ↦ (1-X)P + X P'. The analytic step justifies these moments.
The arithmetic step asks for the vanishing of one parity of explicit moments
at a single positive scale. No Fourier transform or behavior near x=0 enters
the analytic hypothesis. Real analytic uniqueness propagates the resulting
local reflection to the full positive axis. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R2
open MeasureTheory Polynomial Set Filter
open scoped Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let moment := fun (c : ℝ) (j : ℕ) =>
      let P := ((fun p : ℝ[X] => (1-X)*p + X*p.derivative)^[j]) 1
      ∑' n : ℕ, (E.LFunction n : ℝ) * ∫ u : Fin (d-1) → ℝ,
        let z := c*n*Real.exp (-(∑ i,u i))
        P.eval z * Real.exp (-(z + ∑ i, Real.exp (u i)))
    let W := fun t : ℝ => ∫ u : Fin (d-1) → ℝ,
      Real.exp (-(t*Real.exp (-(∑ i,u i)) + ∑ i, Real.exp (u i)))
    let g := fun c t : ℝ => Real.exp t * ∑' n : ℕ, (E.LFunction n : ℝ) * W (c*n*Real.exp t)
    ∀ c : ℝ, 0 < c → AnalyticOnNhd ℝ (g c) univ ∧
      ∀ j : ℕ, iteratedDeriv j (g c) 0 = moment c j

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let moment := fun (c : ℝ) (j : ℕ) =>
      let P := ((fun p : ℝ[X] => (1-X)*p + X*p.derivative)^[j]) 1
      ∑' n : ℕ, (E.LFunction n : ℝ) * ∫ u : Fin (d-1) → ℝ,
        let z := c*n*Real.exp (-(∑ i,u i))
        P.eval z * Real.exp (-(z + ∑ i, Real.exp (u i)))
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ j : ℕ, (-1:ℝ)^j ≠ ε → moment c j = 0

/-- Differentiating the summand inserts the polynomial specified in the moment formula. -/
theorem kernel_polynomial_derivative (P : ℝ[X]) (a b t : ℝ) :
    let z := a*Real.exp t
    HasDerivAt (fun s : ℝ => Real.exp s * P.eval (a*Real.exp s) * Real.exp (-(a*Real.exp s+b)))
      (Real.exp t * (((1-X)*P+X*P.derivative).eval z) * Real.exp (-(z+b))) t := by
  let z := a*Real.exp t
  have hz : HasDerivAt (fun s : ℝ => a*Real.exp s) z t := (Real.hasDerivAt_exp t).const_mul a
  have h := ((Real.hasDerivAt_exp t).mul ((P.hasDerivAt z).comp t hz)).mul ((hz.add_const b).neg.exp)
  apply h.congr_deriv
  simp [z]
  ring

private theorem reflection_of_central_derivatives {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g univ)
    (ε : ℝ) (hj : ∀ j : ℕ, (-1:ℝ)^j ≠ ε → iteratedDeriv j g 0 = 0) :
    ∀ t, g (-t) = ε * g t := by
  let D := fun t : ℝ => g (-t) - ε * g t
  have ha (t : ℝ) : AnalyticAt ℝ D t :=
    ((hg _ (mem_univ _)).comp (analyticAt_id.neg)).sub (analyticAt_const.mul (hg t (mem_univ _)))
  have hd (i : ℕ) : iteratedDeriv i D 0 = 0 := by
    change iteratedDeriv i (fun t : ℝ => g (-t) - ε • g t) 0 = _
    have h₁ : AnalyticAt ℝ (fun t : ℝ => g (-t)) 0 := (hg _ (mem_univ _)).comp analyticAt_id.neg
    have h₂ : AnalyticAt ℝ (fun t : ℝ => ε • g t) 0 := (analyticAt_const (v:=ε)).mul (hg 0 (mem_univ 0))
    rw [iteratedDeriv_fun_sub h₁.contDiffAt h₂.contDiffAt,
      iteratedDeriv_comp_neg,iteratedDeriv_fun_const_smul_field,neg_zero,smul_eq_mul,smul_eq_mul]
    by_cases h : (-1:ℝ)^i = ε
    · rw [h,sub_self]
    · rw [hj i h]; ring
  have ht : analyticOrderAt D 0 = ⊤ := ENat.eq_top_iff_forall_ge.mpr fun n =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 0)).mpr (fun i _ => hd i)
  have hzero : D = 0 := AnalyticOnNhd.eq_of_eventuallyEq (fun t _ => ha t)
    (fun _ _ => analyticAt_const) (analyticOrderAt_eq_top.mp ht)
  exact fun t => sub_eq_zero.mp (congrFun hzero t)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1.H2 := by
  intro hA hM K _ _ _ E _
  obtain ⟨c,hc,ε,hε,hm⟩ := hM K E
  obtain ⟨hg,hj⟩ := hA K E c hc
  have refl := reflection_of_central_derivatives hg ε (fun j h => (hj j).trans (hm j h))
  let d := Module.finrank ℚ K
  let W := fun t : ℝ => ∫ u : Fin (d-1) → ℝ,
    Real.exp (-(t*Real.exp (-(∑ i,u i)) + ∑ i, Real.exp (u i)))
  let T := fun y : ℝ => ∑' n : ℕ, (E.LFunction n : ℝ)*W (c*n*y)
  have realSeries (y : ℝ) : (T y : ℂ) = ∑' n : ℕ, (E.LFunction n : ℂ)*(W (c*n*y) : ℂ) := by
    simp [T,Complex.ofReal_tsum]
  refine ⟨c,hc,(ε:ℂ),?_,?_⟩
  · rcases hε with rfl|rfl <;> norm_num
  · intro x hx
    have h := refl (Real.log x)
    change Real.exp (-(Real.log x)) * T (Real.exp (-(Real.log x))) =
      ε * (Real.exp (Real.log x) * T (Real.exp (Real.log x))) at h
    rw [Real.exp_neg,Real.exp_log hx] at h
    have hr : T (1/x) = ε*x^2*T x := by
      field_simp [ne_of_gt hx] at h
      linear_combination h
    have hh := congrArg ((↑) : ℝ → ℂ) hr
    push_cast at hh
    rw [realSeries,realSeries] at hh
    exact hh

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R2
