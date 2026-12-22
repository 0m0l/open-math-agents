import OMAStatements.S_mo_268118
import Mathlib


theorem Y268118_pow (s t : ℂ) (ht : t ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℂ => u ^ s) (s * t ^ s * t⁻¹) t := by
  have h := (Complex.hasStrictDerivAt_cpow_const (c := s) ht).hasDerivAt
  rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero ht), Complex.cpow_one] at h
  exact h.congr_deriv (by rw [div_eq_mul_inv]; ring)

theorem Y268118_exp (b p t : ℂ) (ht : t ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℂ => Complex.exp (-(b * t ^ p / p)))
      (Complex.exp (-(b * t ^ p / p)) * (-(b * (p * t ^ p * t⁻¹) / p))) t :=
  (((Y268118_pow p t ht).const_mul b).div_const p).neg.cexp

theorem OMA.solution : type_of% @OMA.S_mo_268118.main := by
  intro a b c d p q x f hp hq hx hf α y z
  have hα : α = (1 - a) / 2 := rfl
  have hy : y = fun t => t ^ α * Complex.exp (-(b * t ^ p / p)) * f (t ^ q) := rfl
  have hz : z = x ^ q := rfl
  clear_value α y z
  subst hy hz
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  have hfd : ∀ᶠ w in nhds (x ^ q), DifferentiableAt ℂ f w :=
    (hf.eventually (by simp)).mono (fun w hw => hw.differentiableAt (by simp))
  have hfa : AnalyticAt ℂ f (x ^ q) := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hfd
    exact DifferentiableOn.analyticAt (fun w hw => (hball hw).differentiableWithinAt)
      (Metric.ball_mem_nhds _ hε)
  have hfa' : ∀ᶠ w in nhds (x ^ q), HasDerivAt f (deriv f w) w :=
    hfa.eventually_analyticAt.mono (fun w hw => hw.differentiableAt.hasDerivAt)
  have hf2 : HasDerivAt (deriv f) (deriv (deriv f) (x ^ q)) (x ^ q) :=
    hfa.deriv.differentiableAt.hasDerivAt
  have hcq : ContinuousAt (fun t : ℂ => t ^ q) x := (Y268118_pow q x hx).continuousAt
  have hev : ∀ᶠ t in nhds x, t ∈ Complex.slitPlane ∧ HasDerivAt f (deriv f (t ^ q)) (t ^ q) :=
    Filter.Eventually.and (show ∀ᶠ t in nhds x, t ∈ Complex.slitPlane from
      Complex.isOpen_slitPlane.mem_nhds hx) (hcq.tendsto.eventually hfa')
  set Y1 : ℂ → ℂ := fun t => Complex.exp (-(b * t ^ p / p)) *
    ((α - b * t ^ p) * t ^ α * f (t ^ q) + q * t ^ α * t ^ q * deriv f (t ^ q)) * t⁻¹
    with hY1def
  have hY1 : ∀ᶠ t in nhds x, HasDerivAt
      (fun t => t ^ α * Complex.exp (-(b * t ^ p / p)) * f (t ^ q)) (Y1 t) t := by
    filter_upwards [hev] with t ⟨ht, hft⟩
    have h := ((Y268118_pow α t ht).mul (Y268118_exp b p t ht)).mul
      (hft.comp t (Y268118_pow q t ht))
    refine h.congr_deriv ?_
    have ht0 : t ≠ 0 := Complex.slitPlane_ne_zero ht
    simp only [hY1def, Function.comp_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    field_simp
    ring
  have hdeq : deriv (fun t => t ^ α * Complex.exp (-(b * t ^ p / p)) * f (t ^ q)) =ᶠ[nhds x] Y1 :=
    hY1.mono (fun t ht => ht.deriv)
  rw [hdeq.deriv_eq, hY1.self_of_nhds.deriv]
  have hfx : HasDerivAt f (deriv f (x ^ q)) (x ^ q) := hfa'.self_of_nhds
  have g1 := (hasDerivAt_const x α).sub ((Y268118_pow p x hx).const_mul b)
  have g2 := (g1.mul (Y268118_pow α x hx)).mul (hfx.comp x (Y268118_pow q x hx))
  have g3 := (((Y268118_pow α x hx).const_mul q).mul (Y268118_pow q x hx)).mul
    (hf2.comp x (Y268118_pow q x hx))
  have hD : HasDerivAt Y1 _ x := ((Y268118_exp b p x hx).mul (g2.add g3)).mul (hasDerivAt_inv hx0)
  rw [hD.deriv]
  have ha : a = 1 - 2 * α := by rw [hα]; ring
  have h2q : x ^ (2 * q) = x ^ q * x ^ q := by
    rw [two_mul, Complex.cpow_add _ _ hx0]
  have h2p : x ^ (2 * p) = x ^ p * x ^ p := by
    rw [two_mul, Complex.cpow_add _ _ hx0]
  have hxα : x ^ α ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hx0)
  have hK : x ^ α * Complex.exp (-(b * x ^ p / p)) * q ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hxα (Complex.exp_ne_zero _)) (pow_ne_zero 2 hq)
  have key : ∀ L R : ℂ, L = (x ^ α * Complex.exp (-(b * x ^ p / p)) * q ^ 2) * R →
      (L = 0 ↔ R = 0) := by
    intro L R h; rw [h, mul_eq_zero, or_iff_right hK]
  apply key
  rw [h2q, h2p, ha]
  simp only [hY1def, Function.comp_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring
