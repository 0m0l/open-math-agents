import OMAStatements.S_mo_455109
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace MO455109
open OMA.S_mo_455109

/-- First and second derivative of a twice continuously differentiable function. -/
theorem c2_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℝ) :
    HasDerivAt f (deriv f z) z ∧ HasDerivAt (deriv f) (deriv (deriv f) z) z :=
  ⟨((hf.differentiable two_ne_zero) z).hasDerivAt, (hf.differentiable_deriv_two z).hasDerivAt⟩

/-- Expanded form of the forward operator on twice continuously differentiable data. -/
theorem forward_eq {b v f : ℝ → ℝ} (hb : ContDiff ℝ 2 b) (hv : ContDiff ℝ 2 v)
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    forward b v f x = -(deriv b x * f x + b x * deriv f x) +
      (deriv (deriv v) x * f x + deriv v x * deriv f x +
        (deriv v x * deriv f x + v x * deriv (deriv f) x)) / 2 := by
  have hb1 := fun z => (c2_hasDerivAt hb z).1
  have hv1 := fun z => (c2_hasDerivAt hv z).1
  have hv2 := fun z => (c2_hasDerivAt hv z).2
  have hf1 := fun z => (c2_hasDerivAt hf z).1
  have hf2 := fun z => (c2_hasDerivAt hf z).2
  have e1 : deriv (fun z => b z * f z) x = deriv b x * f x + b x * deriv f x :=
    ((hb1 x).fun_mul (hf1 x)).deriv
  have e2 : deriv (fun z => v z * f z) = fun z => deriv v z * f z + v z * deriv f z := by
    funext z
    exact ((hv1 z).fun_mul (hf1 z)).deriv
  have e3 : deriv (fun z => deriv v z * f z + v z * deriv f z) x =
      deriv (deriv v) x * f x + deriv v x * deriv f x +
        (deriv v x * deriv f x + v x * deriv (deriv f) x) :=
    (((hv2 x).fun_mul (hf1 x)).fun_add ((hv1 x).fun_mul (hf2 x))).deriv
  have key : forward b v f x =
      -deriv (fun z => b z * f z) x + deriv (deriv (fun z => v z * f z)) x / 2 := rfl
  rw [key, e1, e2, e3]

/-- The forward operator with the bridge drift, applied to the product density. -/
theorem bridge_identity (b v r P : ℝ → ℝ) (hb : ContDiff ℝ 2 b) (hv : ContDiff ℝ 2 v)
    (hr : ContDiff ℝ 2 r) (hP : ContDiff ℝ 2 P) (hP0 : ∀ z, P z ≠ 0) (x : ℝ) :
    forward (fun z => b z + v z * deriv P z / P z) v (fun z => r z * P z) x =
      forward b v r x * P x - r x * generator b v P x := by
  have hb1 := fun z => (c2_hasDerivAt hb z).1
  have hv1 := fun z => (c2_hasDerivAt hv z).1
  have hv2 := fun z => (c2_hasDerivAt hv z).2
  have hr1 := fun z => (c2_hasDerivAt hr z).1
  have hr2 := fun z => (c2_hasDerivAt hr z).2
  have hP1 := fun z => (c2_hasDerivAt hP z).1
  have hP2 := fun z => (c2_hasDerivAt hP z).2
  have e1 : (fun z => (b z + v z * deriv P z / P z) * (r z * P z)) =
      fun z => b z * r z * P z + v z * r z * deriv P z := by
    funext z
    have h0 := hP0 z
    field_simp
  have e1' : deriv (fun z => b z * r z * P z + v z * r z * deriv P z) x =
      (deriv b x * r x + b x * deriv r x) * P x + b x * r x * deriv P x +
        ((deriv v x * r x + v x * deriv r x) * deriv P x + v x * r x * deriv (deriv P) x) :=
    ((((hb1 x).fun_mul (hr1 x)).fun_mul (hP1 x)).fun_add
      (((hv1 x).fun_mul (hr1 x)).fun_mul (hP2 x))).deriv
  have e2 : deriv (fun z => v z * (r z * P z)) =
      fun z => deriv v z * (r z * P z) + v z * (deriv r z * P z + r z * deriv P z) := by
    funext z
    exact ((hv1 z).fun_mul ((hr1 z).fun_mul (hP1 z))).deriv
  have e3 : deriv (fun z => deriv v z * (r z * P z) +
        v z * (deriv r z * P z + r z * deriv P z)) x =
      deriv (deriv v) x * (r x * P x) + deriv v x * (deriv r x * P x + r x * deriv P x) +
        (deriv v x * (deriv r x * P x + r x * deriv P x) +
          v x * (deriv (deriv r) x * P x + deriv r x * deriv P x +
            (deriv r x * deriv P x + r x * deriv (deriv P) x))) :=
    (((hv2 x).fun_mul ((hr1 x).fun_mul (hP1 x))).fun_add
      ((hv1 x).fun_mul (((hr2 x).fun_mul (hP1 x)).fun_add ((hr1 x).fun_mul (hP2 x))))).deriv
  have key : forward (fun z => b z + v z * deriv P z / P z) v (fun z => r z * P z) x =
      -deriv (fun z => (b z + v z * deriv P z / P z) * (r z * P z)) x +
        deriv (deriv (fun z => v z * (r z * P z))) x / 2 := rfl
  have kg : generator b v P x = b x * deriv P x + v x * deriv (deriv P) x / 2 := rfl
  rw [key, e1, e1', e2, e3, forward_eq hb hv hr x, kg]
  ring

/-- Minus the forward operator with the reverse-time drift, applied to the product density. -/
theorem reverse_identity (b v r P : ℝ → ℝ) (hb : ContDiff ℝ 2 b) (hv : ContDiff ℝ 2 v)
    (hr : ContDiff ℝ 2 r) (hP : ContDiff ℝ 2 P) (hr0 : ∀ z, r z ≠ 0) (x : ℝ) :
    -forward (fun z => -b z + deriv (fun w => v w * r w) z / r z) v (fun z => r z * P z) x =
      forward b v r x * P x - r x * generator b v P x := by
  have hb1 := fun z => (c2_hasDerivAt hb z).1
  have hv1 := fun z => (c2_hasDerivAt hv z).1
  have hv2 := fun z => (c2_hasDerivAt hv z).2
  have hr1 := fun z => (c2_hasDerivAt hr z).1
  have hr2 := fun z => (c2_hasDerivAt hr z).2
  have hP1 := fun z => (c2_hasDerivAt hP z).1
  have hP2 := fun z => (c2_hasDerivAt hP z).2
  have evr : ∀ z, deriv (fun w => v w * r w) z = deriv v z * r z + v z * deriv r z :=
    fun z => ((hv1 z).fun_mul (hr1 z)).deriv
  have e1 : (fun z => (-b z + deriv (fun w => v w * r w) z / r z) * (r z * P z)) =
      fun z => -(b z * r z * P z) + (deriv v z * r z + v z * deriv r z) * P z := by
    funext z
    have h0 := hr0 z
    rw [evr z]
    field_simp
  have e1' : deriv (fun z => -(b z * r z * P z) +
        (deriv v z * r z + v z * deriv r z) * P z) x =
      -((deriv b x * r x + b x * deriv r x) * P x + b x * r x * deriv P x) +
        ((deriv (deriv v) x * r x + deriv v x * deriv r x +
            (deriv v x * deriv r x + v x * deriv (deriv r) x)) * P x +
          (deriv v x * r x + v x * deriv r x) * deriv P x) :=
    ((((hb1 x).fun_mul (hr1 x)).fun_mul (hP1 x)).fun_neg.fun_add
      ((((hv2 x).fun_mul (hr1 x)).fun_add ((hv1 x).fun_mul (hr2 x))).fun_mul (hP1 x))).deriv
  have e2 : deriv (fun z => v z * (r z * P z)) =
      fun z => deriv v z * (r z * P z) + v z * (deriv r z * P z + r z * deriv P z) := by
    funext z
    exact ((hv1 z).fun_mul ((hr1 z).fun_mul (hP1 z))).deriv
  have e3 : deriv (fun z => deriv v z * (r z * P z) +
        v z * (deriv r z * P z + r z * deriv P z)) x =
      deriv (deriv v) x * (r x * P x) + deriv v x * (deriv r x * P x + r x * deriv P x) +
        (deriv v x * (deriv r x * P x + r x * deriv P x) +
          v x * (deriv (deriv r) x * P x + deriv r x * deriv P x +
            (deriv r x * deriv P x + r x * deriv (deriv P) x))) :=
    (((hv2 x).fun_mul ((hr1 x).fun_mul (hP1 x))).fun_add
      ((hv1 x).fun_mul (((hr2 x).fun_mul (hP1 x)).fun_add ((hr1 x).fun_mul (hP2 x))))).deriv
  have key : forward (fun z => -b z + deriv (fun w => v w * r w) z / r z) v
        (fun z => r z * P z) x =
      -deriv (fun z => (-b z + deriv (fun w => v w * r w) z / r z) * (r z * P z)) x +
        deriv (deriv (fun z => v z * (r z * P z))) x / 2 := rfl
  have kg : generator b v P x = b x * deriv P x + v x * deriv (deriv P) x / 2 := rfl
  rw [key, e1, e1', e2, e3, forward_eq hb hv hr x, kg]
  ring

/-- The forward operator commutes with multiplication by a constant (no regularity needed). -/
theorem forward_const_mul (b v P : ℝ → ℝ) (c y : ℝ) :
    forward b v (fun z => c * P z) y = c * forward b v P y := by
  have e1 : (fun z => b z * (c * P z)) = fun z => c * (b z * P z) := by
    funext z; ring
  have e2 : (fun z => v z * (c * P z)) = fun z => c * (v z * P z) := by
    funext z; ring
  have e3 : deriv (fun z => c * (v z * P z)) = fun z => c * deriv (fun w => v w * P w) z :=
    deriv_const_mul_field' c
  have e4 : deriv (fun z => c * (b z * P z)) y = c * deriv (fun w => b w * P w) y :=
    deriv_const_mul_field c
  have e5 : deriv (fun z => c * deriv (fun w => v w * P w) z) y =
      c * deriv (deriv (fun w => v w * P w)) y :=
    deriv_const_mul_field c
  have key : forward b v (fun z => c * P z) y =
      -deriv (fun z => b z * (c * P z)) y + deriv (deriv (fun z => v z * (c * P z))) y / 2 := rfl
  have key2 : forward b v P y =
      -deriv (fun w => b w * P w) y + deriv (deriv (fun w => v w * P w)) y / 2 := rfl
  rw [key, key2, e1, e2, e3, e4, e5]
  ring

/-- Derivative of the lag density along the diagonal time shift. -/
theorem lag_hasDerivAt {b a r : OMA.S_mo_455109.Field} {p : Transition}
    (h : ClassicalData b a r p) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s => lagDensity r p δ s x y)
      (forward (b t) (variance a t) (r t) x * p (t, t + δ) x y +
        r t x * (deriv (fun s => p (s, t + δ) x y) t + deriv (fun s => p (t, s) x y) (t + δ)))
      t := by
  obtain ⟨L, hF⟩ : ∃ L, HasFDerivAt (fun z : ℝ × ℝ => p z x y) L (t, t + δ) :=
    ⟨_, (h.time_regular t ht (t + δ) (by linarith) x y).hasFDerivAt⟩
  have hg : HasDerivAt (fun s : ℝ => (s, s + δ)) ((1 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).add_const δ)
  have hg1 : HasDerivAt (fun s : ℝ => (s, t + δ)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (t + δ))
  have hg2 : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) (t + δ) :=
    (hasDerivAt_const (t + δ) t).prodMk (hasDerivAt_id' (t + δ))
  have hc : HasDerivAt (fun s => p (s, s + δ) x y) (L (1, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, s + δ)) t hF hg
  have hc1 : HasDerivAt (fun s => p (s, t + δ) x y) (L (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t + δ)) t hF hg1
  have hc2 : HasDerivAt (fun s => p (t, s) x y) (L (0, 1)) (t + δ) :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (t, s)) (t + δ) hF hg2
  have hadd : L (1, 1) = L (1, 0) + L (0, 1) := by
    rw [← map_add]
    simp
  rw [hc1.deriv, hc2.deriv, ← hadd]
  exact (h.marginal_forward t ht x).fun_mul hc

/-- The composition product of the two densities has the product density. -/
theorem joint_density (R : ℝ → ℝ) (P : ℝ → ℝ → ℝ) (hR : Measurable R) (hR0 : ∀ z, 0 ≤ R z)
    (hP : Measurable (Function.uncurry P))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (hm : μ = volume.withDensity (fun x => ENNReal.ofReal (R x)))
    (hK : ∀ x, K x = volume.withDensity (fun y => ENNReal.ofReal (P x y))) :
    μ ⊗ₘ K = volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (R z.1 * P z.1 z.2)) := by
  have hP' : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (P z.1 z.2)) :=
    Measurable.ennreal_ofReal hP
  have hD : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (R z.1 * P z.1 z.2)) :=
    Measurable.ennreal_ofReal ((hR.comp measurable_fst).mul hP)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf, lintegral_withDensity_eq_lintegral_mul _ hD hf,
    Measure.volume_eq_prod, lintegral_prod _ (hD.mul hf).aemeasurable]
  have hinner : ∀ x, ∫⁻ y, f (x, y) ∂(K x) = ∫⁻ y, ENNReal.ofReal (P x y) * f (x, y) := by
    intro x
    have m1 : Measurable (fun y => ENNReal.ofReal (P x y)) := hP'.comp measurable_prodMk_left
    have m2 : Measurable (fun y => f (x, y)) := hf.comp measurable_prodMk_left
    rw [hK x, lintegral_withDensity_eq_lintegral_mul _ m1 m2]
    rfl
  have hmeas : Measurable (fun x => ∫⁻ y, ENNReal.ofReal (P x y) * f (x, y)) :=
    (hP'.mul hf).lintegral_prod_right'
  simp_rw [hinner]
  rw [hm, lintegral_withDensity_eq_lintegral_mul _ hR.ennreal_ofReal hmeas]
  refine lintegral_congr fun x => ?_
  have hy : Measurable (fun y => ENNReal.ofReal (P x y) * f (x, y)) :=
    (hP'.mul hf).comp measurable_prodMk_left
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ hy]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_mul (hR0 x), mul_assoc]

end MO455109

theorem OMA.solution : type_of% @OMA.S_mo_455109.main := by
  intro b a r p h δ t hδ ht hr hp hmk μ _ K _ hm hK
  have htu : t < t + δ := by linarith
  refine ⟨?_, fun x y => ?_⟩
  · exact MO455109.joint_density (r t) (p (t, t + δ))
      (h.marginal_smooth t ht).continuous.measurable (fun z => (hr z).le) hmk μ K hm hK
  · have hD := MO455109.lag_hasDerivAt h hδ ht x y
    have hkb := h.kernel_backward t ht (t + δ) htu x y
    have hkf := h.kernel_forward t ht (t + δ) htu x y
    have hy : OMA.S_mo_455109.forward (b (t + δ)) (OMA.S_mo_455109.variance a (t + δ))
          (OMA.S_mo_455109.lagDensity r p δ t x) y =
        r t x * OMA.S_mo_455109.forward (b (t + δ)) (OMA.S_mo_455109.variance a (t + δ))
          (fun z => p (t, t + δ) x z) y :=
      MO455109.forward_const_mul (b (t + δ)) (OMA.S_mo_455109.variance a (t + δ))
        (fun z => p (t, t + δ) x z) (r t x) y
    have h1 : OMA.S_mo_455109.forward (OMA.S_mo_455109.bridgeDrift b a p δ t y)
          (OMA.S_mo_455109.variance a t) (fun z => OMA.S_mo_455109.lagDensity r p δ t z y) x =
        OMA.S_mo_455109.forward (b t) (OMA.S_mo_455109.variance a t) (r t) x * p (t, t + δ) x y -
          r t x * OMA.S_mo_455109.generator (b t) (OMA.S_mo_455109.variance a t)
            (fun z => p (t, t + δ) z y) x :=
      MO455109.bridge_identity (b t) (OMA.S_mo_455109.variance a t) (r t)
        (fun z => p (t, t + δ) z y) (h.drift_smooth t ht) (h.variance_smooth t ht)
        (h.marginal_smooth t ht) (h.kernel_smooth t ht (t + δ) htu y)
        (fun z => (hp z y).ne') x
    have h2 : -OMA.S_mo_455109.forward (OMA.S_mo_455109.reverseDrift b a r t)
          (OMA.S_mo_455109.variance a t) (fun z => OMA.S_mo_455109.lagDensity r p δ t z y) x =
        OMA.S_mo_455109.forward (b t) (OMA.S_mo_455109.variance a t) (r t) x * p (t, t + δ) x y -
          r t x * OMA.S_mo_455109.generator (b t) (OMA.S_mo_455109.variance a t)
            (fun z => p (t, t + δ) z y) x :=
      MO455109.reverse_identity (b t) (OMA.S_mo_455109.variance a t) (r t)
        (fun z => p (t, t + δ) z y) (h.drift_smooth t ht) (h.variance_smooth t ht)
        (h.marginal_smooth t ht) (h.kernel_smooth t ht (t + δ) htu y)
        (fun z => (hr z).ne') x
    rw [h1, h2, hy, ← hkf]
    rw [hkb] at hD
    have e : OMA.S_mo_455109.forward (b t) (OMA.S_mo_455109.variance a t) (r t) x *
          p (t, t + δ) x y -
        r t x * OMA.S_mo_455109.generator (b t) (OMA.S_mo_455109.variance a t)
          (fun z => p (t, t + δ) z y) x +
        r t x * deriv (fun s => p (t, s) x y) (t + δ) =
        OMA.S_mo_455109.forward (b t) (OMA.S_mo_455109.variance a t) (r t) x *
          p (t, t + δ) x y +
        r t x * (-OMA.S_mo_455109.generator (b t) (OMA.S_mo_455109.variance a t)
          (fun z => p (t, t + δ) z y) x + deriv (fun s => p (t, s) x y) (t + δ)) := by
      ring
    rw [e]
    exact ⟨hD, hD⟩
