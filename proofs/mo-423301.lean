import OMAStatements.S_mo_423301
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open Set MeasureTheory

namespace OMA.S_mo_423301.Helpers

private theorem ibp {R : ℝ} (hR : 0 ≤ R) {u v du dv : ℝ → ℝ}
    (hu : ∀ x ∈ Icc 0 R, HasDerivAt u (du x) x)
    (hv : ∀ x ∈ Icc 0 R, HasDerivAt v (dv x) x)
    (hdu : ContinuousOn du (Icc 0 R)) (hdv : ContinuousOn dv (Icc 0 R))
    (hb : u R * v R = u 0 * v 0) :
    (∫ x in 0..R, u x * dv x) = -(∫ x in 0..R, du x * v x) := by
  have hc : ContinuousOn u (Icc 0 R) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn v (Icc 0 R) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => u x * v x) (f' := fun x => du x * v x + u x * dv x)
    (a := 0) (b := R)
    (fun x hx => by
      rw [uIcc_of_le hR] at hx
      exact (hu x hx).mul (hv x hx))
    (((hdu.mul hd).add (hc.mul hdv)).intervalIntegrable_of_Icc hR)
  erw [intervalIntegral.integral_add ((hdu.mul hd).intervalIntegrable_of_Icc hR)
    ((hc.mul hdv).intervalIntegrable_of_Icc hR), hb, sub_self] at hi
  exact eq_neg_of_add_eq_zero_right hi

end OMA.S_mo_423301.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_423301.main := by
  intro R t p pt b σ qx qxx bx ρ f df ddf hR ht hf0 hf hdf hcd hcd₂ hp hq hqx hb
    hcq hcq₂ hcb hct hpde hinit hbd
  have hcf : ContinuousOn f (Icc 0 R) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have spatial (s : ℝ) (hs : s ∈ Icc 0 t) :
      (∫ x in 0..R, f x * pt s x) =
        ∫ x in 0..R, (b s x * df x + (σ s x) ^ 2 / 2 * ddf x) * p s x := by
    obtain ⟨hp0, hpR, hqR⟩ := hbd s hs
    have hcq₀ : ContinuousOn (fun x => (σ s x) ^ 2 * p s x) (Icc 0 R) :=
      fun x hx => (hq s hs x hx).continuousAt.continuousWithinAt
    have hcb₀ : ContinuousOn (fun x => b s x * p s x) (Icc 0 R) :=
      fun x hx => (hb s hs x hx).continuousAt.continuousWithinAt
    have id₁ := S_mo_423301.Helpers.ibp hR hf (hqx s hs) hcd (hcq₂ s hs)
      (by rw [hf0, hqR, mul_zero, zero_mul])
    have id₂ := S_mo_423301.Helpers.ibp hR hdf (hq s hs) hcd₂ (hcq s hs)
      (by simp [hp0, hpR])
    have id₃ := S_mo_423301.Helpers.ibp hR hf (hb s hs) hcd (hcb s hs)
      (by simp [hp0, hpR])
    calc
      (∫ x in 0..R, f x * pt s x) =
          ∫ x in 0..R, (1 / 2 : ℝ) * (f x * qxx s x) - f x * bx s x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hR]
        intro x hx
        dsimp only
        rw [hpde s hs x hx]
        ring
      _ = (1 / 2 : ℝ) * (∫ x in 0..R, ddf x * ((σ s x) ^ 2 * p s x)) +
          (∫ x in 0..R, df x * (b s x * p s x)) := by
        erw [intervalIntegral.integral_sub
          (((hcf.mul (hcq₂ s hs)).const_mul (1 / 2)).intervalIntegrable_of_Icc hR)
          ((hcf.mul (hcb s hs)).intervalIntegrable_of_Icc hR),
          intervalIntegral.integral_const_mul, id₁, id₂, id₃, neg_neg, sub_neg_eq_add]
      _ = _ := by
        erw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
          (((hcd₂.mul hcq₀).const_mul (1 / 2)).intervalIntegrable_of_Icc hR)
          ((hcd.mul hcb₀).intervalIntegrable_of_Icc hR)]
        apply intervalIntegral.integral_congr
        intro x _
        simp only [Pi.add_apply, Pi.mul_apply]
        ring
  have joint : ContinuousOn (fun z : ℝ × ℝ => f z.2 * pt z.1 z.2)
      (Icc 0 t ×ˢ Icc 0 R) :=
    (hcf.comp continuous_snd.continuousOn (fun _ hz => hz.2)).mul hct
  have temporal (x : ℝ) (hx : x ∈ Icc 0 R) :
      (∫ s in 0..t, f x * pt s x) = f x * (p t x - ρ x) := by
    have hc : ContinuousOn (fun s => f x * pt s x) (Icc 0 t) :=
      joint.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => show (s, x) ∈ Icc 0 t ×ˢ Icc 0 R from ⟨hs, hx⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => f x * p s x) (f' := fun s => f x * pt s x)
      (fun s hs => by
        rw [uIcc_of_le ht] at hs
        exact (hp s hs x hx).const_mul (f x))
      (hc.intervalIntegrable_of_Icc ht), hinit x hx, mul_sub]
  have swap : (∫ s in 0..t, ∫ x in 0..R, f x * pt s x) =
      ∫ x in 0..R, ∫ s in 0..t, f x * pt s x := by
    simp only [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hR]
    apply integral_integral_swap
    rw [Measure.prod_restrict]
    exact (joint.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  calc
    (∫ x in 0..R, f x * (p t x - ρ x)) =
        ∫ x in 0..R, ∫ s in 0..t, f x * pt s x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hR]
      exact fun x hx => (temporal x hx).symm
    _ = (∫ s in 0..t, ∫ x in 0..R, f x * pt s x) := swap.symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      exact spatial
