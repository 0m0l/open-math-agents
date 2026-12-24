import OMAStatements.S_mo_481780
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Set Real OMA.S_mo_481780
open scoped NNReal

private lemma weighted {T k L d : ℝ} (t : ℝ) (hT : 0 ≤ T) (hk : 0 < k)
    (hl : 0 ≤ L) (h : 8 * (T+1) * L ≤ k) :
    2 * (T+1) * (∫ s in (0 : ℝ)..t, (L * d^2) * exp (k*s)) ≤
      exp (k*t) * ((1/2 : ℝ) * d)^2 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left exp hk.ne',
    integral_exp, mul_zero, exp_zero, smul_eq_mul]
  have hw : 2 * (T+1) * L * k⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hk]
    linarith
  calc
    _ ≤ 2 * (T+1) * (L * d^2 * (k⁻¹ * exp (k*t))) := by
      gcongr
      linarith
    _ = (2 * (T+1) * L * k⁻¹) * (d^2 * exp (k*t)) := by ring
    _ ≤ (1/4) * (d^2 * exp (k*t)) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_481780.main := by
  intro Ω S E m _ _ _ _ _ _ P _ F T L k X ξ b a I Φ hT hl hk hw lip metric adapted paths step moments
  have hc : ContractingWith (1/2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    apply (metric _ _ _ (by positivity)).mpr
    intro t ht
    let G := fun s ω => energy b a (X x s ω) (X y s ω)
    obtain ⟨_,_,hi,he⟩ := moments x y t ht
    refine he.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (weighted t hT hk hl hw))
    refine intervalIntegral.integral_mono_on ht.1 hi
      ((by fun_prop : Continuous (fun s => L * dist x y ^ 2 * exp (k*s))).intervalIntegrable _ _) ?_
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) T := ⟨hu.1,hu.2.trans ht.2⟩
    obtain ⟨hd,hg,_⟩ := moments x y u hu'
    have hh := (metric x y _ dist_nonneg).mp le_rfl u hu'
    calc
      (∫ ω, G u ω ∂P) ≤ L * ms P (X x u) (X y u) := by
        rw [ms, ← integral_const_mul]
        exact integral_mono hg (hd.const_mul _) (fun ω => lip _ _)
      _ ≤ L * (exp (k*u) * dist x y ^ 2) := mul_le_mul_of_nonneg_left hh hl
      _ = _ := by ring
  refine ⟨hc.fixedPoint Φ, ?_, ?_⟩
  · let z := hc.fixedPoint Φ
    have hz : Φ z = z := hc.fixedPoint_isFixedPt
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hz] using adapted z
    · simpa only [hz] using paths z
    · simpa only [hz] using step z
  · rintro x ⟨_,_,hx⟩
    apply hc.fixedPoint_unique
    apply dist_le_zero.mp
    apply (metric _ _ 0 le_rfl).mpr
    intro t ht
    have h : X (Φ x) t =ᵐ[P] X x t := by
      filter_upwards [step x, hx] with ω ho hu
      exact (ho t ht).trans (hu t ht).symm
    have hz : ms P (X (Φ x) t) (X x t) = 0 := by
      have hh : (fun ω => ‖X (Φ x) t ω - X x t ω‖ ^ 2) =ᵐ[P] (fun _ => (0 : ℝ)) := by
        filter_upwards [h] with ω hω
        simp [hω]
      rw [ms, integral_congr_ae hh, integral_zero]
    simp [hz]
