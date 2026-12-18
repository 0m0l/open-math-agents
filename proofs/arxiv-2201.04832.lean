import OMAStatements.S_arxiv_2201_04832
import Mathlib
open OMA.S_arxiv_2201_04832 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_04832.main := by
  intro f b y α₀ hy hα₀ hfpos hfmono hb hint
  have hr : ∀ x ∈ Set.Ioo 0 y, 0 < f x / f y ∧ f x / f y ≤ 1 := by
    intro x hx
    have hfx := hfpos x hx.1
    have hfy := hfpos y hy
    refine ⟨div_pos hfx hfy, ?_⟩
    rw [div_le_one hfy]
    exact hfmono (Set.mem_Ioi.2 hx.1) (Set.mem_Ioi.2 hy) hx.2.le
  refine ⟨?_, ?_⟩
  · intro α hα β hβ hαβ
    unfold normalizedMoment
    apply MeasureTheory.setIntegral_mono_on (hint β hβ) (hint α hα) measurableSet_Ioo
    intro x hx
    unfold momentDensity
    obtain ⟨h0, h1⟩ := hr x hx
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge h0 h1 hαβ) (hb x hx)
  · refine ⟨convex_Ioi _, ?_⟩
    intro α hα β hβ a c ha hc hac
    have hmem : a • α + c • β ∈ Set.Ioi α₀ := (convex_Ioi α₀) hα hβ ha hc hac
    unfold normalizedMoment
    simp only [smul_eq_mul]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add ((hint α hα).const_mul a) ((hint β hβ).const_mul c)]
    apply MeasureTheory.setIntegral_mono_on (hint _ hmem)
      (((hint α hα).const_mul a).add ((hint β hβ).const_mul c)) measurableSet_Ioo
    intro x hx
    unfold momentDensity
    obtain ⟨h0, h1⟩ := hr x hx
    have hbx := hb x hx
    set r := f x / f y
    have key : r ^ (a * α + c * β) ≤ a * r ^ α + c * r ^ β := by
      rw [Real.rpow_add h0, mul_comm a α, mul_comm c β, Real.rpow_mul h0.le,
        Real.rpow_mul h0.le]
      exact Real.geom_mean_le_arith_mean2_weighted ha hc (Real.rpow_nonneg h0.le _)
        (Real.rpow_nonneg h0.le _) hac
    calc r ^ (a * α + c * β) * b x ≤ (a * r ^ α + c * r ^ β) * b x :=
          mul_le_mul_of_nonneg_right key hbx
      _ = a * (r ^ α * b x) + c * (r ^ β * b x) := by ring
