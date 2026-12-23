import OMAStatements.S_mo_63919
import Mathlib

namespace OMA.W217

open MeasureTheory Set

noncomputable def gg (z : ℝ × ℝ) : ℝ := Real.sqrt z.1 * Real.sqrt z.2

theorem gg_cont : Continuous gg := by
  unfold gg
  fun_prop

theorem sqrt_int : ∫ y in Ioc (0 : ℝ) 1, Real.sqrt y = 2 / 3 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num

theorem set_eq : {p : (ℝ × ℝ) × ℝ | p.1.1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      p.1.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
      0 < p.1.1 ∧ 0 < p.1.2 ∧ p.2 ^ 2 < p.1.1 * p.1.2} =
    regionBetween (fun z => -gg z) gg (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  ext ⟨⟨x, c⟩, y⟩
  simp only [regionBetween, mem_ofPred_eq, mem_prod, mem_Ioc, mem_Icc, mem_Ioo, gg]
  constructor
  · rintro ⟨⟨-, hx1⟩, ⟨-, hc1⟩, -, hx0, hc0, hlt⟩
    have h1 : |y| < Real.sqrt (x * c) := by
      rw [Real.lt_sqrt (abs_nonneg y), sq_abs]
      exact hlt
    rw [Real.sqrt_mul hx0.le] at h1
    have := abs_lt.1 h1
    exact ⟨⟨⟨hx0, hx1⟩, hc0, hc1⟩, this.1, this.2⟩
  · rintro ⟨⟨⟨hx0, hx1⟩, hc0, hc1⟩, h1, h2⟩
    have h3 : |y| < Real.sqrt (x * c) := by
      rw [Real.sqrt_mul hx0.le]
      exact abs_lt.2 ⟨h1, h2⟩
    have h4 : Real.sqrt (x * c) ≤ 1 := by
      have h41 : Real.sqrt (x * c) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_one] at h41
    have h5 := abs_lt.1 (lt_of_lt_of_le h3 h4)
    rw [Real.lt_sqrt (abs_nonneg y), sq_abs] at h3
    exact ⟨⟨by linarith, hx1⟩, ⟨by linarith, hc1⟩, ⟨h5.1.le, h5.2.le⟩, hx0, hc0, h3⟩

theorem int_eq : ∫ z in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, (gg - fun z => -gg z) z
    ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) = 8 / 9 := by
  have hint : IntegrableOn (gg - fun z => -gg z) (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hc : Continuous (gg - fun z => -gg z) := gg_cont.sub gg_cont.neg
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [setIntegral_prod _ hint]
  have h1 : ∀ x : ℝ, ∫ y in Ioc (0 : ℝ) 1, (gg - fun z => -gg z) (x, y) =
      (2 * Real.sqrt x) * (2 / 3) := by
    intro x
    have : (fun y : ℝ => (gg - fun z => -gg z) (x, y)) = fun y => (2 * Real.sqrt x) * Real.sqrt y := by
      funext y
      simp only [Pi.sub_apply, gg]
      ring
    rw [this, integral_const_mul, sqrt_int]
  simp_rw [h1]
  have : (fun x : ℝ => 2 * Real.sqrt x * (2 / 3)) = fun x => (4 / 3) * Real.sqrt x := by
    funext x; ring
  rw [this, integral_const_mul, sqrt_int]
  norm_num

end OMA.W217

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_63919.main := by
  rw [OMA.W217.set_eq, Measure.volume_eq_prod ((ℝ × ℝ)) ℝ]
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hsub : Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  rw [volume_regionBetween_eq_integral (μ := (volume : Measure (ℝ × ℝ)))
    (f := fun z => -OMA.W217.gg z) (g := OMA.W217.gg)
    ((OMA.W217.gg_cont.neg.continuousOn.integrableOn_compact hK).mono_set hsub)
    ((OMA.W217.gg_cont.continuousOn.integrableOn_compact hK).mono_set hsub)
    (measurableSet_Ioc.prod measurableSet_Ioc)
    (fun z hz => by
      have : 0 ≤ OMA.W217.gg z := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      linarith)]
  rw [Measure.volume_eq_prod, OMA.W217.int_eq]
