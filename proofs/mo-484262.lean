import OMAStatements.S_mo_484262
import Mathlib

open MeasureTheory Filter Set
open scoped Topology

/-! Disproof. Take `a = 1` on `[0, ∞)` and `a = 0` on `(-∞, 0)`. Every initial value has exactly
one solution: `x + t` for `x ≥ 0` and the constant `x` for `x < 0`. The flow at time `1` jumps at
`0`, so the Dirac masses at `-1/(n+1)` converge weakly to the Dirac mass at `0` while their images
(at `-1/(n+1)`) do not converge to the image of the limit (at `1`). -/

namespace OMA.D484262

noncomputable def a (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

noncomputable def Φ (x t : ℝ) : ℝ := if 0 ≤ x then x + max t 0 else x

theorem a_meas : Measurable a :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

theorem a_nonneg (x : ℝ) : 0 ≤ a x := by unfold a; split_ifs <;> norm_num

theorem a_le (x : ℝ) : a x ≤ 1 := by unfold a; split_ifs <;> norm_num

theorem integral_one_of_nonneg (u : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hu : ∀ s ∈ Icc 0 t, 0 ≤ u s) : ∫ s in (0 : ℝ)..t, a (u s) = t := by
  have : ∫ s in (0 : ℝ)..t, a (u s) = ∫ s in (0 : ℝ)..t, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp [a, hu s hs]
  rw [this]; simp

theorem integral_zero_of_neg (u : ℝ → ℝ) (t r : ℝ) (htr : t ≤ r)
    (hu : ∀ s ∈ Icc t r, u s < 0) : ∫ s in t..r, a (u s) = 0 := by
  have : ∫ s in t..r, a (u s) = ∫ s in t..r, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le htr] at hs
    simp [a, not_le.2 (hu s hs)]
  rw [this]; simp

theorem comp_intInt (u : ℝ → ℝ) (hu : Continuous u) (b c : ℝ) :
    IntervalIntegrable (fun s => a (u s)) volume b c := by
  apply intervalIntegrable_iff.2
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · exact measure_Ioc_lt_top.ne
  · exact (a_meas.comp hu.measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (a_nonneg _)]; exact a_le _

theorem Φ_cont (x : ℝ) : Continuous (Φ x) := by
  unfold Φ; split_ifs <;> fun_prop

theorem Φ_neg (x t : ℝ) (ht : t < 0) : Φ x t = x := by
  unfold Φ; split_ifs <;> simp [max_eq_right ht.le]

theorem Φ_int (x t : ℝ) (ht : 0 ≤ t) : Φ x t = x + ∫ s in (0 : ℝ)..t, a (Φ x s) := by
  by_cases hx : 0 ≤ x
  · rw [integral_one_of_nonneg _ t ht]
    · simp [Φ, hx, max_eq_left ht]
    · intro s hs; simp only [Φ, hx, if_true]; have := hs.1; positivity
  · rw [integral_zero_of_neg _ 0 t ht]
    · simp [Φ, hx]
    · intro s _; simp only [Φ, hx, if_false]; linarith

theorem uniq (x : ℝ) (u : ℝ → ℝ) (hu : Continuous u) (h1 : ∀ t < 0, u t = x)
    (h2 : ∀ t ≥ 0, u t = x + ∫ s in (0 : ℝ)..t, a (u s)) : u = Φ x := by
  funext t
  rcases lt_or_ge t 0 with ht | ht
  · rw [h1 t ht, Φ_neg x t ht]
  have hge : ∀ s ≥ 0, x ≤ u s := by
    intro s hs
    rw [h2 s hs]
    have := intervalIntegral.integral_nonneg (μ := volume) hs (fun r _ => a_nonneg (u r))
    linarith
  by_cases hx : 0 ≤ x
  · rw [h2 t ht, integral_one_of_nonneg u t ht (fun s hs => hx.trans (hge s hs.1))]
    simp [Φ, hx, max_eq_left ht]
  · push Not at hx
    have key : Icc 0 t ⊆ {r | u r = x} := by
      apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      · exact (isClosed_eq hu continuous_const).inter isClosed_Icc
      · show u 0 = x
        rw [h2 0 le_rfl]; simp
      · rintro r ⟨hr, hr0, -⟩
        simp only [Set.mem_ofPred_eq] at hr
        have hev : ∀ᶠ v in 𝓝 r, u v < 0 :=
          hu.continuousAt.eventually (gt_mem_nhds (by rw [hr]; exact hx))
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
        have hmem : Ioo r (r + ε) ∈ 𝓝[>] r := Ioo_mem_nhdsGT (by linarith)
        filter_upwards [hmem] with v hv
        show u v = x
        have hv0 : 0 ≤ v := hr0.trans hv.1.le
        rw [h2 v hv0, ← intervalIntegral.integral_add_adjacent_intervals
          (comp_intInt u hu 0 r) (comp_intInt u hu r v)]
        rw [integral_zero_of_neg u r v hv.1.le]
        · have := h2 r hr0; rw [hr] at this; linarith
        · intro s hs
          apply hball
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.1, hs.2, hv.2]
    have := key ⟨ht, le_rfl⟩
    simp only [Set.mem_ofPred_eq] at this
    rw [this]; simp [Φ, not_le.2 hx]

noncomputable def f : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨Real.cos, Real.continuous_cos⟩ 2 (fun x y => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have h1 := Real.abs_cos_le_one x
    have h2 := Real.abs_cos_le_one y
    calc |Real.cos x - Real.cos y| ≤ |Real.cos x| + |Real.cos y| := abs_sub _ _
      _ ≤ 2 := by linarith)

theorem f_apply (x : ℝ) : f x = Real.cos x := rfl

end OMA.D484262

open OMA.D484262 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484262.main) := by
  intro h
  have hΦm : ∀ t, Measurable (fun x => Φ x t) := fun t =>
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_id.add_const _) measurable_id
  have hseq : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [neg_zero] using h1.neg
  have hw : ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => ∫ x, g x ∂(Measure.dirac (-(1 / ((n : ℝ) + 1)))))
        atTop (𝓝 (∫ x, g x ∂(Measure.dirac (0 : ℝ)))) := by
    intro g
    simp only [MeasureTheory.integral_dirac]
    exact (g.continuous.tendsto 0).comp hseq
  have H := h a a_meas (fun x => ⟨a_nonneg x, a_le x⟩) Φ
    (fun x => ⟨Φ x, ⟨Φ_cont x, Φ_neg x, Φ_int x⟩,
      fun u hu => uniq x u hu.1 hu.2.1 hu.2.2⟩)
    (fun x => ⟨Φ_cont x, Φ_neg x, Φ_int x⟩) hΦm
    (fun n => Measure.dirac (-(1 / ((n : ℝ) + 1)))) (Measure.dirac 0)
    (fun _ => inferInstance) inferInstance hw 1 zero_le_one f
  simp only [Measure.map_dirac' (hΦm 1), MeasureTheory.integral_dirac, f_apply] at H
  have hval : ∀ n : ℕ, Φ (-(1 / ((n : ℝ) + 1))) 1 = -(1 / ((n : ℝ) + 1)) := by
    intro n
    have : ¬ (0 ≤ -(1 / ((n : ℝ) + 1))) := by
      push Not; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    unfold Φ; rw [if_neg this]
  have h0 : Φ 0 1 = 1 := by simp [Φ]
  simp only [hval, h0] at H
  have H2 : Tendsto (fun n : ℕ => Real.cos (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 (Real.cos 0)) :=
    (Real.continuous_cos.tendsto 0).comp hseq
  have := tendsto_nhds_unique H H2
  rw [Real.cos_zero] at this
  linarith [Real.cos_one_le]
