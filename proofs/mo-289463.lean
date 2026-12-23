import OMAStatements.S_mo_289463
import Mathlib

namespace OMA.W246a
open MeasureTheory Filter Topology

noncomputable def P0 : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

instance : IsProbabilityMeasure P0 := ⟨by simp [P0]⟩

def A (n : ℕ) : Set ℝ := Set.Icc 0 (1 / ((n:ℝ) + 1))

lemma measA (n : ℕ) : P0 (A n) = ENNReal.ofReal (1 / ((n:ℝ)+1)) := by
  have hm : MeasurableSet (A n) := measurableSet_Icc
  rw [P0, Measure.restrict_apply hm]
  have : A n ∩ Set.Icc (0:ℝ) 1 = A n := by
    apply Set.inter_eq_left.mpr
    intro x hx
    refine ⟨hx.1, hx.2.trans ?_⟩
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [this, A, Real.volume_Icc]; simp

noncomputable def X (n : ℕ) : ℝ →ₘ[P0] ℝ :=
  AEEqFun.mk ((A n).indicator (fun _ => (1:ℝ)))
    ((measurable_const.indicator measurableSet_Icc).aestronglyMeasurable)

lemma hae (n : ℕ) : ∀ᵐ ω ∂P0, (X n : ℝ → ℝ) ω = (A n).indicator (fun _ => (1:ℝ)) ω ∧
    ((0 : ℝ →ₘ[P0] ℝ) : ℝ → ℝ) ω = 0 := by
  filter_upwards [AEEqFun.coeFn_mk ((A n).indicator (fun _ => (1:ℝ)))
    ((measurable_const.indicator measurableSet_Icc).aestronglyMeasurable),
    (AEEqFun.coeFn_zero : ((0 : ℝ →ₘ[P0] ℝ) : ℝ → ℝ) =ᵐ[P0] 0)] with ω h1 h2
  exact ⟨h1, h2⟩

lemma tend0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n:ℝ)+1))) atTop (𝓝 0) := by
  simpa using (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)

lemma hX : TendstoInMeasure P0 (fun n => (X n : ℝ → ℝ)) atTop
    (((0 : ℝ →ₘ[P0] ℝ)) : ℝ → ℝ) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tend0
    (fun _ => bot_le) (fun n => ?_)
  show P0 _ ≤ _
  rw [← measA n]
  apply measure_mono_ae
  filter_upwards [hae n] with ω h hω
  by_contra hA
  have hA' : ω ∉ A n := hA
  have h1 : (X n : ℝ → ℝ) ω = 0 := by rw [h.1]; simp [hA']
  have hω' : ε ≤ edist ((X n : ℝ → ℝ) ω) (((0 : ℝ →ₘ[P0] ℝ) : ℝ → ℝ) ω) := hω
  rw [h1, h.2] at hω'
  simp at hω'
  exact hε.ne' hω'

lemma Xne (n : ℕ) : X n ≠ 0 := by
  intro h0
  have hpos : 0 < P0 (A n) := by
    rw [measA]; apply ENNReal.ofReal_pos.2; positivity
  have : P0 (A n) = 0 := by
    apply measure_mono_null (t := {ω | ¬ ((X n : ℝ → ℝ) ω = (A n).indicator (fun _ => (1:ℝ)) ω ∧
      ((0 : ℝ →ₘ[P0] ℝ) : ℝ → ℝ) ω = 0)})
    · intro ω hω hh
      have h1 := hh.1
      rw [h0, hh.2] at h1
      simp [hω] at h1
    · exact ae_iff.1 (hae n)
  exact hpos.ne' this

end OMA.W246a

open MeasureTheory Filter Topology OMA.W246a in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289463.main) := by
  intro H
  obtain ⟨d, h1, h2⟩ := H ℝ inferInstance P0 inferInstance
  let _ := d
  have hd : Tendsto (fun n => dist (X n) 0) atTop (𝓝 0) := (h1 X 0).2 hX
  have hpos : ∀ n, 0 < dist (X n) 0 := fun n => dist_pos.2 (Xne n)
  set r : ℕ → ℝ := fun n => dist (X n) 0 / ((n:ℝ)+1) with hr
  have hrpos : ∀ n, 0 < r n := fun n => div_pos (hpos n) (by positivity)
  have hr0 : Tendsto r atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun n => (hrpos n).le) (fun n => ?_)
    apply div_le_self (hpos n).le
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hdef2 : OMA.S_mo_289463.RateDef2 P0 (fun n => (X n : ℝ → ℝ))
      (((0 : ℝ →ₘ[P0] ℝ)) : ℝ → ℝ) r := by
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (1 / ((n:ℝ)+1)) < ENNReal.ofReal ε :=
      (tendsto_order.1 tend0).2 _ (ENNReal.ofReal_pos.2 hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨1 + ∑ i ∈ Finset.range N, (r i)⁻¹, ?_, fun n => ?_⟩
    · have : 0 ≤ ∑ i ∈ Finset.range N, (r i)⁻¹ :=
        Finset.sum_nonneg (fun i _ => (inv_pos.2 (hrpos i)).le)
      linarith
    · by_cases hn : N ≤ n
      · refine lt_of_le_of_lt ?_ (hN n hn)
        rw [← measA n]
        apply measure_mono_ae
        filter_upwards [hae n] with ω h hω
        by_contra hA
        have hA' : ω ∉ A n := hA
        have h1 : (X n : ℝ → ℝ) ω = 0 := by rw [h.1]; simp [hA']
        have hω' : 1 + ∑ i ∈ Finset.range N, (r i)⁻¹ <
          (r n)⁻¹ * |(X n : ℝ → ℝ) ω - ((0 : ℝ →ₘ[P0] ℝ) : ℝ → ℝ) ω| := hω
        rw [h1, h.2] at hω'
        simp at hω'
        have : 0 ≤ ∑ i ∈ Finset.range N, (r i)⁻¹ :=
          Finset.sum_nonneg (fun i _ => (inv_pos.2 (hrpos i)).le)
        linarith
      · rw [not_le] at hn
        have hz : P0 {ω | 1 + ∑ i ∈ Finset.range N, (r i)⁻¹ <
          (r n)⁻¹ * |(X n : ℝ → ℝ) ω - ((0 : ℝ →ₘ[P0] ℝ) : ℝ → ℝ) ω|} = 0 := by
          apply measure_mono_null (t := {ω | ¬ ((X n : ℝ → ℝ) ω =
            (A n).indicator (fun _ => (1:ℝ)) ω ∧ ((0 : ℝ →ₘ[P0] ℝ) : ℝ → ℝ) ω = 0)})
          · intro ω hω hh
            have hω' : 1 + ∑ i ∈ Finset.range N, (r i)⁻¹ <
              (r n)⁻¹ * |(X n : ℝ → ℝ) ω - ((0 : ℝ →ₘ[P0] ℝ) : ℝ → ℝ) ω| := hω
            rw [hh.1, hh.2, sub_zero] at hω'
            have hle : |(A n).indicator (fun _ => (1:ℝ)) ω| ≤ 1 := by
              by_cases hA : ω ∈ A n <;> simp [hA]
            have h3 : (r n)⁻¹ ≤ ∑ i ∈ Finset.range N, (r i)⁻¹ :=
              Finset.single_le_sum (f := fun i => (r i)⁻¹)
                (fun i _ => (inv_pos.2 (hrpos i)).le) (Finset.mem_range.2 hn)
            have h4 : (r n)⁻¹ * |(A n).indicator (fun _ => (1:ℝ)) ω| ≤ (r n)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hle (inv_pos.2 (hrpos n)).le
            linarith
          · exact ae_iff.1 (hae n)
        rw [hz]
        exact ENNReal.ofReal_pos.2 hε
  obtain ⟨C, hC⟩ := (h2 X 0 r hX hrpos hr0).2 hdef2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have h5 := hN (max N m) (le_max_left _ _)
  have h6 : (r (max N m))⁻¹ * dist (X (max N m)) 0 = ((max N m : ℕ) : ℝ) + 1 := by
    rw [hr]
    have := (hpos (max N m)).ne'
    field_simp
  have h5' : (r (max N m))⁻¹ * dist (X (max N m)) 0 ≤ C := h5
  rw [h6] at h5'
  have h7 : (m:ℝ) ≤ ((max N m : ℕ) : ℝ) := by exact_mod_cast le_max_right N m
  linarith
