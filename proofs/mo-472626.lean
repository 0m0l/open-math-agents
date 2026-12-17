import OMAStatements.S_mo_472626
import Mathlib

namespace MO472626Aux

open OMA.S_mo_472626

/-- L1: the weight is positive. -/
theorem weight_pos (a γ : ℝ) (z : ℂ) : 0 < weight a γ z := Real.exp_pos _

/-- L2: for `a > 0` the weight is at most `1`. -/
theorem weight_le_one {a : ℝ} (γ : ℝ) (ha : 0 < a) (z : ℂ) : weight a γ z ≤ 1 := by
  unfold weight
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ ‖z‖ ^ γ := Real.rpow_nonneg (norm_nonneg z) γ
  have h2 : 0 ≤ a * ‖z‖ ^ γ := mul_nonneg ha.le h1
  linarith

/-- L3: the weighted difference is bounded when both weighted functions are. -/
theorem bdd_sub {a γ : ℝ} {f g : ℂ → ℂ}
    (hbf : BddAbove (Set.range fun z => ‖f z‖ * weight a γ z))
    (hbg : BddAbove (Set.range fun z => ‖g z‖ * weight a γ z)) :
    BddAbove (Set.range fun z => ‖f z - g z‖ * weight a γ z) := by
  obtain ⟨A, hA⟩ := hbf
  obtain ⟨B, hB⟩ := hbg
  refine ⟨A + B, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 : ‖f z‖ * weight a γ z ≤ A := hA (Set.mem_range_self z)
  have h2 : ‖g z‖ * weight a γ z ≤ B := hB (Set.mem_range_self z)
  have h3 : ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
  have hw : 0 ≤ weight a γ z := (weight_pos a γ z).le
  have h4 : ‖f z - g z‖ * weight a γ z ≤ (‖f z‖ + ‖g z‖) * weight a γ z :=
    mul_le_mul_of_nonneg_right h3 hw
  show ‖f z - g z‖ * weight a γ z ≤ A + B
  linarith

/-- L4a: on `K` the two restrictions agree (both vanish). -/
theorem R_sub_of_mem {K : Set ℂ} (f g : ℂ → ℂ) {z : ℂ} (hz : z ∈ K) :
    R K f z - R K g z = 0 := by
  simp [R, Set.indicator, hz]

/-- L4b: off `K` the restrictions are the functions themselves. -/
theorem R_sub_of_not_mem {K : Set ℂ} (f g : ℂ → ℂ) {z : ℂ} (hz : z ∉ K) :
    R K f z - R K g z = f z - g z := by
  simp [R, Set.indicator, hz]

/-- L5: the weighted difference of the restrictions is bounded. -/
theorem bdd_R {a γ : ℝ} (K : Set ℂ) {f g : ℂ → ℂ}
    (hb : BddAbove (Set.range fun z => ‖f z - g z‖ * weight a γ z)) :
    BddAbove (Set.range fun z => ‖R K f z - R K g z‖ * weight a γ z) := by
  obtain ⟨A, hA⟩ := hb
  refine ⟨A, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 : ‖f z - g z‖ * weight a γ z ≤ A := hA (Set.mem_range_self z)
  show ‖R K f z - R K g z‖ * weight a γ z ≤ A
  by_cases hz : z ∈ K
  · rw [R_sub_of_mem f g hz, norm_zero, zero_mul]
    exact le_trans (mul_nonneg (norm_nonneg _) (weight_pos a γ z).le) h1
  · rw [R_sub_of_not_mem f g hz]
    exact h1

/-- L6 (maximum modulus on the disc of radius `r > ρ`): if `‖h w‖ * weight w ≤ S` off `K`
and `K` lies in the closed disc of radius `ρ`, then `‖h z‖ ≤ S * exp (a * r ^ γ)` for `‖z‖ ≤ ρ`. -/
theorem norm_le_on_disc {a γ ρ r S : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < r) {K : Set ℂ}
    (hK : K ⊆ Metric.closedBall (0 : ℂ) ρ) {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hS : ∀ z, z ∉ K → ‖h z‖ * weight a γ z ≤ S) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖h z‖ ≤ S * Real.exp (a * r ^ γ) := by
  have hr0 : 0 < r := lt_of_le_of_lt hρ hr
  have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) r), ‖h w‖ ≤ S * Real.exp (a * r ^ γ) := by
    intro w hw
    rw [frontier_ball (0 : ℂ) hr0.ne', mem_sphere_zero_iff_norm] at hw
    have hwK : w ∉ K := by
      intro hmem
      have hmem2 := hK hmem
      rw [mem_closedBall_zero_iff] at hmem2
      linarith
    have h1 := hS w hwK
    unfold weight at h1
    rw [hw] at h1
    have hpos : 0 < Real.exp (a * r ^ γ) := Real.exp_pos _
    calc ‖h w‖ = ‖h w‖ * Real.exp (-(a * r ^ γ)) * Real.exp (a * r ^ γ) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
      _ ≤ S * Real.exp (a * r ^ γ) := mul_le_mul_of_nonneg_right h1 hpos.le
  have hzc : z ∈ closure (Metric.ball (0 : ℂ) r) := by
    rw [closure_ball (0 : ℂ) hr0.ne', mem_closedBall_zero_iff]
    linarith
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hh.diffContOnCl hfront hzc

/-- L7 (limit `r ↓ ρ`): the bound of L6 holds with `r = ρ`. -/
theorem norm_le_limit {a γ ρ S : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ) {K : Set ℂ}
    (hK : K ⊆ Metric.closedBall (0 : ℂ) ρ) {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hS : ∀ z, z ∉ K → ‖h z‖ * weight a γ z ≤ S) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖h z‖ ≤ S * Real.exp (a * ρ ^ γ) := by
  have hcont : Continuous fun r : ℝ => S * Real.exp (a * r ^ γ) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_rpow_const hγ.le)))
  have htend : Filter.Tendsto (fun r : ℝ => S * Real.exp (a * r ^ γ))
      (nhdsWithin ρ (Set.Ioi ρ)) (nhds (S * Real.exp (a * ρ ^ γ))) :=
    (hcont.tendsto ρ).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact norm_le_on_disc hρ hr hK hh hS hz

/-- L8 (pointwise form of the theorem). -/
theorem key {a γ ρ S : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hρ : 0 ≤ ρ) {K : Set ℂ}
    (hK : K ⊆ Metric.closedBall (0 : ℂ) ρ) {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hS0 : 0 ≤ S) (hS : ∀ z, z ∉ K → ‖h z‖ * weight a γ z ≤ S) (z : ℂ) :
    ‖h z‖ * weight a γ z ≤ Real.exp (a * ρ ^ γ) * S := by
  have hE : 1 ≤ Real.exp (a * ρ ^ γ) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.rpow_nonneg hρ γ))
  by_cases hz : z ∈ K
  · have hzρ : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp (hK hz)
    have h1 : ‖h z‖ ≤ S * Real.exp (a * ρ ^ γ) := norm_le_limit hγ hρ hK hh hS hzρ
    have h2 : ‖h z‖ * weight a γ z ≤ ‖h z‖ * 1 :=
      mul_le_mul_of_nonneg_left (weight_le_one γ ha z) (norm_nonneg _)
    rw [mul_one] at h2
    rw [mul_comm] at h1
    exact le_trans h2 h1
  · have h1 : ‖h z‖ * weight a γ z ≤ S := hS z hz
    have h2 : S ≤ Real.exp (a * ρ ^ γ) * S := le_mul_of_one_le_left hS0 hE
    exact le_trans h1 h2

end MO472626Aux

open OMA.S_mo_472626 MO472626Aux

theorem OMA.solution : type_of% @OMA.S_mo_472626.main := by
  intro a γ ρ ha hγ hρ K _ hK f g hf hg hbf hbg
  have hb : BddAbove (Set.range fun z => ‖f z - g z‖ * weight a γ z) := bdd_sub hbf hbg
  have hbR : BddAbove (Set.range fun z => ‖R K f z - R K g z‖ * weight a γ z) := bdd_R K hb
  have hS : ∀ z, z ∉ K →
      ‖f z - g z‖ * weight a γ z ≤ wnorm a γ (fun z => R K f z - R K g z) := by
    intro z hz
    have h1 : ‖R K f z - R K g z‖ * weight a γ z
        ≤ ⨆ w : ℂ, ‖R K f w - R K g w‖ * weight a γ w := le_ciSup hbR z
    rw [R_sub_of_not_mem f g hz] at h1
    exact h1
  have hS0 : 0 ≤ wnorm a γ (fun z => R K f z - R K g z) := by
    have h1 : ‖R K f 0 - R K g 0‖ * weight a γ 0
        ≤ ⨆ w : ℂ, ‖R K f w - R K g w‖ * weight a γ w := le_ciSup hbR 0
    exact le_trans (mul_nonneg (norm_nonneg _) (weight_pos a γ 0).le) h1
  have hd : Differentiable ℂ (fun z => f z - g z) := hf.sub hg
  show (⨆ z : ℂ, ‖f z - g z‖ * weight a γ z)
      ≤ Real.exp (a * ρ ^ γ) * wnorm a γ (fun z => R K f z - R K g z)
  exact ciSup_le fun z => key ha hγ hρ hK hd hS0 hS z
