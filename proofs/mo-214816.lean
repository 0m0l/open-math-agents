import OMAStatements.S_mo_214816
import Mathlib

open OMA.S_mo_214816

theorem OMA.solution : type_of% @OMA.S_mo_214816.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Polar Laplacian of φ_β(r) = r^{2β} / β² equals 4 r^{2(β-1)}
    intro β r hβ hr
    unfold radLap
    have hd1 : ∀ s : ℝ, 0 < s → deriv (conePot β) s = 2 * s ^ (2 * β - 1) / β := fun s hs => by
      unfold conePot
      have h := (Real.hasDerivAt_rpow_const (p := 2 * β) (Or.inl hs.ne')).div_const (β ^ 2)
      have hv : 2 * β * s ^ (2 * β - 1) / β ^ 2 = 2 * s ^ (2 * β - 1) / β := by
        field_simp [hβ.ne']
      exact (hv ▸ h).deriv
    have hev : (fun s => s * deriv (conePot β) s) =ᶠ[nhds r]
        fun s => 2 / β * s ^ (2 * β) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      rw [hd1 s hs]
      have hpow : s * s ^ (2 * β - 1) = s ^ (2 * β) := by
        have h := Real.rpow_add hs 1 (2 * β - 1)
        rw [Real.rpow_one] at h
        have he : 1 + (2 * β - 1) = 2 * β := by ring
        rw [he] at h; exact h.symm
      calc s * (2 * s ^ (2 * β - 1) / β) = 2 / β * (s * s ^ (2 * β - 1)) := by ring
        _ = 2 / β * s ^ (2 * β) := by rw [hpow]
    rw [hev.deriv_eq]
    have h2 := (Real.hasDerivAt_rpow_const (p := 2 * β) (Or.inl hr.ne')).const_mul (2 / β)
    rw [h2.deriv]; unfold coneDens
    have hpow2 : r⁻¹ * r ^ (2 * β - 1) = r ^ (2 * (β - 1)) := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; congr 1; ring
    calc r⁻¹ * (2 / β * (2 * β * r ^ (2 * β - 1))) = 4 * (r⁻¹ * r ^ (2 * β - 1)) := by
          field_simp [hβ.ne']; ring
      _ = 4 * r ^ (2 * (β - 1)) := by rw [hpow2]
  · -- (2) Harmonicity of log g_β on ℂ \ {0}
    intro β r hβ hr
    unfold radLap
    have hd1 : ∀ s : ℝ, 0 < s → deriv (fun t => Real.log (coneDens β t)) s = 2 * (β - 1) / s :=
      fun s hs => by
        have hev : (fun t => Real.log (coneDens β t)) =ᶠ[nhds s]
            fun t => 2 * (β - 1) * Real.log t := by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
          unfold coneDens; exact Real.log_rpow ht _
        rw [hev.deriv_eq]
        have h := (Real.hasDerivAt_log hs.ne').const_mul (2 * (β - 1))
        rw [h.deriv]; ring
    have hev2 : (fun s => s * deriv (fun t => Real.log (coneDens β t)) s) =ᶠ[nhds r]
        fun _ => 2 * (β - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      have hs' : 0 < s := hs
      rw [hd1 s hs']; field_simp [hs'.ne']
    rw [hev2.deriv_eq, deriv_const, mul_zero]
  · -- (3) Annular area integral
    intro β a R hβ ha haR
    have hF : ∀ r ∈ Set.uIcc a R,
        HasDerivAt (fun x : ℝ => Real.pi / β * x ^ (2 * β)) (2 * Real.pi * r * coneDens β r) r :=
      fun r hr => by
        rw [Set.uIcc_of_le haR] at hr
        have hrpos : 0 < r := lt_of_lt_of_le ha hr.1
        have h := (Real.hasDerivAt_rpow_const (p := 2 * β) (Or.inl hrpos.ne')).const_mul (Real.pi / β)
        have hpow : r * r ^ (2 * (β - 1)) = r ^ (2 * β - 1) := by
          conv_lhs => arg 1; rw [← Real.rpow_one r]
          rw [← Real.rpow_add hrpos]; congr 1; ring
        have hv : Real.pi / β * (2 * β * r ^ (2 * β - 1)) = 2 * Real.pi * r * coneDens β r := by
          unfold coneDens; rw [mul_assoc (2 * Real.pi) r, hpow]; field_simp [hβ.ne']
        rwa [hv] at h
    have hc : ContinuousOn (fun r : ℝ => 2 * Real.pi * r * coneDens β r) (Set.uIcc a R) := by
      rw [Set.uIcc_of_le haR]
      unfold coneDens
      exact (continuousOn_const.mul continuousOn_id).mul
        (ContinuousOn.rpow_const continuousOn_id fun r hr => Or.inl (by linarith [hr.1, ha]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]; ring
  · -- (4) Disk area limit as a → 0⁺
    intro β R hβ hR
    have hev : (fun a : ℝ => ∫ r in a..R, 2 * Real.pi * r * coneDens β r) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun a : ℝ => Real.pi / β * (R ^ (2 * β) - a ^ (2 * β)) := by
      filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (isOpen_Iio.mem_nhds hR)] with a ha
      have hapos : 0 < a := ha.1
      have haR : a ≤ R := le_of_lt ha.2
      have hF : ∀ r ∈ Set.uIcc a R,
          HasDerivAt (fun x : ℝ => Real.pi / β * x ^ (2 * β)) (2 * Real.pi * r * coneDens β r) r :=
        fun r hr => by
          rw [Set.uIcc_of_le haR] at hr
          have hrpos : 0 < r := lt_of_lt_of_le hapos hr.1
          have h := (Real.hasDerivAt_rpow_const (p := 2 * β) (Or.inl hrpos.ne')).const_mul (Real.pi / β)
          have hpow : r * r ^ (2 * (β - 1)) = r ^ (2 * β - 1) := by
            conv_lhs => arg 1; rw [← Real.rpow_one r]
            rw [← Real.rpow_add hrpos]; congr 1; ring
          have hv : Real.pi / β * (2 * β * r ^ (2 * β - 1)) = 2 * Real.pi * r * coneDens β r := by
            unfold coneDens; rw [mul_assoc (2 * Real.pi) r, hpow]; field_simp [hβ.ne']
          rwa [hv] at h
      have hc : ContinuousOn (fun r : ℝ => 2 * Real.pi * r * coneDens β r) (Set.uIcc a R) := by
        rw [Set.uIcc_of_le haR]
        unfold coneDens
        exact (continuousOn_const.mul continuousOn_id).mul
          (ContinuousOn.rpow_const continuousOn_id fun r hr => Or.inl (by linarith [hr.1, hapos]))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]; ring
    refine Filter.Tendsto.congr' hev.symm ?_
    have h0 : Filter.Tendsto (fun a : ℝ => a ^ (2 * β)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun a : ℝ => a ^ (2 * β)) 0 :=
        Real.continuousAt_rpow_const 0 (2 * β) (Or.inr (by linarith))
      simpa [Real.zero_rpow (by linarith : 2 * β ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := (h0.const_sub (R ^ (2 * β))).const_mul (Real.pi / β)
    have hval : Real.pi / β * (R ^ (2 * β) - 0) = Real.pi * R ^ (2 * β) / β := by ring
    rwa [hval] at hlim
  · -- (5) Geodesic radius and exact cone angle 2π β
    intro β a ρ hβ ha haρ
    have hrad : ∀ a' : ℝ, 0 < a' → a' ≤ ρ →
        (∫ r in a'..ρ, r ^ (β - 1)) = (ρ ^ β - a' ^ β) / β := fun a' ha' haρ' => by
      have hF : ∀ r ∈ Set.uIcc a' ρ, HasDerivAt (fun x : ℝ => x ^ β / β) (r ^ (β - 1)) r :=
        fun r hr => by
          rw [Set.uIcc_of_le haρ'] at hr
          have hrpos : 0 < r := lt_of_lt_of_le ha' hr.1
          have h := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hrpos.ne')).div_const β
          have hv : β * r ^ (β - 1) / β = r ^ (β - 1) := by field_simp [hβ.ne']
          rwa [hv] at h
      have hc : ContinuousOn (fun r : ℝ => r ^ (β - 1)) (Set.uIcc a' ρ) := by
        rw [Set.uIcc_of_le haρ']
        exact ContinuousOn.rpow_const continuousOn_id fun r hr => Or.inl (by linarith [hr.1, ha'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]; ring
    have hρ : 0 < ρ := lt_of_lt_of_le ha haρ
    have htend : Filter.Tendsto (fun t : ℝ => ∫ r in t..ρ, r ^ (β - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ρ ^ β / β)) := by
      have hev : (fun t : ℝ => ∫ r in t..ρ, r ^ (β - 1)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun t : ℝ => (ρ ^ β - t ^ β) / β := by
        filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (isOpen_Iio.mem_nhds hρ)] with t ht
        exact hrad t ht.1 (le_of_lt ht.2)
      refine Filter.Tendsto.congr' hev.symm ?_
      have h0 : Filter.Tendsto (fun t : ℝ => t ^ β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : ContinuousAt (fun t : ℝ => t ^ β) 0 :=
          Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)
        simpa [Real.zero_rpow hβ.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (h0.const_sub (ρ ^ β)).div_const β
    have hangle : (2 * Real.pi * ρ * ρ ^ (β - 1)) / (ρ ^ β / β) = 2 * Real.pi * β := by
      have hpow : ρ * ρ ^ (β - 1) = ρ ^ β := by
        conv_lhs => arg 1; rw [← Real.rpow_one ρ]
        rw [← Real.rpow_add hρ]; congr 1; ring
      have hppos : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ β
      rw [mul_assoc (2 * Real.pi) ρ, hpow]
      field_simp [hβ.ne', hppos.ne']
    exact ⟨hrad a ha haρ, htend, hangle⟩
