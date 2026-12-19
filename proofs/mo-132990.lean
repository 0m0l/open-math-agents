import OMAStatements.S_mo_132990
import Mathlib
-- Credit: @pankajarm

open Filter Topology

namespace OMA.X213d

theorem sinDeriv (lam t : ℝ) (hl : 0 < lam) :
    HasDerivAt (fun s => Real.sin (Real.sqrt lam * s) / Real.sqrt lam)
      (Real.cos (Real.sqrt lam * t)) t := by
  have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have hlin : HasDerivAt (fun s : ℝ => Real.sqrt lam * s) (Real.sqrt lam) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt lam)
  have h := (hlin.sin).div_const (Real.sqrt lam)
  exact h.congr_deriv (by rw [mul_div_assoc, div_self hs, mul_one])

theorem cosDeriv (lam t : ℝ) (hl : 0 < lam) :
    HasDerivAt (fun s => Real.cos (Real.sqrt lam * s))
      (-lam * (Real.sin (Real.sqrt lam * t) / Real.sqrt lam)) t := by
  have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hl.le
  have hlin : HasDerivAt (fun s : ℝ => Real.sqrt lam * s) (Real.sqrt lam) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt lam)
  have h := hlin.cos
  refine h.congr_deriv ?_
  generalize Real.sqrt lam = r at hs hsq ⊢
  rw [← hsq]; field_simp

end OMA.X213d

theorem OMA.solution : type_of% @OMA.S_mo_132990.main := by
  refine ⟨?_, ?_⟩
  · intro lam hl
    simp only
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have e1 : (fun t : ℝ => if 0 ≤ t then Real.sin (Real.sqrt lam * t) / Real.sqrt lam else 0)
          =ᶠ[𝓝 t] fun s => Real.sin (Real.sqrt lam * s) / Real.sqrt lam := by
        filter_upwards [lt_mem_nhds ht] with s hs
        simp [hs.le]
      have e2 : (fun t : ℝ => if 0 ≤ t then Real.cos (Real.sqrt lam * t) else 0)
          =ᶠ[𝓝 t] fun s => Real.cos (Real.sqrt lam * s) := by
        filter_upwards [lt_mem_nhds ht] with s hs
        simp [hs.le]
      simp only [ht.le, if_true]
      exact ⟨(OMA.X213d.sinDeriv lam t hl).congr_of_eventuallyEq e1,
        (OMA.X213d.cosDeriv lam t hl).congr_of_eventuallyEq e2⟩
    · intro t ht
      have e1 : (fun t : ℝ => if 0 ≤ t then Real.sin (Real.sqrt lam * t) / Real.sqrt lam else 0)
          =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds ht] with s hs
        simp [not_le.2 hs]
      have e2 : (fun t : ℝ => if 0 ≤ t then Real.cos (Real.sqrt lam * t) else 0)
          =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds ht] with s hs
        simp [not_le.2 hs]
      simp only [not_le.2 ht, if_false, mul_zero]
      exact ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e1,
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e2⟩
    · have hc : Tendsto (fun s : ℝ => Real.cos (Real.sqrt lam * s)) (𝓝[>] 0) (𝓝 1) := by
        have : Continuous (fun s : ℝ => Real.cos (Real.sqrt lam * s)) := by fun_prop
        have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using h2
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [le_of_lt (Set.mem_Ioi.1 hs)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [not_le.2 (Set.mem_Iio.1 hs)]
  · intro lam t ψ ψ' ψ'' hl h1 h2
    have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hl.le
    have hlin : HasDerivAt (fun s : ℝ => Real.sqrt lam * s) (Real.sqrt lam) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt lam)
    refine ⟨?_, ?_, by ring⟩
    · exact (h1.comp t hlin).congr_deriv (mul_comm _ _)
    · have e : Real.sqrt lam * (ψ'' (Real.sqrt lam * t) * Real.sqrt lam) =
          lam * ψ'' (Real.sqrt lam * t) := by
        rw [mul_comm (ψ'' _), ← mul_assoc, hsq]
      exact ((h2.comp t hlin).const_mul (Real.sqrt lam)).congr_deriv e
