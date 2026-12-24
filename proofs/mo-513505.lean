import OMAStatements.S_mo_513505
import Mathlib

open Metric Set in
theorem OMA.solution : type_of% @OMA.S_mo_513505.main := by
  intro a b C r h
  rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ u v hu hv huv
  refine ⟨u * s + v * t, ?_, ?_⟩
  · have := (convex_Icc a b) hs ht hu hv huv
    simpa [smul_eq_mul] using this
  · have h1 := h s hs t ht u v hu hv huv
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
    have e : u • x + v • y - C (u * s + v * t)
        = (u • (x - C s) + v • (y - C t)) + (u • C s + v • C t - C (u * s + v * t)) := by
      simp only [smul_sub]; abel
    rw [e]
    calc ‖(u • (x - C s) + v • (y - C t)) + (u • C s + v • C t - C (u * s + v * t))‖
        ≤ ‖u • (x - C s)‖ + ‖v • (y - C t)‖ + ‖u • C s + v • C t - C (u * s + v * t)‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ u * r s + v * r t + (r (u * s + v * t) - (u * r s + v * r t)) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
          gcongr
      _ = r (u * s + v * t) := by ring
