import OMAStatements.S_mo_488730
import Mathlib

open OMA.S_mo_488730

theorem OMA.solution : type_of% @OMA.S_mo_488730.main := by
  intro H t w hH ht ht1 hw hn hi hc hfull
  have hv (a : ℝ) (ha : 0 < a) s : volume (a * H) (fun u => a⁻¹ * w u) s = volume H w s := by
    simp only [volume, intervalIntegral.integral_const_mul]
    field_simp
  have hm (a : ℝ) (ha : 0 < a) s : centroid (a * H) (fun u => a⁻¹ * w u) s = a * centroid H w s := by
    simp only [centroid, mul_left_comm _ a⁻¹, intervalIntegral.integral_const_mul]
    field_simp
  refine ⟨2 * H, 2⁻¹ * H, fun u => 2⁻¹ * w u, fun u => 2⁻¹⁻¹ * w u, ?_, ?_⟩
  · rintro K v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by positivity, by fun_prop, fun u => by have := hn u; positivity, hv _ (by norm_num) _, hv _ (by norm_num) _⟩
  rw [hm _ (by norm_num), hm _ (by norm_num), hm _ (by norm_num), hm _ (by norm_num)]
  norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
