import OMAStatements.S_mo_282701
import Mathlib

open OMA.S_mo_282701 in
theorem OMA.solution : type_of% @OMA.S_mo_282701.main := by
  intro n m U F hnm hU hF hcrit
  rw [discreteTopology_subtype_iff']
  intro x hx
  obtain ⟨rows, D, hD⟩ := hcrit x hx
  have hzero : ∀ y ∈ critical n m U F, (fun i => minor F (rows i) y) = 0 := by
    intro y hy
    funext i
    simp only [Pi.zero_apply, minor]
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    have hk : LinearMap.ker (fderiv ℂ F y).toLinearMap ≠ ⊥ := fun h => hy.2 (LinearMap.ker_eq_bot.1 h)
    intro h
    apply hk
    rw [eq_bot_iff, ← h]
    exact LinearMap.ker_le_ker_comp _ _
  obtain ⟨V, hV, hVP⟩ := hD.eventually_left_inverse.exists_mem
  obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.1 hV
  refine ⟨W, hWo, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hyW, hy⟩
    have h1 := hVP y (hWV hyW)
    have h2 := hVP x (hWV hxW)
    rw [hzero y hy] at h1
    rw [hzero x hx] at h2
    exact h1.symm.trans h2
  · rintro rfl
    exact ⟨hxW, hx⟩
