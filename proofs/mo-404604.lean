import OMAStatements.S_mo_404604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404604.main := by
  intro n m z X Y
  have hX : ∀ v, X v = ∑ i : Fin m, v i • z i.castSucc := by
    intro v; simp [X, LinearMap.sum_apply]
  have hY : ∀ v, Y v = ∑ i : Fin m, v i • z i.succ := by
    intro v; simp [Y, LinearMap.sum_apply]
  have hXs : ∀ i : Fin m, X (Pi.single i 1) = z i.castSucc := by
    intro i; rw [hX]; simp [Pi.single_apply]
  have hYs : ∀ i : Fin m, Y (Pi.single i 1) = z i.succ := by
    intro i; rw [hY]; simp [Pi.single_apply]
  have hfac : ∀ A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ i : Fin m, A (z i.castSucc) = z i.succ) → ∀ v, Y v = A (X v) := by
    intro A hA v
    rw [hX, hY, map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, hA])
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨A, hA⟩ v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hfac A hA v, hv, map_zero]
  · intro hker
    obtain ⟨A, hA⟩ := LinearMap.exists_extend
      (((LinearMap.ker X).liftQ Y hker).comp
        (X.quotKerEquivRange.symm : LinearMap.range X →ₗ[ℝ] _))
    refine ⟨A, fun i => ?_⟩
    have h1 := congrArg (fun f => f ⟨X (Pi.single i 1), LinearMap.mem_range_self X _⟩) hA
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image] at h1
    rw [hXs i] at h1
    rw [h1]
    simp [hYs]
  · intro A P G hA hXG hPP hcontr
    have hYG : Y.comp G = A.comp P := by
      refine LinearMap.ext fun u => ?_
      show Y (G u) = A (P u)
      rw [hfac A hA, ← hXG]
      rfl
    refine ⟨hYG, fun ε hε => ⟨fun h u hu => ?_, fun h u => ?_⟩⟩
    · have h2 := h u
      rw [hYG, LinearMap.comp_apply, LinearMap.mem_ker.mp hu, map_zero, sub_zero] at h2
      exact h2
    · rw [hYG, LinearMap.comp_apply, ← map_sub]
      have hk : u - P u ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub]
        have h3 := congrArg (fun f => f u) hPP
        simp only [LinearMap.comp_apply] at h3
        rw [h3, sub_self]
      calc ‖A (u - P u)‖ ≤ ε * ‖u - P u‖ := h _ hk
        _ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_left (hcontr u) hε
