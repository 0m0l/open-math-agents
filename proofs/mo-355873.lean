import OMAStatements.S_mo_355873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  have : FiniteDimensional K L := B.finite
  set b := B.basis
  have hcont : Continuous (b.coord i) := LinearMap.continuous_of_finiteDimensional _
  have hclosed : IsClosed ((b.coord i).ker : Set L) :=
    (isClosed_singleton.preimage hcont : IsClosed ((b.coord i) ⁻¹' {0}))
  have hne : ((b.coord i).ker : Set L).Nonempty := ⟨0, (b.coord i).ker.zero_mem⟩
  have hnot : b i ∉ ((b.coord i).ker : Set L) := by
    simp [Module.Basis.coord_apply]
  have hpos := (hclosed.notMem_iff_infDist_pos hne).mp hnot
  refine ⟨hpos, fun a => ?_⟩
  set d := Metric.infDist (b i) ((b.coord i).ker : Set L)
  set v := ∑ j, a j • B.gen ^ (j : ℕ)
  have hv : v = ∑ j, a j • b j := by simp [v, b, PowerBasis.coe_basis]
  have hcv : b.coord i v = a i := by
    rw [hv, Module.Basis.coord_apply, ← Module.Basis.equivFun_symm_apply]
    simp [Finsupp.single_apply]
  by_cases ha : a i = 0
  · rw [ha, norm_zero]; positivity
  · have hmem : b i - (a i)⁻¹ • v ∈ ((b.coord i).ker : Set L) := by
      have hcr : b.repr v i = a i := by rw [← Module.Basis.coord_apply]; exact hcv
      simp [LinearMap.mem_ker, hcr, ha, Module.Basis.coord_apply]
    have h1 := Metric.infDist_le_dist_of_mem (x := b i) hmem
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_inv] at h1
    have hna : 0 < ‖a i‖ := norm_pos_iff.mpr ha
    rw [inv_mul_eq_div, le_div_iff₀ hpos]
    rw [le_inv_mul_iff₀ hna] at h1
    linarith
