import OMAStatements.S_mo_355873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  have : FiniteDimensional K L := B.finite
  set H : Submodule K L := LinearMap.ker (B.basis.coord i) with hH
  have hclosed : IsClosed (H : Set L) := Submodule.closed_of_finiteDimensional H
  have hne : (H : Set L).Nonempty := ⟨0, H.zero_mem⟩
  have hnot : B.basis i ∉ (H : Set L) := by
    intro h
    have h1 : B.basis.coord i (B.basis i) = 0 := h
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  have hpos : 0 < Metric.infDist (B.basis i) (H : Set L) :=
    (hclosed.notMem_iff_infDist_pos hne).mp hnot
  refine ⟨hpos, ?_⟩
  intro a
  set v : L := ∑ j, a j • B.gen ^ (j : ℕ) with hv
  have hvb : v = ∑ j, a j • B.basis j := by
    simp [hv, PowerBasis.coe_basis]
  have hcoord : B.basis.coord i v = a i := by
    rw [hvb, Module.Basis.coord_apply]
    first
      | (rw [Module.Basis.repr_sum_self])
      | (simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
          Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true])
  by_cases hai : a i = 0
  · rw [hai, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _)
  · have hmem : B.basis i - (a i)⁻¹ • v ∈ (H : Set L) := by
      show B.basis.coord i (B.basis i - (a i)⁻¹ • v) = 0
      rw [map_sub, map_smul, hcoord]
      have h1 : B.basis.coord i (B.basis i) = 1 := by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      rw [h1, smul_eq_mul, inv_mul_cancel₀ hai, sub_self]
    have hd : Metric.infDist (B.basis i) (H : Set L) ≤ ‖(a i)⁻¹‖ * ‖v‖ := by
      have := Metric.infDist_le_dist_of_mem hmem (x := B.basis i)
      rw [dist_eq_norm] at this
      simpa [norm_smul] using this
    have hapos : 0 < ‖a i‖ := norm_pos_iff.mpr hai
    rw [norm_inv] at hd
    rw [inv_mul_eq_div, le_div_iff₀ hpos]
    calc ‖a i‖ * Metric.infDist (B.basis i) (H : Set L)
        ≤ ‖a i‖ * (‖a i‖⁻¹ * ‖v‖) := mul_le_mul_of_nonneg_left hd hapos.le
      _ = ‖v‖ := by field_simp
