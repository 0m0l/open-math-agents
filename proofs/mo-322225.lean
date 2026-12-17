import OMAStatements.S_mo_322225
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

open OMA.S_mo_322225

theorem OMA.solution : type_of% @OMA.S_mo_322225.main := by
  intro k
  constructor
  · intro φ hφ hc
    have hex : ∃ x, φ x ≠ 0 := by
      by_contra! h
      exact hφ (LinearMap.ext fun x => by simpa using h x)
    obtain ⟨x, hx⟩ := hex
    let w := (φ x)⁻¹ • x
    have hw : φ w = 1 := by
      simp [w, smul_eq_mul, hx]
    have hn : φ (-w) = -1 := by rw [map_neg, hw]
    let s : Set ℝ := φ '' {y : Fin k → ℝ | φ y ≠ 0}
    have hs : IsPreconnected s :=
      hc.isPreconnected.image φ φ.continuous_of_finiteDimensional.continuousOn
    have hp : (1 : ℝ) ∈ s := ⟨w, by simp [hw], hw⟩
    have hm : (-1 : ℝ) ∈ s := ⟨-w, by simp [hn], hn⟩
    have hz : (0 : ℝ) ∈ s := hs.Icc_subset hm hp (by norm_num)
    obtain ⟨y, hy, hzero⟩ := hz
    exact hy hzero
  · intro V hV
    apply isPathConnected_compl_of_one_lt_codim
    apply Module.one_lt_rank_of_one_lt_finrank
    have hd := V.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun] at hd
    omega
