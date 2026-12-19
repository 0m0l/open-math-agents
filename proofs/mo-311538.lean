import OMAStatements.S_mo_311538
import Mathlib

open MeasureTheory Set
open OMA.S_mo_311538

theorem OMA.solution : type_of% @OMA.S_mo_311538.main := by
  intro n U A μ hU hA hmin B ν hB ⟨K, hK, hKU, hab⟩
  have hV := hU.sdiff hK.isClosed
  have hout : μ (U \ K) = ν (U \ K) := by
    rw [hA.2.2 _ hV sdiff_subset, hB.2.2 _ hV sdiff_subset, openPerimeter, openPerimeter]
    congr! 4 with φ
    refine setIntegral_congr_fun hV.measurableSet fun x hx => ?_
    have := mt (@hab x) hx.2
    simp only [indicator, mem_union, mem_sdiff] at this ⊢
    by_cases x ∈ A <;> simp_all
  rw [← measure_inter_add_sdiff (μ := μ) U hK.isClosed.measurableSet,
    ← measure_inter_add_sdiff (μ := ν) U hK.isClosed.measurableSet, inter_eq_right.2 hKU, hout]
  exact add_le_add (hmin K B ν hK hKU hB hab) le_rfl
