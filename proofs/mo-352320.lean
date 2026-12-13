import OMAStatements.S_mo_352320
import Mathlib

open Polynomial OMA.S_mo_352320

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  constructor
  · unfold fiber
    simp [map_zero, add_zero]
  · intro s hs
    rw [Ideal.eq_top_iff_one]
    have hX : (X : ℚ[X]) ∈ fiber s := Ideal.subset_span (by simp)
    have hXs : (X + C s : ℚ[X]) ∈ fiber s := Ideal.subset_span (by simp)
    have hCs : C s ∈ fiber s := by
      have h := Ideal.sub_mem (fiber s) hXs hX
      simpa using h
    have h1 : C s⁻¹ * C s ∈ fiber s := Ideal.mul_mem_left (fiber s) (C s⁻¹) hCs
    simpa [← map_mul, inv_mul_cancel₀ hs] using h1
