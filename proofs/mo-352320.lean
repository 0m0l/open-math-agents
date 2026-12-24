import OMAStatements.S_mo_352320
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  constructor
  · simp [OMA.S_mo_352320.fiber]
  · intro s hs
    rw [OMA.S_mo_352320.fiber, Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    refine ⟨-C s⁻¹, C s⁻¹, ?_⟩
    calc -C s⁻¹ * X + C s⁻¹ * (X + C s) = C s⁻¹ * C s := by ring
      _ = 1 := by rw [← C_mul]; simp [hs]
