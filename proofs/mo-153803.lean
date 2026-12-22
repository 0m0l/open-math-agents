import OMAStatements.S_mo_153803
import Mathlib

open scoped BoundedContinuousFunction
open Filter MeasureTheory OMA.S_mo_153803

theorem OMA.solution : type_of% @OMA.S_mo_153803.main := by
  rintro ⟨μ, hp, hzero, hb, hcont⟩
  let F : State →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact ⟨((↑) : Set.Icc (0:ℝ) 1 → ℝ), continuous_subtype_val⟩).compContinuous ⟨fun v => Set.projIcc 0 1 zero_le_one (v leftEnd), continuous_projIcc.comp (continuous_eval_const leftEnd)⟩
  have h := hcont F (ContinuousMap.const _ 1)
  rw [hzero, integral_dirac] at h
  have := tendsto_nhds_unique (h.congr' (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun t ht => integral_eq_zero_of_ae ((hb t _ ht).mono fun v hv => by simp [F, hv]))) tendsto_const_nhds
  simp [F] at this
