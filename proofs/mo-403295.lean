import OMAStatements.S_mo_403295
import Mathlib
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_403295.main := by
  intro G E _ _ _ _ _ _ _ p localConj f hf
  filter_upwards [localConj f] with h hh
  intro hs
  obtain ⟨a, ha⟩ := hh
  have hc (x : G) : x * p a = p a * x := by
    have k := congrArg p (ha x)
    simp only [hs, hf, map_mul, map_inv] at k
    calc
      x * p a = p a * ((p a)⁻¹ * x * p a) := by group
      _ = p a * x := by rw [← k]
  refine ⟨(f (p a))⁻¹ * a, by simp [hf], ?_⟩
  intro x
  have k := congrArg f (hc x)
  simp only [map_mul] at k
  rw [ha x, mul_inv_rev, inv_inv]
  calc
    a⁻¹ * f x * a = a⁻¹ * (f x * f (p a)) * (f (p a))⁻¹ * a := by group
    _ = _ := by rw [k]; group
