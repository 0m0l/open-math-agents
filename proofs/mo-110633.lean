import OMAStatements.S_mo_110633
import Mathlib.Topology.Order.DenselyOrdered

open OMA.S_mo_110633

namespace OMA.P_mo_110633

theorem isOpen_lt_of_semicontinuous {X : Type} [TopologicalSpace X] {u v : X → ℝ}
    (hu : LowerSemicontinuous u) (hv : UpperSemicontinuous v) :
    IsOpen {x : X | v x < u x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change v x < u x at hx
  obtain ⟨r, hvr, hru⟩ := exists_between hx
  have hx' : x ∈ (v ⁻¹' Set.Iio r) ∩ (u ⁻¹' Set.Ioi r) := ⟨hvr, hru⟩
  exact Filter.mem_of_superset
    (((hv.isOpen_preimage r).inter (hu.isOpen_preimage r)).mem_nhds hx')
    (fun y hy => show v y < u y from lt_trans hy.1 hy.2)

end OMA.P_mo_110633

theorem OMA.solution : type_of% @OMA.S_mo_110633.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro X _ u v hu hv
    exact ⟨OMA.P_mo_110633.isOpen_lt_of_semicontinuous hu hv,
      fun x hx => max_eq_left (le_of_lt (show v x < u x from hx))⟩
  · intro X _ u v u_k hc hv hle
    refine ⟨fun k => OMA.P_mo_110633.isOpen_lt_of_semicontinuous
      (hc k).lowerSemicontinuous hv, ?_⟩
    intro x hx
    exact Set.mem_iInter.mpr fun k =>
      lt_of_lt_of_le (show v x < u x from hx) (hle k x)
  · let u : ℝ → ℝ := Set.indicator {0} (fun _ => 1)
    refine ⟨u, fun _ => 0, ?_, upperSemicontinuous_const, ?_⟩
    · exact isClosed_singleton.upperSemicontinuous_indicator zero_le_one
    · have heq : {x : ℝ | 0 < u x} = {0} := by
        ext x
        by_cases hx : x = 0 <;> simp [u, hx, Set.indicator_apply]
      change ¬ IsOpen {x : ℝ | 0 < u x}
      rw [heq]
      exact not_isOpen_singleton 0
