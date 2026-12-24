import OMAStatements.S_mo_361937
import Mathlib

/-!
The measure may vanish on the entire singleton. The identity matrix
satisfies the determinant equation while the solution is constantly one.
-/

open MeasureTheory OMA.S_mo_361937 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361937.main) := by
  intro h
  let _ : MeasureSpace Unit := { toMeasurableSpace := ⊤, volume := 0 }
  let d : MongeAmpereData 1 Unit :=
    ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, ∅⟩
  have hz : (volume : Measure Unit) = 0 := rfl
  obtain ⟨c, hc⟩ := h 1 d (by simp [d]) 2 (by norm_num)
    (by intro x; simp [d]) (by simp [hz])
  specialize hc ()
  norm_num [d, hz] at hc
