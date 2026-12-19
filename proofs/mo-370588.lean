import OMAStatements.S_mo_370588
import Mathlib


open OMA.S_mo_370588 in
theorem vb370 (s : Bool) (q : Term) :
    braided s (value q) = value (if s then braid₂ q else braid₁ q) := by
  obtain ⟨c, t⟩ := q
  unfold braided value
  rw [map_smul, Module.Basis.constr_basis]
  cases s <;> simp [braid₁, braid₂, smul_smul, mul_comm]

open OMA.S_mo_370588 in
theorem bw370 (w : List Bool) (q : Term) : braidWord w (value q) = value (word w q) := by
  induction w with
  | nil => simp [braidWord, word]
  | cons s ss ih =>
    simp only [braidWord, LinearMap.comp_apply, ih, vb370]
    simp [word, List.foldr]

open OMA.S_mo_370588 in
theorem OMA.solution : type_of% @OMA.S_mo_370588.main := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  have hw : lifts.map (fun w => word w (1, witness)) =
      [(1, (0, 2, 1)), (1, (1, 0, 1)), (-1, (0, 0, 2)), (1, (0, 0, 2)), (1, (1, 2, 0)),
        (1, (0, 1, 0))] := by decide +kernel
  have hb : tensorBasis witness = value (1, witness) := by simp [value]
  have e : lifts.map (fun w => braidWord w (tensorBasis witness)) =
      (lifts.map (fun w => word w (1, witness))).map value := by
    rw [hb, List.map_map]
    congr 1
    funext w
    simp [bw370]
  rw [e, hw]
  simp [value, chains]
  module
