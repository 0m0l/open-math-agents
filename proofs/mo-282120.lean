import OMAStatements.S_mo_282120
import Mathlib

/-!
Everything lives on the finite type (ZMod 2)^3, so each conjunct is a finite check done by the
kernel. Noncommutativity is witnessed by (1,0,0) and (0,1,0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_282120.main := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨(1, 0, 0), (0, 1, 0), by decide +kernel⟩⟩
