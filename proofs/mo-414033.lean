import OMAStatements.S_mo_414033
import Mathlib

/-- Counterexample G₁ = ℝ, G₂ = PUnit, X = PUnit: C(PUnit, ℝ) has two distinct elements while C(PUnit, PUnit) is a subsingleton, so no bijection exists. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414033.main) := by
  intro h
  obtain ⟨e⟩ := h ℝ PUnit PUnit
  have h1 : (0 : C(PUnit, ℝ)) = ContinuousMap.const _ 1 :=
    e.injective (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
  have h2 := congrArg (fun f => f PUnit.unit) h1
  simp at h2
