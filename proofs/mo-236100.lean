import OMAStatements.S_mo_236100
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_236100 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236100.main) := by
  intro h
  obtain ⟨e⟩ := h (fun _ => 2) (fun s => s + 1) contDiffOn_const (fun _ _ => by norm_num)
    (fun s _ => by simpa using (hasDerivAt_id s).add_const 1)
  obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum invAlg))
  obtain ⟨⟨z, hz⟩⟩ := e.symm x
  have := Complex.normSq_nonneg (z : ℂ)
  linarith
