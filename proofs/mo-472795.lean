import OMAStatements.S_mo_472795
import Mathlib
open OMA.S_mo_472795
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472795.main) := by
  intro h
  obtain ⟨T, hT⟩ := h (Module.finrank ℝ · ≤ 1) (fun V W hV ⟨e⟩ => e.finrank_eq ▸ hV) (by simp) fun V W hV hW => by simpa [Module.finrank_tensorProduct] using Nat.mul_le_mul hV hW
  let A : Cx (Module.finrank ℝ · ≤ 1) := ⟨{ X _ := ModuleCat.of ℝ ℝ, d _ _ := 0 }, fun _ => by simp⟩
  obtain ⟨e⟩ := hT A A 1
  have : Module.finrank ℝ _ ≤ 1 := (T A A).2 1
  rw [e.finrank_eq] at this
  simp [A, Module.finrank_pi_fintype, Module.finrank_tensorProduct] at this
