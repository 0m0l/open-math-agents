import OMAStatements.S_mo_501696
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_501696.main := by
  intro H
  let p : Submodule ℚ (ℕ → ℚ) :=
    { carrier := {v | ∃ N, ∀ n ≥ N, v n = 0}
      add_mem' := by
        rintro a b ⟨N1, h1⟩ ⟨N2, h2⟩
        refine ⟨max N1 N2, fun n hn => ?_⟩
        simp [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]
      zero_mem' := ⟨0, fun n _ => rfl⟩
      smul_mem' := by
        rintro c a ⟨N, h⟩
        exact ⟨N, fun n hn => by simp [h n hn]⟩ }
  have h1 : (1 : ℕ → ℚ) ∉ p := by
    rintro ⟨N, h⟩
    have := h N le_rfl
    simp at this
  obtain ⟨f, hf1, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  have hzero : ∀ v ∈ p, f v = 0 := by
    intro v hv
    have : f v ∈ p.map f := Submodule.mem_map_of_mem hv
    rw [hfp] at this
    simpa using this
  obtain ⟨s, α, hα⟩ := H ℚ f
  have hk : ∀ k ∈ s, α k = 0 := by
    intro k hk
    have hmem : (Pi.single k 1 : ℕ → ℚ) ∈ p := ⟨k+1, fun n hn => by
      simp [Pi.single_apply, show n ≠ k by omega]⟩
    have := hzero _ hmem
    rw [hα] at this
    simpa [Pi.single_apply, hk] using this
  apply hf1
  rw [hα]
  exact Finset.sum_eq_zero (fun k hk' => by simp [hk k hk'])
