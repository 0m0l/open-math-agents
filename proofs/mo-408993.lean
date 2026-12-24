import OMAStatements.S_mo_408993
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_408993 in
theorem OMA.S_mo_408993.card_ge (T : ℕ) : T ^ 2 ≤ (latticeAtoms T).card := by
  have hsub : (Finset.Ico (T : ℤ) (2 * T)) ×ˢ (Finset.Ico (0 : ℤ) T) ⊆ latticeAtoms T := by
    intro z hz
    obtain ⟨a, b⟩ := z
    simp only [Finset.mem_product, Finset.mem_Ico] at hz
    simp only [latticeAtoms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by nlinarith, by nlinarith⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico] at this
  have e1 : (2 * (T : ℤ) - T).toNat = T := by omega
  have e2 : ((T : ℤ) - 0).toNat = T := by omega
  rw [e1, e2] at this
  nlinarith

open OMA.S_mo_408993 in
theorem OMA.solution : type_of% @OMA.S_mo_408993.main := by
  apply Filter.tendsto_atTop_mono (f := fun n : ℕ => ((n : ℝ) + 1))
  · intro n
    simp only [totalMass]
    have h := OMA.S_mo_408993.card_ge (n + 1)
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hpos]
    have : (((n + 1) ^ 2 : ℕ) : ℝ) ≤ ((latticeAtoms (n + 1)).card : ℝ) := by exact_mod_cast h
    push_cast at this ⊢
    nlinarith
  · exact Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
