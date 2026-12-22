import OMAStatements.S_mo_345253

-- Problem: Uncountability of Scott-continuous endomaps of Set N
-- Upstream: statements/mo-345253.lean (declaration OMA.S_mo_345253.main)
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_345253.main := by
  intro denote hsurj
  let D : Set ℕ := {n : ℕ | n ∉ (denote n).val ∅}
  rcases hsurj ⟨Function.const (Set ℕ) D, ScottContinuous.const D⟩ with ⟨k, hk⟩
  have hval : (denote k).val ∅ = D := by
    have := congr_arg (fun g => g.val ∅) hk
    simpa using this
  have hiff : k ∈ D ↔ k ∉ D := by
    change k ∉ (denote k).val ∅ ↔ k ∉ D
    rw [hval]
  exact iff_not_self hiff
