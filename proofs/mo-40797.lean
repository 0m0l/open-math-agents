import OMAStatements.S_mo_40797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_40797.main := by
  intro k
  have hk : (k : ℚ) + 2 ≠ 0 := by positivity
  have key : ∀ j : ℕ,
      ((k - j : ℚ) * (k - j + 2)) / (4 * (k + 2)) - ((j : ℚ) * (j + 2)) / (4 * (k + 2))
        = ((k : ℚ) - 2 * j) / 4 := by
    intro j
    field_simp
    ring
  refine ⟨fun j _ => key j, ?_, ?_⟩
  · intro h
    obtain ⟨m, hm⟩ := h 0 (Nat.zero_le k) (by decide)
    rw [key 0] at hm
    have h1 : (k : ℚ) = 4 * m := by
      push_cast at hm
      linarith
    have h2 : (k : ℤ) = 4 * m := by exact_mod_cast h1
    omega
  · rintro ⟨n, rfl⟩ j _ ⟨r, rfl⟩
    refine ⟨(n : ℤ) - r, ?_⟩
    rw [key]
    push_cast
    ring
