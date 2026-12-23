import OMAStatements.S_mo_431641
import Mathlib

open OMA.S_mo_431641

theorem OMA.solution : type_of% @OMA.S_mo_431641.main := by
  have vss (B : ℕ → ℕ → ℤ) (n k : ℕ) :
      value B (n + 1) (k + 1) = value B n (k + 1) + value B (n + 1) k + value B n k := by
    simp only [value]; rw [walks]
    simp [List.map_append, List.sum_append, List.map_map, Function.comp_def, extend, add_assoc]
  refine ⟨fun A hA n => ?_, fun a b c => ?_⟩
  · induction n with
    | zero => intro k; simp [value, walks]
    | succ n ih =>
      intro k; induction k with
      | zero => simp [value, walks]
      | succ k ihk => rw [vss, hA n k, ih (k + 1), ih k, ihk]
  · let bnd (x : ℤ) : ℕ → ℕ → ℤ
      | 0, 0 => a
      | 1, 0 => b
      | 0, 1 => c
      | 2, 0 => x
      | _, _ => 0
    refine ⟨value (bnd 0), value (bnd 1), vss _, vss _, ?_, ?_, ?_⟩
    · simp [initial, value, walks, bnd]
    · simp [initial, value, walks, bnd]
    · intro h
      simp [value, walks, extend, bnd] at h
