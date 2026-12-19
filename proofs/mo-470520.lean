import OMAStatements.S_mo_470520
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470520.main) := by
  intro h
  have hmono : Monotone (fun p : Fin 2 × Fin 2 => ((max p.1.val p.2.val : ℕ) : ℝ)) := by
    intro a b hab
    exact Nat.cast_le.2 (Fin.le_iff_val_le_val.1 (max_le_max hab.1 hab.2))
  obtain ⟨μ, hμ0, -, hf⟩ := h (Fin 2 × Fin 2) (fun p => ((max p.1.val p.2.val : ℕ) : ℝ)) hmono
    (fun p => by positivity)
    (fun p => by
      have : (max p.1 p.2 : Fin 2).val ≤ 1 := Nat.lt_succ_iff.1 (max p.1 p.2).isLt
      exact_mod_cast this)
    (by simp)
  have e00 := hf (0, 0)
  have e10 := hf (1, 0)
  have e01 := hf (0, 1)
  have e11 := hf (1, 1)
  have s00 : Finset.univ.filter (fun q : Fin 2 × Fin 2 => q ≤ (0, 0)) = {(0, 0)} := by decide
  have s10 : Finset.univ.filter (fun q : Fin 2 × Fin 2 => q ≤ (1, 0)) = {(0, 0), (1, 0)} := by decide
  have s01 : Finset.univ.filter (fun q : Fin 2 × Fin 2 => q ≤ (0, 1)) = {(0, 0), (0, 1)} := by decide
  have s11 : Finset.univ.filter (fun q : Fin 2 × Fin 2 => q ≤ (1, 1)) =
      {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
  rw [s00] at e00
  rw [s10] at e10
  rw [s01] at e01
  rw [s11] at e11
  simp [Finset.sum_insert, Finset.sum_singleton] at e00 e10 e01 e11
  have := hμ0 (1, 1)
  linarith
