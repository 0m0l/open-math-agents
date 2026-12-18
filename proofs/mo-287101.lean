import OMAStatements.S_mo_287101
import Mathlib
open OMA.S_mo_287101

theorem c (z : TensorProduct MU (ℕ → MU) ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ n, ∃ k : ℤ, comparison z n * d = k := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨1, one_pos, fun n => ⟨0, by simp⟩⟩
  | tmul a q => exact ⟨q.den, q.den_pos, fun n => ⟨aug (a n) * q.num, by simp [comparison, mul_assoc]⟩⟩
  | add x y hx hy =>
    obtain ⟨d, hd, hx⟩ := hx
    obtain ⟨e, he, hy⟩ := hy
    refine ⟨d * e, by positivity, fun n => ?_⟩
    obtain ⟨a, ha⟩ := hx n
    obtain ⟨b, hb⟩ := hy n
    exact ⟨a * e + b * d, by push_cast [← ha, ← hb]; simp; ring⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287101.main) := by
  intro h
  obtain ⟨z, hz⟩ := h fun n : ℕ => 1 / (n + 1)
  obtain ⟨d, hd, H⟩ := c z
  obtain ⟨k, hk⟩ := H d
  rw [hz] at hk
  field_simp at hk
  have : (d : ℤ) = (d + 1) * k := by exact_mod_cast hk
  rcases le_or_gt k 0 with h | h <;> nlinarith
