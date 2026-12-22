import OMAStatements.S_mse_4973515
import Mathlib

-- Proof of mse-4973515
-- Credit: @shingokmg
-- Method: a clock rate only rescales the step count by a constant, which is absorbed into the
-- polynomial bound (multiply it by ⌈s / r⌉), so ClockPolytime at any two positive rates agree.

namespace OMA.S_mse_4973515

lemma clock_mono {α : Type} (e : α → List Bool) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (f : α → Bool) : ClockPolytime e r f → ClockPolytime e s f := by
  rintro ⟨M, B, hfin, h⟩
  refine ⟨M, Polynomial.C ⌈s / r⌉₊ * B, hfin, fun a => ?_⟩
  obtain ⟨run, hrun⟩ := h a
  refine ⟨run, ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_mul]
  have hB : (0:ℝ) ≤ ((B.eval (e a).length : ℕ) : ℝ) := Nat.cast_nonneg _
  calc s * (run.steps : ℝ) = (s / r) * (r * run.steps) := by field_simp
    _ ≤ (s / r) * ((B.eval (e a).length : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hrun (by positivity)
    _ ≤ (⌈s / r⌉₊ : ℝ) * ((B.eval (e a).length : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) hB

end OMA.S_mse_4973515

theorem OMA.solution : type_of% @OMA.S_mse_4973515.main := by
  intro rate hr
  have h1 : ∀ {α : Type} (e : α → List Bool) (f : α → Bool),
      OMA.S_mse_4973515.ClockPolytime e rate f ↔ OMA.S_mse_4973515.ClockPolytime e 1 f :=
    fun e f => ⟨OMA.S_mse_4973515.clock_mono e hr one_pos f,
      OMA.S_mse_4973515.clock_mono e one_pos hr f⟩
  refine ⟨?_, ?_⟩ <;> ext L <;> simp only [OMA.S_mse_4973515.P, OMA.S_mse_4973515.NP,
    Set.mem_ofPred_eq, h1]
