import OMAReductions.R_oeis_a305315_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a305315

private instance (x y m : ℕ) : Decidable (IsOrderedMarkoff x y m) := by
  unfold IsOrderedMarkoff
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem finite_check : ∀ (k : Fin 5) (x y : Fin 35),
    IsOrderedMarkoff x.val y.val (Nat.fib (2 * k.val + 1)) → x.val = 1 := by
  decide

theorem OMA.solution : OMA.R_oeis_a305315_R1.H1 := by
  intro k x y hk h
  have hm : Nat.fib (2 * k + 1) ≤ 34 := by
    interval_cases k <;> decide
  have hx : x < 35 := by have := h.2.1; have := h.2.2.1; omega
  have hy : y < 35 := by have := h.2.2.1; omega
  exact finite_check ⟨k, by omega⟩ ⟨x, hx⟩ ⟨y, hy⟩ h

