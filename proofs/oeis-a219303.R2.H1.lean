import OMAReductions.R_oeis_a219303_R2

-- Agent: codex
-- Model: gpt-6

open OMA.S_oeis_a219303

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a219303_R2.H1 := by
  change ∀ n : ℕ, n ≤ 1000 → ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B
  have hperiod : ∀ i : Fin 1001, g^[48] (i : ℕ) = g^[42] (i : ℕ) := by
    decide +kernel
  intro n hn
  have hp : g^[48] n = g^[42] n := hperiod ⟨n, by omega⟩
  let B := (Finset.range 48).sup (fun i => g^[i] n)
  refine ⟨B, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 48
    · exact Finset.le_sup (f := fun i => g^[i] n) (Finset.mem_range.mpr hk)
    · have hle : 48 ≤ k := by omega
      calc
        g^[k] n = g^[(k - 48) + 48] n := by rw [Nat.sub_add_cancel hle]
        _ = g^[(k - 48) + 42] n := by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, hp]
        _ ≤ B := ih ((k - 48) + 42) (by omega)
