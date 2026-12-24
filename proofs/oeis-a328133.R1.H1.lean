import OMAReductions.R_oeis_a328133_R1

-- Credit: @chaselario

open OMA.S_oeis_a328133

private def good (m : ℕ) : Prop := esigma (esigma m) ≠ 4 * m

private instance (m : ℕ) : Decidable (good m) := by
  unfold good
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem blocks (q : ℕ) (hq : q < 18) :
    ∀ i : Fin 30, good (30 * q + i.val) := by
  interval_cases q <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a328133_R1.H1 := by
  intro m _hm hlt
  let i : Fin 30 := ⟨m % 30, Nat.mod_lt _ (by decide)⟩
  have hq : m / 30 < 18 := by omega
  have hdecomp : m = 30 * (m / 30) + i.val := by
    dsimp [i]
    omega
  change good m
  rw [hdecomp]
  exact blocks (m / 30) hq i
