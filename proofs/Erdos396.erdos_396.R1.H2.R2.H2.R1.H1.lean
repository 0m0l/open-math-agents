import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H1: base-p digit shift of the Kummer carry count (shorter proof).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1.H1 := by
  intro p n hp hr
  have k (j) : p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) ↔ p ^ j ≤ 2 * (n / p % p ^ j) := by
    rw [pow_succ', Nat.mod_mul]
    generalize n / p % p ^ j = Y; generalize n % p = r at hr ⊢
    exact ⟨fun h => by nlinarith, fun h => by linarith [Nat.mul_le_mul_left p h]⟩
  have L (j m x) (h : p ^ j ≤ 2 * (m % x)) : j ≤ Nat.log p (2 * m) :=
    Nat.le_log_of_pow_le hp.one_lt (h.trans (by have := Nat.mod_le m x; omega))
  refine Finset.card_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ <;> intro a <;> simp <;> intro h _ h2
  · rcases a with _|_|b
    · omega
    · simp at h2; omega
    · have := (k _).1 h2; exact ⟨⟨by omega, by have := L _ _ _ this; omega⟩, this⟩
  · have := (k _).2 h2; exact ⟨L _ _ _ this, this⟩
  · omega
