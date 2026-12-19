import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1

/-!
# Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H1

With `d` the base-`p` digit of `m` at position `j - 1`, `m % p ^ j = m % p ^ (j - 1) + p ^ (j - 1) d` (`Nat.mod_pow_succ`), so `p ≤ 2 d` gives `p ^ j ≤ 2 (m % p ^ j)`: every large-digit position is a carry position.
-/

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1
-- Credit: @SulkBash

namespace Erdos396Carry

/-- A base-`p` digit `d` at position `j - 1` with `p ≤ 2 d` forces a carry at position `j`. -/
lemma digit_carry {m p j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) (h : p ≤ 2 * ((m / p ^ (j - 1)) % p)) :
    p ^ j ≤ 2 * (m % p ^ j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  rw [Nat.mod_pow_succ, pow_succ]
  have := Nat.mul_le_mul_left (p ^ i) h
  nlinarith [Nat.zero_le (m % p ^ i)]

end Erdos396Carry

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1.H1 := by
  intro m p hp hm
  apply card_le_card
  intro j hj
  obtain ⟨hjs, hd⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hjs, Erdos396Carry.digit_carry hp.pos (mem_Ico.mp hjs).1 hd⟩
