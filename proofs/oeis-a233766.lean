import OMAStatements.S_oeis_a233766

open OMA.S_oeis_a233766

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a233766.main) := by
  rintro ⟨-, h⟩
  let P (m : ℕ) := ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ ¬ 5 ∣ m
  have atIndex (n m : ℕ) (hm : P m) (hc : Nat.count P m = n - 1) : A007775 n = m := by
    rw [A007775, ← hc]
    exact Nat.nth_count hm
  have h25 := h 25 (by decide)
  have val : A030133 90 = 9 := by norm_num [A030133]
  have zero : A030133 0 = 2 := rfl
  norm_num [a, atIndex 25 91 (by decide) (by decide), atIndex 1 1 (by decide) (by decide), val, zero] at h25
