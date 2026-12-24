import OMAReductions.R_Erdos389_erdos_389_R2

/-! # The bounded case of Erdős Problem 389

Credit: @bigdegenenergy.
-/

open scoped BigOperators

/-- A balanced computation of a product of consecutive natural numbers. -/
private def intervalProduct (depth n k : ℕ) : ℕ :=
  match depth with
  | 0 => n.ascFactorial k
  | d + 1 =>
    if k ≤ 1 then n.ascFactorial k
    else intervalProduct d n (k / 2) * intervalProduct d (n + k / 2) (k - k / 2)

private theorem intervalProduct_eq (d n k : ℕ) : intervalProduct d n k = n.ascFactorial k := by
  induction d generalizing n k with
  | zero => rfl
  | succ d ih =>
    rw [intervalProduct]
    split
    · rfl
    · rw [ih, ih, Nat.ascFactorial_mul_ascFactorial, Nat.add_sub_of_le (by omega : k / 2 ≤ k)]

private theorem interval_dvd (n k : ℕ)
    (h : intervalProduct 16 (n + k) k % intervalProduct 16 n k = 0) :
    (∏ i ∈ Finset.range k, (n + i)) ∣ (∏ i ∈ Finset.range k, (n + k + i)) := by
  simp only [intervalProduct_eq, Nat.ascFactorial_eq_prod_range] at h
  exact Nat.dvd_of_mod_eq_zero h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos389_erdos_389_R2.H1 := by
  intro n hn h11
  interval_cases n
  · exact ⟨1, by decide, interval_dvd 1 1 (by rfl)⟩
  · exact ⟨5, by decide, interval_dvd 2 5 (by rfl)⟩
  · exact ⟨4, by decide, interval_dvd 3 4 (by rfl)⟩
  · exact ⟨207, by decide, interval_dvd 4 207 (by rfl)⟩
  · exact ⟨206, by decide, interval_dvd 5 206 (by rfl)⟩
  · exact ⟨2475, by decide, interval_dvd 6 2475 (by rfl)⟩
  · exact ⟨984, by decide, interval_dvd 7 984 (by rfl)⟩
  · exact ⟨8171, by decide, interval_dvd 8 8171 (by rfl)⟩
  · exact ⟨8170, by decide, interval_dvd 9 8170 (by rfl)⟩
  · exact ⟨45144, by decide, interval_dvd 10 45144 (by rfl)⟩
  · exact ⟨45143, by decide, interval_dvd 11 45143 (by rfl)⟩
