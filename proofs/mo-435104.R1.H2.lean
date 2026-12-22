import OMAReductions.R_mo_435104_R1
-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)

open OMA.S_mo_435104

private theorem oddRow (n k : ℕ) :
    entries (Nat.bit true n) k = k * entries n k + entries n (k - 1) := by
  unfold entries
  rw [Nat.binaryRec_eq true n (Or.inr (fun _ => rfl)), if_pos rfl]

private theorem allColumns (r k : ℕ) :
    entries (2 ^ r - 1) k = Nat.stirlingSecond (r + 2) k := by
  induction r generalizing k with
  | zero =>
    change (if k = 1 ∨ k = 2 then (1 : ℚ) else 0) = Nat.stirlingSecond 2 k
    by_cases h : k ≤ 2
    · interval_cases k <;> decide
    · rw [if_neg (by omega), Nat.stirlingSecond_eq_zero_of_lt (by omega : 2 < k)]
      rfl
  | succ r ih =>
    have hbit : 2 ^ (r + 1) - 1 = Nat.bit true (2 ^ r - 1) := by
      change 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1
      rw [pow_succ]
      have := Nat.two_pow_pos r
      omega
    rw [hbit, oddRow]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ (r + 2) k]
      simp [ih]

theorem OMA.solution : OMA.R_mo_435104_R1.H2 := by
  intro r k _
  exact allColumns r k
