import OMAStatements.S_oeis_a133058

open OMA.S_oeis_a133058

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a133058.main := by
  have step (n : ℕ) : a133058 (n + 2) = aStep133058 (a133058 (n + 1)) (n + 2) := rfl
  have cycle (s : ℕ) (h : a133058 (s + 2) = 1) (he : 2 ∣ s + 6) :
      a133058 (s + 3) = s + 5 ∧ a133058 (s + 4) = 2 * (s + 5) ∧
      a133058 (s + 5) = 2 ∧ a133058 (s + 6) = 1 := by
    have h1 : a133058 (s + 3) = s + 5 := by
      rw [step (s + 1), h]
      simp [aStep133058] <;> omega
    have h2 : a133058 (s + 4) = 2 * (s + 5) := by
      have hg := (Nat.gcd_self_add_left (s + 4) 1).trans (Nat.gcd_one_left _)
      rw [step (s + 2), h1, aStep133058, if_pos hg]
      omega
    have h3 : a133058 (s + 5) = 2 := by
      rw [step (s + 3), h2]
      simp only [aStep133058, Nat.gcd_mul_left_left, if_neg (show s + 5 ≠ 1 by omega)]
      exact Nat.mul_div_cancel _ (by omega)
    exact ⟨h1, h2, h3, by
      rw [step (s + 4), h3]
      simp [aStep133058, Nat.gcd_eq_left he]⟩
  have even (t : ℕ) : 2 ∣ 636 + 4 * t + 6 := ⟨321 + 2 * t, by omega⟩
  have start (t : ℕ) : a133058 (636 + 4 * t + 2) = 1 := by
    induction t with
    | zero => decide
    | succ t ih =>
      simpa only [show 636 + 4 * (t + 1) + 2 = 636 + 4 * t + 6 by omega] using
        (cycle _ ih (even t)).2.2.2
  intro t
  obtain ⟨h1, h2, h3, _⟩ := cycle _ (start t) (even t)
  have block := And.intro (start t) (And.intro h1 (And.intro h2 h3))
  simpa only [Nat.add_right_comm 636 (4 * t)] using block
