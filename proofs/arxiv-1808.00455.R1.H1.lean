import OMAReductions.R_arxiv_1808_00455_R1

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem arxiv1808_choose_strict_first (a k r : ℕ)
    (har : r ≤ a) (hak : a < k) (hr : 0 < r) :
    Nat.choose a r < Nat.choose k r := by
  have step : Nat.choose a r < Nat.choose (a + 1) r := by
    have er : r = (r - 1) + 1 := by omega
    rw [er, Nat.choose_succ_succ']
    have hp := Nat.choose_pos (show r - 1 ≤ a by omega)
    omega
  exact lt_of_lt_of_le step (Nat.choose_le_choose r (Nat.succ_le_of_lt hak))

theorem OMA.solution : OMA.R_arxiv_1808_00455_R1.H1 := by
  intro k r a hr2 hrk ha hak
  by_cases har : a < r
  · rw [Nat.choose_eq_zero_of_lt har]
    have hp : 0 < a * Nat.choose k r := Nat.mul_pos ha (Nat.choose_pos hrk)
    omega
  · have har' : r ≤ a := by omega
    have inner : Nat.choose (a - 1) (r - 1) < Nat.choose (k - 1) (r - 1) := by
      apply arxiv1808_choose_strict_first
      · omega
      · omega
      · omega
    have aid : a * Nat.choose (a - 1) (r - 1) = Nat.choose a r * r := by
      have ea : a - 1 + 1 = a := by omega
      have er : r - 1 + 1 = r := by omega
      simpa only [ea, er] using (Nat.add_one_mul_choose_eq (a - 1) (r - 1))
    have kid : k * Nat.choose (k - 1) (r - 1) = Nat.choose k r * r := by
      have ek : k - 1 + 1 = k := by omega
      have er : r - 1 + 1 = r := by omega
      simpa only [ek, er] using (Nat.add_one_mul_choose_eq (k - 1) (r - 1))
    have hmul : (a * k) * Nat.choose (a - 1) (r - 1) <
        (a * k) * Nat.choose (k - 1) (r - 1) :=
      Nat.mul_lt_mul_of_pos_left inner (Nat.mul_pos ha (by omega))
    have hscaled : r * (k * Nat.choose a r) < r * (a * Nat.choose k r) := by
      calc
        r * (k * Nat.choose a r) = k * (Nat.choose a r * r) := by ring
        _ = k * (a * Nat.choose (a - 1) (r - 1)) := by rw [aid]
        _ = (a * k) * Nat.choose (a - 1) (r - 1) := by ring
        _ < (a * k) * Nat.choose (k - 1) (r - 1) := hmul
        _ = a * (k * Nat.choose (k - 1) (r - 1)) := by ring
        _ = a * (Nat.choose k r * r) := by rw [kid]
        _ = r * (a * Nat.choose k r) := by ring
    have hlt : k * Nat.choose a r < a * Nat.choose k r := by
      exact (Nat.mul_lt_mul_left (by omega : 0 < r)).mp hscaled
    omega
