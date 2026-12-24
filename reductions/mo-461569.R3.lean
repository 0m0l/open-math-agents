import OMAStatements.S_mo_461569

namespace OMA.R_mo_461569_R3

/- Credit: @bigdegenenergy. -/

/-- Exact classification for a leading `1` and a single nonzero units digit. -/
def H1 : Prop :=
  ∀ a d : ℕ, 2 ≤ a → 1 ≤ d → d ≤ 9 →
    ((Nat.digits 10 ((10 ^ a + d) ^ 2)).sum = 9 ↔ d = 2 ∨ d = 5)

/-- The classification outside the shape covered by the decimal-block computation. -/
def H2 : Prop :=
  ∀ n : ℕ, 375501 < n → (Nat.digits 10 (n ^ 2)).sum = 9 →
    (¬ ∃ a d : ℕ, 2 ≤ a ∧ 1 ≤ d ∧ d ≤ 9 ∧ n = 10 ^ a + d) →
    (∃ k, 0 < k ∧ n = 10 * k) ∨ (∃ a b, b ≤ a ∧ n = 10 ^ a + 10 ^ b + 1) ∨
      (∃ a, n = 5 * 10 ^ a + 1) ∨ (∃ a, n = 10 ^ a + 5)

/-- A low block smaller than the place value contributes its own digit sum. -/
private theorem sum_blocks {a x y : ℕ} (hx : x < 10 ^ a) (hy : 0 < y) :
    (Nat.digits 10 (x + 10 ^ a * y)).sum =
      (Nat.digits 10 x).sum + (Nat.digits 10 y).sum := by
  have hb : 1 < (10 : ℕ) := by decide
  have hl : (Nat.digits 10 x).length ≤ a :=
    le_of_not_gt fun h => (not_le_of_gt hx) ((Nat.lt_digits_length_iff hb x).mp h)
  have h := Nat.digits_append_zeroes_append_digits
    (b := 10) (k := a - (Nat.digits 10 x).length) (n := x) (m := y) hb hy
  rw [Nat.add_sub_of_le hl] at h
  rw [← h]
  simp [List.sum_append, List.sum_const_nat]

/-- The special case follows by expanding into three disjoint decimal blocks. -/
theorem h1_proved : H1 := by
  intro a d ha hd₁ hd₉
  have hp : 100 ≤ (10 : ℕ) ^ a := by
    exact Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) ha
  have hd2 : d ^ 2 < (10 : ℕ) ^ a := by nlinarith
  have hmid : 2 * d < (10 : ℕ) ^ a := by omega
  have hexpand : (10 ^ a + d) ^ 2 =
      d ^ 2 + 10 ^ a * (2 * d + 10 ^ a * 1) := by ring
  rw [hexpand, sum_blocks hd2 (by positivity), sum_blocks hmid (by decide : 0 < (1 : ℕ))]
  interval_cases d <;> decide

/-- In the special shape, `d = 2` uses `b = 0`, while `d = 5` is the last family. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_461569.main := by
  intro hspecial hrest n hn hsum
  by_cases hshape : ∃ a d : ℕ, 2 ≤ a ∧ 1 ≤ d ∧ d ≤ 9 ∧ n = 10 ^ a + d
  · obtain ⟨a, d, ha, hd₁, hd₉, rfl⟩ := hshape
    rcases (hspecial a d ha hd₁ hd₉).mp hsum with rfl | rfl
    · exact Or.inr (Or.inl ⟨a, 0, Nat.zero_le a, by norm_num [add_assoc]⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))
  · exact hrest n hn hsum hshape

end OMA.R_mo_461569_R3
