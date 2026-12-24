import OMAStatements.S_arxiv_2509_16868
import Mathlib

theorem OMA.L (a : ℤ → ℝ) (hnn : ∀ i, 0 ≤ a i) (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    (hi : ℤ) (j : ℤ) (hpos : ∀ t, j ≤ t → t ≤ hi → 0 < a t) :
    ∀ n : ℕ, j + n + 1 ≤ hi → a j * a (j + n + 1) ≤ a (j + 1) * a (j + n) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Nat.cast_zero, add_zero]
    rw [mul_comm]
  | succ n ih =>
    intro hn
    have e1 : j + ((n + 1 : ℕ) : ℤ) + 1 = (j + n + 1) + 1 := by push_cast; ring
    have e2 : j + ((n + 1 : ℕ) : ℤ) = j + n + 1 := by push_cast; ring
    rw [e1, e2]
    have h1 := ih (by push_cast at hn; omega)
    have h2 := hlc (j + n + 1)
    have e3 : j + n + 1 - 1 = j + n := by ring
    rw [e3] at h2
    have p1 : 0 < a (j + n) := hpos _ (by omega) (by push_cast at hn; omega)
    have p2 : 0 < a (j + n + 1) := hpos _ (by omega) (by push_cast at hn; omega)
    have hc : 0 < a (j + n) * a (j + n + 1) := mul_pos p1 p2
    have key : (a j * a (j + n + 1 + 1)) * (a (j + n) * a (j + n + 1))
        ≤ (a (j + 1) * a (j + n + 1)) * (a (j + n) * a (j + n + 1)) := by
      have := mul_le_mul h1 h2 (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (hnn _) (hnn _))
      nlinarith [this]
    exact le_of_mul_le_mul_right key hc

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main := by
  intro a hnn hlc hnz
  have main : ∀ i k : ℤ, 0 ≤ k → a (i - k) * a (i + k) ≤ a i ^ 2 := by
    intro i k hk
    by_cases h0 : a (i - k) = 0 ∨ a (i + k) = 0
    · rcases h0 with h | h <;> rw [h] <;> simp [sq_nonneg]
    push Not at h0
    obtain ⟨hL, hR⟩ := h0
    have hpos : ∀ t, i - k ≤ t → t ≤ i + k → 0 < a t := by
      intro t h1 h2
      rcases eq_or_lt_of_le h1 with h1 | h1
      · rw [← h1]; exact lt_of_le_of_ne (hnn _) (Ne.symm hL)
      rcases eq_or_lt_of_le h2 with h2 | h2
      · rw [h2]; exact lt_of_le_of_ne (hnn _) (Ne.symm hR)
      exact lt_of_le_of_ne (hnn _) (Ne.symm (hnz _ _ _ h1 h2 hL hR))
    -- T(m) for m ≤ k
    have T : ∀ m : ℕ, (m : ℤ) ≤ k → a (i - m) * a (i + m) ≤ a i ^ 2 := by
      intro m
      induction m with
      | zero => intro _; simp [sq]
      | succ m ih =>
        intro hm
        push_cast at hm ⊢
        have ih' := ih (by omega)
        -- S: a(i-m-1) a(i+m+1) ≤ a(i-m) a(i+m)
        have S := OMA.L a hnn hlc (i + k) (i - (m + 1)) (fun t h1 h2 => hpos t (by omega) h2)
          (2 * m + 1) (by push_cast; omega)
        have e1 : i - (↑m + 1) + ((2 * m + 1 : ℕ) : ℤ) + 1 = i + (m + 1) := by push_cast; ring
        have e2 : i - (↑m + 1) + 1 = i - m := by ring
        have e3 : i - (↑m + 1) + ((2 * m + 1 : ℕ) : ℤ) = i + m := by push_cast; ring
        rw [e1, e2, e3] at S
        linarith
    have := T k.toNat (by omega)
    rwa [Int.toNat_of_nonneg hk] at this
  intro i k
  rcases le_or_gt 0 k with hk | hk
  · exact main i k hk
  · have := main i (-k) (by omega)
    rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm] at this
    exact this
