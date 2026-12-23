import OMAReductions.R_oeis_a290198_R1
import Mathlib.Algebra.BigOperators.Intervals

namespace A290198Rule721

open OMA.S_oeis_a290198

theorem far (t : ℕ) : ∀ x y : ℤ, ((t : ℤ) < x ∨ x < -(t : ℤ) ∨ (t : ℤ) < y ∨ y < -(t : ℤ)) →
    state t x y = decide (0 < t) := by
  induction t with
  | zero =>
    intro x y h
    simp only [state, CharP.cast_eq_zero, neg_zero, lt_self_iff_false, decide_false,
      decide_eq_false_iff_not]
    omega
  | succ t ih =>
    intro x y h
    push_cast at h
    simp only [state]
    rw [ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · decide
    · rw [show decide (0 < t) = true by simp [ht], show decide (0 < t + 1) = true by simp]
      decide

def B (x y : ℤ) : Bool := decide (¬ (x = 0 ∧ y = 0))

theorem stable (x y : ℤ) :
    Nat.testBit 721 ((B x y).toNat + 2 * ((B (x - 1) y).toNat + (B (x + 1) y).toNat +
      (B x (y - 1)).toNat + (B x (y + 1)).toNat)) = B x y := by
  by_cases h0 : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h0; decide
  by_cases h1 : x = 1 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h1; decide
  by_cases h2 : x = -1 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h2; decide
  by_cases h3 : x = 0 ∧ y = 1
  · obtain ⟨rfl, rfl⟩ := h3; decide
  by_cases h4 : x = 0 ∧ y = -1
  · obtain ⟨rfl, rfl⟩ := h4; decide
  have e : ∀ u v : ℤ, ¬ (u = 0 ∧ v = 0) → B u v = true := fun u v h => by simp [B, h]
  rw [e x y h0, e (x - 1) y (by omega), e (x + 1) y (by omega), e x (y - 1) (by omega),
    e x (y + 1) (by omega)]
  decide

set_option maxRecDepth 10000 in
theorem base (x y : ℤ) (hx1 : -4 ≤ x) (hx2 : x ≤ 4) (hy1 : -4 ≤ y) (hy2 : y ≤ 4) :
    state 4 x y = B x y := by
  interval_cases x <;> interval_cases y <;> decide +kernel

theorem settled (t : ℕ) (ht : 4 ≤ t) : ∀ x y : ℤ, state t x y = B x y := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro x y
    by_cases h : -4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4
    · exact base x y h.1 h.2.1 h.2.2.1 h.2.2.2
    · rw [far 4 x y (by push_cast; omega)]
      have : ¬ (x = 0 ∧ y = 0) := by omega
      simp [B, this]
  | succ t _ ih =>
    intro x y
    simp only [state, ih]
    exact stable x y

theorem a_eq (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = 2 ^ (n + 1) - 2 := by
  have hs : ∀ k : ℕ, state n (k : ℤ) (k : ℤ) = decide (k ≠ 0) := by
    intro k
    rw [settled n hn, B]
    simp
  have key : ∀ m : ℕ, ((∑ k ∈ Finset.range (m + 1),
      if decide (k ≠ 0) = true then 2 ^ k else 0 : ℕ) : ℤ) = 2 ^ (m + 1) - 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      push_cast at ih ⊢
      rw [ih]
      simp
      ring
  unfold a
  simp only [hs]
  exact key n

end A290198Rule721

theorem OMA.solution : OMA.R_oeis_a290198_R1.H2 := A290198Rule721.a_eq
