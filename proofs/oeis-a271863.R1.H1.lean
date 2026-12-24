import OMAReductions.R_oeis_a271863_R1
import Mathlib

-- Step: hypothesis H1 of the reduction, injectivity of a. Step n + 1 composes the previous
-- arrangement with the reversal of the block (n, n + length], an involution of the naturals,
-- and arrangement 0 = succ is injective, so every arrangement is injective. Positions at most n
-- are untouched from step n + 1 on, so a i = arrangement i i = arrangement j i for every j >= i,
-- and injectivity of arrangement j gives the claim.

theorem OMA.solution : OMA.R_oeis_a271863_R1.H1 := by
  unfold OMA.R_oeis_a271863_R1.H1
  have step : ∀ n i, OMA.S_oeis_a271863.arrangement (n + 1) i =
      if n < i ∧ i ≤ n + OMA.S_oeis_a271863.arrangement n (OMA.S_oeis_a271863.reversalIndex n)
      then OMA.S_oeis_a271863.arrangement n
        (n + n + OMA.S_oeis_a271863.arrangement n (OMA.S_oeis_a271863.reversalIndex n) + 1 - i)
      else OMA.S_oeis_a271863.arrangement n i := by
    intro n i
    first
      | rfl
      | simp only [OMA.S_oeis_a271863.arrangement]
      | (rw [OMA.S_oeis_a271863.arrangement])
  have inj : ∀ n, Function.Injective (OMA.S_oeis_a271863.arrangement n) := by
    intro n
    induction n with
    | zero =>
      intro x y h
      have h0 : ∀ i, OMA.S_oeis_a271863.arrangement 0 i = i + 1 := by
        intro i
        first
          | rfl
          | simp [OMA.S_oeis_a271863.arrangement]
      rw [h0 x, h0 y] at h
      omega
    | succ n ih =>
      intro x y h
      rw [step n x, step n y] at h
      generalize OMA.S_oeis_a271863.arrangement n (OMA.S_oeis_a271863.reversalIndex n) = L at h
      by_cases hx : n < x ∧ x ≤ n + L
      · by_cases hy : n < y ∧ y ≤ n + L
        · rw [if_pos hx, if_pos hy] at h
          have e := ih h
          obtain ⟨hx1, hx2⟩ := hx
          obtain ⟨hy1, hy2⟩ := hy
          omega
        · rw [if_pos hx, if_neg hy] at h
          have e := ih h
          obtain ⟨hx1, hx2⟩ := hx
          exfalso
          apply hy
          constructor <;> omega
      · by_cases hy : n < y ∧ y ≤ n + L
        · rw [if_neg hx, if_pos hy] at h
          have e := ih h
          obtain ⟨hy1, hy2⟩ := hy
          exfalso
          apply hx
          constructor <;> omega
        · rw [if_neg hx, if_neg hy] at h
          exact ih h
  have frozen : ∀ i k, OMA.S_oeis_a271863.arrangement (i + k) i =
      OMA.S_oeis_a271863.arrangement i i := by
    intro i k
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := step (i + k) i
      split_ifs at e with hc
      · exfalso
        have := hc.1
        omega
      · rw [← ih]
        exact e
  intro x y h
  have hx : OMA.S_oeis_a271863.a x = OMA.S_oeis_a271863.arrangement x x := rfl
  have hy : OMA.S_oeis_a271863.a y = OMA.S_oeis_a271863.arrangement y y := rfl
  rw [hx, hy] at h
  rcases le_total x y with hxy | hxy
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [← frozen x k] at h
    have := inj (x + k) h
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [← frozen y k] at h
    have := inj (y + k) h
    omega
