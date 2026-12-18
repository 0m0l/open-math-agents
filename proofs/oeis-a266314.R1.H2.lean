import OMAReductions.R_oeis_a266314_R1
import Mathlib

-- Step oeis-a266314.R1.H2: Two quintic identities found by my own search: 320 - 64j with X = 2j^2+2j+5, and 1944t + 12636 with X = t^2-3; nonvanishing by decide in ZMod 9, 5, 4; four exceptional t get explicit witnesses.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_oeis_a266314_R1.H2 := by
  show ∀ m : ℤ, (64 ∣ m ∨ ∃ t : ℤ, m = 1944*t + 12636) → ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x^5 = y^2 + z^2
  have key : ∀ m X Y Z : ℤ, 0 < X → Y ≠ 0 → Z ≠ 0 → m + X^5 = Y^2 + Z^2 →
      ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x^5 = y^2 + z^2 := by
    intro m X Y Z hX hY hZ h
    exact ⟨X, |Y|, |Z|, hX, abs_pos.mpr hY, abs_pos.mpr hZ, by rw [sq_abs, sq_abs]; exact h⟩
  have nzA : ∀ j : ℤ, 4*j^5 + 16*j^4 + 36*j^3 + 72*j^2 + 51*j + 58 ≠ 0 := by
    intro j h
    have d : ∀ y : ZMod 9, 4*y^5 + 16*y^4 + 36*y^3 + 72*y^2 + 51*y + 58 ≠ 0 := by decide
    have h2 := congrArg (Int.cast : ℤ → ZMod 9) h
    push_cast at h2
    exact d _ h2
  have nzB : ∀ j : ℤ, 4*j^5 + 4*j^4 + 20*j^3 + 4*j^2 + 15*j + 9 ≠ 0 := by
    intro j h
    have d : ∀ y : ZMod 5, 4*y^5 + 4*y^4 + 20*y^3 + 4*y^2 + 15*y + 9 ≠ 0 := by decide
    have h2 := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at h2
    exact d _ h2
  have nzC : ∀ t : ℤ, t^4 + 3*t^3 - 3*t^2 + 9*t + 36 ≠ 0 := by
    intro t h
    have d : ∀ y : ZMod 5, y^4 + 3*y^3 - 3*y^2 + 9*y + 36 ≠ 0 := by decide
    have h2 := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at h2
    exact d _ h2
  have nzD : ∀ t : ℤ, 3*t^4 - 6*t^3 - 18*t^2 + 72*t + 27 ≠ 0 := by
    intro t h
    have d : ∀ y : ZMod 4, 3*y^4 - 6*y^3 - 18*y^2 + 72*y + 27 ≠ 0 := by decide
    have h2 := congrArg (Int.cast : ℤ → ZMod 4) h
    push_cast at h2
    exact d _ h2
  intro m hm
  rcases hm with ⟨k, hk⟩ | ⟨t, ht⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, k = 5 - j := ⟨5 - k, by ring⟩
    subst hj
    subst hk
    have hX : 0 < 2*j^2 + 2*j + 5 := by nlinarith [sq_nonneg (2*j + 1)]
    exact key _ (2*j^2 + 2*j + 5) (4*j^5 + 16*j^4 + 36*j^3 + 72*j^2 + 51*j + 58) (4*j^5 + 4*j^4 + 20*j^3 + 4*j^2 + 15*j + 9) hX (nzA j) (nzB j) (by ring)
  · subst ht
    by_cases e1 : t = -1
    · subst e1
      exact ⟨1, 17, 102, by norm_num⟩
    by_cases e2 : t = 0
    · subst e2
      exact ⟨1, 66, 91, by norm_num⟩
    by_cases e3 : t = 1
    · subst e3
      exact ⟨2, 34, 116, by norm_num⟩
    by_cases e4 : t = 3
    · subst e4
      exact ⟨2, 2, 136, by norm_num⟩
    have hX : 0 < t^2 - 3 := by
      rcases (by omega : t ≤ -2 ∨ 2 ≤ t) with h | h
      · nlinarith [sq_nonneg (t + 2)]
      · nlinarith [sq_nonneg (t - 2)]
    have hY : t^5 - 12*t^3 + 18*t^2 + 9*t - 108 ≠ 0 := by
      intro h
      have h' : (t - 3) * (t^4 + 3*t^3 - 3*t^2 + 9*t + 36) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact e4 (by omega)
      · exact nzC t h''
    exact key _ (t^2 - 3) (t^5 - 12*t^3 + 18*t^2 + 9*t - 108) (3*t^4 - 6*t^3 - 18*t^2 + 72*t + 27) hX hY (nzD t) (by ring)
