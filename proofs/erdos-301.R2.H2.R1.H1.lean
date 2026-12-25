import OMAReductions.R_erdos_301_R2_H2_R1
import Mathlib

-- Credit: @pankajarm
-- Source https://www.erdosproblems.com/301, formalization by @hermitokatt.
-- R2 and the lower estimate step by @dogaozden and @green1052.
-- The finite estimate below reuses @cclyles's upper-half interval proof,
-- https://github.com/lefttosolve2/open-math-agents/pull/25454
-- in the version on main from @A9banian,
-- https://github.com/lefttosolve2/open-math-agents/pull/272016.
-- We pass from that estimate for each N to the uniform integer lower bound.

open Finset OMA.S_erdos_301

private theorem half_bound (N : ℕ) : N ≤ 2 * f N := by
  have hsub : Ioc (N / 2) N ⊆ Icc 1 N := by
    intro x hx
    rw [mem_Ioc] at hx
    rw [mem_Icc]
    omega
  have hno : NoUnitFractionSolution (Ioc (N / 2) N) := by
    intro a ha B hB haB heq
    rw [mem_Ioc] at ha
    have hapos : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
    have hNpos : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 : (1 : ℚ) / a < 2 / N := by
      rw [div_lt_div_iff₀ hapos hNpos]
      have h2 : 1 * N < 2 * a := by omega
      exact_mod_cast h2
    rcases Nat.lt_or_ge B.card 2 with hc | hc
    · have hc' : B.card = 0 ∨ B.card = 1 := by omega
      rcases hc' with h0 | h1c
      · rw [card_eq_zero] at h0
        subst h0
        rw [sum_empty] at heq
        have hp : (0 : ℚ) < 1 / a := by positivity
        linarith
      · obtain ⟨b, rfl⟩ := card_eq_one.mp h1c
        rw [sum_singleton] at heq
        have hq : (a : ℚ) = b := by
          have h := congrArg (fun x : ℚ => 1 / x) heq
          simpa using h
        have hab : a = b := by exact_mod_cast hq
        exact haB (by rw [hab]; exact mem_singleton_self b)
    · have hterm : ∀ b ∈ B, (1 : ℚ) / N ≤ 1 / (b : ℚ) := by
        intro b hb
        have hb' := hB hb
        rw [mem_Ioc] at hb'
        have hbpos : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
        apply one_div_le_one_div_of_le hbpos
        exact_mod_cast hb'.2
      have hsum : (2 : ℚ) / N ≤ ∑ b ∈ B, 1 / (b : ℚ) := by
        calc (2 : ℚ) / N = 2 * (1 / N) := by ring
          _ ≤ (B.card : ℚ) * (1 / N) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast hc
          _ = ∑ b ∈ B, (1 : ℚ) / N := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ b ∈ B, 1 / (b : ℚ) := sum_le_sum hterm
      rw [heq] at h1
      linarith
  have hmem : Ioc (N / 2) N ∈ (Icc 1 N).powerset.filter NoUnitFractionSolution :=
    mem_filter.mpr ⟨mem_powerset.mpr hsub, hno⟩
  have hle : (Ioc (N / 2) N).card ≤ f N := le_sup (f := card) hmem
  rw [Nat.card_Ioc] at hle
  omega

theorem OMA.solution : OMA.R_erdos_301_R2_H2_R1.H1 := by
  intro m _
  refine ⟨1, fun N hN => ⟨hN, ?_⟩⟩
  calc
    m * N ≤ m * (2 * f N) := Nat.mul_le_mul_left m (half_bound N)
    _ = 2 * m * f N := by ring
    _ ≤ 2 * m * f N + N := Nat.le_add_right _ _
