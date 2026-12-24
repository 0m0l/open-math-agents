import OMAStatements.S_mo_133172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133172.main := by
  intro d v hpos hrec
  by_contra hlt
  have hd : d < 2 := by nlinarith
  have key : ∀ n : ℕ, v (n+1) ≤ (v 1 / v 0 - n * (2 - d)) * v n := by
    intro n
    induction n with
    | zero =>
      have h0 := (hpos 0).ne'
      simp [h0]
    | succ n ih =>
      have ha := hpos n
      have hb := hpos (n+1)
      have hr := hrec n
      push_cast
      have e2 : v 1 / v 0 - ((n:ℝ) + 1) * (2 - d) = (v 1 / v 0 - (n:ℝ) * (2 - d)) - (2 - d) := by ring
      rw [e2]
      generalize v 1 / v 0 - (n:ℝ) * (2 - d) = c at ih ⊢
      have hc : v (n+1) * (2 - c) ≤ v n := by
        rcases le_total 2 c with h | h
        · nlinarith
        · nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.2 h),
            mul_nonneg ha.le (sq_nonneg (c - 1))]
      have e : v (n+1+1) = d * v (n+1) - v n := by
        have : v (n+1+1) = v (n+2) := rfl
        linarith
      rw [e]
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (v 1 / v 0 / (2 - d))
  rw [div_lt_iff₀ (by linarith)] at hn
  have h1 := key n
  have h2 := hpos n
  have h3 := hpos (n+1)
  nlinarith
