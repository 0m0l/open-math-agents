import OMAReductions.R_oeis_a336744_R2_H2_R1
import Mathlib

-- Credit: @pankajarm. Extract a nonnegative integral root by choosing the sign modulo ten.
theorem OMA.solution : OMA.R_oeis_a336744_R2_H2_R1.H3 := by
  intro h d t he
  have ht : d < 2*h+8 := by nlinarith
  have hm : d^2 % 10 = (2*h+3)^2 % 10 := by
    have he' : d^2 + 10 * (10*t^2+2) = (2*h+3)^2 + 10 * (2*h) := by
      nlinarith
    omega
  have table : ∀ i j : Fin 10, i.val ^ 2 % 10 = j.val ^ 2 % 10 →
      i.val = j.val ∨ i.val + j.val = 10 := by decide
  have hr := table ⟨d%10, Nat.mod_lt _ (by decide)⟩
    ⟨(2*h+3)%10, Nat.mod_lt _ (by decide)⟩ (by dsimp only; rw [← Nat.pow_mod, ← Nat.pow_mod]; exact hm)
  dsimp only at hr
  rcases hr with hp|hp
  · let r := (2*h+3-d)/10
    have hrd : 10*r+d = 2*h+3 := by dsimp [r]; omega
    refine ⟨r, ?_⟩
    zify at he ⊢
    nlinarith [congrArg (· ^ 2) (show (10*r : ℤ) - (2*h+3) = -d by omega)]
  · let r := (2*h+3+d)/10
    have hrd : 10*r = 2*h+3+d := by dsimp [r]; omega
    refine ⟨r, ?_⟩
    zify at he ⊢
    nlinarith [congrArg (· ^ 2) (show (10*r : ℤ) - (2*h+3) = d by omega)]
