import OMAReductions.R_oeis_a341669_R1
import Mathlib

-- Credit: @jeonbik

theorem OMA.solution : OMA.R_oeis_a341669_R1.H1 := by
  intro q hq
  by_cases h : q ∣ 3279
  · refine ⟨2, ?_⟩
    show ¬ q ∣ 195310
    intro hd
    have hg : q ∣ Nat.gcd 3279 195310 := Nat.dvd_gcd h hd
    have hg1 : Nat.gcd 3279 195310 = 1 := by decide
    rw [hg1] at hg
    exact hq.not_dvd_one hg
  · exact ⟨1, by show ¬ q ∣ 3279; exact h⟩
