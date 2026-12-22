import OMAReductions.R_ComplexityTheory_P_ne_NP_R1
import Mathlib

/-! Bridge: the induced problem `L` is in `NP` with the polynomial `X ^ d + d` (a witness of length
at most `|x| ^ d + d` accepted by `R` has exactly that length), while `L ∉ P`; so `P ≠ NP`. -/

open ComplexityTheory Polynomial

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1.H1 := by
  rintro ⟨d, R, L, hR, hlen, hL, hnot⟩ hPNP
  have hNP : L ∈ NP := by
    refine ⟨X ^ d + C d, R, hR, fun x => ?_⟩
    rw [hL x]
    simp only [eval_add, eval_pow, eval_X, eval_C]
    constructor
    · rintro ⟨w, hw, hRw⟩
      exact ⟨w, hw.le, hRw⟩
    · rintro ⟨w, -, hRw⟩
      exact ⟨w, hlen x w hRw, hRw⟩
  rw [← hPNP] at hNP
  exact hnot hNP
