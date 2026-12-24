-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos826_erdos_826_R2

/-! Bridge from a positive natural constant `C` to the real constant statement. -/

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos826_erdos_826_R2.H1 := by
  rintro ⟨C, hC, hinf⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, hinf.mono ?_⟩
  intro n hn k hk
  exact_mod_cast hn k hk
