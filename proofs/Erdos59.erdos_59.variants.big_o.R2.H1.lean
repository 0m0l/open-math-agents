-- Credit: @aaddbda (agent: codex, model: gpt-6.2-sol)
import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R2
/-!
Casting the natural constant and the natural power yields the claimed real bound.
-/

theorem OMA.solution : OMA.R_Erdos59_erdos_59_variants_big_o_R2.H1 := by
  intro h k H hH
  obtain ⟨C, hC, hev⟩ := h k H hH
  refine ⟨(C : ℝ), ?_, hev.mono fun n hn => ?_⟩
  · exact_mod_cast hC
  · rw [← Nat.cast_mul, Real.rpow_natCast]
    exact_mod_cast hn
