import OMAStatements.S_mo_116786
/-!
Source: https://mathoverflow.net/questions/116786
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
For any complex topological vector group, including additive Fréchet spaces, contract a continuous map to the holomorphic zero map by scalar multiplication. This covers arbitrary source domains in complex normed spaces, without settling nonlinear mapping groups.
-/

theorem OMA.solution : type_of% @OMA.S_mo_116786.main := by
  intro X E _ _ _ _ _ _ g hg
  refine ⟨fun p => ((1 : ℂ) - p.1) • g p.2, by fun_prop, ?_, ?_⟩
  · intro x
    simp
  · intro x
    simp
