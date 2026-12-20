import OMAStatements.S_mo_88475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_88475.main := by
  intro x hx hx0 T hT
  set f : ℝ → ℝ := fun t => ‖x t‖ with hfdef
  have hf : Continuous f := continuous_norm.comp hx
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hT) hf.continuousOn
  refine ⟨f t0, ⟨t0, ht0, rfl⟩, fun r => ⟨fun h => h t0 ht0, fun h t ht => (hmax ht).trans h⟩, fun R hR => ⟨fun hRM => ?_, ?_⟩⟩
  · set S := Set.Icc 0 T ∩ {t | R ≤ f t}
    have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hf)
    have hSne : S.Nonempty := ⟨t0, ht0, hRM⟩
    have hSb : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    have hτ := hSc.csInf_mem hSne hSb
    set τ := sInf S
    have hbelow : ∀ s : ℝ, 0 ≤ s → s < τ → f s < R := by
      intro s hs0 hsτ
      by_contra hc
      push Not at hc
      have : τ ≤ s := csInf_le hSb ⟨⟨hs0, hsτ.le.trans hτ.1.2⟩, hc⟩
      linarith
    refine ⟨τ, hτ.1, ?_, hbelow⟩
    have hf0 : f 0 = 0 := by simp [hfdef, hx0]
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hτ.1.1 hf.continuousOn ⟨by rw [hf0]; exact hR.le, hτ.2⟩
    rcases hs.2.lt_or_eq with h | h
    · exact absurd hfs (hbelow s hs.1 h).ne
    · rw [← h]; exact hfs
  · rintro ⟨τ, hτ, hR', -⟩
    rw [← hR']
    exact hmax hτ
