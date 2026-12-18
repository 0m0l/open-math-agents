import OMAStatements.S_mo_475212
import Mathlib

/-!
A finitely generated ideal contained in the nilradical is nilpotent, so the nilradical I
satisfies I ^ N = 0 for some N. Then I ^ N • ⊤ = ⊥, so congruence modulo I ^ N is equality:
this gives Hausdorffness at once, and a Cauchy sequence is constant from N on, so it
converges to its N-th term.
-/

theorem OMA.solution : type_of% @OMA.S_mo_475212.main := by
  intro R _ hfg
  obtain ⟨N, hN⟩ := hfg.isNilpotent_iff_le_nilradical.mpr le_rfl
  have hN' : nilradical R ^ N = ⊥ := hN
  have hbot : (nilradical R ^ N • ⊤ : Submodule R R) = ⊥ := by
    rw [hN', Submodule.bot_smul]
  have hH : IsHausdorff (nilradical R) R := by
    refine ⟨fun x hx => ?_⟩
    have h := hx N
    rw [hbot, SModEq.bot] at h
    exact h
  have hP : IsPrecomplete (nilradical R) R := by
    refine ⟨fun f hf => ⟨f N, fun n => ?_⟩⟩
    rcases le_total n N with h | h
    · exact hf h
    · have e := hf h
      rw [hbot, SModEq.bot] at e
      rw [e]
  exact ⟨⟨N, hN'⟩, IsAdicComplete.mk⟩
