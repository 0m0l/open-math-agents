import OMAStatements.S_mo_47417
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_47417.main := by
  refine ⟨fun t z => (z.1 + t * z.2, z.2), fun _ z => z, ?_, contDiff_snd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_fst.comp contDiff_snd |>.add (contDiff_fst.mul (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd)
  · intro z; simp
  · intro t u z; ext <;> simp; ring
  · intro z; rfl
  · intro t u z; rfl
  · intro t x s; simp
  · exact ⟨fun _ => 0, contDiff_const, fun t x => by simp⟩
  · intro δ hδ
    refine ⟨δ / 2, by rw [abs_of_pos (by linarith)]; linarith, by positivity, ?_⟩
    rintro ⟨Ψ, h⟩
    have := congrArg Prod.fst (h 1 0)
    simp at this; linarith
