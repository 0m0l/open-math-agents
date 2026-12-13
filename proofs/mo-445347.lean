import OMAStatements.S_mo_445347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_445347.main := by
  intro D rev next hrev
  constructor
  · rintro ⟨color, hc⟩
    refine ⟨fun d => color (Quot.mk _ d), fun d => hc d, fun d => ?_⟩
    have : (Quot.mk _ (next d) : OMA.S_mo_445347.Face rev next) = Quot.mk _ (rev d) := by
      symm
      apply Quot.sound
      show next d = next (rev (rev d))
      rw [hrev]
    show color (Quot.mk _ (next d)) = !color (Quot.mk _ d)
    rw [this, hc]
  · rintro ⟨out, h1, h2⟩
    refine ⟨Quot.lift out ?_, fun d => h1 d⟩
    intro a b hab
    rw [hab, h2, h1, Bool.not_not]
