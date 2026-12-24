import OMAStatements.S_mo_448119
import Mathlib

namespace OMA_H_S
open OMA.S_mo_448119

lemma key {I J : Type} [DecidableEq I] [Nonempty I] (T : I → J → I → J → ℂ) :
    Central T ↔ OppositeAction T := by
  obtain ⟨i0⟩ := ‹Nonempty I›
  constructor
  · intro h
    refine ⟨fun j l => T i0 j i0 l, ?_, ?_⟩
    · intro i j k l
      have := h i0 i i0 j k l
      simp only [if_true] at this
      rw [this]
      by_cases hk : k = i
      · subst hk; simp
      · rw [if_neg hk, if_neg (Ne.symm hk)]
    · intro B hB
      funext j l
      have := hB i0 j i0 l
      simp only [if_true] at this
      exact this.symm
  · rintro ⟨B, hB, -⟩ a b i j k l
    rw [hB, hB]
    by_cases h1 : i = a <;> by_cases h2 : k = b
    · subst h1 h2
      simp [eq_comm]
    · subst h1
      rw [if_pos rfl, if_neg h2, if_neg (Ne.symm h2)]
    · subst h2
      rw [if_neg h1, if_pos rfl, if_neg h1]
    · rw [if_neg h1, if_neg h2]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_448119.main := by
  intro I J _ _ _ _ _ _ T
  exact ⟨OMA_H_S.key T, OMA_H_S.key (fun j i l k => T i j k l)⟩
