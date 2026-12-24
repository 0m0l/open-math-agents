import OMAStatements.S_mo_72007
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_72007

theorem sol72007 : type_of% @OMA.S_mo_72007.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S ⟨U0, hU0⟩ _ f hf hfe
    refine ⟨f U0, ⟨?_, fun U hU => hfe U0 hU0 U hU⟩, ?_⟩
    · intro p hp
      obtain ⟨U, hU, hpU⟩ := Set.mem_sUnion.mp hp
      rw [hfe U0 hU0 U hU]
      exact hf U hU p hpU
    · rintro y ⟨_, hy⟩
      exact hy U0 hU0
  · intro s v
    rfl
  · intro i
    exact Or.inr (by simp [A])
  · intro i
    exact Or.inr (by simp [B, A])
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases x with _ | p
    · exact ⟨0, by simp [A]⟩
    · exact ⟨p + 1, by simp [A]⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases x with _ | p
    · exact ⟨0, by simp [B, A]⟩
    · fin_cases p
      · exact ⟨1, by simp [B, A, t]⟩
      · exact ⟨0, by simp [B, A, t]⟩
      · exact ⟨0, by simp [B, A, t]⟩
  · intro i
    exact le_rfl
  · refine ⟨fun _ _ _ => 1, ?_, ?_, ?_, ?_⟩
    · intro i j k _ _ p hp
      exact absurd (hp p (by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases p <;> simp_all)) (by simp [A])
    · intro i j k l hij hjk hkl
      exfalso
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
    · rintro ⟨b, hb, hz⟩
      have h0 : ∀ i j : Fin 3, i < j → b i j = 0 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij
        · exact hb 0 1 (by decide) 2 (by simp [A])
        · exact hb 0 2 (by decide) 1 (by simp [A])
        · exact hb 1 2 (by decide) 0 (by simp [A])
      have := hz 0 1 2 (by decide) (by decide)
      rw [h0 1 2 (by decide), h0 0 2 (by decide), h0 0 1 (by decide)] at this
      simp at this
    · intro i j k hij hjk
      exfalso
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

end OMA.S_mo_72007

theorem OMA.solution : type_of% @OMA.S_mo_72007.main := OMA.S_mo_72007.sol72007
