import OMAStatements.S_oeis_a091677

open OMA.S_oeis_a091677

namespace OMA.X_oeis_a091677

lemma meeting : (step^[14]) 268532863 = (step^[17]) 269237759 := by
  decide

lemma joinsRepresentative : (step^[14]) 268532863 = (step^[45]) 26 := by
  decide

lemma prefixPalindromeFree (i : Fin 14) :
    reverseBaseFour ((step^[i.val]) 268532863) ≠ (step^[i.val]) 268532863 := by
  have h : ∀ j : Fin 14,
      reverseBaseFour ((step^[j.val]) 268532863) ≠ (step^[j.val]) 268532863 := by
    decide
  exact h i

end OMA.X_oeis_a091677

open OMA.X_oeis_a091677

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091677.main) := by
  intro h
  have hLeast := h (26, 269237759) (by decide)
  have hFree : ∀ i : ℕ, reverseBaseFour ((step^[i]) 269237759) ≠ (step^[i]) 269237759 :=
    hLeast.1.2.1
  have hw : 268532863 ∈ Candidates 26 := by
    refine ⟨by decide, ?_, 14, 45, joinsRepresentative⟩
    intro i
    by_cases hi : i < 14
    · exact prefixPalindromeFree ⟨i, hi⟩
    · have heq : (step^[i]) 268532863 = (step^[i - 14 + 17]) 269237759 := by
        calc
          (step^[i]) 268532863 = (step^[i - 14]) ((step^[14]) 268532863) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_not_gt hi)]
          _ = (step^[i - 14 + 17]) 269237759 := by
            rw [Function.iterate_add_apply, meeting]
      simpa only [heq] using hFree (i - 14 + 17)
  have hle : 269237759 ≤ 268532863 := hLeast.2 hw
  omega
