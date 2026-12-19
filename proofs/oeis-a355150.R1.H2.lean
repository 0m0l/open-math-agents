import OMAReductions.R_oeis_a355150_R1

namespace P24a355150
open OMA.S_oeis_a355150

def Good (l : List ℕ) : Prop :=
  ∀ i, 1 ≤ i → i < l.length → l.getD i 0 = 1 ∨ l.getD i 0 = 2

lemma good_app (l t : List ℕ) (hl : Good l) (ht : ∀ x ∈ t, x = 1 ∨ x = 2) (_h0 : 1 ≤ l.length) :
    Good (l ++ t) := by
  intro i hi hlt
  rcases Nat.lt_or_ge i l.length with h | h
  · rw [List.getD_append _ _ _ _ h]; exact hl i hi h
  · rw [List.getD_append_right _ _ _ _ h]
    simp only [List.length_append] at hlt
    apply ht
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _

lemma step_good (l : List ℕ) (hl : Good l) (h0 : 1 ≤ l.length) : Good (fseqStep l) := by
  unfold fseqStep
  dsimp only
  split
  · exact good_app _ _ hl (by simp) h0
  · exact good_app _ _ hl (by simp) h0

lemma len_step (l : List ℕ) : l.length + 2 ≤ (fseqStep l).length := by
  unfold fseqStep
  dsimp only
  split <;> simp

lemma inv (k : ℕ) : Good (fseqList k) ∧ k + 6 ≤ (fseqList k).length := by
  induction k with
  | zero =>
    refine ⟨?_, by simp [fseqList]⟩
    intro i hi hlt
    simp only [fseqList, List.length_cons, List.length_nil] at hlt
    interval_cases i <;> simp [fseqList]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · simp only [fseqList]; exact step_good _ ih.1 (by omega)
    · simp only [fseqList]; have := len_step (fseqList k); omega

end P24a355150

theorem OMA.solution : OMA.R_oeis_a355150_R1.H2 := by
  intro n hn
  have h := P24a355150.inv n
  exact h.1 n hn (by omega)
