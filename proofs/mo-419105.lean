import OMAStatements.S_mo_419105
import Mathlib

open OMA.S_mo_419105 in
theorem OMA.holds_congr {V A B : Type} (P : A → Prop) (Q : B → Prop) (s : V → A) (t : V → B)
    (h : ∀ v, P (s v) ↔ Q (t v)) (f : Matrix V) : f.holds P s ↔ f.holds Q t := by
  induction f with
  | atom v => exact h v
  | top => exact Iff.rfl
  | neg f ih => simp only [Matrix.holds]; exact not_congr ih
  | conj f g ihf ihg => simp only [Matrix.holds]; exact and_congr ihf ihg

open OMA.S_mo_419105 in
theorem OMA.solution : type_of% @OMA.S_mo_419105.main := by
  refine ⟨.allEx (.neg (.conj (.neg (.conj (.atom true) (.neg (.atom false))))
      (.neg (.conj (.neg (.atom true)) (.atom false))))), ?_, ?_⟩
  · intro A B _ _ P Q i hP h
    simp only [Sentence.holds, Matrix.holds, if_true, Bool.false_eq_true, if_false] at h ⊢
    intro x
    obtain ⟨a0⟩ := ‹Nonempty A›
    obtain ⟨y, hy⟩ := h a0
    rw [hP, hP] at hy
    by_cases h1 : Q (i a0) <;> by_cases h2 : Q (i y) <;> by_cases hx : Q x <;>
      first | exact ⟨i a0, by tauto⟩ | exact ⟨i y, by tauto⟩
  · rintro ⟨ψ, hex, hψ⟩
    have h1 := hψ Unit (fun _ => True)
    have h2 := hψ Unit (fun _ => False)
    have h3 := hψ Bool (fun b => b = true)
    have n1 : ¬ (Sentence.allEx (.neg (.conj (.neg (.conj (.atom true) (.neg (.atom false))))
      (.neg (.conj (.neg (.atom true)) (.atom false)))))).holds (fun _ : Unit => True) := by
      simp [Sentence.holds, Matrix.holds]
    have n2 : ¬ (Sentence.allEx (.neg (.conj (.neg (.conj (.atom true) (.neg (.atom false))))
      (.neg (.conj (.neg (.atom true)) (.atom false)))))).holds (fun _ : Unit => False) := by
      simp [Sentence.holds, Matrix.holds]
    have p3 : (Sentence.allEx (.neg (.conj (.neg (.conj (.atom true) (.neg (.atom false))))
      (.neg (.conj (.neg (.atom true)) (.atom false)))))).holds (fun b : Bool => b = true) := by
      intro x
      cases x
      · exact ⟨true, by simp [Matrix.holds]⟩
      · exact ⟨false, by simp [Matrix.holds]⟩
    cases ψ with
    | closed g =>
      apply n1
      rw [h1]
      have h3' := h3.mp p3
      simp only [Sentence.holds] at h3' ⊢
      exact (OMA.holds_congr _ _ _ _ (fun v => v.elim) g).mp h3'
    | all g => exact hex.elim
    | allEx g => exact hex.elim
    | ex g =>
      obtain ⟨b, hb⟩ := h3.mp p3
      cases b
      · apply n2
        rw [h2]
        exact ⟨(), (OMA.holds_congr _ _ _ _ (fun _ => by simp) g).mp hb⟩
      · apply n1
        rw [h1]
        exact ⟨(), (OMA.holds_congr _ _ _ _ (fun _ => by simp) g).mp hb⟩
