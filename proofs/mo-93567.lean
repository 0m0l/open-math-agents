import OMAStatements.S_mo_93567

/-!
Every arrow in a natural-number diagram is a finite composite of successor
arrows. Pasting identifies the equifibered condition in the van Kampen
definition with pullback squares on those successor arrows.
-/

open CategoryTheory CategoryTheory.Limits

private theorem equifiberedOfSuccessors {C : Type*} [Category C] {A B : ℕ ⥤ C}
    (α : B ⟶ A)
    (hs : ∀ n : ℕ, IsPullback (B.map (homOfLE (Nat.le_succ n))) (α.app n)
      (α.app (n + 1)) (A.map (homOfLE (Nat.le_succ n)))) :
    NatTrans.Equifibered α := by
  intro i j f
  have all : ∀ k (hik : i ≤ k), IsPullback (B.map (homOfLE hik)) (α.app i)
      (α.app k) (A.map (homOfLE hik)) := by
    apply Nat.le_induction
    · simp only [homOfLE_refl]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    · intro k hik ih
      simpa only [← Functor.map_comp, homOfLE_comp] using ih.paste_horiz (hs k)
  have hf : (homOfLE f.le : i ⟶ j) = f := Subsingleton.elim _ _
  rw [← hf]
  exact all j f.le

theorem OMA.solution : type_of% @OMA.S_mo_93567.main := by
  intro C _ _ A a _ _
  constructor
  · intro hv B b α f hf hs
    exact hv b α f hf (equifiberedOfSuccessors α hs)
  · intro hs B b α f hf hα
    exact hs B b α f hf (fun n => hα (homOfLE (Nat.le_succ n)))
