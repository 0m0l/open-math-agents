import OMAStatements.S_mo_396842

open OMA.S_mo_396842

private def doubleFold {M : Type} {B : Set M} : Double M B → M :=
  Quot.lift (Sum.elim id id) (by
    intro a b h
    cases a <;> cases b <;> simp [DoubleRel] at h ⊢
    · exact h
    · exact h.1
    · exact h.1
    · exact h)

private lemma continuous_doubleFold {M : Type} [TopologicalSpace M] {B : Set M} :
    Continuous (@doubleFold M B) := by
  apply continuous_quot_lift
  exact Continuous.sumElim continuous_id continuous_id

theorem OMA.solution : type_of% @OMA.S_mo_396842.main := by
  intro M _ B F _ _ E _ _ _ _ _ _
  let f : C(Double M B, M) := ⟨doubleFold, continuous_doubleFold⟩
  refine ⟨Bundle.Pullback f E,
    fun p => inferInstanceAs (NormedAddCommGroup (E (f p))),
    fun p => inferInstanceAs (InnerProductSpace ℂ (E (f p))),
    inferInstance,
    fun p => inferInstanceAs (TopologicalSpace (E (f p))),
    FiberBundle.pullback f,
    VectorBundle.pullback ℂ f,
    fun x => ⟨LinearIsometryEquiv.refl ℂ (E x)⟩⟩
