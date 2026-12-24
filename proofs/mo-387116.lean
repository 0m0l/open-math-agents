import OMAStatements.S_mo_387116

theorem OMA.solution : type_of% @OMA.S_mo_387116.main := by
  intro R _ _ n f g
  constructor
  · rintro ⟨H, h0, h1⟩
    funext i
    have hu : IsUnit (H i : Polynomial R) := (H i).isUnit
    rw [Polynomial.isUnit_iff] at hu
    rcases hu with ⟨r, _, hr⟩
    have hf : (f i : R) = r := by
      rw [← h0 i, ← hr, Polynomial.eval_C]
    have hg : (g i : R) = r := by
      rw [← h1 i, ← hr, Polynomial.eval_C]
    exact Units.ext (hf.trans hg.symm)
  · rintro rfl
    refine ⟨fun i => Units.map (Polynomial.C : R →+* Polynomial R).toMonoidHom (f i), ?_, ?_⟩
    · intro i
      simp
    · intro i
      simp
