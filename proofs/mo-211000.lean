import OMAStatements.S_mo_211000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  constructor
  · intro h χ
    ext g
    have hg : g ∈ commutator G := by rw [h]; trivial
    have := Abelianization.commutator_subset_ker χ hg
    simpa using this
  · intro h
    rw [eq_top_iff]
    intro g _
    by_contra hg
    have hne : Abelianization.of g ≠ 1 := by
      intro h1
      apply hg
      rw [← Abelianization.ker_of]
      exact h1
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization G) ℂ hne
    apply hφ
    have := h (φ.comp Abelianization.of)
    exact congrArg (fun f => f g) this
