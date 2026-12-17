import OMAStatements.S_arxiv_2111_05698
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698.main := by
  intro k t u v
  constructor
  · rintro ⟨σ, hσ⟩ i j
    rw [← hσ i, ← hσ j]
    exact σ.injective.eq_iff.symm
  · intro h
    classical
    let f : {x // x ∈ Set.range u} → {x // x ∈ Set.range v} :=
      fun x => ⟨v (Classical.choose x.2), ⟨_, rfl⟩⟩
    have hf : ∀ i, f ⟨u i, ⟨i, rfl⟩⟩ = ⟨v i, ⟨i, rfl⟩⟩ := by
      intro i
      apply Subtype.ext
      exact (h _ _).1 (Classical.choose_spec (⟨i, rfl⟩ : u i ∈ Set.range u))
    have hbij : Function.Bijective f := by
      constructor
      · rintro ⟨x, i, rfl⟩ ⟨y, j, rfl⟩ hxy
        rw [hf, hf] at hxy
        apply Subtype.ext
        exact (h i j).2 (congrArg Subtype.val hxy)
      · rintro ⟨y, j, rfl⟩
        exact ⟨⟨u j, j, rfl⟩, hf j⟩
    let e := Equiv.ofBijective f hbij
    refine ⟨e.extendSubtype, fun i => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem e _ ⟨i, rfl⟩]
    exact congrArg Subtype.val (hf i)
