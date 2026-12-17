import OMAStatements.S_mo_127256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_127256.main := by
  intro V _ _ σ _ _ s A c K Kc
  have h1 : ∀ x t, (x, t) ∈ Kc ↔ ∀ i, s i (x - c) ≤ t - A c := by
    intro x t
    constructor
    · rintro ⟨⟨p1, p2⟩, hp, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      intro i
      simpa using hp i
    · intro h
      refine ⟨(x - c, t - A c), ?_, ?_⟩
      · exact h
      · simp
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(-s i, 1), ⟨rfl, ?_⟩, ?_⟩
    · intro x t
      simp only [LinearMap.neg_apply]
      ring
    · rintro ⟨n1, n2⟩ ⟨h2, h⟩
      simp only at h2 h
      subst h2
      have : n1 = -s i := by
        ext x
        have := h x 0
        simp only [LinearMap.neg_apply]
        linarith
      rw [this]
  · intro i
    refine ⟨rfl, ?_⟩
    intro x t
    simp only [LinearMap.neg_apply]
    constructor <;> intro h <;> linarith
  · intro x
    obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => s i (x - c)) Finset.univ_nonempty
    refine ⟨s i0 (x - c), ⟨⟨i0, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact hi0 j (Finset.mem_univ _)
    · intro t
      rw [h1]
      constructor
      · intro h
        have := h i0
        linarith
      · intro h i
        have := hi0 i (Finset.mem_univ _)
        linarith
