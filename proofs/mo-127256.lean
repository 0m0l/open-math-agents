import OMAStatements.S_mo_127256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_127256.main := by
  intro V _ _ σ _ _ s A c K Kc
  have h1 : ∀ x t, (x, t) ∈ Kc ↔ ∀ i, s i (x - c) ≤ t - A c := by
    intro x t
    constructor
    · rintro ⟨⟨y, u⟩, hK, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      intro i
      simpa using hK i
    · intro h
      exact ⟨(x - c, t - A c), h, by simp⟩
  refine ⟨h1, fun i => ⟨(-s i, 1), ⟨rfl, fun x t => by simp; ring⟩, ?_⟩,
    fun i => ⟨rfl, fun x t => ?_⟩, fun x => ?_⟩
  · rintro ⟨f, r⟩ ⟨hr, hf⟩
    simp only at hr hf
    subst hr
    refine Prod.ext (LinearMap.ext fun x => ?_) rfl
    have := hf x 0
    simp at this
    simpa using this
  · simp only [LinearMap.neg_apply, one_mul]
    constructor <;> intro h <;> linarith
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => s i (x - c))
      Finset.univ_nonempty
    refine ⟨s i0 (x - c), ⟨⟨i0, rfl⟩, ?_⟩, fun t => ?_⟩
    · rintro _ ⟨j, rfl⟩; exact hi0 j (Finset.mem_univ j)
    · rw [h1]
      constructor
      · intro h; have := h i0; linarith
      · intro h i; have := hi0 i (Finset.mem_univ i); linarith
