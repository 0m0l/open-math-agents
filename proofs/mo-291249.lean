import OMAStatements.S_mo_291249
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_291249.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ s t q z l m
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.mk.injEq]
      refine ⟨by grind, by grind, by grind⟩
    · intro h
      grind
    · intro h
      simp only [Prod.mk.injEq]
      refine ⟨trivial, by grind⟩
  · intro K _ s t x y hst
    constructor
    · intro h
      rcases hst with hs | ht
      · refine ⟨x * s⁻¹, ⟨by grind, by grind⟩, ?_⟩
        rintro r ⟨h1, _⟩
        grind
      · refine ⟨y * t⁻¹, ⟨by grind, by grind⟩, ?_⟩
        rintro r ⟨_, h2⟩
        grind
    · rintro ⟨q, ⟨h1, h2⟩, _⟩
      grind
  · rintro ⟨n, k, e, f, hn, he, hf, h1, h2⟩
    simp only [OMA.S_mo_291249.deg] at h1 h2
    by_cases hk : 0 < k
    · nlinarith [mul_nonneg hk.le he]
    · push Not at hk
      nlinarith [mul_nonpos_iff.mpr (Or.inr ⟨hk, hf⟩)]
  · intro a b
    refine ⟨a - b, b, by simp, ?_⟩
    intro i j h
    simp only [Prod.mk.injEq] at h ⊢
    omega
