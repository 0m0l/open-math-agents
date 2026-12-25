import OMAStatements.S_mo_334686
import Mathlib.LinearAlgebra.Isomorphisms

open OMA.S_mo_334686

theorem OMA.solution : type_of% @OMA.S_mo_334686.main := by
  constructor
  · intro E₁₀ H₁ E₀₁ E₂₀ _ _ _ _ f g d₂ hf hfg hgd
    refine ⟨LinearMap.ker_eq_bot_of_injective hf, ?_, ?_⟩
    · rw [hfg, ← hgd]
      exact ⟨g.quotKerEquivRange⟩
    · rw [← hgd, LinearMap.range_eq_bot]
      constructor
      · intro h
        apply LinearMap.ker_eq_top.mp
        rw [← hfg]
        exact LinearMap.range_eq_top.mpr h.2
      · intro h
        refine ⟨hf, LinearMap.range_eq_top.mp ?_⟩
        rw [hfg]
        exact LinearMap.ker_eq_top.mpr h
  · refine ⟨ℤ, ℤ × ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
      (LinearMap.inl ℤ ℤ ℤ), (LinearMap.snd ℤ ℤ ℤ), 0, ?_, ?_, ?_, ?_⟩
    · intro x y h
      exact congrArg Prod.fst h
    · ext p
      constructor
      · rintro ⟨x, rfl⟩
        rfl
      · intro hp
        have hz : p.2 = 0 := hp
        exact ⟨p.1, Prod.ext rfl hz.symm⟩
    · rw [LinearMap.ker_zero]
      exact LinearMap.range_eq_top.mpr fun x => ⟨(0, x), rfl⟩
    · intro h
      obtain ⟨x, hx⟩ := h.2 (0, 1)
      have hz : (0 : ℤ) = 1 := congrArg Prod.snd hx
      exact zero_ne_one hz
