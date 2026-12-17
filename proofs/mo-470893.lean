import OMAStatements.S_mo_470893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_470893.main := by
  intro G A _ _ α f
  constructor
  · intro hf
    have h1 : f 1 = 0 := by
      have := hf 1 1
      rw [one_mul, map_one] at this
      simpa using this
    let s : G →* (Multiplicative A ⋊[α] G) :=
      { toFun := fun g => ⟨Multiplicative.ofAdd (f g), g⟩
        map_one' := by
          apply SemidirectProduct.ext
          · simp [h1]
          · simp
        map_mul' := fun g h => by
          apply SemidirectProduct.ext
          · simp only [SemidirectProduct.mul_left]
            rw [hf g h, ofAdd_add, ofAdd_toAdd]
          · simp }
    refine ⟨s, ⟨?_, fun g => rfl⟩, ?_⟩
    · ext g
      simp [s]
    · rintro t ⟨ht1, ht2⟩
      ext g : 1
      apply SemidirectProduct.ext
      · show (t g).left = Multiplicative.ofAdd (f g)
        rw [← ht2 g, ofAdd_toAdd]
      · show (t g).right = g
        have := DFunLike.congr_fun ht1 g
        simpa using this
  · rintro ⟨s, ⟨hs1, hs2⟩, _⟩ g h
    have hr : ∀ g, (s g).right = g := fun g => by
      have := DFunLike.congr_fun hs1 g
      simpa using this
    rw [← hs2, ← hs2, ← hs2, map_mul, SemidirectProduct.mul_left, hr, toAdd_mul, ofAdd_toAdd]
