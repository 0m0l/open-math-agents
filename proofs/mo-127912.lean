import OMAStatements.S_mo_127912
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_127912.main := by
  refine ⟨?_, ?_⟩
  · intro τ a b hτim hτ N hN
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro z ⟨u, v, rfl⟩
      exact ⟨u, v * N, by push_cast; ring⟩
    · rintro z ⟨u, v, rfl⟩
      exact ⟨v, u, 0, by push_cast; ring⟩
    · intro k
      constructor
      · rintro ⟨u, v, h⟩
        have him := congrArg Complex.im h
        simp at him
        have hk : (k : ℝ) = (v : ℝ) * N := him.resolve_right hτim.ne'
        have hk' : k = v * (N : ℤ) := by exact_mod_cast hk
        exact ⟨v, by rw [hk']; ring⟩
      · rintro ⟨m, rfl⟩
        exact ⟨0, m, by push_cast; ring⟩
    · intro c
      constructor
      · intro h
        have := h 1 ⟨1, 0, by simp⟩
        simpa using this
      · rintro ⟨u, v, rfl⟩ z ⟨u', v', rfl⟩
        refine ⟨u * u' + v * v' * N^2 * a, u * v' + v * u' + v * v' * N * b, ?_⟩
        push_cast
        linear_combination ((v:ℂ) * v' * (N:ℂ)^2) * hτ
  · intro R _ ω a b p N hp hpN hω hno
    rintro ⟨I, ⟨e⟩⟩
    let f : R →+* ZMod p := (ZMod.castHom hpN (ZMod p)).comp (e.toRingHom.comp (Ideal.Quotient.mk I))
    apply hno (f ω)
    have := congrArg f hω
    simpa [map_add, map_mul, map_pow, map_intCast] using this
