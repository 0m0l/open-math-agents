import OMAStatements.S_mo_405522
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405522.main := by
  have key : ∀ (R : Type) [CommRing R] [IsDomain R] (M : Type) [AddCommGroup M] [Module R M],
      (∃ r : R, r ≠ 0 ∧ ∃ m : M, m ≠ 0 ∧ r • m = 0) → ¬ Module.Projective R M := by
    intro R _ _ M _ _ ⟨r, hr, m, hm, h⟩ hP
    obtain ⟨s, hs⟩ := hP.out
    have h1 : r • s m = 0 := by rw [← map_smul, h, map_zero]
    have h2 : s m = 0 := by
      ext a
      have := DFunLike.congr_fun h1 a
      simpa [hr] using this
    apply hm
    have := hs m
    rw [h2, map_zero] at this
    exact this.symm
  refine ⟨key, ?_⟩
  intro R _ _ p hp hu
  constructor
  · apply key
    refine ⟨p, hp, Ideal.Quotient.mk _ 1, ?_, ?_⟩
    · rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact fun h => hu (isUnit_of_dvd_one h)
    · change Ideal.Quotient.mk (Ideal.span {p}) (p • (1:R)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul, mul_one]
      exact Ideal.mem_span_singleton_self p
  · refine ⟨LinearMap.mulLeft R p, Submodule.mkQ (Ideal.span {p}), ?_, Submodule.mkQ_surjective _, ?_⟩
    · intro a b h
      exact mul_left_cancel₀ hp h
    · rw [Submodule.ker_mkQ]
      ext x
      rw [Ideal.mem_span_singleton]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y, rfl⟩
