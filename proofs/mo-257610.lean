import OMAStatements.S_mo_257610
open OMA.S_mo_257610 MvPolynomial PrimeSpectrum

-- Key fact k: X i - C (v i) lies in point v; it gives injectivity of point and point v ≠ ⊥.
-- Closed points are maximal ideals, which are point v by eq_vanishingIdeal_singleton_of_isMaximal.
theorem OMA.solution : type_of% @OMA.S_mo_257610.main := by
  intro l hl
  have k : ∀ (v : Fin l → ℂ) i, X i - C (v i) ∈ (point v).asIdeal := by simp [point]
  refine ⟨⟨fun v w h => funext fun i => by simpa using congr($h (X i)), fun f => ⟨_, (aeval_unique f).symm⟩⟩, aeval_X, fun M _ _ => ⟨fun v hv => ⟨hv, (isClosed_singleton_iff_isMaximal _).2 (RingHom.ker_isMaximal_of_surjective _ fun z => ⟨C z, by simp⟩)⟩, fun v _ w _ h => funext fun i => by simpa [point, sub_eq_zero] using (h ▸ k w i :), fun p ⟨hp, hc⟩ => ?_⟩, ⟨⊥, by simp [Module.support_of_noZeroSMulDivisors], fun v h => ?_⟩⟩
  · obtain ⟨v, hv⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ ((isClosed_singleton_iff_isMaximal p).1 hc)
    obtain rfl : p = point v := by ext; simp [hv, point]
    exact ⟨v, hp, rfl⟩
  · have := h ▸ k v ⟨0, hl⟩
    simp [sub_eq_zero] at this
    simpa using congrArg totalDegree this
