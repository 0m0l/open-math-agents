import OMAStatements.S_mo_338887
/-- Degree 3 is prime, so any element outside the base field generates; a ratio of distinct basis vectors is outside the base field by linear independence. -/
theorem OMA.solution : type_of% @OMA.S_mo_338887.main := by
  intro F E _ _ _ h
  have hp : (Module.finrank F E).Prime := h ▸ Nat.prime_three
  have := IntermediateField.isSimpleOrder_of_finrank_prime F E hp
  have key : ∀ x : E, IntermediateField.adjoin F {x} = ⊤ ↔
      x ∉ Set.range (algebraMap F E) := by
    intro x
    rw [← IntermediateField.mem_bot, ← IntermediateField.adjoin_simple_eq_bot_iff]
    constructor
    · intro h1 h2
      rw [h1] at h2
      exact bot_ne_top h2.symm
    · intro h1
      exact (eq_bot_or_eq_top _).resolve_left h1
  refine ⟨key, ?_, ?_⟩
  · have : FiniteDimensional F E := Module.finite_of_finrank_eq_succ h
    exact ⟨Module.finBasisOfFinrankEq F E h⟩
  · intro b i j hij
    rw [key]
    rintro ⟨c, hc⟩
    have hj : b j ≠ 0 := b.ne_zero j
    have h2 : b i = c • b j := by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hj]
    have h3 := congrArg (fun v => b.repr v i) h2
    simp [hij] at h3
