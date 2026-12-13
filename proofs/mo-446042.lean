import OMAStatements.S_mo_446042

open scoped BigOperators
open OMA.S_mo_446042 (candidateSet)

theorem OMA.solution : type_of% @OMA.S_mo_446042.main := by
  intro G _ _ α _
  classical
  constructor
  · -- Dividing by one candidate gives a function into the roots of unity.
    have : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
    by_cases h : (candidateSet α).Nonempty
    · obtain ⟨a, ha⟩ := h
      let normalize (b : candidateSet α) (g : G) : rootsOfUnity (Fintype.card G) ℂ :=
        ⟨b.val g / a g, (mem_rootsOfUnity _ _).2 (by
          rw [div_pow, b.property g, ha g, div_self'])⟩
      have : Finite (candidateSet α) := Finite.of_injective normalize (by
        intro b c hbc
        apply Subtype.ext
        funext g
        exact div_left_injective (congrArg (fun f => (f g).val) hbc))
      exact Set.toFinite _
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact Set.finite_empty
  · constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_, hb⟩
      intro g
      -- Left multiplication permutes the factors in the denominator.
      -- adapted from `OMA.solution` in proofs/mo-139422.lean
      have htranslate : (∏ h, b (g * h)) = ∏ h, b h :=
        Equiv.prod_comp (Equiv.mulLeft g) b
      simp only [hb, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, htranslate, mul_div_cancel_right]
    · rintro ⟨b, _, hb⟩
      exact ⟨b, hb⟩
