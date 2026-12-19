import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H2_R1

/-! Counting step of the Goldfeld reduction in PR #152924.
   On positive multiples of four, dividing by four remembers the discriminant. -/
theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro P _ H
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun a : ℕ ↦ ((a / 4 : ℕ) : ℤ)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, hmod, hsq, _, hp⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha₁, haH⟩ := Finset.mem_Icc.mp ha
    refine ⟨⟨by omega, ?_⟩, Int.squarefree_natCast.mpr hsq, hp⟩
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  · intro a ha b hb hab
    change ((a / 4 : ℕ) : ℤ) = ((b / 4 : ℕ) : ℤ) at hab
    have hq : a / 4 = b / 4 := by exact_mod_cast hab
    have ha₄ := (Finset.mem_filter.mp ha).2.1
    have hb₄ := (Finset.mem_filter.mp hb).2.1
    omega
  · exact (Set.finite_Icc (-(H : ℤ)) H).subset fun _ hd ↦ abs_le.mp hd.1.2
