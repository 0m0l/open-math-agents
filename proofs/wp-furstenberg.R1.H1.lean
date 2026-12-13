import OMAReductions.R_wp_furstenberg_R1

open MeasureTheory OMA.S_wp_furstenberg

theorem OMA.solution :
    OMA.R_wp_furstenberg_R1.H1 := by
  intro hcore μ hprob h2 h3 herg
  by_cases hatom : ∀ x : Circle1, μ {x} = 0
  · exact Or.inl (hcore μ hprob h2 h3 herg hatom)
  · push_neg at hatom
    obtain ⟨x₀, hx₀⟩ := hatom
    obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective x₀
    set S : Set Circle1 :=
      {y : Circle1 | ∃ a b c d : ℕ, (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x₀}
    have hS_count : S.Countable := by
      let f : (ℕ × ℕ × ℕ × ℕ) × ℤ → Circle1 := fun p =>
        QuotientAddGroup.mk
          ((((2 ^ p.1.2.2.1 * 3 ^ p.1.2.2.2 : ℕ) : ℝ) * r₀ + (p.2 : ℝ)) /
            ((2 ^ p.1.1 * 3 ^ p.1.2.1 : ℕ) : ℝ))
      refine (Set.countable_range f).mono ?_
      intro y hy
      rcases hy with ⟨a, b, c, d, habcd⟩
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← hr₀] at habcd
      have hcast : ∀ (m : ℕ) (t : ℝ), m • (QuotientAddGroup.mk t : Circle1) =
          QuotientAddGroup.mk ((m : ℝ) * t) := by
        intro m t
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      rw [hcast, hcast, QuotientAddGroup.eq] at habcd
      rw [AddSubgroup.mem_zmultiples_iff] at habcd
      rcases habcd with ⟨k, hk⟩
      have hden_ne : ((2 ^ a * 3 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
      have hr_eq : r = (((2 ^ c * 3 ^ d : ℕ) : ℝ) * r₀ + (-(k : ℝ))) / ((2 ^ a * 3 ^ b : ℕ) : ℝ) := by
        have hk' : (k : ℝ) = -(((2 ^ a * 3 ^ b : ℕ) : ℝ) * r) + ((2 ^ c * 3 ^ d : ℕ) : ℝ) * r₀ := by
          simpa [zsmul_eq_mul] using hk
        field_simp [hden_ne]
        linarith
      refine ⟨((a, b, c, d), -k), ?_⟩
      dsimp only [f]
      rw [hr_eq]
      simp
    have hS_meas : MeasurableSet S := hS_count.measurableSet
    have hx0_mem : x₀ ∈ S := ⟨0, 0, 0, 0, by simp⟩
    have hS2 : mulBy 2 ⁻¹' S = S := by
      ext y
      simp only [Set.mem_preimage, S, Set.mem_setOf_eq, mulBy]
      constructor
      · rintro ⟨a, b, c, d, h⟩
        refine ⟨a + 1, b, c, d, ?_⟩
        rw [pow_succ, show 2 ^ a * 2 * 3 ^ b = (2 ^ a * 3 ^ b) * 2 by ring, mul_smul]
        exact h
      · rintro ⟨a, b, c, d, h⟩
        refine ⟨a, b, c + 1, d, ?_⟩
        have h1 : 2 • ((2 ^ a * 3 ^ b) • y) = 2 • ((2 ^ c * 3 ^ d) • x₀) := congrArg (2 • ·) h
        rw [← mul_smul, ← mul_smul] at h1
        rw [← mul_smul]
        have hL : (2 ^ a * 3 ^ b) * 2 = 2 * (2 ^ a * 3 ^ b) := by ring
        have hR : 2 ^ (c + 1) * 3 ^ d = 2 * (2 ^ c * 3 ^ d) := by ring
        rw [hL, hR]
        exact h1
    have hS3 : mulBy 3 ⁻¹' S = S := by
      ext y
      simp only [Set.mem_preimage, S, Set.mem_setOf_eq, mulBy]
      constructor
      · rintro ⟨a, b, c, d, h⟩
        refine ⟨a, b + 1, c, d, ?_⟩
        rw [pow_succ, show 2 ^ a * (3 ^ b * 3) = (2 ^ a * 3 ^ b) * 3 by ring, mul_smul]
        exact h
      · rintro ⟨a, b, c, d, h⟩
        refine ⟨a, b, c, d + 1, ?_⟩
        have h1 : 3 • ((2 ^ a * 3 ^ b) • y) = 3 • ((2 ^ c * 3 ^ d) • x₀) := congrArg (3 • ·) h
        rw [← mul_smul, ← mul_smul] at h1
        rw [← mul_smul]
        have hL : (2 ^ a * 3 ^ b) * 3 = 3 * (2 ^ a * 3 ^ b) := by ring
        have hR : 2 ^ c * 3 ^ (d + 1) = 3 * (2 ^ c * 3 ^ d) := by ring
        rw [hL, hR]
        exact h1
    rcases herg S hS_meas hS2 hS3 with h0 | hc0
    · exfalso
      have hle : μ {x₀} ≤ μ S := measure_mono (Set.singleton_subset_iff.mpr hx0_mem)
      rw [h0, nonpos_iff_eq_zero] at hle
      exact hx₀ hle
    · exact Or.inr ⟨S, hS_count, hc0⟩
