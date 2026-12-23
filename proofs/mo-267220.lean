import OMAStatements.S_mo_267220

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267220.main) := fun h => by
  let X := ↥({(0 : ℝ), 1} : Set ℝ)
  let a : X := ⟨0, by simp⟩
  let b : X := ⟨1, by simp⟩
  have hab : a ≠ b := ne_of_apply_ne Subtype.val zero_ne_one
  have hc : ∀ x : X, x = a ∨ x = b := by rintro ⟨_, rfl | rfl⟩ <;> simp [a, b]
  let δ (x : X) : ProbabilityMeasure X := ⟨.dirac x, inferInstance⟩
  have h1 : ∀ {x y : X} (ν : ProbabilityMeasure X), x ≠ y → (∀ z, z = x ∨ z = y) →
      (ν : Measure X) {y} = 0 → ν = δ x := fun {x y} ν hxy hcov hy =>
    Subtype.ext <| Measure.ext_of_singleton fun z => by
      have := measure_union (μ := (ν : Measure X)) (s₁ := {x}) (s₂ := {y}) (by simp [hxy]) (.singleton y)
      rw [show ({x} ∪ {y} : Set X) = .univ by ext w; simpa using (hcov w).symm, measure_univ, hy, add_zero] at this
      rcases hcov z with rfl | rfl <;> simp [← this, hy, δ, hxy.symm]
  let μ : ProbabilityMeasure X := ⟨(2⁻¹ : ENNReal) • .dirac a + (2⁻¹ : ENNReal) • .dirac b,
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩
  have hsub : {ν : ProbabilityMeasure X | Ergodic (Homeomorph.refl X) ν} ⊆ {δ a, δ b} := fun ν hν =>
    (hν.measure_self_or_compl_eq_zero (.singleton b) rfl).elim
      (fun h0 => .inl (h1 ν hab hc h0))
      (fun h0 => .inr (h1 ν hab.symm (fun z => (hc z).symm) (by
        rwa [show ({b} : Set X)ᶜ = {a} by ext w; rcases hc w with rfl | rfl <;> simp [hab, hab.symm]] at h0)))
  rcases (closure_minimal hsub (Set.toFinite _).isClosed (h X (.refl X) (.id _)) : μ ∈ _) with e | e <;>
    simpa [μ, δ, hab, hab.symm] using congrArg (fun ν : ProbabilityMeasure X => (ν : Measure X) {a}) e
