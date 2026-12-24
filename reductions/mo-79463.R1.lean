import OMAStatements.S_mo_79463

/-!
Credit: @bigdegenenergy.

A fixed bound on the absolute field discriminant leaves only finitely many number
fields up to isomorphism, and hence only finitely many class numbers. It is enough
to prove the linear estimate above some discriminant threshold. The cutoff is on
the field discriminant, not on the radicand or on the index.
-/

namespace OMA.R_mo_79463_R1

open OMA.S_mo_79463 (QF)

/-- For every discriminant cutoff the class numbers below it are uniformly bounded. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ n : ℕ,
    |NumberField.discr (QF (3 * 2 ^ n + 1))| ≤ (B : ℤ) →
      NumberField.classNumber (QF (3 * 2 ^ n + 1)) ≤ M

/-- The remaining linear bound, for fields above a fixed discriminant cutoff. -/
def H2 : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n →
    (B : ℤ) < |NumberField.discr (QF (3 * 2 ^ n + 1))| →
      (NumberField.classNumber (QF (3 * 2 ^ n + 1)) : ℝ) ≤ c * n

/-- Embed the fields in `ℂ` and bound the class numbers of the finite set given by Hermite. -/
theorem bounded_discriminant : H1 := by
  classical
  intro B
  let χ : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F} → ℕ := fun F =>
    letI : NumberField F := @NumberField.mk _ _ inferInstance F.prop
    NumberField.classNumber F
  obtain ⟨M, hM⟩ := ((NumberField.finite_of_discr_bdd ℂ B).image χ).bddAbove
  refine ⟨M, ?_⟩
  intro n hn
  let K := QF (3 * 2 ^ n + 1)
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let F : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F} :=
    ⟨f.fieldRange, FiniteDimensional.of_surjective f.equivFieldRange.toLinearEquiv.toLinearMap
      f.equivFieldRange.surjective⟩
  letI : NumberField F := @NumberField.mk _ _ inferInstance F.prop
  have e : K ≃ₐ[ℚ] F := f.equivFieldRange
  have hdisc : NumberField.discr K = NumberField.discr F :=
    NumberField.discr_eq_discr_of_algEquiv K e
  have hclass : NumberField.classNumber K = χ F :=
    Fintype.card_congr
      (ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv)).toEquiv
  rw [hclass]
  apply hM
  refine ⟨F, ?_, rfl⟩
  change |NumberField.discr F| ≤ (B : ℤ)
  rw [← hdisc]
  exact hn

theorem main : H1 → H2 → type_of% @OMA.S_mo_79463.main := by
  intro hsmall hlarge
  obtain ⟨B, _, c, hc⟩ := hlarge
  obtain ⟨M, hM⟩ := hsmall B
  refine ⟨max (M : ℝ) c, ?_⟩
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_or_gt |NumberField.discr (QF (3 * 2 ^ n + 1))| (B : ℤ) with h | h
  · have h' : (NumberField.classNumber (QF (3 * 2 ^ n + 1)) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hM n h
    calc
      _ ≤ (M : ℝ) := h'
      _ ≤ (M : ℝ) * n := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg M)
      _ ≤ max (M : ℝ) c * n :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)
  · exact (hc n hn h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n))

end OMA.R_mo_79463_R1
