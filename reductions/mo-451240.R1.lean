import OMAStatements.S_mo_451240

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_451240_R1

/-- The commutant of a unitary involution admits a contractive projection.
A unitary involution is represented by a complex linear isometric equivalence
whose continuous linear operator squares to the identity. -/
def H1 : Prop :=
  ∀ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (M : VonNeumannAlgebra H) (U : H ≃ₗᵢ[ℂ] H),
    let u := U.toLinearIsometry.toContinuousLinearMap
    u * u = 1 → (∀ a, a ∈ M ↔ a * u = u * a) →
      ∃ P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
        ‖P‖ ≤ 1 ∧ (∀ a, P a ∈ M) ∧ ∀ a ∈ M, P a = a

/-- The remaining witness must be outside the two-block class and must have
bounded projections, all of which have norm strictly greater than one. -/
def H2 : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (M : VonNeumannAlgebra H),
    (∀ U : H ≃ₗᵢ[ℂ] H,
      let u := U.toLinearIsometry.toContinuousLinearMap
      u * u = 1 → ¬ (∀ a, a ∈ M ↔ a * u = u * a)) ∧
    (∃ P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H), (∀ a, P a ∈ M) ∧ ∀ a ∈ M, P a = a) ∧
    ∀ P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
      (∀ a, P a ∈ M) → (∀ a ∈ M, P a = a) → 1 < ‖P‖

/-- Average the identity and conjugation by the involution. -/
lemma unitary_involution_case : H1 := by
  intro H _ _ _ M U u hu hM
  let C : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.mulLeftRight ℂ _ u u
  let P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ _ + C)
  have hC : ∀ a, C a = u * a * u := ContinuousLinearMap.mulLeftRight_apply ℂ _ u u
  have hP : ∀ a, P a = (2 : ℂ)⁻¹ • (a + u * a * u) := by
    intro a
    change (2 : ℂ)⁻¹ • (a + C a) = _
    rw [hC]
  have hU : ‖u‖ ≤ 1 := U.toLinearIsometry.norm_toContinuousLinearMap_le
  have hCn : ‖C‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℂ _ u u).trans
      (by simpa using mul_le_mul hU hU (norm_nonneg u) (zero_le_one' ℝ))
  refine ⟨P, ?_, ?_, ?_⟩
  · change ‖(2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ (H →L[ℂ] H) + C)‖ ≤ 1
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    have hi : ‖ContinuousLinearMap.id ℂ (H →L[ℂ] H)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have hb := (norm_add_le (ContinuousLinearMap.id ℂ (H →L[ℂ] H)) C).trans
      (add_le_add hi hCn)
    linarith
  · intro a
    apply (hM _).2
    rw [hP, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
    rw [mul_assoc (u * a) u u, hu, mul_one, ← mul_assoc u (u * a) u,
      ← mul_assoc u u a, hu, one_mul, add_comm (a * u)]
  · intro a ha
    have hc := (hM a).1 ha
    rw [hP, ← hc, mul_assoc, hu, mul_one, ← two_smul ℂ a, smul_smul]
    norm_num

/-- H1 makes the outside-class condition automatic for any counterexample,
so the restriction in H2 loses no witnesses. -/
lemma noninjective_iff_outside_and_norm_gt (h₁ : H1) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) :
    (¬ ∃ P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
      ‖P‖ ≤ 1 ∧ (∀ a, P a ∈ M) ∧ ∀ a ∈ M, P a = a) ↔
    (∀ U : H ≃ₗᵢ[ℂ] H,
      let u := U.toLinearIsometry.toContinuousLinearMap
      u * u = 1 → ¬ (∀ a, a ∈ M ↔ a * u = u * a)) ∧
    ∀ P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
      (∀ a, P a ∈ M) → (∀ a ∈ M, P a = a) → 1 < ‖P‖ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro U u hu hM
      exact h (h₁ H _ _ _ M U hu hM)
    · intro P hmem hfix
      exact lt_of_not_ge (fun hle => h ⟨P, hle, hmem, hfix⟩)
  · rintro ⟨_, hnorm⟩ ⟨P, hle, hmem, hfix⟩
    exact (not_lt_of_ge hle) (hnorm P hmem hfix)

theorem main : H1 → H2 → type_of% @OMA.S_mo_451240.main := by
  intro h₁ h₂
  obtain ⟨H, hG, hI, hC, M, hout, hP, hnorm⟩ := h₂
  exact ⟨H, hG, hI, hC, M, hP, (noninjective_iff_outside_and_norm_gt h₁ M).2 ⟨hout, hnorm⟩⟩

end OMA.R_mo_451240_R1
