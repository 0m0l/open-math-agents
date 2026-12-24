import OMAStatements.S_mo_381183
import Mathlib

open OMA.S_mo_381183 in
theorem OMA.solution : type_of% @OMA.S_mo_381183.main := by
  intro k _ _
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ G d hG
    obtain ⟨hadd, hsmul, -, hd, hdd⟩ := hG
    have H1 : ∀ (p₁ p₂ : ℤ) (D₁ D₂ : A →ₗ[k] A),
        IsGradedDer G p₁ D₁ → IsGradedDer G p₂ D₂ →
        IsGradedDer G (p₁ + p₂) (gComm p₁ p₂ D₁ D₂) := by
      intro p q D E hD hE
      constructor
      · intro r a ha
        have x : G (p + q + r) (D (E a)) := by
          have := hD.1 _ _ (hE.1 _ _ ha)
          rwa [← add_assoc] at this
        have y : G (p + q + r) (E (D a)) := by
          have := hE.1 _ _ (hD.1 _ _ ha)
          rwa [← add_assoc, add_comm q p] at this
        have := hadd _ _ _ x (hsmul _ (-signInt (p * q)) _ y)
        simpa [gComm, sub_eq_add_neg] using this
      · intro r a b ha
        have e1 := hD.2 _ (E a) b (hE.1 _ _ ha)
        have e2 := hE.2 _ (D a) b (hD.1 _ _ ha)
        have e3 := hD.2 _ a (E b) ha
        have e4 := hE.2 _ a (D b) ha
        simp only [gComm, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          hE.2 _ a b ha, hD.2 _ a b ha, map_add, map_zsmul, e1, e2, e3, e4]
        by_cases hp : Even p <;> by_cases hq : Even q <;> by_cases hr : Even r <;>
          simp [signInt, Int.even_add, Int.even_mul, hp, hq, hr, sub_mul, mul_sub, add_mul, mul_add] <;> abel
    have H3 : ∀ (p₁ p₂ p₃ : ℤ) (D₁ D₂ D₃ : A →ₗ[k] A),
        gComm p₁ (p₂ + p₃) D₁ (gComm p₂ p₃ D₂ D₃) =
          gComm (p₁ + p₂) p₃ (gComm p₁ p₂ D₁ D₂) D₃ +
          signInt (p₁ * p₂) • gComm p₂ (p₁ + p₃) D₂ (gComm p₁ p₃ D₁ D₃) := by
      intro p q r D E F
      ext x
      by_cases hp : Even p <;> by_cases hq : Even q <;> by_cases hr : Even r <;>
        simp [gComm, signInt, Int.even_add, Int.even_mul, hp, hq, hr] <;> abel
    refine ⟨H1, ?_, H3, ?_, ?_, ?_⟩
    · intro p q D E
      ext x
      by_cases hp : Even p <;> by_cases hq : Even q <;>
        simp [gComm, signInt, Int.even_mul, hp, hq] <;> abel
    · intro p D hD
      exact H1 1 p d D hd hD
    · intro p D
      ext x
      by_cases hp : Even p <;>
        simp [gComm, signInt, Int.even_add, hp, hdd]
    · intro p q D E
      have := H3 1 p q d D E
      rwa [one_mul] at this
  · refine ⟨Polynomial.derivative, ⟨fun r a h => by simpa using h, fun r a b _ => ?_⟩, ?_, ?_⟩
    · simp [signInt, Polynomial.derivative_mul]
    · intro h
      have := h Polynomial.X dvd_rfl
      rw [Polynomial.derivative_X, Polynomial.X_dvd_iff] at this
      simp at this
    · rintro ⟨D, h⟩
      have := h Polynomial.X
      simp at this
  · refine ⟨(MvPolynomial.pderiv 0 : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)).toLinearMap,
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) • (MvPolynomial.pderiv (1 : Fin 2) : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))).toLinearMap,
      ⟨fun r a h => by simpa using h, fun r a b _ => ?_⟩,
      ⟨fun r a h => by simpa using h, fun r a b _ => ?_⟩, fun f => ?_, fun h => ?_⟩
    · simp [signInt, MvPolynomial.pderiv_mul]
      try ring
    · simp [signInt, MvPolynomial.pderiv_mul]
      ring
    · exact ⟨MvPolynomial.pderiv 1 f, by simp⟩
    · have := h (MvPolynomial.X 1)
      simp [gComm, signInt, MvPolynomial.pderiv_X, Pi.single_apply] at this
      obtain ⟨c, hc⟩ := this
      have := congrArg MvPolynomial.constantCoeff hc
      simp at this
