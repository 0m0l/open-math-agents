import OMAStatements.S_mo_178186

open Polynomial

private theorem first_coeff {R : Type} [CommRing R]
    (Q : Polynomial R) (r : ℕ) :
    (X ^ r * Q).coeff r = Q.eval 0 := by
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]

private theorem lower_coeff {R : Type} [CommRing R]
    (Q : Polynomial R) {k r : ℕ} (h : k < r) :
    (X ^ r * Q).coeff k = 0 := by
  rw [coeff_X_pow_mul', if_neg (Nat.not_le_of_lt h)]

theorem OMA.solution : type_of% @OMA.S_mo_178186.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro l r a hl ha
    exact ⟨fun h => ⟨by omega, by omega⟩, by omega, by omega⟩
  · intro R _ _ P hP
    classical
    have hex : ∃ n, P.coeff n ≠ 0 := by
      exact ⟨P.natDegree, leadingCoeff_ne_zero.mpr hP⟩
    let r := Nat.find hex
    have hr : P.coeff r ≠ 0 := Nat.find_spec hex
    have hlow : ∀ k < r, P.coeff k = 0 := by
      intro k hk
      by_contra hn
      exact (Nat.not_le_of_lt hk) (Nat.find_min' hex hn)
    obtain ⟨Q, hQ⟩ := (X_pow_dvd_iff.mpr hlow : X ^ r ∣ P)
    refine ⟨r, Q, hQ, ?_, hlow, hr, le_natDegree_of_ne_zero hr⟩
    rw [hQ, first_coeff] at hr
    exact hr
  · intro R _ _ P Q₁ Q₂ r₁ r₂ h₁ h₂ hq₁ hq₂
    rcases lt_trichotomy r₁ r₂ with h | h | h
    · have hz := lower_coeff Q₂ h
      rw [← h₂, h₁, first_coeff] at hz
      exact (hq₁ hz).elim
    · exact h
    · have hz := lower_coeff Q₁ h
      rw [← h₁, h₂, first_coeff] at hz
      exact (hq₂ hz).elim
