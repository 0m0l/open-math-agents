import OMAStatements.S_arxiv_2610_12280

open OMA.S_arxiv_2610_12280

private lemma logDerivative_one {R : Type*} [CommRing R] (δ : Derivation ℤ R R) :
    logDerivative δ (1 : Rˣ) = 0 := by
  simp [logDerivative]

private lemma logDerivative_mul {R : Type*} [CommRing R] (δ : Derivation ℤ R R) (u v : Rˣ) :
    logDerivative δ (u * v) = logDerivative δ u + logDerivative δ v := by
  unfold logDerivative
  have hleib : δ ((u : R) * (v : R)) = (u : R) * δ (v : R) + (v : R) * δ (u : R) := by
    simpa [smul_eq_mul] using δ.leibniz (u : R) (v : R)
  rw [Units.val_mul, hleib, mul_inv, Units.val_mul]
  calc
    ((u : R) * δ (v : R) + (v : R) * δ (u : R)) * ((u⁻¹ : Rˣ) * (v⁻¹ : Rˣ))
        = ((u : R) * (u⁻¹ : Rˣ)) * (δ (v : R) * (v⁻¹ : Rˣ)) +
          ((v : R) * (v⁻¹ : Rˣ)) * (δ (u : R) * (u⁻¹ : Rˣ)) := by ring
    _ = δ (v : R) * (v⁻¹ : Rˣ) + δ (u : R) * (u⁻¹ : Rˣ) := by
          simp [Units.mul_inv]
    _ = δ (u : R) * (u⁻¹ : Rˣ) + δ (v : R) * (v⁻¹ : Rˣ) := by ring

private lemma logDerivative_inv {R : Type*} [CommRing R] (δ : Derivation ℤ R R) (u : Rˣ) :
    logDerivative δ u⁻¹ = - logDerivative δ u := by
  have h := logDerivative_mul δ u u⁻¹
  rw [mul_inv_cancel, logDerivative_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma logDerivative_div {R : Type*} [CommRing R] (δ : Derivation ℤ R R) (u v : Rˣ) :
    logDerivative δ (u / v) = logDerivative δ u - logDerivative δ v := by
  rw [div_eq_mul_inv, logDerivative_mul, logDerivative_inv, sub_eq_add_neg]

private lemma logDerivative_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (δR : Derivation ℤ R R) (δS : Derivation ℤ S S)
    (hcomm : ∀ a, δS (φ a) = φ (δR a)) (u : Rˣ) :
    logDerivative δS (Units.map φ.toMonoidHom u) = φ (logDerivative δR u) := by
  unfold logDerivative
  have h1 : ((Units.map φ.toMonoidHom u : Sˣ) : S) = φ (u : R) := rfl
  have h2 : (((Units.map φ.toMonoidHom u)⁻¹ : Sˣ) : S) = φ ((u⁻¹ : Rˣ) : R) := by
    rw [← map_inv (Units.map φ.toMonoidHom)]
    rfl
  rw [h1, h2, hcomm, ← map_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12280.main := by
  intro K L _ _ ι σ τ δ δL shiftComm extShiftComm _ derivExtends
  refine ⟨?_, ?_⟩
  · rintro α ⟨h, rfl⟩
    refine ⟨logDerivative δ h, ?_⟩
    rw [logDerivative_div, logDerivative_map σ.toRingHom δ δ shiftComm h]
    rfl
  · intro α x hx
    have h := congrArg (logDerivative δL) hx
    rw [logDerivative_map τ.toRingHom δL δL extShiftComm x,
      logDerivative_mul,
      logDerivative_map ι δ δL derivExtends α] at h
    exact (eq_sub_iff_add_eq.mpr h.symm).symm
