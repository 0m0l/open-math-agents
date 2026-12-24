import OMAStatements.S_mo_87014

private lemma dlog_mul (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (u v : Aˣ) :
    OMA.S_mo_87014.dlog R A (u * v) =
      OMA.S_mo_87014.dlog R A u + OMA.S_mo_87014.dlog R A v := by
  unfold OMA.S_mo_87014.dlog
  rw [Units.val_mul, Derivation.leibniz, smul_add, mul_inv_rev, Units.val_mul]
  rw [smul_smul, smul_smul]
  have h1 : (v⁻¹ : Aˣ).val * (u⁻¹ : Aˣ).val * u.val = (v⁻¹ : Aˣ).val := by
    rw [mul_assoc, Units.inv_mul, mul_one]
  have h2 : (v⁻¹ : Aˣ).val * (u⁻¹ : Aˣ).val * v.val = (u⁻¹ : Aˣ).val := by
    rw [mul_comm (v⁻¹ : Aˣ).val (u⁻¹ : Aˣ).val, mul_assoc, Units.inv_mul, mul_one]
  rw [h1, h2, add_comm]

private lemma dlog_one (R A : Type) [CommRing R] [CommRing A] [Algebra R A] :
    OMA.S_mo_87014.dlog R A 1 = 0 := by
  unfold OMA.S_mo_87014.dlog
  simp

private lemma dlog_inv (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (u : Aˣ) :
    OMA.S_mo_87014.dlog R A u⁻¹ = -OMA.S_mo_87014.dlog R A u := by
  have h := dlog_mul R A u u⁻¹
  rw [mul_inv_cancel, dlog_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma dlog_zpow (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (u : Aˣ) (n : ℤ) :
    OMA.S_mo_87014.dlog R A (u ^ n) = n • OMA.S_mo_87014.dlog R A u := by
  let f : Aˣ →* Multiplicative (KaehlerDifferential R A) :=
    { toFun := fun x => Multiplicative.ofAdd (OMA.S_mo_87014.dlog R A x)
      map_one' := by simp [dlog_one]
      map_mul' := fun x y => by simp [dlog_mul, ofAdd_add] }
  have h := map_zpow f u n
  dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk] at h
  rw [← ofAdd_zsmul] at h
  exact Multiplicative.ofAdd.injective h

theorem OMA.solution : type_of% @OMA.S_mo_87014.main := by
  intro R A _ _ _
  exact ⟨dlog_mul R A, dlog_one R A, dlog_inv R A, dlog_zpow R A⟩
