import OMAStatements.S_mo_403723

open OMA.S_mo_403723

namespace OMA.P_mo_403723

open HahnSeries Finset

abbrev L := HahnSeries ℤ ℂ

noncomputable def E (x : L) : L :=
  ⟨fun i => (i : ℂ) * x.coeff i, x.isPWO_support.mono (by
    intro i hi
    exact fun h => hi (mul_eq_zero_of_right _ h))⟩

lemma coeff_E (x : L) (i : ℤ) : (E x).coeff i = (i : ℂ) * x.coeff i := rfl

lemma supp_E (x : L) : (E x).support ⊆ x.support := by
  intro i hi
  exact fun h => hi (mul_eq_zero_of_right _ h)

noncomputable def euler : Derivation ℂ L L where
  toFun := E
  map_add' x y := by
    ext i
    simp only [coeff_E, coeff_add, mul_add]
  map_smul' r x := by
    ext i
    change (E (algebraMap ℂ L r * x)).coeff i = _
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
    simp only [coeff_E, HahnSeries.coeff_smul, RingHom.id_apply, smul_eq_mul]
    ring
  map_one_eq_zero' := by
    ext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_E, coeff_one, coeff_zero]
    split_ifs with h
    · simp [h]
    · simp
  leibniz' x y := by
    change E (x * y) = x * E y + y * E x
    ext i
    rw [mul_comm y (E x), coeff_add, coeff_E, coeff_mul,
      coeff_mul_right' y.isPWO_support (supp_E y),
      coeff_mul_left' x.isPWO_support (supp_E x), Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have h := (Finset.mem_antidiagonal.mp hp).2.2
    simp only [coeff_E, ← h, Int.cast_add]
    ring

noncomputable def t : L := HahnSeries.single 1 1

lemma euler_t : euler t = t := by
  change E t = t
  ext i
  simp only [coeff_E, t, HahnSeries.coeff_single]
  split_ifs with h
  · simp [h]
  · simp

noncomputable def ev (n : ℕ) : Poly n →ₐ[ℂ] L :=
  MvPolynomial.aeval (Sum.elim (fun _ => t - 1) (fun i => if i = 0 then 1 else 0))

lemma ev_quad (n : ℕ) : ev n (quad n) = t - 1 := by
  classical
  simp only [quad, ev, map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

lemma ev_denom (n k : ℕ) : ev n (denom n k) = t - 1 + (↑(k + 1) : L) := by
  simp [denom, ev_quad]

lemma ev_denom_ne (n k : ℕ) : ev n (denom n k) ≠ 0 := by
  intro h
  rw [ev_denom] at h
  have h' := congrArg (fun x : L => x.coeff 1) h
  simp only [coeff_add, coeff_sub, coeff_zero, t, coeff_single_same, 
    coeff_one, if_neg (by decide : (1 : ℤ) ≠ 0), ← single_zero_natCast, 
    coeff_single_of_ne (by decide : (1 : ℤ) ≠ 0)] at h'
  norm_num at h'

lemma ev_units (n : ℕ) (s : denominators n) : IsUnit (ev n s) := by
  suffices h : ∀ x : Poly n, x ∈ denominators n → ev n x ≠ 0 from
    isUnit_iff_ne_zero.mpr (h s s.property)
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ev_denom_ne n k
  | one => simp
  | mul x y hx hy ihx ihy => simpa only [map_mul] using mul_ne_zero ihx ihy

noncomputable def phi (n : ℕ) : A n →ₐ[ℂ] L :=
  IsLocalization.liftAlgHom (ev_units n)

lemma phi_u (n : ℕ) : phi n (u n) = t := by
  rw [phi, IsLocalization.liftAlgHom_apply, u, IsLocalization.lift_eq]
  change ev n (denom n 0) = t
  rw [ev_denom]
  simp

lemma wedge_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (x : M) : ExteriorAlgebra.ι R (r • x) * ExteriorAlgebra.ι R x = 0 := by
  rw [map_smul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]

end OMA.P_mo_403723

open OMA.P_mo_403723

theorem OMA.solution : type_of% @OMA.S_mo_403723.main := by
  intro n
  have hunit : denom n 0 ∈ denominators n := Submonoid.subset_closure ⟨0, rfl⟩
  let v : A n := IsLocalization.mk' (A n) 1 ⟨denom n 0, hunit⟩
  have hv : v * u n = 1 := by
    simpa [v, u] using IsLocalization.mk'_spec (A n) 1 (⟨denom n 0, hunit⟩ : denominators n)
  refine ⟨v, hv, ?_, ?_⟩
  · have hd := (d n).leibniz_of_mul_eq_one hv
    rw [hd]
    exact wedge_smul _ _
  · intro f hf
    letI : Algebra (A n) L := (phi n).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (A n) L := ⟨by
      intro r a x
      change phi n (r • a) * x = r • (phi n a * x)
      rw [← HahnSeries.C_mul_eq_smul, Algebra.smul_def, map_mul, AlgHom.commutes,
        LaurentSeries.algebraMap_apply, mul_assoc]⟩
    let D : Derivation ℂ (A n) L := euler.compAlgebraMap (A n)
    have hh := congrArg D.liftKaehlerDifferential hf
    simp only [d, map_smul, Derivation.liftKaehlerDifferential_comp_D] at hh
    change euler (phi n f) = phi n v * euler (phi n (u n)) at hh
    rw [phi_u, euler_t] at hh
    have hv' := congrArg (phi n) hv
    rw [map_mul, map_one, phi_u] at hv'
    rw [hv'] at hh
    have hz := congrArg (fun x : L => x.coeff 0) hh
    change (E (phi n f)).coeff 0 = (1 : L).coeff 0 at hz
    simp [coeff_E, HahnSeries.coeff_one] at hz
