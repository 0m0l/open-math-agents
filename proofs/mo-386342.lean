import OMAStatements.S_mo_386342
import Mathlib

open scoped TensorProduct
open OMA.S_mo_386342 OMA.S_mo_386342.Milnor

noncomputable section

theorem OMA.memMax (x : R) : x ∈ IsLocalRing.maximalIdeal R ↔ x.fst = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst,
    isUnit_iff_ne_zero, not_not]

theorem OMA.sqZero (x : R) (hx : x.fst = 0) : x ^ 2 = 0 := by
  ext <;> simp [pow_two, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hx]

theorem OMA.hensel : HenselianLocalRing R where
  is_henselian f _ a₀ h₁ hu := by
    refine ⟨a₀ + -(f.eval a₀ * ↑hu.unit⁻¹), ?_, ?_⟩
    · have hy : (-(f.eval a₀ * ↑hu.unit⁻¹)) ^ 2 = 0 := by
        apply OMA.sqZero
        rw [OMA.memMax] at h₁
        simp [TrivSqZeroExt.fst_mul, h₁]
      rw [Polynomial.IsRoot, Polynomial.eval_add_of_sq_eq_zero _ _ _ hy]
      have : f.derivative.eval a₀ * ↑hu.unit⁻¹ = 1 := by
        exact hu.mul_val_inv
      linear_combination (-(f.eval a₀)) * this
    · simp only [add_sub_cancel_left]
      exact neg_mem (Ideal.mul_mem_right _ _ h₁)

theorem OMA.two : IsUnit (2 : R) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero,
    show (2:R) = 1 + 1 from one_add_one_eq_two.symm, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one]
  norm_num

theorem OMA.fstne (u : Rˣ) : (u : R).fst ≠ 0 := by
  have := (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp u.isUnit)
  exact this.ne_zero

def OMA.phi : Additive Rˣ →+ ℚ_[2] where
  toFun u := ((Additive.toMul u : Rˣ) : R).snd / ((Additive.toMul u : Rˣ) : R).fst
  map_zero' := by simp
  map_add' a b := by
    have ha := OMA.fstne (Additive.toMul a)
    have hb := OMA.fstne (Additive.toMul b)
    simp only [toMul_add, Units.val_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    field_simp
    ring

def OMA.psi0 : Symbols R →ₗ[ℤ] R where
  toFun v := TrivSqZeroExt.inr (OMA.phi v)
  map_add' a b := by ext <;> simp [add_mul]
  map_smul' c a := by
    simp only [map_zsmul, eq_intCast, Int.cast_id]
    ext <;> simp [mul_comm]

def OMA.psi : TensorRing R →ₐ[ℤ] R := TensorAlgebra.lift ℤ OMA.psi0

def OMA.Psi : Milnor.Ring R →ₐ[ℤ] R :=
  RingCon.liftₐ (steinbergIdeal R).ringCon OMA.psi (by
    have h : steinbergIdeal R ≤ TwoSidedIdeal.ker OMA.psi.toRingHom := by
      apply TwoSidedIdeal.span_le.mpr
      rintro _ ⟨u, v, huv, rfl⟩
      change _ ∈ TwoSidedIdeal.ker OMA.psi.toRingHom
      apply (TwoSidedIdeal.mem_ker _).2
      change OMA.psi (_ * _) = 0
      rw [map_mul, OMA.psi, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
      exact TrivSqZeroExt.inr_mul_inr _ _ _
    intro x y hxy
    exact (RingCon.ker_apply _).2
      ((TwoSidedIdeal.ker_ringCon _).1 ((TwoSidedIdeal.ringCon_le_iff.mp h) hxy)))

def OMA.L : K1 R →ₗ[ℤ] ℚ_[2] where
  toFun x := (OMA.Psi x.1).snd
  map_add' a b := by simp
  map_smul' c a := by
    simp only [SetLike.val_smul, map_zsmul, eq_intCast, Int.cast_id]
    simp

def OMA.B : K1 R ⊗[ℤ] Coeff →ₗ[ℤ] ℚ_[2] :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun x (c : Coeff) => OMA.L x * (c : ℚ_[2]))
    (by intros; simp [add_mul]) (by intros; simp; ring)
    (by intros; simp [mul_add]) (by intros; simp; ring))

def OMA.e : Rˣ := ⟨1 + DualNumber.eps, 1 - DualNumber.eps, by
    rw [add_mul, one_mul, mul_sub, mul_one, DualNumber.eps_mul_eps]; abel,
  by rw [sub_mul, one_mul, mul_add, mul_one, DualNumber.eps_mul_eps]; abel⟩

def OMA.k : K1 R := ⟨degreeOne R (Additive.ofMul OMA.e), ⟨_, rfl⟩⟩

theorem OMA.Bk : OMA.B (OMA.k ⊗ₜ (1 : Coeff)) = 1 := by
  unfold OMA.B
  erw [TensorProduct.lift.tmul]
  rw [LinearMap.mk₂_apply, PadicInt.coe_one, mul_one]
  change (OMA.psi (TensorAlgebra.ι ℤ (Additive.ofMul OMA.e))).snd = 1
  rw [OMA.psi, TensorAlgebra.lift_ι_apply]
  simp [OMA.psi0, OMA.phi, OMA.e]

theorem OMA.mapk : Milnor.map R (IsLocalRing.residue R) OMA.k = 0 := by
  apply Subtype.ext
  change toQuotient R (IsLocalRing.residue R) (TensorAlgebra.ι ℤ (Additive.ofMul OMA.e)) = 0
  rw [toQuotient, AlgHom.comp_apply, TensorAlgebra.lift_ι_apply, LinearMap.comp_apply]
  have h1 : Units.map (IsLocalRing.residue R).toMonoidHom OMA.e = 1 := by
    apply Units.ext
    have heps : IsLocalRing.residue R DualNumber.eps = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, OMA.memMax]; simp
    simp [OMA.e, heps]
  have h2 : unitsLinear R (IsLocalRing.residue R) (Additive.ofMul OMA.e) = 0 := by
    change Additive.ofMul (Units.map (IsLocalRing.residue R).toMonoidHom OMA.e) = 0
    rw [h1]; rfl
  rw [h2, map_zero, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_386342.main := by
  refine ⟨OMA.hensel, OMA.two, ?_⟩
  intro hinj
  have hz : residueTensor (OMA.k ⊗ₜ (1 : Coeff)) = residueTensor 0 := by
    rw [map_zero, residueTensor, TensorProduct.map_tmul, OMA.mapk, TensorProduct.zero_tmul]
  have := congrArg OMA.B (hinj hz)
  rw [OMA.Bk, map_zero] at this
  exact one_ne_zero this
