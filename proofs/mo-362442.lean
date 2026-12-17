import OMAStatements.S_mo_362442
import Mathlib
-- Credit: @pankajarm

/-- Conjugation of an algebra automorphism by a unit. -/
def OMA.x207w6_conj {R A : Type} [CommRing R] [Ring A] [Algebra R A]
    (g : A ≃ₐ[R] A) (u : Aˣ) : A ≃ₐ[R] A where
  toFun a := (↑u⁻¹ : A) * g a * (↑u : A)
  invFun a := g.symm ((↑u : A) * a * (↑u⁻¹ : A))
  left_inv a := by
    simp only
    have : (↑u : A) * ((↑u⁻¹ : A) * g a * (↑u : A)) * (↑u⁻¹ : A) = g a := by
      simp [mul_assoc]
    rw [this, AlgEquiv.symm_apply_apply]
  right_inv a := by
    simp only [AlgEquiv.apply_symm_apply]
    simp [mul_assoc]
  map_mul' x y := by
    simp only [map_mul]
    simp [mul_assoc]
  map_add' x y := by
    simp only [map_add]
    rw [mul_add, add_mul]
  commutes' r := by
    simp only [AlgEquiv.commutes]
    rw [mul_assoc, Algebra.commutes, ← mul_assoc]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_362442.main := by
  intro R A B _ _ _ _ _ _ _ g ψ hψl hψr φ
  set u : A := ψ (φ 1) with hu
  have hφ : ∀ x : A, φ x = MulOpposite.op x • φ 1 := by
    intro x
    rw [← map_smul, op_smul_eq_mul, one_mul]
  have hψφ : ∀ x : A, ψ (φ x) = u * x := by
    intro x
    rw [hφ x, hψr]
  have hinj : ∀ x y : A, u * x = u * y → x = y := by
    intro x y h
    rw [← hψφ, ← hψφ] at h
    exact φ.injective (ψ.injective h)
  obtain ⟨v, hv⟩ : ∃ v : A, u * v = 1 := by
    obtain ⟨y, hy⟩ := φ.surjective (ψ.symm 1)
    refine ⟨y, ?_⟩
    rw [← hψφ, hy, AddEquiv.apply_symm_apply]
  have hvu : v * u = 1 := hinj _ _ (by rw [← mul_assoc, hv, one_mul, mul_one])
  let U : Aˣ := ⟨u, v, hv, hvu⟩
  have hUinv : ((U⁻¹ : Aˣ) : A) = v := rfl
  have hUval : ((U : Aˣ) : A) = u := rfl
  have hψφ' : ∀ (x : A) (y : B), φ x = y ↔ u * x = ψ y := by
    intro x y
    constructor
    · rintro rfl; exact (hψφ x).symm
    · intro h
      apply ψ.injective
      rw [hψφ, h]
  refine ⟨OMA.x207w6_conj g U, ?_, ⟨U, fun a => rfl⟩, ?_, ?_⟩
  · intro a
    rw [eq_comm, LinearEquiv.symm_apply_eq, eq_comm]
    show φ (((U⁻¹ : Aˣ) : A) * g a * ((U : Aˣ) : A)) = a • φ 1
    rw [hψφ', hψl, hUinv, hUval, ← hu]
    rw [← mul_assoc, ← mul_assoc, hv, one_mul]
  · intro a x c
    show φ (((U⁻¹ : Aˣ) : A) * g a * ((U : Aˣ) : A) * x * c) = a • (MulOpposite.op c • φ x)
    rw [hψφ', hψl, hψr, hψφ, hUinv, hUval]
    simp only [← mul_assoc]
    rw [hv, one_mul]
  · intro y
    refine ⟨φ.symm y, ?_⟩
    rw [← hφ, LinearEquiv.apply_symm_apply]
