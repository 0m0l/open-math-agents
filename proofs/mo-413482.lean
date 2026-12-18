import OMAStatements.S_mo_413482
import Mathlib

-- Problem: indices of rationally conjugate subgroups of Sp(4, ℤ) (MathOverflow 413482)
-- Counterexample to the statement as written: the hypothesis only says G₂ = g G₁ g⁻¹ ∩ Sp(4, ℤ).
-- Take G₁ = Sp(4, ℤ) (index 1) and g = diag(2, 1, 1, 1). Then J ∈ Sp(4, ℤ) but g⁻¹ J g has the
-- entry -1/2, so J ∉ G₂ and G₂ has index ≠ 1.

namespace OMA.P413482

open OMA.S_mo_413482

abbrev I := Fin 2 ⊕ Fin 2

def φ : Sp4 →* Matrix I I ℚ :=
  (RingHom.mapMatrix (Int.castRingHom ℚ)).toMonoidHom.comp
    (Matrix.symplecticGroup (Fin 2) ℤ).subtype

def ψ : Sp4 →* GL I ℚ := φ.toHomUnits

theorem ψ_val (A : Sp4) : ((ψ A : GL I ℚ) : Matrix I I ℚ) = toQ (A : Matrix I I ℤ) := rfl

def d : I → ℚ := fun i => if i = Sum.inl 0 then 2 else 1

theorem d_mul (i : I) : d i * (d i)⁻¹ = 1 := by
  unfold d; split_ifs <;> norm_num

theorem d_mul' (i : I) : (d i)⁻¹ * d i = 1 := by
  unfold d; split_ifs <;> norm_num

def g : GL I ℚ :=
  ⟨Matrix.diagonal d, Matrix.diagonal (fun i => (d i)⁻¹),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact d_mul i,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact d_mul' i⟩

theorem g_val : ((g : GL I ℚ) : Matrix I I ℚ) = Matrix.diagonal d := rfl
theorem g_inv_val : ((g⁻¹ : GL I ℚ) : Matrix I I ℚ) = Matrix.diagonal (fun i => (d i)⁻¹) := rfl

def G₂ : Subgroup Sp4 := (((MulAut.conj g).toMonoidHom).comp ψ).range.comap ψ

theorem mem_G₂ (B : Sp4) : B ∈ G₂ ↔ ∃ A ∈ (⊤ : Subgroup Sp4), toQ (B : Matrix _ _ ℤ) =
    (g : Matrix _ _ ℚ) * toQ (A : Matrix _ _ ℤ) * ((g⁻¹ : GL I ℚ) : Matrix _ _ ℚ) := by
  simp only [G₂, Subgroup.mem_comap, MonoidHom.mem_range, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.mem_top, true_and]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    have := congrArg Units.val hA
    rw [Units.val_mul, Units.val_mul, ψ_val, ψ_val] at this
    exact this.symm
  · rintro ⟨A, hA⟩
    refine ⟨A, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, ψ_val, ψ_val]
    exact hA.symm

def Jm : Sp4 := ⟨Matrix.J (Fin 2) ℤ, SymplecticGroup.J_mem (Fin 2) ℤ⟩

theorem J_not_mem : Jm ∉ G₂ := by
  rw [mem_G₂]
  rintro ⟨A, -, hA⟩
  have h2 : ((g⁻¹ : GL I ℚ) : Matrix I I ℚ) * toQ (Jm : Matrix I I ℤ) * (g : Matrix I I ℚ) =
      toQ (A : Matrix I I ℤ) := by
    rw [hA]; simp [mul_assoc]
  rw [g_inv_val, g_val] at h2
  have h3 := congrFun (congrFun h2 (Sum.inl 0)) (Sum.inr 0)
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h3
  have e1 : toQ (Jm : Matrix I I ℤ) (Sum.inl 0) (Sum.inr 0) = -1 := by
    simp [toQ, Jm, Matrix.J]
  have e2 : toQ (A : Matrix I I ℤ) (Sum.inl 0) (Sum.inr 0) =
      (((A : Matrix I I ℤ) (Sum.inl 0) (Sum.inr 0) : ℤ) : ℚ) := by
    simp [toQ]
  rw [e1, e2] at h3
  simp [d] at h3
  have h4 : ((2 * (A : Matrix I I ℤ) (Sum.inl 0) (Sum.inr 0) : ℤ) : ℚ) = ((-1 : ℤ) : ℚ) := by
    push_cast; linarith
  have h5 := Int.cast_injective h4
  omega

end OMA.P413482

open OMA.S_mo_413482 OMA.P413482 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413482.main) := by
  intro hmain
  have h := hmain ⊤ G₂ g (fun B => mem_G₂ B)
  rw [Subgroup.index_top] at h
  have htop : G₂ = ⊤ := Subgroup.index_eq_one.1 h.symm
  exact J_not_mem (htop ▸ Subgroup.mem_top Jm)
