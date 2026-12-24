import OMAStatements.S_mo_368001
import Mathlib

namespace OMA.P_mo_368001

theorem powP {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) (ρ : FreeGroup (Fin n) →* (ℝ ≃o ℝ))
    (h : ℝ ≃o ℝ) (base : ∀ x, ρ (φ x) = h * ρ x * h⁻¹) :
    ∀ k : ℤ, ∀ x, ρ ((φ ^ k) x) = h ^ k * ρ x * (h ^ k)⁻¹ := by
  intro k
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [zpow_add_one, zpow_add_one, MulAut.mul_apply, ih, base]
    group
  | pred k ih =>
    intro x
    have base' : ∀ y, ρ (φ⁻¹ y) = h⁻¹ * ρ y * h := by
      intro y
      have := base (φ⁻¹ y)
      rw [MulAut.apply_inv_self] at this
      rw [this]; group
    rw [zpow_sub_one, zpow_sub_one, MulAut.mul_apply, ih, base']
    group

end OMA.P_mo_368001

open OMA.P_mo_368001 in
theorem OMA.solution : type_of% @OMA.S_mo_368001.main := by
  intro n φ ρ _
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ (SemidirectProduct.inr (Multiplicative.ofAdd 1)), fun i => ?_⟩
    have e := SemidirectProduct.inl_aut (φ := OMA.S_mo_368001.cyclicAction φ)
      (Multiplicative.ofAdd (1 : ℤ)) (FreeGroup.of i)
    have hφ : (OMA.S_mo_368001.cyclicAction φ) (Multiplicative.ofAdd (1 : ℤ)) = φ := by
      simp [OMA.S_mo_368001.cyclicAction]
    rw [hφ] at e
    have := congrArg σ e
    rw [map_mul, map_mul, map_inv] at this
    have h1 : ∀ x, σ (SemidirectProduct.inl x) = ρ x := fun x => by
      rw [← hσ]; rfl
    rw [h1, h1] at this
    rw [this]; simp
  · rintro ⟨h, hh⟩
    have base : ∀ x, ρ (φ x) = h * ρ x * h⁻¹ := by
      have : ρ.comp φ.toMonoidHom = (MulAut.conj h).toMonoidHom.comp ρ := by
        apply FreeGroup.ext_hom
        intro i
        simp [hh i]
      intro x
      have := DFunLike.congr_fun this x
      simpa using this
    refine ⟨SemidirectProduct.lift ρ (zpowersHom _ h) ?_, SemidirectProduct.lift_comp_inl _ _ _⟩
    intro g
    ext x
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    have : (OMA.S_mo_368001.cyclicAction φ) g = φ ^ (Multiplicative.toAdd g) := by
      simp [OMA.S_mo_368001.cyclicAction]
    rw [this, powP φ ρ h base]
    simp
