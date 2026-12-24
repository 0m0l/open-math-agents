import OMAStatements.S_mo_463226
import Mathlib

open OMA.S_mo_463226

namespace OMA.P_mo_463226

noncomputable def psi (k a : ℕ) : FreeGroup (Fin k) →* Multiplicative (Fin a → ℤ) :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (fun _ => (1 : ℤ)))

noncomputable def shear (k a : ℕ) :
    MulAut (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) where
  toFun p := (p.1, p.2 * psi k a p.1)
  invFun p := (p.1, p.2 * (psi k a p.1)⁻¹)
  left_inv p := by simp
  right_inv p := by simp
  map_mul' p q := by
    refine Prod.ext rfl ?_
    show p.2 * q.2 * psi k a (p.1 * q.1) = p.2 * psi k a p.1 * (q.2 * psi k a q.1)
    rw [map_mul]
    exact mul_mul_mul_comm p.2 q.2 _ _

theorem shear_pow (k a : ℕ) (n : ℕ) (p : FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) :
    (shear k a ^ n) p = (p.1, p.2 * psi k a p.1 ^ n) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MulAut.mul_apply, ih]
    show (p.1, p.2 * psi k a p.1 * psi k a p.1 ^ n) = (p.1, p.2 * psi k a p.1 ^ (n + 1))
    rw [pow_succ', mul_assoc]

theorem conj_range_normal (X : Type) [Group X] :
    (MulAut.conj : X →* MulAut X).range.Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ g
  refine ⟨g x, ?_⟩
  ext y
  simp [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply]

end OMA.P_mo_463226

open OMA.P_mo_463226 in
theorem OMA.solution : type_of% @OMA.S_mo_463226.main := by
  intro k a hk ha hfin
  have := hfin
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero
      (H := outProd (FreeGroup (Fin k)) (Multiplicative (Fin a → ℤ))))
    (QuotientGroup.mk' (Inn _) (shear k a))
  rw [← map_pow] at hmem
  obtain ⟨φ, ⟨⟨α, β⟩, rfl⟩, hφ⟩ := hmem
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hφ
  have := conj_range_normal (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ))
  have hle : Inn (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) ≤
      (MulAut.conj : (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) →* _).range :=
    Subgroup.normalClosure_le_normal (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
  obtain ⟨x, hx⟩ := hle hφ
  have h2 := eq_inv_mul_iff_mul_eq.mp hx
  have L : ((prodAut _ _ (α, β) * MulAut.conj x) (FreeGroup.of (⟨0, hk⟩ : Fin k), (1 : Multiplicative (Fin a → ℤ)))).2 = 1 := by
    show β ((x * (FreeGroup.of (⟨0, hk⟩ : Fin k), (1 : Multiplicative (Fin a → ℤ))) * x⁻¹).2) = 1
    simp
  rw [h2, shear_pow] at L
  have h4 := congrArg (fun z : Multiplicative (Fin a → ℤ) => Multiplicative.toAdd z ⟨0, ha⟩) L
  simp [psi] at h4
  omega
