import OMAStatements.S_mo_300233
import Mathlib

open OMA.S_mo_300233 Polynomial

noncomputable def W19fs : MonoidAlgebra ℂ (Equiv.Perm (Fin 2)) :=
  MonoidAlgebra.single (Equiv.swap 0 1) 1

theorem W19f_ss : W19fs * W19fs = 1 := by
  rw [W19fs, MonoidAlgebra.single_mul_single, Equiv.swap_mul_self, one_mul,
    MonoidAlgebra.one_def]

theorem W19f_mulform (a b c d : ℂ) :
    (a • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin 2))) + b • W19fs) * (c • 1 + d • W19fs)
      = (a * c + b * d) • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin 2))) + (a * d + b * c) • W19fs := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, W19f_ss]
  module

noncomputable def W19fx : MonoidAlgebra ℂ (Equiv.Perm (Fin 2)) :=
  (1 / 2 : ℂ) • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin 2))) + (3 / 2 : ℂ) • W19fs

abbrev W19fCG : CommGroup (Equiv.Perm (Fin 2)) :=
  { Equiv.Perm.permGroup with mul_comm := by decide }

noncomputable abbrev W19fCR : CommRing (MonoidAlgebra ℂ (Equiv.Perm (Fin 2))) :=
  @MonoidAlgebra.commRing ℂ (Equiv.Perm (Fin 2)) _ W19fCG.toCommMonoid

theorem W19f_hx : (X ^ 2 - C (((2 : ℕ) : ℂ) - 1) * X - C ((2 : ℕ) : ℂ)).eval₂
    ((Algebra.ofId ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 2)))) : ℂ →+* _) W19fx = 0 := by
  simp only [eval₂_sub, eval₂_X_pow, eval₂_mul_X, eval₂_C]
  simp only [RingHom.coe_coe, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, pow_two]
  rw [W19fx, W19f_mulform, smul_mul_assoc, one_mul]
  push_cast
  module

noncomputable def W19ff : H0 2 →ₐ[ℂ] MonoidAlgebra ℂ (Equiv.Perm (Fin 2)) :=
  letI := W19fCR
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℂ _) W19fx W19f_hx

noncomputable def W19fu : H0 2 :=
  algebraMap ℂ (H0 2) (1 / 3) * (2 * AdjoinRoot.root _ - 1)

theorem W19f_hT : (AdjoinRoot.root (X ^ 2 - C (((2 : ℕ) : ℂ) - 1) * X - C ((2 : ℕ) : ℂ))) ^ 2
    - AdjoinRoot.root (X ^ 2 - C (((2 : ℕ) : ℂ) - 1) * X - C ((2 : ℕ) : ℂ)) - 2 = 0 := by
  have h := AdjoinRoot.aeval_eq (f := X ^ 2 - C (((2 : ℕ) : ℂ) - 1) * X - C ((2 : ℕ) : ℂ))
    (X ^ 2 - C (((2 : ℕ) : ℂ) - 1) * X - C ((2 : ℕ) : ℂ))
  rw [AdjoinRoot.mk_self] at h
  simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C] at h
  norm_num at h
  simp only [map_ofNat] at h
  norm_num at h
  exact h

theorem W19f_uu : W19fu * W19fu = 1 := by
  have h9 : algebraMap ℂ (H0 2) (1 / 3) * algebraMap ℂ (H0 2) (1 / 3) * 9 = 1 := by
    rw [← map_mul, show (9 : H0 2) = algebraMap ℂ (H0 2) 9 from (map_ofNat _ 9).symm, ← map_mul]
    norm_num
  rw [W19fu]
  linear_combination (4 * algebraMap ℂ (H0 2) (1 / 3) * algebraMap ℂ (H0 2) (1 / 3)) * W19f_hT
    + h9

theorem W19f_perm2 : ∀ g : Equiv.Perm (Fin 2), g = 1 ∨ g = Equiv.swap 0 1 := by decide

theorem W19f_swap_ne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide

open Classical in
noncomputable def W19fφ : Equiv.Perm (Fin 2) →* H0 2 where
  toFun g := if g = 1 then 1 else W19fu
  map_one' := if_pos rfl
  map_mul' := by
    intro a b
    rcases W19f_perm2 a with rfl | rfl <;> rcases W19f_perm2 b with rfl | rfl
    · simp
    · simp
    · simp
    · rw [Equiv.swap_mul_self, if_pos rfl, if_neg W19f_swap_ne, W19f_uu]

noncomputable def W19fg : MonoidAlgebra ℂ (Equiv.Perm (Fin 2)) →ₐ[ℂ] H0 2 :=
  MonoidAlgebra.lift ℂ (H0 2) (Equiv.Perm (Fin 2)) W19fφ

theorem W19f_froot : W19ff (AdjoinRoot.root _) = W19fx := by
  letI := W19fCR
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem W19f_gs : W19fg W19fs = W19fu := by
  rw [W19fg, W19fs, MonoidAlgebra.lift_single, one_smul]
  show (if Equiv.swap (0 : Fin 2) 1 = 1 then 1 else W19fu) = W19fu
  rw [if_neg W19f_swap_ne]

theorem W19f_h1 : W19ff.comp W19fg = AlgHom.id ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 2))) := by
  apply MonoidAlgebra.algHom_ext
  · intro m
    rcases W19f_perm2 m with rfl | rfl
    · rw [← MonoidAlgebra.one_def, map_one, map_one]
    · rw [AlgHom.comp_apply, AlgHom.id_apply]
      change W19ff (W19fg W19fs) = W19fs
      rw [W19f_gs, W19fu, map_mul, AlgHom.commutes, map_sub, map_mul, map_one, map_ofNat,
        W19f_froot, ← Algebra.smul_def, two_mul, W19fx]
      module
  · exact Subsingleton.elim _ _

theorem W19f_h2 : W19fg.comp W19ff = AlgHom.id ℂ (H0 2) := by
  apply AdjoinRoot.algHom_ext
  rw [AlgHom.comp_apply, W19f_froot, AlgHom.id_apply, W19fx, map_add, map_smul, map_smul, map_one,
    W19f_gs, W19fu]
  simp only [Algebra.smul_def, mul_one]
  have h3 : algebraMap ℂ (H0 2) (3 / 2) * algebraMap ℂ (H0 2) (1 / 3)
      = algebraMap ℂ (H0 2) (1 / 2) := by
    rw [← map_mul]; norm_num
  have h2' : algebraMap ℂ (H0 2) (1 / 2) * 2 = 1 := by
    rw [show (2 : H0 2) = algebraMap ℂ (H0 2) 2 from (map_ofNat _ 2).symm, ← map_mul]
    norm_num
  linear_combination (2 * AdjoinRoot.root (X ^ 2 - C (((2 : ℕ) : ℂ) - 1) * X - C ((2 : ℕ) : ℂ))
    - 1) * h3 + AdjoinRoot.root (X ^ 2 - C (((2 : ℕ) : ℂ) - 1) * X - C ((2 : ℕ) : ℂ)) * h2'

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300233.main) := by
  intro h
  exact (h 2 Nat.prime_two).false (AlgEquiv.ofAlgHom W19ff W19fg W19f_h1 W19f_h2)
