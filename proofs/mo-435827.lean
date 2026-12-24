import OMAStatements.S_mo_435827
import Mathlib.Data.ZMod.Basic

open TensorProduct

namespace Helpers

def linear {P Q : Type} [AddCommGroup P] [AddCommGroup Q] [Module ℤ P]
    (g : P →+ Q) : P →ₗ[ℤ] Q :=
  { g with
    map_smul' := by
      intro r x
      rw [RingHom.id_apply, ← (Int.cast_id (n := r)), Int.cast_smul_eq_zsmul, Int.cast_id]
      exact map_zsmul g r x }

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_435827.main := by
  constructor
  · intro ℓ A _ h n
    have div : ∀ a : A, ∃ b : A, (ℓ ^ n) • b = a := by
      induction n with
      | zero => intro a; exact ⟨a, by simp⟩
      | succ n ih =>
        intro a
        obtain ⟨b, rfl⟩ := h a
        obtain ⟨c, hc⟩ := ih b
        exact ⟨c, by rw [pow_succ', mul_smul, hc]⟩
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b =>
      obtain ⟨c, rfl⟩ := div a
      rw [← Nat.cast_smul_eq_nsmul ℤ, TensorProduct.smul_tmul,
        Nat.cast_smul_eq_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  · intro ℓ M _
    let S := Submonoid.powers (ℓ : ℤ)
    constructor
    · intro x n hx
      rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
      refine ⟨⟨(ℓ : ℤ) ^ n, n, rfl⟩, ?_⟩
      rw [one_smul, smul_zero, smul_zero]
      change (ℓ : ℤ) ^ n • x = 0
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hx]
    · intro N _ f hf
      have hu : IsUnit (algebraMap ℤ (Module.End ℤ N) (ℓ : ℤ)) :=
        (Module.End.isUnit_iff _).mpr hf
      have h : ∀ s : S, IsUnit (algebraMap ℤ (Module.End ℤ N) s) := by
        rintro ⟨_, n, rfl⟩
        exact (map_pow (algebraMap ℤ (Module.End ℤ N)) (ℓ : ℤ) n).symm ▸ hu.pow n
      refine ⟨(LocalizedModule.lift S f.toIntLinearMap h).toAddMonoidHom, ?_, ?_⟩
      · intro x
        exact DFunLike.congr_fun (LocalizedModule.lift_comp S f.toIntLinearMap h) x
      · intro g hg
        have he := LocalizedModule.lift_unique S f.toIntLinearMap h
          (@Helpers.linear _ _ _ _ OreLocalization.instModuleOfIsScalarTower g)
          (LinearMap.ext hg)
        exact congrArg LinearMap.toAddMonoidHom he.symm
