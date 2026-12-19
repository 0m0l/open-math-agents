import OMAStatements.S_mo_323166
import Mathlib

open scoped DualNumber DirectSum in
open OMA.S_mo_323166 in
theorem OMA.solution : type_of% @OMA.S_mo_323166.main := by
  refine ⟨fun {K A} _ _ _ p => ?_, fun {K} _ M _ _ d hd => ?_⟩
  · have D1 : ∀ D : DerivationAt p, D.1 1 = 0 := by
      intro D
      have h := D.2 1 1
      simp only [mul_one, map_one, one_mul] at h
      linear_combination -h
    let L : DerivationAt p → (A →ₗ[K] DualNumber K) := fun D =>
      { toFun := fun a => TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (D.1 a)
        map_add' := fun a b => by ext <;> simp <;> ring
        map_smul' := fun c a => by ext <;> simp }
    have Lfst : ∀ D a, (L D a).fst = p a := by intro D a; simp [L]
    have Lsnd : ∀ D a, (L D a).snd = D.1 a := by intro D a; simp [L]
    refine ⟨{
      toFun := fun f => ⟨{ toFun := fun a => (f.1 a).snd, map_add' := by simp, map_smul' := by simp },
        fun a b => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, f.2, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          all_goals ring⟩
      invFun := fun D => ⟨AlgHom.ofLinearMap (L D)
        (by ext <;> simp [Lfst, Lsnd, D1 D])
        (fun a b => by
          ext
          · simp [Lfst]
          · simp only [Lsnd, Lfst, TrivSqZeroExt.snd_mul, D.2 a b, smul_eq_mul,
              MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
            all_goals ring), fun a => Lfst D a⟩
      left_inv := fun f => by
        apply Subtype.ext
        ext a
        · rw [f.2]; exact Lfst _ a
        · exact Lsnd _ a
      right_inv := fun D => by
        apply Subtype.ext
        ext a
        simp [Lsnd] }⟩
  · let e : Module.End K (DirectSum ℤ M) :=
      DirectSum.toModule K ℤ _ (fun i => (DirectSum.lof K ℤ M (i - 1)).comp (d i))
    have he : ∀ i (x : M i), e (DirectSum.lof K ℤ M i x) = DirectSum.lof K ℤ M (i - 1) (d i x) := by
      intro i x; simp [e]
    have hee : e * e = 0 := by
      apply DirectSum.linearMap_ext
      intro i
      ext x
      simp only [LinearMap.comp_apply, Module.End.mul_apply, he, hd, map_zero, LinearMap.zero_apply]
    let ρ := DualNumber.lift ⟨(Algebra.ofId K _, e), hee, fun a => Algebra.commutes' _ _ |>.symm⟩
    refine ⟨ρ, fun i x => ?_, fun ρ' h => ?_⟩
    · simp only [ρ, DualNumber.lift_apply_eps]; exact he i x
    · apply DualNumber.algHom_ext
      simp only [ρ, DualNumber.lift_apply_eps]
      apply DirectSum.linearMap_ext
      intro i
      ext x
      simp only [LinearMap.comp_apply, h i x, he]
