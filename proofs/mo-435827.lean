import OMAStatements.S_mo_435827
import Mathlib

namespace OMA.MO435827

open OMA.S_mo_435827

open OMA.S_mo_435827

open TensorProduct
theorem main' : 
    (∀ (ℓ : ℕ) (A : Type) [AddCommGroup A],
      (∀ a : A, ∃ b : A, ℓ • b = a) →
      ∀ (n : ℕ) (z : A ⊗[ℤ] ZMod (ℓ ^ n)), z = 0) ∧
    (∀ (ℓ : ℕ) (M : Type) [AddCommGroup M],
      (∀ (x : M) (n : ℕ), (ℓ ^ n) • x = 0 →
        LocalizedModule.mk x (1 : Submonoid.powers (ℓ : ℤ)) = 0) ∧
      (∀ (N : Type) [AddCommGroup N] (f : M →+ N),
        Function.Bijective (fun y : N => (ℓ : ℤ) • y) →
        ∃! g : LocalizedModule (Submonoid.powers (ℓ : ℤ)) M →+ N,
          ∀ x : M, g (LocalizedModule.mk x (1 : Submonoid.powers (ℓ : ℤ))) = f x))
    := by
  refine ⟨fun ℓ A _ hdiv n z => ?_, fun ℓ M _ => ⟨fun x n hx => ?_, fun N _ f hbij => ?_⟩⟩
  · have hpow : ∀ (m : ℕ) (a : A), ∃ b : A, (ℓ ^ m) • b = a := by
      intro m
      induction m with
      | zero => exact fun a => ⟨a, by rw [pow_zero, one_smul]⟩
      | succ m ih =>
        intro a
        obtain ⟨b, hb⟩ := ih a
        obtain ⟨c, hc⟩ := hdiv b
        exact ⟨c, by rw [pow_succ, mul_smul, hc, hb]⟩
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a c =>
      obtain ⟨b, rfl⟩ := hpow n a
      rw [← natCast_zsmul, TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  · rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (ℓ : ℤ)), LocalizedModule.mk_eq]
    refine ⟨⟨(ℓ : ℤ) ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩, ?_⟩
    show ((ℓ : ℤ) ^ n) • ((1 : ℤ) • x) = ((ℓ : ℤ) ^ n) • ((1 : ℤ) • (0 : M))
    rw [one_smul, one_smul, smul_zero, ← Nat.cast_pow, natCast_zsmul]
    exact hx
  · have hu : ∀ s : Submonoid.powers (ℓ : ℤ), IsUnit (algebraMap ℤ (Module.End ℤ N) s) := by
      intro s
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
      rw [← hk, map_pow]
      refine IsUnit.pow k ?_
      rw [Module.End.isUnit_iff]
      exact hbij
    refine ⟨(LocalizedModule.lift _ f.toIntLinearMap hu).toAddMonoidHom, fun x => ?_, fun g hg => ?_⟩
    · exact LocalizedModule.lift_mk_one _ f.toIntLinearMap hu x
    · have hl := LocalizedModule.lift_unique (Submonoid.powers (ℓ : ℤ)) f.toIntLinearMap hu
        (@LinearMap.mk _ _ _ _ _ _ _ _ _ OreLocalization.instModuleOfIsScalarTower _ ⟨g, g.map_add⟩ fun r y =>
          (congrArg g (int_smul_eq_zsmul OreLocalization.instModuleOfIsScalarTower r y)).trans (map_zsmul g r y))
        (DFunLike.ext _ _ fun x => hg x)
      exact AddMonoidHom.ext fun y => (DFunLike.congr_fun hl y).symm

end OMA.MO435827

theorem OMA.solution : type_of% @OMA.S_mo_435827.main := by
  exact OMA.MO435827.main'
