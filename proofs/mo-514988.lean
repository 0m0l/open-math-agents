import OMAStatements.S_mo_514988
import Mathlib

namespace OMA.Disproof
open CategoryTheory OMA.S_mo_514988
open scoped TensorProduct

universe u

lemma syz_of_proj {S : Type u} [Ring S] : ∀ (n : ℕ) (M : ModuleCat.{u} S),
    Module.Finite S M → Projective M → IsSyzygy n M
  | 0, _, _, _ => trivial
  | n+1, M, hf, hp => by
    refine ⟨M, ModuleCat.of S PUnit, 𝟙 M, 0, by simp, hf, hp, ?_, syz_of_proj n _ ?_ ?_⟩
    · refine { exact := ?_, mono_f := inferInstance, epi_g := ?_ }
      · rw [ShortComplex.moduleCat_exact_iff]
        intro x _
        exact ⟨x, rfl⟩
      · rw [ModuleCat.epi_iff_surjective]
        intro y
        exact ⟨0, Subsingleton.elim _ _⟩
    · infer_instance
    · infer_instance

abbrev R := ULift.{u} ℤ

instance : IsNoetherianRing R.{u} := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm

instance : IsNoetherianRing R.{u}ᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv R.{u} (RingEquiv.toOpposite R.{u})

lemma not_inj : ¬ Injective (ModuleCat.of R.{u} R.{u}) := by
  intro hI
  let f : ModuleCat.of R.{u} R.{u} ⟶ ModuleCat.of R.{u} R.{u} :=
    ModuleCat.ofHom ((2 : R.{u}) • LinearMap.id)
  have hm : Mono f := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    have : (2 : R.{u}) * a = 2 * b := hab
    have h2 := congrArg ULift.down this
    simp at h2
    exact h2
  have hg := Injective.comp_factorThru (𝟙 (ModuleCat.of R.{u} R.{u})) f
  have h1 := congrArg (fun φ => φ.hom (1 : R.{u})) hg
  have h3 : (Injective.factorThru (𝟙 (ModuleCat.of R.{u} R.{u})) f).hom ((2 : R.{u}) • (1 : R.{u}))
      = 1 := h1
  rw [map_smul] at h3
  have h4 := congrArg ULift.down h3
  simp at h4
  omega

abbrev A := R.{u} ⊗[ℤ] R.{u}ᵐᵒᵖ

noncomputable abbrev M := regularBimodule R.{u}

def toM (m : R.{u}) : M.{u} := m
def ofM (m : M.{u}) : R.{u} := m

lemma smul_eq (x : R.{u}) (y : R.{u}ᵐᵒᵖ) (m : R.{u}) :
    (x ⊗ₜ[ℤ] y : A.{u}) • toM m = toM (x * m * y.unop) := by
  show x • y • m = _
  simp [mul_assoc]
  rfl

lemma op_eq (y : R.{u}ᵐᵒᵖ) : y = (y.unop.down : ℤ) • (1 : R.{u}ᵐᵒᵖ) := by
  apply MulOpposite.unop_injective
  apply ULift.ext
  simp

noncomputable def iMap : M.{u} →ₗ[A.{u}] A.{u} where
  toFun m := ofM m ⊗ₜ[ℤ] (1 : R.{u}ᵐᵒᵖ)
  map_add' a b := TensorProduct.add_tmul _ _ _
  map_smul' a m := by
    obtain ⟨m, rfl⟩ : ∃ r, toM r = m := ⟨ofM m, rfl⟩
    simp only [RingHom.id_apply]
    induction a using TensorProduct.induction_on with
    | zero =>
      rw [zero_smul A.{u} (toM m)]
      show (0 : R.{u}) ⊗ₜ[ℤ] (1 : R.{u}ᵐᵒᵖ) = (0 : A.{u}) * _
      rw [zero_mul]
      exact TensorProduct.zero_tmul _ _
    | tmul x y =>
      rw [smul_eq]
      show (x * m * y.unop) ⊗ₜ[ℤ] (1 : R.{u}ᵐᵒᵖ) = (x ⊗ₜ[ℤ] y) * (m ⊗ₜ[ℤ] (1 : R.{u}ᵐᵒᵖ))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      conv_rhs => rw [op_eq y, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1
      apply ULift.ext
      simp [mul_comm]
    | add a b ha hb =>
      rw [add_smul, add_smul, ← ha, ← hb]
      exact TensorProduct.add_tmul _ _ _

noncomputable def sMap : A.{u} →ₗ[A.{u}] M.{u} :=
  LinearMap.toSpanSingleton A.{u} M.{u} (toM 1)

lemma split : sMap.{u}.comp iMap.{u} = LinearMap.id := by
  ext m
  obtain ⟨m, rfl⟩ : ∃ r, toM r = m := ⟨ofM m, rfl⟩
  show ((m ⊗ₜ[ℤ] (1 : R.{u}ᵐᵒᵖ) : A.{u}) • toM 1) = toM m
  rw [smul_eq]
  simp

instance : Module.Projective A.{u} M.{u} := Module.Projective.of_split iMap sMap split

instance : Module.Finite A.{u} M.{u} :=
  Module.Finite.of_surjective sMap.{u} (fun m => ⟨iMap m, LinearMap.congr_fun split m⟩)

end OMA.Disproof

open OMA.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514988.main) := by
  intro h
  have key := (h R).1 (fun n _ => syz_of_proj n _ inferInstance inferInstance)
  exact not_inj key.1
