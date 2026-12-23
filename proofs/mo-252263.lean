import OMAStatements.S_mo_252263
import Mathlib

namespace OMA.Aux252263

open scoped TensorProduct

universe u v w

theorem embed {k : Type u} {A : Type v} {K : Type w} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] [IsSimpleRing A]
    [Field K] [Algebra k K] [FiniteDimensional k K] (n : ℕ)
    (hA : Module.finrank k A = n ^ 2) (hK : Module.finrank k K = n)
    (φ : (K ⊗[k] A) ≃ₐ[K] Matrix (Fin n) (Fin n) K) : Nonempty (K →ₐ[k] A) := by
  classical
  let ψ : A →ₐ[k] Matrix (Fin n) (Fin n) K :=
    (φ.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight
  let ρ : A →+* Module.End K (Fin n → K) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] _).toRingEquiv.toRingHom.comp
      ψ.toRingHom
  letI : Module A (Fin n → K) := Module.compHom (Fin n → K) ρ
  have hact : ∀ (a : A) (x : Fin n → K), a • x = (ψ a).mulVec x := fun a x => rfl
  haveI : IsScalarTower k A (Fin n → K) := by
    refine ⟨fun c a x => ?_⟩
    rw [hact, hact, map_smul]
    ext i
    simp [Matrix.mulVec, dotProduct, Algebra.smul_def, mul_assoc]
    rw [Finset.mul_sum]
  haveI : SMulCommClass K A (Fin n → K) := by
    refine ⟨fun c a x => ?_⟩
    rw [hact, hact, Matrix.mulVec_smul]
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  haveI : Module.Finite A (Fin n → K) := Module.Finite.of_restrictScalars_finite k A _
  have hiso : IsIsotypic A ((Fin n → K) × A) := IsSimpleRing.isIsotypic A _
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule A ((Fin n → K) × A))
  rw [← isSimpleModule_iff_isAtom] at hS
  have hV := (hiso S).of_injective (LinearMap.inl A (Fin n → K) A) LinearMap.inl_injective
  have hAA := (hiso S).of_injective (LinearMap.inr A (Fin n → K) A) LinearMap.inr_injective
  obtain ⟨a, ⟨eV⟩⟩ := hV.linearEquiv_fun
  obtain ⟨b, ⟨eA⟩⟩ := hAA.linearEquiv_fun
  haveI : Module.Finite k S :=
    Module.Finite.of_injective ((S.subtype).restrictScalars k) Subtype.val_injective
  have dV := (eV.restrictScalars k).finrank_eq
  have dA := (eA.restrictScalars k).finrank_eq
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at dV
  rw [Module.finrank_pi_fintype, hA] at dA
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hK] at dV dA
  haveI : Nontrivial S := IsSimpleModule.nontrivial A S
  have hS0 : 0 < Module.finrank k S := Module.finrank_pos
  have hab : a = b := by
    have : a * Module.finrank k S = b * Module.finrank k S := by rw [← dV, ← dA]; ring
    exact Nat.eq_of_mul_eq_mul_right hS0 this
  subst hab
  let T : A ≃ₗ[A] (Fin n → K) := eA.trans eV.symm
  let r : K → A := fun c => T.symm (c • T 1)
  have hL : ∀ (c : K) (x : A), T.symm (c • T x) = x * r c := by
    intro c x
    have h1 : T x = x • T 1 := by rw [← T.map_smul, smul_eq_mul, mul_one]
    rw [h1, smul_comm c x (T 1), T.symm.map_smul]
    rfl
  refine ⟨AlgHom.mk { toFun := r, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ } ?_⟩
  · show T.symm ((1 : K) • T 1) = 1
    rw [one_smul, LinearEquiv.symm_apply_apply]
  · intro c c'
    show T.symm ((c * c') • T 1) = r c * r c'
    rw [mul_comm c c', mul_smul]
    have h2 : c • T 1 = T (T.symm (c • T 1)) := (LinearEquiv.apply_symm_apply _ _).symm
    rw [h2, hL]
  · show T.symm ((0 : K) • T 1) = 0
    rw [zero_smul, map_zero]
  · intro c c'
    show T.symm ((c + c') • T 1) = r c + r c'
    rw [add_smul, map_add]
  · intro t
    show T.symm ((algebraMap k K t) • T 1) = algebraMap k A t
    rw [algebraMap_smul, ← algebraMap_smul A t (T 1), ← T.map_smul, LinearEquiv.symm_apply_apply,
      smul_eq_mul, mul_one]

end OMA.Aux252263

universe u v w

theorem OMA.Wfix.aux252263 : type_of% @OMA.S_mo_252263.main.{u, v, w} := by
  intro k A K _ _ _ _ _ _ _ _ _ _ _ n hA hK hsplit
  exact ⟨K, inferInstance, inferInstance, inferInstance, hK, inferInstance, inferInstance,
    OMA.Aux252263.embed n hA hK hsplit.some, hsplit⟩

theorem OMA.solution : type_of% @OMA.S_mo_252263.main := @OMA.Wfix.aux252263
