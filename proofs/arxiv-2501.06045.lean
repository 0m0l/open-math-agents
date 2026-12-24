import OMAStatements.S_arxiv_2501_06045
import Mathlib

open TensorProduct Coalgebra in
theorem partL {k H C : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup C] [Module k C] [Coalgebra k C]
    (π : H →ₗc[k] C) (A : Submodule k H)
    (hA : ∀ x ∈ A, comul (R := k) x ∈ LinearMap.range (A.subtype.rTensor H)) :
    (∀ x ∈ A, π.toLinearMap.rTensor H (comul x) = π 1 ⊗ₜ[k] x) ↔
      ∀ x ∈ A, π x = counit (R := k) x • π 1 := by
  constructor
  · intro hL a ha
    have := congrArg (fun t => TensorProduct.rid k C (LinearMap.lTensor C (counit (R := k) (A := H)) t)) (hL a ha)
    rw [← LinearMap.comp_apply (LinearMap.lTensor C counit), LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul] at this
    simpa using this
  · intro hx a ha
    obtain ⟨y, hy⟩ := hA a ha
    rw [← hy, ← LinearMap.comp_apply (LinearMap.rTensor H π.toLinearMap), ← LinearMap.rTensor_comp]
    have hφ : π.toLinearMap ∘ₗ A.subtype =
        (LinearMap.toSpanSingleton k C (π 1)) ∘ₗ ((counit (R := k) (A := H)) ∘ₗ A.subtype) := by
      ext ⟨z, hz⟩; simp [hx z hz]
    rw [hφ, LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.rTensor_comp, LinearMap.comp_apply,
      hy, Coalgebra.rTensor_counit_comul]
    simp

open TensorProduct Coalgebra in
theorem partR {k H C : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup C] [Module k C] [Coalgebra k C]
    (π : H →ₗc[k] C) (B : Submodule k H)
    (hB : ∀ x ∈ B, comul (R := k) x ∈ LinearMap.range (B.subtype.lTensor H)) :
    (∀ x ∈ B, π.toLinearMap.lTensor H (comul x) = x ⊗ₜ[k] π 1) ↔
      ∀ x ∈ B, π x = counit (R := k) x • π 1 := by
  constructor
  · intro hR a ha
    have := congrArg (fun t => TensorProduct.lid k C (LinearMap.rTensor C (counit (R := k) (A := H)) t)) (hR a ha)
    rw [← LinearMap.comp_apply (LinearMap.rTensor C counit), LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul] at this
    simpa using this
  · intro hx a ha
    obtain ⟨y, hy⟩ := hB a ha
    rw [← hy, ← LinearMap.comp_apply (LinearMap.lTensor H π.toLinearMap), ← LinearMap.lTensor_comp]
    have hφ : π.toLinearMap ∘ₗ B.subtype =
        (LinearMap.toSpanSingleton k C (π 1)) ∘ₗ ((counit (R := k) (A := H)) ∘ₗ B.subtype) := by
      ext ⟨z, hz⟩; simp [hx z hz]
    rw [hφ, LinearMap.lTensor_comp, LinearMap.comp_apply, LinearMap.lTensor_comp, LinearMap.comp_apply,
      hy, Coalgebra.lTensor_counit_comul]
    simp

open TensorProduct Coalgebra in
theorem partK {k H C : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup C] [Module k C] [Coalgebra k C]
    (π : H →ₗc[k] C) (A : Submodule k H) (h1 : (1 : H) ∈ A) :
    (∀ x ∈ A, π x = counit (R := k) x • π 1) ↔
      A ⊓ LinearMap.ker (counit (R := k) (A := H)) ≤ LinearMap.ker π.toLinearMap := by
  constructor
  · rintro h x ⟨hxA, hxk⟩
    have hk : counit (R := k) x = 0 := hxk
    show π.toLinearMap x = 0
    simp [h x hxA, hk]
  · intro h x hx
    have hy : x - counit (R := k) x • (1 : H) ∈ A ⊓ LinearMap.ker (counit (R := k) (A := H)) := by
      refine ⟨A.sub_mem hx (A.smul_mem _ h1), ?_⟩
      show counit (R := k) (x - counit (R := k) x • (1 : H)) = 0
      rw [map_sub, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, sub_self]
    have h2 : π.toLinearMap (x - counit (R := k) x • (1 : H)) = 0 := h hy
    have := h2
    rw [map_sub, map_smul] at this
    simpa [sub_eq_zero] using this

open TensorProduct Coalgebra in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045.main := by
  intro k H C _ _ _ _ _ _ _ π _ A B hA hB L R
  have e1 := partL π A hA
  have e2 := partR π B hB
  exact ⟨e1, e2, fun h1 => e1.trans (partK π A h1), fun h1 => e2.trans (partK π B h1)⟩
