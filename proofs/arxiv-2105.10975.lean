import OMAStatements.S_arxiv_2105_10975

open scoped TensorProduct
open OMA.S_arxiv_2105_10975

namespace OMA_Helpers

theorem tensorCase {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (u : A) (hu : u * u = u) :
    let I := Ideal.span {u}
    (algebraMap A B u = 1 → ∃ f : I ⊗[A] B ≃+ B,
      ∀ (x : I) (r : B), f (x ⊗ₜ[A] r) = algebraMap A B x.val * r) ∧
    (algebraMap A B u = 0 → Subsingleton (I ⊗[A] B)) := by
  intro I
  let v : I := ⟨u, Ideal.subset_span (Set.mem_singleton u)⟩
  have fixx (x : I) : x.val * u = x.val := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp x.property
    rw [ha, mul_right_comm, hu]
  let f : I ⊗[A] B →ₗ[A] B :=
    (TensorProduct.lid A B).toLinearMap.comp (I.subtype.rTensor B)
  have hf (x : I) (r : B) : f (x ⊗ₜ[A] r) = algebraMap A B x.val * r := by
    simp [f, Algebra.smul_def]
  have hinv (z : I ⊗[A] B) : v ⊗ₜ[A] f z = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul x r =>
      have h : x.val • v = x := Subtype.ext (fixx x)
      rw [hf, ← Algebra.smul_def, ← TensorProduct.smul_tmul, h]
  constructor
  · intro h
    refine ⟨{ toFun := f, invFun := fun r => v ⊗ₜ[A] r, left_inv := hinv,
              right_inv := ?_, map_add' := map_add f }, hf⟩
    intro r
    rw [hf, show v.val = u from rfl, h, one_mul]
  · intro h
    have hz (z : I ⊗[A] B) : z = 0 := by
      have hv : u • v = v := Subtype.ext hu
      rw [← hinv z, ← hv, TensorProduct.smul_tmul, Algebra.smul_def, h,
        zero_mul, TensorProduct.tmul_zero]
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem quotientCase (p n : ℕ) {R T : Type} [CommRing R] [AddCommGroup T]
    [Module R T] (e : R ≃ₗ[R] T) :
    ∃ q : Rmod p n R ≃+ Tmod p n R T,
      (∀ s r, q (s * r) = smulMod p n R T s (q r)) ∧
      q 1 = Submodule.Quotient.mk (e 1) := by
  let I := Ideal.span {(p : R) ^ n}
  have hm : Submodule.map e.toLinearMap I = I • (⊤ : Submodule R T) := by
    rw [← LinearMap.range_eq_top.mpr (show Function.Surjective e.toLinearMap from e.surjective),
      ← Submodule.map_top,
      ← Submodule.map_smul'']
    exact congrArg (Submodule.map e.toLinearMap) (Ideal.mul_top I).symm
  let q := Submodule.Quotient.equiv I _ e hm
  refine ⟨q.toAddEquiv, ?_, rfl⟩
  intro s r
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
  change Submodule.Quotient.mk (e (a * b)) = Submodule.Quotient.mk (a • e b)
  rw [← map_smul, smul_eq_mul]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_10975.main := by
  intro p hp n G hG hfin GK hGK res R hR hA T hT hM eT χ χG ε hχ hε alg I
  obtain ⟨hpos, hzero⟩ := OMA_Helpers.tensorCase (B := Rmod p n R) ε hε
  refine ⟨fun h => ?_, hzero⟩
  obtain ⟨f, hf⟩ := hpos h
  obtain ⟨q, hq, h1⟩ := OMA_Helpers.quotientCase p n eT
  let φ := charRingHom p n χG
  let e := f.trans q
  have he (x : I) (r : Rmod p n R) : e (x ⊗ₜ[MonoidAlgebra ℤ_[p] G] r) =
      q (φ x.val * r) := by
    exact congrArg q (hf x r)
  have hg (σ : GK) (x : I) :
      φ (gActionEps p res ε σ x).val = (χ σ : Rmod p n R) * φ x.val := by
    unfold gActionEps
    rw [map_mul]
    congr 1
    simp [φ, charRingHom, MonoidAlgebra.lift_single, hχ]
  let v : I := ⟨ε, Ideal.subset_span (Set.mem_singleton ε)⟩
  have hv : φ v.val = 1 := h
  let tw : I →+ Tmod p n R T :=
    q.toAddMonoidHom.comp (φ.toAddMonoidHom.comp I.subtype.toAddMonoidHom)
  have ht (x : I) : tw x = q (φ x.val) := rfl
  refine ⟨e, ?_, ?_, ?_, tw, ?_, ?_, ?_, ?_, ?_⟩
  · intro s r x
    rw [he, he, ← hq, mul_left_comm]
  · intro σ x r
    rw [he, he, hg, mul_assoc, hq]
  · rw [he, hv, one_mul, h1]
  · intro a x
    rw [ht, ht, ← hq]
    change q (φ (a • x.val)) = _
    simp [φ, charRingHom, Algebra.smul_def]
  · intro x
    rw [he, mul_one, ht]
  · intro σ x
    rw [ht, ht, hg, hq]
  · intro t
    obtain ⟨r, rfl⟩ := q.surjective t
    refine ⟨r, ?_⟩
    rw [ht, hv, ← hq, mul_one]
  · rw [ht, hv, h1]
