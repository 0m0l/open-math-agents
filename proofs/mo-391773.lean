import OMAStatements.S_mo_391773
import Mathlib

/-!
Proof for MathOverflow 391773. Write `L = k[x] / m`, `K` for the algebraic closure of `k` and
`B = K ⊗ k[x]`.

1. Right exactness of the tensor product (`Algebra.TensorProduct.tensorQuotientEquiv`) gives
   `K ⊗ L ≃ B / m B`, sending `a ⊗ [f]` to `[a ⊗ f]`.
2. `m B ≤ overIdeal`: every maximal ideal of `B` contracting to `m` contains `m B`.
3. `overIdeal ≤ m B`: every maximal ideal of `K ⊗ L` pulls back to a maximal ideal of `B` whose
   contraction contains `m`, hence equals `m`. So an element of `overIdeal` maps into the Jacobson
   radical of `K ⊗ L`. This ring is finite over `K`, hence Artinian, so its Jacobson radical is
   its nilradical; it is reduced because `L / k` is separable (formally unramified, a property
   stable under base change). Hence the element maps to zero, i.e. lies in `m B`.
-/

namespace OMA.P391773
open OMA.S_mo_391773
open scoped TensorProduct

variable (k : Type*) [Field k] (n : ℕ) (m : Ideal (Poly k n)) [m.IsMaximal]

noncomputable def ι : Poly k n →ₐ[k] BasePoly k n :=
  Algebra.TensorProduct.includeRight (R := k) (A := AlgebraicClosure k)

lemma map_le : m.map (ι k n) ≤ overIdeal k n m := by
  unfold overIdeal
  refine le_sInf ?_
  rintro M ⟨-, hM⟩
  rw [Ideal.map_le_iff_le_comap]
  exact le_of_eq hM.symm

lemma red [FiniteDimensional k (Poly k n ⧸ m)] [Algebra.IsSeparable k (Poly k n ⧸ m)] :
    IsReduced (AlgebraicClosure k ⊗[k] (Poly k n ⧸ m)) := by
  letI : Field (Poly k n ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FormallyUnramified k (Poly k n ⧸ m) :=
    Algebra.FormallyUnramified.of_isSeparable k (Poly k n ⧸ m)
  have : Algebra.FormallyUnramified (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] (Poly k n ⧸ m)) :=
    inferInstance
  have : Module.Finite (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] (Poly k n ⧸ m)) :=
    inferInstance
  exact Algebra.FormallyUnramified.isReduced_of_field (AlgebraicClosure k)
    (AlgebraicClosure k ⊗[k] (Poly k n ⧸ m))

lemma art [FiniteDimensional k (Poly k n ⧸ m)] :
    IsArtinianRing (AlgebraicClosure k ⊗[k] (Poly k n ⧸ m)) :=
  IsArtinianRing.of_finite (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] (Poly k n ⧸ m))

noncomputable def e0 : AlgebraicClosure k ⊗[k] (Poly k n ⧸ m) ≃ₐ[AlgebraicClosure k]
    (BasePoly k n ⧸ m.map (ι k n)) :=
  Algebra.TensorProduct.tensorQuotientEquiv (R := k) (AlgebraicClosure k) (Poly k n)
    (AlgebraicClosure k) m

lemma le_map [FiniteDimensional k (Poly k n ⧸ m)] [Algebra.IsSeparable k (Poly k n ⧸ m)] :
    overIdeal k n m ≤ m.map (ι k n) := by
  haveI := red k n m
  haveI := art k n m
  let φ : BasePoly k n →+* AlgebraicClosure k ⊗[k] (Poly k n ⧸ m) :=
    (e0 k n m).symm.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk (m.map (ι k n)))
  have hsurj : Function.Surjective φ :=
    (e0 k n m).symm.surjective.comp Ideal.Quotient.mk_surjective
  intro r hr
  have hr' : ∀ M : Ideal (BasePoly k n), M.IsMaximal →
      M.comap (Algebra.TensorProduct.includeRight (R := k)
        (A := AlgebraicClosure k)).toRingHom = m → r ∈ M := by
    intro M hM hc
    unfold overIdeal at hr
    exact (Submodule.mem_sInf.mp hr) M ⟨hM, hc⟩
  have h1 : φ r ∈ (⊥ : Ideal (AlgebraicClosure k ⊗[k] (Poly k n ⧸ m))).jacobson := by
    rw [Ideal.jacobson, Submodule.mem_sInf]
    rintro N ⟨-, hN⟩
    have hM : (Ideal.comap φ N).IsMaximal := Ideal.comap_isMaximal_of_surjective φ hsurj
    have hle : m ≤ (Ideal.comap φ N).comap (Algebra.TensorProduct.includeRight (R := k)
        (A := AlgebraicClosure k)).toRingHom := by
      intro t ht
      simp only [Ideal.mem_comap]
      have : Ideal.Quotient.mk (m.map (ι k n)) (ι k n t) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ht)
      have h0 : φ ((Algebra.TensorProduct.includeRight (R := k)
          (A := AlgebraicClosure k)).toRingHom t) = 0 := by
        change (e0 k n m).symm (Ideal.Quotient.mk (m.map (ι k n)) (ι k n t)) = 0
        rw [this, map_zero]
      rw [h0]; exact N.zero_mem
    have hc := Ideal.IsMaximal.eq_of_le ‹m.IsMaximal› (Ideal.IsPrime.comap _ (hK := hM.isPrime)).ne_top hle
    exact hr' _ hM hc.symm
  have hj := IsArtinianRing.jacobson_eq_radical (R := AlgebraicClosure k ⊗[k] (Poly k n ⧸ m)) ⊥
  have h1 : φ r ∈ (⊥ : Ideal (AlgebraicClosure k ⊗[k] (Poly k n ⧸ m))).radical := by
    rw [← hj]; exact h1
  rw [Ideal.mem_radical_iff] at h1
  obtain ⟨j, hj⟩ := h1
  have h2 : φ r = 0 := IsReduced.eq_zero _ ⟨j, by simpa using hj⟩
  have h3 : Ideal.Quotient.mk (m.map (ι k n)) r = 0 := by
    have : (e0 k n m).symm (Ideal.Quotient.mk (m.map (ι k n)) r) = 0 := h2
    simpa using this
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3

theorem sol : ∀ (k : Type*) [Field k] (n : ℕ) (m : Ideal (Poly k n)) [m.IsMaximal]
    [FiniteDimensional k (Poly k n ⧸ m)] [Algebra.IsSeparable k (Poly k n ⧸ m)],
    ∃ e : AlgebraicClosure k ⊗[k] (Poly k n ⧸ m) ≃ₐ[AlgebraicClosure k]
        (BasePoly k n ⧸ overIdeal k n m),
      ∀ (a : AlgebraicClosure k) (f : Poly k n),
        e (a ⊗ₜ[k] Ideal.Quotient.mk m f) = Ideal.Quotient.mk _ (a ⊗ₜ[k] f) := by
  intro k _ n m _ _ _
  have hEq : m.map (ι k n) = overIdeal k n m := le_antisymm (map_le k n m) (le_map k n m)
  refine ⟨(e0 k n m).trans (Ideal.quotientEquivAlgOfEq (AlgebraicClosure k) hEq), ?_⟩
  intro a f
  rfl

end OMA.P391773

theorem OMA.solution : type_of% @OMA.S_mo_391773.main := OMA.P391773.sol
