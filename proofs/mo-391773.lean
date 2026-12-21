import OMAStatements.S_mo_391773
import Mathlib

open scoped TensorProduct
open OMA.S_mo_391773

theorem OMA.solution : type_of% @OMA.S_mo_391773.main := by
  intro k _ n m hm hfd hsep
  letI : Field (Poly k n ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FormallyUnramified k (Poly k n ⧸ m) :=
    Algebra.FormallyUnramified.of_isSeparable k (Poly k n ⧸ m)
  haveI : IsReduced (AlgebraicClosure k ⊗[k] (Poly k n ⧸ m)) :=
    Algebra.FormallyUnramified.isReduced_of_field (AlgebraicClosure k) _
  haveI : IsArtinianRing (AlgebraicClosure k ⊗[k] (Poly k n ⧸ m)) :=
    IsArtinianRing.of_finite (AlgebraicClosure k) _
  -- the natural surjection
  let φ : BasePoly k n →ₐ[AlgebraicClosure k] AlgebraicClosure k ⊗[k] (Poly k n ⧸ m) :=
    Algebra.TensorProduct.map (AlgHom.id (AlgebraicClosure k) (AlgebraicClosure k))
      (Ideal.Quotient.mkₐ k m)
  let φk : BasePoly k n →ₐ[k] AlgebraicClosure k ⊗[k] (Poly k n ⧸ m) :=
    Algebra.TensorProduct.map (AlgHom.id k (AlgebraicClosure k)) (Ideal.Quotient.mkₐ k m)
  have hφt : ∀ (a : AlgebraicClosure k) (f : Poly k n),
      φ (a ⊗ₜ[k] f) = a ⊗ₜ[k] Ideal.Quotient.mk m f := by
    intro a f
    simp [φ]
  have hφk : ∀ x, φ x = φk x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a f => simp [φ, φk]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hφs : Function.Surjective φ :=
    Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
      (Ideal.Quotient.mkₐ_surjective k m)
  have hkerk : RingHom.ker φk = m.map (Algebra.TensorProduct.includeRight :
      Poly k n →ₐ[k] AlgebraicClosure k ⊗[k] Poly k n) := by
    have := Algebra.TensorProduct.lTensor_ker (A := AlgebraicClosure k)
      (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
    have hk : RingHom.ker (Ideal.Quotient.mkₐ k m) = m := by
      ext f
      rw [RingHom.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [hk] at this
    exact this
  have hJ : RingHom.ker φ = overIdeal k n m := by
    apply le_antisymm
    · apply le_sInf
      rintro M ⟨hM, hMc⟩
      intro x hx
      have hx' : x ∈ RingHom.ker φk := by
        rw [RingHom.mem_ker] at hx ⊢
        rw [← hφk]
        exact hx
      rw [hkerk] at hx'
      have hle : m.map (Algebra.TensorProduct.includeRight :
          Poly k n →ₐ[k] AlgebraicClosure k ⊗[k] Poly k n) ≤ M := by
        rw [Ideal.map_le_iff_le_comap]
        intro f hf
        rw [← hMc] at hf
        exact hf
      exact hle hx'
    · intro x hx
      rw [RingHom.mem_ker]
      have hjac : φ x ∈ Ideal.jacobson
          (⊥ : Ideal (AlgebraicClosure k ⊗[k] (Poly k n ⧸ m))) := by
        rw [Ideal.jacobson, Ideal.mem_sInf]
        rintro N ⟨-, hN⟩
        haveI := hN
        have hNmax : (N.comap φ).IsMaximal := Ideal.comap_isMaximal_of_surjective φ hφs
        have hc : (N.comap φ).comap (Algebra.TensorProduct.includeRight (R := k)
            (A := AlgebraicClosure k)).toRingHom = m := by
          symm
          apply hm.eq_of_le
          · exact Ideal.comap_ne_top _ hNmax.ne_top
          · intro f hf
            show φ ((1 : AlgebraicClosure k) ⊗ₜ[k] f) ∈ N
            rw [hφt, Ideal.Quotient.eq_zero_iff_mem.2 hf, TensorProduct.tmul_zero]
            exact N.zero_mem
        have hx2 : x ∈ N.comap φ := (Ideal.mem_sInf.1 hx) ⟨hNmax, hc⟩
        exact hx2
      rw [IsArtinianRing.jacobson_eq_radical] at hjac
      obtain ⟨j, hj⟩ := hjac
      exact IsNilpotent.eq_zero ⟨j, by simpa using hj⟩
  refine ⟨(Ideal.quotientKerAlgEquivOfSurjective hφs).symm.trans
    (Ideal.quotientEquivAlgOfEq (AlgebraicClosure k) hJ), fun a f => ?_⟩
  have h1 : (Ideal.quotientKerAlgEquivOfSurjective hφs).symm
      (a ⊗ₜ[k] Ideal.Quotient.mk m f) = Ideal.Quotient.mk _ (a ⊗ₜ[k] f) := by
    rw [← hφt]
    exact Ideal.quotientKerAlgEquivOfSurjective_symm_apply hφs _
  rw [AlgEquiv.trans_apply, h1]
  rfl
