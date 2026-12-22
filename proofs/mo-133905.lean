import OMAStatements.S_mo_133905

open OMA.S_mo_133905
open scoped TensorProduct Matrix
open Algebra Module

namespace OMA.P_mo_133905

set_option maxHeartbeats 800000 in
theorem unram {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (b : Basis (Fin 2) R S) (hb : IsUnit (Algebra.discr R b)) :
    Algebra.FormallyUnramified R S := by
  classical
  let : Module.Finite R S := Module.Finite.of_basis b
  let : Module.Free R S := Module.Free.of_basis b
  let M := Algebra.traceMatrix R b
  have hM : IsUnit M.det := hb
  let e := b.equivFun.trans (M.toLinearEquiv' (M.invertibleOfIsUnitDet hM))
  let d : Basis (Fin 2) R S := Basis.ofEquivFun e
  have hd (z : S) (i : Fin 2) : d.repr z i = Algebra.trace R S (z * b i) := by
    rw [Basis.ofEquivFun_repr_apply]
    change (Matrix.toLin' M (b.equivFun z)) i = _
    rw [Matrix.toLin'_apply]
    exact congrFun (Algebra.traceMatrix_of_basis_mulVec b z) i
  have hdual (z : S) (i : Fin 2) : b.repr z i = Algebra.trace R S (z * d i) := by
    have h : ∀ j, b.repr (b j) i = Algebra.trace R S (b j * d i) := by
      intro j
      rw [mul_comm (b j), ← hd, Basis.repr_self_apply, Basis.repr_self_apply]
      by_cases H : j = i
      · simp [H]
      · simp [H, Ne.symm H]
    calc
      _ = ∑ j, b.repr z j * b.repr (b j) i := by
        fin_cases i <;> simp [Fin.sum_univ_two]
      _ = ∑ j, b.repr z j * Algebra.trace R S (b j * d i) := by simp only [h]
      _ = ∑ j, Algebra.trace R S ((b.repr z j • b j) * d i) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
      _ = _ := by rw [← map_sum, ← Finset.sum_mul, b.sum_repr]
  have hsum : ∑ i, b i * d i = (1 : S) := by
    apply d.repr.injective
    ext j
    rw [hd, hd, one_mul, Finset.sum_mul, map_sum]
    rw [Algebra.trace_eq_matrix_trace b (b j), Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    change _ = Algebra.leftMulMatrix b (b j) i i
    rw [Algebra.leftMulMatrix_eq_repr_mul, hdual]
    congr 1
    simp [mul_assoc, mul_comm, mul_left_comm]
  apply Algebra.FormallyUnramified.iff_exists_tensorProduct.mpr
  refine ⟨∑ i, b i ⊗ₜ[R] d i, ?_, ?_⟩
  · intro s
    rw [sub_mul, sub_eq_zero, Finset.mul_sum, Finset.mul_sum]
    apply (b.tensorProduct d).repr.injective
    ext ⟨j,k⟩
    simp only [map_sum, TensorProduct.tmul_mul_tmul, one_mul, Basis.tensorProduct_repr_tmul_apply,
      Finsupp.finset_sum_apply, smul_eq_mul, Basis.repr_self_apply]
    simp [hd, hdual, mul_assoc, mul_comm, mul_left_comm]
  · simpa using hsum

end OMA.P_mo_133905

open OMA.P_mo_133905

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_133905.main := by
  classical
  intro p n hp hn A B _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ E
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let : Module.Free (ZMod (p ^ n)) A := Module.Free.of_basis a
  let : Module.Free (ZMod (p ^ n)) B := Module.Free.of_basis b
  let : Module.Finite (ZMod (p ^ n)) A := Module.Finite.of_basis a
  let : Module.Finite (ZMod (p ^ n)) B := Module.Finite.of_basis b
  have : Algebra.FormallyUnramified (ZMod (p ^ n)) A := unram a ha
  have : Algebra.FormallyUnramified (ZMod (p ^ n)) B := unram b hb
  have : Module.FinitePresentation (ZMod (p ^ n)) A := Module.finitePresentation_of_projective _ _
  have : Module.FinitePresentation (ZMod (p ^ n)) B := Module.finitePresentation_of_projective _ _
  have : Algebra.Etale (ZMod (p ^ n)) A := Algebra.Etale.of_formallyUnramified_of_flat
  have : Algebra.Etale (ZMod (p ^ n)) B := Algebra.Etale.of_formallyUnramified_of_flat
  let I : Ideal A := Ideal.span {(p : A)}
  let J : Ideal B := Ideal.span {(p : B)}
  have hpA : (p : A)^n = 0 := by
    have h : (p : (ZMod (p ^ n)))^n = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    simpa using congrArg (algebraMap (ZMod (p ^ n)) A) h
  have hpB : (p : B)^n = 0 := by
    have h : (p : (ZMod (p ^ n)))^n = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    simpa using congrArg (algebraMap (ZMod (p ^ n)) B) h
  have hI : IsNilpotent I := ⟨n, by simp [I, Ideal.span_singleton_pow, hpA]⟩
  have hJ : IsNilpotent J := ⟨n, by simp [J, Ideal.span_singleton_pow, hpB]⟩
  let E' : (A ⧸ I) ≃ₐ[(ZMod (p ^ n))] (B ⧸ J) := AlgEquiv.ofRingEquiv (f := E) (by
    intro r
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective r
    simp)
  let f := Algebra.FormallySmooth.lift J hJ (E'.toAlgHom.comp (Ideal.Quotient.mkₐ (ZMod (p ^ n)) I))
  let g := Algebra.FormallySmooth.lift I hI (E'.symm.toAlgHom.comp (Ideal.Quotient.mkₐ (ZMod (p ^ n)) J))
  have hf (x : A) : Ideal.Quotient.mk J (f x) = E' (Ideal.Quotient.mk I x) :=
    Algebra.FormallySmooth.mk_lift J hJ _ x
  have hg (x : B) : Ideal.Quotient.mk I (g x) = E'.symm (Ideal.Quotient.mk J x) :=
    Algebra.FormallySmooth.mk_lift I hI _ x
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply Algebra.FormallyUnramified.ext J hJ
    intro x
    change Ideal.Quotient.mk J (f (g x)) = Ideal.Quotient.mk J x
    rw [hf, hg, E'.apply_symm_apply]
  · apply Algebra.FormallyUnramified.ext I hI
    intro x
    change Ideal.Quotient.mk I (g (f x)) = Ideal.Quotient.mk I x
    rw [hg, hf, E'.symm_apply_apply]
