import OMAStatements.S_mo_201589
import Mathlib

namespace OMAX201589
open Polynomial

abbrev R := Polynomial ℂ

noncomputable def S : Subalgebra R (R × R) where
  carrier := {p | p.1.eval 0 = p.2.eval 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_mul, Prod.snd_mul, eval_mul] at *
    rw [ha, hb]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, eval_add] at *
    rw [ha, hb]
  algebraMap_mem' := by
    intro r
    simp [Prod.algebraMap_apply]

abbrev A := ↥S

lemma val_inj : Function.Injective (S.val : A → R × R) := Subtype.val_injective

instance : NoZeroSMulDivisors R A := by
  constructor
  intro c x hcx
  by_contra hne
  push_neg at hne
  apply hne.2
  have h1 := congrArg (fun y : A => (y : R × R).1) hcx
  have h2 := congrArg (fun y : A => (y : R × R).2) hcx
  simp only [Subalgebra.coe_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, hne.1, false_or] at h1 h2
  exact Subtype.ext (Prod.ext h1 h2)

instance : Module.Finite R A :=
  Module.Finite.of_injective (S.val.toLinearMap) val_inj

instance : Module.Free R A := Module.free_of_finite_type_torsion_free'

noncomputable def φ1 : A →ₐ[R] R := (AlgHom.snd R R R).comp S.val
noncomputable def φ2 : A →ₐ[R] R := (AlgHom.fst R R R).comp S.val

lemma surj (φ : A →ₐ[R] R) : Function.Surjective φ :=
  fun r => ⟨algebraMap R A r, by simp⟩

lemma quot_free (φ : A →ₐ[R] R) : Module.Free R (A ⧸ RingHom.ker φ) :=
  Module.Free.of_equiv (Ideal.quotientKerAlgEquivOfSurjective (surj φ)).toLinearEquiv.symm

lemma quot_inj (φ : A →ₐ[R] R) :
    Function.Injective (algebraMap R (A ⧸ RingHom.ker φ)) := by
  intro a b h
  have := congrArg (Ideal.quotientKerAlgEquivOfSurjective (surj φ)) h
  simpa [AlgEquiv.commutes] using this


lemma hIJ : RingHom.ker φ1 ⊓ RingHom.ker φ2 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_inf] at hx
  obtain ⟨h1, h2⟩ := hx
  rw [RingHom.mem_ker] at h1 h2
  rw [Ideal.mem_bot]
  apply Subtype.ext
  exact Prod.ext h2 h1

lemma hinjA : Function.Injective (algebraMap R A) := by
  intro a b hab
  have := congrArg φ2 hab
  simpa using this

lemma hX : algebraMap R A X ∈ RingHom.ker φ1 ⊔ RingHom.ker φ2 := by
  rw [Submodule.mem_sup]
  refine ⟨⟨(X, 0), show eval 0 (X:R) = eval 0 (0:R) by simp⟩, ?_, ⟨(0, X), show eval 0 (0:R) = eval 0 (X:R) by simp⟩, ?_, ?_⟩
  · rw [RingHom.mem_ker]; rfl
  · rw [RingHom.mem_ker]; rfl
  · apply Subtype.ext
    simp [Prod.algebraMap_apply]

lemma hK : RingHom.ker φ1 ⊔ RingHom.ker φ2 ≤
    RingHom.ker ((Polynomial.evalRingHom (0:ℂ)).comp (φ2 : A →+* R)) := by
  apply sup_le
  · intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    have h2 : (x : R × R).1.eval 0 = (x : R × R).2.eval 0 := x.2
    have hx' : (x : R × R).2 = 0 := hx
    show (x : R × R).1.eval 0 = 0
    rw [h2, hx']; simp
  · intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    have hx' : (x : R × R).1 = 0 := hx
    show (x : R × R).1.eval 0 = 0
    rw [hx']; simp

lemma htf (Q : Type) [CommRing Q] [Algebra R Q] [Module.Flat R Q] : NoZeroSMulDivisors R Q := by
  first
  | infer_instance
  | exact ⟨fun {c x} hcx => by
      by_contra hne
      push_neg at hne
      exact hne.2 ((Module.Flat.isSMulRegular_of_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hne.1)) (by simp only [hcx, smul_zero]))⟩

end OMAX201589

open OMAX201589 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201589.main) := by
  intro h
  have hf1 := quot_free φ1
  have hf2 := quot_free φ2
  have hQ := h A (RingHom.ker φ1) (RingHom.ker φ2) hinjA hIJ (quot_inj φ1) (quot_inj φ2)
    inferInstance inferInstance ⟨X, X_ne_zero, hX⟩
  clear h
  have := htf (A ⧸ (RingHom.ker φ1 ⊔ RingHom.ker φ2))
  have h0 : (X : R) • (1 : A ⧸ (RingHom.ker φ1 ⊔ RingHom.ker φ2)) = 0 := by
    rw [Algebra.smul_def, mul_one, ← Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hX
  rcases smul_eq_zero.mp h0 with h1 | h1
  · exact X_ne_zero h1
  · rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem] at h1
    have := hK h1
    rw [RingHom.mem_ker] at this
    simp at this
