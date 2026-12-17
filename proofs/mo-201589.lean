import OMAStatements.S_mo_201589
import Mathlib

/-! Counterexample: R = C[t], A = R[x]/(x(x-t)), I = ker(x -> 0), J = ker(x -> t).
Then A/I and A/J are both R, I and J meet in 0, t lies in I + J, and A/(I+J) = C is torsion. -/

open Polynomial

namespace OMA.P201589

noncomputable def f : Polynomial (Polynomial ℂ) := X * (X - C X)

lemma f_monic : f.Monic := by
  unfold f; exact monic_X.mul (monic_X_sub_C _)

lemma f_natDegree : f.natDegree = 2 := by
  unfold f
  rw [monic_X.natDegree_mul (monic_X_sub_C _), natDegree_X, natDegree_X_sub_C]

noncomputable def φI : AdjoinRoot f →ₐ[Polynomial ℂ] Polynomial ℂ :=
  AdjoinRoot.liftAlgHom f (AlgHom.id _ _) 0 (by simp [f])

noncomputable def φJ : AdjoinRoot f →ₐ[Polynomial ℂ] Polynomial ℂ :=
  AdjoinRoot.liftAlgHom f (AlgHom.id _ _) X (by simp [f])

lemma φI_root : φI (AdjoinRoot.root f) = 0 := by
  simp [φI]

lemma φJ_root : φJ (AdjoinRoot.root f) = X := by
  simp [φJ]

lemma ψ_inj (a : AdjoinRoot f) (h1 : φI a = 0) (h2 : φJ a = 0) : a = 0 := by
  induction a using AdjoinRoot.induction_on with
  | ih g =>
    have hm : AdjoinRoot.mk f g = AdjoinRoot.mk f (g %ₘ f) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨g /ₘ f, ?_⟩
      have := modByMonic_add_div g f
      linear_combination -this
    have hdeg : (g %ₘ f).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt g f_monic (by
        intro h; have := congrArg natDegree h; rw [f_natDegree] at this; simp at this)
      rw [f_natDegree] at this; omega
    rw [hm] at h1 h2 ⊢
    generalize g %ₘ f = p at hdeg h1 h2 ⊢
    have hp := eq_X_add_C_of_natDegree_le_one hdeg
    simp only [φI, φJ, AdjoinRoot.liftAlgHom_mk] at h1 h2
    rw [hp] at h1 h2 ⊢
    clear hp hdeg
    generalize p.coeff 1 = u at h1 h2 ⊢
    generalize p.coeff 0 = v at h1 h2 ⊢
    have hv : v = 0 := by simpa using h1
    subst hv
    have hu : u = 0 := by simpa using h2
    subst hu
    simp

lemma φI_surj : Function.Surjective φI := fun r => ⟨algebraMap _ _ r, φI.commutes r⟩

lemma φJ_surj : Function.Surjective φJ := fun r => ⟨algebraMap _ _ r, φJ.commutes r⟩

lemma ev_eq : (Polynomial.evalRingHom (0 : ℂ)).comp (φI : AdjoinRoot f →+* Polynomial ℂ) =
    (Polynomial.evalRingHom (0 : ℂ)).comp (φJ : AdjoinRoot f →+* Polynomial ℂ) := by
  apply AdjoinRoot.ringHom_ext
  · ext r
    · simp [φI, φJ]
    · simp [φI, φJ]
  · simp [φI_root, φJ_root]

end OMA.P201589

open OMA.P201589 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201589.main) := by
  intro H
  haveI : Module.Finite (Polynomial ℂ) (AdjoinRoot f) := (AdjoinRoot.powerBasis' f_monic).finite
  haveI : Module.Free (Polynomial ℂ) (AdjoinRoot f) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' f_monic).basis
  let I : Ideal (AdjoinRoot f) := RingHom.ker φI
  let J : Ideal (AdjoinRoot f) := RingHom.ker φJ
  let eI := Ideal.quotientKerAlgEquivOfSurjective φI_surj
  let eJ := Ideal.quotientKerAlgEquivOfSurjective φJ_surj
  have hinjA : Function.Injective (algebraMap (Polynomial ℂ) (AdjoinRoot f)) := by
    intro r s h
    have := congrArg φI h
    simpa [AdjoinRoot.algebraMap_eq, φI] using this
  have hIJ : I ⊓ J = ⊥ := by
    ext a
    simp only [Ideal.mem_inf, Ideal.mem_bot, I, J, RingHom.mem_ker]
    exact ⟨fun h => ψ_inj a h.1 h.2, fun h => by simp [h]⟩
  have hinjI : Function.Injective (algebraMap (Polynomial ℂ) (AdjoinRoot f ⧸ I)) := by
    intro r s h
    have := congrArg eI h
    rwa [eI.commutes, eI.commutes] at this
  have hinjJ : Function.Injective (algebraMap (Polynomial ℂ) (AdjoinRoot f ⧸ J)) := by
    intro r s h
    have := congrArg eJ h
    rwa [eJ.commutes, eJ.commutes] at this
  haveI hfI : Module.Flat (Polynomial ℂ) (AdjoinRoot f ⧸ I) :=
    Module.Flat.of_linearEquiv eI.toLinearEquiv
  haveI hfJ : Module.Flat (Polynomial ℂ) (AdjoinRoot f ⧸ J) :=
    Module.Flat.of_linearEquiv eJ.toLinearEquiv
  have hmem : algebraMap (Polynomial ℂ) (AdjoinRoot f) X ∈ I ⊔ J := by
    have hsum : algebraMap (Polynomial ℂ) (AdjoinRoot f) X =
        AdjoinRoot.root f + (algebraMap (Polynomial ℂ) (AdjoinRoot f) X - AdjoinRoot.root f) := by
      ring
    rw [hsum]
    refine Submodule.add_mem_sup ?_ ?_
    · simp [I, RingHom.mem_ker, φI_root]
    · simp only [J]
      rw [RingHom.mem_ker, map_sub, φJ.commutes, φJ_root]
      simp
  have hflat := H (AdjoinRoot f) I J hinjA hIJ hinjI hinjJ hfI hfJ ⟨X, X_ne_zero, hmem⟩
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors
    (M := AdjoinRoot f ⧸ (I ⊔ J)) (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R := ℂ)))
  have h0 : (X : Polynomial ℂ) • (1 : AdjoinRoot f ⧸ (I ⊔ J)) =
      (X : Polynomial ℂ) • (0 : AdjoinRoot f ⧸ (I ⊔ J)) := by
    rw [smul_zero, Algebra.smul_def, mul_one, ← Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  have h1 := hreg h0
  have htop : I ⊔ J = ⊤ := (Ideal.Quotient.zero_eq_one_iff).1 h1.symm
  have hle : I ⊔ J ≤ RingHom.ker ((Polynomial.evalRingHom (0 : ℂ)).comp
      (φI : AdjoinRoot f →+* Polynomial ℂ)) := by
    refine sup_le ?_ ?_
    · intro a ha
      simp only [I, RingHom.mem_ker] at ha
      simp [RingHom.mem_ker, ha]
    · intro a ha
      simp only [J, RingHom.mem_ker] at ha
      rw [ev_eq]
      simp [RingHom.mem_ker, ha]
  rw [htop] at hle
  have := hle (Submodule.mem_top (x := 1))
  simp [RingHom.mem_ker] at this
