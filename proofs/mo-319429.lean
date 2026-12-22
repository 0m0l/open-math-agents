import OMAStatements.S_mo_319429
import Mathlib

-- Problem: mo-319429
-- Upstream: https://mathoverflow.net/questions/319429
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_319429
open OMA.S_mo_319429 TensorProduct
variable {A B X : Type} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup X] [Module A X]

noncomputable def step (f : X →ₗ[A] B ⊗[A] X) :
    B ⊗[A] X →ₗ[A] B ⊗[A] (B ⊗[A] X) :=
  TensorProduct.mk A B _ 1 - f.lTensor B

lemma step_apply (f : X →ₗ[A] B ⊗[A] X) (b : B) (x : X) :
    step f (b ⊗ₜ[A] x) = 1 ⊗ₜ[A] (b ⊗ₜ[A] x) - b ⊗ₜ[A] f x := rfl

lemma cycle (f : X →ₗ[A] B ⊗[A] X) (h : ∀ x, step f (f x) = 0)
    (y : B ⊗[A] X) : step (step f) (step f y) = 0 := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add _ _ u v => simp only [map_add, u, v, add_zero]
  | tmul b x =>
    rw [step_apply, map_sub, step_apply, step_apply (step f), h, tmul_zero,
      step_apply, tmul_sub, sub_zero]
    abel

noncomputable def joinFactors (A B X : Type) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup X] [Module A X] : B ⊗[A] (B ⊗[A] X) →ₗ[A] B ⊗[A] X :=
  ((TensorProduct.lift (LinearMap.mul A B)).rTensor X).comp
    (TensorProduct.assoc A B B X).symm.toLinearMap

lemma join_apply (b c : B) (x : X) :
    joinFactors A B X (b ⊗ₜ[A] (c ⊗ₜ[A] x)) = (b * c) ⊗ₜ[A] x := rfl

lemma exact_step [Module.FaithfullyFlat A B] (f : X →ₗ[A] B ⊗[A] X)
    (h : ∀ x, step f (f x) = 0) : Function.Exact f (step f) := by
  apply Module.FaithfullyFlat.lTensor_reflects_exact A B
  intro y
  constructor
  · intro hy
    refine ⟨joinFactors A B X y, ?_⟩
    have e : joinFactors A B (B ⊗[A] X) ((step f).lTensor B y) =
        y - f.lTensor B (joinFactors A B X y) := by
      clear hy
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add _ _ u v => rw [map_add, map_add, u, v, map_add, map_add]; abel
      | tmul b z =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add _ _ u v => rw [tmul_add, map_add, map_add, u, v, map_add, map_add]; abel
        | tmul c x => simp only [LinearMap.lTensor_tmul, step_apply, tmul_sub,
            map_sub, join_apply, mul_one]
    rw [hy, map_zero] at e
    exact (sub_eq_zero.mp e.symm).symm
  · rintro ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add _ _ u v => simp only [map_add, u, v, add_zero]
    | tmul b x => simp only [LinearMap.lTensor_tmul, h, tmul_zero]

variable (A B X) [Module.FaithfullyFlat A B]

lemma initial : Function.Injective (amitsurDiff A B X 0) := by
  change Function.Injective (TensorProduct.mk A B X 1)
  apply (Module.FaithfullyFlat.lTensor_injective_iff_injective A B _).mp
  apply Function.LeftInverse.injective (g := joinFactors A B X)
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add _ _ u v => rw [map_add, map_add, u, v]
  | tmul b x => rw [LinearMap.lTensor_tmul, TensorProduct.mk_apply, join_apply, mul_one]

lemma allExact (n : ℕ) :
    Function.Exact (amitsurDiff A B X n) (amitsurDiff A B X (n+1)) := by
  have sq : ∀ k, ∀ x, step (X := amitsurObj A B X k) (B := B) (A := A)
      (amitsurDiff A B X k) (amitsurDiff A B X k x) = 0 := by
    intro k
    induction k with
    | zero =>
      change ∀ x : X, step (TensorProduct.mk A B X 1) (1 ⊗ₜ[A] x) = 0
      intro x
      rw [step_apply, TensorProduct.mk_apply, sub_self]
    | succ k ih => exact cycle _ ih
  exact exact_step _ (sq n)

lemma first : Nonempty (LinearMap.ker (amitsurDiff A B X 1) ≃ₗ[A] X) :=
  ⟨(LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp (allExact A B X 0))).trans
    (LinearEquiv.ofInjective _ (initial A B X)).symm⟩

lemma trivialQuot (p q : Submodule A X) (h : p = q) :
    Subsingleton (p ⧸ q.comap p.subtype) := by
  subst q
  have hz : ∀ x : p ⧸ p.comap p.subtype, x = 0 := by
    intro x
    refine Submodule.Quotient.induction_on _ x fun z => ?_
    exact (Submodule.Quotient.mk_eq_zero _).mpr z.property
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end OMA.Aux_mo_319429

open OMA.Aux_mo_319429 OMA.S_mo_319429

theorem OMA.solution : type_of% @OMA.S_mo_319429.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B M _ _ _ _ _ _
    exact ⟨initial A B M, allExact A B M⟩
  · intro A B M _ _ _ _ _ _
    exact ⟨first A B M, fun n => LinearMap.exact_iff.mp (allExact A B M (n+1))⟩
  · intro A B C M _ _ _ _ _ _ _ _ _
    obtain ⟨e⟩ := first A B M
    obtain ⟨f⟩ := first A C M
    refine ⟨⟨e.trans f.symm⟩, fun n => ?_⟩
    have := trivialQuot A _ _ _ (LinearMap.exact_iff.mp (allExact A B M (n+1)))
    have := trivialQuot A _ _ _ (LinearMap.exact_iff.mp (allExact A C M (n+1)))
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
