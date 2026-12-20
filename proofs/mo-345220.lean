import OMAStatements.S_mo_345220
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination

open Polynomial OMA.S_mo_345220

namespace OMA.Chart

private lemma invariant_iff {k : Type} [Field k] {A : Type} [CommRing A]
    [Algebra (Polynomial k) A] (a c : A) :
    IsInvariantLine k A a c ↔
      a = -(algebraMap (Polynomial k) A X) * c ∧
      algebraMap (Polynomial k) A X * c * (1 - c) = 0 := by
  simp only [IsInvariantLine, xOp, yOp, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_one]
  set t := algebraMap (Polynomial k) A X
  constructor
  · rintro ⟨⟨l, _, hl, hlc⟩, ⟨m, _, hm, hmc⟩⟩
    subst m
    subst l
    rw [zero_mul] at hmc
    have ha : a = -t * c := by linear_combination hmc
    refine ⟨ha, ?_⟩
    rw [ha] at hlc
    linear_combination -hlc
  · rintro ⟨rfl, hc⟩
    refine ⟨⟨-t * c + t, ?_, rfl, ?_⟩, ⟨0, ?_, rfl, ?_⟩⟩
    · linear_combination t * hc
    · linear_combination -hc
    · rw [zero_mul]
    · ring

private noncomputable def rel (k : Type) [Field k] : Polynomial (Polynomial k) :=
  C (X : Polynomial k) * X * (1 - X)

private lemma eval_rel {k : Type} [Field k] {A : Type} [CommRing A]
    [Algebra (Polynomial k) A] (c : A) :
    aeval c (rel k) = algebraMap (Polynomial k) A X * c * (1 - c) := by
  simp only [rel, map_mul, map_sub, map_one, aeval_C, aeval_X]

private lemma relation (k : Type) [Field k] :
    algebraMap (Polynomial k) (AdjoinRoot (rel k)) X * AdjoinRoot.root (rel k) *
      (1 - AdjoinRoot.root (rel k)) = 0 := by
  rw [← eval_rel, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

private lemma not_flat (k : Type) [Field k] :
    ¬ Module.Flat (Polynomial k) (AdjoinRoot (rel k)) := by
  intro hflat
  have hreg : IsSMulRegular (AdjoinRoot (rel k)) (X : Polynomial k) :=
    Module.Flat.isSMulRegular_of_isRegular (isRegular_iff_ne_zero.mpr X_ne_zero)
  let c := AdjoinRoot.root (rel k)
  have hz : c * (1 - c) = 0 := by
    apply hreg
    dsimp only
    rw [smul_zero, Algebra.smul_def, ← mul_assoc]
    exact relation k
  let i : Polynomial k →+* Polynomial k := C.comp (evalRingHom (0 : k))
  have hi : (rel k).eval₂ i X = 0 := by
    simp [rel, eval₂_mul, i]
  let f := AdjoinRoot.lift i X hi
  have hfc : f c = X := AdjoinRoot.lift_root hi
  have hx := congrArg f hz
  rw [map_mul, map_sub, map_one, hfc, map_zero] at hx
  have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left X_ne_zero)
  simpa using congrArg (eval (0 : k)) h1

private lemma universal (k : Type) [Field k] {A : Type} [CommRing A]
    [Algebra (Polynomial k) A] (a c : A) (h : IsInvariantLine k A a c) :
    ∃! f : AdjoinRoot (rel k) →ₐ[Polynomial k] A,
      f (-(algebraMap (Polynomial k) (AdjoinRoot (rel k)) X) * AdjoinRoot.root (rel k)) = a ∧
      f (AdjoinRoot.root (rel k)) = c := by
  obtain ⟨ha, hc⟩ := (invariant_iff a c).mp h
  have he : aeval c (rel k) = 0 := by
    rw [eval_rel, hc]
  let f := AdjoinRoot.liftAlgHom (rel k) (Algebra.ofId (Polynomial k) A) c he
  have hf : f (AdjoinRoot.root (rel k)) = c := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine ⟨f, ⟨?_, hf⟩, ?_⟩
  · rw [map_mul, map_neg, AlgHom.commutes, hf, ha]
  · intro g hg
    exact AdjoinRoot.algHom_ext (hg.2.trans hf.symm)

end OMA.Chart

open OMA.Chart

theorem OMA.solution : type_of% @OMA.S_mo_345220.main := by
  intro k _
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp [xOp, yOp, Prod.smul_mk, smul_eq_mul]
  · let c := AdjoinRoot.root (rel k)
    let t := algebraMap (Polynomial k) (AdjoinRoot (rel k)) X
    refine ⟨AdjoinRoot (rel k), inferInstance, inferInstance, (-t * c, c),
      ?_, fun A _ _ a b h => universal k a b h, not_flat k⟩
    exact (invariant_iff _ _).mpr ⟨rfl, relation k⟩
  · intro t
    letI : Algebra (Polynomial k) k := (Polynomial.aeval t).toAlgebra
    have ht : algebraMap (Polynomial k) k X = t := Polynomial.aeval_X t
    constructor
    · intro ht0 c
      rw [invariant_iff, ht, ht0]
      simp
    · intro ht0 a c
      rw [invariant_iff, ht, mul_assoc]
      constructor
      · rintro ⟨ha, hc⟩
        rcases mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left ht0) with h | h
        · left
          exact ⟨by simpa [h] using ha, h⟩
        · have h1 := (sub_eq_zero.mp h).symm
          right
          exact ⟨by simpa [h1] using ha, h1⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
