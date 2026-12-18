import OMAStatements.S_mo_322457
import Mathlib

-- Problem: mo-322457
-- Upstream: https://mathoverflow.net/questions/322457
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Polynomial


open AdjoinRoot OMA.S_mo_322457
open scoped DualNumber

namespace OMA.Aux_mo_322457

variable {K : Type} [Field K]

lemma square (P : K[X]) (x y : AdjoinRoot (P.map (algebraMap K (DualNumber K))))
    (h : reduceModEps P x = reduceModEps P y) : (x - y)^2 = 0 := by
  let i := algebraMap K (DualNumber K)
  let F := P.map i
  let s : AdjoinRoot P →+* AdjoinRoot F :=
    AdjoinRoot.lift ((of F).comp i) (root F) (by
      rw [← eval₂_map]
      exact eval₂_root F)
  let I : Ideal (AdjoinRoot F) := Ideal.span {of F ε}
  let q := Ideal.Quotient.mk I
  have he : (q.comp s).comp (reduceModEps P) = q := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro r
      change q (s (reduceModEps P (of F r))) = q (of F r)
      unfold reduceModEps s
      rw [lift_of, RingHom.comp_apply, lift_of, RingHom.comp_apply]
      symm
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub]
      apply Ideal.mem_span_singleton.mpr
      apply _root_.map_dvd
      refine ⟨i r.snd, ?_⟩
      ext <;> simp [i]
      · change r.fst - r.fst = 0
        exact sub_self _
      · change r.snd - 0 = r.snd
        exact sub_zero _
    · change q (s (reduceModEps P (root F))) = q (root F)
      simp [s, reduceModEps, F, i]
  have hh : q x = q y := by rw [← he]; exact congrArg (q.comp s) h
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hh)
  rw [hz, mul_pow, ← map_pow, DualNumber.eps_pow_two, map_zero, zero_mul]

lemma rigid {R : Type} [CommRing R] (F : R[X]) (hs : F.Separable)
    (φ : AdjoinRoot F →ₐ[R] AdjoinRoot F)
    (h : (φ (root F) - root F)^2 = 0) : φ = AlgHom.id R _ := by
  apply AdjoinRoot.algHom_ext
  apply sub_eq_zero.mp
  change φ (root F) - root F = 0
  have ht := aeval_add_of_sq_eq_zero F (root F) _ h
  rw [add_sub_cancel, aeval_algHom_eq_zero, aeval_eq, mk_self, zero_add] at ht
  obtain ⟨a,b,hb⟩ := hs
  have hu := congrArg (aeval (root F)) hb
  rw [map_add, map_mul, map_mul, aeval_eq F, mk_self, mul_zero, zero_add, map_one] at hu
  rw [← one_mul (φ (root F) - root F), ← hu, mul_assoc, ← ht, mul_zero]

lemma shift {R : Type} [CommRing R] (F : R[X]) (hd : derivative F = 0)
    (e : R) (he : e^2 = 0) :
    ∃ f : AdjoinRoot F →ₐ[R] AdjoinRoot F, f (root F) = root F + algebraMap R _ e := by
  have h : aeval (root F + algebraMap R (AdjoinRoot F) e) F = 0 := by
    rw [aeval_add_of_sq_eq_zero _ _ _ (by rw [← map_pow, he, map_zero]), hd]
    simp
  exact ⟨liftAlgHom F (Algebra.ofId R _) _ h, liftAlgHom_root _ _ _ _⟩

end OMA.Aux_mo_322457

open OMA.Aux_mo_322457

theorem OMA.solution : type_of% @OMA.S_mo_322457.main := by
  constructor
  · intro K _ P hs φ h
    exact rigid _ hs.map φ (square P _ _ (h _))
  intro K _ p hp _ a Q
  let i := algebraMap K (DualNumber K)
  let F := Q.map i
  have hd : derivative F = 0 := by
    rw [show F = Q.map i from rfl, derivative_map]
    simp [Q, derivative_X_pow]
  obtain ⟨f,hf⟩ := shift F hd ε DualNumber.eps_pow_two
  obtain ⟨g,hg⟩ := shift F hd (-ε) (by rw [neg_sq, DualNumber.eps_pow_two])
  have hfg : f.comp g = AlgHom.id _ _ := by
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, hg, map_add, AlgHom.commutes, hf, map_neg,
      AlgHom.id_apply, add_neg_cancel_right]
  have hgf : g.comp f = AlgHom.id _ _ := by
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, hf, map_add, AlgHom.commutes, hg, map_neg,
      AlgHom.id_apply, neg_add_cancel_right]
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, ?_, ?_⟩
  · have hh : (reduceModEps Q).comp f.toRingHom = reduceModEps Q := by
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext
        intro r
        exact congrArg (reduceModEps Q) (f.commutes r)
      · change reduceModEps Q (f (root F)) = reduceModEps Q (root F)
        rw [hf, map_add, AdjoinRoot.algebraMap_eq]
        simp [reduceModEps, F, i]
    exact fun z => DFunLike.congr_fun hh z
  · intro h
    have hh : f (root F) = root F := DFunLike.congr_fun h (root F)
    rw [hf, add_eq_left, AdjoinRoot.algebraMap_eq, ← mk_C] at hh
    have hm : F = X ^ p - C (i a) := by simp [F, Q]
    have hn : (ε : DualNumber K) ≠ 0 := by
      intro he
      simpa using congrArg TrivSqZeroExt.snd he
    exact mk_ne_zero_of_natDegree_lt (f := F)
      (by rw [hm]; exact monic_X_pow_sub_C _ hp.out.ne_zero)
      (C_ne_zero.mpr hn) (by rw [hm, natDegree_X_pow_sub_C, natDegree_C]; exact hp.out.pos) hh
