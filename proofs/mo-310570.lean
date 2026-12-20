import OMAStatements.S_mo_310570
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Idempotents
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_mo_310570
open Polynomial

namespace OMA.P_mo_310570

lemma vertex_idem {k V E : Type} [Field k] [Fintype V] (Q : QuiverData V E) (v : V) :
    IsIdempotentElem (vertexPath k Q v) := by
  classical
  have h : freeVertex k v * freeVertex k v - freeVertex k v ∈ pathRelations k Q := by
    left
    exact ⟨v, v, by simp⟩
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr
    (show _ ∈ pathRelationsIdeal k Q from TwoSidedIdeal.subset_span h)
  change IsIdempotentElem (toPathAlgebra k Q (freeVertex k v))
  unfold IsIdempotentElem
  apply sub_eq_zero.mp
  simpa only [← map_mul, ← map_sub, toPathAlgebra, Ideal.Quotient.mkₐ_eq_mk] using hz

lemma first_part {k V E : Type} [Field k] [Fintype V] (Q : QuiverData V E)
    (I : Ideal (PathAlgebra k Q)) [I.IsTwoSided]
    (hI : IsAdmissible k Q I) : ReducedQuotientsUnramified k (BoundQuiverAlgebra k Q I) := by
  classical
  intro S _ _ _ q hq
  let r := q.comp (Ideal.Quotient.mkₐ k I)
  let t := r.comp (toPathAlgebra k Q)
  have hr : Function.Surjective r := hq.comp (Ideal.Quotient.mkₐ_surjective k I)
  have ht : Function.Surjective t :=
    hr.comp (Ideal.Quotient.mkₐ_surjective k (pathRelationsIdeal k Q))
  have ha (a : E) : r (arrowPath k Q a) = 0 := by
    obtain ⟨n, hn, hp, _⟩ := hI
    have hm : arrowPath k Q a ∈ arrowIdeal k Q :=
      TwoSidedIdeal.subset_span (Set.mem_range_self a)
    have hz : arrowPath k Q a ^ n ∈ I := hp (Ideal.pow_mem_pow hm n)
    apply IsReduced.eq_zero
    refine ⟨n, ?_⟩
    rw [← map_pow]
    change q (Ideal.Quotient.mk I (arrowPath k Q a ^ n)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
  have hv (v : V) : IsIdempotentElem (r (vertexPath k Q v)) := by
    unfold IsIdempotentElem
    rw [← map_mul, (vertex_idem Q v).eq]
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ J hJ f g hfg
  have he : f.comp t = g.comp t := by
    apply FreeAlgebra.hom_ext
    funext x
    cases x with
    | inl v =>
      change f (r (vertexPath k Q v)) = g (r (vertexPath k Q v))
      have hsub : f (r (vertexPath k Q v)) - g (r (vertexPath k Q v)) ∈ J := by
        apply Ideal.Quotient.eq.mp
        exact DFunLike.congr_fun hfg (r (vertexPath k Q v))
      have hnil : IsNilpotent (f (r (vertexPath k Q v)) - g (r (vertexPath k Q v))) := by
        refine ⟨2, ?_⟩
        have hm := Ideal.pow_mem_pow hsub 2
        rw [hJ, Ideal.mem_bot] at hm
        exact hm
      have hf : IsIdempotentElem (f (r (vertexPath k Q v))) := by
        unfold IsIdempotentElem
        rw [← map_mul, (hv v).eq]
      have hg : IsIdempotentElem (g (r (vertexPath k Q v))) := by
        unfold IsIdempotentElem
        rw [← map_mul, (hv v).eq]
      exact eq_of_isNilpotent_sub_of_isIdempotentElem_of_commute hf hg hnil (Commute.all _ _)
    | inr a =>
      change f (r (arrowPath k Q a)) = g (r (arrowPath k Q a))
      rw [ha a, map_zero, map_zero]
  ext s
  obtain ⟨x, rfl⟩ := ht s
  exact DFunLike.congr_fun he x

lemma second_part : ∃ (k L : Type) (_ : Field k) (_ : Field L) (_ : Algebra k L),
    Module.finrank k L = 2 ∧ ¬ ReducedQuotientsUnramified k L := by
  let K := RatFunc (ZMod 2)
  let p : K[X] := X ^ 2 - C (RatFunc.X : K)
  have hirr : Irreducible p := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    have hb' : b ≠ 0 := by
      rintro rfl
      exact RatFunc.X_ne_zero (by simpa using hb.symm)
    have hd := congrArg RatFunc.intDegree hb
    rw [pow_two, RatFunc.intDegree_mul hb' hb', RatFunc.intDegree_X] at hd
    omega
  letI : Fact (Irreducible p) := ⟨hirr⟩
  have hm : p.Monic := monic_X_pow_sub_C _ (by decide)
  haveI : Module.Finite K (AdjoinRoot p) := hm.finite_adjoinRoot
  refine ⟨K, AdjoinRoot p, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact (finrank_quotient_span_eq_natDegree (f := p)).trans natDegree_X_pow_sub_C
  · intro h
    have hu := h (AdjoinRoot p) (AlgHom.id K _) Function.surjective_id
    haveI : Algebra.FormallyUnramified K (AdjoinRoot p) := hu
    have hs := Algebra.FormallyUnramified.isSeparable K (AdjoinRoot p)
    have hs' := hs.isSeparable K (AdjoinRoot.root p)
    change (minpoly K (AdjoinRoot.root p)).Separable at hs'
    rw [AdjoinRoot.minpoly_root hirr.ne_zero, hm.leadingCoeff, inv_one, C.map_one, mul_one] at hs'
    apply (separable_iff_derivative_ne_zero hirr).mp hs'
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    change derivative (X ^ 2 - C (RatFunc.X : K)) = 0
    rw [map_sub, derivative_X_pow, derivative_C, show (↑(2 : ℕ) : K) = 0 from CharP.cast_eq_zero K 2, C_0, zero_mul, sub_zero]

end OMA.P_mo_310570

theorem OMA.solution : type_of% @OMA.S_mo_310570.main := by
  constructor
  · intro k V E _ _ _ Q I _ hI
    exact OMA.P_mo_310570.first_part Q I hI
  · exact OMA.P_mo_310570.second_part
