import OMAStatements.S_mo_310570
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Unramified.Field

noncomputable section

namespace OMA.P_mo_310570

open OMA.S_mo_310570
open Polynomial

section Quiver

variable {V E : Type} [Fintype V] (k : Type) [Field k] (Q : QuiverData V E)

private theorem vertexPath_idempotent (v : V) :
    IsIdempotentElem (vertexPath k Q v) := by
  classical
  have hrel : freeVertex (E := E) k v * freeVertex k v - freeVertex k v ∈
      pathRelations k Q := by
    exact Or.inl ⟨v, v, by rw [if_pos rfl]⟩
  have hmem : freeVertex (E := E) k v * freeVertex k v - freeVertex k v ∈
      pathRelationsIdeal k Q := TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hrel)
  have hzero : toPathAlgebra k Q (freeVertex k v * freeVertex k v - freeVertex k v) =
      0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  exact sub_eq_zero.mp (by simpa only [map_sub, map_mul, vertexPath] using hzero)

private theorem arrowImage_nilpotent (I : Ideal (PathAlgebra k Q)) [I.IsTwoSided]
    (hI : IsAdmissible k Q I) (a : E) :
    IsNilpotent (Ideal.Quotient.mkₐ k I (arrowPath k Q a)) := by
  obtain ⟨n, _, hn, _⟩ := hI
  have hm : arrowPath k Q a ∈ arrowIdeal k Q :=
    TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span ⟨a, rfl⟩)
  have hp : arrowPath k Q a ^ n ∈ I := hn (Ideal.pow_mem_pow hm n)
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp

/-- The images of the vertices and arrows generate every admissible path algebra quotient. -/
theorem boundQuiver_idempotentNilpotentGenerated (I : Ideal (PathAlgebra k Q)) [I.IsTwoSided]
    (hI : IsAdmissible k Q I) : IdempotentNilpotentGenerated k (BoundQuiverAlgebra k Q I) := by
  let q := (Ideal.Quotient.mkₐ k I).comp (toPathAlgebra k Q)
  have hq : Function.Surjective q :=
    (Ideal.Quotient.mkₐ_surjective k I).comp
      (Ideal.Quotient.mkₐ_surjective k (pathRelationsIdeal k Q))
  have hgen : Algebra.adjoin k (q '' Set.range (FreeAlgebra.ι k)) = ⊤ := by
    rw [← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
    exact (AlgHom.range_eq_top q).mpr hq
  apply top_unique
  rw [← hgen]
  apply Algebra.adjoin_mono
  rintro _ ⟨_, ⟨v | a, rfl⟩, rfl⟩
  · exact Or.inl ((vertexPath_idempotent k Q v).map (Ideal.Quotient.mkₐ k I))
  · exact Or.inr (arrowImage_nilpotent k Q I hI a)

end Quiver

private theorem idempotents_equal_of_sub_mem {B : Type} [CommRing B]
    (I : Ideal B) (hI : I ^ 2 = ⊥) {x y : B}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) (hxy : x - y ∈ I) :
    x = y := by
  have annihilate {a b : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
      (h : a - b ∈ I) : a * (1 - b) = 0 := by
    have hm : a * (1 - b) ∈ I := by
      have he : a * (1 - b) = a * (a - b) := by rw [mul_sub, mul_sub, mul_one, ha.eq]
      exact he ▸ I.mul_mem_left a h
    have hid : IsIdempotentElem (a * (1 - b)) := ha.mul hb.one_sub
    have hs := Ideal.pow_mem_pow hm 2
    rwa [hI, Ideal.mem_bot, pow_two, hid.eq] at hs
  have hyx : y - x ∈ I := by simpa only [neg_sub] using I.neg_mem hxy
  calc
    x = x * y :=
      sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using annihilate hx hy hxy)
    _ = y := by
      rw [mul_comm]
      exact (sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using annihilate hy hx hyx)).symm

private theorem quotients_unramified (k A : Type) [Field k] [Ring A] [Algebra k A]
    (hA : IdempotentNilpotentGenerated k A) : ReducedQuotientsUnramified k A := by
  intro S _ _ _ q hq
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI f g hfg
  have hcomp : f.comp q = g.comp q := by
    apply AlgHom.ext_of_adjoin_eq_top hA
    intro a ha
    change f (q a) = g (q a)
    rcases ha with ha | ha
    · apply idempotents_equal_of_sub_mem I hI ((ha.map q).map f) ((ha.map q).map g)
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact AlgHom.congr_fun hfg (q a)
    · rw [(ha.map q).eq_zero, map_zero, map_zero]
  ext s
  obtain ⟨a, rfl⟩ := hq s
  exact AlgHom.congr_fun hcomp a

private abbrev K := RatFunc (ZMod 2)

private def p : K[X] := X ^ 2 - C RatFunc.X

private theorem p_irreducible : Irreducible p := by
  change Irreducible (X ^ 2 - C (RatFunc.X : K))
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro r hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using hr.symm)
  have hdeg := congrArg RatFunc.intDegree hr
  rw [pow_two, RatFunc.intDegree_mul hr0 hr0, RatFunc.intDegree_X] at hdeg
  omega

private theorem p_monic : p.Monic := monic_X_pow_sub_C RatFunc.X (by decide : 2 ≠ 0)

private theorem p_derivative : derivative p = 0 := by
  unfold p
  rw [derivative_sub, derivative_X_pow, derivative_C, CharP.cast_eq_zero K 2,
    C.map_zero, zero_mul, sub_zero]

private theorem counterexample :
    ∃ (k L : Type) (_ : Field k) (_ : Field L) (_ : Algebra k L),
      Module.finrank k L = 2 ∧ ¬ ReducedQuotientsUnramified k L := by
  let _ : Fact (Irreducible p) := ⟨p_irreducible⟩
  let _ : Module.Finite K (AdjoinRoot p) := p_monic.finite_adjoinRoot
  refine ⟨K, AdjoinRoot p, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [(AdjoinRoot.powerBasis p_irreducible.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  · intro h
    have hu : Algebra.FormallyUnramified K (AdjoinRoot p) :=
      h (AdjoinRoot p) (AlgHom.id K (AdjoinRoot p)) Function.surjective_id
    let _ : Algebra.IsSeparable K (AdjoinRoot p) :=
      (Algebra.FormallyUnramified.iff_isSeparable K (AdjoinRoot p)).mp hu
    have hs := Algebra.IsSeparable.isSeparable K (AdjoinRoot.root p)
    change (minpoly K (AdjoinRoot.root p)).Separable at hs
    rw [AdjoinRoot.minpoly_root p_irreducible.ne_zero, p_monic.leadingCoeff, inv_one,
      C.map_one, mul_one] at hs
    exact ((separable_iff_derivative_ne_zero p_irreducible).mp hs) p_derivative

theorem mainProof : Claim :=
  ⟨fun k _ _ _ _ _ Q I _ hI =>
    quotients_unramified k (BoundQuiverAlgebra k Q I)
      (boundQuiver_idempotentNilpotentGenerated k Q I hI),
    counterexample⟩

end OMA.P_mo_310570

theorem OMA.solution : type_of% @OMA.S_mo_310570.main :=
  OMA.P_mo_310570.mainProof
