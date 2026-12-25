import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

-- Proof: the integral closure of Z in L = K[θ]/(g) lies in the relative algebraic closure k of Q
-- in L. The image of T in L is transcendental over k, so Q-independent elements of k stay
-- independent over K = Q(T); hence [k : Q] <= [L : K] = 3. So k is a number field and the
-- integral closure of Z in L is the ring of integers of k, a Dedekind domain.

open Polynomial IntermediateField

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1


theorem aeval_eq {L : Type} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L] (p : ℚ[X]) :
    algebraMap (RatFunc ℚ) L (algebraMap ℚ[X] (RatFunc ℚ) p) =
      aeval (algebraMap (RatFunc ℚ) L RatFunc.X) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n a =>
    rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      RatFunc.algebraMap_X]
    congr 1
    exact RingHom.congr_fun (Subsingleton.elim
      (((algebraMap (RatFunc ℚ) L).comp (algebraMap ℚ[X] (RatFunc ℚ))).comp C) (algebraMap ℚ L)) a

theorem trans_t {L : Type} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L] :
    Transcendental ℚ (algebraMap (RatFunc ℚ) L RatFunc.X) := by
  rintro ⟨p, hp, h⟩
  rw [← aeval_eq] at h
  have := (algebraMap (RatFunc ℚ) L).injective (h.trans (map_zero _).symm)
  exact hp (RatFunc.algebraMap_injective ℚ (this.trans (map_zero _).symm))

theorem alg_k {L : Type} [Field L] [Algebra ℚ L] :
    Algebra.IsAlgebraic ℚ (algebraicClosure ℚ L) := by
  convert algebraicClosure.isAlgebraic ℚ L
  all_goals first
    | rfl
    | exact Algebra.algebra_ext _ _ (fun r => RingHom.congr_fun (Subsingleton.elim (α := ℚ →+* (algebraicClosure ℚ L)) _ _) r)

theorem trans_k {L : Type} [Field L] [Algebra ℚ L] (t : L) (h : Transcendental ℚ t) :
    Transcendental (algebraicClosure ℚ L) t := by
  have := alg_k (L := L)
  have : IsScalarTower ℚ (algebraicClosure ℚ L) L :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact (Algebra.IsAlgebraic.transcendental_iff ℚ (algebraicClosure ℚ L)).mp h

theorem fd_alg {L : Type} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L]
    [FiniteDimensional (RatFunc ℚ) L] : FiniteDimensional ℚ (algebraicClosure ℚ L) := by
  set t := algebraMap (RatFunc ℚ) L RatFunc.X with ht
  have h2 : Transcendental (algebraicClosure ℚ L) t := trans_k t trans_t
  letI : Algebra ℚ[X] L := ((algebraMap (RatFunc ℚ) L).comp (algebraMap ℚ[X] (RatFunc ℚ))).toAlgebra
  have : IsScalarTower ℚ[X] (RatFunc ℚ) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hli : ∀ s : Finset (algebraicClosure ℚ L),
      (LinearIndependent ℚ fun i : s => (i : algebraicClosure ℚ L)) →
      s.card ≤ Module.finrank (RatFunc ℚ) L := by
    intro s hs
    have hK : LinearIndependent (RatFunc ℚ) fun i : s => ((i : algebraicClosure ℚ L) : L) := by
      rw [← LinearIndependent.iff_fractionRing ℚ[X] (RatFunc ℚ)]
      rw [Fintype.linearIndependent_iff] at hs ⊢
      intro g hg
      have hg' : ∑ i, aeval t (g i) * ((i : algebraicClosure ℚ L) : L) = 0 := by
        rw [← hg]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Algebra.smul_def]
        exact congrArg (· * _) (aeval_eq (g i)).symm
      set Q : (algebraicClosure ℚ L)[X] :=
        ∑ i, (g i).map (algebraMap ℚ (algebraicClosure ℚ L)) * C (i : algebraicClosure ℚ L)
        with hQ
      have hQ0 : Q = 0 := by
        by_contra hne
        apply h2
        refine ⟨Q, hne, ?_⟩
        rw [hQ, map_sum]
        rw [← hg']
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_mul, aeval_C, Polynomial.aeval_map_algebraMap]
        rfl
      intro i
      ext j
      have hc := congrArg (fun q => q.coeff j) hQ0
      simp only [hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_map,
        Polynomial.coeff_zero] at hc
      have := hs (fun i => (g i).coeff j) (by
        rw [← hc]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        first
        | rfl
        | (apply Subtype.ext; simp [Algebra.smul_def, eq_ratCast])
        | (apply Subtype.ext; simp [Algebra.smul_def]; rfl))
      simpa using this i
    have := hK.fintype_card_le_finrank
    simpa using this
  have hr := rank_le hli
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
  exact lt_of_le_of_lt hr Cardinal.natCast_lt_aleph0

theorem dedekind_of_fd {L : Type} [Field L] [Algebra ℤ L] [Algebra ℚ L]
    [FiniteDimensional ℚ (algebraicClosure ℚ L)] : IsDedekindDomain (integralClosure ℤ L) := by
  have : @IsScalarTower ℤ ℚ L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  set k := algebraicClosure ℚ L
  have : @IsScalarTower ℤ k L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let f : integralClosure ℤ L →+* k :=
    { toFun := fun x => ⟨x.1, mem_algebraicClosure_iff'.mpr (x.2.tower_top)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (integralClosure ℤ L) k := f.toAlgebra
  have : @IsScalarTower ℤ (integralClosure ℤ L) k Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsIntegralClosure (integralClosure ℤ L) ℤ k :=
    { algebraMap_injective := by
        intro x y hxy
        exact Subtype.ext (congrArg (fun z : k => (z : L)) hxy)
      isIntegral_iff := by
        intro x
        constructor
        · intro hx
          have hx' : IsIntegral ℤ (x : L) :=
            (isIntegral_algebraMap_iff (algebraMap k L).injective).mpr hx
          exact ⟨⟨(x : L), hx'⟩, rfl⟩
        · rintro ⟨y, rfl⟩
          have hy : IsIntegral ℤ (y : L) := y.2
          exact (isIntegral_algebraMap_iff (algebraMap k L).injective).mp hy }
  have : @IsScalarTower ℤ ℚ k Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hfd : @Module.Finite ℚ k _ _ (@Algebra.toModule ℚ k _ _ DivisionRing.toRatAlgebra) := by
    convert ‹FiniteDimensional ℚ k›
    all_goals first
      | rfl
      | exact Subsingleton.elim _ _
      | (ext q x; exact (Rat.smul_def _ _).trans (Rat.smul_def _ _).symm)
  exact IsIntegralClosure.isDedekindDomain ℤ ℚ k (integralClosure ℤ L)

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro P hP g h0 hk
  have hdeg : g.natDegree = 3 := by
    show (X ^ 3 + C (OMA.S_arxiv_2009_08622.genericCurve P).a₄ * X +
      C (OMA.S_arxiv_2009_08622.genericCurve P).a₆ : (RatFunc ℚ)[X]).natDegree = 3
    compute_degree!
  have hirr : Irreducible g :=
    (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr h0
  have : Fact (Irreducible g) := ⟨hirr⟩
  have hg0 : g ≠ 0 := hirr.ne_zero
  have : FiniteDimensional (RatFunc ℚ) (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  have := OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1.fd_alg (L := AdjoinRoot g)
  exact OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1.dedekind_of_fd
