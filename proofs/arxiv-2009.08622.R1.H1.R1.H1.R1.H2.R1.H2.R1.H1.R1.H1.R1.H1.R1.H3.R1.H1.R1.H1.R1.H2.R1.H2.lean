import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial IntermediateField IsDedekindDomain WithZeroMulInt NNReal

-- Proof: L = K[θ]/(g) with K = Q(T) and a constant c of L not in Q. Then K(c) = L by degree
-- (3 is prime and c is not in K, since T is transcendental over the constants). So L is the
-- fraction field of O[T], O = integral closure of Z in L. The Gauss valuation of O[X] at the
-- prime v (max of the v-adic values of the coefficients, multiplicative by the Gauss lemma
-- Polynomial.gaussNorm_mul) extends to L. It is at most one on elements integral over Z[T],
-- one on integer polynomials that are nonzero mod p, and equal to v on O.

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2

namespace GaussKit

variable {O : Type*} [CommRing O] [IsDedekindDomain O] (v : HeightOneSpectrum O)

noncomputable def gv (f : O[X]) : WithZero (Multiplicative ℤ) :=
  f.support.sup (fun i => v.intValuation (f.coeff i))

theorem le_gv (f : O[X]) (i : ℕ) : v.intValuation (f.coeff i) ≤ gv v f := by
  by_cases hi : i ∈ f.support
  · exact Finset.le_sup (f := fun i => v.intValuation (f.coeff i)) hi
  · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le

theorem gv_le_one (f : O[X]) : gv v f ≤ 1 :=
  Finset.sup_le (fun i _ => v.intValuation_le_one _)

theorem gv_C (x : O) : gv v (C x) = v.intValuation x := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [Polynomial.coeff_C]
    split_ifs with h
    · exact le_rfl
    · rw [map_zero]; exact zero_le
  · have := le_gv v (C x) 0
    rwa [Polynomial.coeff_C_zero] at this

theorem hb2 : (1 : ℝ≥0) < 2 := by norm_num

theorem bridge (f : O[X]) :
    ((toNNReal (ne_zero_of_lt hb2) (gv v f) : ℝ≥0) : ℝ) =
      f.gaussNorm (v.intAdicAbv hb2) 1 := by
  have hmono : Monotone (fun m : WithZero (Multiplicative ℤ) =>
      ((toNNReal (ne_zero_of_lt hb2) m : ℝ≥0) : ℝ)) :=
    fun a b h => NNReal.coe_le_coe.mpr ((toNNReal_strictMono hb2).monotone h)
  unfold gaussNorm
  by_cases h : f.support.Nonempty
  · rw [dif_pos h, gv, ← Finset.sup'_eq_sup h]
    rw [Finset.apply_sup'_eq_sup'_comp h (fun m : WithZero (Multiplicative ℤ) =>
      ((toNNReal (ne_zero_of_lt hb2) m : ℝ≥0) : ℝ)) (fun x y => hmono.map_sup x y)]
    simp only [one_pow, mul_one]
    rfl
  · rw [dif_neg h]
    have hf : f = 0 := Polynomial.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    subst hf
    simp [gv]

theorem inj : Function.Injective (fun m : WithZero (Multiplicative ℤ) =>
      ((toNNReal (ne_zero_of_lt hb2) m : ℝ≥0) : ℝ)) :=
  NNReal.coe_injective.comp (toNNReal_strictMono hb2).injective

noncomputable def gval : Valuation O[X] (WithZero (Multiplicative ℤ)) where
  toFun := gv v
  map_zero' := by simp [gv]
  map_one' := by
    apply inj
    simp only
    rw [bridge, map_one, NNReal.coe_one, ← Polynomial.C_1, Polynomial.gaussNorm_C, map_one]
  map_mul' f g := by
    apply inj
    simp only
    rw [bridge, map_mul, NNReal.coe_mul, bridge, bridge,
      Polynomial.gaussNorm_mul (c := 1) (v.isNonarchimedean_intAdicAbv hb2) one_pos]
  map_add_le_max' f g := by
    apply Finset.sup_le
    intro i _
    rw [Polynomial.coeff_add]
    exact le_trans (v.intValuation.map_add _ _) (max_le_max (le_gv v f i) (le_gv v g i))

theorem gval_apply (f : O[X]) : gval v f = gv v f := rfl

theorem gv_ne_zero (f : O[X]) (hf : f ≠ 0) : gv v f ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, f.coeff i ≠ 0 := by
    by_contra h; push_neg at h; exact hf (Polynomial.ext h)
  intro h0
  have := le_gv v f i
  rw [h0] at this
  exact v.intValuation_ne_zero _ hi (le_antisymm this zero_le)

theorem gauss_ext (L : Type*) [CommRing L] [Algebra O[X] L] [IsFractionRing O[X] L] :
    ∃ w : Valuation L (WithZero (Multiplicative ℤ)),
      ∀ f : O[X], w (algebraMap O[X] L f) = gv v f := by
  have hS : nonZeroDivisors O[X] ≤ (gval v).supp.primeCompl := by
    intro f hf
    exact gv_ne_zero v f (nonZeroDivisors.ne_zero hf)
  exact ⟨(gval v).extendToLocalization hS L, fun f =>
    (Valuation.extendToLocalization_apply_map_apply _ hS L f).trans rfl⟩

end GaussKit

namespace KitB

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

/-- a non-rational constant is not in `K = ℚ(T)`. -/
theorem not_mem_bot {L : Type} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L]
    (c : L) (hc : IsIntegral ℚ c) (hcq : ∀ q : ℚ, c ≠ algebraMap ℚ L q) :
    c ∉ (⊥ : IntermediateField (RatFunc ℚ) L) := by
  rw [IntermediateField.mem_bot]
  rintro ⟨r, hr⟩
  set t := algebraMap (RatFunc ℚ) L RatFunc.X
  have hk := trans_k t trans_t
  set k := algebraicClosure ℚ L
  have : IsScalarTower ℚ k L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hck : c ∈ k := mem_algebraicClosure_iff'.mpr hc
  set ck : k := ⟨c, hck⟩
  have hrel : aeval t (RatFunc.num r) = c * aeval t (RatFunc.denom r) := by
    have hd0 : algebraMap ℚ[X] (RatFunc ℚ) (RatFunc.denom r) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
      exact RatFunc.denom_ne_zero r
    have e : algebraMap ℚ[X] (RatFunc ℚ) (RatFunc.num r) =
        r * algebraMap ℚ[X] (RatFunc ℚ) (RatFunc.denom r) := by
      rw [eq_comm, ← eq_div_iff hd0, RatFunc.num_div_denom]
    rw [← aeval_eq, ← aeval_eq, ← hr, ← map_mul, e]
  set Q : k[X] := (RatFunc.num r).map (algebraMap ℚ k) - C ck * (RatFunc.denom r).map (algebraMap ℚ k)
  have hQ : aeval t Q = 0 := by
    simp only [Q, map_sub, map_mul, aeval_C, Polynomial.aeval_map_algebraMap]
    rw [hrel]
    simp [ck]
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hcoef := congrArg (fun q => q.coeff (RatFunc.denom r).natDegree) h0
    simp only [Q, coeff_sub, coeff_C_mul, coeff_map, coeff_zero] at hcoef
    rw [(RatFunc.monic_denom r).coeff_natDegree, map_one, mul_one, sub_eq_zero] at hcoef
    apply hcq ((RatFunc.num r).coeff (RatFunc.denom r).natDegree)
    have := congrArg (fun z : k => (z : L)) hcoef
    simp only [ck] at this
    rw [← this]
    exact (RingHom.congr_fun (Subsingleton.elim ((algebraMap k L).comp (algebraMap ℚ k)) (algebraMap ℚ L)) _)
  exact hk ⟨Q, hQ0, hQ⟩

/-- degree: `K⟮c⟯ = ⊤` -/
theorem adjoin_top {L : Type} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L]
    [FiniteDimensional (RatFunc ℚ) L] (h3 : Module.finrank (RatFunc ℚ) L = 3)
    (c : L) (hc : IsIntegral ℚ c) (hcq : ∀ q : ℚ, c ≠ algebraMap ℚ L q) :
    (RatFunc ℚ)⟮c⟯ = ⊤ := by
  have hm := Module.finrank_mul_finrank (RatFunc ℚ) (RatFunc ℚ)⟮c⟯ L
  rw [h3] at hm
  have hd : Module.finrank (RatFunc ℚ) (RatFunc ℚ)⟮c⟯ ∣ 3 := ⟨_, hm.symm⟩
  rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h1 | h1
  · exfalso
    rw [IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff] at h1
    exact not_mem_bot c hc hcq h1
  · apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [h1, IntermediateField.finrank_top', h3]


section frac
variable {L : Type} [Field L] [Algebra ℤ L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L]

noncomputable def ev : (integralClosure ℤ L)[X] →+* L :=
  eval₂RingHom (algebraMap (integralClosure ℤ L) L) (algebraMap (RatFunc ℚ) L RatFunc.X)

theorem ev_inj : Function.Injective (ev (L := L)) := by
  have : @IsScalarTower ℤ ℚ L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  set k := algebraicClosure ℚ L
  have : IsScalarTower ℚ k L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ι : integralClosure ℤ L →+* k :=
    { toFun := fun x => ⟨x.1, mem_algebraicClosure_iff'.mpr (x.2.tower_top)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hι : Function.Injective ι := fun x y h => Subtype.ext (congrArg (fun z : k => (z : L)) h)
  refine (injective_iff_map_eq_zero (ev (L := L))).mpr ?_
  intro f hf
  by_contra hne
  apply trans_k (algebraMap (RatFunc ℚ) L RatFunc.X) trans_t
  refine ⟨f.map ι, (Polynomial.map_ne_zero_iff hι).mpr hne, ?_⟩
  rw [aeval_def, eval₂_map]
  exact hf

def Fr : Subfield L where
  carrier := {x | ∃ a s : (integralClosure ℤ L)[X], s ≠ 0 ∧ x * ev s = ev a}
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨a, s, hs, hx⟩ ⟨a', s', hs', hy⟩
    refine ⟨a * s' + a' * s, s * s', mul_ne_zero hs hs', ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← hx, ← hy]; ring
  mul_mem' := by
    rintro x y ⟨a, s, hs, hx⟩ ⟨a', s', hs', hy⟩
    refine ⟨a * a', s * s', mul_ne_zero hs hs', ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]; ring
  neg_mem' := by
    rintro x ⟨a, s, hs, hx⟩
    exact ⟨-a, s, hs, by rw [map_neg, ← hx]; ring⟩
  inv_mem' := by
    rintro x ⟨a, s, hs, hx⟩
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨0, 1, one_ne_zero, by simp⟩
    have hes : ev s ≠ 0 := fun h => hs (ev_inj (h.trans (map_zero _).symm))
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact (mul_ne_zero hx0 hes) hx
    refine ⟨s, a, ha, ?_⟩
    rw [← hx, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]

theorem rat_mem (q : ℚ) : algebraMap ℚ L q ∈ (Fr (L := L)) := by
  refine ⟨C (q.num : integralClosure ℤ L), C (q.den : integralClosure ℤ L), ?_, ?_⟩
  · rw [ne_eq, C_eq_zero]
    intro h
    have h' : ((q.den : integralClosure ℤ L) : L) = 0 := by rw [h]; rfl
    rw [show ((q.den : integralClosure ℤ L) : L) = algebraMap ℚ L (q.den : ℚ) by
      rw [map_natCast]; rfl] at h'
    have := (algebraMap ℚ L).injective (h'.trans (map_zero _).symm)
    exact q.den_nz (by exact_mod_cast this)
  · simp only [ev, coe_eval₂RingHom, eval₂_C, map_natCast, map_intCast]
    have := congrArg (algebraMap ℚ L) (Rat.mul_den_eq_num q)
    rwa [map_mul, map_natCast, map_intCast] at this

theorem t_mem : algebraMap (RatFunc ℚ) L RatFunc.X ∈ (Fr (L := L)) :=
  ⟨X, 1, one_ne_zero, by simp [ev]⟩

theorem K_mem (r : RatFunc ℚ) : algebraMap (RatFunc ℚ) L r ∈ (Fr (L := L)) := by
  have hpoly : ∀ p : ℚ[X], aeval (algebraMap (RatFunc ℚ) L RatFunc.X) p ∈ (Fr (L := L)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [aeval_monomial]
      exact mul_mem (rat_mem a) (pow_mem t_mem n)
  rw [← RatFunc.num_div_denom r, map_div₀, aeval_eq, aeval_eq]
  exact div_mem (hpoly _) (hpoly _)


theorem c_mem (c : L) (hc : IsIntegral ℚ c) : c ∈ (Fr (L := L)) := by
  have : @IsScalarTower ℤ ℚ L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨⟨y, hy⟩, hyc⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) c hc
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyc' : IsIntegral ℤ ((y : L) * c) := by
    have key := @Algebra.smul_def ℤ L _ _ ‹Algebra ℤ L› y c
    rw [eq_intCast] at key
    rw [← key]
    exact hyc
  have hyc'' : (y : L) * c ∈ integralClosure ℤ L := hyc'
  refine ⟨C ⟨(y : L) * c, hyc''⟩, C (y : integralClosure ℤ L), ?_, ?_⟩
  · rw [ne_eq, C_eq_zero]
    intro h
    have h' : ((y : integralClosure ℤ L) : L) = 0 := by rw [h]; rfl
    rw [show ((y : integralClosure ℤ L) : L) = algebraMap ℚ L (y : ℚ) by
      rw [map_intCast]; rfl] at h'
    have := (algebraMap ℚ L).injective (h'.trans (map_zero _).symm)
    exact hy0 (by exact_mod_cast this)
  · simp only [ev, coe_eval₂RingHom, eval₂_C, map_intCast]
    show c * (y : L) = (y : L) * c
    ring

theorem frac_all [FiniteDimensional (RatFunc ℚ) L] (h3 : Module.finrank (RatFunc ℚ) L = 3)
    (c : L) (hc : IsIntegral ℚ c) (hcq : ∀ q : ℚ, c ≠ algebraMap ℚ L q) (x : L) :
    x ∈ (Fr (L := L)) := by
  let F : IntermediateField (RatFunc ℚ) L := (Fr (L := L)).toIntermediateField (fun r => K_mem r)
  have hle : (RatFunc ℚ)⟮c⟯ ≤ F := adjoin_simple_le_iff.mpr (c_mem c hc)
  rw [adjoin_top h3 c hc hcq] at hle
  exact hle (IntermediateField.mem_top (x := x))

theorem isFrac [FiniteDimensional (RatFunc ℚ) L] (h3 : Module.finrank (RatFunc ℚ) L = 3)
    (c : L) (hc : IsIntegral ℚ c) (hcq : ∀ q : ℚ, c ≠ algebraMap ℚ L q) :
    @IsFractionRing (integralClosure ℤ L)[X] _ L _ (ev (L := L)).toAlgebra := by
  letI : Algebra (integralClosure ℤ L)[X] L := (ev (L := L)).toAlgebra
  exact
  { map_units := fun y => IsUnit.mk0 _ (fun h =>
      nonZeroDivisors.ne_zero y.2 (ev_inj (h.trans (map_zero _).symm)))
    surj := fun z => by
      obtain ⟨a, s, hs, h⟩ := frac_all h3 c hc hcq z
      exact ⟨(a, ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩), h⟩
    exists_of_eq := fun {x y} h => ⟨1, by rw [ev_inj h]⟩ }

end frac

end KitB

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2

open OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro P hP g h0 hk φ _ p hp v hv
  have hdeg : g.natDegree = 3 := by
    show (X ^ 3 + C (OMA.S_arxiv_2009_08622.genericCurve P).a₄ * X +
      C (OMA.S_arxiv_2009_08622.genericCurve P).a₆ : (RatFunc ℚ)[X]).natDegree = 3
    compute_degree!
  have hirr : Irreducible g :=
    (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr h0
  haveI : Fact (Irreducible g) := ⟨hirr⟩
  have hg0 : g ≠ 0 := hirr.ne_zero
  haveI : FiniteDimensional (RatFunc ℚ) (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  have h3 : Module.finrank (RatFunc ℚ) (AdjoinRoot g) = 3 := by
    rw [(AdjoinRoot.powerBasis hg0).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  push_neg at hk
  obtain ⟨c, hc, hcq⟩ := hk
  letI : Algebra (integralClosure ℤ (AdjoinRoot g))[X] (AdjoinRoot g) :=
    (KitB.ev (L := AdjoinRoot g)).toAlgebra
  haveI := KitB.isFrac h3 c hc (fun q h => hcq q h)
  obtain ⟨w, hw⟩ := GaussKit.gauss_ext v (AdjoinRoot g)
  have hφ : ∀ b : ℤ[X], φ b = algebraMap (integralClosure ℤ (AdjoinRoot g))[X] (AdjoinRoot g) (b.map (Int.castRingHom (integralClosure ℤ (AdjoinRoot g)))) := by
    have e : φ = (KitB.ev (L := AdjoinRoot g)).comp (Polynomial.mapRingHom (Int.castRingHom (integralClosure ℤ (AdjoinRoot g)))) := by
      apply Polynomial.ringHom_ext
      · intro a
        exact RingHom.congr_fun (RingHom.ext_int (φ.comp C)
          (((KitB.ev (L := AdjoinRoot g)).comp (Polynomial.mapRingHom
            (Int.castRingHom (integralClosure ℤ (AdjoinRoot g))))).comp C)) a
      · simp [φ, KitB.ev, AdjoinRoot.algebraMap_eq]
    intro b
    rw [e]
    rfl
  refine ⟨w, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, hq, hqx⟩ := hx
    have hle : ∀ b : ℤ[X], φ b ∈ w.integer := fun b => by
      rw [Valuation.mem_integer_iff, hφ, hw]
      exact GaussKit.gv_le_one _ _
    let ψ : ℤ[X] →+* w.integer := φ.codRestrict w.integer hle
    have hint : IsIntegral w.integer x := ⟨q.map ψ, hq.map ψ, by rw [eval₂_map]; exact hqx⟩
    exact (Valuation.integer.integers w).mem_of_integral hint
  · intro b hb
    rw [hφ, hw]
    apply le_antisymm (GaussKit.gv_le_one _ _)
    haveI : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨i, hi⟩ : ∃ i, ¬ (p : ℤ) ∣ b.coeff i := by
      by_contra hall
      push_neg at hall
      apply hb
      ext i
      rw [coeff_map, coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hall i
    have hcop : IsCoprime (p : ℤ) (b.coeff i) :=
      (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hi
    obtain ⟨u, t, hut⟩ := hcop
    have hnot : ((b.coeff i : ℤ) : integralClosure ℤ (AdjoinRoot g)) ∉ v.asIdeal := by
      intro hin
      have h1 : (u : integralClosure ℤ (AdjoinRoot g)) * (p : integralClosure ℤ (AdjoinRoot g)) + (t : integralClosure ℤ (AdjoinRoot g)) * ((b.coeff i : ℤ) : integralClosure ℤ (AdjoinRoot g)) = 1 := by
        have := congrArg (Int.cast : ℤ → integralClosure ℤ (AdjoinRoot g)) hut
        push_cast at this
        exact this
      apply v.isPrime.ne_top
      rw [Ideal.eq_top_iff_one, ← h1]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_left _ _ hin)
    have h1 : v.intValuation ((b.coeff i : ℤ) : integralClosure ℤ (AdjoinRoot g)) = 1 :=
      (v.intValuation_eq_one_iff_mem_primeCompl _).mpr hnot
    have := GaussKit.le_gv v (b.map (Int.castRingHom (integralClosure ℤ (AdjoinRoot g)))) i
    rw [coeff_map, eq_intCast, h1] at this
    exact this
  · intro x
    have e : (x : AdjoinRoot g) = algebraMap (integralClosure ℤ (AdjoinRoot g))[X] (AdjoinRoot g) (C x) := by
      show _ = KitB.ev (L := AdjoinRoot g) (C x)
      simp [KitB.ev]
    rw [e, hw, GaussKit.gv_C]
