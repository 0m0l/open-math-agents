import OMAStatements.S_mo_292053
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive resolution of MathOverflow 292053

We construct the normal `Q`-factorial complex projective surface
`X_0 = V_+(z_0 z_3 - z_1 z_2, z_4^2 - z_0 z_3)` in `P^4(C)`, isomorphic to `(P^1 x P^1) / mu_2`
where `mu_2` acts diagonally by `([x_0 : x_1], [y_0 : y_1]) |-> ([x_0 : -x_1], [y_0 : -y_1])`
(the classical 4-nodal degree-4 del Pezzo surface with four `A_1` singularities).

1. `X_0` is an integral, normal, `Q`-factorial projective surface: every Weil divisor `W` has
   `2 W` Cartier (in fact `2 W ~ a F_1 + b F_2` where `F_1, F_2` are the pullbacks of `O_{P^1}(1)`
   along the two conic-bundle projections `p_2, p_1 : X_0 -> P^1`).
2. `X_0` has a well-defined degree intersection pairing and Picard rank `rho(X_0) = 2`, with
   `N^1(X_0)_R` spanned by `[F_1], [F_2]` and `N_1(X_0)_R` dual to it.
3. The four half-fibers (lines in `P^4(C)`)
   `C_{1,0} = V_+(z_1, z_3, z_4)`, `C_{1,inf} = V_+(z_0, z_2, z_4)`,
   `C_{2,0} = V_+(z_2, z_3, z_4)`, `C_{2,inf} = V_+(z_0, z_1, z_4)`
   have intersection vectors `(F_1 . C, F_2 . C)` equal to `(0, 1), (0, 1), (1, 0), (1, 0)`,
   whereas every other irreducible curve `C` in `X_0` is either a smooth conic fiber with
   `(0, 2)` or `(2, 0)` or satisfies `F_1 . C >= 1` and `F_2 . C >= 1`.
4. Consequently `NE(X_0) = R_{>= 0} [C_{1,0}] + R_{>= 0} [C_{2,0}]` has two distinct extremal rays
   `R_1 = R_{>= 0} [C_{1,0}]` and `R_2 = R_{>= 0} [C_{2,0}]`, and the loci `Z_1, Z_2` covered by
   effective curves numerically equivalent to `C_{1,0}, C_{2,0}` are the disjoint unions of two
   lines `Z_1 = C_{1,0} u C_{1,inf}` and `Z_2 = C_{2,0} u C_{2,inf}`, both reducible Zariski-closed
   subvarieties of `X_0`.
-/

namespace MO292053Proof
noncomputable section
open OMA.S_mo_292053
open scoped Polynomial
open MvPolynomial
open Ideal (span subset_span span_le mem_span_singleton quotEquivOfEq pow_le_pow_right mul_mem_left mul_mem_right span_singleton_eq_bot span_singleton_prime span_singleton_pow span_singleton_le_iff_mem dvd_iff_le one_eq_top eq_top_of_isUnit_mem)
open Ideal.Quotient (mk_surjective eq_zero_iff_mem lift)
open ProjectiveVariety (IrredCurve divPairing curvePairing)
open Matrix (cons_val_zero cons_val_one cons_val)
open Finset (range sum_congr prod_congr sum_eq_zero sum_eq_single sum_mul mul_sum mem_range mem_univ mem_insert mem_singleton mem_erase subset_univ sup_le le_sup prod_mul_distrib prod_pow_eq_pow_sum add_sum_erase mul_prod_erase sum_range_succ sum_insert sum_nonneg exists_mem_eq_sup prod_eq_zero prod_pair notMem_singleton mem_insert_self mem_insert_of_mem sum_add_distrib sum_comm sum_ite_eq' prod_ne_zero_iff sum_sub_distrib mem_filter smul_sum)
open Finsupp (single sum_fintype weight_apply single_eq_same single_eq_of_ne single_apply coe_sub coe_smul lsum_single lsum_apply coe_add support_nonempty_iff)
open Submodule (span_induction smul_mem add_mem sum_mem)
open IsLocalization (mk' mk'_spec mk'_spec' mk'_surjective lift_eq AtPrime)
open IsFractionRing (to_map_ne_zero_of_mem_nonZeroDivisors)
open IntermediateField (adjoin mem_adjoin_simple_self adjoin_le_iff)
open Projectivization (mk_eq_mk_iff mk_rep)
open Module (finrank finrank_eq_card_basis Free Basis)
open Polynomial (natDegree natDegree_mul natDegree_comp natDegree_C natDegree_C_mul natDegree_X natDegree_X_pow natDegree_eq_zero_of_isUnit natDegree_le_iff_coeff_eq_zero le_natDegree_of_ne_zero leadingCoeff_ne_zero eval₂_eq_sum_range isPrimitive_iff_isUnit_of_C_dvd dvd_iff_isRoot mem_roots degree_eq_natDegree)
open UniqueFactorizationMonoid (exists_prime_factors toGCDMonoid normalizedFactors irreducible_of_normalized_factor)
open IsLocalRing (maximalIdeal mem_maximalIdeal)
open IsScalarTower (of_algebraMap_eq algebraMap_apply algebraMap_eq)
open Algebra (smul_def)
open Classical (choose choose_spec)
open Polynomial renaming X → pX, C → pC, aeval → paev, monomial → pmon
open MvPolynomial renaming C → mC, X → mX, homogeneousComponent → hCp, homogeneousComponent_isHomogeneous → hCpH, sum_homogeneousComponent → shCp, isHomogeneous_X → ihX, isHomogeneous_C → ihC, isHomogeneous_one → ih1, isHomogeneous_zero → ih0, mem_support_iff → mSup, IsHomogeneous → IsHom
open Finsupp renaming prod_of_support_subset → pSup, equivFunOnFinite → eFF
open IsFractionRing renaming injective → frInj
open Subtype renaming ext → sExt, val → sVal

open OMA.S_mo_292053
lemma eq_mul_inv_of_mul_eq₀ {G : Type*} [GroupWithZero G] {a b c : G}
    (hb : b ≠ 0) (h : a * b = c) : a = c * b⁻¹ := by
  rw [← h, mul_inv_cancel_right₀ hb]
lemma efSymm {α β : Type*} [Finite α] [Zero β] (f : α → β) (a : α) :
    eFF.symm f a = f a := rfl
lemma isHomog_sum {n d : ℕ} {ι : Type*} {s : Finset ι} {g : ι → HomogPoly n}
    (hg : ∀ i ∈ s, (g i).IsHomogeneous d) : (∑ i ∈ s, g i).IsHomogeneous d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ih0]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (hg a (mem_insert_self a s)).add
      (ih fun i hi => hg i (mem_insert_of_mem hi))
lemma homDeg_eq {n d : ℕ} {f : HomogPoly n} (hf : f.IsHomogeneous d) {m : Fin (n + 1) →₀ ℕ}
    (hm : f.coeff m ≠ 0) : Finsupp.degree m = d := by
  have hw := hf hm
  rw [Finsupp.degree_eq_weight_one]
  exact hw
lemma hc_self {n d : ℕ} {f : HomogPoly n} (hf : f.IsHomogeneous d) :
    hCp d f = f := by
  ext m; rw [coeff_homogeneousComponent]
  split_ifs with hm
  · rfl
  · symm; exact Classical.not_not.mp fun h => hm (homDeg_eq hf h)
lemma homComp_ne {n d k : ℕ} {f : HomogPoly n} (hf : f.IsHomogeneous d) (hk : d ≠ k) :
    hCp k f = 0 := by
  ext m; rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with hm
  · exact Classical.not_not.mp fun h => hk ((homDeg_eq hf h).symm.trans hm)
  · rfl
lemma homEval_smul {n d : ℕ} {f : HomogPoly n} (hf : f.IsHomogeneous d)
    (c : ℂ) (v : Fin (n + 1) → ℂ) :
    eval (c • v) f = c ^ d * eval v f := by
  classical
  rw [f.as_sum, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmd : ∑ i : Fin (n + 1), m i = d := by
    simpa [weight_apply, sum_fintype] using hf (mSup.mp hm)
  rw [eval_monomial, eval_monomial, pSup m (subset_univ _) _ (fun _ _ => pow_zero _), pSup m (subset_univ _) _ (fun _ _ => pow_zero _)]
  have hpr : (∏ x ∈ (Finset.univ : Finset (Fin (n + 1))), (c • v) x ^ m x) = c ^ d * ∏ x ∈ (Finset.univ : Finset (Fin (n + 1))), v x ^ m x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, hmd]
  rw [hpr]; ring
lemma vanishesAt_of_eval {n d : ℕ} {f : HomogPoly n} (hf : f.IsHomogeneous d)
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) (h0 : eval v f = 0) :
    vanishesAt f (Projectivization.mk ℂ v hv) := fun w hw hmw => by
  obtain ⟨a, rfl⟩ := (mk_eq_mk_iff ℂ w v hw hv).mp hmw
  change eval ((a : ℂ) • v) f = 0
  rw [homEval_smul hf, h0, mul_zero]
lemma homRename {n m d : ℕ} {f : HomogPoly n} (hf : f.IsHomogeneous d)
    (σ : Fin (n + 1) → Fin (m + 1)) : (rename σ f).IsHomogeneous d := by
  classical
  rw [f.as_sum, map_sum]
  refine isHomog_sum fun e he => ?_
  have hde : ∑ i : Fin (n + 1), e i = d := by
    simpa [weight_apply, sum_fintype] using hf (mSup.mp he)
  rw [monomial_eq, map_mul, pSup e (subset_univ _) _ (fun _ _ => pow_zero _), map_prod]
  have hpr : ∀ s : Finset (Fin (n + 1)), (∏ i ∈ s, (mX (σ i) : HomogPoly m) ^ e i).IsHomogeneous (∑ i ∈ s, e i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using ih1 (Fin (m + 1)) ℂ
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, sum_insert ha]
      simpa using ((ihX ℂ (σ a)).pow (e a)).mul ih
  simpa [rename_C, hde] using
    (ihC (Fin (m + 1)) (f.coeff e)).mul (hpr Finset.univ)

/-! ## Section 1. The variety `X_0 = V_+(z_0 z_3 - z_1 z_2, z_4^2 - z_0 z_3)` in `P^4(C)` -/

def mkAlgHomC {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →+* S)
    (hf : ∀ c : ℂ, f (algebraMap ℂ R c) = algebraMap ℂ S c) : R →ₐ[ℂ] S where
  toFun := f
  map_one' := f.map_one
  map_mul' := f.map_mul
  map_zero' := f.map_zero
  map_add' := f.map_add
  commutes' := hf
abbrev P4 : Type := HomogPoly 4
abbrev Bihom : Type := MvPolynomial (Fin 4) ℂ
abbrev ST : Type := MvPolynomial (Fin 2) ℂ
lemma st_totalDegree_mul {a b : ST} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).totalDegree = a.totalDegree + b.totalDegree := by
  classical
  refine le_antisymm (totalDegree_mul a b) ?_
  have hne : ∀ g : ST, g ≠ 0 → hCp g.totalDegree g ≠ 0 := fun g hg h0 => by
      obtain ⟨e, he, hed⟩ := g.support.exists_mem_eq_sup (support_nonempty.mpr hg)
        (fun m => Finsupp.degree m)
      exact mSup.mp he (by
        have hc := congr_arg (coeff e) h0
        rwa [coeff_homogeneousComponent, if_pos (by exact hed.symm), coeff_zero] at hc)
  obtain ⟨e, he⟩ := support_nonempty.mpr (mul_ne_zero (hne a ha) (hne b hb))
  have hhm := (hCpH a.totalDegree a).mul
    (hCpH b.totalDegree b)
  have hde : Finsupp.degree e = a.totalDegree + b.totalDegree := homDeg_eq hhm (mSup.mp he)
  have hce : (a * b).coeff e ≠ 0 := by
    have hsum : a * b = ∑ p ∈ range (a.totalDegree + 1), ∑ q ∈ range (b.totalDegree + 1), hCp p a * hCp q b := by
      conv_lhs => rw [← shCp a, ← shCp b, sum_mul]
      exact sum_congr rfl fun _ _ => mul_sum _ _ _
    rw [hsum, coeff_sum, sum_eq_single a.totalDegree
      (fun p hp hpa => by
        rw [coeff_sum]; refine sum_eq_zero fun q hq => by_contra fun hc => ?_
        have := homDeg_eq ((hCpH p a).mul
          (hCpH q b)) hc
        have := mem_range.mp hp; have := mem_range.mp hq; omega) (by simp),
      coeff_sum, sum_eq_single b.totalDegree
      (fun q hq hqb => by_contra fun hc => by
        have := homDeg_eq ((hCpH _ a).mul
          (hCpH q b)) hc
        have := mem_range.mp hq; omega) (by simp)]
    exact mSup.mp he
  rw [← hde, Finsupp.degree_apply]
  exact le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n)
    (mSup.mpr hce)
lemma irred_X_st (i : Fin 2) : Irreducible (mX i : ST) := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hd := st_totalDegree_mul (MvPolynomial.X_ne_zero (R := ℂ) i)
      (fun h0 : v = 0 => one_ne_zero (by rw [h0, mul_zero] at hv; exact hv.symm))
    rw [hv, totalDegree_one, totalDegree_X] at hd; omega
  · have ha : a ≠ 0 := fun h0 => MvPolynomial.X_ne_zero (R := ℂ) i (by simp [hab, h0])
    have hb : b ≠ 0 := fun h0 => MvPolynomial.X_ne_zero (R := ℂ) i (by simp [hab, h0])
    have hd := (congr_arg totalDegree hab).trans (st_totalDegree_mul ha hb)
    rw [totalDegree_X] at hd
    rcases (show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega) with h0 | h0
    · left; have he := totalDegree_eq_zero_iff_eq_C.mp h0; rw [he] at ha ⊢
      exact (Ne.isUnit fun hc => ha (by rw [hc, map_zero])).map mC
    · right; have he := totalDegree_eq_zero_iff_eq_C.mp h0; rw [he] at hb ⊢
      exact (Ne.isUnit fun hc => hb (by rw [hc, map_zero])).map mC
def zVar (i : Fin 5) : P4 := mX i
def Q1 : P4 := zVar 0 * zVar 3 - zVar 1 * zVar 2
def Q2 : P4 := zVar 4 ^ 2 - zVar 0 * zVar 3
def IX : Ideal P4 := span {Q1, Q2}
def phiGen : Fin 5 → Bihom
  | 0 => mX 0 ^ 2 * mX 2 ^ 2
  | 1 => mX 0 ^ 2 * mX 3 ^ 2
  | 2 => mX 1 ^ 2 * mX 2 ^ 2
  | 3 => mX 1 ^ 2 * mX 3 ^ 2
  | 4 => mX 0 * mX 1 * mX 2 * mX 3
def phiMap : P4 →ₐ[ℂ] Bihom := aeval phiGen
def redExp (e : Fin 5 →₀ ℕ) : Fin 5 →₀ ℕ :=
  let q := e 4 / 2
  let r := e 4 % 2
  let a := e 0 + q
  let d := e 3 + q
  let m := min a d
  eFF.symm ![a - m, e 1 + m, e 2 + m, d - m, r]
def phiExp (e : Fin 5 →₀ ℕ) : Fin 4 →₀ ℕ := eFF.symm
    ![2 * e 0 + 2 * e 1 + e 4, 2 * e 2 + 2 * e 3 + e 4, 2 * e 0 + 2 * e 2 + e 4, 2 * e 1 + 2 * e 3 + e 4]
lemma phiMap_monomial (e : Fin 5 →₀ ℕ) (c : ℂ) :
    phiMap (monomial e c) = monomial (phiExp e) c := by
  rw [phiMap, aeval_monomial, MvPolynomial.algebraMap_eq, pSup e (subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_five]
  simp only [Fin.isValue, phiGen]
  have h1 : (mX 0 ^ 2 * mX 2 ^ 2 : Bihom) ^ e 0 * (mX 0 ^ 2 * mX 3 ^ 2) ^ e 1 * (mX 1 ^ 2 * mX 2 ^ 2) ^ e 2 * (mX 1 ^ 2 * mX 3 ^ 2) ^ e 3 * (mX 0 * mX 1 * mX 2 * mX 3) ^ e 4 = mX 0 ^ (2 * e 0 + 2 * e 1 + e 4) *
      mX 1 ^ (2 * e 2 + 2 * e 3 + e 4) *
      mX 2 ^ (2 * e 0 + 2 * e 2 + e 4) *
      mX 3 ^ (2 * e 1 + 2 * e 3 + e 4) := by
    simp only [mul_pow, ← pow_mul]
    have hx : ∀ (v : Bihom) (a b c : ℕ), v ^ a * v ^ b * v ^ c = v ^ (a + b + c) := by
      intro v a b c; rw [← pow_add, ← pow_add]
    rw [← hx, ← hx, ← hx, ← hx]
    ring
  rw [h1, C_mul']
  have hprod : mX 0 ^ (2 * e 0 + 2 * e 1 + e 4) * mX 1 ^ (2 * e 2 + 2 * e 3 + e 4) * mX 2 ^ (2 * e 0 + 2 * e 2 + e 4) * mX 3 ^ (2 * e 1 + 2 * e 3 + e 4) = (monomial (phiExp e) (1 : ℂ) : Bihom) := by
    rw [monomial_eq, C_1, one_mul, pSup _ (subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [Fin.prod_univ_four]; rfl
  rw [hprod, smul_monomial, smul_eq_mul, mul_one]
def IsReducedExp (e : Fin 5 →₀ ℕ) : Prop := e 4 ≤ 1 ∧ (e 0 = 0 ∨ e 3 = 0)
lemma isReducedExp_redExp (e : Fin 5 →₀ ℕ) : IsReducedExp (redExp e) := by
  refine ⟨?_, ?_⟩
  · change e 4 % 2 ≤ 1; omega
  · change (e 0 + e 4 / 2) - min (e 0 + e 4 / 2) (e 3 + e 4 / 2) = 0 ∨ (e 3 + e 4 / 2) - min (e 0 + e 4 / 2) (e 3 + e 4 / 2) = 0
    omega
lemma phiExp_inj_on_reduced {e₁ e₂ : Fin 5 →₀ ℕ}
    (h1 : IsReducedExp e₁) (h2 : IsReducedExp e₂) (heq : phiExp e₁ = phiExp e₂) : e₁ = e₂ := by
  have hc0 : 2 * e₁ 0 + 2 * e₁ 1 + e₁ 4 = 2 * e₂ 0 + 2 * e₂ 1 + e₂ 4 :=
    congr_arg (fun f : Fin 4 →₀ ℕ => f 0) heq
  have hc1 : 2 * e₁ 2 + 2 * e₁ 3 + e₁ 4 = 2 * e₂ 2 + 2 * e₂ 3 + e₂ 4 :=
    congr_arg (fun f : Fin 4 →₀ ℕ => f 1) heq
  have hc2 : 2 * e₁ 0 + 2 * e₁ 2 + e₁ 4 = 2 * e₂ 0 + 2 * e₂ 2 + e₂ 4 :=
    congr_arg (fun f : Fin 4 →₀ ℕ => f 2) heq
  have hc3 : 2 * e₁ 1 + 2 * e₁ 3 + e₁ 4 = 2 * e₂ 1 + 2 * e₂ 3 + e₂ 4 :=
    congr_arg (fun f : Fin 4 →₀ ℕ => f 3) heq
  rcases h1 with ⟨hr1, ha1⟩
  rcases h2 with ⟨hr2, ha2⟩
  ext i
  fin_cases i <;> (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; omega)
lemma monomial_sub_redExp_mem_IX (e : Fin 5 →₀ ℕ) (c : ℂ) :
    monomial e c - monomial (redExp e) c ∈ IX := by
  have hQ1 : Q1 ∈ IX := subset_span (by simp)
  have hQ2 : Q2 ∈ IX := subset_span (by simp)
  have hpow_sub : ∀ (u v : P4), u - v ∈ IX → ∀ k : ℕ, u ^ k - v ^ k ∈ IX := by
    intro u v huv k
    induction k with
    | zero => simp
    | succ k ih =>
      have : u ^ (k + 1) - v ^ (k + 1) = u * (u ^ k - v ^ k) + v ^ k * (u - v) := by ring
      rw [this]
      exact IX.add_mem (IX.mul_mem_left u ih) (IX.mul_mem_left (v ^ k) huv)
  have hmono : ∀ d : Fin 5 →₀ ℕ, (monomial d c : P4) = mC c * (zVar 0 ^ d 0 * zVar 1 ^ d 1 * zVar 2 ^ d 2 * zVar 3 ^ d 3 * zVar 4 ^ d 4) := by
    intro d
    rw [monomial_eq, pSup _ (subset_univ _) _ (fun _ _ => pow_zero _)]
    simp only [Fin.prod_univ_five, Fin.isValue, zVar, mul_assoc]
  let q := e 4 / 2
  let r := e 4 % 2
  let a := e 0 + q
  let d := e 3 + q
  let m := min a d
  let eMid : Fin 5 →₀ ℕ := eFF.symm ![a, e 1, e 2, d, r]
  have hstep1 : monomial e c - monomial eMid c ∈ IX := by
    rw [hmono e, hmono eMid]
    change mC c * (zVar 0 ^ e 0 * zVar 1 ^ e 1 * zVar 2 ^ e 2 * zVar 3 ^ e 3 * zVar 4 ^ e 4) - mC c * (zVar 0 ^ a * zVar 1 ^ e 1 * zVar 2 ^ e 2 * zVar 3 ^ d * zVar 4 ^ r) ∈ IX
    have he4 : e 4 = 2 * q + r := by omega
    have hdiff : mC c * (zVar 0 ^ e 0 * zVar 1 ^ e 1 * zVar 2 ^ e 2 * zVar 3 ^ e 3 * zVar 4 ^ e 4) - mC c * (zVar 0 ^ a * zVar 1 ^ e 1 * zVar 2 ^ e 2 * zVar 3 ^ d * zVar 4 ^ r) =
      mC c * (zVar 0 ^ e 0 * zVar 1 ^ e 1 * zVar 2 ^ e 2 * zVar 3 ^ e 3 * zVar 4 ^ r) * ((zVar 4 ^ 2) ^ q - (zVar 0 * zVar 3) ^ q) := by
      simp only [a, d, he4, pow_add, pow_mul, mul_pow]; ring
    rw [hdiff]
    exact IX.mul_mem_left _ (hpow_sub _ _ hQ2 q)
  have hstep2 : monomial eMid c - monomial (redExp e) c ∈ IX := by
    rw [hmono eMid, hmono (redExp e)]
    change mC c * (zVar 0 ^ a * zVar 1 ^ e 1 * zVar 2 ^ e 2 * zVar 3 ^ d * zVar 4 ^ r) - mC c * (zVar 0 ^ (a - m) * zVar 1 ^ (e 1 + m) * zVar 2 ^ (e 2 + m) * zVar 3 ^ (d - m) * zVar 4 ^ r) ∈ IX
    have ha : a = (a - m) + m := by omega
    have hd : d = (d - m) + m := by omega
    have hdiff : mC c * (zVar 0 ^ a * zVar 1 ^ e 1 * zVar 2 ^ e 2 * zVar 3 ^ d * zVar 4 ^ r) - mC c * (zVar 0 ^ (a - m) * zVar 1 ^ (e 1 + m) * zVar 2 ^ (e 2 + m) * zVar 3 ^ (d - m) * zVar 4 ^ r) = mC c *
        (zVar 0 ^ (a - m) * zVar 1 ^ e 1 * zVar 2 ^ e 2 * zVar 3 ^ (d - m) * zVar 4 ^ r) *
        ((zVar 0 * zVar 3) ^ m - (zVar 1 * zVar 2) ^ m) := by
      have h1 : zVar 0 ^ a = zVar 0 ^ (a - m) * zVar 0 ^ m := by rw [← pow_add, ← ha]
      have h2 : zVar 3 ^ d = zVar 3 ^ (d - m) * zVar 3 ^ m := by rw [← pow_add, ← hd]
      rw [h1, h2]; simp only [pow_add, mul_pow]; ring
    rw [hdiff]
    exact IX.mul_mem_left _ (hpow_sub _ _ hQ1 m)
  have hsum := IX.add_mem hstep1 hstep2
  simpa using hsum
lemma ker_phiMap : RingHom.ker phiMap.toRingHom = IX := by
  apply le_antisymm
  · intro f hf
    classical
    let fred : P4 := f.support.sum (fun e => monomial (redExp e) (f.coeff e))
    have hsub : f - fred ∈ IX := by
      rw [show f - fred = (∑ e ∈ f.support, monomial e (f.coeff e)) - fred by
        congr 1; exact f.as_sum, ← sum_sub_distrib]
      exact IX.sum_mem fun e _ => monomial_sub_redExp_mem_IX e (f.coeff e)
    have hIX_le : IX ≤ RingHom.ker phiMap.toRingHom := by
      rw [IX, span_le]
      rintro g (rfl | rfl) <;>
        (change phiMap _ = 0
         simp only [Q1, Q2, zVar, map_sub, map_mul, map_pow, phiMap, aeval_X, phiGen]
         ring)
    have hfred_phi : phiMap fred = 0 := by
      have h1 : phiMap (f - fred) = 0 := hIX_le hsub
      have h2 : phiMap f = 0 := hf
      rw [map_sub, h2, zero_sub, neg_eq_zero] at h1
      exact h1
    have hfred_zero : fred = 0 := by
      ext e₀
      rw [coeff_zero]
      by_cases hred : IsReducedExp e₀
      · have hc := congr_arg (coeff (phiExp e₀)) hfred_phi
        simp only [fred, map_sum, phiMap_monomial, coeff_sum, coeff_monomial, coeff_zero] at hc ⊢
        refine (sum_congr rfl fun e _ => ?_).trans hc
        by_cases he : redExp e = e₀
        · rw [if_pos he, if_pos (congr_arg phiExp he)]
        · rw [if_neg he, if_neg (fun h => he (phiExp_inj_on_reduced (isReducedExp_redExp e) hred h))]
      · simp only [fred, coeff_sum, coeff_monomial]
        exact sum_eq_zero fun e _ => if_neg fun h => hred (by subst h; exact isReducedExp_redExp e)
    rw [hfred_zero, sub_zero] at hsub
    exact hsub
  · rw [IX, span_le]
    rintro g (rfl | rfl) <;>
      (change phiMap _ = 0
       simp only [Q1, Q2, zVar, map_sub, map_mul, map_pow, phiMap, aeval_X, phiGen]
       ring)
lemma phiMap_isHomogeneous {d : ℕ} {f : P4} (hf : f.IsHomogeneous d) :
    (phiMap f).IsHomogeneous (4 * d) := by
  classical
  rw [f.as_sum, map_sum]
  refine isHomog_sum fun e he => ?_
  rw [phiMap_monomial]
  by_cases hc : f.coeff e = 0
  · rw [hc, monomial_zero]; exact ih0 _ _ _
  · refine isHomogeneous_monomial _ ?_
    have hdeg : ∑ i : Fin 5, e i = d := by
      have hw := hf (mSup.mp he)
      simpa [weight_apply, sum_fintype] using hw
    change (phiExp e).sum (fun _ k => k) = 4 * d
    rw [sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    change (2 * e 0 + 2 * e 1 + e 4) + (2 * e 2 + 2 * e 3 + e 4) + (2 * e 0 + 2 * e 2 + e 4) + (2 * e 1 + 2 * e 3 + e 4) = 4 * d
    simp only [Fin.sum_univ_five, Fin.isValue] at hdeg
    omega
lemma isHomog_IX : IsHomogIdeal IX := by
  intro f hf d
  rw [← ker_phiMap, RingHom.mem_ker] at hf ⊢
  have hsum : phiMap f = ∑ k ∈ range (f.totalDegree + 1), phiMap (hCp k f) := by
    conv_lhs => rw [← shCp f]
    rw [map_sum]
  by_cases hd : d < f.totalDegree + 1
  · have hcomp := congr_arg (hCp (4 * d)) hsum
    have hf0 : phiMap f = 0 := hf
    rw [hf0, map_zero, map_sum] at hcomp
    symm
    refine (hcomp.trans (sum_eq_single d (fun k _ hkd => homComp_ne (phiMap_isHomogeneous (hCpH k f))
        (fun h => hkd (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) h)))
      (fun h => absurd (mem_range.mpr hd) h))).trans
      (hc_self (phiMap_isHomogeneous (hCpH d f)))
  · rw [homogeneousComponent_eq_zero d f (by omega), map_zero]
lemma isPrime_IX : IX.IsPrime := by
  rw [← ker_phiMap]
  exact RingHom.ker_isPrime phiMap.toRingHom
lemma zVar_notMem_IX (i : Fin 5) : zVar i ∉ IX := by
  rw [← ker_phiMap]
  intro h; change phiMap (zVar i) = 0 at h
  have he : zVar i = monomial (single i 1) (1 : ℂ) := by
    simp [zVar, mX]
  rw [he, phiMap_monomial] at h
  have hc := congr_arg (coeff (phiExp (single i 1))) h
  rw [coeff_monomial, if_pos rfl, coeff_zero] at hc
  exact one_ne_zero hc
lemma not_irrelevant_IX : ¬ irrelevantIdeal 4 ≤ IX := by
  intro h
  exact zVar_notMem_IX 0 (h (subset_span ⟨0, rfl⟩))
def X0 : ProjectiveVariety 4 where
  ideal := IX
  isHomog := isHomog_IX
  isPrime := isPrime_IX
  not_irrelevant := not_irrelevant_IX

/-! ### Four-fold coordinate symmetry, open charts `U_0..U_3`, and points of `X_0` -/

abbrev mkProjPt {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) : ProjPoint n := Projectivization.mk ℂ v hv
lemma one_not_vanishesAt {n : ℕ} (p : ProjPoint n) : ¬ vanishesAt 1 p := fun hv => one_ne_zero (by have h := hv p.rep p.rep_nonzero p.mk_rep; rwa [map_one] at h)
lemma van_iff {n d : ℕ} {f : HomogPoly n} (hf : f.IsHomogeneous d) (p : ProjPoint n) :
    vanishesAt f p ↔ eval p.rep f = 0 := by
  refine ⟨fun h => h p.rep p.rep_nonzero p.mk_rep, fun h0 w _ hmk => ?_⟩
  rw [← p.mk_rep, mk_eq_mk_iff] at hmk
  obtain ⟨u, rfl⟩ := hmk
  change eval ((u : ℂ) • p.rep) f = 0
  rw [homEval_smul hf, h0, mul_zero]
lemma vanishesAt_mk_iff {n d : ℕ} {f : HomogPoly n} (hf : f.IsHomogeneous d)
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    vanishesAt f (Projectivization.mk ℂ v hv) ↔ eval v f = 0 := by
  refine ⟨fun h => h v hv rfl, fun h0 w _ hmk => ?_⟩
  rw [mk_eq_mk_iff] at hmk; obtain ⟨u, rfl⟩ := hmk
  change eval ((u : ℂ) • v) f = 0
  rw [homEval_smul hf, h0, mul_zero]
lemma isHomog_Q1 : Q1.IsHomogeneous 2 := ((ihX ℂ 0).mul (ihX ℂ 3)).sub
    ((ihX ℂ 1).mul (ihX ℂ 2))
lemma isHomog_Q2 : Q2.IsHomogeneous 2 := ((ihX ℂ (4 : Fin 5)).pow 2).sub
    ((ihX ℂ 0).mul (ihX ℂ 3))
lemma mem_X0_carrier_iff {v : Fin (4 + 1) → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ X0.carrier ↔ v 0 * v 3 = v 1 * v 2 ∧ v 4 ^ 2 = v 0 * v 3 := by
  have hQ1h := isHomog_Q1
  have hQ2h := isHomog_Q2
  constructor
  · intro hp
    have h1 : eval v Q1 = 0 := hp 2 Q1 (subset_span (by simp)) hQ1h v hv rfl
    have h2 : eval v Q2 = 0 := hp 2 Q2 (subset_span (by simp)) hQ2h v hv rfl
    simp only [Q1, Q2, zVar, map_sub, map_mul, map_pow, eval_X, sub_eq_zero] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ d f hf hfh w _ hmk
    rw [mk_eq_mk_iff] at hmk
    obtain ⟨u, rfl⟩ := hmk
    have hev : eval v f = 0 := by
      have hmem : f ∈ span ({Q1, Q2} : Set P4) := hf
      refine span_induction (fun g hg => ?_) (map_zero _)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hmem
      rcases hg with rfl | rfl <;> simp [Q1, Q2, zVar, h1, h2]
    change eval ((u : ℂ) • v) f = 0
    rw [homEval_smul hfh, hev, mul_zero]
lemma isHomogIdeal_span_single {n d : ℕ} {g : HomogPoly n} (hg : g.IsHomogeneous d) :
    IsHomogIdeal (span ({g} : Set (HomogPoly n))) := by
  intro f hf m
  rw [mem_span_singleton] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  have hsum : g * q = ∑ k ∈ range (q.totalDegree + 1), g * hCp k q := by
    conv_lhs => rw [← shCp q]
    rw [mul_sum]
  have hc := congr_arg (hCp m) hsum
  rw [map_sum] at hc
  rw [hc]
  refine Finset.dvd_sum fun k _ => ?_
  have hgk : (g * hCp k q).IsHomogeneous (d + k) := hg.mul (hCpH k q)
  by_cases hk : d + k = m
  · rw [← hk, (hc_self hgk)]; exact dvd_mul_right g _
  · rw [homComp_ne hgk hk]; exact dvd_zero g
def chartU (i : Fin 4) : Set X0.carrier :=
  {p : X0.carrier | ¬ vanishesAt (zVar i.castSucc) p.1}
lemma isZariskiOpen_chartU (i : Fin 4) : X0.IsZariskiOpen (chartU i) := by
  refine ⟨span {zVar i.castSucc}, isHomogIdeal_span_single (ihX ℂ i.castSucc), ?_⟩
  ext p
  simp only [chartU, Set.mem_compl_iff, Set.mem_ofPred, not_not, projZeroLocus]
  refine ⟨fun hv _ f hf _ => ?_, fun hall => hall 1 (zVar i.castSucc) (subset_span rfl) (ihX ℂ i.castSucc)⟩
  rw [mem_span_singleton] at hf
  obtain ⟨q, rfl⟩ := hf
  exact fun w hw hmk => by rw [map_mul, hv w hw hmk, zero_mul]
lemma exists_mem_chartU (p : X0.carrier) : ∃ i : Fin 4, p ∈ chartU i := by
  by_contra hall
  push Not at hall
  let v := p.1.rep
  have hv : v ≠ 0 := p.1.rep_nonzero
  have hmk : Projectivization.mk ℂ v hv = p.1 := p.1.mk_rep
  have hv0 : ∀ i : Fin 4, v i.castSucc = 0 := fun i => by
    have hvi : vanishesAt (zVar i.castSucc) p.1 := not_not.mp (hall i)
    simpa [zVar] using hvi v hv hmk
  have hmem := (mem_X0_carrier_iff hv).mp (by rw [hmk]; exact p.2)
  have hv00 : v 0 = 0 := hv0 0
  have hv4 : v 4 = 0 := sq_eq_zero_iff.mp (by rw [hmem.2, hv00, zero_mul])
  exact hv (funext fun j => by
    fin_cases j
    · exact hv0 0
    · exact hv0 1
    · exact hv0 2
    · exact hv0 3
    · exact hv4)
def symPerm (i : Fin 4) : Fin 5 ≃ Fin 5 where
  toFun := match i with
    | 0 => ![0, 1, 2, 3, 4]
    | 1 => ![1, 0, 3, 2, 4]
    | 2 => ![2, 3, 0, 1, 4]
    | 3 => ![3, 2, 1, 0, 4]
  invFun := match i with
    | 0 => ![0, 1, 2, 3, 4]
    | 1 => ![1, 0, 3, 2, 4]
    | 2 => ![2, 3, 0, 1, 4]
    | 3 => ![3, 2, 1, 0, 4]
  left_inv j := by fin_cases i <;> fin_cases j <;> rfl
  right_inv j := by fin_cases i <;> fin_cases j <;> rfl
lemma symPerm_self (i : Fin 4) (j : Fin 5) : symPerm i (symPerm i j) = j := (symPerm i).left_inv j
lemma symPerm_zero (i : Fin 4) : symPerm i 0 = i.castSucc := by fin_cases i <;> rfl
lemma symPerm_castSucc (i : Fin 4) : symPerm i i.castSucc = 0 := by fin_cases i <;> rfl
def symPoly (i : Fin 4) : P4 ≃ₐ[ℂ] P4 := renameEquiv ℂ (symPerm i)
lemma symPoly_zVar (i : Fin 4) (j : Fin 5) : symPoly i (zVar j) = zVar (symPerm i j) := rename_X (symPerm i) j
lemma symPoly_invol (i : Fin 4) (f : P4) : symPoly i (symPoly i f) = f := by
  change (rename (symPerm i)) ((rename (symPerm i)) f) = f
  rw [rename_rename, show (symPerm i) ∘ (symPerm i) = id from funext (symPerm_self i),
    rename_id_apply]
lemma sym_hom (i : Fin 4) {d : ℕ} {f : P4} (hf : f.IsHomogeneous d) :
    (symPoly i f).IsHomogeneous d :=
  homRename hf (symPerm i)
lemma symPoly_mem_IX_iff (i : Fin 4) (f : P4) : symPoly i f ∈ IX ↔ f ∈ IX := by
  have hfwd : ∀ g ∈ IX, symPoly i g ∈ IX := by
    intro g hg
    refine span_induction (fun r hr => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact IX.add_mem ha hb)
      (fun a b _ hb => by rw [smul_eq_mul, map_mul]; exact IX.mul_mem_left _ hb) hg
    have hQ1 : Q1 ∈ IX := subset_span (by simp)
    have hQ2 : Q2 ∈ IX := subset_span (by simp)
    have hsX (j : Fin 4) (k : Fin 5) : symPoly j (zVar k) = zVar (symPerm j k) := rename_X (symPerm j) k
    have hq1 (j : Fin 4) : symPoly j Q1 ∈ IX := by
      have h : symPoly j Q1 = zVar (symPerm j 0) * zVar (symPerm j 3) - zVar (symPerm j 1) * zVar (symPerm j 2) := by simp only [Q1, map_sub, map_mul, hsX]
      rw [h]; fin_cases j
      · exact hQ1
      · exact (show zVar 1 * zVar 2 - zVar 0 * zVar 3 = -Q1 by unfold Q1; ring).symm ▸ IX.neg_mem hQ1
      · exact (show zVar 2 * zVar 1 - zVar 3 * zVar 0 = -Q1 by unfold Q1; ring).symm ▸ IX.neg_mem hQ1
      · exact (show zVar 3 * zVar 0 - zVar 2 * zVar 1 = Q1 by unfold Q1; ring).symm ▸ hQ1
    have hq2 (j : Fin 4) : symPoly j Q2 ∈ IX := by
      have h : symPoly j Q2 = zVar (symPerm j 4) ^ 2 - zVar (symPerm j 0) * zVar (symPerm j 3) := by simp only [Q2, map_sub, map_mul, map_pow, hsX]
      rw [h]; fin_cases j
      · exact hQ2
      · exact (show zVar 4 ^ 2 - zVar 1 * zVar 2 = Q2 + Q1 by unfold Q1 Q2; ring).symm ▸ IX.add_mem hQ2 hQ1
      · exact (show zVar 4 ^ 2 - zVar 2 * zVar 1 = Q2 + Q1 by unfold Q1 Q2; ring).symm ▸ IX.add_mem hQ2 hQ1
      · exact (show zVar 4 ^ 2 - zVar 3 * zVar 0 = Q2 by unfold Q2; ring).symm ▸ hQ2
    rcases hr with rfl | rfl
    · exact hq1 i
    · exact hq2 i
  exact ⟨fun h => symPoly_invol i f ▸ hfwd _ h, hfwd f⟩
def symCoord (i : Fin 4) : X0.CoordRing ≃+* X0.CoordRing where
  toFun := lift IX ((Ideal.Quotient.mk IX).comp (symPoly i).toRingHom)
    (fun f hf => eq_zero_iff_mem.mpr ((symPoly_mem_IX_iff i f).mpr hf))
  invFun := lift IX ((Ideal.Quotient.mk IX).comp (symPoly i).toRingHom)
    (fun f hf => eq_zero_iff_mem.mpr ((symPoly_mem_IX_iff i f).mpr hf))
  left_inv x := by
    obtain ⟨f, rfl⟩ := mk_surjective x
    exact congr_arg (Ideal.Quotient.mk IX) (symPoly_invol i f)
  right_inv x := by
    obtain ⟨f, rfl⟩ := mk_surjective x
    exact congr_arg (Ideal.Quotient.mk IX) (symPoly_invol i f)
  map_mul' := map_mul _
  map_add' := map_add _
lemma symFracHom_inj (i : Fin 4) :
    Function.Injective ((algebraMap X0.CoordRing X0.AmbientFrac).comp (symCoord i).toRingHom) :=
  fun _ _ h => (symCoord i).injective (frInj X0.CoordRing X0.AmbientFrac h)
def symFracHom (i : Fin 4) : X0.AmbientFrac →+* X0.AmbientFrac := IsFractionRing.lift (A := X0.CoordRing) (K := X0.AmbientFrac) (symFracHom_inj i)
lemma symFracHom_toFrac (i : Fin 4) (f : P4) :
    symFracHom i (X0.toFrac f) = X0.toFrac (symPoly i f) :=
  IsFractionRing.lift_algebraMap (A := X0.CoordRing) (K := X0.AmbientFrac) (symFracHom_inj i)
    (Ideal.Quotient.mk X0.ideal f)
lemma symFracHom_invol (i : Fin 4) (r : X0.AmbientFrac) :
    symFracHom i (symFracHom i r) = r := by
  have hc : (symFracHom i).comp (symFracHom i) = RingHom.id X0.AmbientFrac := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors X0.CoordRing)
    refine RingHom.ext fun q => ?_
    obtain ⟨f, rfl⟩ := mk_surjective q
    change symFracHom i (symFracHom i (X0.toFrac f)) = X0.toFrac f
    rw [symFracHom_toFrac, symFracHom_toFrac, symPoly_invol]
  exact DFunLike.congr_fun hc r
def symFrac (i : Fin 4) : X0.AmbientFrac ≃+* X0.AmbientFrac :=
  { symFracHom i with
    invFun := symFracHom i
    left_inv := symFracHom_invol i
    right_inv := symFracHom_invol i }
lemma symFrac_toFrac (i : Fin 4) (f : P4) :
    symFrac i (X0.toFrac f) = X0.toFrac (symPoly i f) :=
  symFracHom_toFrac i f
lemma symFrac_invol (i : Fin 4) (r : X0.AmbientFrac) : symFrac i (symFrac i r) = r := symFracHom_invol i r
def symProjPt (i : Fin 4) (p : ProjPoint 4) : ProjPoint 4 := Projectivization.mk ℂ (p.rep ∘ symPerm i) (fun h => p.rep_nonzero (funext fun j => by
    simpa [symPerm_self] using congr_fun h (symPerm i j)))
lemma vanishesAt_symPoly (i : Fin 4) (f : P4) (p : ProjPoint 4) :
    vanishesAt (symPoly i f) p ↔ vanishesAt f (symProjPt i p) := by
  constructor
  · intro h w _ hmk
    rw [show symProjPt i p = Projectivization.mk ℂ (p.rep ∘ symPerm i) _ from rfl, mk_eq_mk_iff] at hmk
    obtain ⟨u, rfl⟩ := hmk
    have hmk2 : Projectivization.mk ℂ ((u : ℂ) • p.rep)
        (smul_ne_zero u.ne_zero p.rep_nonzero) = p := by
      rw [← p.mk_rep, mk_eq_mk_iff]
      exact ⟨u, by ext j; simp [Units.smul_def]⟩
    have h0 := h ((u : ℂ) • p.rep) (smul_ne_zero u.ne_zero p.rep_nonzero) hmk2
    rwa [symPoly, renameEquiv_apply, eval_rename] at h0
  · intro h w hw hmk
    have hmk' : Projectivization.mk ℂ (w ∘ symPerm i)
        (fun h0 => hw (funext fun j => by simpa [symPerm_self] using congr_fun h0 (symPerm i j))) =
        symProjPt i p := by
      rw [← p.mk_rep, mk_eq_mk_iff] at hmk
      obtain ⟨u, rfl⟩ := hmk
      change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ (p.rep ∘ symPerm i) _
      rw [mk_eq_mk_iff]; exact ⟨u, funext fun j => rfl⟩
    simpa [symPoly, eval_rename] using h (w ∘ symPerm i) _ hmk'
def symPt (i : Fin 4) (p : X0.carrier) : X0.carrier := ⟨symProjPt i p.1, fun d f hf hfh => (vanishesAt_symPoly i f p.1).mp
      (p.2 d (symPoly i f) ((symPoly_mem_IX_iff i f).mpr hf) (sym_hom i hfh))⟩
lemma symPt_mem_chartU0 {i : Fin 4} {p : X0.carrier} (hp : p ∈ chartU i) :
    symPt i p ∈ chartU 0 := fun hv =>
  hp (by
    have h1 := (vanishesAt_symPoly i (zVar 0) p.1).mpr hv
    have hs : symPoly i (zVar 0) = zVar i.castSucc := by simp [symPoly, zVar, symPerm_zero]
    exact hs ▸ h1)
lemma isRatFunc_symFrac (i : Fin 4) {r : X0.AmbientFrac} (hr : X0.IsRatFunc r) :
    X0.IsRatFunc (symFrac i r) := by
  obtain ⟨d, f, g, hfh, hgh, hgn, heq⟩ := hr
  refine ⟨d, symPoly i f, symPoly i g, sym_hom i hfh, sym_hom i hgh, fun h => hgn ((symPoly_mem_IX_iff i g).mp h), ?_⟩
  rw [← symFrac_toFrac, ← symFrac_toFrac, ← map_mul, heq]
lemma isRegularAt_symFrac (i : Fin 4) (p : X0.carrier) (r : X0.AmbientFrac) :
    X0.IsRegularAt (symPt i p) (symFrac i r) ↔ X0.IsRegularAt p r := by
  constructor
  · rintro ⟨d, f, g, hfh, hgh, hgn, heq⟩
    refine ⟨d, symPoly i f, symPoly i g, sym_hom i hfh, sym_hom i hgh, fun h => hgn ((vanishesAt_symPoly i g p.1).mp h), ?_⟩
    have := congr_arg (symFrac i) heq
    rwa [map_mul, symFrac_invol, symFrac_toFrac, symFrac_toFrac] at this
  · rintro ⟨d, f, g, hfh, hgh, hgn, heq⟩
    refine ⟨d, symPoly i f, symPoly i g, sym_hom i hfh, sym_hom i hgh, fun h => hgn (by have h1 := (vanishesAt_symPoly i (symPoly i g) p.1).mpr h; rwa [symPoly_invol] at h1), ?_⟩
    rw [← symFrac_toFrac, ← symFrac_toFrac, ← map_mul, heq]

/-! ## Section 2. The affine chart `U_0`, invariant subring `R_0 = C[s, t]^tau`, and normality -/

def tauST : ST ≃ₐ[ℂ] ST := AlgEquiv.ofAlgHom
    (aeval ![-mX 0, -mX 1])
    (aeval ![-mX 0, -mX 1])
    (algHom_ext fun j => by fin_cases j <;> simp)
    (algHom_ext fun j => by fin_cases j <;> simp)
lemma tauST_invol (h : ST) : tauST (tauST h) = h := tauST.left_inv h
lemma tauST_monomial (e : Fin 2 →₀ ℕ) (c : ℂ) :
    tauST (monomial e c) = (-1 : ℂ) ^ (e 0 + e 1) • monomial e c := by
  simp only [tauST, AlgEquiv.ofAlgHom_apply, aeval_monomial, MvPolynomial.algebraMap_eq]
  rw [pSup _ (subset_univ _) _ (fun _ _ => pow_zero _)]
  simp only [Fin.prod_univ_two, Fin.isValue, cons_val_zero, cons_val_one]
  have hneg : ∀ (x : ST) (k : ℕ), (-x) ^ k = mC ((-1 : ℂ) ^ k) * x ^ k := fun x k => by
    rw [neg_eq_neg_one_mul, mul_pow]; congr 1
    rw [map_pow, map_neg, map_one]
  rw [hneg, hneg, monomial_eq, pSup _ (subset_univ _) _ (fun _ _ => pow_zero _)]
  simp only [Fin.prod_univ_two, Fin.isValue, smul_def, MvPolynomial.algebraMap_eq, pow_add, map_mul]
  ring
lemma tauST_coeff (p : ST) (e : Fin 2 →₀ ℕ) :
    (tauST p).coeff e = (-1 : ℂ) ^ (e 0 + e 1) * p.coeff e := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  simp_rw [tauST_monomial, coeff_smul, smul_eq_mul, coeff_monomial]
  rw [sum_eq_single e (fun b _ hb => by rw [if_neg hb, mul_zero])
    (fun hn => by rw [if_pos rfl, notMem_support_iff.mp hn, mul_zero]), if_pos rfl]
lemma tauST_mem_support {p : ST} {e : Fin 2 →₀ ℕ} (he : e ∈ (tauST p).support) :
    e ∈ p.support :=
  mSup.mpr fun h0 => mSup.mp he (by rw [tauST_coeff, h0, mul_zero])
def R0 : Subalgebra ℂ ST where
  carrier := {h : ST | tauST h = h}
  mul_mem' {a b} ha hb := by change tauST (a * b) = a * b; rw [map_mul, ha, hb]
  one_mem' := map_one tauST
  add_mem' {a b} ha hb := by change tauST (a + b) = a + b; rw [map_add, ha, hb]
  zero_mem' := map_zero tauST
  algebraMap_mem' c := tauST.commutes c
lemma mem_R0_iff (h : ST) : h ∈ R0 ↔ tauST h = h := Iff.rfl
lemma mem_R0_iff_even (h : ST) :
    h ∈ R0 ↔ ∀ e ∈ h.support, Even (e 0 + e 1) := by
  constructor
  · intro hh e he
    have hc := congr_arg (coeff e) (show tauST h = h from hh)
    conv_lhs at hc => rw [h.as_sum, map_sum]
    simp only [tauST_monomial, coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul] at hc
    rw [sum_eq_single e (fun d _ hde => by rw [if_neg hde, mul_zero])
      (fun hn => absurd he hn), if_pos rfl] at hc
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow, neg_one_mul] at hc
    exact mSup.mp he (by linear_combination -hc / 2)
  · intro heven
    change tauST h = h
    conv_lhs => rw [h.as_sum, map_sum]
    conv_rhs => rw [h.as_sum]
    exact sum_congr rfl fun e he => by rw [tauST_monomial, (heven e he).neg_one_pow, one_smul]
def hom0 : P4 →ₐ[ℂ] ST := aeval
    ![1, mX 1 ^ 2, mX 0 ^ 2, mX 0 ^ 2 * mX 1 ^ 2, mX 0 * mX 1]
lemma hom0_mem_R0 (f : P4) : hom0 f ∈ R0 := by
  have hext : tauST.toAlgHom.comp hom0 = hom0 := algHom_ext fun i => by fin_cases i <;> (simp [hom0, tauST]; try ring)
  exact AlgHom.congr_fun hext f
lemma hom0_z_iff {d : ℕ} {f : P4} (hf : f.IsHomogeneous d) :
    hom0 f = 0 ↔ f ∈ IX := by
  let sp : Bihom →ₐ[ℂ] ST := aeval ![1, mX 0, 1, mX 1]
  have hcomp : sp.comp phiMap = hom0 := algHom_ext fun i => by fin_cases i <;> (simp [sp, phiMap, phiGen, hom0]; try ring)
  constructor
  · intro h0
    rw [← ker_phiMap, RingHom.mem_ker]
    have hsp : sp (phiMap f) = 0 := (AlgHom.congr_fun hcomp f).trans h0
    have hbihom : ∀ e ∈ (phiMap f).support, e 0 + e 1 = 2 * d ∧ e 2 + e 3 = 2 * d := by
      classical
      intro e he
      have hc : (phiMap f).coeff e ≠ 0 := mSup.mp he
      have hsumf : (phiMap f).coeff e = ∑ e' ∈ f.support, if phiExp e' = e then f.coeff e' else 0 := by
        have hf' : phiMap f = ∑ e' ∈ f.support, monomial (phiExp e') (f.coeff e') := by
          conv_lhs => rw [f.as_sum]
          rw [map_sum]; exact sum_congr rfl fun e' _ => phiMap_monomial e' (f.coeff e')
        rw [hf', coeff_sum]
        exact sum_congr rfl fun e' _ => coeff_monomial _ _ _
      rw [hsumf] at hc
      obtain ⟨e', he', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      by_cases hpe : phiExp e' = e
      · have hdeg : e' 0 + e' 1 + e' 2 + e' 3 + e' 4 = d := by
          have hw := hf (mSup.mp he')
          have hw' : ∑ i : Fin 5, e' i = d := by
            simpa [weight_apply, sum_fintype] using hw
          simpa only [Fin.sum_univ_five, Fin.isValue, add_assoc] using hw'
        subst hpe
        change (2 * e' 0 + 2 * e' 1 + e' 4) + (2 * e' 2 + 2 * e' 3 + e' 4) = 2 * d ∧ (2 * e' 0 + 2 * e' 2 + e' 4) + (2 * e' 1 + 2 * e' 3 + e' 4) = 2 * d
        omega
      · rw [if_neg hpe] at hne; exact absurd rfl hne
    have hsp_mono : ∀ e : Fin 4 →₀ ℕ, ∀ c : ℂ, sp (monomial e c) = monomial (eFF.symm ![e 1, e 3]) c := fun e c => by
      simp only [sp, aeval_monomial, MvPolynomial.algebraMap_eq]
      rw [pSup _ (subset_univ _) _ (fun _ _ => pow_zero _), monomial_eq, pSup _ (subset_univ _) _ (fun _ _ => pow_zero _)]
      rw [Fin.prod_univ_four, Fin.prod_univ_two]
      change mC c * (1 ^ e 0 * mX 0 ^ e 1 * 1 ^ e 2 * mX 1 ^ e 3) = mC c * (mX 0 ^ e 1 * mX 1 ^ e 3)
      simp only [one_pow, one_mul, mul_one]
    ext e
    rw [coeff_zero]
    by_contra hne
    have he : e ∈ (phiMap f).support := mSup.mpr hne
    have hde := hbihom e he
    have hc := congr_arg (coeff (eFF.symm ![e 1, e 3])) hsp
    conv_lhs at hc => rw [(phiMap f).as_sum, map_sum]
    simp only [hsp_mono, coeff_sum, coeff_monomial, coeff_zero] at hc
    rw [sum_eq_single e (fun e' he' hne' => if_neg fun h => hne' (by
      have hde' := hbihom e' he'
      have h1 : e' 1 = e 1 := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) h
      have h3 : e' 3 = e 3 := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) h
      ext j; fin_cases j <;> (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; omega)))
      (fun hn => absurd he hn), if_pos rfl] at hc
    exact hne hc
  · intro hf
    rw [← ker_phiMap, RingHom.mem_ker] at hf
    have hf0 : phiMap f = 0 := hf
    rw [← AlgHom.congr_fun hcomp f, AlgHom.comp_apply, hf0, map_zero]
def liftR0 (a : ST) (d : ℕ) : P4 := a.support.sum fun e =>
    let p := e 0 / 2
    let q := e 1 / 2
    let r := e 0 % 2
    mC (a.coeff e) * (zVar 0 ^ (d - (p + q + r)) * zVar 1 ^ q * zVar 2 ^ p * zVar 4 ^ r)
lemma liftR0_sp {a : ST} (ha : a ∈ R0) {d : ℕ}
    (hd : ∀ e ∈ a.support, e 0 / 2 + e 1 / 2 + e 0 % 2 ≤ d) :
    (liftR0 a d).IsHomogeneous d ∧ hom0 (liftR0 a d) = a := by
  have heven := (mem_R0_iff_even a).mp ha
  constructor
  · refine isHomog_sum fun e he => ?_
    have hle := hd e he
    have hterm : (zVar 0 ^ (d - (e 0 / 2 + e 1 / 2 + e 0 % 2)) * zVar 1 ^ (e 1 / 2) * zVar 2 ^ (e 0 / 2) * zVar 4 ^ (e 0 % 2)).IsHomogeneous d := by
      have h0 := (ihX ℂ (0 : Fin 5)).pow
        (d - (e 0 / 2 + e 1 / 2 + e 0 % 2))
      have h1 := (ihX ℂ (1 : Fin 5)).pow (e 1 / 2)
      have h2 := (ihX ℂ (2 : Fin 5)).pow (e 0 / 2)
      have h4 := (ihX ℂ (4 : Fin 5)).pow (e 0 % 2)
      have hm := ((h0.mul h1).mul h2).mul h4
      simpa only [zVar, one_mul, show d - (e 0 / 2 + e 1 / 2 + e 0 % 2) + e 1 / 2 + e 0 / 2 + e 0 % 2 = d by omega] using hm
    simpa only [zVar, zero_add] using (ihC (Fin 5) (a.coeff e)).mul hterm
  · simp only [liftR0, map_sum, map_mul, map_pow, aeval_C, MvPolynomial.algebraMap_eq, hom0, zVar, aeval_X, cons_val_zero, cons_val_one, cons_val, one_pow, one_mul]
    conv_rhs => rw [a.as_sum]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨k, hk⟩ := heven e he
    have hr : e 1 % 2 = e 0 % 2 := by omega
    rw [monomial_eq, pSup _ (subset_univ _) _ (fun _ _ => pow_zero _)]
    simp only [Fin.prod_univ_two, Fin.isValue, mul_pow, ← pow_mul]
    congr 1
    have h0 : (mX 1 : ST) ^ (2 * (e 1 / 2)) * mX 0 ^ (2 * (e 0 / 2)) * (mX 0 ^ (e 0 % 2) * mX 1 ^ (e 0 % 2)) = (mX 0 ^ (2 * (e 0 / 2)) * mX 0 ^ (e 0 % 2)) * (mX 1 ^ (2 * (e 1 / 2)) * mX 1 ^ (e 0 % 2)) := by ring
    rw [h0, ← pow_add, ← pow_add, show 2 * (e 0 / 2) + e 0 % 2 = e 0 by omega,
      show 2 * (e 1 / 2) + e 0 % 2 = e 1 by omega]
lemma exists_liftR0Hom_deg (a : ST) :
    ∃ d : ℕ, ∀ e ∈ a.support, e 0 / 2 + e 1 / 2 + e 0 % 2 ≤ d :=
  ⟨a.support.sup (fun x => x 0 / 2 + x 1 / 2 + x 0 % 2), fun _ he => le_sup (f := fun x : Fin 2 →₀ ℕ => x 0 / 2 + x 1 / 2 + x 0 % 2) he⟩
def hom0Coord : X0.CoordRing →+* ST := lift IX hom0.toRingHom fun f hf => by
    change hom0 f = 0
    have hsum : hom0 f = ∑ k ∈ range (f.totalDegree + 1), hom0 (hCp k f) := by
      rw [← map_sum]; congr 1; exact (shCp f).symm
    rw [hsum]
    exact sum_eq_zero fun k _ => (hom0_z_iff (hCpH k f)).mpr
        (isHomog_IX f hf k)
lemma toFrac_z0_ne_zero : X0.toFrac (zVar 0) ≠ 0 := fun h => zVar_notMem_IX 0 (eq_zero_iff_mem.mp
    (frInj X0.CoordRing X0.AmbientFrac (h.trans (map_zero _).symm)))
def degR0 (a : ST) : ℕ := a.support.sup fun x => x 0 / 2 + x 1 / 2 + x 0 % 2
lemma le_degR0 (a : ST) : ∀ x ∈ a.support, x 0 / 2 + x 1 / 2 + x 0 % 2 ≤ degR0 a := fun _ hx => le_sup (f := fun x : Fin 2 →₀ ℕ => x 0 / 2 + x 1 / 2 + x 0 % 2) hx
lemma toFrac_eq_of_hom0_eq {d : ℕ} {f g : P4} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (heq : hom0 f = hom0 g) : X0.toFrac f = X0.toFrac g := sub_eq_zero.mp (by
  have hm : f - g ∈ IX := (hom0_z_iff (hf.sub hg)).mp (by rw [map_sub, heq, sub_self])
  have h0 : X0.toFrac (f - g) = 0 := by
    rw [ProjectiveVariety.toFrac, (eq_zero_iff_mem (I := X0.ideal)).mpr hm, map_zero]
  simpa only [ProjectiveVariety.toFrac, map_sub] using h0)
lemma toFrac_liftR0Hom_eq {a : ST} (ha : a ∈ R0) {d : ℕ}
    (hd : ∀ x ∈ a.support, x 0 / 2 + x 1 / 2 + x 0 % 2 ≤ d) :
    X0.toFrac (liftR0 a (degR0 a)) * (X0.toFrac (zVar 0) ^ degR0 a)⁻¹ = X0.toFrac (liftR0 a d) * (X0.toFrac (zVar 0) ^ d)⁻¹ := by
  have h1 := liftR0_sp ha (le_degR0 a)
  have h2 := liftR0_sp ha hd
  have hz0 := ihX ℂ (0 : Fin 5)
  have hhom1 : (liftR0 a (degR0 a) * zVar 0 ^ d).IsHomogeneous (degR0 a + d) := by
    simpa only [zVar, one_mul] using h1.1.mul (hz0.pow d)
  have hhom2 : (liftR0 a d * zVar 0 ^ degR0 a).IsHomogeneous (degR0 a + d) := by
    simpa only [zVar, one_mul, add_comm d] using h2.1.mul (hz0.pow (degR0 a))
  have hz1 : hom0 (zVar 0) = 1 := by simp [hom0, zVar]
  have hq : X0.toFrac (liftR0 a (degR0 a)) * X0.toFrac (zVar 0) ^ d = X0.toFrac (liftR0 a d) * X0.toFrac (zVar 0) ^ degR0 a := by
    simpa only [ProjectiveVariety.toFrac, map_mul, map_pow] using
      toFrac_eq_of_hom0_eq hhom1 hhom2 (by
        rw [map_mul, map_mul, map_pow, map_pow, hz1, one_pow, one_pow, mul_one, mul_one, h1.2, h2.2])
  have hz := toFrac_z0_ne_zero
  field_simp [hz]; linear_combination hq
def toFracR0 : R0 →ₐ[ℂ] X0.AmbientFrac where
  toFun a := X0.toFrac (liftR0 a.1 (degR0 a.1)) * (X0.toFrac (zVar 0) ^ degR0 a.1)⁻¹
  map_one' := by
    have h0 : ∀ x ∈ (1 : ST).support, x 0 / 2 + x 1 / 2 + x 0 % 2 ≤ 0 := fun x hx => by
      have : x = 0 := by simpa [support_one] using hx
      simp [this]
    change X0.toFrac (liftR0 1 (degR0 1)) * (X0.toFrac (zVar 0) ^ degR0 1)⁻¹ = 1
    rw [toFrac_liftR0Hom_eq R0.one_mem h0, pow_zero, inv_one, mul_one, toFrac_eq_of_hom0_eq (liftR0_sp R0.one_mem h0).1 (ih1 _ _)
        ((liftR0_sp R0.one_mem h0).2.trans (map_one hom0).symm)]
    exact map_one _
  map_zero' := by simp [liftR0, ProjectiveVariety.toFrac]
  map_add' a b := by
    let d := max (degR0 (a.1 + b.1)) (max (degR0 a.1) (degR0 b.1))
    have hda : ∀ x ∈ a.1.support, x 0 / 2 + x 1 / 2 + x 0 % 2 ≤ d := fun x hx => (le_degR0 a.1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hdb : ∀ x ∈ b.1.support, x 0 / 2 + x 1 / 2 + x 0 % 2 ≤ d := fun x hx => (le_degR0 b.1 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hdab : ∀ x ∈ (a.1 + b.1).support, x 0 / 2 + x 1 / 2 + x 0 % 2 ≤ d := fun x hx => (le_degR0 _ x hx).trans (le_max_left _ _)
    change X0.toFrac (liftR0 (a.1 + b.1) (degR0 (a.1 + b.1))) * (X0.toFrac (zVar 0) ^ degR0 (a.1 + b.1))⁻¹ = X0.toFrac (liftR0 a.1 (degR0 a.1)) * (X0.toFrac (zVar 0) ^ degR0 a.1)⁻¹ +
      X0.toFrac (liftR0 b.1 (degR0 b.1)) * (X0.toFrac (zVar 0) ^ degR0 b.1)⁻¹
    have hab2 : a.1 + b.1 ∈ R0 := (a + b).2
    rw [toFrac_liftR0Hom_eq hab2 hdab, toFrac_liftR0Hom_eq a.2 hda, toFrac_liftR0Hom_eq b.2 hdb, ← add_mul, toFrac_eq_of_hom0_eq (liftR0_sp hab2 hdab).1
        ((liftR0_sp a.2 hda).1.add (liftR0_sp b.2 hdb).1)
        (by rw [map_add, (liftR0_sp a.2 hda).2, (liftR0_sp b.2 hdb).2]
            exact (liftR0_sp hab2 hdab).2),
      show X0.toFrac (liftR0 a.1 d + liftR0 b.1 d) = X0.toFrac (liftR0 a.1 d) + X0.toFrac (liftR0 b.1 d) by
        simp only [ProjectiveVariety.toFrac, map_add]]
  map_mul' a b := by
    let da := degR0 a.1; let db := degR0 b.1; let d := max (degR0 (a.1 * b.1)) (da + db)
    have hdab : ∀ x ∈ (a.1 * b.1).support, x 0 / 2 + x 1 / 2 + x 0 % 2 ≤ d := fun x hx => (le_degR0 _ x hx).trans (le_max_left _ _)
    have hle : da + db ≤ d := le_max_right _ _
    have hmulh : (liftR0 a.1 da * liftR0 b.1 db * zVar 0 ^ (d - (da + db))).IsHomogeneous d := by
      have hz0p : (zVar 0 ^ (d - (da + db))).IsHomogeneous (d - (da + db)) := by
        simpa only [zVar, one_mul] using (ihX ℂ (0 : Fin 5)).pow (d - (da + db))
      have htot := ((liftR0_sp a.2 (le_degR0 a.1)).1.mul (liftR0_sp b.2 (le_degR0 b.1)).1).mul hz0p
      rwa [show da + db + (d - (da + db)) = d by omega] at htot
    have hz1 : hom0 (zVar 0) = 1 := by simp [hom0, zVar]
    change X0.toFrac (liftR0 (a.1 * b.1) (degR0 (a.1 * b.1))) * (X0.toFrac (zVar 0) ^ degR0 (a.1 * b.1))⁻¹ = (X0.toFrac (liftR0 a.1 da) * (X0.toFrac (zVar 0) ^ da)⁻¹) *
      (X0.toFrac (liftR0 b.1 db) * (X0.toFrac (zVar 0) ^ db)⁻¹)
    have hab2 : a.1 * b.1 ∈ R0 := (a * b).2
    rw [toFrac_liftR0Hom_eq hab2 hdab, toFrac_eq_of_hom0_eq (liftR0_sp hab2 hdab).1 hmulh (by
        rw [map_mul, map_mul, map_pow, hz1, one_pow, mul_one, (liftR0_sp a.2 (le_degR0 a.1)).2, (liftR0_sp b.2 (le_degR0 b.1)).2]
        exact (liftR0_sp hab2 hdab).2)]
    have hfm : X0.toFrac (liftR0 a.1 da * liftR0 b.1 db * zVar 0 ^ (d - (da + db))) = X0.toFrac (liftR0 a.1 da) * X0.toFrac (liftR0 b.1 db) * X0.toFrac (zVar 0) ^ (d - (da + db)) := by simp [ProjectiveVariety.toFrac]
    have hdsp : X0.toFrac (zVar 0) ^ d = X0.toFrac (zVar 0) ^ da * X0.toFrac (zVar 0) ^ db * X0.toFrac (zVar 0) ^ (d - (da + db)) := by
      rw [← pow_add, ← pow_add, show da + db + (d - (da + db)) = d by omega]
    have hz := toFrac_z0_ne_zero
    rw [hfm, hdsp]; field_simp [hz]
  commutes' c := by
    have h0 : ∀ x ∈ (algebraMap ℂ ST c).support, x 0 / 2 + x 1 / 2 + x 0 % 2 ≤ 0 := fun x hx => by
      have : x = 0 := by_contra fun h => mSup.mp hx
        (by rw [MvPolynomial.algebraMap_eq, coeff_C, if_neg (Ne.symm h)])
      simp [this]
    change X0.toFrac (liftR0 (algebraMap ℂ ST c) (degR0 (algebraMap ℂ ST c))) * (X0.toFrac (zVar 0) ^ degR0 (algebraMap ℂ ST c))⁻¹ = algebraMap ℂ X0.AmbientFrac c
    rw [toFrac_liftR0Hom_eq (R0.algebraMap_mem c) h0, pow_zero, inv_one, mul_one, toFrac_eq_of_hom0_eq (liftR0_sp (R0.algebraMap_mem c) h0).1
        (ihC (Fin 5) c)
        ((liftR0_sp (R0.algebraMap_mem c) h0).2.trans (by simp [MvPolynomial.algebraMap_eq]))]
    exact (algebraMap_apply ℂ X0.CoordRing X0.AmbientFrac c).symm
lemma toFracR0_hom0 {d : ℕ} {f : P4} (hf : f.IsHomogeneous d) :
    toFracR0 ⟨hom0 f, hom0_mem_R0 f⟩ = X0.toFrac f * (X0.toFrac (zVar 0) ^ d)⁻¹ := by
  let a := hom0 f; let m := max (degR0 a) d
  have hm : ∀ x ∈ a.support, x 0 / 2 + x 1 / 2 + x 0 % 2 ≤ m := fun x hx => (le_degR0 a x hx).trans (le_max_left _ _)
  have hfh : (f * zVar 0 ^ (m - d)).IsHomogeneous m := by
    simpa only [zVar, one_mul, show d + (m - d) = m by omega] using
      hf.mul ((ihX ℂ (0 : Fin 5)).pow (m - d))
  have hz1 : hom0 (zVar 0) = 1 := by simp [hom0, zVar]
  change X0.toFrac (liftR0 a (degR0 a)) * (X0.toFrac (zVar 0) ^ degR0 a)⁻¹ = _
  rw [toFrac_liftR0Hom_eq (hom0_mem_R0 f) hm, toFrac_eq_of_hom0_eq (liftR0_sp (hom0_mem_R0 f) hm).1 hfh (by
      rw [map_mul, map_pow, hz1, one_pow, mul_one]; exact (liftR0_sp (hom0_mem_R0 f) hm).2)]
  have hfm : X0.toFrac (f * zVar 0 ^ (m - d)) = X0.toFrac f * X0.toFrac (zVar 0) ^ (m - d) := by
    simp [ProjectiveVariety.toFrac]
  have hmsp : X0.toFrac (zVar 0) ^ m = X0.toFrac (zVar 0) ^ d * X0.toFrac (zVar 0) ^ (m - d) := by
    rw [← pow_add, show d + (m - d) = m by omega]
  rw [hfm, hmsp]; field_simp [toFrac_z0_ne_zero]
lemma toFracR0_injective : Function.Injective toFracR0 := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply sExt
  let da := a.1.support.sup (fun e => e 0 / 2 + e 1 / 2 + e 0 % 2)
  have hspec := liftR0_sp a.2 (d := da)
    (fun e he => le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he)
  have h0 : X0.toFrac (liftR0 a.1 da) * (X0.toFrac (zVar 0) ^ da)⁻¹ = 0 := ha
  have hf0 : X0.toFrac (liftR0 a.1 da) = 0 := (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (pow_ne_zero da toFrac_z0_ne_zero))
  have hmem : liftR0 a.1 da ∈ IX := eq_zero_iff_mem.mp
    (frInj X0.CoordRing X0.AmbientFrac (hf0.trans (map_zero _).symm))
  exact hspec.2.symm.trans ((hom0_z_iff hspec.1).mpr hmem)
lemma isRatFunc_iff_R0 (r : X0.AmbientFrac) :
    X0.IsRatFunc r ↔ ∃ a b : R0, b ≠ 0 ∧ r * toFracR0 b = toFracR0 a := by
  constructor
  · rintro ⟨d, f, g, hfh, hgh, hgn, heq⟩
    refine ⟨⟨hom0 f, hom0_mem_R0 f⟩, ⟨hom0 g, hom0_mem_R0 g⟩, fun h => hgn ((hom0_z_iff hgh).mp (congr_arg sVal h)), ?_⟩
    rw [toFracR0_hom0 hfh, toFracR0_hom0 hgh, ← mul_assoc, heq]
  · rintro ⟨a, b, hbnz, heq⟩
    let da := a.1.support.sup (fun e => e 0 / 2 + e 1 / 2 + e 0 % 2)
    let db := b.1.support.sup (fun e => e 0 / 2 + e 1 / 2 + e 0 % 2)
    let d := max da db
    have hsa := liftR0_sp a.2 (d := d) (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
        (le_max_left _ _))
    have hsb := liftR0_sp b.2 (d := d) (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
        (le_max_right _ _))
    refine ⟨d, liftR0 a.1 d, liftR0 b.1 d, hsa.1, hsb.1, fun h => hbnz (sExt (hsb.2.symm.trans ((hom0_z_iff hsb.1).mpr h))), ?_⟩
    have ha' : toFracR0 a = X0.toFrac (liftR0 a.1 d) * (X0.toFrac (zVar 0) ^ d)⁻¹ := by
      simpa [hsa.2] using toFracR0_hom0 hsa.1
    have hb' : toFracR0 b = X0.toFrac (liftR0 b.1 d) * (X0.toFrac (zVar 0) ^ d)⁻¹ := by
      simpa [hsb.2] using toFracR0_hom0 hsb.1
    rw [ha', hb', ← mul_assoc] at heq
    exact mul_right_cancel₀ (inv_ne_zero (pow_ne_zero d toFrac_z0_ne_zero)) heq
lemma exists_st_of_mem_chartU0 {p : X0.carrier} (hp : p ∈ chartU 0) :
    ∃ s₀ t₀ : ℂ, ∀ {d : ℕ} {f : P4}, f.IsHomogeneous d → (vanishesAt f p.1 ↔ eval ![s₀, t₀] (hom0 f) = 0) := by
  let v := p.1.rep
  have hv : v ≠ 0 := p.1.rep_nonzero
  have hmk : Projectivization.mk ℂ v hv = p.1 := p.1.mk_rep
  have hv0 : v 0 ≠ 0 := fun h => hp ((van_iff (ihX ℂ 0) p.1).mpr
    (by simpa [zVar] using h))
  have hmem := (mem_X0_carrier_iff hv).mp (hmk.symm ▸ p.2)
  let u₁ : ℂ := v 1 / v 0
  let u₂ : ℂ := v 2 / v 0
  let u₃ : ℂ := v 3 / v 0
  let u₄ : ℂ := v 4 / v 0
  have hu3 : u₃ = u₁ * u₂ := by
    simp only [u₁, u₂, u₃]; field_simp; linear_combination hmem.1
  have hu4 : u₄ ^ 2 = u₁ * u₂ := by
    simp only [u₁, u₂, u₄]; field_simp; rw [hmem.2, hmem.1]
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_eq_mul_self u₂
  have hex_t : ∃ t₀ : ℂ, t₀ ^ 2 = u₁ ∧ s₀ * t₀ = u₄ := by
    by_cases hs : s₀ = 0
    · obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_eq_mul_self u₁
      refine ⟨t₀, by rw [sq, ← ht₀], ?_⟩
      have hu2 : u₂ = 0 := by rw [hs₀, hs, mul_zero]
      rw [hs, zero_mul, eq_comm]; exact sq_eq_zero_iff.mp (by rw [hu4, hu2, mul_zero])
    · refine ⟨u₄ / s₀, ?_, mul_div_cancel₀ u₄ hs⟩
      have hs2 : s₀ ^ 2 = u₂ := by rw [sq, ← hs₀]
      have hs2nz : s₀ ^ 2 ≠ 0 := pow_ne_zero 2 hs
      rw [div_pow, hu4, ← hs2, mul_div_cancel_right₀ u₁ hs2nz]
  obtain ⟨t₀, ht₀, hst₀⟩ := hex_t
  refine ⟨s₀, t₀, fun {d} {f} hfh => ?_⟩
  let w : Fin 5 → ℂ := ![1, t₀ ^ 2, s₀ ^ 2, s₀ ^ 2 * t₀ ^ 2, s₀ * t₀]
  have hvw : v = v 0 • w := by
    ext j
    fin_cases j
    · simp [w]
    · simp [w, ht₀, u₁, mul_div_cancel₀ _ hv0]
    · simp [w, sq, ← hs₀, u₂, mul_div_cancel₀ _ hv0]
    · change v 3 = v 0 * (s₀ ^ 2 * t₀ ^ 2)
      have hv3 : v 3 = v 0 * u₃ := by simp [u₃, mul_div_cancel₀ _ hv0]
      rw [hv3, hu3, ← ht₀, show u₂ = s₀ ^ 2 by rw [sq, ← hs₀]]; ring
    · simp [w, hst₀, u₄, mul_div_cancel₀ _ hv0]
  have hw : w ≠ 0 := fun h => hv0 (by simpa [w] using congr_fun h 0)
  have hmkw : Projectivization.mk ℂ w hw = p.1 := by
    rw [← hmk, mk_eq_mk_iff]
    exact ⟨(Units.mk0 (v 0) hv0)⁻¹, funext fun j => by
      have hj : v j = v 0 * w j := congr_fun hvw j
      change (v 0)⁻¹ * v j = w j; rw [hj, inv_mul_cancel_left₀ hv0]⟩
  rw [← hmkw, vanishesAt_mk_iff hfh hw]
  have hev : eval ![s₀, t₀] (hom0 f) = eval w f := by
    have hext : (eval ![s₀, t₀]).comp hom0.toRingHom = eval w :=
      ringHom_ext (fun c => by simp) (fun j => by fin_cases j <;> simp [hom0, w])
    exact RingHom.congr_fun hext f
  rw [hev]
lemma isRegularAt_chartU0_iff {p : X0.carrier} {s₀ t₀ : ℂ}
    (hst : ∀ {d : ℕ} {f : P4}, f.IsHomogeneous d → (vanishesAt f p.1 ↔ eval ![s₀, t₀] (hom0 f) = 0))
    (r : X0.AmbientFrac) :
    X0.IsRegularAt p r ↔ ∃ a b : R0, eval ![s₀, t₀] b.1 ≠ 0 ∧ r * toFracR0 b = toFracR0 a := by
  constructor
  · rintro ⟨d, f, g, hfh, hgh, hgn, heq⟩
    refine ⟨⟨hom0 f, hom0_mem_R0 f⟩, ⟨hom0 g, hom0_mem_R0 g⟩, fun h => hgn ((hst hgh).mpr h), ?_⟩
    rw [toFracR0_hom0 hfh, toFracR0_hom0 hgh, ← mul_assoc, heq]
  · rintro ⟨a, b, hbev, heq⟩
    let da := a.1.support.sup (fun e => e 0 / 2 + e 1 / 2 + e 0 % 2)
    let db := b.1.support.sup (fun e => e 0 / 2 + e 1 / 2 + e 0 % 2)
    let d := max da db
    have hsa := liftR0_sp a.2 (d := d) (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
        (le_max_left _ _))
    have hsb := liftR0_sp b.2 (d := d) (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
        (le_max_right _ _))
    refine ⟨d, liftR0 a.1 d, liftR0 b.1 d, hsa.1, hsb.1, fun h => hbev (hsb.2 ▸ (hst hsb.1).mp h), ?_⟩
    have ha' : toFracR0 a = X0.toFrac (liftR0 a.1 d) * (X0.toFrac (zVar 0) ^ d)⁻¹ := by
      simpa [hsa.2] using toFracR0_hom0 hsa.1
    have hb' : toFracR0 b = X0.toFrac (liftR0 b.1 d) * (X0.toFrac (zVar 0) ^ d)⁻¹ := by
      simpa [hsb.2] using toFracR0_hom0 hsb.1
    rw [ha', hb', ← mul_assoc] at heq
    exact mul_right_cancel₀ (inv_ne_zero (pow_ne_zero d toFrac_z0_ne_zero)) heq
lemma R0_integrally_closed {a b : R0} (hb : b ≠ 0) {N : ℕ} (c : ℕ → R0)
    (heq : a ^ N + ∑ k ∈ range N, c k * a ^ k * b ^ (N - k) = 0) :
    ∃ q : R0, a = q * b := by
  have hb' : b.1 ≠ 0 := fun h => hb (sExt h)
  have hbnz : algebraMap ST (FractionRing ST) b.1 ≠ 0 := to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hb')
  let x : FractionRing ST := algebraMap ST (FractionRing ST) a.1 * (algebraMap ST (FractionRing ST) b.1)⁻¹
  have hint : IsIntegral ST x := by
    let P : ST[X] := pX ^ N + ∑ k ∈ range N, pC (c k).1 * pX ^ k
    have hPmon : P.Monic := by
      refine Polynomial.monic_X_pow_add ?_
      exact (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff
        (WithBot.bot_lt_coe N)).mpr fun k hk => (Polynomial.degree_C_mul_X_pow_le k (c k).1).trans_lt
            (WithBot.coe_lt_coe.mpr (mem_range.mp hk)))
    refine ⟨P, hPmon, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero N hbnz)
    rw [zero_mul, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, add_mul, sum_mul]
    have hlead : x ^ N * algebraMap ST (FractionRing ST) b.1 ^ N = algebraMap ST (FractionRing ST) (a.1 ^ N) := by
      rw [← mul_pow, show x * algebraMap ST (FractionRing ST) b.1 = algebraMap ST (FractionRing ST) a.1 from inv_mul_cancel_right₀ hbnz _, map_pow]
    have hterm : ∀ k ∈ range N, Polynomial.eval₂ (algebraMap ST (FractionRing ST)) x
          (pC (c k).1 * pX ^ k) *
          algebraMap ST (FractionRing ST) b.1 ^ N =
        algebraMap ST (FractionRing ST) ((c k).1 * a.1 ^ k * b.1 ^ (N - k)) := fun k hk => by
      have hle : k ≤ N := (mem_range.mp hk).le
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_assoc,
        show algebraMap ST (FractionRing ST) b.1 ^ N = algebraMap ST (FractionRing ST) b.1 ^ k * algebraMap ST (FractionRing ST) b.1 ^ (N - k) by
          rw [← pow_add, Nat.add_sub_of_le hle],
        ← mul_assoc (x ^ k), ← mul_pow, inv_mul_cancel_right₀ hbnz,
        map_mul, map_mul, map_pow, map_pow, mul_assoc]
    rw [hlead, sum_congr rfl hterm, ← map_sum, ← map_add]
    have h0 : a.1 ^ N + ∑ k ∈ range N, (c k).1 * a.1 ^ k * b.1 ^ (N - k) = 0 := by
      simpa using congr_arg sVal heq
    rw [h0, map_zero]
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have haq : a.1 = q * b.1 := frInj ST (FractionRing ST) (by
    rw [map_mul, hq]; exact (inv_mul_cancel_right₀ hbnz _).symm)
  have hqR0 : q ∈ R0 := by
    change tauST q = q
    apply mul_right_cancel₀ hb'
    have hta := congr_arg tauST haq
    rw [map_mul, show tauST a.1 = a.1 from a.2, show tauST b.1 = b.1 from b.2] at hta
    exact hta.symm.trans haq
  exact ⟨⟨q, hqR0⟩, sExt haq⟩
theorem isNormal_X0 : X0.IsNormal := by
  have hU0 : ∀ (p : X0.carrier), p ∈ chartU 0 → ∀ r : X0.AmbientFrac, X0.IsRatFunc r → (∃ P : Polynomial X0.AmbientFrac, P.Monic ∧ (∀ k : ℕ, X0.IsRegularAt p (P.coeff k)) ∧ P.eval r = 0) → X0.IsRegularAt p r := by
    intro p hp r hr ⟨P, hPmon, hPcoeff, hPeval⟩
    obtain ⟨s₀, t₀, hst⟩ := exists_st_of_mem_chartU0 hp
    obtain ⟨a, b, hbnz, hrab⟩ := (isRatFunc_iff_R0 r).mp hr
    have hcoeff : ∀ k : ℕ, ∃ ck dk : R0, eval ![s₀, t₀] dk.1 ≠ 0 ∧ P.coeff k * toFracR0 dk = toFracR0 ck := fun k => (isRegularAt_chartU0_iff hst (P.coeff k)).mp (hPcoeff k)
    choose ck dk hdk hcdk using hcoeff
    let N := P.natDegree
    let D : R0 := ∏ k ∈ range N, dk k
    have hDev : eval ![s₀, t₀] D.1 ≠ 0 := by
      have : D.1 = ∏ k ∈ range N, (dk k).1 := map_prod R0.val dk (range N)
      rw [this, map_prod]
      exact prod_ne_zero_iff.mpr fun k _ => hdk k
    have hDnz : D ≠ 0 := fun h => hDev (by rw [h]; exact map_zero _)
    have hDsub : ∀ k ∈ range N, ∃ ek : R0, D = dk k * ek := fun k hk => Finset.dvd_prod_of_mem dk hk
    choose ek hek using fun k (hk : k ∈ range N) => hDsub k hk
    let coef : ℕ → R0 := fun k => if hk : k ∈ range N then ck k * ek k hk * D ^ (N - 1 - k) else 0
    have hbnzF : toFracR0 b ≠ 0 := fun h => hbnz (toFracR0_injective (h.trans (map_zero _).symm))
    have hrel : (D * a) ^ N + ∑ k ∈ range N, coef k * (D * a) ^ k * b ^ (N - k) = 0 := by
      apply toFracR0_injective
      rw [map_zero, map_add, map_pow, map_mul, map_sum]
      have hrb : r = toFracR0 a * (toFracR0 b)⁻¹ := by
        field_simp [hbnzF]; exact hrab
      have h0 : P.eval r * (toFracR0 D * toFracR0 b) ^ N = 0 := by rw [hPeval, zero_mul]
      rw [Polynomial.eval_eq_sum_range, sum_range_succ, hPmon.coeff_natDegree, one_mul, add_mul, sum_mul, add_comm] at h0
      refine Eq.trans ?_ h0
      congr 1
      · rw [show P.natDegree = N from rfl, hrb, mul_pow, mul_pow]
        calc toFracR0 D ^ N * toFracR0 a ^ N
            = toFracR0 a ^ N * ((toFracR0 b)⁻¹ ^ N * toFracR0 b ^ N) * toFracR0 D ^ N := by
                rw [← mul_pow (toFracR0 b)⁻¹, inv_mul_cancel₀ hbnzF, one_pow, mul_one, mul_comm]
          _ = _ := by ring
      · refine sum_congr rfl fun k hk => ?_
        have hkN : k < N := mem_range.mp hk
        have hdknz : toFracR0 (dk k) ≠ 0 := fun h => hdk k (by rw [toFracR0_injective (h.trans (map_zero _).symm)]; exact map_zero _)
        have hPk : P.coeff k = toFracR0 (ck k) * (toFracR0 (dk k))⁻¹ := by
          field_simp [hdknz]; exact hcdk k
        have hDsplit : toFracR0 D ^ N = toFracR0 (dk k) * toFracR0 (ek k hk) * toFracR0 D ^ (N - 1 - k) * toFracR0 D ^ k := by
          calc toFracR0 D ^ N = toFracR0 D ^ (1 + (N - 1 - k) + k) := by congr 1; omega
            _ = toFracR0 D * toFracR0 D ^ (N - 1 - k) * toFracR0 D ^ k := by
                rw [pow_add, pow_add, pow_one]
            _ = _ := by rw [hek k hk, map_mul]
        have hBsplit : toFracR0 b ^ N = toFracR0 b ^ k * toFracR0 b ^ (N - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkN.le]
        have hcf : coef k = ck k * ek k hk * D ^ (N - 1 - k) := dif_pos hk
        rw [hcf, hPk, hrb]; simp only [map_mul, map_pow, mul_pow]
        rw [hDsplit, hBsplit, inv_pow]; field_simp [hdknz, pow_ne_zero k hbnzF]
    obtain ⟨q, hq⟩ := R0_integrally_closed hbnz coef hrel
    rw [isRegularAt_chartU0_iff hst]
    refine ⟨q, D, hDev, ?_⟩
    have hqF : toFracR0 D * toFracR0 a = toFracR0 q * toFracR0 b := by
      simpa only [map_mul] using congr_arg toFracR0 hq
    apply mul_right_cancel₀ hbnzF
    calc r * toFracR0 D * toFracR0 b = toFracR0 D * (r * toFracR0 b) := by ring
      _ = toFracR0 D * toFracR0 a := by rw [hrab]
      _ = toFracR0 q * toFracR0 b := hqF
  intro p r hr ⟨P, hPmon, hPcoeff, hPeval⟩
  obtain ⟨i, hpi⟩ := exists_mem_chartU p
  rw [← isRegularAt_symFrac i p r]
  refine hU0 (symPt i p) (symPt_mem_chartU0 hpi) (symFrac i r) (isRatFunc_symFrac i hr)
    ⟨P.map (symFrac i).toRingHom, hPmon.map (symFrac i).toRingHom, fun k => by rw [Polynomial.coeff_map]; exact (isRegularAt_symFrac i p _).mpr (hPcoeff k), ?_⟩
  rw [Polynomial.eval_map, show Polynomial.eval₂ (symFrac i).toRingHom (symFrac i r) P = symFrac i (P.eval r) from Polynomial.induction_on' P
      (fun _ _ ha hb => by rw [Polynomial.eval₂_add, Polynomial.eval_add, map_add, ha, hb])
      (fun k c => by simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial]), hPeval, map_zero]

/-! ## Section 3. Four half-fiber lines, prime divisors, curves, DVRs, and `Q`-factoriality -/

def lineProj (a b : Fin 5) : P4 →ₐ[ℂ] ST := aeval fun j => if j = a then mX 0 else if j = b then mX 1 else 0
lemma lineProj_monomial (a b : Fin 5) (m : Fin 5 →₀ ℕ) (c : ℂ) :
    lineProj a b (monomial m c) = mC c * m.prod fun i k => (lineProj a b (mX i)) ^ k := by
  rw [monomial_eq, map_mul, show (lineProj a b) (mC c) = mC c from (lineProj a b).commutes c, Finsupp.prod, map_prod]
  exact congr_arg _ (prod_congr rfl fun _ _ => map_pow _ _ _)
def lnId (a b : Fin 5) : Ideal P4 := RingHom.ker (lineProj a b).toRingHom
lemma lineIdeal_eq_span {a b c d e : Fin 5}
    (hcov : ∀ j : Fin 5, j = a ∨ j = b ∨ j = c ∨ j = d ∨ j = e)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (hea : e ≠ a) (heb : e ≠ b) (hab : a ≠ b) :
    lnId a b = span {zVar c, zVar d, zVar e} := by
  apply le_antisymm
  · intro f hf
    let lift : ST →ₐ[ℂ] P4 := aeval ![zVar a, zVar b]
    have hsub : f - lift (lineProj a b f) ∈ span ({zVar c, zVar d, zVar e} : Set P4) := by
      let J := span ({zVar c, zVar d, zVar e} : Set P4)
      have hext : (Ideal.Quotient.mkₐ ℂ J).comp (lift.comp (lineProj a b)) = Ideal.Quotient.mkₐ ℂ J := by
        refine algHom_ext fun j => ?_
        rcases hcov j with rfl | rfl | rfl | rfl | rfl
        · simp [lift, lineProj, zVar]
        · simp [lift, lineProj, zVar, hab.symm]
        · simp only [AlgHom.coe_comp, Function.comp_apply, lineProj, aeval_X, if_neg hca, if_neg hcb, map_zero]
          exact (eq_zero_iff_mem.mpr (subset_span (by simp [zVar]))).symm
        · simp only [AlgHom.coe_comp, Function.comp_apply, lineProj, aeval_X, if_neg hda, if_neg hdb, map_zero]
          exact (eq_zero_iff_mem.mpr (subset_span (by simp [zVar]))).symm
        · simp only [AlgHom.coe_comp, Function.comp_apply, lineProj, aeval_X, if_neg hea, if_neg heb, map_zero]
          exact (eq_zero_iff_mem.mpr (subset_span (by simp [zVar]))).symm
      refine eq_zero_iff_mem.mp ?_
      rw [map_sub, sub_eq_zero]
      exact (AlgHom.congr_fun hext f).symm
    have h0 : lineProj a b f = 0 := hf
    rwa [h0, map_zero, sub_zero] at hsub
  · rw [span_le]
    rintro g (rfl | rfl | rfl) <;>
      simp [lnId, lineProj, zVar, hca, hcb, hda, hdb, hea, heb]
lemma lineProj_isHomogeneous (a b : Fin 5) {d : ℕ} {f : P4} (hf : f.IsHomogeneous d) :
    (lineProj a b f).IsHomogeneous d := by
  classical
  rw [f.as_sum, map_sum]
  refine isHomog_sum fun e he => ?_
  rw [lineProj, aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (e.prod fun j k => (if j = a then (mX 0 : ST) else if j = b then mX 1 else 0) ^ k).IsHomogeneous
      (∑ j : Fin 5, e j) := by
    rw [pSup _ (subset_univ _) _ (fun _ _ => pow_zero _)]
    have hfac : ∀ j : Fin 5, ((if j = a then (mX 0 : ST)
          else if j = b then mX 1 else 0) ^ e j).IsHomogeneous (e j) := fun j => by
      split_ifs
      · simpa only [one_mul] using (ihX ℂ (0 : Fin 2)).pow (e j)
      · simpa only [one_mul] using (ihX ℂ (1 : Fin 2)).pow (e j)
      · cases h : e j with
        | zero => simp [ih1]
        | succ k => rw [zero_pow (Nat.succ_ne_zero k)]; exact ih0 _ _ _
    rw [Fin.prod_univ_five, Fin.sum_univ_five]
    exact ((((hfac 0).mul (hfac 1)).mul (hfac 2)).mul (hfac 3)).mul (hfac 4)
  have hdeg : ∑ j : Fin 5, e j = d := by
    simpa [weight_apply, sum_fintype] using hf (mSup.mp he)
  rw [hdeg] at hprod
  simpa only [zero_add] using (ihC (Fin 2) (f.coeff e)).mul hprod
lemma isSubv_line {a b : Fin 5}
    (hIX : IX ≤ lnId a b) : X0.IsSubvarietyPrime (lnId a b) := by
  refine ⟨?_, RingHom.ker_isPrime _, hIX, ?_⟩
  · intro f hf d
    change lineProj a b (hCp d f) = 0
    have hsum : lineProj a b f = ∑ k ∈ range (f.totalDegree + 1), lineProj a b (hCp k f) := by
      conv_lhs => rw [← shCp f]; rw [map_sum]
    have h0 : lineProj a b f = 0 := hf
    by_cases hd : d < f.totalDegree + 1
    · have hc := congr_arg (hCp d) hsum
      rw [h0, map_zero, map_sum, sum_eq_single d
        (fun k _ hkd => homComp_ne (lineProj_isHomogeneous a b
          (hCpH k f)) hkd)
        (fun hn => absurd (mem_range.mpr hd) hn),
        hc_self (lineProj_isHomogeneous a b
          (hCpH d f))] at hc
      exact hc.symm
    · rw [homogeneousComponent_eq_zero d f (by omega), map_zero]
  · intro hirr
    have ha : lineProj a b (mX a) = 0 := hirr (subset_span ⟨a, rfl⟩)
    simp only [lineProj, aeval_X, ↓reduceIte] at ha
    exact MvPolynomial.X_ne_zero (0 : Fin 2) ha
def stDehom : ST →ₐ[ℂ] ℂ[X] := aeval ![1, pX]
def stHomP (d : ℕ) (p : ℂ[X]) : ST := ∑ k ∈ range (d + 1), mC (p.coeff k) * mX 0 ^ (d - k) * mX 1 ^ k
lemma stHomP_stDehom {d : ℕ} {g : ST} (hgd : g.IsHomogeneous d) : stHomP d (stDehom g) = g := by
  classical
  have hadd : ∀ s : Finset (Fin 2 →₀ ℕ), stHomP d (∑ e ∈ s, stDehom (monomial e (g.coeff e))) = ∑ e ∈ s, stHomP d (stDehom (monomial e (g.coeff e))) := fun s => by
    simp only [stHomP, Polynomial.finsetSum_coeff, map_sum, sum_mul]; exact sum_comm
  conv_rhs => rw [g.as_sum]
  conv_lhs => rw [g.as_sum, map_sum]
  rw [hadd]; refine sum_congr rfl fun e he => ?_
  have hde : e 0 + e 1 = d := by
    simpa [weight_apply, sum_fintype, Fin.sum_univ_two] using
      hgd (mSup.mp he)
  have hdm : stDehom (monomial e (g.coeff e)) = pC (g.coeff e) * pX ^ e 1 := by
    rw [stDehom, aeval_monomial, Polynomial.algebraMap_eq, pSup e (subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two]
    simp only [Fin.isValue, cons_val_zero, cons_val_one, one_pow, one_mul]
  simp only [stHomP, hdm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_zero]
  rw [sum_eq_single (e 1)
    (fun k _ hke => by simp [hke])
    (fun hn => absurd (mem_range.mpr (by omega)) hn),
    if_pos rfl, show d - e 1 = e 0 by omega, monomial_eq,
    pSup e (subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_two, mul_one, mul_assoc]
lemma stDehom_stHomP {n : ℕ} {r : ℂ[X]} (hr : r.natDegree ≤ n) :
    stDehom (stHomP n r) = r := by
  simp only [stHomP, map_sum, map_mul, map_pow, stDehom, aeval_C, Polynomial.algebraMap_eq, aeval_X, cons_val_zero, cons_val_one, one_pow, mul_one]
  exact (Polynomial.as_sum_range_C_mul_X_pow' r (by omega : r.natDegree < n + 1)).symm
lemma stHomP_mul (p q : ℂ[X]) (a b : ℕ) (ha : p.natDegree ≤ a) (hb : q.natDegree ≤ b) :
    stHomP (a + b) (p * q) = stHomP a p * stHomP b q := by
  have hhom : (stHomP a p * stHomP b q).IsHomogeneous (a + b) := by
    simp only [stHomP, sum_mul]
    refine isHomog_sum fun i hi => ?_
    rw [mul_sum]; refine isHomog_sum fun j hj => ?_
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    have h1 : (mC (p.coeff i) * mX 0 ^ (a - i) * mX 1 ^ i : ST).IsHomogeneous a := by
      simpa only [zero_add, one_mul, Nat.sub_add_cancel (by omega : i ≤ a)] using
        ((ihC (Fin 2) (p.coeff i)).mul
          ((ihX ℂ (0 : Fin 2)).pow (a - i))).mul
          ((ihX ℂ (1 : Fin 2)).pow i)
    have h2 : (mC (q.coeff j) * mX 0 ^ (b - j) * mX 1 ^ j : ST).IsHomogeneous b := by
      simpa only [zero_add, one_mul, Nat.sub_add_cancel (by omega : j ≤ b)] using
        ((ihC (Fin 2) (q.coeff j)).mul
          ((ihX ℂ (0 : Fin 2)).pow (b - j))).mul
          ((ihX ℂ (1 : Fin 2)).pow j)
    exact h1.mul h2
  conv_lhs => rw [← stDehom_stHomP ha, ← stDehom_stHomP hb, ← map_mul, stHomP_stDehom hhom]
lemma st_homog_prime_eq_linear {M : Ideal ST}
    (hMhom : ∀ f ∈ M, ∀ d : ℕ, hCp d f ∈ M)
    (hMpr : M.IsPrime) (hMpos : (⊥ : Ideal ST) < M)
    (hMirr : ¬ (mX 0 ∈ M ∧ mX 1 ∈ M)) :
    M = span {mX 0} ∨ ∃ c : ℂ, M = span {mX 1 - mC c * mX 0} := by
  classical
  have hmem_of_hom : ∀ (J : Ideal ST) (f : ST), (∀ d, hCp d f ∈ J) → f ∈ J := fun J f hall => by
    rw [← shCp f]; exact J.sum_mem fun d _ => hall d
  by_cases hx0 : (mX 0 : ST) ∈ M
  · left
    refine le_antisymm (fun f hf => hmem_of_hom _ f fun d => ?_)
      (span_le.mpr (by rintro _ rfl; exact hx0))
    have hx1 : (mX 1 : ST) ∉ M := fun h => hMirr ⟨hx0, h⟩
    let g := hCp d f
    have hgd : g.IsHomogeneous d := hCpH d f
    have hsub : g - mC (eval ![0, 1] g) * mX 1 ^ d ∈ span ({mX 0} : Set ST) := by
      let J := span ({mX 0} : Set ST)
      have hx0J : Ideal.Quotient.mk J (mX 0) = 0 := eq_zero_iff_mem.mpr (subset_span rfl)
      rw [← eq_zero_iff_mem, g.as_sum, map_sum, map_sum, sum_mul, ← sum_sub_distrib, map_sum]
      refine sum_eq_zero fun e he => ?_
      have hde : e 0 + e 1 = d := by
        simpa [weight_apply, sum_fintype, Fin.sum_univ_two] using
          hgd (mSup.mp he)
      rw [map_sub, monomial_eq, pSup e (subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two]
      simp only [Fin.isValue, map_mul, map_pow, eval_X, cons_val_zero, cons_val_one, one_pow]
      rw [show (Ideal.Quotient.mk J) (mX 0) = 0 from hx0J]
      rcases Nat.eq_zero_or_pos (e 0) with he0 | he0
      · have he1 : e 1 = d := by omega
        simp [he0, he1]
      · simp [zero_pow he0.ne']
    have hcm : mC (eval ![0, 1] g) * mX 1 ^ d ∈ M := by
      have := M.sub_mem (hMhom f hf d) (span_le.mpr (by rintro _ rfl; exact hx0) hsub)
      rwa [sub_sub_cancel] at this
    have hc0 : eval ![0, 1] g = 0 := by_contra fun hne => hx1 (hMpr.mem_of_pow_mem d ((hMpr.mem_or_mem hcm).resolve_left fun hC => hMpr.ne_top (M.eq_top_of_isUnit_mem hC ((Ne.isUnit hne).map mC))))
    rw [hc0, map_zero, zero_mul, sub_zero] at hsub; exact hsub
  · right
    have hfactor : ∀ (n : ℕ) (p : ℂ[X]), p.natDegree = n → p ≠ 0 → stHomP n p ∈ M → ∃ c : ℂ, mX 1 - mC c * mX 0 ∈ M := by
      intro n; induction n with
      | zero =>
        intro p hdeg hpnz hpm
        have hc0 : p.coeff 0 ≠ 0 := fun h0 => hpnz
          ((Polynomial.eq_C_of_natDegree_eq_zero hdeg).trans (by rw [h0, map_zero]))
        rw [stHomP, Finset.sum_range_one, Nat.sub_zero, pow_zero, pow_zero, mul_one, mul_one] at hpm
        exact absurd (M.eq_top_of_isUnit_mem hpm ((Ne.isUnit hc0).map mC)) hMpr.ne_top
      | succ n ih =>
        intro p hdeg hpnz hpm
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (by
          rw [degree_eq_natDegree hpnz, hdeg]; exact ne_of_gt (by exact_mod_cast Nat.succ_pos n))
        obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hc
        have hqnz : q ≠ 0 := fun h0 => hpnz (by rw [hq, h0, mul_zero])
        have hqd : q.natDegree = n := by
          have := natDegree_mul (Polynomial.X_sub_C_ne_zero c) hqnz
          rw [← hq, Polynomial.natDegree_X_sub_C, hdeg] at this; omega
        have h1 : stHomP 1 (pX - pC c) = mX 1 - mC c * mX 0 := by
          simp only [stHomP, sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]; simp; ring
        rw [hq, show n + 1 = 1 + n by omega, stHomP_mul _ _ 1 n (Polynomial.natDegree_X_sub_C c).le hqd.le, h1] at hpm
        exact (hMpr.mem_or_mem hpm).elim (fun hl => ⟨c, hl⟩) (ih q hqd hqnz)
    obtain ⟨f₀, hf₀M, hf₀nz⟩ : ∃ f₀ ∈ M, f₀ ≠ 0 := by
      by_contra h; push Not at h; exact hMpos.ne' (le_antisymm (fun x hx => h x hx) bot_le)
    obtain ⟨d₀, hd₀⟩ : ∃ d₀, hCp d₀ f₀ ≠ 0 := by
      by_contra h; push Not at h
      exact hf₀nz (by rw [← shCp f₀]; exact sum_eq_zero fun d _ => h d)
    let g₀ := hCp d₀ f₀
    have hg₀d : g₀.IsHomogeneous d₀ := hCpH d₀ f₀
    let p₀ := stDehom g₀
    have hp₀nz : p₀ ≠ 0 := fun h0 => hd₀ (by
      change g₀ = 0; rw [← stHomP_stDehom hg₀d, show stDehom g₀ = 0 from h0]; simp [stHomP])
    have hp₀le : p₀.natDegree ≤ d₀ := by
      change (stDehom g₀).natDegree ≤ d₀; rw [g₀.as_sum, map_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans (sup_le fun e he => ?_)
      have hde : e 0 + e 1 = d₀ := by
        simpa [weight_apply, sum_fintype, Fin.sum_univ_two] using
          hg₀d (mSup.mp he)
      change (stDehom (monomial e (g₀.coeff e))).natDegree ≤ d₀
      rw [stDehom, aeval_monomial, Polynomial.algebraMap_eq, pSup e (subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two]
      simp only [Fin.isValue, cons_val_zero, cons_val_one, one_pow, one_mul]
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hsplit : stHomP d₀ p₀ = mX 0 ^ (d₀ - p₀.natDegree) * stHomP p₀.natDegree p₀ := by
      have hm := stHomP_mul 1 p₀ (d₀ - p₀.natDegree) p₀.natDegree (by simp) le_rfl
      rw [one_mul, show d₀ - p₀.natDegree + p₀.natDegree = d₀ by omega] at hm
      refine hm.trans (congr_arg (· * _) ?_)
      rw [stHomP, sum_eq_single 0 (fun k _ hk => by
          have h1k : (1 : ℂ[X]).coeff k = 0 := by
            rw [← Polynomial.C_1, Polynomial.coeff_C]; exact if_neg hk
          rw [h1k, map_zero, zero_mul, zero_mul]) (by simp),
        Polynomial.coeff_one_zero, map_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
    have hmem0 : stHomP p₀.natDegree p₀ ∈ M := by
      have hm : stHomP d₀ p₀ ∈ M := (stHomP_stDehom hg₀d).symm ▸ hMhom f₀ hf₀M d₀
      rw [hsplit] at hm
      exact (hMpr.mem_or_mem hm).resolve_left fun h => hx0 (hMpr.mem_of_pow_mem _ h)
    obtain ⟨c, hcM⟩ := hfactor _ p₀ rfl hp₀nz hmem0
    refine ⟨c, le_antisymm (fun f hf => hmem_of_hom _ f fun d => ?_)
      (span_le.mpr (by rintro _ rfl; exact hcM))⟩
    let g := hCp d f
    have hgd : g.IsHomogeneous d := hCpH d f
    have hsub : g - mC (eval ![1, c] g) * mX 0 ^ d ∈ span ({mX 1 - mC c * mX 0} : Set ST) := by
      let J := span ({mX 1 - mC c * mX 0} : Set ST)
      have hx1J : Ideal.Quotient.mk J (mX 1) = Ideal.Quotient.mk J (mC c * mX 0) := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (subset_span rfl)
      rw [← eq_zero_iff_mem, g.as_sum, map_sum, map_sum, sum_mul, ← sum_sub_distrib, map_sum]
      refine sum_eq_zero fun e he => ?_
      have hde : e 0 + e 1 = d := by
        simpa [weight_apply, sum_fintype, Fin.sum_univ_two] using
          hgd (mSup.mp he)
      rw [map_sub, monomial_eq, pSup e (subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two]
      simp only [Fin.isValue, map_mul, map_pow, eval_X, cons_val_zero, cons_val_one, one_pow]
      rw [show (Ideal.Quotient.mk J) (mX 1) = _ from hx1J, map_mul, mul_pow,
        show d = e 0 + e 1 from hde.symm, pow_add, eval_C]
      simp only [map_one, one_mul]; ring
    have hcm : mC (eval ![1, c] g) * mX 0 ^ d ∈ M := by
      have := M.sub_mem (hMhom f hf d) (span_le.mpr (by rintro _ rfl; exact hcM) hsub)
      rwa [sub_sub_cancel] at this
    have hc0 : eval ![1, c] g = 0 := by_contra fun hne => hx0 (hMpr.mem_of_pow_mem d ((hMpr.mem_or_mem hcm).resolve_left fun hC => hMpr.ne_top (M.eq_top_of_isUnit_mem hC ((Ne.isUnit hne).map mC))))
    rw [hc0, map_zero, zero_mul, sub_zero] at hsub; exact hsub
lemma no_strict_chain_above_st_linear {M₁ M₂ : Ideal ST}
    (h1hom : ∀ f ∈ M₁, ∀ d : ℕ, hCp d f ∈ M₁)
    (h1pr : M₁.IsPrime) (h1pos : (⊥ : Ideal ST) < M₁)
    (h1irr : ¬ (mX 0 ∈ M₁ ∧ mX 1 ∈ M₁))
    (h2hom : ∀ f ∈ M₂, ∀ d : ℕ, hCp d f ∈ M₂)
    (h2pr : M₂.IsPrime)
    (h2irr : ¬ (mX 0 ∈ M₂ ∧ mX 1 ∈ M₂))
    (hlt : M₁ < M₂) : False := by
  have h2pos : (⊥ : Ideal ST) < M₂ := lt_trans h1pos hlt
  have h1 := st_homog_prime_eq_linear h1hom h1pr h1pos h1irr
  have h2 := st_homog_prime_eq_linear h2hom h2pr h2pos h2irr
  rcases h1 with rfl | ⟨c₁, rfl⟩ <;> rcases h2 with rfl | ⟨c₂, rfl⟩
  · exact hlt.ne rfl
  · have hx0' : (mX 0 : ST) ∈ span ({mX 1 - mC c₂ * mX 0} : Set ST) := hlt.le (subset_span rfl)
    have hlin : (mX 1 - mC c₂ * mX 0 : ST) ∈ span ({mX 1 - mC c₂ * mX 0} : Set ST) := subset_span rfl
    have hx1 : (mX 1 : ST) ∈ span ({mX 1 - mC c₂ * mX 0} : Set ST) := by
      simpa using Ideal.add_mem _ hlin (mul_mem_left _ (mC c₂) hx0')
    exact h2irr ⟨hx0', hx1⟩
  · have hlin : (mX 1 - mC c₁ * mX 0 : ST) ∈ span ({mX 0} : Set ST) := hlt.le (subset_span rfl)
    have hx0 : (mX 0 : ST) ∈ span ({mX 0} : Set ST) := subset_span rfl
    have hx1 : (mX 1 : ST) ∈ span ({mX 0} : Set ST) := by
      simpa using Ideal.add_mem _ hlin (mul_mem_left _ (mC c₁) hx0)
    exact h2irr ⟨hx0, hx1⟩
  · by_cases hc : c₁ = c₂
    · exact hlt.ne (hc ▸ rfl)
    · let J := span ({mX 1 - mC c₂ * mX 0} : Set ST)
      have hl1 : mX 1 - mC c₁ * mX 0 ∈ J := hlt.le (subset_span rfl)
      have hl2 : mX 1 - mC c₂ * mX 0 ∈ J := subset_span rfl
      have hdiff : mC (c₂ - c₁) * mX 0 ∈ J := by
        have := J.sub_mem hl1 hl2
        convert this using 1; simp [map_sub]; ring
      have hx0 : (mX 0 : ST) ∈ J := by
        have := J.mul_mem_left (mC (c₂ - c₁)⁻¹) hdiff
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hc)), map_one, one_mul] at this
      have hx1 : (mX 1 : ST) ∈ J := by
        simpa using J.add_mem hl2 (J.mul_mem_left (mC c₂) hx0)
      exact h2irr ⟨hx0, hx1⟩
def lineLift (a b : Fin 5) : ST →ₐ[ℂ] P4 := aeval ![zVar a, zVar b]
lemma lineLift_isHomogeneous (a b : Fin 5) {d : ℕ} {g : ST} (hgh : g.IsHomogeneous d) :
    (lineLift a b g).IsHomogeneous d := by
  have heq : lineLift a b g = rename ![a, b] g := AlgHom.congr_fun (algHom_ext fun i => by fin_cases i <;> simp [lineLift, zVar]) g
  rw [heq]; exact homRename hgh ![a, b]
lemma isCurve_line {a b : Fin 5} (hab : a ≠ b) (hIX : IX ≤ lnId a b) :
    X0.IsIrredCurveIdeal (lnId a b) := by
  have hpl : (lineProj a b).comp (lineLift a b) = AlgHom.id ℂ ST := algHom_ext fun j => by fin_cases j <;> simp [lineLift, lineProj, zVar, hab.symm]
  have hlift_hom : ∀ {d : ℕ} {g : ST}, g.IsHomogeneous d → (lineLift a b g).IsHomogeneous d := lineLift_isHomogeneous a b
  have hsub_ker : ∀ f : P4, f - (lineLift a b) (lineProj a b f) ∈ lnId a b := fun f => by
    change lineProj a b (f - (lineLift a b) (lineProj a b f)) = 0
    rw [map_sub, show lineProj a b ((lineLift a b) (lineProj a b f)) = lineProj a b f from
      AlgHom.congr_fun hpl _, sub_self]
  have hpull : ∀ M : Ideal P4, X0.IsSubvarietyPrime M → lnId a b < M →
      let N := Ideal.comap (lineLift a b).toRingHom M
      (∀ g ∈ N, ∀ d : ℕ, hCp d g ∈ N) ∧
      N.IsPrime ∧ (⊥ : Ideal ST) < N ∧
      ¬ (mX 0 ∈ N ∧ mX 1 ∈ N) := by
    intro M hM hlt N
    refine ⟨?_, Ideal.IsPrime.comap (lineLift a b).toRingHom (hK := hM.2.1), ?_, ?_⟩
    · intro g hg d
      change (lineLift a b) (hCp d g) ∈ M
      have hsum : (lineLift a b) g = ∑ k ∈ range (g.totalDegree + 1), (lineLift a b) (hCp k g) := by
        conv_lhs => rw [← shCp g]; rw [map_sum]
      by_cases hd : d < g.totalDegree + 1
      · have hc := congr_arg (hCp d) hsum
        rw [map_sum, sum_eq_single d
          (fun k _ hkd => homComp_ne (hlift_hom (hCpH k g)) hkd)
          (fun hn => absurd (mem_range.mpr hd) hn),
          hc_self (hlift_hom (hCpH d g))] at hc
        rw [← hc]; exact hM.1 ((lineLift a b) g) hg d
      · rw [homogeneousComponent_eq_zero d g (by omega), map_zero]; exact M.zero_mem
    · rw [bot_lt_iff_ne_bot]
      intro hbot
      apply hlt.ne
      refine le_antisymm hlt.le fun f hf => ?_
      have hlM : (lineLift a b) (lineProj a b f) ∈ M := by
        have := M.sub_mem hf (hlt.le (hsub_ker f)); simpa using this
      have hmem : lineProj a b f ∈ N := hlM
      rw [hbot, Ideal.mem_bot] at hmem
      exact hmem
    · rintro ⟨h0, h1⟩
      have haM : zVar a ∈ M := by simpa [N, lineLift] using h0
      have hbM : zVar b ∈ M := by simpa [N, lineLift] using h1
      apply hM.2.2.2
      rw [irrelevantIdeal, span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hja : j = a
      · exact hja ▸ haM
      · by_cases hjb : j = b
        · exact hjb ▸ hbM
        · exact hlt.le (by simp [lnId, lineProj, hja, hjb])
  refine ⟨isSubv_line hIX, ?_, ?_⟩
  · let ptProj : P4 →ₐ[ℂ] ℂ[X] := aeval fun j => if j = a then pX else 0
    let M : Ideal P4 := RingHom.ker ptProj.toRingHom
    have hMsub : X0.IsSubvarietyPrime M := by
      refine ⟨?_, RingHom.ker_isPrime _, le_trans hIX fun f hf => ?_, fun hirr => ?_⟩
      · intro f hf d
        change ptProj (hCp d f) = 0
        let ev0 : ST →ₐ[ℂ] ℂ[X] := aeval ![pX, 0]
        have hcomp : ev0.comp (lineProj a b) = ptProj := algHom_ext fun j => by
            by_cases hja : j = a
            · subst hja; simp [ev0, lineProj, ptProj]
            · by_cases hjb : j = b
              · subst hjb; simp [ev0, lineProj, ptProj, hab.symm]
              · simp [ev0, lineProj, ptProj, hja, hjb]
        have hpt_hom : ∀ k : ℕ, ∀ g : P4, g.IsHomogeneous k → (ptProj g) = pmon k ((ptProj g).coeff k) := fun k g hgh => by
          classical
          rw [g.as_sum, map_sum]
          have hmono : ∀ e ∈ g.support, ptProj (monomial e (g.coeff e)) = pmon k (if e = single a k then g.coeff e else 0) := fun e he => by
              have hde : ∑ j : Fin 5, e j = k := by
                simpa [weight_apply, sum_fintype] using
                  hgh (mSup.mp he)
              dsimp only [ptProj]; rw [aeval_monomial, Polynomial.algebraMap_eq, pSup _ (subset_univ _) _ (fun _ _ => pow_zero _)]
              by_cases hea : ∀ j : Fin 5, j ≠ a → e j = 0
              · have heak : e a = k := by
                  rw [← hde, sum_eq_single a (fun j _ hja => hea j hja) (by simp)]
                have heq : e = single a k := by
                  ext j
                  by_cases hj : j = a
                  · subst hj; simp [heak]
                  · simp [hj, hea j hj]
                rw [if_pos heq, Finset.prod_eq_single a
                  (fun j _ hja => by rw [hea j hja, pow_zero]) (by simp),
                  if_pos rfl, heak, ← Polynomial.C_mul_X_pow_eq_monomial]
              · push Not at hea
                obtain ⟨j₀, hj₀a, hj₀nz⟩ := hea
                have hne : e ≠ single a k := fun h => hj₀nz (by simpa [hj₀a] using congr_arg (fun r : Fin 5 →₀ ℕ => r j₀) h)
                rw [if_neg hne, map_zero, prod_eq_zero (mem_univ j₀)
                  (by rw [if_neg hj₀a, zero_pow hj₀nz]), mul_zero]
          have hs : ∑ e ∈ g.support, ptProj (monomial e (g.coeff e)) = pmon k
                (∑ e ∈ g.support, if e = single a k then g.coeff e else 0) := by
            rw [sum_congr rfl hmono, ← map_sum]
          rw [hs]; simp
        have h0 : ptProj f = 0 := hf
        have hsum : ptProj f = ∑ k ∈ range (f.totalDegree + 1), ptProj (hCp k f) := by
          conv_lhs => rw [← shCp f]; rw [map_sum]
        by_cases hd : d < f.totalDegree + 1
        · have hc := congr_arg (fun p : ℂ[X] => p.coeff d) hsum
          rw [h0, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, sum_eq_single d
            (fun k _ hkd => by
              rw [hpt_hom k _ (hCpH k f), Polynomial.coeff_monomial, if_neg hkd])
            (fun hn => absurd (mem_range.mpr hd) hn)] at hc
          rw [hpt_hom d _ (hCpH d f), ← hc, map_zero]
        · rw [homogeneousComponent_eq_zero d f (by omega), map_zero]
      · let ev0 : ST →ₐ[ℂ] ℂ[X] := aeval ![pX, 0]
        have hcomp : ev0.comp (lineProj a b) = ptProj := algHom_ext fun j => by
            by_cases hja : j = a
            · subst hja; simp [ev0, lineProj, ptProj]
            · by_cases hjb : j = b
              · subst hjb; simp [ev0, lineProj, ptProj, hab.symm]
              · simp [ev0, lineProj, ptProj, hja, hjb]
        change ptProj f = 0
        rw [← AlgHom.congr_fun hcomp f, AlgHom.comp_apply, show lineProj a b f = 0 from hf, map_zero]
      · have h0 : ptProj (mX a) = 0 := hirr (subset_span ⟨a, rfl⟩)
        simp only [ptProj, aeval_X, ↓reduceIte] at h0
        exact Polynomial.X_ne_zero h0
    refine ⟨M, hMsub, lt_of_le_of_ne ?_ fun heq => ?_⟩
    · intro f hf
      let ev0 : ST →ₐ[ℂ] ℂ[X] := aeval ![pX, 0]
      have hcomp : ev0.comp (lineProj a b) = ptProj := algHom_ext fun j => by
          by_cases hja : j = a
          · subst hja; simp [ev0, lineProj, ptProj]
          · by_cases hjb : j = b
            · subst hjb; simp [ev0, lineProj, ptProj, hab.symm]
            · simp [ev0, lineProj, ptProj, hja, hjb]
      change ptProj f = 0
      rw [← AlgHom.congr_fun hcomp f, AlgHom.comp_apply, show lineProj a b f = 0 from hf, map_zero]
    · have hbM : (mX b : P4) ∈ M := by simp [M, ptProj, hab.symm]
      rw [← heq] at hbM
      have hb0 : lineProj a b (mX b) = 0 := hbM
      simp only [lineProj, aeval_X, if_neg hab.symm, ↓reduceIte] at hb0
      exact MvPolynomial.X_ne_zero (1 : Fin 2) hb0
  · intro M₁ M₂ hM₁ hM₂ h1 h2
    obtain ⟨h1h, h1p, h1pos, h1i⟩ := hpull M₁ hM₁ h1
    obtain ⟨h2h, h2p, _, h2i⟩ := hpull M₂ hM₂ (lt_trans h1 h2)
    refine no_strict_chain_above_st_linear h1h h1p h1pos h1i h2h h2p h2i
      (lt_of_le_of_ne (fun g hg => h2.le hg) fun heq => h2.ne (le_antisymm h2.le fun f hf => ?_))
    have hl2 : (lineLift a b) (lineProj a b f) ∈ M₂ := by
      simpa using M₂.sub_mem hf (lt_trans h1 h2 |>.le (hsub_ker f))
    have hl1 : (lineLift a b) (lineProj a b f) ∈ M₁ := by
      have : lineProj a b f ∈ Ideal.comap (lineLift a b).toRingHom M₂ := hl2
      rwa [← heq] at this
    simpa using M₁.add_mem hl1 (h1.le (hsub_ker f))
lemma IX_le_line02 : IX ≤ lnId 0 2 := by
  rw [IX, span_le]; rintro g (rfl | rfl) <;> simp [lnId, lineProj, Q1, Q2, zVar]
lemma IX_le_line13 : IX ≤ lnId 1 3 := by
  rw [IX, span_le]; rintro g (rfl | rfl) <;> simp [lnId, lineProj, Q1, Q2, zVar]
lemma IX_le_line01 : IX ≤ lnId 0 1 := by
  rw [IX, span_le]; rintro g (rfl | rfl) <;> simp [lnId, lineProj, Q1, Q2, zVar]
lemma IX_le_line23 : IX ≤ lnId 2 3 := by
  rw [IX, span_le]; rintro g (rfl | rfl) <;> simp [lnId, lineProj, Q1, Q2, zVar]
def curveC10 : X0.IrredCurve := ⟨lnId 0 2, isCurve_line (Fin.ne_of_val_ne (by omega)) IX_le_line02⟩
def curveC1inf : X0.IrredCurve := ⟨lnId 1 3, isCurve_line (Fin.ne_of_val_ne (by omega)) IX_le_line13⟩
def curveC20 : X0.IrredCurve := ⟨lnId 0 1, isCurve_line (Fin.ne_of_val_ne (by omega)) IX_le_line01⟩
def curveC2inf : X0.IrredCurve := ⟨lnId 2 3, isCurve_line (Fin.ne_of_val_ne (by omega)) IX_le_line23⟩
lemma line13_eq_span : lnId 1 3 = span {zVar 0, zVar 2, zVar 4} := lineIdeal_eq_span (fun j => by fin_cases j <;> simp)
    (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
lemma line02_eq_span : lnId 0 2 = span {zVar 1, zVar 3, zVar 4} := lineIdeal_eq_span (fun j => by fin_cases j <;> simp)
    (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
lemma line23_eq_span : lnId 2 3 = span {zVar 0, zVar 1, zVar 4} := lineIdeal_eq_span (fun j => by fin_cases j <;> simp)
    (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
lemma line01_eq_span : lnId 0 1 = span {zVar 2, zVar 3, zVar 4} := lineIdeal_eq_span (fun j => by fin_cases j <;> simp)
    (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))

/-! ### Prime ideals `pIrred h`, classification of divisors and curves, and DVRs -/

def pIrred (h : ST) : Ideal P4 where
  carrier := {f : P4 | ∀ d : ℕ, h ∣ hom0 (hCp d f)}
  add_mem' {a b} ha hb d := by
    rw [map_add, map_add]; exact dvd_add (ha d) (hb d)
  zero_mem' d := by simp
  smul_mem' r a ha d := by
    have hsum : r * a = ∑ p ∈ range (r.totalDegree + 1), ∑ q ∈ range (a.totalDegree + 1), hCp p r * hCp q a := by
      conv_lhs => rw [← shCp r, ← shCp a, sum_mul]
      exact sum_congr rfl fun p _ => mul_sum _ _ _
    have hrw : hom0 (hCp d (r * a)) = ∑ p ∈ range (r.totalDegree + 1), ∑ q ∈ range (a.totalDegree + 1), hom0 (hCp d
            (hCp p r * hCp q a)) := by
      have h1 := congr_arg (hCp d) hsum
      have h2 := congr_arg hom0 h1; simpa only [map_sum] using h2
    change h ∣ hom0 (hCp d (r * a))
    rw [hrw]; refine Finset.dvd_sum fun p _ => Finset.dvd_sum fun q _ => ?_
    have hpq := (hCpH p r).mul
      (hCpH q a)
    by_cases hd : p + q = d
    · rw [← hd, (hc_self hpq), map_mul]; exact dvd_mul_of_dvd_right (ha q) _
    · rw [homComp_ne hpq hd, map_zero]; exact dvd_zero h
lemma isHomog_primeOfIrred (h : ST) : IsHomogIdeal (pIrred h) := by
  intro f hf k d
  by_cases hdk : d = k
  · subst hdk
    rw [hc_self (hCpH d f)]
    exact hf d
  · rw [homComp_ne (hCpH k f) (Ne.symm hdk), map_zero]
    exact dvd_zero h
lemma isSubvarietyPrime_primeOfIrred {h : ST} (hh : Irreducible h) :
    X0.IsSubvarietyPrime (pIrred h) := by
  have hpr : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.mp hh
  refine ⟨isHomog_primeOfIrred h, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro htop
    have h1 : (1 : P4) ∈ pIrred h := htop.symm ▸ Submodule.mem_top
    have hdvd : h ∣ 1 := by
      simpa [hc_self (ih1 (Fin 5) ℂ)] using h1 0
    exact hh.not_isUnit (isUnit_of_dvd_one hdvd)
  · intro a b hab
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hna, hnb⟩
    have hexa : ∃ d, ¬ h ∣ hom0 (hCp d a) := by
      by_contra hall; push Not at hall; exact hna hall
    have hexb : ∃ d, ¬ h ∣ hom0 (hCp d b) := by
      by_contra hall; push Not at hall; exact hnb hall
    classical
    let da := Nat.find hexa
    let db := Nat.find hexb
    have hda : ¬ h ∣ hom0 (hCp da a) := Nat.find_spec hexa
    have hdb : ¬ h ∣ hom0 (hCp db b) := Nat.find_spec hexb
    have hsum : a * b = ∑ p ∈ range (a.totalDegree + 1), ∑ q ∈ range (b.totalDegree + 1), hCp p a * hCp q b := by
      conv_lhs => rw [← shCp a, ← shCp b, sum_mul]
      exact sum_congr rfl fun p _ => mul_sum _ _ _
    have hdal : da < a.totalDegree + 1 := by
      by_contra hge
      exact hda (by
        rw [homogeneousComponent_eq_zero da a (by omega), map_zero]
        exact dvd_zero h)
    have hdbl : db < b.totalDegree + 1 := by
      by_contra hge
      exact hdb (by
        rw [homogeneousComponent_eq_zero db b (by omega), map_zero]
        exact dvd_zero h)
    have htot : h ∣ hom0 (hCp (da + db) (a * b)) := hab (da + db)
    have hsplit : hom0 (hCp (da + db) (a * b)) = hom0 (hCp da a) * hom0 (hCp db b) + ∑ p ∈ range (a.totalDegree + 1), ∑ q ∈ range (b.totalDegree + 1), if (p, q) = (da, db) then 0
            else hom0 (hCp (da + db)
              (hCp p a * hCp q b)) := by
      have hc := congr_arg (fun g => hom0 (hCp (da + db) g)) hsum
      simp only [map_sum] at hc
      rw [hc]
      have hmain : hom0 (hCp (da + db)
          (hCp da a * hCp db b)) =
          hom0 (hCp da a) * hom0 (hCp db b) := by
        rw [hc_self ((hCpH da a).mul
          (hCpH db b)), map_mul]
      rw [← hmain]
      have hterm : ∀ p q, hom0 (hCp (da + db)
            (hCp p a * hCp q b)) =
          (if (p, q) = (da, db) then
            hom0 (hCp (da + db)
              (hCp da a * hCp db b))
           else 0) +
          (if (p, q) = (da, db) then 0
           else hom0 (hCp (da + db)
             (hCp p a * hCp q b))) :=
        fun p q => by split_ifs with he <;> [cases he; skip] <;> simp
      rw [sum_congr rfl fun p _ => (sum_congr rfl fun q _ => hterm p q).trans
        (sum_add_distrib), sum_add_distrib]
      congr 1
      rw [sum_eq_single da
        (fun p _ hp => sum_eq_zero fun q _ => if_neg fun he => hp (Prod.mk.inj he).1)
        (fun hn => absurd (mem_range.mpr hdal) hn),
        sum_eq_single db
        (fun q _ hq => if_neg fun he => hq (Prod.mk.inj he).2)
        (fun hn => absurd (mem_range.mpr hdbl) hn), if_pos rfl]
    have hrest : h ∣ ∑ p ∈ range (a.totalDegree + 1), ∑ q ∈ range (b.totalDegree + 1), if (p, q) = (da, db) then 0
          else hom0 (hCp (da + db)
            (hCp p a * hCp q b)) := by
      refine Finset.dvd_sum fun p _ => Finset.dvd_sum fun q _ => ?_
      split_ifs with he
      · exact dvd_zero h
      · have hpq := (hCpH p a).mul
          (hCpH q b)
        by_cases hsum_eq : p + q = da + db
        · rw [← hsum_eq, (hc_self hpq), map_mul]
          have hlt : p < da ∨ q < db := by
            have hne : p ≠ da ∨ q ≠ db := by
              by_contra hn; push Not at hn; exact he (Prod.ext hn.1 hn.2)
            omega
          rcases hlt with hpa | hqb
          · exact dvd_mul_of_dvd_left (not_not.mp (Nat.find_min hexa hpa)) _
          · exact dvd_mul_of_dvd_right (not_not.mp (Nat.find_min hexb hqb)) _
        · rw [homComp_ne hpq hsum_eq, map_zero]; exact dvd_zero h
    rw [hsplit] at htot
    have hprod : h ∣ hom0 (hCp da a) * hom0 (hCp db b) := (dvd_add_left hrest).mp htot
    exact (hpr.dvd_or_dvd hprod).elim hda hdb
  · intro f hf d
    rw [(hom0_z_iff
      (hCpH d f)).mpr (isHomog_IX f hf d)]
    exact dvd_zero h
  · intro hirr
    have h0 : zVar 0 ∈ pIrred h := hirr (subset_span ⟨0, rfl⟩)
    have hdvd : h ∣ 1 := by
      simpa [zVar, hc_self (ihX ℂ (0 : Fin 5)), hom0] using
        h0 1
    exact hh.not_isUnit (isUnit_of_dvd_one hdvd)
lemma z0_notMem_primeOfIrred {h : ST} (hh : Irreducible h) : zVar 0 ∉ pIrred h := fun h0 => hh.not_isUnit (isUnit_of_dvd_one (by
    simpa [zVar, hc_self (ihX ℂ (0 : Fin 5)), hom0] using
      h0 1))
lemma mul_tauST_mem_R0 (h : ST) : h * tauST h ∈ R0 := by
  change tauST (h * tauST h) = h * tauST h
  rw [map_mul, tauST_invol, mul_comm]
lemma add_tauST_mem_R0 (h : ST) : h + tauST h ∈ R0 := by
  change tauST (h + tauST h) = h + tauST h
  rw [map_add, tauST_invol, add_comm]
lemma IX_lt_primeOfIrred {h : ST} (hh : Irreducible h) : IX < pIrred h := by
  refine lt_of_le_of_ne (isSubvarietyPrime_primeOfIrred hh).2.2.1 fun heq => ?_
  let g := h * tauST h
  obtain ⟨d, hd⟩ := exists_liftR0Hom_deg g
  have hspec := liftR0_sp (mul_tauST_mem_R0 h) hd
  have hmem : liftR0 g d ∈ pIrred h := fun k => by
    by_cases hkd : k = d
    · subst hkd; rw [(hc_self hspec.1), hspec.2]; exact dvd_mul_right h _
    · rw [homComp_ne hspec.1 (Ne.symm hkd), map_zero]; exact dvd_zero h
  rw [← heq, ← hom0_z_iff hspec.1, hspec.2] at hmem
  have htnz : tauST h ≠ 0 := fun h0 => hh.ne_zero (by rw [← tauST_invol h, h0, map_zero])
  exact mul_ne_zero hh.ne_zero htnz hmem
lemma primeOfIrred_tauST (h : ST) : pIrred (tauST h) = pIrred h := by
  have hle : ∀ u : ST, pIrred u ≤ pIrred (tauST u) := fun u f hf d => by
    obtain ⟨q, hq⟩ := hf d
    refine ⟨tauST q, ?_⟩
    have hinv : tauST (hom0 (hCp d f)) = hom0 (hCp d f) := hom0_mem_R0 _
    rw [← hinv, hq, map_mul]
  refine le_antisymm (fun f hf => ?_) (hle h)
  have h2 := hle (tauST h) hf; rwa [tauST_invol] at h2
lemma primeOfIrred_le_iff {h₁ h₂ : ST} (h1 : Irreducible h₁) (h2 : Irreducible h₂) :
    pIrred h₁ ≤ pIrred h₂ ↔ Associated h₁ h₂ ∨ Associated h₁ (tauST h₂) := by
  constructor
  · intro hle
    let g := h₁ * tauST h₁
    obtain ⟨d, hd⟩ := exists_liftR0Hom_deg g
    have hspec := liftR0_sp (mul_tauST_mem_R0 h₁) hd
    have hmem : liftR0 g d ∈ pIrred h₁ := fun k => by
      by_cases hkd : k = d
      · subst hkd; rw [(hc_self hspec.1), hspec.2]; exact dvd_mul_right h₁ _
      · rw [homComp_ne hspec.1 (Ne.symm hkd), map_zero]; exact dvd_zero h₁
    have hdvd : h₂ ∣ h₁ * tauST h₁ := by
      have h0 : h₂ ∣ hom0 (hCp d (liftR0 g d)) := hle hmem d
      rwa [hc_self hspec.1, hspec.2] at h0
    have hpr2 : Prime h₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp h2
    have h1t : Irreducible (tauST h₁) := (MulEquiv.irreducible_iff tauST.toMulEquiv).mpr h1
    rcases hpr2.dvd_or_dvd hdvd with hd1 | hd2
    · left; exact (h2.associated_of_dvd h1 hd1).symm
    · right
      obtain ⟨u, hu⟩ := h2.associated_of_dvd h1t hd2
      refine ⟨Units.map tauST.toRingHom.toMonoidHom u⁻¹, ?_⟩
      change h₁ * tauST (↑u⁻¹ : ST) = tauST h₂
      rw [← tauST_invol h₁, ← map_mul, ← hu, mul_assoc, Units.mul_inv, mul_one]
  · have hdvd_le : ∀ {u v : ST}, Associated u v → pIrred u ≤ pIrred v := fun {u v} huv f hf d => huv.symm.dvd.trans (hf d)
    rintro (ha | ha)
    · exact hdvd_le ha
    · rw [← primeOfIrred_tauST h₂]; exact hdvd_le ha
lemma primeOfIrred_eq_iff {h₁ h₂ : ST} (h1 : Irreducible h₁) (h2 : Irreducible h₂) :
    pIrred h₁ = pIrred h₂ ↔ Associated h₁ h₂ ∨ Associated h₁ (tauST h₂) := by
  refine ⟨fun h => (primeOfIrred_le_iff h1 h2).mp h.le, fun h => le_antisymm
    ((primeOfIrred_le_iff h1 h2).mpr h) ((primeOfIrred_le_iff h2 h1).mpr ?_)⟩
  rcases h with ha | ha
  · exact Or.inl ha.symm
  · right
    obtain ⟨u, hu⟩ := ha
    refine ⟨Units.map tauST.toRingHom.toMonoidHom u⁻¹, ?_⟩
    change h₂ * tauST (↑u⁻¹ : ST) = tauST h₁
    rw [← tauST_invol h₂, ← map_mul, ← hu, mul_assoc, Units.mul_inv, mul_one]
lemma line02_eq_primeOfIrred : lnId 0 2 = pIrred (mX 1) := by
  apply le_antisymm
  · rw [line02_eq_span, span_le]
    rintro _ (rfl | rfl | rfl) d
    · by_cases hd : d = 1
      · subst hd
        simp [zVar, hc_self (ihX ℂ (1 : Fin 5)), hom0, sq]
      · dsimp only [zVar]; rw [homComp_ne (ihX ℂ (1 : Fin 5)) (Ne.symm hd), map_zero]
        exact dvd_zero _
    · by_cases hd : d = 1
      · subst hd
        simp only [zVar, hc_self (ihX ℂ (3 : Fin 5)), hom0, aeval_X, Fin.isValue, cons_val]
        exact ⟨mX 0 ^ 2 * mX 1, by ring⟩
      · dsimp only [zVar]; rw [homComp_ne (ihX ℂ (3 : Fin 5)) (Ne.symm hd), map_zero]
        exact dvd_zero _
    · by_cases hd : d = 1
      · subst hd
        simp [zVar, hc_self (ihX ℂ (4 : Fin 5)), hom0]
      · dsimp only [zVar]; rw [homComp_ne (ihX ℂ (4 : Fin 5)) (Ne.symm hd), map_zero]
        exact dvd_zero _
  · intro f hf
    rw [← shCp f]
    refine (lnId 0 2).sum_mem fun d _ => ?_
    let fd := hCp d f
    obtain ⟨q, hq⟩ := hf d
    change lineProj 0 2 fd = 0
    let evS : ST →ₐ[ℂ] ℂ[X] := aeval ![pX, 0]
    let evL : ST →ₐ[ℂ] ℂ[X] := aeval ![1, pX ^ 2]
    have hcomp : evS.comp hom0 = evL.comp (lineProj 0 2) := algHom_ext fun j => by fin_cases j <;> simp [evS, hom0, evL, lineProj]
    have h0 : evL (lineProj 0 2 fd) = 0 := by
      have hcf := AlgHom.congr_fun hcomp fd; dsimp only [AlgHom.coe_comp, Function.comp_apply] at hcf; rw [← hcf, hq, map_mul]
      simp [evS]
    have hgh : (lineProj 0 2 fd).IsHomogeneous d := lineProj_isHomogeneous 0 2 (hCpH d f)
    classical
    ext e
    rw [coeff_zero]
    by_contra hne
    have he : e ∈ (lineProj 0 2 fd).support := mSup.mpr hne
    have hde : e 0 + e 1 = d := by
      simpa [weight_apply, sum_fintype, Fin.sum_univ_two] using hgh hne
    have hc := congr_arg (fun p : ℂ[X] => p.coeff (2 * e 1)) h0
    conv_lhs at hc => rw [(lineProj 0 2 fd).as_sum, map_sum]
    have hmono : ∀ e' : Fin 2 →₀ ℕ, ∀ c : ℂ, evL (monomial e' c) = pmon (2 * e' 1) c := fun e' c => by
      dsimp only [evL]; rw [aeval_monomial, Polynomial.algebraMap_eq, pSup _ (subset_univ _) _ (fun _ _ => pow_zero _)]
      simp [Fin.prod_univ_two, ← pow_mul, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [hmono, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
    rw [sum_eq_single e (fun e' he' hne' => if_neg fun h2 => hne' (by
      have hde' : e' 0 + e' 1 = d := by
        simpa [weight_apply, sum_fintype, Fin.sum_univ_two] using
          hgh (mSup.mp he')
      ext j; fin_cases j <;> (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]; omega)))
      (fun hn => absurd he hn), if_pos rfl] at hc
    exact hne hc
lemma line01_eq_primeOfIrred : lnId 0 1 = pIrred (mX 0) := by
  apply le_antisymm
  · rw [line01_eq_span, span_le]
    rintro _ (rfl | rfl | rfl) d
    · by_cases hd : d = 1
      · subst hd
        simp [zVar, hc_self (ihX ℂ (2 : Fin 5)), hom0, sq]
      · dsimp only [zVar]; rw [homComp_ne (ihX ℂ (2 : Fin 5)) (Ne.symm hd), map_zero]
        exact dvd_zero _
    · by_cases hd : d = 1
      · subst hd
        simp only [zVar, hc_self (ihX ℂ (3 : Fin 5)), hom0, aeval_X, Fin.isValue, cons_val]
        exact ⟨mX 0 * mX 1 ^ 2, by ring⟩
      · dsimp only [zVar]; rw [homComp_ne (ihX ℂ (3 : Fin 5)) (Ne.symm hd), map_zero]
        exact dvd_zero _
    · by_cases hd : d = 1
      · subst hd
        simp [zVar, hc_self (ihX ℂ (4 : Fin 5)), hom0]
      · dsimp only [zVar]; rw [homComp_ne (ihX ℂ (4 : Fin 5)) (Ne.symm hd), map_zero]
        exact dvd_zero _
  · intro f hf
    rw [← shCp f]
    refine (lnId 0 1).sum_mem fun d _ => ?_
    let fd := hCp d f
    obtain ⟨q, hq⟩ := hf d
    change lineProj 0 1 fd = 0
    let evT : ST →ₐ[ℂ] ℂ[X] := aeval ![0, pX]
    let evL : ST →ₐ[ℂ] ℂ[X] := aeval ![1, pX ^ 2]
    have hcomp : evT.comp hom0 = evL.comp (lineProj 0 1) := algHom_ext fun j => by fin_cases j <;> simp [evT, hom0, evL, lineProj]
    have h0 : evL (lineProj 0 1 fd) = 0 := by
      have hcf := AlgHom.congr_fun hcomp fd; dsimp only [AlgHom.coe_comp, Function.comp_apply] at hcf; rw [← hcf, hq, map_mul]; simp [evT]
    have hgh : (lineProj 0 1 fd).IsHomogeneous d := lineProj_isHomogeneous 0 1 (hCpH d f)
    classical
    ext e
    rw [coeff_zero]
    by_contra hne
    have he : e ∈ (lineProj 0 1 fd).support := mSup.mpr hne
    have hde : e 0 + e 1 = d := by
      simpa [weight_apply, sum_fintype, Fin.sum_univ_two] using hgh hne
    have hc := congr_arg (fun p : ℂ[X] => p.coeff (2 * e 1)) h0
    conv_lhs at hc => rw [(lineProj 0 1 fd).as_sum, map_sum]
    have hmono : ∀ e' : Fin 2 →₀ ℕ, ∀ c : ℂ, evL (monomial e' c) = pmon (2 * e' 1) c := fun e' c => by
      dsimp only [evL]; rw [aeval_monomial, Polynomial.algebraMap_eq, pSup _ (subset_univ _) _ (fun _ _ => pow_zero _)]
      simp [Fin.prod_univ_two, ← pow_mul, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [hmono, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
    rw [sum_eq_single e (fun e' he' hne' => if_neg fun h2 => hne' (by
      have hde' : e' 0 + e' 1 = d := by
        simpa [weight_apply, sum_fintype, Fin.sum_univ_two] using
          hgh (mSup.mp he')
      ext j; fin_cases j <;> (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]; omega)))
      (fun hn => absurd he hn), if_pos rfl] at hc
    exact hne hc
def swapST : ST ≃ₐ[ℂ] ST := renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
lemma st_prime_above_irred_eq_point {h : ST} (hh : Irreducible h)
    {𝔮 : Ideal ST} (h𝔮 : 𝔮.IsPrime) (hhq : h ∈ 𝔮) (hstrict : ∃ y ∈ 𝔮, ¬ h ∣ y) :
    ∃ s₀ t₀ : ℂ, 𝔮 = RingHom.ker (eval ![s₀, t₀]) := by
  have hproot : ∀ {I : Ideal ST}, I.IsPrime → ∀ {p : ℂ[X]}, p ≠ 0 → paev (mX 0 : ST) p ∈ I → ∃ s₀ : ℂ, mX 0 - mC s₀ ∈ I := fun {I} hIp {p} hpn hpI => by
    induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hn
        have hc : c ≠ 0 := fun h0 => hpn (by simp [h0])
        rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hpI
        exact absurd (I.eq_top_of_isUnit_mem hpI ((Ne.isUnit hc).map mC)) hIp.ne_top
      · obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_root p (by
          rw [degree_eq_natDegree hpn, hn]; exact ne_of_gt (by exact_mod_cast hpos))
        obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hs₀
        have hqn : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hpn)
        rw [hq, map_mul] at hpI
        rcases hIp.mem_or_mem hpI with hl | hqI
        · exact ⟨s₀, by simpa [MvPolynomial.algebraMap_eq] using hl⟩
        · have hd := natDegree_mul (Polynomial.X_sub_C_ne_zero s₀) hqn
          rw [← hq, Polynomial.natDegree_X_sub_C, hn] at hd
          exact ih q.natDegree (by omega) hqn hqI rfl
  have hsubX0 : ∀ (s₀ : ℂ) (g : ST), g - paev (mX 1 : ST)
      (aeval ![pC s₀, pX] g) ∈
      span ({mX 0 - mC s₀} : Set ST) := fun s₀ g => by
    have h0 : mX 0 - mC s₀ ∈ span ({mX 0 - mC s₀} : Set ST) := subset_span rfl
    refine @induction_on ℂ (Fin 2) _ (fun q : ST => q - paev (mX 1 : ST)
          (aeval ![pC s₀, pX] q) ∈
        span ({mX 0 - mC s₀} : Set ST)) g
      (fun c => by
        change mC c - paev (mX 1 : ST)
          (aeval ![pC s₀, pX] (mC c)) ∈ _
        rw [aeval_C, Polynomial.algebraMap_eq, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, sub_self]
        exact Ideal.zero_mem _)
      (fun a b ha hb => by
        have := Ideal.add_mem _ ha hb
        rwa [show a + b - paev (mX 1 : ST)
          (aeval ![pC s₀, pX] (a + b)) =
          (a - paev (mX 1 : ST)
            (aeval ![pC s₀, pX] a)) +
          (b - paev (mX 1 : ST)
            (aeval ![pC s₀, pX] b)) by
              simp only [map_add]; ring])
      fun p i hp => by
        set ep := paev (mX 1 : ST)
          (aeval ![pC s₀, pX] p)
        have hxi : mX i - paev (mX 1 : ST)
            ((aeval ![pC s₀, pX] : ST →ₐ[ℂ] ℂ[X]) (mX i)) ∈
            span ({mX 0 - mC s₀} : Set ST) := by
          fin_cases i
          · simp [MvPolynomial.algebraMap_eq, h0]
          · simp
        rw [map_mul, map_mul, show p * mX i - ep * paev (mX 1 : ST)
            (aeval ![pC s₀, pX] (mX i)) =
          (p - ep) * mX i + ep * (mX i - paev (mX 1 : ST)
              (aeval ![pC s₀, pX] (mX i))) by ring]
        exact Ideal.add_mem _ (mul_mem_right _ _ hp) (mul_mem_left _ _ hxi)
  have hpt : ∀ (s₀ : ℂ), mX 0 - mC s₀ ∈ 𝔮 → (∃ g ∈ 𝔮, aeval ![pC s₀, pX] g ≠ (0 : ℂ[X])) → ∃ t₀ : ℂ, 𝔮 = RingHom.ker (eval ![s₀, t₀]) := by
    intro s₀ hsI ⟨g₀, hg₀I, hg₀nz⟩
    let q₀ := aeval ![pC s₀, pX] g₀
    have hqI : paev (mX 1 : ST) q₀ ∈ 𝔮 := by
      have := 𝔮.sub_mem hg₀I (span_le.mpr (by rintro _ rfl; exact hsI) (hsubX0 s₀ g₀))
      rwa [sub_sub_cancel] at this
    have hqm : paev (mX 0 : ST) q₀ ∈ Ideal.comap swapST.toRingHom 𝔮 := by
      change swapST (paev (mX 0 : ST) q₀) ∈ 𝔮
      rwa [show swapST (paev (mX 0 : ST) q₀) = paev (mX 1 : ST) q₀ from
        Polynomial.induction_on' q₀ (fun _ _ ha hb => by simp [map_add, ha, hb])
          (fun k c => by simp [Polynomial.aeval_monomial, swapST, MvPolynomial.algebraMap_eq])]
    obtain ⟨t₀, ht₀⟩ := hproot (h𝔮.comap swapST.toRingHom) hg₀nz hqm
    have htI : mX 1 - mC t₀ ∈ 𝔮 := by
      simpa [swapST] using (show swapST (mX 0 - mC t₀) ∈ 𝔮 from ht₀)
    have hker : RingHom.ker (eval ![s₀, t₀]) ≤ 𝔮 := fun r hr => by
      have hr1 := span_le.mpr (by rintro _ rfl; exact hsI) (hsubX0 s₀ r)
      have he : (Polynomial.evalRingHom t₀).comp
          (aeval ![pC s₀, pX]).toRingHom =
          eval ![s₀, t₀] :=
        ringHom_ext (fun c => by simp) fun i => by fin_cases i <;> simp
      obtain ⟨w, hw⟩ := dvd_iff_isRoot.mpr ((DFunLike.congr_fun he r).trans hr)
      have hr2 : paev (mX 1 : ST)
          (aeval ![pC s₀, pX] r) ∈ 𝔮 := by
        have hw' : aeval ![pC s₀, pX] r = (pX - pC t₀) * w := hw
        rw [hw', map_mul, show paev (mX 1 : ST)
          (pX - pC t₀) = mX 1 - mC t₀ by
          simp [MvPolynomial.algebraMap_eq]]
        exact 𝔮.mul_mem_right _ htI
      simpa using 𝔮.add_mem hr1 hr2
    refine ⟨t₀, le_antisymm (fun g hg => by_contra fun hng => ?_) hker⟩
    have hgc : g - mC (eval ![s₀, t₀] g) ∈ 𝔮 := hker (by change eval ![s₀, t₀] _ = 0; simp)
    exact h𝔮.ne_top (𝔮.eq_top_of_isUnit_mem (by simpa using 𝔮.sub_mem hg hgc)
      ((Ne.isUnit hng).map mC))
  let e1 : ST ≃ₐ[ℂ] ℂ[X][X] := AlgEquiv.ofAlgHom
    (aeval ![pC pX, pX])
    (mkAlgHomC (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom mC (mX 0)) (mX 1)) (fun c => by simp))
    (Polynomial.algHom_ext' (Polynomial.algHom_ext (by simp [mkAlgHomC])) (by simp [mkAlgHomC]))
    (algHom_ext fun j => by fin_cases j <;> simp [mkAlgHomC])
  have he1C : ∀ p : ℂ[X], e1.symm (pC p) = paev (mX 0 : ST) p := fun p => Polynomial.induction_on' p (fun a b ha hb => by simp [ha, hb])
      fun k c => by simp [e1, mkAlgHomC, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  obtain ⟨y, hyq, hnfy⟩ := hstrict
  by_cases hdeg : (e1 h).natDegree = 0
  · obtain ⟨p, hp⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    have hpn : p ≠ 0 := fun h0 => hh.ne_zero (e1.injective (by rw [← hp, h0, map_zero, map_zero]))
    have heq : h = paev (mX 0 : ST) p := by
      rw [← he1C, hp, e1.symm_apply_apply]
    obtain ⟨s₀, hs₀⟩ := hproot h𝔮 hpn (heq ▸ hhq)
    have hps₀ : Polynomial.IsRoot p s₀ := by_contra fun hnr => by
      obtain ⟨u, v, huv⟩ := (UniqueFactorizationMonoid.irreducible_iff_prime.mp (Polynomial.irreducible_X_sub_C s₀)).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hnr)
      have h1 := congr_arg (paev (mX 0 : ST)) huv
      simp only [map_add, map_mul, map_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← heq] at h1
      exact h𝔮.ne_top (𝔮.eq_top_of_isUnit_mem
        (h1 ▸ 𝔮.add_mem (𝔮.mul_mem_left _ hs₀) (𝔮.mul_mem_left _ hhq)) isUnit_one)
    obtain ⟨w, hw⟩ := dvd_iff_isRoot.mpr hps₀
    have hf : h = (mX 0 - mC s₀) * paev (mX 0 : ST) w := by
      simpa [map_mul, MvPolynomial.algebraMap_eq] using heq.trans (congr_arg _ hw)
    obtain ⟨u, hu⟩ : IsUnit (paev (mX 0 : ST) w) := (hh.isUnit_or_isUnit hf).resolve_left fun hu => by
        obtain ⟨r, hr⟩ := hu.exists_right_inv
        have := congr_arg (eval ![s₀, 0]) hr; simp at this
    have hld : h ∣ mX 0 - mC s₀ := ⟨↑u⁻¹, by rw [hf, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
    refine ⟨s₀, hpt s₀ hs₀ ⟨y, hyq, fun hy0 => hnfy (hld.trans ?_)⟩⟩
    have hs := hsubX0 s₀ y; rw [hy0, map_zero, sub_zero, mem_span_singleton] at hs; exact hs
  · let K : Type := FractionRing ℂ[X]
    let jK : ℂ[X] →+* K := algebraMap ℂ[X] K
    let F := e1 h; let Y := e1 y
    have hFirred : Irreducible F := (MulEquiv.irreducible_iff e1.toMulEquiv).mpr hh
    have hFprim : F.IsPrimitive := isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr => by
      obtain ⟨G, hG⟩ := hr
      refine Polynomial.isUnit_C.mp ((hFirred.isUnit_or_isUnit hG).resolve_right fun hu => hdeg ?_)
      have hrz : r ≠ 0 := fun h0 => hFirred.ne_zero (by simp [hG, h0])
      change F.natDegree = 0
      rw [hG, natDegree_C_mul hrz]; exact natDegree_eq_zero_of_isUnit hu
    have hFK : Irreducible (F.map jK) := (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (p := F) hFprim).mp hFirred
    have hnFK : ¬ F.map jK ∣ Y.map jK := fun hd => hnfy (by
      obtain ⟨Q, hQ⟩ := (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (K := K) hFprim).mpr hd
      exact ⟨e1.symm Q, e1.injective (by rw [map_mul, e1.apply_symm_apply]; exact hQ)⟩)
    obtain ⟨u, v, huv⟩ : IsCoprime (F.map jK) (Y.map jK) := by
      let g := EuclideanDomain.gcd (F.map jK) (Y.map jK)
      obtain ⟨q, hq⟩ : g ∣ F.map jK := EuclideanDomain.gcd_dvd_left _ _
      have hgu : IsUnit g := (hFK.isUnit_or_isUnit hq).resolve_right fun hqu => hnFK <| by
        obtain ⟨ur, hur⟩ := hqu
        exact (show Associated g (F.map jK) from ⟨ur, by rw [hq, ← hur]⟩).dvd_iff_dvd_left.mp
          (EuclideanDomain.gcd_dvd_right _ _)
      obtain ⟨ug, hug⟩ := hgu
      exact ⟨↑ug⁻¹ * EuclideanDomain.gcdA _ _, ↑ug⁻¹ * EuclideanDomain.gcdB _ _, by
        have hb := EuclideanDomain.gcd_eq_gcd_ab (F.map jK) (Y.map jK)
        calc _ = (↑ug⁻¹ : K[X]) * (F.map jK * EuclideanDomain.gcdA _ _ + Y.map jK * EuclideanDomain.gcdB _ _) := by ring
          _ = ↑ug⁻¹ * g := by rw [← hb]
          _ = 1 := by rw [← hug, Units.inv_mul]⟩
    have hclr : ∀ G : K[X], ∃ (s : ℂ[X]) (G₀ : ℂ[X][X]), s ≠ 0 ∧ G₀.map jK = pC (jK s) * G := fun G => by
      classical
      have hpr : ∀ n, ∃ (a : ℂ[X]) (s : nonZeroDivisors ℂ[X]), mk' K a s = G.coeff n := fun n => by
        obtain ⟨⟨a, s⟩, hs⟩ := mk'_surjective (nonZeroDivisors ℂ[X]) (G.coeff n)
        exact ⟨a, s, hs⟩
      choose an sn hsn using hpr
      let s : ℂ[X] := G.support.prod fun n => (sn n).1
      refine ⟨s, G.support.sum fun n => pmon n
        (an n * (G.support.erase n).prod fun m => (sn m).1),
        prod_ne_zero_iff.mpr fun n _ => mem_nonZeroDivisors_iff_ne_zero.mp (sn n).2, ?_⟩
      ext n; simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
      by_cases hn : n ∈ G.support
      · rw [sum_eq_single n (fun m _ hm => if_neg hm) (fun h => absurd hn h), if_pos rfl, show s = (sn n).1 * (G.support.erase n).prod (fun m => (sn m).1) from
            (mul_prod_erase _ _ hn).symm, map_mul, map_mul, ← hsn n,
          mul_right_comm, mk'_spec']
      · rw [sum_eq_zero fun m hm => if_neg (by rintro rfl; exact hn hm), Polynomial.notMem_support_iff.mp hn, map_zero, mul_zero]
    obtain ⟨su, U₀, hsu, hU₀⟩ := hclr u
    obtain ⟨sv, V₀, hsv, hV₀⟩ := hclr v
    have hbez : pC sv * U₀ * F + pC su * V₀ * Y = pC (su * sv) := Polynomial.map_injective jK (frInj ℂ[X] K) (by
        have h1 := congr_arg (pC (jK (su * sv)) * ·) huv
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU₀, hV₀, map_mul, mul_one] at h1 ⊢
        refine Eq.trans (by ring) h1)
    have hres : paev (mX 0 : ST) (su * sv) ∈ 𝔮 := by
      rw [← he1C, ← hbez, map_add, map_mul (e1.symm) _ F, map_mul (e1.symm) _ Y]
      have hFq : e1.symm F ∈ 𝔮 := (e1.symm_apply_apply h).symm ▸ hhq
      have hYq : e1.symm Y ∈ 𝔮 := (e1.symm_apply_apply y).symm ▸ hyq
      exact 𝔮.add_mem (𝔮.mul_mem_left _ hFq) (𝔮.mul_mem_left _ hYq)
    obtain ⟨s₀, hs₀⟩ := hproot h𝔮 (mul_ne_zero hsu hsv) hres
    refine ⟨s₀, hpt s₀ hs₀ ?_⟩
    by_contra hall; push Not at hall
    have hc : F.map (Polynomial.evalRingHom s₀) = 0 := by
      have he : (Polynomial.mapRingHom (Polynomial.evalRingHom s₀)).comp e1.toRingHom = (aeval ![pC s₀, pX]).toRingHom :=
        ringHom_ext (fun c => by simp [e1, Polynomial.algebraMap_eq])
          fun i => by fin_cases i <;> simp [e1]
      exact (DFunLike.congr_fun he h).trans (hall h hhq)
    have hdF : pC (pX - pC s₀) ∣ F := by
      have hk : ∀ k, pX - pC s₀ ∣ F.coeff k := fun k => dvd_iff_isRoot.mpr (by simpa using congr_arg (fun q => q.coeff k) hc)
      choose qk hqk using hk
      refine ⟨F.support.sum fun k => pmon k (qk k), ?_⟩
      ext k; simp only [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hks : k ∈ F.support
      · rw [sum_eq_single k (fun m _ hm => if_neg hm) (fun hn => absurd hks hn), if_pos rfl, ← hqk k]
      · rw [sum_eq_zero fun m hm => if_neg (by rintro rfl; exact hks hm), Polynomial.notMem_support_iff.mp hks, mul_zero]
    exact Polynomial.not_isUnit_X_sub_C s₀ (isPrimitive_iff_isUnit_of_C_dvd.mp hFprim _ hdF)
def pointIdealU0 (s₀ t₀ : ℂ) : Ideal P4 where
  carrier := {f : P4 | ∀ d : ℕ, eval ![s₀, t₀] (hom0 (hCp d f)) = 0}
  add_mem' {a b} ha hb d := by simp [ha d, hb d]
  zero_mem' d := by simp
  smul_mem' r a ha d := by
    have hsum : r * a = ∑ p ∈ range (r.totalDegree + 1), ∑ q ∈ range (a.totalDegree + 1), hCp p r * hCp q a := by
      conv_lhs => rw [← shCp r, ← shCp a, sum_mul]
      exact sum_congr rfl fun p _ => mul_sum _ _ _
    change eval ![s₀, t₀] (hom0 (hCp d (r * a))) = 0
    rw [hsum, map_sum, map_sum, map_sum]; simp only [map_sum]
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    have hpq := (hCpH p r).mul
      (hCpH q a)
    by_cases h : p + q = d
    · rw [← h, (hc_self hpq), map_mul, map_mul, ha q, mul_zero]
    · rw [homComp_ne hpq h, map_zero, map_zero]
lemma isSubvarietyPrime_pointIdealU0 (s₀ t₀ : ℂ) :
    X0.IsSubvarietyPrime (pointIdealU0 s₀ t₀) := by
  let w : Fin 5 → ℂ := ![1, t₀ ^ 2, s₀ ^ 2, s₀ ^ 2 * t₀ ^ 2, s₀ * t₀]
  have hev : ∀ g : P4, eval ![s₀, t₀] (hom0 g) = eval w g := fun g => DFunLike.congr_fun (show (eval ![s₀, t₀]).comp hom0.toRingHom = eval w
      from ringHom_ext (fun c => by simp) (fun j => by fin_cases j <;> simp [hom0, w])) g
  have hker : pointIdealU0 s₀ t₀ = RingHom.ker ((aeval fun j => pC (w j) * pX :
        P4 →ₐ[ℂ] ℂ[X]).toRingHom) := by
    let ψ : P4 →ₐ[ℂ] ℂ[X] := aeval fun j => pC (w j) * pX
    have hψ_hom : ∀ d : ℕ, ∀ g : P4, g.IsHomogeneous d → ψ g = pmon d (eval w g) := fun d g hgh => by
      classical
      rw [g.as_sum, map_sum, map_sum, map_sum]
      refine sum_congr rfl fun e he => ?_
      have hde : ∑ j : Fin 5, e j = d := by
        simpa [weight_apply, sum_fintype] using
          hgh (mSup.mp he)
      simp only [ψ]; rw [aeval_monomial, eval_monomial, Polynomial.algebraMap_eq, ← Polynomial.C_mul_X_pow_eq_monomial, pSup _ (subset_univ _) _ (fun _ _ => pow_zero _), pSup _ (subset_univ _) _ (fun _ _ => pow_zero _)]
      simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hde]
      rw [map_mul, map_prod]; simp only [map_pow, mul_assoc]
    ext f
    simp only [RingHom.mem_ker]
    constructor
    · intro hf
      change ψ f = 0; conv_lhs => rw [← shCp f]
      rw [map_sum]; exact sum_eq_zero fun d _ => by
        rw [hψ_hom d _ (hCpH d f), ← hev, hf d, map_zero]
    · intro h0 d
      rw [hev]
      by_cases hd : d < f.totalDegree + 1
      · have hsum : ψ f = ∑ k ∈ range (f.totalDegree + 1), ψ (hCp k f) := by
          conv_lhs => rw [← shCp f]; rw [map_sum]
        have h0' : ψ f = 0 := h0
        have hc := congr_arg (fun p : ℂ[X] => p.coeff d) hsum
        rw [h0', Polynomial.coeff_zero, Polynomial.finsetSum_coeff, sum_eq_single d
          (fun k _ hkd => by
            rw [hψ_hom k _ (hCpH k f), Polynomial.coeff_monomial, if_neg hkd])
          (fun hn => absurd (mem_range.mpr hd) hn),
          hψ_hom d _ (hCpH d f),
          Polynomial.coeff_monomial, if_pos rfl] at hc
        exact hc.symm
      · rw [homogeneousComponent_eq_zero d f (by omega), map_zero]
  refine ⟨fun f hf k d => ?_, hker ▸ RingHom.ker_isPrime _, fun f hf d => ?_, fun hirr => ?_⟩
  · by_cases hdk : d = k
    · subst hdk; rw [hc_self (hCpH d f)]
      exact hf d
    · rw [homComp_ne (hCpH k f) (Ne.symm hdk), map_zero, map_zero]
  · rw [(hom0_z_iff
      (hCpH d f)).mpr (isHomog_IX f hf d), map_zero]
  · have h0 := hirr (subset_span ⟨0, rfl⟩) 1
    simp [hc_self (ihX ℂ (0 : Fin 5)), hom0] at h0
lemma pointIdealU0_maximal {s₀ t₀ : ℂ} {M : Ideal P4}
    (hM : X0.IsSubvarietyPrime M) (hle : pointIdealU0 s₀ t₀ ≤ M) :
    pointIdealU0 s₀ t₀ = M := by
  refine le_antisymm hle fun f hf => ?_
  by_contra hnf
  have hz0 : zVar 0 ∉ M := fun hz0 => by
    let w : Fin 5 → ℂ := ![1, t₀ ^ 2, s₀ ^ 2, s₀ ^ 2 * t₀ ^ 2, s₀ * t₀]
    apply hM.2.2.2
    rw [irrelevantIdeal, span_le]
    rintro _ ⟨j, rfl⟩
    have hdiff : zVar j - mC (w j) * zVar 0 ∈ pointIdealU0 s₀ t₀ := fun d => by
      have hh : (zVar j - mC (w j) * zVar 0).IsHomogeneous 1 := (ihX ℂ j).sub (by
          simpa only [zVar, zero_add] using (ihC (Fin 5) (w j)).mul
            (ihX ℂ 0))
      by_cases hd : d = 1
      · subst hd; rw [(hc_self hh)]; fin_cases j <;> simp [zVar, hom0, w]
      · rw [homComp_ne hh (Ne.symm hd), map_zero, map_zero]
    have hm := M.add_mem (hle hdiff) (M.mul_mem_left (mC (w j)) hz0)
    rwa [sub_add_cancel] at hm
  change ¬ ∀ d : ℕ, eval ![s₀, t₀] (hom0 (hCp d f)) = 0 at hnf
  push Not at hnf; obtain ⟨d, hcnz⟩ := hnf
  let c : ℂ := eval ![s₀, t₀] (hom0 (hCp d f))
  have hdiff : hCp d f - mC c * zVar 0 ^ d ∈ pointIdealU0 s₀ t₀ := fun k => by
    have hh : (hCp d f - mC c * zVar 0 ^ d).IsHomogeneous d := (hCpH d f).sub (by
        simpa only [zVar, zero_add, one_mul] using (ihC (Fin 5) c).mul
          ((ihX ℂ (0 : Fin 5)).pow d))
    by_cases hk : k = d
    · subst hk; rw [(hc_self hh)]; simp [c, hom0, zVar]
    · rw [homComp_ne hh (Ne.symm hk), map_zero, map_zero]
  have hcz : mC c * zVar 0 ^ d ∈ M := by
    simpa using M.sub_mem (hM.1 f hf d) (hle hdiff)
  have hzpow : zVar 0 ^ d ∈ M := by
    have hcnz' : c ≠ 0 := hcnz
    have := M.mul_mem_left (mC c⁻¹) hcz
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcnz', map_one, one_mul] at this
  exact hz0 (hM.2.1.mem_of_pow_mem d hzpow)
lemma subvarietyPrime_U0_dichotomy {P : Ideal P4}
    (hP : X0.IsSubvarietyPrime P) (hgt : IX < P) (hz0 : zVar 0 ∉ P) :
    (∃ h : ST, Irreducible h ∧ P = pIrred h) ∨ ∃ s₀ t₀ : ℂ, P = pointIdealU0 s₀ t₀ := by
  let degOf : ST → ℕ := fun a => a.support.sup (fun e => e 0 / 2 + e 1 / 2 + e 0 % 2)
  have hlift_iff : ∀ (a : R0) (d : ℕ), (∀ e ∈ a.1.support, e 0 / 2 + e 1 / 2 + e 0 % 2 ≤ d) → (liftR0 a.1 d ∈ P ↔ liftR0 a.1 (degOf a.1) ∈ P) := fun a d hd => by
    have hs1 := liftR0_sp a.2 hd
    have hs2 := liftR0_sp a.2 (d := degOf a.1) (fun e he => le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he)
    have hz0h := ihX ℂ (0 : Fin 5)
    have hdiff : liftR0 a.1 d * zVar 0 ^ degOf a.1 - liftR0 a.1 (degOf a.1) * zVar 0 ^ d ∈ IX :=
      by
        have h1 : (liftR0 a.1 d * zVar 0 ^ degOf a.1).IsHomogeneous (d + degOf a.1) := by
          simpa only [zVar, one_mul] using hs1.1.mul (hz0h.pow (degOf a.1))
        have h2 : (liftR0 a.1 (degOf a.1) * zVar 0 ^ d).IsHomogeneous (d + degOf a.1) := by
          simpa only [zVar, one_mul, add_comm (degOf a.1) d] using hs2.1.mul (hz0h.pow d)
        exact (hom0_z_iff (h1.sub h2)).mp
          (by rw [map_sub, map_mul, map_mul, hs1.2, hs2.2]; simp [hom0, zVar])
    constructor <;> intro hm
    · have hmul : liftR0 a.1 (degOf a.1) * zVar 0 ^ d ∈ P := by
        have := P.sub_mem (P.mul_mem_right (zVar 0 ^ degOf a.1) hm) (hP.2.2.1 hdiff)
        rwa [sub_sub_cancel] at this
      exact (hP.2.1.mem_or_mem hmul).resolve_right fun hp => hz0 (hP.2.1.mem_of_pow_mem _ hp)
    · have hmul : liftR0 a.1 d * zVar 0 ^ degOf a.1 ∈ P := by
        have := P.add_mem (hP.2.2.1 hdiff) (P.mul_mem_right (zVar 0 ^ d) hm)
        rwa [sub_add_cancel] at this
      exact (hP.2.1.mem_or_mem hmul).resolve_right fun hp => hz0 (hP.2.1.mem_of_pow_mem _ hp)
  have hhom0_iff : ∀ {d : ℕ} {f : P4}, f.IsHomogeneous d → (liftR0 (hom0 f) (degOf (hom0 f)) ∈ P ↔ f ∈ P) := fun {d} {f} hfh => by
    have hs := liftR0_sp (hom0_mem_R0 f) (d := degOf (hom0 f)) (fun e he => le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he)
    have hz0h := ihX ℂ (0 : Fin 5)
    have hdiff : liftR0 (hom0 f) (degOf (hom0 f)) * zVar 0 ^ d - f * zVar 0 ^ degOf (hom0 f) ∈ IX :=
      by
        have h1 : (liftR0 (hom0 f) (degOf (hom0 f)) * zVar 0 ^ d).IsHomogeneous (degOf (hom0 f) + d) := by
          simpa only [zVar, one_mul] using hs.1.mul (hz0h.pow d)
        have h2 : (f * zVar 0 ^ degOf (hom0 f)).IsHomogeneous (degOf (hom0 f) + d) := by
          simpa only [zVar, one_mul, add_comm d] using hfh.mul (hz0h.pow (degOf (hom0 f)))
        exact (hom0_z_iff (h1.sub h2)).mp (by rw [map_sub, map_mul, map_mul, hs.2]; simp [hom0, zVar])
    constructor <;> intro hm
    · have hmul : f * zVar 0 ^ degOf (hom0 f) ∈ P := by
        have := P.sub_mem (P.mul_mem_right (zVar 0 ^ d) hm) (hP.2.2.1 hdiff)
        rwa [sub_sub_cancel] at this
      exact (hP.2.1.mem_or_mem hmul).resolve_right fun hp => hz0 (hP.2.1.mem_of_pow_mem _ hp)
    · have hmul : liftR0 (hom0 f) (degOf (hom0 f)) * zVar 0 ^ d ∈ P := by
        have := P.add_mem (hP.2.2.1 hdiff) (P.mul_mem_right (zVar 0 ^ degOf (hom0 f)) hm)
        rwa [sub_add_cancel] at this
      exact (hP.2.1.mem_or_mem hmul).resolve_right fun hp => hz0 (hP.2.1.mem_of_pow_mem _ hp)
  let 𝔭 : Ideal R0 :=
    { carrier := {a : R0 | liftR0 a.1 (degOf a.1) ∈ P}
      zero_mem' := by simp [liftR0]
      add_mem' := fun {a b} ha hb => by
        let D := max (max (degOf a.1) (degOf b.1)) (degOf (a + b).1)
        have hsa := liftR0_sp a.2 (d := D) (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
            ((le_max_left _ _).trans (le_max_left _ _)))
        have hsb := liftR0_sp b.2 (d := D) (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
            ((le_max_right _ _).trans (le_max_left _ _)))
        have hsab := liftR0_sp (a + b).2 (d := D) (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
            (le_max_right _ _))
        have hdiff : liftR0 (a + b).1 D - (liftR0 a.1 D + liftR0 b.1 D) ∈ IX := (hom0_z_iff (hsab.1.sub (hsa.1.add hsb.1))).mp
            (by rw [map_sub, map_add, hsab.2, hsa.2, hsb.2]; exact sub_self (a.1 + b.1))
        refine (hlift_iff (a + b) D (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
            (le_max_right _ _))).mp ?_
        have haD := (hlift_iff a D (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
            ((le_max_left _ _).trans (le_max_left _ _)))).mpr ha
        have hbD := (hlift_iff b D (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
            ((le_max_right _ _).trans (le_max_left _ _)))).mpr hb
        simpa using P.add_mem (hP.2.2.1 hdiff) (P.add_mem haD hbD)
      smul_mem' := fun r a ha => by
        have hsr := liftR0_sp r.2 (d := degOf r.1) (fun e he => le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he)
        have hsa := liftR0_sp a.2 (d := degOf a.1) (fun e he => le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he)
        let D := max (degOf r.1 + degOf a.1) (degOf (r * a).1)
        have hsra := liftR0_sp (r * a).2 (d := D) (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
            (le_max_right _ _))
        have hmul_hom : (liftR0 r.1 (degOf r.1) * liftR0 a.1 (degOf a.1) * zVar 0 ^ (D - (degOf r.1 + degOf a.1))).IsHomogeneous D := by
          have := (hsr.1.mul hsa.1).mul ((ihX ℂ (0 : Fin 5)).pow
            (D - (degOf r.1 + degOf a.1)))
          have hDadd : degOf r.1 + degOf a.1 + (D - (degOf r.1 + degOf a.1)) = D := Nat.add_sub_cancel' (le_max_left _ _)
          simpa only [zVar, one_mul, hDadd] using this
        have hdiff : liftR0 (r * a).1 D - liftR0 r.1 (degOf r.1) * liftR0 a.1 (degOf a.1) * zVar 0 ^ (D - (degOf r.1 + degOf a.1)) ∈ IX := (hom0_z_iff (hsra.1.sub hmul_hom)).mp
            (by rw [map_sub, sub_eq_zero, map_mul, map_mul, hsra.2, hsr.2, hsa.2]; simp [hom0, zVar])
        exact (hlift_iff (r * a) D (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
            (le_max_right _ _))).mp (by
          have h1 := P.add_mem (hP.2.2.1 hdiff) (P.mul_mem_right (zVar 0 ^ (D - (degOf r.1 + degOf a.1))) (P.mul_mem_left (liftR0 r.1 (degOf r.1)) ha))
          rwa [sub_add_cancel] at h1) }
  have h𝔭_prime : 𝔭.IsPrime := by
    refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
    · have h1 : (1 : R0) ∈ 𝔭 := htop.symm ▸ Submodule.mem_top
      have h1P : zVar 0 ∈ P := by
        have := (hlift_iff 1 1 (fun e he => by
          have : e = 0 := by simpa [support_one] using he
          simp [this])).mpr h1
        have hs := liftR0_sp R0.one_mem (d := 1) (fun e he => by
          have : e = 0 := by simpa [support_one] using he
          simp [this])
        have hdiff : zVar 0 - liftR0 1 1 ∈ IX := (hom0_z_iff ((ihX ℂ 0).sub hs.1)).mp
            (by rw [map_sub, hs.2]; simp [hom0])
        simpa using P.add_mem (hP.2.2.1 hdiff) this
      exact hz0 h1P
    · have hsa := liftR0_sp a.2 (d := degOf a.1) (fun e he => le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he)
      have hsb := liftR0_sp b.2 (d := degOf b.1) (fun e he => le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he)
      let D := max (degOf a.1 + degOf b.1) (degOf (a * b).1)
      have hsab := liftR0_sp (a * b).2 (d := D) (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
          (le_max_right _ _))
      have hmul_hom : (liftR0 a.1 (degOf a.1) * liftR0 b.1 (degOf b.1) * zVar 0 ^ (D - (degOf a.1 + degOf b.1))).IsHomogeneous D := by
        have hDadd : degOf a.1 + degOf b.1 + (D - (degOf a.1 + degOf b.1)) = D := Nat.add_sub_cancel' (le_max_left _ _)
        simpa only [zVar, one_mul, hDadd] using
          (hsa.1.mul hsb.1).mul ((ihX ℂ (0 : Fin 5)).pow
            (D - (degOf a.1 + degOf b.1)))
      have hdiff : liftR0 a.1 (degOf a.1) * liftR0 b.1 (degOf b.1) * zVar 0 ^ (D - (degOf a.1 + degOf b.1)) - liftR0 (a * b).1 D ∈ IX := (hom0_z_iff (hmul_hom.sub hsab.1)).mp
          (by rw [map_sub, map_mul, map_mul, hsab.2, hsa.2, hsb.2]; simp [hom0, zVar])
      have habD := (hlift_iff (a * b) D (fun e he => (le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he).trans
          (le_max_right _ _))).mpr hab
      have hprodP : liftR0 a.1 (degOf a.1) * liftR0 b.1 (degOf b.1) ∈ P := (hP.2.1.mem_or_mem (show liftR0 a.1 (degOf a.1) * liftR0 b.1 (degOf b.1) * zVar 0 ^ (D - (degOf a.1 + degOf b.1)) ∈ P by
            simpa using P.add_mem (hP.2.2.1 hdiff) habD)).resolve_right
          fun hp => hz0 (hP.2.1.mem_of_pow_mem _ hp)
      exact hP.2.1.mem_or_mem hprodP
  have hint : Algebra.IsIntegral R0 ST := ⟨fun y => by
    refine ⟨pX ^ 2 - pC ⟨y + tauST y, add_tauST_mem_R0 y⟩ * pX + pC ⟨y * tauST y, mul_tauST_mem_R0 y⟩, ?_, ?_⟩
    · rw [sub_eq_add_neg, add_assoc]
      refine Polynomial.monic_X_pow_add (lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_))
      · rw [Polynomial.degree_neg]
        exact (Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num)
      · exact Polynomial.degree_C_le.trans_lt (by norm_num)
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      change y ^ 2 - (y + tauST y) * y + y * tauST y = 0; ring⟩
  have hbot_le : Ideal.comap (algebraMap R0 ST) (⊥ : Ideal ST) ≤ 𝔭 := fun a ha => by
    have ha0 : a = 0 := sExt (Ideal.mem_bot.mp ha)
    rw [ha0]; exact 𝔭.zero_mem
  obtain ⟨𝔮, _, h𝔮_pr, h𝔮_over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔭 (⊥ : Ideal ST) hbot_le
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
    obtain ⟨f, hfP, hfIX⟩ := Set.exists_of_ssubset hgt
    have hex : ∃ d, hCp d f ∉ IX := by
      by_contra hall; push Not at hall
      exact hfIX (by
        rw [← shCp f]
        exact IX.sum_mem fun d _ => hall d)
    obtain ⟨d, hfd⟩ := hex
    intro hbot
    have hmem : (⟨hom0 (hCp d f), hom0_mem_R0 _⟩ : R0) ∈ 𝔭 := (hhom0_iff (hCpH d f)).mpr (hP.1 f hfP d)
    rw [hbot, Ideal.mem_bot] at hmem
    exact hfd ((hom0_z_iff
      (hCpH d f)).mp (congr_arg sVal hmem))
  have h𝔮_ne_bot : 𝔮 ≠ ⊥ := fun hb => h𝔭_ne_bot (by
    rw [← h𝔮_over, hb, eq_bot_iff]; exact fun a ha => Ideal.mem_bot.mpr (sExt (Ideal.mem_bot.mp ha)))
  obtain ⟨y₀, hy₀q, hy₀nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔮_ne_bot
  have hex_irr : ∃ h : ST, Irreducible h ∧ h ∈ 𝔮 := by
    obtain ⟨f, hfirr, hfass⟩ := WfDvdMonoid.exists_factors y₀ hy₀nz
    obtain ⟨u, hu⟩ := hfass
    have hprod : f.prod ∈ 𝔮 := by
      have := 𝔮.mul_mem_right (u.inv : ST) hy₀q
      rwa [← hu, mul_assoc, Units.val_inv, mul_one] at this
    have hmem : ∀ s : Multiset ST, (∀ r ∈ s, Irreducible r) → s.prod ∈ 𝔮 → ∃ h ∈ s, h ∈ 𝔮 := fun s => Multiset.induction_on s (fun _ h1 => absurd (eq_top_of_isUnit_mem 𝔮 h1 isUnit_one)
        h𝔮_pr.ne_top)
        (fun a s ih hs hps => by
          rw [Multiset.prod_cons] at hps
          rcases h𝔮_pr.mem_or_mem hps with ha | hs'
          · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
          · obtain ⟨h, hms, hhq⟩ := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr)) hs'
            exact ⟨h, Multiset.mem_cons_of_mem hms, hhq⟩)
    obtain ⟨h, hmf, hhq⟩ := hmem f hfirr hprod
    exact ⟨h, hfirr h hmf, hhq⟩
  obtain ⟨h, hh, hhq⟩ := hex_irr
  have hle : pIrred h ≤ P := fun f hf => by
    rw [← shCp f]
    refine P.sum_mem fun d _ => ?_
    obtain ⟨q, hq⟩ := hf d
    have hmemq : hom0 (hCp d f) ∈ 𝔮 := hq ▸ 𝔮.mul_mem_right q hhq
    have hmemp : (⟨hom0 (hCp d f), hom0_mem_R0 _⟩ : R0) ∈ 𝔭 := by
      rw [← h𝔮_over]; exact hmemq
    exact (hhom0_iff (hCpH d f)).mp hmemp
  by_cases hstrict : ∃ y ∈ 𝔮, ¬ h ∣ y
  · right
    obtain ⟨s₀, t₀, h𝔮_eq⟩ := st_prime_above_irred_eq_point hh h𝔮_pr hhq hstrict
    refine ⟨s₀, t₀, le_antisymm (fun f hf d => ?_) (fun f hf => ?_)⟩
    · have hmemp : (⟨hom0 (hCp d f), hom0_mem_R0 _⟩ : R0) ∈ 𝔭 := (hhom0_iff (hCpH d f)).mpr (hP.1 f hf d)
      rw [← h𝔮_over, Ideal.mem_comap, h𝔮_eq] at hmemp
      exact hmemp
    · rw [← shCp f]
      refine P.sum_mem fun d _ => ?_
      have hmemq : hom0 (hCp d f) ∈ 𝔮 := by
        rw [h𝔮_eq]; exact hf d
      have hmemp : (⟨hom0 (hCp d f), hom0_mem_R0 _⟩ : R0) ∈ 𝔭 := by
        rw [← h𝔮_over]; exact hmemq
      exact (hhom0_iff (hCpH d f)).mp hmemp
  · left
    push Not at hstrict
    refine ⟨h, hh, le_antisymm (fun f hf d => hstrict _ ?_) hle⟩
    have hmemp : (⟨hom0 (hCp d f), hom0_mem_R0 _⟩ : R0) ∈ 𝔭 := (hhom0_iff (hCpH d f)).mpr (hP.1 f hf d)
    rw [← h𝔮_over] at hmemp; exact hmemp
lemma exists_zero_of_irred_st {h : ST} (hh : Irreducible h) :
    ∃ s₀ t₀ : ℂ, eval ![s₀, t₀] h = 0 := by
  let e1 : ST ≃ₐ[ℂ] ℂ[X][X] := AlgEquiv.ofAlgHom
      (aeval ![pC pX, pX])
      (mkAlgHomC (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom mC (mX 0)) (mX 1))
        (fun c => by simp))
      (Polynomial.algHom_ext' (Polynomial.algHom_ext (by simp [mkAlgHomC])) (by simp [mkAlgHomC]))
      (algHom_ext fun j => by fin_cases j <;> simp [mkAlgHomC])
  let F := e1 h
  by_cases hd : 1 ≤ F.natDegree
  · have hlnz : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
      ((MulEquiv.irreducible_iff e1.toMulEquiv).mpr hh).ne_zero
    obtain ⟨s₀, hs₀⟩ := Infinite.exists_notMem_finset F.leadingCoeff.roots.toFinset
    have hsnz : F.leadingCoeff.eval s₀ ≠ 0 := fun h0 => hs₀ (Multiset.mem_toFinset.mpr ((mem_roots hlnz).mpr h0))
    let q : ℂ[X] := F.map (Polynomial.evalRingHom s₀)
    have hqdeg : q.natDegree = F.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hsnz
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root q (by
      rw [degree_eq_natDegree fun h0 => by simp [h0] at hqdeg; omega]
      exact_mod_cast (show q.natDegree ≠ 0 by omega))
    refine ⟨s₀, t₀, ?_⟩
    have hext : (Polynomial.evalRingHom t₀).comp
        ((Polynomial.mapRingHom (Polynomial.evalRingHom s₀)).comp e1.toRingHom) =
        eval ![s₀, t₀] :=
      ringHom_ext (fun c => by simp [e1]) (fun j => by fin_cases j <;> simp [e1])
    exact (RingHom.congr_fun hext h).symm.trans ht₀
  · obtain ⟨p, hp⟩ := Polynomial.natDegree_eq_zero.mp (show F.natDegree = 0 by omega)
    have hp' : e1 h = pC p := hp.symm
    have hpnz : p ≠ 0 := fun h0 => hh.ne_zero (e1.injective (by rw [hp', h0, map_zero, map_zero]))
    have hpdeg : p.degree ≠ 0 := fun h0 => by
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le)
      have hcnz : c ≠ 0 := fun hc => hpnz (by simp [hc])
      exact hh.not_isUnit ((show h = mC c from e1.injective (by rw [hp']; simp [e1])) ▸
        (Ne.isUnit hcnz).map mC)
    obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_root p hpdeg
    refine ⟨s₀, 0, ?_⟩
    have hh_eq : h = e1.symm (pC p) := e1.injective (by rw [e1.apply_symm_apply]; exact hp.symm)
    rw [hh_eq]
    have hext : (eval ![s₀, (0 : ℂ)]).comp
        (e1.symm.toRingHom.comp pC) = Polynomial.evalRingHom s₀ :=
      Polynomial.ringHom_ext (fun c => by simp [e1, mkAlgHomC]) (by simp [e1, mkAlgHomC])
    exact (RingHom.congr_fun hext p).trans hs₀
lemma subvarietyPrime_z0_mem {P : Ideal P4} (hP : X0.IsSubvarietyPrime P) (hz0 : zVar 0 ∈ P) :
    lnId 1 3 ≤ P ∨ lnId 2 3 ≤ P := by
  have hz4 : zVar 4 ∈ P := hP.2.1.mem_of_pow_mem 2 (by
    have hq2 : Q2 ∈ P := hP.2.2.1 (subset_span (by simp))
    simpa [Q2] using P.add_mem hq2 (P.mul_mem_right (zVar 3) hz0))
  have hz12 : zVar 1 * zVar 2 ∈ P := by
    have hq1 : Q1 ∈ P := hP.2.2.1 (subset_span (by simp))
    simpa [Q1] using P.sub_mem (P.mul_mem_right (zVar 3) hz0) hq1
  rcases hP.2.1.mem_or_mem hz12 with hz1 | hz2
  · right; rw [line23_eq_span, span_le]; rintro _ (rfl | rfl | rfl) <;> assumption
  · left; rw [line13_eq_span, span_le]; rintro _ (rfl | rfl | rfl) <;> assumption
lemma not_pointIdealU0_le_primeOfIrred (s₀ t₀ : ℂ) {h : ST} (hh : Irreducible h) :
    ¬ pointIdealU0 s₀ t₀ ≤ pIrred h := by
  intro hle
  have hs : zVar 2 - mC (s₀ ^ 2) * zVar 0 ∈ pIrred h := hle fun d => by
    have hhom : (zVar 2 - mC (s₀ ^ 2) * zVar 0).IsHomogeneous 1 := (ihX ℂ 2).sub (by
        simpa only [zVar, zero_add] using (ihC (Fin 5) (s₀ ^ 2)).mul
          (ihX ℂ 0))
    by_cases hd : d = 1
    · subst hd; rw [(hc_self hhom)]; simp [zVar, hom0]
    · rw [homComp_ne hhom (Ne.symm hd), map_zero, map_zero]
  have ht : zVar 1 - mC (t₀ ^ 2) * zVar 0 ∈ pIrred h := hle fun d => by
    have hhom : (zVar 1 - mC (t₀ ^ 2) * zVar 0).IsHomogeneous 1 := (ihX ℂ 1).sub (by
        simpa only [zVar, zero_add] using (ihC (Fin 5) (t₀ ^ 2)).mul
          (ihX ℂ 0))
    by_cases hd : d = 1
    · subst hd; rw [(hc_self hhom)]; simp [zVar, hom0]
    · rw [homComp_ne hhom (Ne.symm hd), map_zero, map_zero]
  have hpr : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.mp hh
  have hdvd_s : h ∣ (mX 0 - mC s₀) * (mX 0 + mC s₀) := by
    have h1 := hs 1
    have hhom : (zVar 2 - mC (s₀ ^ 2) * zVar 0).IsHomogeneous 1 := (ihX ℂ 2).sub (by
        simpa only [zVar, zero_add] using (ihC (Fin 5) (s₀ ^ 2)).mul
          (ihX ℂ 0))
    rw [(hc_self hhom)] at h1
    convert h1 using 1; simp [zVar, hom0, map_pow]; ring
  have hdvd_t : h ∣ (mX 1 - mC t₀) * (mX 1 + mC t₀) := by
    have h1 := ht 1
    have hhom : (zVar 1 - mC (t₀ ^ 2) * zVar 0).IsHomogeneous 1 := (ihX ℂ 1).sub (by
        simpa only [zVar, zero_add] using (ihC (Fin 5) (t₀ ^ 2)).mul
          (ihX ℂ 0))
    rw [(hc_self hhom)] at h1
    convert h1 using 1; simp [zVar, hom0, map_pow]; ring
  have h1 : ∃ a : ℂ, h ∣ mX 0 - mC a := by
    rcases hpr.dvd_or_dvd hdvd_s with hd | hd
    · exact ⟨s₀, hd⟩
    · exact ⟨-s₀, by simpa [sub_eq_add_neg] using hd⟩
  have h2 : ∃ b : ℂ, h ∣ mX 1 - mC b := by
    rcases hpr.dvd_or_dvd hdvd_t with hd | hd
    · exact ⟨t₀, hd⟩
    · exact ⟨-t₀, by simpa [sub_eq_add_neg] using hd⟩
  obtain ⟨a, q1, hq1⟩ := h1
  obtain ⟨b, q2, hq2⟩ := h2
  have hev1 := congr_arg (eval ![a, b + 1]) hq1
  simp only [map_sub, map_mul, eval_X, eval_C, cons_val_zero, sub_self] at hev1
  have hq1u : IsUnit q1 := by
    have hdeg : (mX 0 - mC a : ST).totalDegree = 1 := by
      have hle : (mX 0 - mC a : ST).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      have hge : 1 ≤ (mX 0 - mC a : ST).totalDegree := by
        have hmem : single (0 : Fin 2) 1 ∈ (mX 0 - mC a : ST).support := by
          rw [mSup, coeff_sub, coeff_X, coeff_C, if_neg (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))]; norm_num
        exact le_trans (by simp) (le_sup hmem)
      omega
    have hdeg' := (congr_arg totalDegree hq1).symm.trans hdeg; rw [st_totalDegree_mul hh.ne_zero (fun h0 => by rw [h0, mul_zero, totalDegree_zero] at hdeg'; omega)] at hdeg'
    have hhpos : 1 ≤ h.totalDegree := by
      by_contra h0
      have hhc := totalDegree_eq_zero_iff_eq_C.mp (show h.totalDegree = 0 by omega)
      rw [hhc] at hh
      by_cases hcz : coeff 0 h = 0
      · exact hh.ne_zero (by simp [hcz])
      · exact hh.not_isUnit ((Ne.isUnit hcz).map mC)
    have hc := totalDegree_eq_zero_iff_eq_C.mp (show q1.totalDegree = 0 by omega)
    have hcnz : q1.coeff 0 ≠ 0 := fun h0 => by
      rw [hc, h0, map_zero, mul_zero] at hq1; simp [hq1] at hdeg
    exact hc.symm ▸ (Ne.isUnit hcnz).map mC
  obtain ⟨u, rfl⟩ := hq1u
  have hh0 : eval ![a, b + 1] h = 0 := (mul_eq_zero.mp hev1.symm).resolve_right (u.isUnit.map (eval ![a, b + 1])).ne_zero
  have hev2 := congr_arg (eval ![a, b + 1]) hq2
  simp [hh0] at hev2
theorem isPrimeDivisor_iff (P : Ideal P4) :
    X0.IsPrimeDivisorIdeal P ↔ P = lnId 1 3 ∨ P = lnId 2 3 ∨ ∃ h : ST, Irreducible h ∧ P = pIrred h := by
  have hline : ∀ (a b : Fin 5), (a = 1 ∧ b = 3 ∨ a = 2 ∧ b = 3) → X0.IsPrimeDivisorIdeal (lnId a b) := by
    intro a b hab
    have hne : a ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Fin.ne_of_val_ne (by omega)
    have hIX : IX ≤ lnId a b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact IX_le_line13
      · exact IX_le_line23
    have hlt : IX < lnId a b := lt_of_le_of_ne hIX fun heq => zVar_notMem_IX 0 (heq ▸ by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [lnId, lineProj, zVar])
    refine ⟨isSubv_line hIX, hlt, fun Q hQ hQP => ?_⟩
    by_cases hQIX : Q = IX
    · exact Or.inl hQIX
    · right
      have hgt : IX < Q := lt_of_le_of_ne hQ.2.2.1 (Ne.symm hQIX)
      by_cases hz0 : zVar 0 ∈ Q
      · rcases subvarietyPrime_z0_mem hQ hz0 with hl1 | hl2
        · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact le_antisymm hQP hl1
          · exfalso
            exact (by simp [lnId, lineProj, zVar] : zVar 2 ∉ lnId 2 3)
              (hQP (hl1 (by rw [line13_eq_span]; exact subset_span (by simp))))
        · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exfalso
            exact (by simp [lnId, lineProj, zVar] : zVar 1 ∉ lnId 1 3)
              (hQP (hl2 (by rw [line23_eq_span]; exact subset_span (by simp))))
          · exact le_antisymm hQP hl2
      · exfalso
        have hcomap_sub : ∀ (i : Fin 4) {J : Ideal P4}, X0.IsSubvarietyPrime J → X0.IsSubvarietyPrime (Ideal.comap (symPoly i).toRingHom J) := by
          intro i J ⟨hJh, hJp, hJIX, hJirr⟩
          refine ⟨fun f hf d => ?_, hJp.comap _, fun f hf => hJIX ((symPoly_mem_IX_iff i f).mpr hf), ?_⟩
          · change symPoly i (hCp d f) ∈ J
            have hsum : symPoly i f = ∑ k ∈ range (f.totalDegree + 1), symPoly i (hCp k f) := by
              conv_lhs => rw [← shCp f]; rw [map_sum]
            have hcomp : hCp d (symPoly i f) = symPoly i (hCp d f) := by
              rw [hsum, map_sum, sum_eq_single d
                (fun k _ hk => homComp_ne (sym_hom i
                  (hCpH k f))
                  hk)
                (fun hd => by
                  rw [homogeneousComponent_eq_zero _ f
                    (by simp only [mem_range, not_lt] at hd; omega), map_zero, map_zero]),
                hc_self (sym_hom i
                  (hCpH d f))]
            rw [← hcomp]; exact hJh _ hf d
          · intro hle; apply hJirr; rw [irrelevantIdeal, span_le]; rintro _ ⟨k, rfl⟩
            have hm : symPoly i (mX (symPerm i k)) ∈ J := hle (subset_span ⟨symPerm i k, rfl⟩)
            have he : symPoly i (mX (symPerm i k)) = mX k := by
              simp [symPoly, symPerm_self]
            exact he ▸ hm
        have hreduce : ∀ (i : Fin 4) (v : ST), Irreducible v → symPoly i (zVar 0) = zVar i.castSucc → zVar i.castSucc ∉ lnId a b → Ideal.comap (symPoly i).toRingHom (lnId a b) = pIrred v → False := by
          intro i v hv hzi hznotL hcomL
          let Q' : Ideal P4 := Ideal.comap (symPoly i).toRingHom Q
          have hQ' : X0.IsSubvarietyPrime Q' := hcomap_sub i hQ
          have hgt' : IX < Q' := lt_of_le_of_ne hQ'.2.2.1 fun he => hgt.ne (by
            ext f; constructor
            · intro hf; exact hQ.2.2.1 hf
            · intro hf
              have h1 : symPoly i f ∈ Q' := by change symPoly i (symPoly i f) ∈ Q; rwa [symPoly_invol]
              rw [← he] at h1; exact (symPoly_mem_IX_iff i f).mp h1)
          have hle' : Q' ≤ pIrred v := hcomL ▸ fun f hf => hQP hf
          have hz0' : zVar 0 ∉ Q' := fun h0 => hznotL (hQP (by simpa [Q', hzi] using h0))
          rcases subvarietyPrime_U0_dichotomy hQ' hgt' hz0' with ⟨h', hh', hQ'eq⟩ | ⟨s₀, t₀, hQ'eq⟩
          · rw [hQ'eq] at hle'
            have heq' : Q' = pIrred v := hQ'eq.trans ((primeOfIrred_eq_iff hh' hv).mpr ((primeOfIrred_le_iff hh' hv).mp hle'))
            rw [← hcomL] at heq'
            have hQL : Q = lnId a b := by
              ext f; have := SetLike.ext_iff.mp heq' (symPoly i f)
              simpa [Q', symPoly_invol] using this
            apply hz0; rw [hQL]
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [lnId, lineProj, zVar]
          · rw [hQ'eq] at hle'
            exact not_pointIdealU0_le_primeOfIrred s₀ t₀ hv hle'
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine hreduce 1 (mX 1) (irred_X_st 1)
            (by simp [symPoly, zVar, symPerm]) (by simp [lnId, lineProj, zVar]) ?_
          rw [← line02_eq_primeOfIrred]
          ext f; change lineProj 1 3 (symPoly 1 f) = 0 ↔ lineProj 0 2 f = 0
          have hcomp : (lineProj 1 3).comp (symPoly 1) = lineProj 0 2 := by
            apply algHom_ext; intro j
            fin_cases j <;> simp [lineProj, symPoly, symPerm]
          exact Iff.of_eq (congr_arg (· = 0) (AlgHom.congr_fun hcomp f))
        · refine hreduce 2 (mX 0) (irred_X_st 0)
            (by simp [symPoly, zVar, symPerm]) (by simp [lnId, lineProj, zVar]) ?_
          rw [← line01_eq_primeOfIrred]
          ext f; change lineProj 2 3 (symPoly 2 f) = 0 ↔ lineProj 0 1 f = 0
          have hcomp : (lineProj 2 3).comp (symPoly 2) = lineProj 0 1 := by
            apply algHom_ext; intro j
            fin_cases j <;> simp [lineProj, symPoly, symPerm]
          exact Iff.of_eq (congr_arg (· = 0) (AlgHom.congr_fun hcomp f))
  constructor
  · intro hP
    by_cases hz0 : zVar 0 ∈ P
    · rcases subvarietyPrime_z0_mem hP.1 hz0 with hl1 | hl2
      · left
        exact ((hP.2.2 _ (isSubv_line IX_le_line13) hl1).resolve_left
          fun he => zVar_notMem_IX 0 (by change zVar 0 ∈ X0.ideal; rw [← he]; simp [lnId, lineProj, zVar])).symm
      · right; left
        exact ((hP.2.2 _ (isSubv_line IX_le_line23) hl2).resolve_left
          fun he => zVar_notMem_IX 0 (by change zVar 0 ∈ X0.ideal; rw [← he]; simp [lnId, lineProj, zVar])).symm
    · rcases subvarietyPrime_U0_dichotomy hP.1 hP.2.1 hz0 with h1 | ⟨s₀, t₀, rfl⟩
      · exact Or.inr (Or.inr h1)
      · exfalso
        have hlin : Irreducible (mX 0 - mC s₀ : ST) := by
          let ev : ST →+* ℂ[X] := eval₂Hom pC
            ![pX, 0]
          have h1 : IsUnit (mX 0 - mC s₀ : ST) → False := fun hu => (Polynomial.irreducible_X_sub_C s₀).not_isUnit (by
              simpa [ev] using hu.map ev)
          refine ⟨h1, fun u v huv => ?_⟩
          have hd : (mX 0 - mC s₀ : ST).totalDegree = 1 := by
            refine le_antisymm
              ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))) ?_
            have hm : single (0 : Fin 2) 1 ∈ (mX 0 - mC s₀ : ST).support := by
              rw [mSup, coeff_sub, coeff_X, coeff_C, if_neg (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))]; norm_num
            exact le_trans (by simp) (le_sup hm)
          have hunz : u ≠ 0 := fun h0 => by rw [huv, h0, zero_mul] at hd; simp at hd
          have hvnz : v ≠ 0 := fun h0 => by rw [huv, h0, mul_zero] at hd; simp at hd
          rw [huv, st_totalDegree_mul hunz hvnz] at hd
          rcases (show u.totalDegree = 0 ∨ v.totalDegree = 0 by omega) with hu0 | hv0
          · left
            have hc := totalDegree_eq_zero_iff_eq_C.mp hu0
            exact hc.symm ▸ (Ne.isUnit fun h0 => hunz (by rw [hc, h0, map_zero])).map mC
          · right
            have hc := totalDegree_eq_zero_iff_eq_C.mp hv0
            exact hc.symm ▸ (Ne.isUnit fun h0 => hvnz (by rw [hc, h0, map_zero])).map mC
        have hle : pIrred (mX 0 - mC s₀) ≤ pointIdealU0 s₀ t₀ := fun f hf d => by obtain ⟨q, hq⟩ := hf d; rw [hq, map_mul]; simp
        rcases hP.2.2 _ (isSubvarietyPrime_primeOfIrred hlin) hle with heq | heq
        · exact (IX_lt_primeOfIrred hlin).ne heq.symm
        · exact not_pointIdealU0_le_primeOfIrred s₀ t₀ hlin heq.symm.le
  · rintro (rfl | rfl | ⟨h, hh, rfl⟩)
    · exact hline 1 3 (Or.inl ⟨rfl, rfl⟩)
    · exact hline 2 3 (Or.inr ⟨rfl, rfl⟩)
    · refine ⟨isSubvarietyPrime_primeOfIrred hh, IX_lt_primeOfIrred hh, fun Q hQ hQP => ?_⟩
      by_cases hQIX : Q = IX
      · exact Or.inl hQIX
      · right
        have hz0 : zVar 0 ∉ Q := fun h0 => z0_notMem_primeOfIrred hh (hQP h0)
        rcases subvarietyPrime_U0_dichotomy hQ (lt_of_le_of_ne hQ.2.2.1 (Ne.symm hQIX)) hz0
          with ⟨h', hh', rfl⟩ | ⟨s₀, t₀, rfl⟩
        · exact (primeOfIrred_eq_iff hh' hh).mpr ((primeOfIrred_le_iff hh' hh).mp hQP)
        · exact absurd hQP (not_pointIdealU0_le_primeOfIrred s₀ t₀ hh)
lemma isIrredCurve_primeOfIrred {h : ST} (hh : Irreducible h) :
    X0.IsIrredCurveIdeal (pIrred h) := by
  refine ⟨isSubvarietyPrime_primeOfIrred hh, ?_, ?_⟩
  · obtain ⟨s₀, t₀, hst⟩ := exists_zero_of_irred_st hh
    have hle : pIrred h ≤ pointIdealU0 s₀ t₀ := fun f hf d => by
      obtain ⟨q, hq⟩ := hf d; rw [hq, map_mul, hst, zero_mul]
    exact ⟨pointIdealU0 s₀ t₀, isSubvarietyPrime_pointIdealU0 s₀ t₀, lt_of_le_of_ne hle fun he => not_pointIdealU0_le_primeOfIrred s₀ t₀ hh he.symm.le⟩
  · intro M₁ M₂ hM₁ hM₂ h1 h2
    by_cases hz0 : zVar 0 ∈ M₁
    · rcases subvarietyPrime_z0_mem hM₁ hz0 with hl1 | hl2
      · have hcurv := isCurve_line (a := 1) (b := 3) (Fin.ne_of_val_ne (by omega)) IX_le_line13
        have hlt1 : lnId 1 3 < M₁ := lt_of_le_of_ne hl1 fun he => ((isPrimeDivisor_iff (lnId 1 3)).mpr (Or.inl rfl)).2.2 _
            (isSubvarietyPrime_primeOfIrred hh) (he ▸ h1.le)
            |>.elim (IX_lt_primeOfIrred hh).ne' (he.symm ▸ h1.ne)
        exact hcurv.2.2 M₁ M₂ hM₁ hM₂ hlt1 h2
      · have hcurv := isCurve_line (a := 2) (b := 3) (Fin.ne_of_val_ne (by omega)) IX_le_line23
        have hlt2 : lnId 2 3 < M₁ := lt_of_le_of_ne hl2 fun he => ((isPrimeDivisor_iff (lnId 2 3)).mpr (Or.inr (Or.inl rfl))).2.2 _
            (isSubvarietyPrime_primeOfIrred hh) (he ▸ h1.le)
            |>.elim (IX_lt_primeOfIrred hh).ne' (he.symm ▸ h1.ne)
        exact hcurv.2.2 M₁ M₂ hM₁ hM₂ hlt2 h2
    · rcases subvarietyPrime_U0_dichotomy hM₁ (lt_trans (IX_lt_primeOfIrred hh) h1) hz0
        with ⟨h', hh', rfl⟩ | ⟨s₀, t₀, rfl⟩
      · exact h1.ne ((primeOfIrred_eq_iff hh hh').mpr ((primeOfIrred_le_iff hh hh').mp h1.le))
      · exact h2.ne (pointIdealU0_maximal hM₂ h2.le)
lemma isIrredCurve_iff (Q : Ideal P4) :
    X0.IsIrredCurveIdeal Q ↔ Q = lnId 1 3 ∨ Q = lnId 2 3 ∨ ∃ h : ST, Irreducible h ∧ Q = pIrred h := by
  constructor
  · intro hQ
    by_cases hz0 : zVar 0 ∈ Q
    · rcases subvarietyPrime_z0_mem hQ.1 hz0 with hl1 | hl2
      · left
        by_contra hne
        obtain ⟨M, hM, hQM⟩ := hQ.2.1
        exact (isCurve_line (Fin.ne_of_val_ne (by omega)) IX_le_line13).2.2 Q M hQ.1 hM
          (lt_of_le_of_ne hl1 (Ne.symm hne)) hQM
      · right; left
        by_contra hne
        obtain ⟨M, hM, hQM⟩ := hQ.2.1
        exact (isCurve_line (Fin.ne_of_val_ne (by omega)) IX_le_line23).2.2 Q M hQ.1 hM
          (lt_of_le_of_ne hl2 (Ne.symm hne)) hQM
    · have hgt : IX < Q := lt_of_le_of_ne hQ.1.2.2.1 fun he => by
        subst he
        obtain ⟨s₀, t₀, hst⟩ := exists_zero_of_irred_st (irred_X_st 0)
        have hlt1 : IX < pIrred (mX 0) := IX_lt_primeOfIrred (irred_X_st 0)
        have hlt2 : pIrred (mX 0) < pointIdealU0 s₀ t₀ := lt_of_le_of_ne (fun f hf d => by obtain ⟨q, hq⟩ := hf d; rw [hq, map_mul, hst, zero_mul])
            fun he2 => not_pointIdealU0_le_primeOfIrred s₀ t₀ (irred_X_st 0) he2.symm.le
        exact hQ.2.2 _ _ (isSubvarietyPrime_primeOfIrred (irred_X_st 0))
          (isSubvarietyPrime_pointIdealU0 s₀ t₀) hlt1 hlt2
      rcases subvarietyPrime_U0_dichotomy hQ.1 hgt hz0 with h1 | ⟨s₀, t₀, rfl⟩
      · exact Or.inr (Or.inr h1)
      · exfalso
        obtain ⟨M, hM, hlt⟩ := hQ.2.1
        exact hlt.ne (pointIdealU0_maximal hM hlt.le)
  · rintro (rfl | rfl | ⟨h, hh, rfl⟩)
    · exact isCurve_line (Fin.ne_of_val_ne (by omega)) IX_le_line13
    · exact isCurve_line (Fin.ne_of_val_ne (by omega)) IX_le_line23
    · exact isIrredCurve_primeOfIrred hh

/-! ### Section 3D: Codimension-1 DVRs, Q-factoriality, and Cartier divisor decomposition -/

lemma exists_not_pow_dvd_st {h a : ST} (hh : Irreducible h) (ha : a ≠ 0) :
    ∃ n : ℕ, ¬ h ^ (n + 1) ∣ a := by
  refine ⟨a.totalDegree, fun ⟨q, hq⟩ => ?_⟩
  have hqn : q ≠ 0 := fun h0 => ha (by rw [hq, h0, mul_zero])
  have hpos : 0 < h.totalDegree := Nat.pos_of_ne_zero fun h0 => hh.not_isUnit (by
      rw [totalDegree_eq_zero_iff_eq_C.mp h0]
      exact (Ne.isUnit fun hc => hh.ne_zero (by
        rw [totalDegree_eq_zero_iff_eq_C.mp h0, hc, map_zero])).map mC)
  have hpd : ∀ n : ℕ, (h ^ n).totalDegree = n * h.totalDegree := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, st_totalDegree_mul (pow_ne_zero n hh.ne_zero) hh.ne_zero, ih]; ring
  have hd := (congr_arg totalDegree hq).trans
    (st_totalDegree_mul (pow_ne_zero _ hh.ne_zero) hqn)
  rw [hpd] at hd; nlinarith
def stOrd (h a : ST) : ℕ := by
  classical
  exact if h1 : Irreducible h ∧ a ≠ 0 then Nat.find (exists_not_pow_dvd_st h1.1 h1.2) else 0
lemma pow_stOrd_factor {h a : ST} (hh : Irreducible h) (ha : a ≠ 0) :
    ∃ q : ST, a = h ^ stOrd h a * q ∧ ¬ h ∣ q := by
  classical
  have heq : stOrd h a = Nat.find (exists_not_pow_dvd_st hh ha) := dif_pos ⟨hh, ha⟩
  have hnd : ¬ h ^ (stOrd h a + 1) ∣ a := heq ▸ Nat.find_spec (exists_not_pow_dvd_st hh ha)
  have hdvd : h ^ stOrd h a ∣ a := by
    rcases Nat.eq_zero_or_pos (stOrd h a) with h0 | hpos
    · simp [h0]
    · exact Classical.not_not.mp (Nat.find_min (exists_not_pow_dvd_st hh ha)
        (by omega : stOrd h a - 1 < _) |> fun hn => by rwa [Nat.sub_add_cancel hpos] at hn)
  obtain ⟨q, hq⟩ := hdvd
  exact ⟨q, hq, fun ⟨r, hr⟩ => hnd ⟨r, hq.trans (by rw [hr, pow_succ, mul_assoc])⟩⟩
lemma stOrd_eq_of_factor {h a q : ST} (hh : Irreducible h) {k : ℕ}
    (ha : a = h ^ k * q) (hq : ¬ h ∣ q) : stOrd h a = k := by
  have hanz : a ≠ 0 := by
    rw [ha]; exact mul_ne_zero (pow_ne_zero k hh.ne_zero) fun h0 => hq (h0 ▸ dvd_zero h)
  obtain ⟨q', hq', hnd'⟩ := pow_stOrd_factor hh hanz
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_lt hlt
    have heq : h ^ stOrd h a * q' = h ^ stOrd h a * (h ^ (m + 1) * q) := by
      have hk' : k = stOrd h a + (m + 1) := by omega
      exact hq'.symm.trans (ha.trans (by rw [hk', pow_add, mul_assoc]))
    have hqq := mul_left_cancel₀ (pow_ne_zero _ hh.ne_zero) heq
    exact hnd' ⟨h ^ m * q, by rw [hqq, pow_succ']; ring⟩
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_lt hgt
    have heq : h ^ k * q = h ^ k * (h ^ (m + 1) * q') := by
      rw [← ha, hq', show stOrd h a = k + (m + 1) by omega, pow_add, mul_assoc]
    have hqq := mul_left_cancel₀ (pow_ne_zero _ hh.ne_zero) heq
    exact hq ⟨h ^ m * q', by rw [hqq, pow_succ']; ring⟩
lemma stOrd_mul {h a b : ST} (hh : Irreducible h) (ha : a ≠ 0) (hb : b ≠ 0) :
    stOrd h (a * b) = stOrd h a + stOrd h b := by
  obtain ⟨qa, hqa, hna⟩ := pow_stOrd_factor hh ha
  obtain ⟨qb, hqb, hnb⟩ := pow_stOrd_factor hh hb
  refine stOrd_eq_of_factor hh (q := qa * qb) ((congr_arg₂ (· * ·) hqa hqb).trans (by rw [pow_add]; ring)) fun hd => ?_
  exact (hh.prime.dvd_or_dvd hd).elim hna hnb
lemma stOrd_eq_zero_of_not_dvd {h a : ST} (hh : Irreducible h) (hnd : ¬ h ∣ a) :
    stOrd h a = 0 :=
  stOrd_eq_of_factor hh (q := a) (by simp) hnd
lemma stOrd_tauST {h a : ST} (hh : Irreducible h) (ha : a ≠ 0) :
    stOrd (tauST h) (tauST a) = stOrd h a := by
  obtain ⟨q, hq, hnq⟩ := pow_stOrd_factor hh ha
  have hth : Irreducible (tauST h) := (MulEquiv.irreducible_iff tauST.toRingEquiv.toMulEquiv).mpr hh
  refine stOrd_eq_of_factor hth (q := tauST q) (by conv_lhs => rw [hq]; rw [map_mul, map_pow]) fun ⟨r, hr⟩ => hnq ?_
  exact ⟨tauST r, by simpa [tauST_invol] using congr_arg tauST hr⟩
lemma tauST_eq_self_or_neg_of_associated {h : ST} (hh : Irreducible h)
    (hass : Associated h (tauST h)) : tauST h = h ∨ tauST h = -h := by
  obtain ⟨u, hu⟩ := hass
  have hdeg : ((u : ST)).totalDegree = 0 := by
    have h1 := congr_arg totalDegree hu
    rw [st_totalDegree_mul hh.ne_zero u.ne_zero] at h1
    have h2 : (tauST h).totalDegree = h.totalDegree := by
      have hle : ∀ p : ST, (tauST p).totalDegree ≤ p.totalDegree := fun p => sup_le fun e he => le_totalDegree (tauST_mem_support he)
      exact le_antisymm (hle h) (by simpa [tauST_invol] using hle (tauST h))
    omega
  set c := u.1.coeff 0
  have hc : (u : ST) = mC c := totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hth : tauST h = mC c * h := by rw [← hu, hc, mul_comm]
  have hsq : c ^ 2 = 1 := by
    have h2 := congr_arg tauST hth
    rw [tauST_invol, map_mul, show tauST (mC c) = mC c from
      tauST.commutes c, hth, ← mul_assoc, ← map_mul, ← sq] at h2
    have h3 : (mC (c ^ 2) - 1) * h = 0 := by linear_combination h2.symm
    have h4 := (mul_eq_zero.mp h3).resolve_right hh.ne_zero
    exact MvPolynomial.C_injective (Fin 2) ℂ (by simpa using sub_eq_zero.mp h4)
  rcases sq_eq_one_iff.mp hsq with hc1 | hc1 <;> [left; right] <;> simp [hth, hc1]
lemma exists_unifR0 {h : ST} (hh : Irreducible h) :
    ∃ π₀ : R0, π₀.1 ≠ 0 ∧ h ∣ π₀.1 ∧ ∀ a : R0, a.1 ≠ 0 → ∃ u v : R0, ¬ h ∣ u.1 ∧ ¬ h ∣ v.1 ∧ a * v = π₀ ^ stOrd h a.1 * u := by
  by_cases hass : Associated h (tauST h)
  · rcases tauST_eq_self_or_neg_of_associated hh hass with hpos | hneg
    · refine ⟨⟨h, (mem_R0_iff h).mpr hpos⟩, hh.ne_zero, dvd_rfl, fun a ha => ?_⟩
      obtain ⟨q, hq, hnq⟩ := pow_stOrd_factor hh ha
      have hqR : q ∈ R0 := (mem_R0_iff q).mpr <| mul_left_cancel₀ (pow_ne_zero _ hh.ne_zero) (by
        have h1 := congr_arg tauST hq
        rw [(mem_R0_iff a.1).mp a.2, map_mul, map_pow, hpos] at h1
        exact h1.symm.trans hq)
      exact ⟨⟨q, hqR⟩, 1, hnq, hh.not_isUnit ∘ isUnit_iff_dvd_one.mpr, sExt (show a.1 * 1 = h ^ stOrd h a.1 * q by rw [mul_one]; exact hq)⟩
    · have hex : ∃ e : ST, tauST e = -e ∧ ¬ h ∣ e := by
        by_cases h0 : h ∣ mX 0
        · refine ⟨mX 1, by simp [tauST], fun h1 => ?_⟩
          have ha0 : Associated h (mX 0) := hh.associated_of_dvd (irred_X_st 0) h0
          have ha1 : Associated h (mX 1) := hh.associated_of_dvd (irred_X_st 1) h1
          obtain ⟨u, hu⟩ := ha0.symm.trans ha1
          have := congr_arg (eval ![0, 1]) hu
          simp only [map_mul, eval_X, cons_val_zero, cons_val_one, zero_mul] at this
          exact one_ne_zero this.symm
        · exact ⟨mX 0, by simp [tauST], h0⟩
      obtain ⟨e, hte, hne⟩ := hex
      have henz : e ≠ 0 := fun h0 => hne (h0 ▸ dvd_zero h)
      have hpR : e * h ∈ R0 := (mem_R0_iff _).mpr (by rw [map_mul, hte, hneg, neg_mul_neg])
      have he2R : e ^ 2 ∈ R0 := (mem_R0_iff _).mpr (by rw [map_pow, hte, neg_sq])
      refine ⟨⟨e * h, hpR⟩, mul_ne_zero henz hh.ne_zero, dvd_mul_left h e, fun a ha => ?_⟩
      obtain ⟨q, hq, hnq⟩ := pow_stOrd_factor hh ha
      set k := stOrd h a.1
      have htq : tauST q = (-1 : ST) ^ k * q := mul_left_cancel₀ (pow_ne_zero k hh.ne_zero) (by
        have h1 := congr_arg tauST hq
        rw [(mem_R0_iff a.1).mp a.2, map_mul, map_pow, hneg, neg_eq_neg_one_mul, mul_pow] at h1
        have h2 : (-1 : ST) ^ k * h ^ k * tauST q = h ^ k * q := h1.symm.trans hq
        calc h ^ k * tauST q = ((-1 : ST) * (-1)) ^ k * h ^ k * tauST q := by norm_num
          _ = (-1 : ST) ^ k * ((-1 : ST) ^ k * h ^ k * tauST q) := by rw [mul_pow]; ring
          _ = h ^ k * ((-1 : ST) ^ k * q) := by rw [h2]; ring)
      have huR : e ^ k * q ∈ R0 := (mem_R0_iff _).mpr (by
        rw [map_mul, map_pow, hte, htq, neg_eq_neg_one_mul, mul_pow]
        calc ((-1 : ST) ^ k * e ^ k) * ((-1 : ST) ^ k * q)
            = ((-1 : ST) * (-1)) ^ k * (e ^ k * q) := by rw [mul_pow]; ring
          _ = e ^ k * q := by norm_num)
      have hvR : (e ^ 2) ^ k ∈ R0 := R0.pow_mem he2R k
      have hnu : ¬ h ∣ e ^ k * q := fun hd => (hh.prime.dvd_or_dvd hd).elim (fun hde => hne (hh.prime.dvd_of_dvd_pow hde)) hnq
      have hnv : ¬ h ∣ (e ^ 2) ^ k := fun hd => hne (hh.prime.dvd_of_dvd_pow (hh.prime.dvd_of_dvd_pow hd))
      refine ⟨⟨e ^ k * q, huR⟩, ⟨(e ^ 2) ^ k, hvR⟩, hnu, hnv, sExt ?_⟩
      change a.1 * (e ^ 2) ^ k = (e * h) ^ k * (e ^ k * q)
      rw [hq, mul_pow, ← pow_mul]; ring
  · have hth : Irreducible (tauST h) := (MulEquiv.irreducible_iff tauST.toRingEquiv.toMulEquiv).mpr hh
    refine ⟨⟨h * tauST h, mul_tauST_mem_R0 h⟩, mul_ne_zero hh.ne_zero hth.ne_zero, dvd_mul_right h _, fun a ha => ?_⟩
    obtain ⟨q, hq, hnq⟩ := pow_stOrd_factor hh ha
    set k := stOrd h a.1
    have htk : stOrd (tauST h) a.1 = k := by
      have := stOrd_tauST hh ha; rwa [(mem_R0_iff a.1).mp a.2] at this
    have htq : stOrd (tauST h) q = k := by
      have hqnz : q ≠ 0 := fun h0 => hnq (h0 ▸ dvd_zero h)
      have hm := stOrd_mul hth (pow_ne_zero k hh.ne_zero) hqnz
      rw [← hq, htk, stOrd_eq_zero_of_not_dvd hth (fun hd => hass (hth.associated_of_dvd hh (hth.prime.dvd_of_dvd_pow hd)).symm), zero_add] at hm
      exact hm.symm
    have hqnz : q ≠ 0 := fun h0 => hnq (h0 ▸ dvd_zero h)
    obtain ⟨r, hr, _⟩ := pow_stOrd_factor hth hqnz
    rw [htq] at hr
    have hfact : a.1 = (h * tauST h) ^ k * r := by rw [hq, hr, mul_pow]; ring
    have hrR : r ∈ R0 := (mem_R0_iff r).mpr <| mul_left_cancel₀
      (pow_ne_zero k (mul_ne_zero hh.ne_zero hth.ne_zero)) (by
        have h1 := congr_arg tauST hfact
        rw [(mem_R0_iff a.1).mp a.2, hfact, map_mul, map_pow, map_mul, tauST_invol, mul_comm (tauST h) h] at h1
        exact h1.symm)
    have hnr : ¬ h ∣ r := fun hd => hnq (hr ▸ dvd_mul_of_dvd_right hd _)
    exact ⟨⟨r, hrR⟩, 1, hnr, hh.not_isUnit ∘ isUnit_iff_dvd_one.mpr, sExt (by change a.1 * 1 = (h * tauST h) ^ k * r; rw [mul_one, hfact])⟩
lemma isRegularAtDiv_primeOfIrred_iff {h : ST} (_ : Irreducible h) (Y : X0.PrimeDivisor)
    (hY : Y.1 = pIrred h) (r : X0.AmbientFrac) :
    X0.IsRegularAtDiv Y r ↔ ∃ a b : R0, ¬ h ∣ b.1 ∧ r * toFracR0 b = toFracR0 a := by
  constructor
  · rintro ⟨d, f, g, hfh, hgh, hgY, hrfg⟩
    have hnd : ¬ h ∣ hom0 g := fun hd => hgY (hY ▸ fun k => by
      by_cases hk : k = d
      · subst hk; rwa [(hc_self hgh)]
      · rw [homComp_ne hgh (Ne.symm hk), map_zero]; exact dvd_zero h)
    refine ⟨⟨hom0 f, hom0_mem_R0 f⟩, ⟨hom0 g, hom0_mem_R0 g⟩, hnd, ?_⟩
    rw [toFracR0_hom0 hfh, toFracR0_hom0 hgh, ← mul_assoc, hrfg]
  · rintro ⟨a, b, hnb, hrab⟩
    obtain ⟨da, hda⟩ := exists_liftR0Hom_deg a.1
    obtain ⟨db, hdb⟩ := exists_liftR0Hom_deg b.1
    let d := max da db
    have hsa := liftR0_sp a.2 (d := d) fun e he => (hda e he).trans (le_max_left _ _)
    have hsb := liftR0_sp b.2 (d := d) fun e he => (hdb e he).trans (le_max_right _ _)
    have ha' : toFracR0 a = X0.toFrac (liftR0 a.1 d) * (X0.toFrac (zVar 0) ^ d)⁻¹ := by
      exact (congr_arg toFracR0 (sExt hsa.2.symm)).trans (toFracR0_hom0 hsa.1)
    have hb' : toFracR0 b = X0.toFrac (liftR0 b.1 d) * (X0.toFrac (zVar 0) ^ d)⁻¹ := by
      exact (congr_arg toFracR0 (sExt hsb.2.symm)).trans (toFracR0_hom0 hsb.1)
    refine ⟨d, liftR0 a.1 d, liftR0 b.1 d, hsa.1, hsb.1, fun hg => hnb ?_, ?_⟩
    · rw [hY] at hg; have := hg d; rwa [(hc_self hsb.1), hsb.2] at this
    · apply mul_right_cancel₀ (inv_ne_zero (pow_ne_zero d toFrac_z0_ne_zero))
      rw [mul_assoc, ← hb', hrab, ha']
lemma isMaxAtDiv_primeOfIrred_iff {h : ST} (_ : Irreducible h) (Y : X0.PrimeDivisor)
    (hY : Y.1 = pIrred h) (r : X0.AmbientFrac) :
    X0.IsMaxAtDiv Y r ↔ ∃ a b : R0, h ∣ a.1 ∧ ¬ h ∣ b.1 ∧ r * toFracR0 b = toFracR0 a := by
  constructor
  · rintro ⟨d, f, g, hfh, hgh, hfY, hgY, hrfg⟩
    have hd : h ∣ hom0 f := by
      rw [hY] at hfY; have := hfY d; rwa [(hc_self hfh)] at this
    have hnd : ¬ h ∣ hom0 g := fun hdg => hgY (hY ▸ fun k => by
      by_cases hk : k = d
      · subst hk; rwa [(hc_self hgh)]
      · rw [homComp_ne hgh (Ne.symm hk), map_zero]; exact dvd_zero h)
    refine ⟨⟨hom0 f, hom0_mem_R0 f⟩, ⟨hom0 g, hom0_mem_R0 g⟩, hd, hnd, ?_⟩
    rw [toFracR0_hom0 hfh, toFracR0_hom0 hgh, ← mul_assoc, hrfg]
  · rintro ⟨a, b, ha, hnb, hrab⟩
    obtain ⟨da, hda⟩ := exists_liftR0Hom_deg a.1
    obtain ⟨db, hdb⟩ := exists_liftR0Hom_deg b.1
    let d := max da db
    have hsa := liftR0_sp a.2 (d := d) fun e he => (hda e he).trans (le_max_left _ _)
    have hsb := liftR0_sp b.2 (d := d) fun e he => (hdb e he).trans (le_max_right _ _)
    have ha' : toFracR0 a = X0.toFrac (liftR0 a.1 d) * (X0.toFrac (zVar 0) ^ d)⁻¹ := by
      exact (congr_arg toFracR0 (sExt hsa.2.symm)).trans (toFracR0_hom0 hsa.1)
    have hb' : toFracR0 b = X0.toFrac (liftR0 b.1 d) * (X0.toFrac (zVar 0) ^ d)⁻¹ := by
      exact (congr_arg toFracR0 (sExt hsb.2.symm)).trans (toFracR0_hom0 hsb.1)
    refine ⟨d, liftR0 a.1 d, liftR0 b.1 d, hsa.1, hsb.1, ?_, fun hg => hnb ?_, ?_⟩
    · rw [hY]; intro k
      by_cases hk : k = d
      · subst hk; rwa [(hc_self hsa.1), hsa.2]
      · rw [homComp_ne hsa.1 (Ne.symm hk), map_zero]; exact dvd_zero h
    · rw [hY] at hg; have := hg d; rwa [(hc_self hsb.1), hsb.2] at this
    · apply mul_right_cancel₀ (inv_ne_zero (pow_ne_zero d toFrac_z0_ne_zero))
      rw [mul_assoc, ← hb', hrab, ha']
lemma hasDivOrder_primeOfIrred {h : ST} (hh : Irreducible h) (Y : X0.PrimeDivisor)
    (hY : Y.1 = pIrred h) {a b : R0} (ha : a.1 ≠ 0) (hb : b.1 ≠ 0)
    {r : X0.AmbientFrac} (hr : r * toFracR0 b = toFracR0 a) :
    X0.HasDivOrder Y r ((stOrd h a.1 : ℤ) - (stOrd h b.1 : ℤ)) := by
  obtain ⟨π₀, hπnz, hπdvd, hfact⟩ := exists_unifR0 hh
  have hfnz : ∀ x : R0, x.1 ≠ 0 → toFracR0 x ≠ 0 := fun x hx h0 => hx (congr_arg sVal (toFracR0_injective (h0.trans (map_zero _).symm)))
  have hπfnz : toFracR0 π₀ ≠ 0 := hfnz π₀ hπnz
  have hπmax : X0.IsMaxAtDiv Y (toFracR0 π₀) := (isMaxAtDiv_primeOfIrred_iff hh Y hY _).mpr
      ⟨π₀, 1, hπdvd, hh.not_isUnit ∘ isUnit_iff_dvd_one.mpr, by simp⟩
  have hgen : ∀ x : X0.AmbientFrac, X0.IsMaxAtDiv Y x → ∃ y : X0.AmbientFrac, X0.IsRegularAtDiv Y y ∧ x = toFracR0 π₀ * y := by
    intro x hx
    obtain ⟨c, d, hcd, hnd, hxcd⟩ := (isMaxAtDiv_primeOfIrred_iff hh Y hY x).mp hx
    have hdnz : d.1 ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero h)
    by_cases hcnz : c.1 = 0
    · have hc0 : c = 0 := sExt hcnz
      rw [hc0, map_zero] at hxcd
      have hx0 := (mul_eq_zero.mp hxcd).resolve_right (hfnz d hdnz)
      exact ⟨0, (isRegularAtDiv_primeOfIrred_iff hh Y hY 0).mpr
        ⟨0, 1, hh.not_isUnit ∘ isUnit_iff_dvd_one.mpr, by simp⟩, by simp [hx0]⟩
    · obtain ⟨uc, vc, _, hnvc, hfc⟩ := hfact c hcnz
      have hpos : 0 < stOrd h c.1 := Nat.pos_of_ne_zero fun h0 => by
        obtain ⟨q, hq, hnq⟩ := pow_stOrd_factor hh hcnz
        rw [h0, pow_zero, one_mul] at hq; exact hnq (hq ▸ hcd)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hk, pow_succ'] at hfc
      have hndv : ¬ h ∣ (d * vc).1 := fun hd => (hh.prime.dvd_or_dvd hd).elim hnd hnvc
      have hdvfnz : toFracR0 (d * vc) ≠ 0 := hfnz _ fun h0 => hndv (h0 ▸ dvd_zero h)
      refine ⟨toFracR0 (π₀ ^ k * uc) * (toFracR0 (d * vc))⁻¹, (isRegularAtDiv_primeOfIrred_iff hh Y hY _).mpr ⟨π₀ ^ k * uc, d * vc, hndv, inv_mul_cancel_right₀ hdvfnz _⟩, ?_⟩
      apply mul_right_cancel₀ hdvfnz
      rw [mul_assoc, inv_mul_cancel_right₀ hdvfnz, ← map_mul, ← mul_assoc, ← hfc, map_mul (f := toFracR0) d vc, ← mul_assoc, hxcd, ← map_mul]
  obtain ⟨ua, va, hnua, hnva, hfa⟩ := hfact a ha
  obtain ⟨ub, vb, hnub, hnvb, hfb⟩ := hfact b hb
  have hnun : ¬ h ∣ (ua * vb).1 := fun hd => (hh.prime.dvd_or_dvd hd).elim hnua hnvb
  have hnud : ¬ h ∣ (va * ub).1 := fun hd => (hh.prime.dvd_or_dvd hd).elim hnva hnub
  have hnumnz : toFracR0 (ua * vb) ≠ 0 := hfnz _ fun h0 => hnun (h0 ▸ dvd_zero h)
  have hdennz : toFracR0 (va * ub) ≠ 0 := hfnz _ fun h0 => hnud (h0 ▸ dvd_zero h)
  refine ⟨toFracR0 π₀, toFracR0 (ua * vb) * (toFracR0 (va * ub))⁻¹, hπfnz, mul_ne_zero hnumnz (inv_ne_zero hdennz), hπmax, hgen, (isRegularAtDiv_primeOfIrred_iff hh Y hY _).mpr
      ⟨ua * vb, va * ub, hnud, inv_mul_cancel_right₀ hdennz _⟩,
    (isRegularAtDiv_primeOfIrred_iff hh Y hY _).mpr ⟨va * ub, ua * vb, hnun, by
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel₀ hnumnz, mul_one]⟩, ?_⟩
  have heqa : toFracR0 a * toFracR0 va = toFracR0 π₀ ^ stOrd h a.1 * toFracR0 ua := by
    simpa only [map_mul, map_pow] using congr_arg toFracR0 hfa
  have heqb : toFracR0 b * toFracR0 vb = toFracR0 π₀ ^ stOrd h b.1 * toFracR0 ub := by
    simpa only [map_mul, map_pow] using congr_arg toFracR0 hfb
  have hbfnz : toFracR0 b ≠ 0 := hfnz b hb
  have hpb : toFracR0 π₀ ^ stOrd h b.1 ≠ 0 := pow_ne_zero _ hπfnz
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hbfnz hdennz) hpb)
  rw [zpow_sub₀ hπfnz, zpow_natCast, zpow_natCast]
  calc r * (toFracR0 b * toFracR0 (va * ub) * toFracR0 π₀ ^ stOrd h b.1)
      = ((r * toFracR0 b) * toFracR0 va) * (toFracR0 π₀ ^ stOrd h b.1 * toFracR0 ub) := by
          rw [map_mul]; ring
    _ = (toFracR0 π₀ ^ stOrd h a.1 * toFracR0 ua) * (toFracR0 b * toFracR0 vb) := by
          rw [hr, heqa, ← heqb]
    _ = (toFracR0 π₀ ^ stOrd h a.1 * (toFracR0 π₀ ^ stOrd h b.1)⁻¹ * toFracR0 π₀ ^ stOrd h b.1) * (toFracR0 (ua * vb) * (toFracR0 (va * ub))⁻¹ * toFracR0 (va * ub)) * toFracR0 b := by
          rw [inv_mul_cancel_right₀ hpb, inv_mul_cancel_right₀ hdennz, map_mul]; ring
    _ = _ := by ring
lemma toFracX_mul (f g : P4) : X0.toFrac (f * g) = X0.toFrac f * X0.toFrac g := by
  simp only [ProjectiveVariety.toFrac, map_mul]
lemma toFracX_sub (f g : P4) : X0.toFrac (f - g) = X0.toFrac f - X0.toFrac g := by
  simp only [ProjectiveVariety.toFrac, map_sub]
lemma toFracX_eq_zero_iff (f : P4) : X0.toFrac f = 0 ↔ f ∈ IX := ⟨fun h => eq_zero_iff_mem.mp
    (frInj X0.CoordRing X0.AmbientFrac (h.trans (map_zero _).symm)),
   fun h => by simp only [ProjectiveVariety.toFrac,
     show Ideal.Quotient.mk X0.ideal f = 0 from eq_zero_iff_mem.mpr h, map_zero]⟩
lemma mem_IX_of_toFrac_eq {f g : P4} (h : X0.toFrac f = X0.toFrac g) : f - g ∈ IX := (toFracX_eq_zero_iff _).mp (by rw [toFracX_sub, h, sub_self])
lemma isHomog_irrelevantIdeal (n : ℕ) : IsHomogIdeal (irrelevantIdeal n) := fun f hf => span_induction
    (fun _ ⟨i, hi⟩ d => by
      subst hi; by_cases hd : 1 = d
      · subst hd; rw [hc_self (ihX ℂ i)]
        exact subset_span ⟨i, rfl⟩
      · rw [homComp_ne (ihX ℂ i) hd]; exact Ideal.zero_mem _)
    (fun _ => by simp)
    (fun a b _ _ ha hb d => by rw [map_add]; exact Ideal.add_mem _ (ha d) (hb d))
    (fun r a _ ha d => by
      change hCp d (r * a) ∈ _
      have hs : r * a = ∑ p ∈ range (r.totalDegree + 1), ∑ q ∈ range (a.totalDegree + 1), hCp p r * hCp q a := by
        conv_lhs => rw [← shCp r, ← shCp a, sum_mul]
        exact sum_congr rfl fun _ _ => mul_sum _ _ _
      rw [hs, map_sum]; refine Ideal.sum_mem _ fun p _ => ?_
      rw [map_sum]; refine Ideal.sum_mem _ fun q _ => ?_
      have hpq := (hCpH p r).mul
        (hCpH q a)
      by_cases h : p + q = d
      · rw [← h, hc_self hpq]; exact mul_mem_left _ _ (ha q)
      · rw [homComp_ne hpq h]; exact Ideal.zero_mem _) hf
lemma not_mem_projZeroLocus_irrelevant {n : ℕ} (p : ProjPoint n) :
    p ∉ projZeroLocus (irrelevantIdeal n) := fun h =>
  p.rep_nonzero (funext fun i => by
    simpa using h 1 (mX i) (subset_span ⟨i, rfl⟩)
      (ihX ℂ i) p.rep p.rep_nonzero p.mk_rep)
lemma isZariskiOpen_univ : X0.IsZariskiOpen Set.univ := ⟨irrelevantIdeal 4, isHomog_irrelevantIdeal 4, Set.ext fun q => by
    simp only [Set.mem_compl_iff, Set.mem_univ, not_true_eq_false, false_iff, Set.mem_ofPred]
    exact not_mem_projZeroLocus_irrelevant q.1⟩
lemma hasDivOrder_unique {Y : X0.PrimeDivisor} {r : X0.AmbientFrac} {m₁ m₂ : ℤ}
    (h1 : X0.HasDivOrder Y r m₁) (h2 : X0.HasDivOrder Y r m₂) : m₁ = m₂ := by
  have hreg_mul : ∀ {x y}, X0.IsRegularAtDiv Y x → X0.IsRegularAtDiv Y y → X0.IsRegularAtDiv Y (x * y) := by
    rintro x y ⟨d₁, f₁, g₁, hf₁, hg₁, hng₁, hx⟩ ⟨d₂, f₂, g₂, hf₂, hg₂, hng₂, hy⟩
    refine ⟨d₁ + d₂, f₁ * f₂, g₁ * g₂, hf₁.mul hf₂, hg₁.mul hg₂, fun h => (Y.2.1.2.1.mem_or_mem h).elim hng₁ hng₂, ?_⟩
    rw [toFracX_mul, toFracX_mul]
    calc x * y * (X0.toFrac g₁ * X0.toFrac g₂) = (x * X0.toFrac g₁) * (y * X0.toFrac g₂) := by ring
      _ = X0.toFrac f₁ * X0.toFrac f₂ := by rw [hx, hy]
  have hmax_mul_reg : ∀ {x y}, X0.IsMaxAtDiv Y x → X0.IsRegularAtDiv Y y → X0.IsMaxAtDiv Y (x * y) := by
    rintro x y ⟨d₁, f₁, g₁, hf₁, hg₁, hm₁, hng₁, hx⟩ ⟨d₂, f₂, g₂, hf₂, hg₂, hng₂, hy⟩
    refine ⟨d₁ + d₂, f₁ * f₂, g₁ * g₂, hf₁.mul hf₂, hg₁.mul hg₂, Y.1.mul_mem_right _ hm₁, fun h => (Y.2.1.2.1.mem_or_mem h).elim hng₁ hng₂, ?_⟩
    rw [toFracX_mul, toFracX_mul]
    calc x * y * (X0.toFrac g₁ * X0.toFrac g₂) = (x * X0.toFrac g₁) * (y * X0.toFrac g₂) := by ring
      _ = X0.toFrac f₁ * X0.toFrac f₂ := by rw [hx, hy]
  have hone_not_max : ¬ X0.IsMaxAtDiv Y 1 := by
    rintro ⟨d, f, g, _, _, hfY, hgY, hfg⟩
    rw [one_mul] at hfg
    have hdiff : g - f ∈ IX := mem_IX_of_toFrac_eq hfg
    exact hgY (by simpa using Y.1.add_mem (Y.2.1.2.2.1 hdiff) hfY)
  have hreg_pow : ∀ {x} (k : ℕ), X0.IsRegularAtDiv Y x → X0.IsRegularAtDiv Y (x ^ k) := by
    intro x k hx
    induction k with
    | zero => exact ⟨0, 1, 1, ih1 _ _, ih1 _ _, Y.2.1.2.1.one_notMem, by simp⟩
    | succ k ih => rw [pow_succ]; exact hreg_mul ih hx
  obtain ⟨π₁, u₁, hπ₁, hu₁, hmπ₁, hgen₁, hru₁, hriu₁, hr₁⟩ := h1
  obtain ⟨π₂, u₂, hπ₂, hu₂, hmπ₂, hgen₂, hru₂, hriu₂, hr₂⟩ := h2
  obtain ⟨b₁, hrb₁, hb₁⟩ := hgen₁ π₂ hmπ₂
  obtain ⟨b₂, hrb₂, hb₂⟩ := hgen₂ π₁ hmπ₁
  have hb₁₂ : b₂ * b₁ = 1 := mul_left_cancel₀ hπ₁ (by
    calc π₁ * (b₂ * b₁) = π₂ * b₂ := by rw [hb₁]; ring
      _ = π₁ * 1 := by rw [← hb₂, mul_one])
  have hπ₁reg : X0.IsRegularAtDiv Y π₁ := by
    obtain ⟨d, f, g, hf, hg, _, hng, heq⟩ := hmπ₁; exact ⟨d, f, g, hf, hg, hng, heq⟩
  have hfalse : ∀ (k : ℕ) {w : X0.AmbientFrac}, 0 < k → X0.IsRegularAtDiv Y w → π₁ ^ k * w = 1 → False := by
    intro k w hk hw heq
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ', mul_assoc] at heq
    exact hone_not_max (heq ▸ hmax_mul_reg hmπ₁ (hreg_mul (hreg_pow j hπ₁reg) hw))
  have heq : u₁ * π₁ ^ m₁ = (u₂ * b₁ ^ m₂) * π₁ ^ m₂ := by
    rw [← hr₁, hr₂, hb₁, mul_zpow]; ring
  have hrb₁_zpow : ∀ m : ℤ, X0.IsRegularAtDiv Y (b₁ ^ m) := by
    intro m; cases m with
    | ofNat k => simpa using hreg_pow k hrb₁
    | negSucc k =>
      have hbinv : b₁⁻¹ = b₂ := inv_eq_of_mul_eq_one_left hb₁₂
      rw [zpow_negSucc, ← inv_pow, hbinv]; exact hreg_pow (k + 1) hrb₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, hk⟩ := Int.lt.dest hlt
    have hk' : m₂ - m₁ = ((k + 1 : ℕ) : ℤ) := by omega
    have h1' : π₁ ^ (k + 1) * (u₂ * b₁ ^ m₂ * u₁⁻¹) = 1 := by
      have : π₁ ^ (m₂ - m₁) * (u₂ * b₁ ^ m₂ * u₁⁻¹) = 1 := by
        rw [zpow_sub₀ hπ₁]; field_simp [hπ₁, hu₁]; linear_combination heq.symm
      rwa [hk', zpow_natCast] at this
    exact hfalse (k + 1) (Nat.succ_pos k)
      (hreg_mul (hreg_mul hru₂ (hrb₁_zpow m₂)) hriu₁) h1'
  · obtain ⟨k, hk⟩ := Int.lt.dest hgt
    have hk' : m₁ - m₂ = ((k + 1 : ℕ) : ℤ) := by omega
    have h1' : π₁ ^ (k + 1) * (u₁ * (u₂⁻¹ * b₁ ^ (-m₂))) = 1 := by
      have hb1nz : b₁ ≠ 0 := right_ne_zero_of_mul (hb₁₂ ▸ one_ne_zero)
      have : π₁ ^ (m₁ - m₂) * (u₁ * (u₂⁻¹ * (b₁ ^ m₂)⁻¹)) = 1 := by
        rw [zpow_sub₀ hπ₁]; field_simp [hπ₁, hu₂, zpow_ne_zero m₂ hb1nz]; linear_combination heq
      rwa [hk', zpow_natCast, ← zpow_neg] at this
    exact hfalse (k + 1) (Nat.succ_pos k)
      (hreg_mul hru₁ (hreg_mul hriu₂ (hrb₁_zpow (-m₂)))) h1'
lemma symFrac_hasDivOrder (i : Fin 4) {Y Y' : X0.PrimeDivisor}
    (hYY : ∀ f : P4, symPoly i f ∈ Y.1 ↔ f ∈ Y'.1) {r : X0.AmbientFrac} {m : ℤ} :
    X0.HasDivOrder Y' (symFrac i r) m ↔ X0.HasDivOrder Y r m := by
  have hreg : ∀ (A B : X0.PrimeDivisor), (∀ f, symPoly i f ∈ A.1 ↔ f ∈ B.1) → ∀ x, X0.IsRegularAtDiv A x → X0.IsRegularAtDiv B (symFrac i x) := by
    rintro A B hAB x ⟨d, f, g, hf, hg, hng, hx⟩
    refine ⟨d, symPoly i f, symPoly i g, sym_hom i hf, sym_hom i hg, fun hm => hng (by have := (hAB (symPoly i g)).mpr hm; rwa [symPoly_invol] at this), ?_⟩
    simpa [map_mul, symFrac_toFrac] using congr_arg (symFrac i) hx
  have hmax : ∀ (A B : X0.PrimeDivisor), (∀ f, symPoly i f ∈ A.1 ↔ f ∈ B.1) → ∀ x, X0.IsMaxAtDiv A x → X0.IsMaxAtDiv B (symFrac i x) := by
    rintro A B hAB x ⟨d, f, g, hf, hg, hmf, hng, hx⟩
    refine ⟨d, symPoly i f, symPoly i g, sym_hom i hf, sym_hom i hg, (hAB (symPoly i f)).mp (by rwa [symPoly_invol]), fun hm => hng (by have := (hAB (symPoly i g)).mpr hm; rwa [symPoly_invol] at this), ?_⟩
    simpa [map_mul, symFrac_toFrac] using congr_arg (symFrac i) hx
  have hYY' : ∀ f : P4, symPoly i f ∈ Y'.1 ↔ f ∈ Y.1 := fun f => by
    simpa [symPoly_invol] using (hYY (symPoly i f)).symm
  have hfwd : ∀ (A B : X0.PrimeDivisor), (∀ f, symPoly i f ∈ A.1 ↔ f ∈ B.1) → (∀ f, symPoly i f ∈ B.1 ↔ f ∈ A.1) → ∀ x, X0.HasDivOrder A x m → X0.HasDivOrder B (symFrac i x) m := by
    rintro A B hAB hBA x ⟨π, u, hπ, hu, hmπ, hgen, hru, hriu, hx⟩
    refine ⟨symFrac i π, symFrac i u, fun h0 => hπ ((symFrac i).injective (h0.trans (map_zero _).symm)), fun h0 => hu ((symFrac i).injective (h0.trans (map_zero _).symm)),
      hmax A B hAB π hmπ, fun a ha => ?_, hreg A B hAB u hru,
      by simpa [map_inv₀] using hreg A B hAB u⁻¹ hriu, by rw [hx, map_mul, map_zpow₀]⟩
    obtain ⟨b, hrb, hb⟩ := hgen (symFrac i a) (hmax B A hBA a ha)
    exact ⟨symFrac i b, hreg A B hAB b hrb, by
      simpa [symFrac_invol, map_mul] using congr_arg (symFrac i) hb⟩
  exact ⟨fun h => by simpa [symFrac_invol] using hfwd Y' Y hYY' hYY _ h, hfwd Y Y' hYY hYY' r⟩
def divC10 : X0.PrimeDivisor := ⟨lnId 0 2, (isPrimeDivisor_iff _).mpr
    (Or.inr (Or.inr ⟨mX 1, (irred_X_st 1), line02_eq_primeOfIrred⟩))⟩
def divC1inf : X0.PrimeDivisor := ⟨lnId 1 3, (isPrimeDivisor_iff _).mpr (Or.inl rfl)⟩
def divC20 : X0.PrimeDivisor := ⟨lnId 0 1, (isPrimeDivisor_iff _).mpr
    (Or.inr (Or.inr ⟨mX 0, (irred_X_st 0), line01_eq_primeOfIrred⟩))⟩
def divC2inf : X0.PrimeDivisor := ⟨lnId 2 3, (isPrimeDivisor_iff _).mpr (Or.inr (Or.inl rfl))⟩
lemma symPoly1_mem_divC1inf (f : P4) : symPoly 1 f ∈ divC1inf.1 ↔ f ∈ divC10.1 := by
  change lineProj 1 3 (symPoly 1 f) = 0 ↔ lineProj 0 2 f = 0
  have hc : (lineProj 1 3).comp (symPoly 1) = lineProj 0 2 := algHom_ext fun j => by
    change lineProj 1 3 (symPoly 1 (zVar j)) = lineProj 0 2 (zVar j)
    rw [symPoly_zVar]; fin_cases j <;> simp [symPerm, lineProj, zVar]
  exact Iff.of_eq (congr_arg (· = 0) (DFunLike.congr_fun hc f))
lemma symPoly2_mem_divC2inf (f : P4) : symPoly 2 f ∈ divC2inf.1 ↔ f ∈ divC20.1 := by
  change lineProj 2 3 (symPoly 2 f) = 0 ↔ lineProj 0 1 f = 0
  have hc : (lineProj 2 3).comp (symPoly 2) = lineProj 0 1 := algHom_ext fun j => by
    change lineProj 2 3 (symPoly 2 (zVar j)) = lineProj 0 1 (zVar j)
    rw [symPoly_zVar]; fin_cases j <;> simp [symPerm, lineProj, zVar]
  exact Iff.of_eq (congr_arg (· = 0) (DFunLike.congr_fun hc f))
lemma hasDivOrder_exists (Y : X0.PrimeDivisor) (r : X0.AmbientFrac)
    (hr : r ≠ 0) (hrat : X0.IsRatFunc r) : ∃ m : ℤ, X0.HasDivOrder Y r m := by
  have haux : ∀ (Z : X0.PrimeDivisor) (h : ST), Irreducible h → Z.1 = pIrred h → ∀ x : X0.AmbientFrac, x ≠ 0 → X0.IsRatFunc x → ∃ m : ℤ, X0.HasDivOrder Z x m := by
    intro Z h hh hZ x hx hxrat
    obtain ⟨a, b, hbnz, hxab⟩ := (isRatFunc_iff_R0 x).mp hxrat
    have hanz : a.1 ≠ 0 := fun h0 => hx <| (mul_eq_zero.mp
      (hxab.trans (by rw [show a = 0 from sExt h0, map_zero]))).resolve_right fun hb0 => hbnz (toFracR0_injective (hb0.trans (map_zero _).symm))
    exact ⟨_, hasDivOrder_primeOfIrred hh Z hZ hanz (fun h0 => hbnz (sExt h0)) hxab⟩
  have hsym_rat : ∀ i : Fin 4, X0.IsRatFunc (symFrac i r) ∧ symFrac i r ≠ 0 := by
    intro i; refine ⟨?_, fun h0 => hr ((symFrac i).injective (h0.trans (map_zero _).symm))⟩
    obtain ⟨d, f, g, hf, hg, hng, hrfg⟩ := hrat
    exact ⟨d, symPoly i f, symPoly i g, sym_hom i hf, sym_hom i hg, fun hm => hng ((symPoly_mem_IX_iff i g).mp hm), by simpa [map_mul, symFrac_toFrac] using congr_arg (symFrac i) hrfg⟩
  rcases (isPrimeDivisor_iff Y.1).mp Y.2 with h1 | h2 | ⟨h, hh, hY⟩
  · have hYeq : Y = divC1inf := sExt h1; subst hYeq
    obtain ⟨m, hm⟩ := haux divC10 (mX 1) (irred_X_st 1) line02_eq_primeOfIrred
      (symFrac 1 r) (hsym_rat 1).2 (hsym_rat 1).1
    exact ⟨m, (symFrac_hasDivOrder 1 symPoly1_mem_divC1inf).mp hm⟩
  · have hYeq : Y = divC2inf := sExt h2; subst hYeq
    obtain ⟨m, hm⟩ := haux divC20 (mX 0) (irred_X_st 0) line01_eq_primeOfIrred
      (symFrac 2 r) (hsym_rat 2).2 (hsym_rat 2).1
    exact ⟨m, (symFrac_hasDivOrder 2 symPoly2_mem_divC2inf).mp hm⟩
  · exact haux Y h hh hY r hr hrat
lemma flipR0_order (i : Fin 2) {g : R0} (hg : g.1 ≠ 0) :
    X0.HasDivOrder (if i = 0 then divC2inf else divC1inf) (toFracR0 g)
      (-(g.1.degreeOf i : ℤ)) := by
  let j : Fin 2 := 1 - i
  let d : ℕ := g.1.support.sup fun e => e 0 / 2 + e 1 / 2 + e 0 % 2
  have hle : ∀ e ∈ g.1.support, e 0 / 2 + e 1 / 2 + e 0 % 2 ≤ d := fun e he => le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 / 2 + e 1 / 2 + e 0 % 2) he
  have hspec := liftR0_sp g.2 hle
  have htf : toFracR0 g = X0.toFrac (liftR0 g.1 d) * (X0.toFrac (zVar 0) ^ d)⁻¹ := (congr_arg toFracR0 (sExt hspec.2.symm)).trans (toFracR0_hom0 hspec.1)
  let k : Fin 4 := if i = 0 then 2 else 1
  let f' : P4 := symPoly k (liftR0 g.1 d)
  let g' : P4 := symPoly k (zVar 0) ^ d
  have hf'h : f'.IsHomogeneous d := sym_hom k hspec.1
  have hg'h : g'.IsHomogeneous d := by
    have h1 := (sym_hom k (ihX ℂ (0 : Fin 5))).pow d
    rwa [one_mul] at h1
  have hsk0 : symPoly k (zVar 0) = if i = 0 then zVar 2 else zVar 1 := by
    rw [symPoly_zVar]; fin_cases i <;> rfl
  have hsknz : X0.toFrac (symPoly k (zVar 0)) ≠ 0 := fun h0 => by
    have hm := (toFracX_eq_zero_iff _).mp h0; rw [hsk0] at hm
    fin_cases i
    · exact zVar_notMem_IX 2 hm
    · exact zVar_notMem_IX 1 hm
  have hrel : symFrac k (toFracR0 g) * toFracR0 ⟨hom0 g', hom0_mem_R0 g'⟩ = toFracR0 ⟨hom0 f', hom0_mem_R0 f'⟩ := by
    rw [toFracR0_hom0 hf'h, toFracR0_hom0 hg'h, ← mul_assoc]; congr 1
    have hg'p : X0.toFrac g' = X0.toFrac (symPoly k (zVar 0)) ^ d := by
      simp only [g', ProjectiveVariety.toFrac, map_pow]
    rw [htf, map_mul, map_inv₀, map_pow, symFrac_toFrac, symFrac_toFrac, hg'p, inv_mul_cancel_right₀ (pow_ne_zero d hsknz)]
  have hhom_g' : hom0 g' = mX i ^ (2 * d) := by
    simp only [g', map_pow, hsk0]; fin_cases i <;> simp [zVar, hom0, pow_mul]
  have heven := (mem_R0_iff_even g.1).mp g.2
  have hhom_f' : hom0 f' = g.1.support.sum fun e => monomial
        (eFF.symm
          (if i = 0 then ![2 * d - e 0, e 1] else ![e 0, 2 * d - e 1]))
        (g.1.coeff e) := by
    have hcomp : ∀ x : Fin 5, (hom0.comp (symPoly k)) (zVar x) = if i = 0 then ![mX 0 ^ 2, mX 0 ^ 2 * mX 1 ^ 2, 1, mX 1 ^ 2, mX 0 * mX 1] x
        else ![mX 1 ^ 2, 1, mX 0 ^ 2 * mX 1 ^ 2, mX 0 ^ 2, mX 0 * mX 1] x := fun x => by
      change hom0 (symPoly k (zVar x)) = _; rw [symPoly_zVar]
      fin_cases i <;> fin_cases x <;> simp [k, symPerm, zVar, hom0]
    let φ : P4 →ₐ[ℂ] ST := hom0.comp (symPoly k)
    change φ (liftR0 g.1 d) = _
    rw [liftR0, map_sum]; refine sum_congr rfl fun e he => ?_
    obtain ⟨m, hm⟩ := heven e he; have hde := hle e he
    set r := d - (e 0 / 2 + e 1 / 2 + e 0 % 2)
    have hφC : φ (mC (g.1.coeff e)) = mC (g.1.coeff e) := φ.commutes _
    have hφx : ∀ x : Fin 5, φ (zVar x) = (hom0.comp (symPoly k)) (zVar x) := fun _ => rfl
    rw [map_mul, map_mul, map_mul, map_mul, hφC, map_pow, map_pow, map_pow, map_pow, hφx 0, hφx 1, hφx 2, hφx 4, hcomp 0, hcomp 1, hcomp 2, hcomp 4, monomial_eq, pSup _ (subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_two]
    simp only [mul_assoc]; refine congr_arg (mC (g.1.coeff e) * ·) ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, cons_val_zero, cons_val_one, cons_val, one_pow, one_mul, mul_pow, ← pow_mul, efSymm]
      trans mX 0 ^ (2 * r + 2 * (e 1 / 2) + e 0 % 2) * mX 1 ^ (2 * (e 1 / 2) + e 0 % 2)
      · simp only [pow_add]; ring
      · congr 2 <;> omega
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, cons_val_zero, cons_val_one, cons_val, one_pow, one_mul, mul_pow, ← pow_mul, efSymm]
      trans mX 0 ^ (2 * (e 0 / 2) + e 0 % 2) * mX 1 ^ (2 * r + 2 * (e 0 / 2) + e 0 % 2)
      · simp only [pow_add]; ring
      · congr 2 <;> omega
  have hdeg_le : ∀ e ∈ g.1.support, e i ≤ 2 * d := fun e he => by
    have := hle e he; obtain ⟨m, hm⟩ := heven e he; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at *; omega)
  have hmax_le : g.1.degreeOf i ≤ 2 * d := by
    rw [degreeOf_eq_sup]
    exact sup_le fun e he => hdeg_le e he
  have hmax_mem : ∃ e₀ ∈ g.1.support, e₀ i = g.1.degreeOf i := by
    rw [degreeOf_eq_sup]
    obtain ⟨e₀, he₀, hsup⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hg)
      (fun e : Fin 2 →₀ ℕ => e i)
    exact ⟨e₀, he₀, hsup.symm⟩
  set N := 2 * d - g.1.degreeOf i
  let q : ST := g.1.support.sum fun e => monomial
      (eFF.symm
        (if i = 0 then ![2 * d - e 0 - N, e 1] else ![e 0, 2 * d - e 1 - N]))
      (g.1.coeff e)
  have hfq : hom0 f' = mX i ^ N * q := by
    rw [hhom_f']; simp only [q, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hei : e i ≤ g.1.degreeOf i := by
      rw [degreeOf_eq_sup]; exact le_sup (f := fun e : Fin 2 →₀ ℕ => e i) he
    have hdl := hdeg_le e he
    rw [X_pow_eq_monomial, monomial_mul, one_mul]
    refine congr_arg (fun k : Fin 2 →₀ ℕ => monomial k (g.1.coeff e))
      (Finsupp.ext fun s => by
        have hN : N = 2 * d - g.1.degreeOf i := rfl
        fin_cases i
        · have : 2 * d - (2 * d - g.1.degreeOf 0) = g.1.degreeOf 0 := by have := hmax_le; change g.1.degreeOf 0 ≤ 2 * d at this; omega
          have hN' : N = 2 * d - g.1.degreeOf 0 := hN; clear_value N
          have hei' : e 0 ≤ g.1.degreeOf 0 := hei
          have hdl' : e 0 ≤ 2 * d := hdl
          change (eFF.symm ![2 * d - e 0, e 1]) s = (single (0 : Fin 2) N) s + (eFF.symm ![2 * d - e 0 - N, e 1]) s
          fin_cases s
          · simp only [Fin.zero_eta, Fin.isValue, efSymm, cons_val_zero, single_eq_same]; omega
          · simp only [Fin.mk_one, Fin.isValue, efSymm, cons_val_one, single_apply, zero_ne_one, ↓reduceIte]; omega
        · have : 2 * d - (2 * d - g.1.degreeOf 1) = g.1.degreeOf 1 := by have := hmax_le; change g.1.degreeOf 1 ≤ 2 * d at this; omega
          have hN' : N = 2 * d - g.1.degreeOf 1 := hN; clear_value N
          have hei' : e 1 ≤ g.1.degreeOf 1 := hei
          have hdl' : e 1 ≤ 2 * d := hdl
          change (eFF.symm ![e 0, 2 * d - e 1]) s = (single (1 : Fin 2) N) s + (eFF.symm ![e 0, 2 * d - e 1 - N]) s
          fin_cases s
          · simp only [Fin.zero_eta, Fin.isValue, efSymm, cons_val_zero, single_apply, one_ne_zero, ↓reduceIte]; omega
          · simp only [Fin.mk_one, Fin.isValue, efSymm, cons_val_one, single_eq_same]; exact (Nat.add_sub_of_le (show N ≤ 2 * d - e 1 by omega)).symm)
  have hndq : ¬ mX i ∣ q := by
    rintro ⟨r, hr⟩
    obtain ⟨e₀, he₀, he₀i⟩ := hmax_mem
    let e' : Fin 2 →₀ ℕ := eFF.symm
      (if i = 0 then ![0, e₀ 1] else ![e₀ 0, 0])
    have hc1 : q.coeff e' = g.1.coeff e₀ := by
      simp only [q, coeff_sum, coeff_monomial]
      rw [sum_eq_single e₀ (fun e he hne => if_neg fun h => hne (by
        have h0 := congr_arg (fun x : Fin 2 →₀ ℕ => x 0) h
        have h1 := congr_arg (fun x : Fin 2 →₀ ℕ => x 1) h
        have hde := hdeg_le e he
        have hei : e i ≤ g.1.degreeOf i := by
          rw [degreeOf_eq_sup]; exact le_sup (f := fun x : Fin 2 →₀ ℕ => x i) he
        have hN : N = 2 * d - g.1.degreeOf i := rfl
        refine Finsupp.ext fun s => ?_
        fin_cases i
        · have : 2 * d - (2 * d - g.1.degreeOf 0) = g.1.degreeOf 0 := by have := hmax_le; change g.1.degreeOf 0 ≤ 2 * d at this; omega
          have hN' : N = 2 * d - g.1.degreeOf 0 := hN; clear_value N
          have hde' : e 0 ≤ 2 * d := hde; have hei' : e 0 ≤ g.1.degreeOf 0 := hei
          have he0' : e₀ 0 = g.1.degreeOf 0 := he₀i
          have hh0 : 2 * d - e 0 - N = 0 := h0; have hh1 : e 1 = e₀ 1 := h1
          have he00 : e 0 = e₀ 0 := by omega
          fin_cases s; exacts [he00, hh1]
        · have : 2 * d - (2 * d - g.1.degreeOf 1) = g.1.degreeOf 1 := by have := hmax_le; change g.1.degreeOf 1 ≤ 2 * d at this; omega
          have hN' : N = 2 * d - g.1.degreeOf 1 := hN; clear_value N
          have hde' : e 1 ≤ 2 * d := hde; have hei' : e 1 ≤ g.1.degreeOf 1 := hei
          have he0' : e₀ 1 = g.1.degreeOf 1 := he₀i
          have hh0 : e 0 = e₀ 0 := h0; have hh1 : 2 * d - e 1 - N = 0 := h1
          have he11 : e 1 = e₀ 1 := by omega
          fin_cases s; exacts [hh0, he11]))
        (fun hn => absurd he₀ hn), if_pos (Finsupp.ext fun s => by
          have hN : N = 2 * d - g.1.degreeOf i := rfl
          have hd0 : e₀ i ≤ 2 * d := hdeg_le e₀ he₀
          fin_cases i
          · have hN' : N = 2 * d - g.1.degreeOf 0 := hN; clear_value N
            have he' : e₀ 0 = g.1.degreeOf 0 := he₀i; have hd' : e₀ 0 ≤ 2 * d := hd0
            have hz : 2 * d - e₀ 0 - N = 0 := by omega
            fin_cases s; exacts [hz, rfl]
          · have hN' : N = 2 * d - g.1.degreeOf 1 := hN; clear_value N
            have he' : e₀ 1 = g.1.degreeOf 1 := he₀i; have hd' : e₀ 1 ≤ 2 * d := hd0
            have hz : 2 * d - e₀ 1 - N = 0 := by omega
            fin_cases s; exacts [rfl, hz])]
    have hc2 : q.coeff e' = 0 := by
      rw [hr, coeff_X_mul']
      rw [if_neg]; simp [e']; fin_cases i <;> simp
    exact mSup.mp he₀ (hc1.symm.trans hc2)
  have hirr : Irreducible (mX i : ST) := by
    fin_cases i; exacts [(irred_X_st 0), (irred_X_st 1)]
  have hord_f : stOrd (mX i) (hom0 f') = N := stOrd_eq_of_factor hirr hfq hndq
  have hord_g : stOrd (mX i) (hom0 g') = 2 * d := stOrd_eq_of_factor hirr (q := 1) (by rw [hhom_g', mul_one])
      (hirr.not_isUnit ∘ isUnit_iff_dvd_one.mpr)
  have hf'nz : hom0 f' ≠ 0 := by
    rw [hfq]; exact mul_ne_zero (pow_ne_zero N hirr.ne_zero) fun h0 => hndq (h0 ▸ dvd_zero _)
  have hg'nz : hom0 g' ≠ 0 := by rw [hhom_g']; exact pow_ne_zero _ hirr.ne_zero
  have hsub : (stOrd (mX i) (hom0 f') : ℤ) - (stOrd (mX i) (hom0 g') : ℤ) = -(g.1.degreeOf i : ℤ) := by
    rw [hord_f, hord_g]; omega
  clear hfq hndq hord_f hord_g hhom_g' hirr
  clear_value f' g' N
  have h0 : i = 0 → X0.HasDivOrder divC2inf (toFracR0 g) (-(g.1.degreeOf 0 : ℤ)) := fun hi0 => by
    subst hi0
    exact (symFrac_hasDivOrder 2 symPoly2_mem_divC2inf).mp
      (hsub ▸ hasDivOrder_primeOfIrred (irred_X_st 0) divC20 line01_eq_primeOfIrred hf'nz hg'nz hrel)
  have h1 : i = 1 → X0.HasDivOrder divC1inf (toFracR0 g) (-(g.1.degreeOf 1 : ℤ)) := fun hi1 => by
    subst hi1
    exact (symFrac_hasDivOrder 1 symPoly1_mem_divC1inf).mp
      (hsub ▸ hasDivOrder_primeOfIrred (irred_X_st 1) divC10 line02_eq_primeOfIrred hf'nz hg'nz hrel)
  fin_cases i
  · exact h0 rfl
  · exact h1 rfl

/-! #### Cartier divisor group structure and the basepoint-free generators `F_1, F_2` -/

lemma isUnitAt_one (p : X0.carrier) : X0.IsUnitAt p 1 := ⟨one_ne_zero, ⟨0, 1, 1, ih1 _ _, ih1 _ _, one_not_vanishesAt p.1, by simp⟩, ⟨0, 1, 1, ih1 _ _, ih1 _ _, one_not_vanishesAt p.1, by simp⟩⟩
lemma isRegularAt_mul {p : X0.carrier} {r₁ r₂ : X0.AmbientFrac}
    (h1 : X0.IsRegularAt p r₁) (h2 : X0.IsRegularAt p r₂) :
    X0.IsRegularAt p (r₁ * r₂) := by
  obtain ⟨d₁, f₁, g₁, hf₁, hg₁, hng₁, hr₁⟩ := h1
  obtain ⟨d₂, f₂, g₂, hf₂, hg₂, hng₂, hr₂⟩ := h2
  refine ⟨d₁ + d₂, f₁ * f₂, g₁ * g₂, hf₁.mul hf₂, hg₁.mul hg₂, fun hv => ?_, ?_⟩
  · have := hv p.1.rep p.1.rep_nonzero p.1.mk_rep
    rw [map_mul] at this
    exact (mul_eq_zero.mp this).elim
      (fun h0 => hng₁ ((van_iff (hf₁ |> fun _ => hg₁) p.1).mpr h0))
      (fun h0 => hng₂ ((van_iff hg₂ p.1).mpr h0))
  · rw [toFracX_mul, toFracX_mul]
    calc r₁ * r₂ * (X0.toFrac g₁ * X0.toFrac g₂)
        = (r₁ * X0.toFrac g₁) * (r₂ * X0.toFrac g₂) := by ring
      _ = X0.toFrac f₁ * X0.toFrac f₂ := by rw [hr₁, hr₂]
lemma isUnitAt_mul {p : X0.carrier} {r₁ r₂ : X0.AmbientFrac}
    (h1 : X0.IsUnitAt p r₁) (h2 : X0.IsUnitAt p r₂) : X0.IsUnitAt p (r₁ * r₂) :=
  ⟨mul_ne_zero h1.1 h2.1, isRegularAt_mul h1.2.1 h2.2.1, by rw [mul_inv_rev]; exact isRegularAt_mul h2.2.2 h1.2.2⟩
lemma isUnitAt_inv {p : X0.carrier} {r : X0.AmbientFrac} (h : X0.IsUnitAt p r) :
    X0.IsUnitAt p r⁻¹ :=
  ⟨inv_ne_zero h.1, h.2.2, by simpa using h.2.1⟩
lemma isRatFunc_mul {r₁ r₂ : X0.AmbientFrac} (h1 : X0.IsRatFunc r₁) (h2 : X0.IsRatFunc r₂) :
    X0.IsRatFunc (r₁ * r₂) := by
  obtain ⟨d₁, f₁, g₁, hf₁, hg₁, hng₁, hr₁⟩ := h1
  obtain ⟨d₂, f₂, g₂, hf₂, hg₂, hng₂, hr₂⟩ := h2
  refine ⟨d₁ + d₂, f₁ * f₂, g₁ * g₂, hf₁.mul hf₂, hg₁.mul hg₂, fun hm => (isPrime_IX.mem_or_mem hm).elim hng₁ hng₂, ?_⟩
  rw [toFracX_mul, toFracX_mul]
  calc r₁ * r₂ * (X0.toFrac g₁ * X0.toFrac g₂) = (r₁ * X0.toFrac g₁) * (r₂ * X0.toFrac g₂) := by ring
    _ = X0.toFrac f₁ * X0.toFrac f₂ := by rw [hr₁, hr₂]
lemma isRatFunc_inv {r : X0.AmbientFrac} (hr : r ≠ 0) (h : X0.IsRatFunc r) :
    X0.IsRatFunc r⁻¹ := by
  obtain ⟨d, f, g, hf, hg, hng, hrfg⟩ := h
  have hfnz : f ∉ IX := fun hm => by
    have h0 : X0.toFrac f = 0 := (toFracX_eq_zero_iff f).mpr hm
    have hgnz : X0.toFrac g ≠ 0 := fun hg0 => hng (eq_zero_iff_mem.mp
      (frInj X0.CoordRing X0.AmbientFrac (hg0.trans (map_zero _).symm)))
    exact hr ((mul_eq_zero.mp (hrfg.trans h0)).resolve_right hgnz)
  refine ⟨d, g, f, hg, hf, hfnz, ?_⟩
  have hgnz : X0.toFrac g ≠ 0 := fun hg0 => hng (eq_zero_iff_mem.mp
    (frInj X0.CoordRing X0.AmbientFrac (hg0.trans (map_zero _).symm)))
  rw [← hrfg, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
lemma isZariskiOpen_inter {U V : Set X0.carrier}
    (hU : X0.IsZariskiOpen U) (hV : X0.IsZariskiOpen V) : X0.IsZariskiOpen (U ∩ V) := by
  obtain ⟨I, hIh, hUI⟩ := hU; obtain ⟨J, hJh, hVJ⟩ := hV
  refine ⟨I * J, fun f hf => Submodule.mul_induction_on hf (fun u hu v hv d => by
      have hs : u * v = ∑ p ∈ range (u.totalDegree + 1), ∑ q ∈ range (v.totalDegree + 1), hCp p u * hCp q v := by
        conv_lhs => rw [← shCp u, ← shCp v, sum_mul]
        exact sum_congr rfl fun _ _ => mul_sum _ _ _
      rw [hs, map_sum]; refine (I * J).sum_mem fun p _ => ?_
      rw [map_sum]; refine (I * J).sum_mem fun q _ => ?_
      have hpq := (hCpH p u).mul
        (hCpH q v)
      by_cases hd : p + q = d
      · rw [← hd, hc_self hpq]; exact Ideal.mul_mem_mul (hIh u hu p) (hJh v hv q)
      · rw [homComp_ne hpq hd]; exact (I * J).zero_mem)
    (fun a b ha hb d => by rw [map_add]; exact (I * J).add_mem (ha d) (hb d)), Set.ext fun p => ?_⟩
  have hpU : p ∉ U ↔ p.1 ∈ projZeroLocus I := Set.ext_iff.mp hUI p
  have hpV : p ∉ V ↔ p.1 ∈ projZeroLocus J := Set.ext_iff.mp hVJ p
  change p ∉ U ∩ V ↔ p.1 ∈ projZeroLocus (I * J)
  rw [Set.mem_inter_iff, not_and_or, hpU, hpV]
  refine ⟨?_, fun hIJ => by
    by_contra hn; push Not at hn; rcases hn with ⟨hnI, hnJ⟩
    simp only [projZeroLocus, Set.mem_ofPred, not_forall] at hnI hnJ
    obtain ⟨d₁, f₁, hf₁, hfh₁, hnv₁⟩ := hnI
    obtain ⟨d₂, f₂, hf₂, hfh₂, hnv₂⟩ := hnJ
    have hmul := hIJ (d₁ + d₂) (f₁ * f₂) (Ideal.mul_mem_mul hf₁ hf₂) (hfh₁.mul hfh₂)
      p.1.rep p.1.rep_nonzero p.1.mk_rep
    rw [map_mul] at hmul
    exact (mul_eq_zero.mp hmul).elim
      (fun h0 => hnv₁ ((van_iff hfh₁ p.1).mpr h0))
      (fun h0 => hnv₂ ((van_iff hfh₂ p.1).mpr h0))⟩
  rintro (hI | hJ) d f hf hfh
  · exact (van_iff hfh p.1).mpr (Submodule.mul_induction_on hf
      (fun u hu _ _ => by
        rw [map_mul, ← shCp u, map_sum, sum_eq_zero fun k _ => hI k _ (hIh u hu k)
            (hCpH k u)
            p.1.rep p.1.rep_nonzero p.1.mk_rep, zero_mul])
      (fun _ _ h1 h2 => by rw [map_add, h1, h2, add_zero]))
  · exact (van_iff hfh p.1).mpr (Submodule.mul_induction_on hf
      (fun _ _ v hv => by
        rw [map_mul, ← shCp v, map_sum, sum_eq_zero fun k _ => hJ k _ (hJh v hv k)
            (hCpH k v)
            p.1.rep p.1.rep_nonzero p.1.mk_rep, mul_zero])
      (fun _ _ h1 h2 => by rw [map_add, h1, h2, add_zero]))
def zeroCartier : X0.CartierDivisor where
  localEq _ := 1
  ne_zero _ := one_ne_zero
  isRat _ := ⟨0, 1, 1, ih1 _ _, ih1 _ _, isPrime_IX.one_notMem, by simp⟩
  compat _ := ⟨Set.univ, isZariskiOpen_univ, trivial, fun q _ => by simpa using isUnitAt_one q⟩
def prinCartier (r : X0.AmbientFrac) (hr : r ≠ 0) (hrat : X0.IsRatFunc r) :
    X0.CartierDivisor where
  localEq _ := r
  ne_zero _ := hr
  isRat _ := hrat
  compat p := ⟨Set.univ, isZariskiOpen_univ, trivial, fun q _ => by rw [mul_inv_cancel₀ hr]; exact isUnitAt_one q⟩
def addCartier (D₁ D₂ : X0.CartierDivisor) : X0.CartierDivisor where
  localEq p := D₁.localEq p * D₂.localEq p
  ne_zero p := mul_ne_zero (D₁.ne_zero p) (D₂.ne_zero p)
  isRat p := isRatFunc_mul (D₁.isRat p) (D₂.isRat p)
  compat p := by
    obtain ⟨U₁, hU₁, hp₁, hc₁⟩ := D₁.compat p
    obtain ⟨U₂, hU₂, hp₂, hc₂⟩ := D₂.compat p
    refine ⟨U₁ ∩ U₂, isZariskiOpen_inter hU₁ hU₂, ⟨hp₁, hp₂⟩, fun q ⟨hq₁, hq₂⟩ => ?_⟩
    rw [show D₁.localEq q * D₂.localEq q * (D₁.localEq p * D₂.localEq p)⁻¹ = (D₁.localEq q * (D₁.localEq p)⁻¹) * (D₂.localEq q * (D₂.localEq p)⁻¹) by
        rw [mul_inv_rev]; ring]
    exact isUnitAt_mul (hc₁ q hq₁) (hc₂ q hq₂)
def negCartier (D : X0.CartierDivisor) : X0.CartierDivisor where
  localEq p := (D.localEq p)⁻¹
  ne_zero p := inv_ne_zero (D.ne_zero p)
  isRat p := isRatFunc_inv (D.ne_zero p) (D.isRat p)
  compat p := by
    obtain ⟨U, hU, hp, hc⟩ := D.compat p
    refine ⟨U, hU, hp, fun q hq => ?_⟩
    rw [show (D.localEq q)⁻¹ * ((D.localEq p)⁻¹)⁻¹ = (D.localEq q * (D.localEq p)⁻¹)⁻¹ by
      rw [mul_inv_rev, inv_inv, mul_comm]]
    exact isUnitAt_inv (hc q hq)
def nsmulCartier : ℕ → X0.CartierDivisor → X0.CartierDivisor
  | 0, _ => zeroCartier
  | k + 1, D => addCartier (nsmulCartier k D) D
def zsmulCartier (m : ℤ) (D : X0.CartierDivisor) : X0.CartierDivisor :=
  match m with
  | Int.ofNat k => nsmulCartier k D
  | Int.negSucc k => negCartier (nsmulCartier (k + 1) D)
def CartierLocalEquiv (D₁ D₂ : X0.CartierDivisor) : Prop := ∀ p : X0.carrier, X0.IsUnitAt p (D₁.localEq p * (D₂.localEq p)⁻¹)
lemma hasDivOrder_mul {Y : X0.PrimeDivisor} {r₁ r₂ : X0.AmbientFrac} {m₁ m₂ : ℤ}
    (h1 : X0.HasDivOrder Y r₁ m₁) (h2 : X0.HasDivOrder Y r₂ m₂) :
    X0.HasDivOrder Y (r₁ * r₂) (m₁ + m₂) := by
  have hrm : ∀ {x y}, X0.IsRegularAtDiv Y x → X0.IsRegularAtDiv Y y → X0.IsRegularAtDiv Y (x * y) := by
    rintro x y ⟨d₁, f₁, g₁, hf₁, hg₁, hng₁, hx⟩ ⟨d₂, f₂, g₂, hf₂, hg₂, hng₂, hy⟩
    refine ⟨d₁ + d₂, f₁ * f₂, g₁ * g₂, hf₁.mul hf₂, hg₁.mul hg₂, fun h => (Y.2.1.2.1.mem_or_mem h).elim hng₁ hng₂, ?_⟩
    rw [toFracX_mul, toFracX_mul]
    calc x * y * (X0.toFrac g₁ * X0.toFrac g₂) = (x * X0.toFrac g₁) * (y * X0.toFrac g₂) := by ring
      _ = X0.toFrac f₁ * X0.toFrac f₂ := by rw [hx, hy]
  have hrp : ∀ {x} (k : ℕ), X0.IsRegularAtDiv Y x → X0.IsRegularAtDiv Y (x ^ k) := by
    intro x k hx; induction k with
    | zero => exact ⟨0, 1, 1, ih1 _ _, ih1 _ _, Y.2.1.2.1.one_notMem, by simp⟩
    | succ k ih => rw [pow_succ]; exact hrm ih hx
  obtain ⟨π₁, u₁, hπ₁, hu₁, hmπ₁, hgen₁, hru₁, hriu₁, hr₁⟩ := h1
  obtain ⟨π₂, u₂, _, hu₂, hmπ₂, hgen₂, hru₂, hriu₂, hr₂⟩ := h2
  obtain ⟨b₁, hrb₁, hb₁⟩ := hgen₁ π₂ hmπ₂
  obtain ⟨b₂, hrb₂, hb₂⟩ := hgen₂ π₁ hmπ₁
  have hb₁₂ : b₂ * b₁ = 1 := mul_left_cancel₀ hπ₁ (by
    calc π₁ * (b₂ * b₁) = π₂ * b₂ := by rw [hb₁]; ring
      _ = π₁ * 1 := by rw [← hb₂, mul_one])
  have hb1nz : b₁ ≠ 0 := right_ne_zero_of_mul (hb₁₂ ▸ one_ne_zero)
  have hrbz : ∀ m : ℤ, X0.IsRegularAtDiv Y (b₁ ^ m) := fun m => by
    cases m with
    | ofNat k => simpa using hrp k hrb₁
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow, inv_eq_of_mul_eq_one_left hb₁₂]; exact hrp (k + 1) hrb₂
  refine ⟨π₁, u₁ * u₂ * b₁ ^ m₂, hπ₁, mul_ne_zero (mul_ne_zero hu₁ hu₂) (zpow_ne_zero m₂ hb1nz), hmπ₁, hgen₁, hrm (hrm hru₁ hru₂) (hrbz m₂), ?_, ?_⟩
  · rw [show (u₁ * u₂ * b₁ ^ m₂)⁻¹ = u₁⁻¹ * u₂⁻¹ * b₁ ^ (-m₂) by
      rw [zpow_neg, mul_inv_rev, mul_inv_rev]; ring]
    exact hrm (hrm hriu₁ hriu₂) (hrbz (-m₂))
  · rw [hr₁, hr₂, hb₁, mul_zpow, zpow_add₀ hπ₁]; ring
lemma hasDivOrder_inv {Y : X0.PrimeDivisor} {r : X0.AmbientFrac} {m : ℤ}
    (h : X0.HasDivOrder Y r m) : X0.HasDivOrder Y r⁻¹ (-m) := by
  obtain ⟨π, u, hπ, hu, hmπ, hgen, hru, hriu, hr⟩ := h
  exact ⟨π, u⁻¹, hπ, inv_ne_zero hu, hmπ, hgen, hriu, by simpa using hru, by rw [hr, mul_inv_rev, ← zpow_neg, mul_comm]⟩
lemma hasDivOrder_of_isUnitAt {Y : X0.PrimeDivisor} {p : X0.carrier}
    (hp : p.1 ∈ projZeroLocus Y.1) {u : X0.AmbientFrac} (hu : X0.IsUnitAt p u) :
    X0.HasDivOrder Y u 0 := by
  have hreg : ∀ {x}, X0.IsRegularAt p x → X0.IsRegularAtDiv Y x := by
    rintro x ⟨d, f, g, hf, hg, hnv, hx⟩
    exact ⟨d, f, g, hf, hg, fun hm => hnv (hp d g hm hg), hx⟩
  obtain ⟨m, π, v, hπ, _, hmπ, hgen, _, _, _⟩ := hasDivOrder_exists Y 1 one_ne_zero (zeroCartier.isRat p)
  exact ⟨π, u, hπ, hu.1, hmπ, hgen, hreg hu.2.1, hreg hu.2.2, by simp⟩
lemma representsWeil_zero : zeroCartier.RepresentsWeil 0 := fun _ p hp => hasDivOrder_of_isUnitAt hp (isUnitAt_one p)
lemma representsWeil_add {D₁ D₂ : X0.CartierDivisor} {W₁ W₂ : X0.WeilDivisor}
    (h1 : D₁.RepresentsWeil W₁) (h2 : D₂.RepresentsWeil W₂) :
    (addCartier D₁ D₂).RepresentsWeil (W₁ + W₂) :=
  fun Y p hp => hasDivOrder_mul (h1 Y p hp) (h2 Y p hp)
lemma representsWeil_neg {D : X0.CartierDivisor} {W : X0.WeilDivisor}
    (h : D.RepresentsWeil W) : (negCartier D).RepresentsWeil (-W) :=
  fun Y p hp => hasDivOrder_inv (h Y p hp)
lemma representsWeil_zsmul (m : ℤ) {D : X0.CartierDivisor} {W : X0.WeilDivisor}
    (h : D.RepresentsWeil W) : (zsmulCartier m D).RepresentsWeil (m • W) := by
  have hnat : ∀ k : ℕ, (nsmulCartier k D).RepresentsWeil ((k : ℤ) • W) := fun k => by
    induction k with
    | zero => rw [Nat.cast_zero, zero_smul]; exact representsWeil_zero
    | succ k ih =>
      simpa [nsmulCartier, Nat.cast_succ, add_smul, one_smul] using representsWeil_add ih h
  cases m with
  | ofNat k => simpa [zsmulCartier] using hnat k
  | negSucc k =>
    change (negCartier (nsmulCartier (k + 1) D)).RepresentsWeil (-(↑(k + 1) : ℤ) • W)
    rw [neg_smul]; exact representsWeil_neg (hnat (k + 1))
lemma isZariskiOpen_union {U V : Set X0.carrier}
    (hU : X0.IsZariskiOpen U) (hV : X0.IsZariskiOpen V) : X0.IsZariskiOpen (U ∪ V) := by
  obtain ⟨I, hIh, hUI⟩ := hU
  obtain ⟨J, hJh, hVJ⟩ := hV
  refine ⟨I ⊔ J, fun f hf d => ?_, ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add]; exact Submodule.add_mem_sup (hIh u hu d) (hJh v hv d)
  · ext p
    have hpU : p ∉ U ↔ p.1 ∈ projZeroLocus I := Set.ext_iff.mp hUI p
    have hpV : p ∉ V ↔ p.1 ∈ projZeroLocus J := Set.ext_iff.mp hVJ p
    change p ∉ U ∪ V ↔ p.1 ∈ projZeroLocus (I ⊔ J)
    rw [Set.mem_union, not_or, hpU, hpV]
    refine ⟨fun ⟨hI, hJ⟩ d f hf hfh => ?_, fun hIJ => ⟨fun d f hf hfh => hIJ d f (Ideal.mem_sup_left hf) hfh, fun d f hf hfh => hIJ d f (Ideal.mem_sup_right hf) hfh⟩⟩
    obtain ⟨u, huI, v, hvJ, rfl⟩ := Submodule.mem_sup.mp hf
    refine (van_iff hfh p.1).mpr ?_
    rw [← hc_self hfh, map_add, map_add, hI d _ (hIh u huI d) (hCpH d u)
        p.1.rep p.1.rep_nonzero p.1.mk_rep,
      hJ d _ (hJh v hvJ d) (hCpH d v)
        p.1.rep p.1.rep_nonzero p.1.mk_rep, add_zero]
lemma tfZ_nz (i : Fin 4) : X0.toFrac (zVar i.castSucc) ≠ 0 := fun h => zVar_notMem_IX i.castSucc (eq_zero_iff_mem.mp
    (frInj X0.CoordRing X0.AmbientFrac (h.trans (map_zero _).symm)))
lemma z0_mul_z3_eq_z1_mul_z2 :
    X0.toFrac (zVar 0) * X0.toFrac (zVar 3) = X0.toFrac (zVar 1) * X0.toFrac (zVar 2) :=
  sub_eq_zero.mp (by
    rw [← toFracX_mul, ← toFracX_mul, ← toFracX_sub]
    exact (toFracX_eq_zero_iff Q1).mpr (subset_span (by simp)))
lemma z0_div_z1_eq_z2_div_z3 :
    X0.toFrac (zVar 0) * (X0.toFrac (zVar 1))⁻¹ = X0.toFrac (zVar 2) * (X0.toFrac (zVar 3))⁻¹ := by
  have h1 : X0.toFrac (zVar 1) ≠ 0 := tfZ_nz 1
  have h3 : X0.toFrac (zVar 3) ≠ 0 := tfZ_nz 3
  apply mul_right_cancel₀ (mul_ne_zero h1 h3)
  calc X0.toFrac (zVar 0) * (X0.toFrac (zVar 1))⁻¹ * (X0.toFrac (zVar 1) * X0.toFrac (zVar 3))
      = X0.toFrac (zVar 0) * (X0.toFrac (zVar 1))⁻¹ * X0.toFrac (zVar 1) * X0.toFrac (zVar 3) := by ring
    _ = X0.toFrac (zVar 2) * (X0.toFrac (zVar 3))⁻¹ * X0.toFrac (zVar 3) * X0.toFrac (zVar 1) := by
        rw [inv_mul_cancel_right₀ h1, z0_mul_z3_eq_z1_mul_z2, inv_mul_cancel_right₀ h3, mul_comm]
    _ = _ := by ring
lemma z0_div_z2_eq_z1_div_z3 :
    X0.toFrac (zVar 0) * (X0.toFrac (zVar 2))⁻¹ = X0.toFrac (zVar 1) * (X0.toFrac (zVar 3))⁻¹ := by
  have h2 : X0.toFrac (zVar 2) ≠ 0 := tfZ_nz 2
  have h3 : X0.toFrac (zVar 3) ≠ 0 := tfZ_nz 3
  apply mul_right_cancel₀ (mul_ne_zero h2 h3)
  calc X0.toFrac (zVar 0) * (X0.toFrac (zVar 2))⁻¹ * (X0.toFrac (zVar 2) * X0.toFrac (zVar 3))
      = X0.toFrac (zVar 0) * (X0.toFrac (zVar 2))⁻¹ * X0.toFrac (zVar 2) * X0.toFrac (zVar 3) := by ring
    _ = X0.toFrac (zVar 1) * (X0.toFrac (zVar 3))⁻¹ * X0.toFrac (zVar 3) * X0.toFrac (zVar 2) := by
        rw [inv_mul_cancel_right₀ h2, z0_mul_z3_eq_z1_mul_z2, inv_mul_cancel_right₀ h3]
    _ = _ := by ring
def mkCartierF (a₀ a₁ b₀ b₁ : Fin 4)
    (hrat_eq : X0.toFrac (zVar a₀.castSucc) * (X0.toFrac (zVar b₀.castSucc))⁻¹ = X0.toFrac (zVar a₁.castSucc) * (X0.toFrac (zVar b₁.castSucc))⁻¹)
    (hcov : ∀ p : X0.carrier, p ∉ chartU a₀ ∪ chartU a₁ → p ∈ chartU b₀ ∪ chartU b₁) :
    X0.CartierDivisor where
  localEq p := by
    classical
    exact if p ∈ chartU a₀ ∪ chartU a₁ then 1
      else X0.toFrac (zVar a₀.castSucc) * (X0.toFrac (zVar b₀.castSucc))⁻¹
  ne_zero p := by
    classical
    split_ifs
    · exact one_ne_zero
    · exact mul_ne_zero (tfZ_nz a₀) (inv_ne_zero (tfZ_nz b₀))
  isRat p := by
    classical
    split_ifs
    · exact zeroCartier.isRat p
    · exact ⟨1, zVar a₀.castSucc, zVar b₀.castSucc, ihX _ _, ihX _ _, zVar_notMem_IX b₀.castSucc, inv_mul_cancel_right₀ (tfZ_nz b₀) _⟩
  compat p := by
    classical
    have hrnz := mul_ne_zero (tfZ_nz a₀) (inv_ne_zero (tfZ_nz b₀))
    have hreg : ∀ q ∈ chartU b₀ ∪ chartU b₁, X0.IsRegularAt q (X0.toFrac (zVar a₀.castSucc) * (X0.toFrac (zVar b₀.castSucc))⁻¹) := by
      rintro q (hq | hq)
      · exact ⟨1, zVar a₀.castSucc, zVar b₀.castSucc, ihX _ _, ihX _ _, hq, inv_mul_cancel_right₀ (tfZ_nz b₀) _⟩
      · rw [hrat_eq]
        exact ⟨1, zVar a₁.castSucc, zVar b₁.castSucc, ihX _ _, ihX _ _, hq, inv_mul_cancel_right₀ (tfZ_nz b₁) _⟩
    have hinv : ∀ q ∈ chartU a₀ ∪ chartU a₁, X0.IsRegularAt q ((X0.toFrac (zVar a₀.castSucc) * (X0.toFrac (zVar b₀.castSucc))⁻¹)⁻¹) := by
      rintro q (hq | hq)
      · exact ⟨1, zVar b₀.castSucc, zVar a₀.castSucc, ihX _ _, ihX _ _, hq, by
            rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel₀ (tfZ_nz a₀), mul_one]⟩
      · rw [hrat_eq]
        exact ⟨1, zVar b₁.castSucc, zVar a₁.castSucc, ihX _ _, ihX _ _, hq, by
            rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel₀ (tfZ_nz a₁), mul_one]⟩
    by_cases hp : p ∈ chartU a₀ ∪ chartU a₁
    · exact ⟨chartU a₀ ∪ chartU a₁, isZariskiOpen_union (isZariskiOpen_chartU a₀) (isZariskiOpen_chartU a₁), hp, fun q hq => by
          simp only [if_pos hp, if_pos hq, inv_one, mul_one]; exact isUnitAt_one q⟩
    · refine ⟨chartU b₀ ∪ chartU b₁, isZariskiOpen_union (isZariskiOpen_chartU b₀) (isZariskiOpen_chartU b₁), hcov p hp, fun q hq => ?_⟩
      by_cases hqa : q ∈ chartU a₀ ∪ chartU a₁
      · simp only [if_neg hp, if_pos hqa, one_mul]
        exact ⟨inv_ne_zero hrnz, hinv q hqa, by rw [inv_inv]; exact hreg q hq⟩
      · simp only [if_neg hp, if_neg hqa, mul_inv_cancel₀ hrnz]; exact isUnitAt_one q
def cF1 : X0.CartierDivisor := mkCartierF 0 2 1 3 z0_div_z1_eq_z2_div_z3 fun p hp => by
    obtain ⟨i, hi⟩ := exists_mem_chartU p; fin_cases i
    · exact absurd (Or.inl hi) hp
    · exact Or.inl hi
    · exact absurd (Or.inr hi) hp
    · exact Or.inr hi
def cF2 : X0.CartierDivisor := mkCartierF 0 1 2 3 z0_div_z2_eq_z1_div_z3 fun p hp => by
    obtain ⟨i, hi⟩ := exists_mem_chartU p; fin_cases i
    · exact absurd (Or.inl hi) hp
    · exact absurd (Or.inr hi) hp
    · exact Or.inl hi
    · exact Or.inr hi
lemma representsWeil_cartierF_aux (i : Fin 2) :
    (if i = 1 then cF1 else cF2).RepresentsWeil
      (single (if i = 1 then divC1inf else divC2inf) 2) := by
  classical
  intro Y p hp
  let a₁ : Fin 4 := if i = 1 then 2 else 1
  let b₀ : Fin 4 := if i = 1 then 1 else 2
  let Dinf : X0.PrimeDivisor := if i = 1 then divC1inf else divC2inf
  have hloc : (if i = 1 then cF1 else cF2).localEq p = if p ∈ chartU 0 ∪ chartU a₁ then 1
      else X0.toFrac (zVar 0) * (X0.toFrac (zVar b₀.castSucc))⁻¹ := by fin_cases i <;> rfl
  change X0.HasDivOrder Y ((if i = 1 then cF1 else cF2).localEq p)
    ((single Dinf 2) Y)
  rw [hloc]
  by_cases hpa : p ∈ chartU 0 ∪ chartU a₁
  · have hne : Y ≠ Dinf := by
      rintro rfl
      fin_cases i <;> exact hpa.elim
        (fun h0 => h0 (hp 1 (zVar 0) (by simp [Dinf, divC1inf, divC2inf, lnId, lineProj, zVar])
          (ihX _ _)))
        (fun h1 => h1 (hp 1 _ (by simp [Dinf, a₁, divC1inf, divC2inf, lnId, lineProj, zVar])
          (ihX _ _)))
    rw [if_pos hpa, single_eq_of_ne hne]
    exact hasDivOrder_of_isUnitAt hp (isUnitAt_one p)
  · rw [if_neg hpa]
    let xi2 : R0 := ⟨mX i ^ 2, (mem_R0_iff _).mpr (by fin_cases i <;> simp [tauST])⟩
    have hxn : xi2.1 ≠ 0 := pow_ne_zero 2 (irred_X_st i).ne_zero
    have hinv_eq : X0.toFrac (zVar 0) * (X0.toFrac (zVar b₀.castSucc))⁻¹ = (toFracR0 xi2)⁻¹ := by
      have h1 := toFracR0_hom0 (ihX ℂ b₀.castSucc)
      have h2 : X0.toFrac (zVar b₀.castSucc) * (X0.toFrac (zVar 0))⁻¹ = toFracR0 xi2 := by
        fin_cases i <;> simpa [xi2, b₀, zVar, hom0] using h1.symm
      rw [← h2, mul_inv_rev, inv_inv, mul_comm]
    rw [hinv_eq]
    have hd01 : (mX 0 ^ 2 : ST).degreeOf 1 = 0 := Nat.eq_zero_of_le_zero (by
        rw [degreeOf_eq_sup]; refine sup_le fun m hm => Nat.le_zero.mpr ?_
        rw [X_pow_eq_monomial, support_monomial, if_neg one_ne_zero, mem_singleton] at hm
        subst hm; exact single_eq_of_ne (Fin.ne_of_val_ne (by omega)))
    have hd10 : (mX 1 ^ 2 : ST).degreeOf 0 = 0 := Nat.eq_zero_of_le_zero (by
        rw [degreeOf_eq_sup]; refine sup_le fun m hm => Nat.le_zero.mpr ?_
        rw [X_pow_eq_monomial, support_monomial, if_neg one_ne_zero, mem_singleton] at hm
        subst hm; exact single_eq_of_ne (Fin.ne_of_val_ne (by omega)))
    by_cases hY : Y = Dinf
    · subst hY; rw [single_eq_same]
      have hord := hasDivOrder_inv (flipR0_order i (g := xi2) hxn)
      fin_cases i <;>
        (change X0.HasDivOrder _ (toFracR0 xi2)⁻¹ (- -((mX _ ^ 2 : ST).degreeOf _ : ℤ)) at hord
         simpa [Dinf] using hord)
    · rw [single_eq_of_ne hY]
      rcases (isPrimeDivisor_iff Y.1).mp Y.2 with h1 | h2 | ⟨h, hh, hYh⟩
      · have hYe : Y = divC1inf := sExt h1; subst hYe
        fin_cases i
        · have hord := hasDivOrder_inv (flipR0_order 1 (g := xi2) hxn)
          change X0.HasDivOrder divC1inf _ (- -((mX 0 ^ 2 : ST).degreeOf 1 : ℤ)) at hord
          rwa [hd01, Nat.cast_zero, neg_zero, neg_zero] at hord
        · exact absurd rfl hY
      · have hYe : Y = divC2inf := sExt h2; subst hYe
        fin_cases i
        · exact absurd rfl hY
        · have hord := hasDivOrder_inv (flipR0_order 0 (g := xi2) hxn)
          change X0.HasDivOrder divC2inf _ (- -((mX 1 ^ 2 : ST).degreeOf 0 : ℤ)) at hord
          rwa [hd10, Nat.cast_zero, neg_zero, neg_zero] at hord
      · have hnotX : ¬ h ∣ xi2.1 := fun hd => by
          have hass := hh.associated_of_dvd (irred_X_st i) (hh.prime.dvd_of_dvd_pow hd)
          obtain ⟨j, hj⟩ := exists_mem_chartU p
          fin_cases i
          · rw [hYh.trans (((primeOfIrred_eq_iff hh (irred_X_st 0)).mpr (Or.inl hass)).trans
              line01_eq_primeOfIrred.symm)] at hp
            fin_cases j
            · exact hpa (Or.inl hj)
            · exact hpa (Or.inr hj)
            · exact hj (hp 1 (zVar 2) (by simp [lnId, lineProj, zVar])
                (ihX _ _))
            · exact hj (hp 1 (zVar 3) (by simp [lnId, lineProj, zVar])
                (ihX _ _))
          · rw [hYh.trans (((primeOfIrred_eq_iff hh (irred_X_st 1)).mpr (Or.inl hass)).trans
              line02_eq_primeOfIrred.symm)] at hp
            fin_cases j
            · exact hpa (Or.inl hj)
            · exact hj (hp 1 (zVar 1) (by simp [lnId, lineProj, zVar])
                (ihX _ _))
            · exact hpa (Or.inr hj)
            · exact hj (hp 1 (zVar 3) (by simp [lnId, lineProj, zVar])
                (ihX _ _))
        have hord := hasDivOrder_primeOfIrred hh Y hYh (a := 1) (b := xi2) one_ne_zero hxn
          (r := (toFracR0 xi2)⁻¹) (by rw [map_one]; exact inv_mul_cancel₀ (fun h0 => hxn (congr_arg sVal (toFracR0_injective (h0.trans (map_zero _).symm)))))
        rwa [show stOrd h (1 : R0).1 = 0 from
            stOrd_eq_zero_of_not_dvd hh (hh.not_isUnit ∘ isUnit_iff_dvd_one.mpr),
          stOrd_eq_zero_of_not_dvd hh hnotX, sub_self] at hord
lemma representsWeil_cartierF1 : cF1.RepresentsWeil (single divC1inf 2) := representsWeil_cartierF_aux 1
lemma representsWeil_cartierF2 : cF2.RepresentsWeil (single divC2inf 2) := representsWeil_cartierF_aux 0
def stToPolyPoly : ST ≃ₐ[ℂ] ℂ[X][X] :=
  let fwd : ST →ₐ[ℂ] ℂ[X][X] := aeval ![pC pX, pX]
  let bwd : ℂ[X][X] →ₐ[ℂ] ST :=
    { (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom mC (mX 0))
        (mX 1)) with
      commutes' := fun c => by simp [Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq] }
  AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun P => by
      change fwd (bwd P) = P
      refine Polynomial.induction_on' P (fun a b ha hb => by rw [map_add, map_add, ha, hb])
        fun n p => ?_
      have hbp : ∀ q : ℂ[X], fwd (bwd (pC q)) = pC q := fun q => Polynomial.induction_on' q (fun a b ha hb => by simp only [map_add, ha, hb]) fun k c => by
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          change fwd (Polynomial.eval₂RingHom _ _ (pC (pC c * pX ^ k))) = _
          simp [fwd, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.algebraMap_eq]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, hbp p, map_pow]
      have hbX : fwd (bwd pX) = pX := by
        change fwd (Polynomial.eval₂RingHom _ _ pX) = _; simp [fwd]
      rw [hbX])
    (algHom_ext fun i => by
      change bwd (fwd (mX i)) = mX i
      fin_cases i <;> (change Polynomial.eval₂RingHom _ _ (fwd (mX _)) = _; simp [fwd]))
lemma stToPolyPoly_coeff (f : ST) (a b : ℕ) :
    ((stToPolyPoly f).coeff b).coeff a = f.coeff (eFF.symm ![a, b]) := by
  classical
  conv_lhs => rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have hm : ∀ e : Fin 2 →₀ ℕ, ∀ c : ℂ, stToPolyPoly (monomial e c) = pmon (e 1) (pmon (e 0) c) := fun e c => by
    change (aeval ![pC pX, pX] : ST →ₐ[ℂ] ℂ[X][X]) _ = _
    rw [aeval_monomial, pSup e (subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two]
    simp only [Fin.isValue, cons_val_zero, cons_val_one, ← Polynomial.C_pow]
    rw [show (algebraMap ℂ (ℂ[X][X])) c = pC (pC c) by
      simp [Polynomial.algebraMap_eq], ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  simp_rw [hm, Polynomial.coeff_monomial]
  set e₀ : Fin 2 →₀ ℕ := eFF.symm ![a, b]
  have hiff : ∀ e : Fin 2 →₀ ℕ, (e 1 = b ∧ e 0 = a) ↔ e = e₀ := fun e => ⟨fun ⟨h1, h0⟩ => Finsupp.ext fun i => by fin_cases i <;> simpa [e₀, efSymm], fun h => by subst h; exact ⟨rfl, rfl⟩⟩
  rw [sum_eq_single e₀ (fun e _ he => by
      by_cases h1 : e 1 = b
      · rw [if_pos h1, Polynomial.coeff_monomial, if_neg fun h0 => he ((hiff e).mp ⟨h1, h0⟩)]
      · rw [if_neg h1, Polynomial.coeff_zero])
    (fun hn => by simp [e₀, notMem_support_iff.mp hn])]
  simp [e₀]
lemma st_natDegree_stToPolyPoly {p : ST} (_hp : p ≠ 0) :
    (stToPolyPoly p).natDegree = p.degreeOf 1 := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => Polynomial.ext fun a => ?_
    rw [Polynomial.coeff_zero, stToPolyPoly_coeff]
    by_contra hnz
    have hle : (eFF.symm ![a, n] : Fin 2 →₀ ℕ) 1 ≤ p.degreeOf 1 := by
      rw [degreeOf_eq_sup]
      exact le_sup (f := fun x : Fin 2 →₀ ℕ => x 1) (mSup.mpr hnz)
    change n ≤ p.degreeOf 1 at hle; omega
  · rw [degreeOf_eq_sup]; refine sup_le fun e he => ?_
    refine le_natDegree_of_ne_zero fun h0 => mSup.mp he ?_
    have := (stToPolyPoly_coeff p (e 0) (e 1)).symm.trans (by rw [h0, Polynomial.coeff_zero])
    exact (show eFF.symm ![e 0, e 1] = e by
      ext j; fin_cases j <;> rfl) ▸ this
lemma st_degreeOf_swap (p : ST) :
    (rename (Equiv.swap (0 : Fin 2) 1) p).degreeOf 1 = p.degreeOf 0 := by
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hle : ∀ (q : ST) (i : Fin 2), (rename σ q).degreeOf i ≤ q.degreeOf (σ i) := fun q i => by
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    refine sup_le fun m hm => ?_
    have hm' : m.mapDomain σ ∈ q.support := by
      rw [mSup] at hm ⊢
      have h1 := coeff_rename_mapDomain (⇑σ) σ.injective q (m.mapDomain σ)
      have h2 : (m.mapDomain σ).mapDomain σ = m := by
        ext j; simp [σ, Finsupp.mapDomain_apply (Equiv.injective _)]
      rw [h2] at h1; exact h1 ▸ hm
    have hmv : (m.mapDomain σ) (σ i) = m i := Finsupp.mapDomain_apply σ.injective m i
    exact hmv ▸ le_sup (f := fun x : Fin 2 →₀ ℕ => x (σ i)) hm'
  refine le_antisymm (hle p 1) ?_
  have h2 := hle (rename σ p) 0
  rwa [rename_rename, show (σ : Fin 2 → Fin 2) ∘ σ = id by ext j; simp [σ],
    rename_id_apply] at h2
lemma st_degreeOf_mul {p q : ST} (hp : p ≠ 0) (hq : q ≠ 0) (i : Fin 2) :
    (p * q).degreeOf i = p.degreeOf i + q.degreeOf i := by
  have h1 : ∀ {a b : ST}, a ≠ 0 → b ≠ 0 → (a * b).degreeOf 1 = a.degreeOf 1 + b.degreeOf 1 := fun ha hb => by
      rw [← st_natDegree_stToPolyPoly (mul_ne_zero ha hb), map_mul, natDegree_mul (fun h => ha (stToPolyPoly.injective (h.trans (map_zero _).symm)))
          (fun h => hb (stToPolyPoly.injective (h.trans (map_zero _).symm))),
        st_natDegree_stToPolyPoly ha, st_natDegree_stToPolyPoly hb]
  fin_cases i
  · let sw := renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
    change (p * q).degreeOf 0 = p.degreeOf 0 + q.degreeOf 0
    rw [← st_degreeOf_swap (p * q), ← st_degreeOf_swap p, ← st_degreeOf_swap q]
    change (sw (p * q)).degreeOf 1 = (sw p).degreeOf 1 + (sw q).degreeOf 1
    rw [map_mul]
    exact h1 (fun h => hp (sw.injective (h.trans (map_zero _).symm)))
      (fun h => hq (sw.injective (h.trans (map_zero _).symm)))
  · exact h1 hp hq
open scoped Classical in
lemma exists_two_prime_cartier (Y : X0.PrimeDivisor) :
    ∃ (a b : ℤ) (r : X0.AmbientFrac) (hr : r ≠ 0) (hrat : X0.IsRatFunc r), (addCartier (prinCartier r hr hrat)
        (addCartier (zsmulCartier a cF1) (zsmulCartier b cF2))).RepresentsWeil
        (single Y 2) := by
  have hone : X0.IsRatFunc (1 : X0.AmbientFrac) := ⟨0, 1, 1, ih1 _ _, ih1 _ _, isPrime_IX.one_notMem, by simp⟩
  have hprin_one : (prinCartier 1 one_ne_zero hone).RepresentsWeil 0 := representsWeil_zero
  rcases (isPrimeDivisor_iff Y.1).mp Y.2 with h1 | h2 | ⟨h, hh, hYh⟩
  · have hYe : Y = divC1inf := sExt h1; subst hYe
    refine ⟨1, 0, 1, one_ne_zero, hone, ?_⟩
    simpa using representsWeil_add hprin_one
      (representsWeil_add (representsWeil_zsmul 1 representsWeil_cartierF1)
        (representsWeil_zsmul 0 representsWeil_cartierF2))
  · have hYe : Y = divC2inf := sExt h2; subst hYe
    refine ⟨0, 1, 1, one_ne_zero, hone, ?_⟩
    simpa using representsWeil_add hprin_one
      (representsWeil_add (representsWeil_zsmul 0 representsWeil_cartierF1)
        (representsWeil_zsmul 1 representsWeil_cartierF2))
  · have hth : Irreducible (tauST h) := (MulEquiv.irreducible_iff tauST.toRingEquiv.toMulEquiv).mpr hh
    have hdeg_tau : ∀ i : Fin 2, (tauST h).degreeOf i = h.degreeOf i := fun i => by
      have hle : ∀ p : ST, (tauST p).degreeOf i ≤ p.degreeOf i := fun p => by
        rw [degreeOf_eq_sup, degreeOf_eq_sup]
        refine sup_le fun e he => le_sup (f := fun x : Fin 2 →₀ ℕ => x i) ?_
        exact tauST_mem_support he
      exact le_antisymm (hle h) (by simpa [tauST_invol] using hle (tauST h))
    let g0 : R0 := ⟨h * tauST h, mul_tauST_mem_R0 h⟩
    have hg0nz : g0.1 ≠ 0 := mul_ne_zero hh.ne_zero hth.ne_zero
    have hg0_d1 : g0.1.degreeOf 1 = 2 * h.degreeOf 1 := by
      change (h * tauST h).degreeOf 1 = 2 * h.degreeOf 1
      rw [st_degreeOf_mul hh.ne_zero hth.ne_zero _, hdeg_tau 1, two_mul]
    have hg0_d0 : g0.1.degreeOf 0 = 2 * h.degreeOf 0 := by
      change (h * tauST h).degreeOf 0 = 2 * h.degreeOf 0
      rw [st_degreeOf_mul hh.ne_zero hth.ne_zero _, hdeg_tau 0, two_mul]
    let m : ℕ := if Associated h (tauST h) then 1 else 2
    let g : R0 := g0 ^ m
    have hgnz : g.1 ≠ 0 := pow_ne_zero m hg0nz
    have htfnz : toFracR0 g ≠ 0 := fun h0 => hgnz (congr_arg sVal (toFracR0_injective (h0.trans (map_zero _).symm)))
    have htfrat : X0.IsRatFunc (toFracR0 g) := (isRatFunc_iff_R0 _).mpr ⟨g, 1, Subtype.coe_ne_coe.mp one_ne_zero, by simp⟩
    let a : ℤ := (m : ℤ) * (h.degreeOf 1 : ℤ)
    let b : ℤ := (m : ℤ) * (h.degreeOf 0 : ℤ)
    have hWprin : (prinCartier (toFracR0 g) htfnz htfrat).RepresentsWeil
        (single Y 2 - a • single divC1inf 2 - b • single divC2inf 2) := by
      intro Z p _
      have hYne1 : Y ≠ divC1inf := fun he => z0_notMem_primeOfIrred hh (hYh ▸ congr_arg sVal he ▸
          by simp [divC1inf, lnId, lineProj, zVar])
      have hYne2 : Y ≠ divC2inf := fun he => z0_notMem_primeOfIrred hh (hYh ▸ congr_arg sVal he ▸
          by simp [divC2inf, lnId, lineProj, zVar])
      have h12 : divC1inf ≠ divC2inf := fun he =>
        (by simp [divC1inf, lnId, lineProj, zVar] : zVar 1 ∉ divC1inf.1)
          (congr_arg sVal he ▸ by simp [divC2inf, lnId, lineProj, zVar])
      rcases (isPrimeDivisor_iff Z.1).mp Z.2 with hz1 | hz2 | ⟨h', hh', hZh'⟩
      · have hZe : Z = divC1inf := sExt hz1; subst hZe
        have hval : (single Y (2 : ℤ) - a • single divC1inf (2 : ℤ) - b • single divC2inf (2 : ℤ)) divC1inf = -(g.1.degreeOf 1 : ℤ) := by
          simp only [coe_sub, coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, single_eq_of_ne (Ne.symm hYne1), single_eq_same, single_eq_of_ne h12, a]
          have hgd : g.1.degreeOf 1 = m * (2 * h.degreeOf 1) := by
            rcases (show m = 1 ∨ m = 2 by dsimp only [m]; split_ifs <;> simp) with hm | hm
            · change (g0.1 ^ m).degreeOf 1 = _; rw [hm, pow_one, one_mul, hg0_d1]
            · change (g0.1 ^ m).degreeOf 1 = _
              rw [hm, sq, st_degreeOf_mul hg0nz hg0nz 1, hg0_d1]; omega
          rw [hgd]; push_cast; ring
        rw [hval]
        exact flipR0_order 1 hgnz
      · have hZe : Z = divC2inf := sExt hz2; subst hZe
        have hval : (single Y (2 : ℤ) - a • single divC1inf (2 : ℤ) - b • single divC2inf (2 : ℤ)) divC2inf = -(g.1.degreeOf 0 : ℤ) := by
          simp only [coe_sub, coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, single_eq_of_ne (Ne.symm hYne2), single_eq_same, single_eq_of_ne h12.symm, b]
          have hgd : g.1.degreeOf 0 = m * (2 * h.degreeOf 0) := by
            rcases (show m = 1 ∨ m = 2 by dsimp only [m]; split_ifs <;> simp) with hm | hm
            · change (g0.1 ^ m).degreeOf 0 = _; rw [hm, pow_one, one_mul, hg0_d0]
            · change (g0.1 ^ m).degreeOf 0 = _
              rw [hm, sq, st_degreeOf_mul hg0nz hg0nz 0, hg0_d0]; omega
          rw [hgd]; push_cast; ring
        rw [hval]
        exact flipR0_order 0 hgnz
      · have hZne1 : Z ≠ divC1inf := fun he => z0_notMem_primeOfIrred hh' (hZh' ▸ congr_arg sVal he ▸
            by simp [divC1inf, lnId, lineProj, zVar])
        have hZne2 : Z ≠ divC2inf := fun he => z0_notMem_primeOfIrred hh' (hZh' ▸ congr_arg sVal he ▸
            by simp [divC2inf, lnId, lineProj, zVar])
        have hord := hasDivOrder_primeOfIrred hh' Z hZh' (a := g) (b := 1) hgnz one_ne_zero
          (r := toFracR0 g) (by rw [map_one, mul_one])
        rw [show stOrd h' (1 : R0).1 = 0 from
          stOrd_eq_zero_of_not_dvd hh' (hh'.not_isUnit ∘ isUnit_iff_dvd_one.mpr),
          Nat.cast_zero, sub_zero] at hord
        have hst_eq : (stOrd h' g.1 : ℤ) = (single Y 2 : X0.WeilDivisor) Z := by
          by_cases hZY : Z = Y
          · subst hZY; rw [single_eq_same]
            have hor := (primeOfIrred_eq_iff hh' hh).mp (hZh'.symm.trans hYh)
            have hord_g0 : stOrd h' g0.1 = if Associated h (tauST h) then 2 else 1 := by
              change stOrd h' (h * tauST h) = _
              rw [stOrd_mul hh' hh.ne_zero hth.ne_zero]
              have h_one : ∀ {p : ST}, Irreducible p → stOrd h' p = if Associated h' p then 1 else 0 := fun {p} hp => by
                split_ifs with ha
                · obtain ⟨u, hu⟩ := ha
                  exact stOrd_eq_of_factor hh' (q := u) (by rw [pow_one, hu])
                    fun hd => hh'.not_isUnit (isUnit_of_dvd_unit hd u.isUnit)
                · exact stOrd_eq_zero_of_not_dvd hh' fun hd => ha (hh'.associated_of_dvd hp hd)
              rw [h_one hh, h_one hth]
              by_cases hass : Associated h (tauST h)
              · have h1 : Associated h' h := hor.elim id fun h2 => h2.trans hass.symm
                have h2 : Associated h' (tauST h) := h1.trans hass
                simp [hass, h1, h2]
              · rcases hor with h1 | h2
                · have hn2 : ¬ Associated h' (tauST h) := fun h2 => hass (h1.symm.trans h2)
                  simp [hass, h1, hn2]
                · have hn1 : ¬ Associated h' h := fun h1 => hass (h1.symm.trans h2)
                  simp [hass, hn1, h2]
            rcases (show m = 1 ∨ m = 2 by dsimp only [m]; split_ifs <;> simp) with hm | hm
            · have hass : Associated h (tauST h) := by
                by_contra hn; simp [m, hn] at hm
              change ((stOrd h' (g0.1 ^ m) : ℕ) : ℤ) = 2
              rw [hm, pow_one, hord_g0, if_pos hass]; norm_num
            · have hnass : ¬ Associated h (tauST h) := by
                intro ha; simp [m, ha] at hm
              change ((stOrd h' (g0.1 ^ m) : ℕ) : ℤ) = 2
              rw [hm, sq, stOrd_mul hh' hg0nz hg0nz, hord_g0, if_neg hnass]; norm_num
          · rw [single_eq_of_ne hZY]
            have hnot : ¬ (Associated h' h ∨ Associated h' (tauST h)) := fun hor => hZY (sExt (hZh'.trans
                (((primeOfIrred_eq_iff hh' hh).mpr hor).trans hYh.symm)))
            have hnd : ¬ h' ∣ g.1 := fun hd => by
              rcases hh'.prime.dvd_or_dvd (hh'.prime.dvd_of_dvd_pow hd) with h1' | h2'
              · exact hnot (Or.inl (hh'.associated_of_dvd hh h1'))
              · exact hnot (Or.inr (hh'.associated_of_dvd hth h2'))
            rw [stOrd_eq_zero_of_not_dvd hh' hnd]; rfl
        have hval : (single Y (2 : ℤ) - a • single divC1inf (2 : ℤ) - b • single divC2inf (2 : ℤ)) Z = (stOrd h' g.1 : ℤ) := by
          simp [single_eq_of_ne hZne1, single_eq_of_ne hZne2, hst_eq]
        rwa [hval]
    refine ⟨a, b, toFracR0 g, htfnz, htfrat, ?_⟩
    have hsum := representsWeil_add hWprin
      (representsWeil_add (representsWeil_zsmul a representsWeil_cartierF1)
        (representsWeil_zsmul b representsWeil_cartierF2))
    convert hsum using 1
    ext Z; simp only [coe_add, coe_sub, coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma exists_two_weil_cartier (W : X0.WeilDivisor) :
    ∃ (a b : ℤ) (r : X0.AmbientFrac) (hr : r ≠ 0) (hrat : X0.IsRatFunc r), (addCartier (prinCartier r hr hrat)
        (addCartier (zsmulCartier a cF1) (zsmulCartier b cF2))).RepresentsWeil
        ((2 : ℤ) • W) := by
  classical
  refine Finsupp.induction W ?_ ?_
  · refine ⟨0, 0, 1, one_ne_zero, zeroCartier.isRat ⟨mkProjPt ![1, 0, 0, 0, 0] (by simp), ?_⟩, ?_⟩
    · intro d f hf hfh
      refine vanishesAt_of_eval hfh _ ?_
      exact span_induction (by rintro _ (rfl | rfl) <;> simp [Q1, Q2, zVar]) (by simp)
        (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun _ _ _ h2 => by simp [h2]) hf
    · have h0 := representsWeil_add representsWeil_zero
        (representsWeil_add (representsWeil_zsmul 0 representsWeil_cartierF1)
          (representsWeil_zsmul 0 representsWeil_cartierF2))
      have heq0 : (0 : X0.WeilDivisor) + ((0 : ℤ) • single divC1inf 2 + (0 : ℤ) • single divC2inf 2) = (2 : ℤ) • (0 : X0.WeilDivisor) := by simp
      exact heq0 ▸ h0
  · intro Y n W' hY _ ⟨a', b', r', hr', hrat', hrep'⟩
    obtain ⟨a₀, b₀, r₀, hr₀, hrat₀, hrep₀⟩ := exists_two_prime_cartier Y
    have hrn : r₀ ^ n ≠ 0 := zpow_ne_zero n hr₀
    have hratn : X0.IsRatFunc (r₀ ^ n) := by
      have hnat : ∀ k : ℕ, X0.IsRatFunc (r₀ ^ k) := fun k => by
        induction k with
        | zero => exact ⟨0, 1, 1, ih1 _ _, ih1 _ _, isPrime_IX.one_notMem, by simp⟩
        | succ k ih => rw [pow_succ]; exact isRatFunc_mul ih hrat₀
      cases n with
      | ofNat k => simpa using hnat k
      | negSucc k => rw [zpow_negSucc]; exact isRatFunc_inv (pow_ne_zero _ hr₀) (hnat (k + 1))
    refine ⟨n * a₀ + a', n * b₀ + b', r₀ ^ n * r', mul_ne_zero hrn hr', isRatFunc_mul hratn hrat', ?_⟩
    intro Z p hp
    have h1 := representsWeil_add (representsWeil_zsmul n hrep₀) hrep' Z p hp
    have hweq : (n • single Y (2 : ℤ) + (2 : ℤ) • W') Z = ((2 : ℤ) • (single Y n + W')) Z := by
      simp only [coe_add, coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, single_apply]
      split_ifs <;> ring
    have hzeq : ∀ (m : ℤ) (D : X0.CartierDivisor), (zsmulCartier m D).localEq p = D.localEq p ^ m := by
      have hnat : ∀ (k : ℕ) (D : X0.CartierDivisor), (nsmulCartier k D).localEq p = D.localEq p ^ k := fun k D => by
        induction k with
        | zero => rfl
        | succ k ih => change (nsmulCartier k D).localEq p * D.localEq p = _; rw [ih, pow_succ]
      intro m D; cases m with
      | ofNat k => simpa [zsmulCartier] using hnat k D
      | negSucc k =>
        change ((nsmulCartier (k + 1) D).localEq p)⁻¹ = _
        rw [hnat, zpow_negSucc]
    have hleq : (addCartier (prinCartier (r₀ ^ n * r') (mul_ne_zero hrn hr')
          (isRatFunc_mul hratn hrat'))
        (addCartier (zsmulCartier (n * a₀ + a') cF1)
          (zsmulCartier (n * b₀ + b') cF2))).localEq p =
        (addCartier (zsmulCartier n (addCartier (prinCartier r₀ hr₀ hrat₀)
          (addCartier (zsmulCartier a₀ cF1) (zsmulCartier b₀ cF2))))
          (addCartier (prinCartier r' hr' hrat')
            (addCartier (zsmulCartier a' cF1) (zsmulCartier b' cF2)))).localEq p := by
      simp only [addCartier, prinCartier, hzeq, mul_zpow, ← zpow_mul, zpow_add₀ (cF1.ne_zero p), zpow_add₀ (cF2.ne_zero p)]
      rw [mul_comm a₀ n, mul_comm b₀ n]; ring
    change X0.HasDivOrder Z _ _; rwa [hleq, ← hweq]
theorem isQFactorial_X0 : X0.IsQFactorial := ⟨isNormal_X0, hasDivOrder_exists, fun W => by
    obtain ⟨a, b, r, hr, hrat, hrep⟩ := exists_two_weil_cartier W
    exact ⟨2, _, by omega, hrep⟩⟩
lemma exists_zero_not_zero_of_irred_st {h g : ST} (hh : Irreducible h) (hnd : ¬ h ∣ g) :
    ∃ s₀ t₀ : ℂ, eval ![s₀, t₀] h = 0 ∧ eval ![s₀, t₀] g ≠ 0 := by
  have haux : ∀ (i : Fin 2) (h' g' : ST), Irreducible h' → 0 < h'.degreeOf i → ¬ h' ∣ g' → ∃ s₀ t₀ : ℂ, eval ![s₀, t₀] h' = 0 ∧ eval ![s₀, t₀] g' ≠ 0 := by
    intro i h' g' hh' hdi hnd'
    have hsw : ∀ (f₁ f₂ : ST), Irreducible f₁ → 0 < f₁.degreeOf 1 → ¬ f₁ ∣ f₂ → ∃ s₀ t₀ : ℂ, eval ![s₀, t₀] f₁ = 0 ∧ eval ![s₀, t₀] f₂ ≠ 0 := by
      intro f₁ f₂ hf₁ hd1 hnf
      let e := stToPolyPoly
      let P : ℂ[X][X] := e f₁
      let Q : ℂ[X][X] := e f₂
      have hPprim : P.IsPrimitive := by
        refine isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr => ?_
        obtain ⟨R, hR⟩ := hr
        have h1 : f₁ = e.symm (pC r) * e.symm R := by
          apply e.injective; simpa [map_mul] using hR
        rcases hf₁.isUnit_or_isUnit h1 with hu | hu
        · exact isUnit_iff_dvd_one.mpr (by
            obtain ⟨w, hw⟩ := isUnit_iff_dvd_one.mp (hu.map e.toRingHom)
            exact ⟨w.coeff 0, by simpa using congr_arg (fun p => p.coeff 0) hw⟩)
        · exfalso
          have hR0 : P.natDegree = 0 := by
            rw [hR, natDegree_C_mul (fun h0 => hf₁.ne_zero (by simp [h1, h0]))]
            exact natDegree_eq_zero_of_isUnit (isUnit_iff_dvd_one.mpr (let ⟨w, hw⟩ := isUnit_iff_dvd_one.mp hu; ⟨e w, by rw [show R = e (e.symm R) from (e.apply_symm_apply R).symm, ← map_mul, ← hw, map_one]⟩))
          have hpos : 0 < P.natDegree := by
            obtain ⟨m, hm, hm1⟩ := exists_mem_eq_sup _
              (support_nonempty.mpr hf₁.ne_zero) (fun x : Fin 2 →₀ ℕ => x 1)
            have hdm : m 1 = f₁.degreeOf 1 := by rw [degreeOf_eq_sup]; exact hm1.symm
            have hcnz : (P.coeff (m 1)).coeff (m 0) ≠ 0 := by
              rw [stToPolyPoly_coeff, show eFF.symm ![m 0, m 1] = m by
                ext j; fin_cases j <;> rfl]
              exact mSup.mp hm
            exact lt_of_lt_of_le (hdm ▸ hd1)
              (le_natDegree_of_ne_zero fun h0 => hcnz (by simp [h0]))
          omega
      let K := FractionRing ℂ[X]
      let PK : K[X] := P.map (algebraMap ℂ[X] K)
      let QK : K[X] := Q.map (algebraMap ℂ[X] K)
      have hPirr : Irreducible PK := (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hPprim).mp
          ((MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).mpr hf₁)
      have hndK : ¬ PK ∣ QK := fun hdK => hnf (by
        have hdP := (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (K := K)
          hPprim).mpr hdK
        obtain ⟨R, hR⟩ := hdP
        exact ⟨e.symm R, e.injective (by simpa [map_mul] using hR)⟩)
      have hcop : IsCoprime PK QK := by
        obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left PK QK
        obtain ⟨u, hu⟩ := (hPirr.isUnit_or_isUnit hq).resolve_right fun hqu => hndK ((show PK ∣ EuclideanDomain.gcd PK QK from ⟨(hqu.unit⁻¹ : (K[X])ˣ), by
            conv_rhs => rw [hq]; rw [mul_assoc]; simp⟩).trans (EuclideanDomain.gcd_dvd_right PK QK))
        exact ⟨(u⁻¹ : (K[X])ˣ) * EuclideanDomain.gcdA PK QK, (u⁻¹ : (K[X])ˣ) * EuclideanDomain.gcdB PK QK, by
            have hgab := hu.trans (EuclideanDomain.gcd_eq_gcd_ab PK QK)
            calc _ = (u⁻¹ : (K[X])ˣ) * (PK * EuclideanDomain.gcdA PK QK + QK * EuclideanDomain.gcdB PK QK) := by ring
              _ = 1 := by rw [← hgab]; exact Units.inv_mul u⟩
      obtain ⟨A, B, hAB⟩ := hcop
      have hclr : ∀ F : K[X], ∃ (D : ℂ[X]) (F₀ : ℂ[X][X]), D ≠ 0 ∧ pC (algebraMap ℂ[X] K D) * F = F₀.map (algebraMap ℂ[X] K) := fun F => by
        classical
        have hsurj : ∀ n : ℕ, ∃ (num : ℂ[X]) (den : nonZeroDivisors ℂ[X]), mk' K num den = F.coeff n := fun n => by
          obtain ⟨⟨a, b⟩, h⟩ := mk'_surjective (nonZeroDivisors ℂ[X]) (F.coeff n)
          exact ⟨a, b, h⟩
        choose num den hden using hsurj
        let D : ℂ[X] := F.support.prod fun n => (den n).1
        have hDnz : D ≠ 0 := prod_ne_zero_iff.mpr fun n _ => mem_nonZeroDivisors_iff_ne_zero.mp (den n).2
        let F₀ : ℂ[X][X] := F.support.sum fun n => pmon n (num n * (F.support.erase n).prod fun m => (den m).1)
        refine ⟨D, F₀, hDnz, Polynomial.ext fun n => ?_⟩
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
        simp only [F₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hn : n ∈ F.support
        · rw [sum_eq_single n (fun m _ hm => if_neg hm) (fun h => absurd hn h), if_pos rfl]
          have hDeq : D = (den n).1 * (F.support.erase n).prod fun m => (den m).1 := (mul_prod_erase F.support (fun m => (den m).1) hn).symm
          rw [hDeq, ← hden n, map_mul, map_mul, mul_right_comm, mk'_spec']
        · rw [sum_eq_zero fun m hm => if_neg (by rintro rfl; exact hn hm), Polynomial.notMem_support_iff.mp hn, mul_zero, map_zero]
      obtain ⟨DA, A₀, hDA, hA₀⟩ := hclr A
      obtain ⟨DB, B₀, hDB, hB₀⟩ := hclr B
      have hbez : (pC DB * A₀) * P + (pC DA * B₀) * Q = pC (DA * DB) := by
        apply Polynomial.map_injective _ (frInj ℂ[X] K)
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul]
        rw [← hA₀, ← hB₀]
        calc pC (algebraMap _ K DB) * (pC (algebraMap _ K DA) * A) * PK + pC (algebraMap _ K DA) * (pC (algebraMap _ K DB) * B) * QK
            = pC (algebraMap _ K DA * algebraMap _ K DB) * (A * PK + B * QK) := by
                simp only [Polynomial.C_mul]; ring
          _ = _ := by rw [hAB, mul_one, Polynomial.C_mul]
      have hPpos : 0 < P.natDegree := by
        obtain ⟨m, hm, hm1⟩ := exists_mem_eq_sup _
          (support_nonempty.mpr hf₁.ne_zero) (fun x : Fin 2 →₀ ℕ => x 1)
        have hdm : m 1 = f₁.degreeOf 1 := by rw [degreeOf_eq_sup]; exact hm1.symm
        exact lt_of_lt_of_le (hdm ▸ hd1) (le_natDegree_of_ne_zero fun h0 => mSup.mp hm (by
            have := (stToPolyPoly_coeff f₁ (m 0) (m 1)).symm.trans (by rw [h0, Polynomial.coeff_zero])
            rwa [show eFF.symm ![m 0, m 1] = m by ext j; fin_cases j <;> rfl] at this))
      have hbad : P.leadingCoeff * DA * DB ≠ 0 := mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr
          fun h0 => by simp [h0] at hPpos) hDA) hDB
      obtain ⟨s₀, hs₀⟩ := Infinite.exists_notMem_finset (P.leadingCoeff * DA * DB).roots.toFinset
      have hsnz : (P.leadingCoeff * DA * DB).eval s₀ ≠ 0 := fun h0 => hs₀ (Multiset.mem_toFinset.mpr ((mem_roots hbad).mpr h0))
      rw [Polynomial.eval_mul, Polynomial.eval_mul] at hsnz
      have hlc : P.leadingCoeff.eval s₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hsnz)
      have hDAs : DA.eval s₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hsnz)
      have hDBs : DB.eval s₀ ≠ 0 := right_ne_zero_of_mul hsnz
      let evs : ℂ[X] →+* ℂ := Polynomial.evalRingHom s₀
      have hPsdeg : (P.map evs).natDegree = P.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero evs hlc
      obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root (P.map evs) (by
        rw [degree_eq_natDegree fun h0 => by simp [h0] at hPsdeg; omega]
        exact_mod_cast (hPsdeg ▸ hPpos).ne')
      have hst_eval : ∀ w : ST, ((e w).map evs).eval t₀ = eval ![s₀, t₀] w := by
        intro w
        let φ₁ : ST →+* ℂ := (Polynomial.evalRingHom t₀).comp
          ((Polynomial.mapRingHom evs).comp e.toRingHom)
        have : φ₁ = eval ![s₀, t₀] := by
          apply ringHom_ext
          · intro c; simp [φ₁, e, stToPolyPoly, evs]
          · intro j; fin_cases j <;> simp [φ₁, e, stToPolyPoly, evs]
        exact DFunLike.congr_fun this w
      refine ⟨s₀, t₀, (hst_eval f₁).symm.trans ht₀, fun hQ0 => ?_⟩
      have h1 := congr_arg (fun R => (R.map evs).eval t₀) hbez
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, show (P.map evs).eval t₀ = 0 from ht₀,
        show (Q.map evs).eval t₀ = 0 from (hst_eval f₂).trans hQ0, mul_zero, add_zero] at h1
      exact mul_ne_zero hDAs hDBs (by simpa [evs] using h1.symm)
    fin_cases i
    · let sw : ST ≃ₐ[ℂ] ST := renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
      have hd1 : 0 < (sw h').degreeOf 1 := (st_degreeOf_swap h').symm ▸ hdi
      obtain ⟨s₀, t₀, h1, h2⟩ := hsw (sw h') (sw g')
        ((MulEquiv.irreducible_iff sw.toRingEquiv.toMulEquiv).mpr hh') hd1
        (fun ⟨r, hr⟩ => hnd' ⟨sw.symm r, sw.injective (by simpa [map_mul] using hr)⟩)
      have hev : ∀ w : ST, eval ![s₀, t₀] (sw w) = eval ![t₀, s₀] w := by
        intro w; simp only [sw, renameEquiv_apply, eval_rename]
        exact congr_arg (fun fn => eval fn w) (funext fun j => by fin_cases j <;> rfl)
      exact ⟨t₀, s₀, (hev h').symm.trans h1, fun h0 => h2 ((hev g').trans h0)⟩
    · exact hsw h' g' hh' hdi hnd'
  by_cases hd1 : 0 < h.degreeOf 1
  · exact haux 1 h g hh hd1 hnd
  · have hd0 : 0 < h.degreeOf 0 := by
      by_contra hn
      have htot : h.totalDegree = 0 := Nat.eq_zero_of_le_zero <| sup_le fun m hm => by
        have h0 : m 0 ≤ h.degreeOf 0 := by
          rw [degreeOf_eq_sup]; exact le_sup (f := fun x : Fin 2 →₀ ℕ => x 0) hm
        have h1 : m 1 ≤ h.degreeOf 1 := by
          rw [degreeOf_eq_sup]; exact le_sup (f := fun x : Fin 2 →₀ ℕ => x 1) hm
        rw [sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; omega
      have hc := totalDegree_eq_zero_iff_eq_C.mp htot
      exact hh.not_isUnit (hc.symm ▸ (Ne.isUnit fun h0 => hh.ne_zero (by rw [hc, h0, map_zero])).map mC)
    exact haux 0 h g hh hd0 hnd
def mkPtU0 (s₀ t₀ : ℂ) : X0.carrier := ⟨mkProjPt (![1, t₀ ^ 2, s₀ ^ 2, s₀ ^ 2 * t₀ ^ 2, s₀ * t₀] : Fin 5 → ℂ)
      (fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin 5))),
    fun _ f hf hfh => vanishesAt_of_eval hfh _ <| span_induction
        (by rintro _ (rfl | rfl) <;> (simp [Q1, Q2, zVar]; ring)) (by simp)
        (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun _ _ _ h2 => by simp [h2]) hf⟩
lemma eval_mkPtU0 (s₀ t₀ : ℂ) (f : P4) :
    eval ![1, t₀ ^ 2, s₀ ^ 2, s₀ ^ 2 * t₀ ^ 2, s₀ * t₀] f = eval ![s₀, t₀] (hom0 f) := by
  have heq : (eval ![s₀, t₀]).comp hom0.toRingHom = eval ![1, t₀ ^ 2, s₀ ^ 2, s₀ ^ 2 * t₀ ^ 2, s₀ * t₀] := by
    apply ringHom_ext
    · intro c; simp
    · intro j; fin_cases j <;> simp [hom0]
  exact (DFunLike.congr_fun heq f).symm
lemma mkPtU0_mem_chartU0 (s₀ t₀ : ℂ) : mkPtU0 s₀ t₀ ∈ chartU 0 := fun hv => by
  have h0 := (van_iff (ihX ℂ (0 : Fin 5)) (mkPtU0 s₀ t₀).1).mp hv
  obtain ⟨u, hu⟩ := (mk_eq_mk_iff ℂ _ _ _ _).mp (mkPtU0 s₀ t₀).1.mk_rep
  have h1 : (mkPtU0 s₀ t₀).1.rep 0 ≠ 0 := by
    have := congr_fun hu 0; simp [Units.smul_def] at this; rw [← this]; exact u.ne_zero
  exact h1 (by simpa [zVar] using h0)
lemma exists_pt_on_divisor_not_vanish {P : Ideal P4} (hP : X0.IsPrimeDivisorIdeal P)
    {d : ℕ} {g : P4} (hgh : g.IsHomogeneous d) (hg : g ∉ P) :
    ∃ p : X0.carrier, p.1 ∈ projZeroLocus P ∧ ¬ vanishesAt g p.1 := by
  have hline_case : ∀ (a b : Fin 5) (hne : a ≠ b), IX ≤ lnId a b → g ∉ lnId a b → ∃ p : X0.carrier, p.1 ∈ projZeroLocus (lnId a b) ∧ ¬ vanishesAt g p.1 := by
    intro a b hne hIX hgL
    have hnz : lineProj a b g ≠ 0 := hgL
    obtain ⟨u, v, huv⟩ : ∃ u v : ℂ, eval ![u, v] (lineProj a b g) ≠ 0 := by
      let ev1 : ST →+* ℂ[X] := eval₂Hom pC ![pX, 1]
      by_cases h1 : ev1 (lineProj a b g) = 0
      · -- Homogeneous polynomial vanishing on `v = 1` is `0` unless `d = 0`, wait: `lineProj a b g`
        have hhom : (lineProj a b g).IsHomogeneous d := by
          rw [g.as_sum, map_sum]
          refine isHomog_sum fun m hm => ?_
          have hmd : ∑ i : Fin 5, m i = d := by
            simpa [weight_apply, sum_fintype] using
              hgh (mSup.mp hm)
          rw [lineProj_monomial]
          by_cases hsupp : ∀ i : Fin 5, i ≠ a → i ≠ b → m i = 0
          · have hma : d = m a + m b := by
              rw [← hmd, ← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ b⟩), sum_eq_zero fun i hi => by
                  simp only [mem_erase] at hi; exact hsupp i hi.2.1 hi.1, add_zero]
            have hpr : (m.prod fun i k => lineProj a b (mX i) ^ k) = mX 0 ^ m a * mX 1 ^ m b := by
              rw [pSup m (s := ({a, b} : Finset (Fin 5))) (fun i hi => by
                simp only [mem_insert, mem_singleton]
                by_contra hni; push Not at hni
                exact Finsupp.mem_support_iff.mp hi (hsupp i hni.1 hni.2))
                _ (fun _ _ => pow_zero _), prod_pair hne]
              simp [lineProj, hne.symm]
            rw [hpr, hma]
            simpa using (ihC (Fin 2) (g.coeff m)).mul
              (((ihX ℂ (0 : Fin 2)).pow (m a)).mul
                ((ihX ℂ (1 : Fin 2)).pow (m b)))
          · push Not at hsupp; obtain ⟨i, hia, hib, hmi⟩ := hsupp
            have h0 : (m.prod fun j k => lineProj a b (mX j) ^ k) = 0 := prod_eq_zero (Finsupp.mem_support_iff.mpr hmi)
                (by simp [lineProj, hia, hib, zero_pow hmi])
            rw [h0, mul_zero]; exact ih0 _ _ _
        exfalso; apply hnz; ext m
        rw [coeff_zero]; by_contra hcm
        have hmd : m 0 + m 1 = d := by
          simpa [weight_apply, sum_fintype, Fin.sum_univ_two] using hhom hcm
        have hc0 := congr_arg (fun p => p.coeff (m 0)) h1
        rw [(lineProj a b g).as_sum, map_sum, Polynomial.finsetSum_coeff] at hc0
        have hev_m : ∀ k : Fin 2 →₀ ℕ, ∀ c : ℂ, ev1 (monomial k c) = pmon (k 0) c := fun k c => by
          change (aeval ![pX, (1 : ℂ[X])]) (monomial k c) = _
          rw [aeval_monomial, Polynomial.algebraMap_eq]
          rw [pSup _ (subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two]
          simp [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [hev_m, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc0
        rw [sum_eq_single m (fun k hk hkm => if_neg fun h0 => hkm (by
          have hkd : k 0 + k 1 = d := by
            simpa [weight_apply, sum_fintype, Fin.sum_univ_two] using
              hhom (mSup.mp hk)
          ext j; fin_cases j <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h0 ⊢; omega)))
          (fun hn => absurd (mSup.mpr hcm) hn), if_pos rfl] at hc0
        exact hcm hc0
      · obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (ev1 (lineProj a b g)).roots.toFinset
        refine ⟨u, 1, fun h0 => hu (Multiset.mem_toFinset.mpr
          ((mem_roots h1).mpr ?_))⟩
        have heq : (Polynomial.evalRingHom u).comp ev1 = eval ![u, 1] := by
          apply ringHom_ext
          · intro c; simp [ev1]
          · intro j; fin_cases j <;> simp [ev1]
        exact (DFunLike.congr_fun heq (lineProj a b g)).trans h0
    let w : Fin 5 → ℂ := if u = 0 ∧ v = 0 then (fun i => if i = a then 1 else 0)
      else (fun i => if i = a then u else if i = b then v else 0)
    have hwnz : w ≠ 0 := by
      intro h0; dsimp only [w] at h0; split_ifs at h0 with h00
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 a)
      · exact h00 ⟨by simpa using congr_fun h0 a, by simpa [hne.symm] using congr_fun h0 b⟩
    have hw_eval : ∀ f : P4, eval w f = eval (if u = 0 ∧ v = 0 then ![1, 0] else ![u, v]) (lineProj a b f) := by
      intro f
      have heq : (eval (if u = 0 ∧ v = 0 then ![1, 0] else ![u, v])).comp
          (lineProj a b).toRingHom = eval w := by
        apply ringHom_ext
        · intro c; simp
        · intro j
          simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lineProj, aeval_X, eval_X, w]
          split_ifs <;> simp_all
      exact (DFunLike.congr_fun heq f).symm
    have hL : mkProjPt w hwnz ∈ projZeroLocus (lnId a b) := fun k f hf hfh => vanishesAt_of_eval hfh hwnz (by rw [hw_eval, show lineProj a b f = 0 from hf, map_zero])
    refine ⟨⟨mkProjPt w hwnz, fun k f hf hfh => hL k f (hIX hf) hfh⟩, hL, fun hv => ?_⟩
    have hgv := hv w hwnz rfl; rw [hw_eval] at hgv
    split_ifs at hgv with h00
    · obtain ⟨rfl, rfl⟩ := h00
      have hd0 : d = 0 := by
        by_contra hdn; apply huv
        rw [show eval ![0, 0] (lineProj a b g) = eval (0 : Fin 5 → ℂ) g by
            have heq : (eval ![0, 0]).comp (lineProj a b).toRingHom = eval 0 := by
              apply ringHom_ext
              · intro c; simp
              · intro j; simp [lineProj]; split_ifs <;> simp
            exact DFunLike.congr_fun heq g, g.as_sum, map_sum]
        refine sum_eq_zero fun m hm => ?_
        have hmd : ∑ i : Fin 5, m i = d := by
          simpa [weight_apply, sum_fintype] using
            hgh (mSup.mp hm)
        obtain ⟨i, hi⟩ : ∃ i : Fin 5, m i ≠ 0 := by
          by_contra hall; push Not at hall; simp [hall] at hmd; exact hdn hmd.symm
        rw [eval_monomial]
        exact mul_eq_zero_of_right _ (prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
          (zero_pow hi))
      subst hd0
      have hlg0 : g = mC (g.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (by rw [totalDegree]; refine sup_le fun m hm => Nat.le_zero.mpr (by simpa [weight_apply, sum_fintype] using hgh (mSup.mp hm))))
      exact hnz (by rw [hlg0] at hgv ⊢; simp [lineProj] at hgv ⊢; exact hgv)
    · exact huv hgv
  rcases (isPrimeDivisor_iff P).mp hP with rfl | rfl | ⟨h, hh, rfl⟩
  · exact hline_case 1 3 (Fin.ne_of_val_ne (by omega)) IX_le_line13 hg
  · exact hline_case 2 3 (Fin.ne_of_val_ne (by omega)) IX_le_line23 hg
  · have hnd : ¬ h ∣ hom0 g := fun hd => hg fun k => by
      by_cases hk : k = d
      · subst hk; rwa [(hc_self hgh)]
      · rw [homComp_ne hgh (Ne.symm hk), map_zero]; exact dvd_zero h
    obtain ⟨s₀, t₀, hh0, hg0⟩ := exists_zero_not_zero_of_irred_st hh hnd
    refine ⟨mkPtU0 s₀ t₀, fun k f hf hfh => vanishesAt_of_eval hfh _ ?_, fun hv => hg0 ?_⟩
    · rw [eval_mkPtU0]; obtain ⟨q, hq⟩ := hf k
      rw [(hc_self hfh)] at hq; rw [hq, map_mul, hh0, zero_mul]
    · rw [← eval_mkPtU0]; exact hv _ _ rfl
lemma exists_open_nonvanish {U : Set X0.carrier} (hU : X0.IsZariskiOpen U)
    {p : X0.carrier} (hp : p ∈ U) :
    ∃ (d : ℕ) (f : P4), f.IsHomogeneous d ∧ ¬ vanishesAt f p.1 ∧ ∀ q : X0.carrier, ¬ vanishesAt f q.1 → q ∈ U := by
  obtain ⟨I, hIh, hUI⟩ := hU
  have hp' : p.1 ∉ projZeroLocus I := fun h => ((Set.ext_iff.mp hUI p).mpr h) hp
  simp only [projZeroLocus, Set.mem_ofPred, not_forall] at hp'
  obtain ⟨d, f, hfI, hfh, hnv⟩ := hp'
  exact ⟨d, f, hfh, hnv, fun q hq => by_contra fun hqn => hq (((Set.ext_iff.mp hUI q).mp hqn) d f hfI hfh)⟩
lemma exists_representsWeil (D : X0.CartierDivisor) :
    ∃ W : X0.WeilDivisor, D.RepresentsWeil W := by
  classical
  have hpt : ∀ Y : X0.PrimeDivisor, ∃ p : X0.carrier, p.1 ∈ projZeroLocus Y.1 := fun Y => by
    obtain ⟨p, hp, _⟩ := exists_pt_on_divisor_not_vanish Y.2
      (ih1 (Fin 5) ℂ) Y.2.1.2.1.one_notMem
    exact ⟨p, hp⟩
  have hindep : ∀ (Y : X0.PrimeDivisor) (p₁ p₂ : X0.carrier) (m₁ m₂ : ℤ), p₁.1 ∈ projZeroLocus Y.1 → p₂.1 ∈ projZeroLocus Y.1 → X0.HasDivOrder Y (D.localEq p₁) m₁ → X0.HasDivOrder Y (D.localEq p₂) m₂ → m₁ = m₂ := by
    intro Y p₁ p₂ m₁ m₂ hp₁ hp₂ hm₁ hm₂
    obtain ⟨U₁, hU₁, hpU₁, hc₁⟩ := D.compat p₁
    obtain ⟨U₂, hU₂, hpU₂, hc₂⟩ := D.compat p₂
    obtain ⟨d₁, f₁, hf₁, hnv₁, hsub₁⟩ := exists_open_nonvanish hU₁ hpU₁
    obtain ⟨d₂, f₂, hf₂, hnv₂, hsub₂⟩ := exists_open_nonvanish hU₂ hpU₂
    have hnot : f₁ * f₂ ∉ Y.1 := fun hm => (Y.2.1.2.1.mem_or_mem hm).elim (fun h1 => hnv₁ (hp₁ d₁ f₁ h1 hf₁))
        (fun h2 => hnv₂ (hp₂ d₂ f₂ h2 hf₂))
    obtain ⟨q, hqY, hqnv⟩ := exists_pt_on_divisor_not_vanish Y.2 (hf₁.mul hf₂) hnot
    have hq1 : q ∈ U₁ := hsub₁ q fun hv => hqnv ((van_iff (hf₁.mul hf₂) q.1).mpr
      (by rw [map_mul, (van_iff hf₁ q.1).mp hv, zero_mul]))
    have hq2 : q ∈ U₂ := hsub₂ q fun hv => hqnv ((van_iff (hf₁.mul hf₂) q.1).mpr
      (by rw [map_mul, (van_iff hf₂ q.1).mp hv, mul_zero]))
    have ho1 : X0.HasDivOrder Y (D.localEq q) m₁ := by
      simpa [inv_mul_cancel_right₀ (D.ne_zero p₁)] using
        hasDivOrder_mul (hasDivOrder_of_isUnitAt hqY (hc₁ q hq1)) hm₁
    have ho2 : X0.HasDivOrder Y (D.localEq q) m₂ := by
      simpa [inv_mul_cancel_right₀ (D.ne_zero p₂)] using
        hasDivOrder_mul (hasDivOrder_of_isUnitAt hqY (hc₂ q hq2)) hm₂
    exact hasDivOrder_unique ho1 ho2
  let ordFn : X0.PrimeDivisor → ℤ := fun Y =>
    let p := choose (hpt Y)
    choose (hasDivOrder_exists Y (D.localEq p) (D.ne_zero p) (D.isRat p))
  have hord : ∀ (Y : X0.PrimeDivisor) (p : X0.carrier), p.1 ∈ projZeroLocus Y.1 → X0.HasDivOrder Y (D.localEq p) (ordFn Y) := by
    intro Y p hp
    let pY := choose (hpt Y)
    have hpY : pY.1 ∈ projZeroLocus Y.1 := choose_spec (hpt Y)
    have hoY : X0.HasDivOrder Y (D.localEq pY) (ordFn Y) := choose_spec (hasDivOrder_exists Y (D.localEq pY) (D.ne_zero pY) (D.isRat pY))
    obtain ⟨m, hm⟩ := hasDivOrder_exists Y (D.localEq p) (D.ne_zero p) (D.isRat p)
    rwa [hindep Y p pY m (ordFn Y) hp hpY hm hoY] at hm
  let p₀ : X0.carrier := mkPtU0 0 0
  obtain ⟨U₀, hU₀, hpU₀, hc₀⟩ := D.compat p₀
  obtain ⟨d₀, f₀, hf₀h, hnv₀, hsub₀⟩ := exists_open_nonvanish hU₀ hpU₀
  have hg₀nz : hom0 f₀ ≠ 0 := fun h0 => hnv₀ (vanishesAt_of_eval hf₀h _ (by rw [eval_mkPtU0, h0, map_zero]))
  obtain ⟨a₀, b₀, hb₀nz, hr₀ab⟩ := (isRatFunc_iff_R0 (D.localEq p₀)).mp (D.isRat p₀)
  have ha₀nz : a₀.1 ≠ 0 := fun h0 => D.ne_zero p₀ <| (mul_eq_zero.mp
    (hr₀ab.trans (by rw [show a₀ = 0 from sExt h0, map_zero]))).resolve_right fun hb0 => hb₀nz (toFracR0_injective (hb0.trans (map_zero _).symm))
  let big : ST := hom0 f₀ * a₀.1 * b₀.1
  have hbignz : big ≠ 0 := mul_ne_zero (mul_ne_zero hg₀nz ha₀nz) (fun h0 => hb₀nz (sExt h0))
  classical
  obtain ⟨bfacs, hbf_pr, hbf_ass⟩ := exists_prime_factors big hbignz
  let S : Finset X0.PrimeDivisor := insert divC1inf <| insert divC2inf <| bfacs.toFinset.biUnion fun h => if hh : Irreducible h then
          {⟨pIrred h, (isPrimeDivisor_iff _).mpr (Or.inr (Or.inr ⟨h, hh, rfl⟩))⟩}
        else ∅
  have hsupp : ∀ Y : X0.PrimeDivisor, ordFn Y ≠ 0 → Y ∈ S := by
    intro Y hne
    rcases (isPrimeDivisor_iff Y.1).mp Y.2 with h1 | h2 | ⟨h, hh, hYh⟩
    · exact mem_insert.mpr (Or.inl (sExt h1))
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (sExt h2))))
    · have hdvd : h ∣ big := by
        by_cases hfY : f₀ ∈ Y.1
        · have : h ∣ hom0 f₀ := by rw [hYh] at hfY; simpa [(hc_self hf₀h)] using hfY d₀
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _
        · obtain ⟨q, hqY, hqnv⟩ := exists_pt_on_divisor_not_vanish Y.2 hf₀h hfY
          have hqU : q ∈ U₀ := hsub₀ q hqnv
          have ho1 := hord Y q hqY
          have ho0 := hasDivOrder_primeOfIrred hh Y hYh ha₀nz (fun h0 => hb₀nz (sExt h0))
            hr₀ab
          have hoq : X0.HasDivOrder Y (D.localEq q)
              ((stOrd h a₀.1 : ℤ) - (stOrd h b₀.1 : ℤ)) := by
            simpa [inv_mul_cancel_right₀ (D.ne_zero p₀)] using
              hasDivOrder_mul (hasDivOrder_of_isUnitAt hqY (hc₀ q hqU)) ho0
          have heq := hasDivOrder_unique ho1 hoq
          by_contra hnd
          have hna : ¬ h ∣ a₀.1 := fun hd => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
          have hnb : ¬ h ∣ b₀.1 := fun hd => hnd (dvd_mul_of_dvd_right hd _)
          rw [stOrd_eq_zero_of_not_dvd hh hna, stOrd_eq_zero_of_not_dvd hh hnb, sub_self] at heq
          exact hne heq
      obtain ⟨h', hh'mem, hdh'⟩ := hh.prime.exists_mem_multiset_dvd
        (hbf_ass.symm.dvd_iff_dvd_right.mp hdvd)
      have hh' : Irreducible h' := (hbf_pr h' hh'mem).irreducible
      have hass : Associated h h' := hh.associated_of_dvd hh' hdh'
      refine mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
        (Finset.mem_biUnion.mpr ⟨h', Multiset.mem_toFinset.mpr hh'mem, ?_⟩))))
      rw [dif_pos hh', mem_singleton]
      exact sExt (hYh.trans ((primeOfIrred_eq_iff hh hh').mpr (Or.inl hass)))
  refine ⟨Finsupp.onFinset S ordFn hsupp, fun Y p hp => ?_⟩
  simpa [Finsupp.onFinset_apply] using hord Y p hp
lemma isUnitAt_of_representsWeil_zero {E : X0.CartierDivisor} (hE : E.RepresentsWeil 0)
    (p : X0.carrier) : X0.IsUnitAt p (E.localEq p) := by
  have hU0 : ∀ (q : X0.carrier) (r : X0.AmbientFrac), q ∈ chartU 0 → r ≠ 0 → X0.IsRatFunc r → (∀ Y : X0.PrimeDivisor, q.1 ∈ projZeroLocus Y.1 → X0.HasDivOrder Y r 0) → X0.IsUnitAt q r := by
    intro q r hq hr hrat hall
    obtain ⟨s₀, t₀, hst_ev⟩ := exists_st_of_mem_chartU0 hq
    obtain ⟨a, b, hbnz, hrab⟩ := (isRatFunc_iff_R0 r).mp hrat
    have hanz : a.1 ≠ 0 := fun h0 => hr <| (mul_eq_zero.mp
      (hrab.trans (by rw [show a = 0 from sExt h0, map_zero]))).resolve_right fun hb0 => hbnz (toFracR0_injective (hb0.trans (map_zero _).symm))
    have hb1nz : b.1 ≠ 0 := fun h0 => hbnz (sExt h0)
    have hord_eq : ∀ h : ST, Irreducible h → eval ![s₀, t₀] h = 0 → stOrd h a.1 = stOrd h b.1 := by
      intro h hh hh0
      let Y : X0.PrimeDivisor := ⟨pIrred h, (isPrimeDivisor_iff _).mpr (Or.inr (Or.inr ⟨h, hh, rfl⟩))⟩
      have hqY : q.1 ∈ projZeroLocus Y.1 := fun k f hf hfh => by
        obtain ⟨w, hw⟩ := hf k
        rw [(hc_self hfh)] at hw
        exact (hst_ev hfh).mpr (by rw [hw, map_mul, hh0, zero_mul])
      have ho := hasDivOrder_unique (hasDivOrder_primeOfIrred hh Y rfl hanz hb1nz hrab)
        (hall Y hqY)
      omega
    classical
    let _ : GCDMonoid ST := toGCDMonoid ST
    let d : ST := GCDMonoid.gcd a.1 b.1
    have hdnz : d ≠ 0 := fun h0 => hanz (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_left a.1 b.1))
    obtain ⟨num, hnum⟩ := GCDMonoid.gcd_dvd_left a.1 b.1
    obtain ⟨den, hden⟩ := GCDMonoid.gcd_dvd_right a.1 b.1
    have hnumnz : num ≠ 0 := fun h0 => hanz (hnum.trans (by rw [h0, mul_zero]))
    have hdennz : den ≠ 0 := fun h0 => hb1nz (hden.trans (by rw [h0, mul_zero]))
    have hnodvd : ∀ h : ST, Irreducible h → ¬ (h ∣ num ∧ h ∣ den) := by
      rintro h hh ⟨hn, hm⟩
      have hd1 : d * h ∣ a.1 := by obtain ⟨x, rfl⟩ := hn; exact ⟨x, by rw [hnum]; ring⟩
      have hd2 : d * h ∣ b.1 := by obtain ⟨y, rfl⟩ := hm; exact ⟨y, by rw [hden]; ring⟩
      obtain ⟨w, hw⟩ := GCDMonoid.dvd_gcd hd1 hd2
      have : h * w = 1 := mul_left_cancel₀ hdnz (by
        rw [← mul_assoc, ← hw, mul_one])
      exact hh.not_isUnit (IsUnit.of_mul_eq_one w this)
    have hnonvan : ∀ x : ST, (x = num ∨ x = den) → eval ![s₀, t₀] x ≠ 0 ∧ eval ![s₀, t₀] (tauST x) ≠ 0 := by
      intro x hx
      have hxnz : x ≠ 0 := hx.elim (· ▸ hnumnz) (· ▸ hdennz)
      have hcheck : ∀ y : ST, y ≠ 0 → eval ![s₀, t₀] y = 0 → ∃ h : ST, Irreducible h ∧ h ∣ y ∧ eval ![s₀, t₀] h = 0 := by
        intro y hy hy0
        have hnu : ¬ IsUnit y := fun hu => by
          have := (hu.map (eval ![s₀, t₀])).ne_zero; exact this hy0
        obtain ⟨yfs, hyfs_pr, u, hprod⟩ := exists_prime_factors y hy
        have hev := congr_arg (eval ![s₀, t₀]) hprod
        rw [hy0, map_mul] at hev
        have hp0 := (mul_eq_zero.mp hev).resolve_right
          (u.isUnit.map (eval ![s₀, t₀])).ne_zero
        rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hp0
        obtain ⟨h, hhmem, hh0⟩ := hp0
        exact ⟨h, (hyfs_pr h hhmem).irreducible, (Multiset.dvd_prod hhmem).trans ⟨u, hprod.symm⟩, hh0⟩
      have hcontra : ∀ h : ST, Irreducible h → h ∣ x → stOrd h a.1 ≠ stOrd h b.1 := by
        intro h hh hdx
        rw [show stOrd h a.1 = stOrd h (d * num) from congr_arg _ hnum,
          show stOrd h b.1 = stOrd h (d * den) from congr_arg _ hden,
          stOrd_mul hh hdnz hnumnz, stOrd_mul hh hdnz hdennz]
        rcases hx with hx' | hx'
        · subst hx'
          have h0 := stOrd_eq_zero_of_not_dvd hh fun hd => hnodvd h hh ⟨hdx, hd⟩
          have hpos : 0 < stOrd h x := Nat.pos_of_ne_zero fun hz => by
            obtain ⟨w, hw, hnw⟩ := pow_stOrd_factor hh hnumnz
            rw [hz, pow_zero, one_mul] at hw; exact hnw (hw ▸ hdx)
          omega
        · subst hx'
          have h0 := stOrd_eq_zero_of_not_dvd hh fun hd => hnodvd h hh ⟨hd, hdx⟩
          have hpos : 0 < stOrd h x := Nat.pos_of_ne_zero fun hz => by
            obtain ⟨w, hw, hnw⟩ := pow_stOrd_factor hh hdennz
            rw [hz, pow_zero, one_mul] at hw; exact hnw (hw ▸ hdx)
          omega
      refine ⟨fun h0 => ?_, fun h0 => ?_⟩
      · obtain ⟨h, hh, hdx, hh0⟩ := hcheck x hxnz h0
        exact hcontra h hh hdx (hord_eq h hh hh0)
      · obtain ⟨h, hh, hdx, hh0⟩ := hcheck (tauST x)
          (fun hz => hxnz (tauST.injective (hz.trans (map_zero _).symm))) h0
        have hth : Irreducible (tauST h) := (MulEquiv.irreducible_iff tauST.toRingEquiv.toMulEquiv).mpr hh
        have hdtx : tauST h ∣ x := by
          obtain ⟨w, hw⟩ := hdx; exact ⟨tauST w, by simpa [tauST_invol] using congr_arg tauST hw⟩
        have heq_t : stOrd (tauST h) a.1 = stOrd (tauST h) b.1 := by
          have ha' := stOrd_tauST hh hanz; rw [(mem_R0_iff a.1).mp a.2] at ha'
          have hb' := stOrd_tauST hh hb1nz; rw [(mem_R0_iff b.1).mp b.2] at hb'
          rw [ha', hb', hord_eq h hh hh0]
        exact hcontra (tauST h) hth hdtx heq_t
    have hdt : tauST d ∣ d := GCDMonoid.dvd_gcd
      ⟨tauST num, by have := congr_arg tauST hnum; rwa [(mem_R0_iff a.1).mp a.2, map_mul] at this⟩
      ⟨tauST den, by have := congr_arg tauST hden; rwa [(mem_R0_iff b.1).mp b.2, map_mul] at this⟩
    have hda : d ∣ tauST d := by
      obtain ⟨w, hw⟩ := hdt; exact ⟨tauST w, by have := congr_arg tauST hw; rwa [map_mul, tauST_invol] at this⟩
    have hass_d : Associated d (tauST d) := associated_of_dvd_dvd hda (by
      obtain ⟨w, hw⟩ := hda; exact ⟨tauST w, by simpa [tauST_invol] using congr_arg tauST hw⟩)
    obtain ⟨u, hu⟩ := hass_d
    have hudeg : (u : ST).totalDegree = 0 := by
      have h1 := congr_arg totalDegree hu
      rw [st_totalDegree_mul hdnz u.ne_zero] at h1
      have hle : ∀ w : ST, (tauST w).totalDegree ≤ w.totalDegree := fun w => by
        rw [totalDegree]
        refine sup_le fun m hm => ?_
        have hmw : m ∈ w.support := by
          rw [mSup] at hm ⊢; rw [tauST_coeff] at hm
          exact fun h0 => hm (by simp [h0])
        exact le_totalDegree hmw
      have := le_antisymm (hle d) (by simpa [tauST_invol] using hle (tauST d))
      omega
    set c : ℂ := (u : ST).coeff 0
    have hc : (u : ST) = mC c := totalDegree_eq_zero_iff_eq_C.mp hudeg
    have htd : tauST d = d * mC c := by rw [← hu, hc]
    have hc2 : c ^ 2 = 1 := by
      have h2 := congr_arg tauST htd
      rw [tauST_invol, map_mul, htd, show tauST (mC c) = mC c from
        tauST.commutes c, mul_assoc, ← map_mul, ← sq] at h2
      have h2' : d * mC (c ^ 2) = d * mC 1 := by
        rw [map_one, mul_one]; exact h2.symm
      exact MvPolynomial.C_injective (Fin 2) ℂ (mul_left_cancel₀ hdnz h2')
    have htnum : tauST num = num * mC c := mul_left_cancel₀ hdnz <| by
      have h1 := congr_arg tauST hnum
      rw [(mem_R0_iff a.1).mp a.2, map_mul, htd] at h1; conv_lhs at h1 => rw [hnum]
      have h2 : d * (num * mC c) = d * tauST num := by
        calc d * (num * mC c) = (d * num) * mC c := by ring
          _ = (d * mC c * tauST num) * mC c := by rw [h1]
          _ = d * tauST num * mC (c ^ 2) := by rw [map_pow]; ring
          _ = d * tauST num := by rw [hc2, map_one, mul_one]
      exact h2.symm
    have htden : tauST den = den * mC c := mul_left_cancel₀ hdnz <| by
      have h1 := congr_arg tauST hden
      rw [(mem_R0_iff b.1).mp b.2, map_mul, htd] at h1; conv_lhs at h1 => rw [hden]
      have h2 : d * (den * mC c) = d * tauST den := by
        calc d * (den * mC c) = (d * den) * mC c := by ring
          _ = (d * mC c * tauST den) * mC c := by rw [h1]
          _ = d * tauST den * mC (c ^ 2) := by rw [map_pow]; ring
          _ = d * tauST den := by rw [hc2, map_one, mul_one]
      exact h2.symm
    have hndR : num * den ∈ R0 := (mem_R0_iff _).mpr (by
      rw [map_mul, htnum, htden]
      calc num * mC c * (den * mC c)
          = num * den * mC (c ^ 2) := by rw [map_pow]; ring
        _ = num * den := by rw [hc2]; simp)
    have hden2R : den ^ 2 ∈ R0 := (mem_R0_iff _).mpr (by
      rw [map_pow, htden, mul_pow, ← map_pow, hc2, map_one, mul_one])
    have hnum2R : num ^ 2 ∈ R0 := (mem_R0_iff _).mpr (by
      rw [map_pow, htnum, mul_pow, ← map_pow, hc2, map_one, mul_one])
    have hd2R : d ^ 2 ∈ R0 := (mem_R0_iff _).mpr (by
      rw [map_pow, htd, mul_pow, ← map_pow, hc2, map_one, mul_one])
    have hd2fnz : toFracR0 ⟨d ^ 2, hd2R⟩ ≠ 0 := fun h0 => pow_ne_zero 2 hdnz (congr_arg sVal (toFracR0_injective (h0.trans (map_zero _).symm)))
    have hrel1 : r * toFracR0 ⟨den ^ 2, hden2R⟩ = toFracR0 ⟨num * den, hndR⟩ := by
      have hbfnz : toFracR0 b ≠ 0 := fun h0 => hbnz (toFracR0_injective (h0.trans (map_zero _).symm))
      apply mul_right_cancel₀ (mul_ne_zero hbfnz hd2fnz)
      have heqR : (⟨den ^ 2, hden2R⟩ : R0) * (a * ⟨d ^ 2, hd2R⟩) = ⟨num * den, hndR⟩ * (b * ⟨d ^ 2, hd2R⟩) := sExt <|
        have hring : ∀ x y z : ST, y ^ 2 * ((z * x) * z ^ 2) = x * y * ((z * y) * z ^ 2) := fun _ _ _ => by ring
        show den ^ 2 * (a.1 * d ^ 2) = num * den * (b.1 * d ^ 2) from
          (congr_arg (fun t => den ^ 2 * (t * d ^ 2)) hnum).trans
            ((hring num den d).trans (congr_arg (fun t => num * den * (t * d ^ 2)) hden.symm))
      calc r * toFracR0 ⟨den ^ 2, hden2R⟩ * (toFracR0 b * toFracR0 ⟨d ^ 2, hd2R⟩)
          = toFracR0 ⟨den ^ 2, hden2R⟩ * ((r * toFracR0 b) * toFracR0 ⟨d ^ 2, hd2R⟩) := by ring
        _ = toFracR0 (⟨den ^ 2, hden2R⟩ * (a * ⟨d ^ 2, hd2R⟩)) := by rw [hrab, map_mul, map_mul]
        _ = toFracR0 ⟨num * den, hndR⟩ * (toFracR0 b * toFracR0 ⟨d ^ 2, hd2R⟩) := by
            rw [heqR, map_mul, map_mul]
    have hrel2 : r⁻¹ * toFracR0 ⟨num ^ 2, hnum2R⟩ = toFracR0 ⟨num * den, hndR⟩ := by
      have hndfnz : toFracR0 ⟨num * den, hndR⟩ ≠ 0 := fun h0 => mul_ne_zero hnumnz hdennz
          (congr_arg sVal (toFracR0_injective (h0.trans (map_zero _).symm)))
      apply mul_left_cancel₀ hr
      rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
      apply mul_right_cancel₀ hndfnz
      have heqR : (⟨num ^ 2, hnum2R⟩ : R0) * ⟨den ^ 2, hden2R⟩ = ⟨num * den, hndR⟩ * ⟨num * den, hndR⟩ := sExt (by
        change num ^ 2 * den ^ 2 = (num * den) * (num * den); ring)
      calc toFracR0 ⟨num ^ 2, hnum2R⟩ * toFracR0 ⟨num * den, hndR⟩
          = r * (toFracR0 ⟨num ^ 2, hnum2R⟩ * toFracR0 ⟨den ^ 2, hden2R⟩) := by
              rw [← hrel1]; ring
        _ = r * toFracR0 ⟨num * den, hndR⟩ * toFracR0 ⟨num * den, hndR⟩ := by
              rw [← map_mul, heqR, map_mul, mul_assoc]
    refine ⟨hr, (isRegularAt_chartU0_iff hst_ev r).mpr ⟨⟨num * den, hndR⟩, ⟨den ^ 2, hden2R⟩, by rw [map_pow]; exact pow_ne_zero 2 (hnonvan den (Or.inr rfl)).1, hrel1⟩,
      (isRegularAt_chartU0_iff hst_ev r⁻¹).mpr ⟨⟨num * den, hndR⟩, ⟨num ^ 2, hnum2R⟩, by rw [map_pow]; exact pow_ne_zero 2 (hnonvan num (Or.inl rfl)).1, hrel2⟩⟩
  obtain ⟨i, hi⟩ := exists_mem_chartU p
  have hu0 : X0.IsUnitAt (symPt i p) (symFrac i (E.localEq p)) := by
    refine hU0 (symPt i p) (symFrac i (E.localEq p)) (symPt_mem_chartU0 hi)
      (fun h0 => E.ne_zero p ((symFrac i).injective (h0.trans (symFrac i).map_zero.symm)))
      (by obtain ⟨d, f, g, hf, hg, hng, heq⟩ := E.isRat p
          exact ⟨d, symPoly i f, symPoly i g, sym_hom i hf, sym_hom i hg, fun hm => hng ((symPoly_mem_IX_iff i g).mp hm), by simpa [map_mul, symFrac_toFrac] using congr_arg (symFrac i) heq⟩)
      fun Y' hY' => ?_
    let Y : X0.PrimeDivisor := ⟨Ideal.comap (symPoly i).toRingHom Y'.1, by
      have hsub : ∀ {J : Ideal P4}, X0.IsSubvarietyPrime J → X0.IsSubvarietyPrime (Ideal.comap (symPoly i).toRingHom J) := by
        intro J ⟨hJh, hJp, hJIX, hJirr⟩
        refine ⟨fun f hf d => ?_, hJp.comap _, fun f hf => hJIX ((symPoly_mem_IX_iff i f).mpr hf), fun hirr => ?_⟩
        · change symPoly i (hCp d f) ∈ J
          have hcomp : hCp d (symPoly i f) = symPoly i (hCp d f) := by
            conv_lhs => rw [← shCp f]
            rw [map_sum, map_sum, sum_eq_single d
              (fun k _ hk => homComp_ne (sym_hom i
                (hCpH k f))
                hk)
              (fun hd => by
                rw [homogeneousComponent_eq_zero _ f
                  (by simp only [mem_range, not_lt] at hd; omega), map_zero, map_zero]),
              hc_self (sym_hom i
                (hCpH d f))]
          rw [← hcomp]; exact hJh _ hf d
        · exact hJirr fun x hx => span_le.mpr (fun y hy => by
            obtain ⟨j, rfl⟩ : y ∈ Set.range (mX : Fin 5 → P4) := hy
            have hmj : symPoly i (zVar (symPerm i j)) ∈ J := hirr (subset_span (Set.mem_range_self (symPerm i j)))
            rwa [symPoly_zVar, symPerm_self] at hmj) hx |> fun h => h
      have hmem_comap : ∀ (J : Ideal P4) (g : P4), g ∈ Ideal.comap (symPoly i).toRingHom J ↔ symPoly i g ∈ J := fun _ _ => Iff.rfl
      refine ⟨hsub Y'.2.1, lt_of_le_of_ne (hsub Y'.2.1).2.2.1 fun he => Y'.2.2.1.ne (Ideal.ext fun f => by
        have h1 : symPoly i f ∈ X0.ideal ↔ symPoly i f ∈ Ideal.comap (symPoly i).toRingHom Y'.1 := SetLike.ext_iff.mp he (symPoly i f)
        change symPoly i f ∈ IX ↔ _ at h1
        rwa [hmem_comap, symPoly_invol, symPoly_mem_IX_iff] at h1), fun Q hQ hle => ?_⟩
      have hle' : Ideal.comap (symPoly i).toRingHom Q ≤ Y'.1 := fun f hf => by
        have : symPoly i (symPoly i f) ∈ Y'.1 := hle hf
        rwa [symPoly_invol] at this
      rcases Y'.2.2.2 _ (hsub hQ) hle' with h1 | h2
      · left; refine Ideal.ext fun f => ?_
        have h1' : symPoly i f ∈ Ideal.comap (symPoly i).toRingHom Q ↔ symPoly i f ∈ IX := SetLike.ext_iff.mp h1 (symPoly i f)
        rwa [hmem_comap, symPoly_invol, symPoly_mem_IX_iff] at h1'
      · right; refine Ideal.ext fun f => ?_
        have h2' := SetLike.ext_iff.mp h2 (symPoly i f)
        rw [hmem_comap, symPoly_invol] at h2'; exact h2'.trans (hmem_comap Y'.1 f).symm⟩
    have hpY : p.1 ∈ projZeroLocus Y.1 := fun d f hf hfh =>
      by have hv := (vanishesAt_symPoly i (symPoly i f) p.1).mpr (hY' d (symPoly i f) hf (sym_hom i hfh)); rwa [symPoly_invol] at hv
    exact (symFrac_hasDivOrder i (Y := Y) (Y' := Y') fun f => by
      change symPoly i (symPoly i f) ∈ Y'.1 ↔ f ∈ Y'.1; rw [symPoly_invol]).mpr (hE Y p hpY)
  have hback : ∀ {x}, X0.IsRegularAt (symPt i p) x → X0.IsRegularAt p (symFrac i x) := by
    rintro x ⟨d, f, g, hf, hg, hnv, hx⟩
    exact ⟨d, symPoly i f, symPoly i g, sym_hom i hf, sym_hom i hg, fun hv => hnv ((vanishesAt_symPoly i g p.1).mp hv), by simpa [map_mul, symFrac_toFrac] using congr_arg (symFrac i) hx⟩
  exact ⟨E.ne_zero p, by simpa [symFrac_invol] using hback hu0.2.1, by simpa [map_inv₀, symFrac_invol] using hback hu0.2.2⟩
theorem two_cartier_decomp (D : X0.CartierDivisor) :
    ∃ (a b : ℤ) (r : X0.AmbientFrac) (hr : r ≠ 0) (hrat : X0.IsRatFunc r), CartierLocalEquiv (zsmulCartier 2 D)
        (addCartier (prinCartier r hr hrat)
          (addCartier (zsmulCartier a cF1) (zsmulCartier b cF2))) := by
  obtain ⟨W, hW⟩ := exists_representsWeil D
  obtain ⟨a, b, r, hr, hrat, hrep⟩ := exists_two_weil_cartier W
  refine ⟨a, b, r, hr, hrat, fun p => ?_⟩
  let E := addCartier (zsmulCartier 2 D)
    (negCartier (addCartier (prinCartier r hr hrat)
      (addCartier (zsmulCartier a cF1) (zsmulCartier b cF2))))
  have hE0 : E.RepresentsWeil 0 := by
    simpa using representsWeil_add (representsWeil_zsmul 2 hW) (representsWeil_neg hrep)
  exact isUnitAt_of_representsWeil_zero hE0 p

/-! ## Section 4: Curve function fields, places, product formula, and intersection theory -/

lemma tfc_mul (C : X0.IrredCurve) (f g : P4) :
    C.toFrac (f * g) = C.toFrac f * C.toFrac g := by
  simp only [IrredCurve.toFrac, map_mul]
lemma toFracC_sub (C : X0.IrredCurve) (f g : P4) :
    C.toFrac (f - g) = C.toFrac f - C.toFrac g := by
  simp only [IrredCurve.toFrac, map_sub]
lemma toFracC_add (C : X0.IrredCurve) (f g : P4) :
    C.toFrac (f + g) = C.toFrac f + C.toFrac g := by
  simp only [IrredCurve.toFrac, map_add]
lemma toFracC_pow (C : X0.IrredCurve) (f : P4) (k : ℕ) :
    C.toFrac (f ^ k) = C.toFrac f ^ k := by
  simp only [IrredCurve.toFrac, map_pow]
lemma toFracC_eq_zero_iff (C : X0.IrredCurve) (f : P4) : C.toFrac f = 0 ↔ f ∈ C.1 := ⟨fun h => eq_zero_iff_mem.mp
    (frInj (P4 ⧸ C.1) C.AmbientFrac (h.trans (map_zero _).symm)),
   fun h => by simp only [IrredCurve.toFrac,
     show Ideal.Quotient.mk C.1 f = 0 from eq_zero_iff_mem.mpr h, map_zero]⟩
lemma mem_curve_of_toFrac_eq (C : X0.IrredCurve) {f g : P4}
    (h : C.toFrac f = C.toFrac g) : f - g ∈ C.1 :=
  (toFracC_eq_zero_iff C _).mp (by rw [toFracC_sub, h, sub_self])
lemma toFracC_C_inv_mul (C : X0.IrredCurve) {c : ℂ} (hc : c ≠ 0) :
    C.toFrac (mC c⁻¹) * C.toFrac (mC c) = 1 := by
  rw [← tfc_mul, ← map_mul, inv_mul_cancel₀ hc]; simp [IrredCurve.toFrac]
def curveKC (C : X0.IrredCurve) : Subfield C.AmbientFrac where
  carrier := {s | C.IsRatFunc s}
  mul_mem' := by
    rintro a b ⟨d₁, f₁, g₁, hf₁, hg₁, hng₁, ha⟩ ⟨d₂, f₂, g₂, hf₂, hg₂, hng₂, hb⟩
    refine ⟨d₁ + d₂, f₁ * f₂, g₁ * g₂, hf₁.mul hf₂, hg₁.mul hg₂, fun hm => (C.2.1.2.1.mem_or_mem hm).elim hng₁ hng₂, ?_⟩
    rw [tfc_mul, tfc_mul]
    calc a * b * (C.toFrac g₁ * C.toFrac g₂) = (a * C.toFrac g₁) * (b * C.toFrac g₂) := by ring
      _ = C.toFrac f₁ * C.toFrac f₂ := by rw [ha, hb]
  one_mem' := ⟨0, 1, 1, ih1 _ _, ih1 _ _, C.2.1.2.1.one_notMem, by simp [IrredCurve.toFrac]⟩
  add_mem' := by
    rintro a b ⟨d₁, f₁, g₁, hf₁, hg₁, hng₁, ha⟩ ⟨d₂, f₂, g₂, hf₂, hg₂, hng₂, hb⟩
    refine ⟨d₁ + d₂, f₁ * g₂ + g₁ * f₂, g₁ * g₂, (hf₁.mul hg₂).add (hg₁.mul hf₂), hg₁.mul hg₂, fun hm => (C.2.1.2.1.mem_or_mem hm).elim hng₁ hng₂, ?_⟩
    rw [toFracC_add, tfc_mul, tfc_mul, tfc_mul]
    calc (a + b) * (C.toFrac g₁ * C.toFrac g₂)
        = (a * C.toFrac g₁) * C.toFrac g₂ + C.toFrac g₁ * (b * C.toFrac g₂) := by ring
      _ = _ := by rw [ha, hb]
  zero_mem' := ⟨0, 0, 1, ih0 _ _ _, ih1 _ _, C.2.1.2.1.one_notMem, by simp [IrredCurve.toFrac]⟩
  neg_mem' := by
    rintro a ⟨d, f, g, hf, hg, hng, ha⟩
    exact ⟨d, -f, g, hf.neg, hg, hng, by
      simp only [IrredCurve.toFrac, map_neg] at ha ⊢; rw [neg_mul, ha]⟩
  inv_mem' := by
    rintro a ⟨d, f, g, hf, hg, hng, ha⟩
    by_cases ha0 : a = 0
    · subst ha0; rw [inv_zero]
      exact ⟨0, 0, 1, ih0 _ _ _, ih1 _ _, C.2.1.2.1.one_notMem, by simp [IrredCurve.toFrac]⟩
    · have hnf : f ∉ C.1 := fun hm => by
        have hf0 : C.toFrac f = 0 := by
          simp [IrredCurve.toFrac, eq_zero_iff_mem.mpr hm]
        have hgnz : C.toFrac g ≠ 0 := fun hg0 => hng (eq_zero_iff_mem.mp
          (frInj (P4 ⧸ C.1) C.AmbientFrac (hg0.trans (map_zero _).symm)))
        exact ha0 ((mul_eq_zero.mp (ha.trans hf0)).resolve_right hgnz)
      exact ⟨d, g, f, hg, hf, hnf, by rw [← ha, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]⟩
lemma ctf_nz {C : X0.IrredCurve} {g : P4} (hg : g ∉ C.1) : C.toFrac g ≠ 0 := fun h0 => hg (eq_zero_iff_mem.mp
    (frInj (P4 ⧸ C.1) C.AmbientFrac (h0.trans (map_zero _).symm)))
def curveConstHom (C : X0.IrredCurve) : ℂ →+* curveKC C where
  toFun c := ⟨C.toFrac (mC c), 0, mC c, 1, ihC _ _, ih1 _ _, C.2.1.2.1.one_notMem, by simp [IrredCurve.toFrac]⟩
  map_one' := sExt (by simp [IrredCurve.toFrac])
  map_mul' a b := sExt (by simp [IrredCurve.toFrac])
  map_zero' := sExt (by simp [IrredCurve.toFrac])
  map_add' a b := sExt (by simp [IrredCurve.toFrac])
instance instAlgebraCCurveKC (C : X0.IrredCurve) : Algebra ℂ (curveKC C) := (curveConstHom C).toAlgebra
lemma curveKC_algC_val (C : X0.IrredCurve) (c : ℂ) :
    (algebraMap ℂ (curveKC C) c).1 = C.toFrac (mC c) := rfl
lemma curveKC_charZero (C : X0.IrredCurve) : CharZero (curveKC C) := ⟨fun m n h => Nat.cast_injective (R := ℂ) ((curveConstHom C).injective
    (by simpa only [map_natCast] using h))⟩
lemma aeval_injective_of_not_const {K : Type*} [Field K] [Algebra ℂ K] {g : K}
    (hg : ∀ c : ℂ, algebraMap ℂ K c ≠ g) :
    Function.Injective (paev g : ℂ[X] →ₐ[ℂ] K) := by
  refine (RingHom.injective_iff_ker_eq_bot _).mpr (eq_bot_iff.mpr fun p hp => ?_)
  change paev g p = 0 at hp
  by_contra hpnz
  have : ∀ (n : ℕ) (q : ℂ[X]), q.natDegree = n → q ≠ 0 → paev g q ≠ 0 := by
    intro n; induction n with
    | zero =>
      intro q hq hqnz h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq] at hqnz h0
      have hc0 : q.coeff 0 = 0 := (algebraMap ℂ K).injective (by simpa using h0)
      exact hqnz (by rw [hc0, map_zero])
    | succ n ih =>
      intro q hq hqnz h0
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q
        (by rw [degree_eq_natDegree hqnz, hq]; exact ne_of_gt (by exact_mod_cast Nat.succ_pos n))
      obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr hc
      have hrnz : r ≠ 0 := fun h => hqnz (by simp [hr, h])
      have hrd : r.natDegree = n := by
        have := natDegree_mul (Polynomial.X_sub_C_ne_zero c) hrnz
        rw [← hr, Polynomial.natDegree_X_sub_C] at this; omega
      rw [hr, map_mul] at h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h1
        exact hg c h1.symm
      · exact ih r hrd hrnz h2
  exact this p.natDegree p rfl hpnz hp
abbrev RatC : Type := FractionRing ℂ[X]
def ratCLift {K : Type*} [Field K] [Algebra ℂ K] {g : K}
    (hg : ∀ c : ℂ, algebraMap ℂ K c ≠ g) : RatC →ₐ[ℂ] K :=
  IsFractionRing.liftAlgHom (aeval_injective_of_not_const hg)
lemma ratCLift_X {K : Type*} [Field K] [Algebra ℂ K] {g : K}
    (hg : ∀ c : ℂ, algebraMap ℂ K c ≠ g) :
    ratCLift hg (algebraMap ℂ[X] RatC pX) = g := by
  simp [ratCLift]
lemma place_isMax_add_aux {C : X0.IrredCurve} (V : C.Place) {a b : C.AmbientFrac}
    (ha : V.IsMax a) (hb : V.IsMax b) : V.IsMax (a + b) := by
  refine ⟨V.2.2.2.1 a ha.1 b hb.1, ?_⟩
  by_cases h0 : a + b = 0
  · exact Or.inl h0
  · right; intro hi
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at h0 hi; exact (hb.2.resolve_left h0) hi
    · by_cases hb0 : b = 0
      · subst hb0; rw [add_zero] at hi; exact (ha.2.resolve_left ha0) hi
      · have h1V : (1 : C.AmbientFrac) ∈ V.1 := by
          simpa [IrredCurve.toFrac] using V.2.2.1 1
        have hba : C.IsRatFunc (b * a⁻¹) := (curveKC C).mul_mem (V.2.1 b hb.1) ((curveKC C).inv_mem (V.2.1 a ha.1))
        rcases V.2.2.2.2.2.2.1 (b * a⁻¹) hba (mul_ne_zero hb0 (inv_ne_zero ha0)) with h1 | h2
        · exact (ha.2.resolve_left ha0) (by
            have := V.2.2.2.2.2.1 _ (V.2.2.2.1 1 h1V _ h1) _ hi
            rwa [show (1 + b * a⁻¹) * (a + b)⁻¹ = a⁻¹ by field_simp [ha0, h0]] at this)
        · exact (hb.2.resolve_left hb0) (by
            have h2' : a * b⁻¹ ∈ V.1 := by rwa [mul_inv_rev, inv_inv] at h2
            have := V.2.2.2.2.2.1 _ (V.2.2.2.1 1 h1V _ h2') _ hi
            rwa [show (1 + a * b⁻¹) * (a + b)⁻¹ = b⁻¹ by field_simp [hb0, h0]; ring] at this)
lemma dvr_isPlaceSet (C : X0.IrredCurve) {R : Type*} [CommRing R] [Algebra ℂ R]
    (j : R →+* curveKC C) (hj_inj : Function.Injective j)
    (hjC : ∀ c : ℂ, (j (algebraMap ℂ R c)).1 = C.toFrac (mC c))
    (ϖ : R) (hϖ : Irreducible ϖ) (hϖn : j ϖ ≠ 0)
    (hdiv_form : ∀ s : curveKC C, s ≠ 0 → ∃ (u : Rˣ) (m : ℤ), s = j u * j ϖ ^ m) :
    C.IsPlaceSet {s : C.AmbientFrac | ∃ r : R, (j r).1 = s} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, rfl⟩; exact (j r).2
  · intro c; exact ⟨algebraMap ℂ R c, hjC c⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, congr_arg sVal (j.map_add a b)⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨-a, congr_arg sVal (j.map_neg a)⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, congr_arg sVal (j.map_mul a b)⟩
  · intro s hs hsn
    obtain ⟨u, m, hm⟩ := hdiv_form ⟨s, hs⟩ (fun h => hsn (congr_arg sVal h))
    rcases le_or_gt 0 m with hle | hlt
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hle
      exact Or.inl ⟨(u : R) * ϖ ^ k, by
        rw [map_mul, map_pow]; exact (congr_arg sVal hm).symm⟩
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, -m = (k : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
      refine Or.inr ⟨↑u⁻¹ * ϖ ^ k, (inv_eq_of_mul_eq_one_right ?_).symm⟩
      have h1 : (⟨s, hs⟩ : curveKC C) * j (↑u⁻¹ * ϖ ^ k) = 1 := by
        rw [hm, map_mul, map_pow, show m = -(k : ℤ) by omega, zpow_neg, zpow_natCast]
        have hu1 : j u * j (↑u⁻¹) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
        have hϖk : j ϖ ^ k ≠ 0 := pow_ne_zero k hϖn
        calc j u * (j ϖ ^ k)⁻¹ * (j (↑u⁻¹) * j ϖ ^ k)
            = (j u * j (↑u⁻¹)) * ((j ϖ ^ k)⁻¹ * j ϖ ^ k) := by ring
          _ = 1 := by rw [hu1, inv_mul_cancel₀ hϖk, one_mul]
      exact congr_arg sVal h1
  · refine ⟨(j ϖ).1⁻¹, (curveKC C).inv_mem (j ϖ).2, ?_⟩
    rintro ⟨r, hr⟩
    have h1 : j (ϖ * r) = 1 := sExt <| by
      have hϖv : (j ϖ).1 ≠ 0 := fun h0 => hϖn (sExt h0)
      calc (j (ϖ * r)).1 = (j ϖ).1 * (j r).1 := congr_arg sVal (j.map_mul ϖ r)
        _ = 1 := by rw [hr, mul_inv_cancel₀ hϖv]
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one r (hj_inj (h1.trans j.map_one.symm)))
lemma dvr_mem_iff {B K : Type*} [CommRing B] [Field K] [Algebra B K]
    (P : Ideal B) [P.IsPrime] {R : Type*} [CommRing R] [Algebra B R] [AtPrime R P]
    (j : R →+* K) (hjB : ∀ b : B, j (algebraMap B R b) = algebraMap B K b)
    (htnz : ∀ t : P.primeCompl, algebraMap B K t.1 ≠ 0) (x : K) :
    (∃ r : R, j r = x) ↔ ∃ b t : B, t ∉ P ∧ x * algebraMap B K t = algebraMap B K b :=
  ⟨fun ⟨r, hr⟩ => by
    obtain ⟨⟨b, t⟩, rfl⟩ := mk'_surjective P.primeCompl r
    exact ⟨b, t.1, t.2, by rw [← hr, ← hjB, ← hjB, ← map_mul, mk'_spec]⟩,
   fun ⟨b, t, ht, h⟩ =>
    let ts : P.primeCompl := ⟨t, ht⟩
    ⟨mk' R b ts, mul_right_cancel₀ (htnz ts)
      (((congr_arg _ (hjB t).symm).trans (j.map_mul _ _).symm).trans
        ((congr_arg j (mk'_spec R b ts)).trans ((hjB b).trans h.symm)))⟩⟩
lemma dvr_place_spec (C : X0.IrredCurve) {B : Type*} [CommRing B] [IsDedekindDomain B]
    [Algebra B (curveKC C)] (P : Ideal B) (hPm : P.IsMaximal) [P.IsPrime]
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra B R] [AtPrime R P]
    (j : R →+* curveKC C) (hjB : ∀ b : B, j (algebraMap B R b) = algebraMap B (curveKC C) b)
    (hj_inj : Function.Injective j)
    (htnz : ∀ t : P.primeCompl, algebraMap B (curveKC C) t.1 ≠ 0)
    (hbnzR : ∀ {b : B}, b ≠ 0 → algebraMap B R b ≠ 0)
    (ϖ : R) (hϖ : Irreducible ϖ) (hmax_dvd : ∀ r : R, ¬ IsUnit r ↔ ϖ ∣ r)
    (hdiv_form : ∀ s : curveKC C, s ≠ 0 → ∃ (u : Rˣ) (m : ℤ), s = j u * j ϖ ^ m)
    (V : C.Place) (hV1 : ∀ s, s ∈ V.1 ↔ ∃ r : R, (j r).1 = s) :
    (∀ x : curveKC C, x.1 ∈ V.1 ↔ ∃ b t : B, t ∉ P ∧ x * algebraMap B (curveKC C) t = algebraMap B (curveKC C) b) ∧
    (∀ x : curveKC C, V.IsMax x.1 ↔ ∃ b t : B, b ∈ P ∧ t ∉ P ∧ x * algebraMap B (curveKC C) t = algebraMap B (curveKC C) b) ∧
    (∀ s : curveKC C, s ≠ 0 → ∃ m : ℤ, V.HasOrder s.1 m) ∧
    (∀ (b : B) (n : ℕ), b ≠ 0 → P ^ n ∣ span {b} → ¬ P ^ (n + 1) ∣ span {b} → V.HasOrder (algebraMap B (curveKC C) b).1 (n : ℤ)) := by
  have hVr : ∀ r : R, V.IsMax (j r).1 ↔ ¬ IsUnit r := fun r => by
    refine ⟨fun ⟨_, h⟩ hu => ?_, fun hnu => ⟨(hV1 _).mpr ⟨r, rfl⟩, ?_⟩⟩
    · exact h.elim (fun h0 => hu.ne_zero (hj_inj ((sExt h0 : j r = 0).trans (map_zero j).symm)))
        fun hni => hni ((hV1 _).mpr ⟨↑hu.unit⁻¹, congr_arg sVal (eq_inv_of_mul_eq_one_left
          (by rw [← map_mul, show (↑hu.unit⁻¹ : R) * r = 1 from hu.unit.inv_mul, map_one]))⟩)
    · by_cases hr0 : r = 0
      · exact Or.inl (by rw [hr0, map_zero]; rfl)
      · refine Or.inr fun hvi => ?_
        obtain ⟨s, hs⟩ := (hV1 _).mp hvi
        have hrv : (j r).1 ≠ 0 := fun h0 => hr0 (hj_inj ((sExt h0 : j r = 0).trans j.map_zero.symm))
        have h1 : j (r * s) = 1 := sExt <| (congr_arg sVal (j.map_mul r s)).trans ((congr_arg ((j r).1 * ·) hs).trans (mul_inv_cancel₀ hrv))
        exact hnu (IsUnit.of_mul_eq_one s (hj_inj (h1.trans j.map_one.symm)))
  have hnzj : ∀ {r : R}, r ≠ 0 → (j r).1 ≠ 0 := fun hr h0 => hr (hj_inj ((sExt h0 : j _ = 0).trans j.map_zero.symm))
  have hord : ∀ (u : Rˣ) (m : ℤ), V.HasOrder (j u * j ϖ ^ m).1 m := fun u m => ⟨(j ϖ).1, (j u).1, hnzj hϖ.ne_zero, hnzj u.ne_zero, (hVr ϖ).mpr hϖ.not_isUnit, fun a ha => by
        obtain ⟨r, hr⟩ := (hV1 a).mp ha.1
        obtain ⟨c, hc⟩ := (hmax_dvd r).mp ((hVr r).mp (hr.symm ▸ ha))
        exact ⟨(j c).1, (hV1 _).mpr ⟨c, rfl⟩, by rw [← hr, hc, map_mul]; rfl⟩,
      (hV1 _).mpr ⟨u, rfl⟩,
      (hV1 _).mpr ⟨↑u⁻¹, congr_arg sVal (eq_inv_of_mul_eq_one_left
        (by rw [← map_mul, Units.inv_mul, map_one]))⟩,
      rfl⟩
  refine ⟨?_, ?_, fun s hs => by obtain ⟨u, m, rfl⟩ := hdiv_form s hs; exact ⟨m, hord u m⟩, ?_⟩
  · intro x; rw [hV1]
    have hm := dvr_mem_iff P (R := R) j hjB htnz x
    exact ⟨fun ⟨r, hr⟩ => hm.mp ⟨r, sExt hr⟩, fun h => let ⟨r, hr⟩ := hm.mpr h; ⟨r, congr_arg sVal hr⟩⟩
  · intro x; refine ⟨fun ⟨hx1, h2⟩ => ?_, fun ⟨b, t, hb, ht, h⟩ => ?_⟩
    · obtain ⟨r, hr⟩ := (hV1 _).mp hx1
      have hxr : j r = x := sExt hr
      have hnu := (hVr r).mp ⟨(hV1 _).mpr ⟨r, rfl⟩, hr.symm ▸ h2⟩
      obtain ⟨⟨b, t⟩, rfl⟩ := mk'_surjective P.primeCompl r
      have hbP : b ∈ P := by_contra fun hnb => hnu ((AtPrime.isUnit_mk'_iff R P b t).mpr hnb)
      exact ⟨b, t.1, hbP, t.2, by rw [← hxr, ← hjB, ← hjB, ← map_mul, mk'_spec]⟩
    · let ts : P.primeCompl := ⟨t, ht⟩
      have hxr : j (mk' R b ts) = x := mul_right_cancel₀ (htnz ts)
        (((congr_arg _ (hjB t).symm).trans (j.map_mul _ _).symm).trans
          ((congr_arg j (mk'_spec R b ts)).trans ((hjB b).trans h.symm)))
      rw [← hxr]; refine (hVr _).mpr ?_
      rw [AtPrime.isUnit_mk'_iff R P b ts]; exact not_not.mpr hb
  · intro b n hb hdvd hndvd
    have hmap : ∀ k : ℕ, P ^ k ∣ span {b} ↔ ϖ ^ k ∣ algebraMap B R b := fun k => by
      rw [dvd_iff_le, span_singleton_le_iff_mem]
      have hloc : b ∈ P ^ k ↔ algebraMap B R b ∈ (maximalIdeal R) ^ k := by
        constructor
        · intro hbm
          have : Ideal.map (algebraMap B R) (P ^ k) = (maximalIdeal R) ^ k := by
            rw [Ideal.map_pow, AtPrime.map_eq_maximalIdeal P R]
          exact this ▸ Ideal.mem_map_of_mem _ hbm
        · intro hrm
          rw [← AtPrime.map_eq_maximalIdeal P R, ← Ideal.map_pow] at hrm
          obtain ⟨⟨p, s⟩, hps⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl R).mp hrm
          have hps' : algebraMap B R (b * s.1) = algebraMap B R p.1 := by rwa [map_mul]
          obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl R).mp hps'
          have hcp : (c.1 * s.1) * b ∈ P ^ k := by
            rw [show (c.1 * s.1) * b = c.1 * (b * s.1) by ring, hc]
            exact mul_mem_left _ c.1 p.2
          have hcs : c.1 * s.1 ∉ P := P.primeCompl.mul_mem c.2 s.2
          by_cases hk0 : k = 0
          · subst hk0; simp [one_eq_top]
          · have hcop : IsCoprime (span {c.1 * s.1}) (P ^ k) := IsCoprime.pow_right (Ideal.isCoprime_iff_sup_eq.mpr (by_contra fun hnt =>
                hcs ((le_sup_left.trans_eq (hPm.eq_of_le hnt le_sup_right).symm) (subset_span rfl))))
            obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hcop
            obtain ⟨r', rfl⟩ := mem_span_singleton.mp hu
            rw [show b = r' * ((c.1 * s.1) * b) + b * v by linear_combination b * huv.symm]
            exact add_mem _ (mul_mem_left _ _ hcp) (mul_mem_left _ _ hv)
      rw [hloc, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, span_singleton_pow, mem_span_singleton]
    obtain ⟨c, hc⟩ := (hmap n).mp hdvd
    have hcu : IsUnit c := by_contra fun hnu => by
      obtain ⟨e, he⟩ := (hmax_dvd c).mp hnu
      exact hndvd ((hmap (n + 1)).mpr ⟨e, by rw [hc, he, pow_succ]; ring⟩)
    have hbc : algebraMap B R b = (hcu.unit : R) * ϖ ^ n := by rw [hc, mul_comm]; rfl
    have heq : (algebraMap B (curveKC C) b).1 = (j hcu.unit * j ϖ ^ (n : ℤ)).1 :=
      congr_arg sVal (by rw [← hjB b, hbc, map_mul, map_pow, zpow_natCast])
    rw [heq]; exact hord hcu.unit (n : ℤ)
lemma dvr_placeOf_dedekind (C : X0.IrredCurve) {B : Type*} [CommRing B]
    [IsDedekindDomain B] [Algebra ℂ B] [Algebra B (curveKC C)] [IsScalarTower ℂ B (curveKC C)]
    [IsFractionRing B (curveKC C)] (P : Ideal B) (hPm : P.IsMaximal) (hPnb : P ≠ ⊥) :
    ∃ V : C.Place, (∀ x : curveKC C, x.1 ∈ V.1 ↔ ∃ b t : B, t ∉ P ∧ x * algebraMap B (curveKC C) t = algebraMap B (curveKC C) b) ∧ (∀ x : curveKC C, V.IsMax x.1 ↔ ∃ b t : B, b ∈ P ∧ t ∉ P ∧
        x * algebraMap B (curveKC C) t = algebraMap B (curveKC C) b) ∧
      (∀ s : curveKC C, s ≠ 0 → ∃ m : ℤ, V.HasOrder s.1 m) ∧
      (∀ (b : B) (n : ℕ), b ≠ 0 → P ^ n ∣ span {b} → ¬ P ^ (n + 1) ∣ span {b} → V.HasOrder (algebraMap B (curveKC C) b).1 (n : ℤ)) := by
  have : P.IsPrime := hPm.isPrime
  let R := Localization.AtPrime P
  have : IsDiscreteValuationRing R := AtPrime.isDiscreteValuationRing_of_dedekind_domain B hPnb R
  have htnz : ∀ t : P.primeCompl, algebraMap B (curveKC C) t.1 ≠ 0 := fun t h0 => t.2 (frInj B (curveKC C) (h0.trans (map_zero _).symm) ▸ P.zero_mem)
  let j : R →+* curveKC C := IsLocalization.lift (M := P.primeCompl) fun t => (htnz t).isUnit
  have hjB : ∀ b : B, j (algebraMap B R b) = algebraMap B (curveKC C) b := lift_eq _
  have hj_inj : Function.Injective j := (injective_iff_map_eq_zero j).mpr fun x hx => by
    obtain ⟨⟨b, t⟩, rfl⟩ := mk'_surjective P.primeCompl x
    have := congr_arg j (mk'_spec R b t)
    rw [map_mul, hx, zero_mul, hjB, eq_comm] at this
    change mk' R b t = 0
    have hb0 : b = 0 := frInj B (curveKC C) (this.trans (map_zero _).symm)
    rw [hb0, IsLocalization.mk'_zero]
  have hbnzR : ∀ {b : B}, b ≠ 0 → algebraMap B R b ≠ 0 := fun hb h0 => hb (frInj B (curveKC C) (by rw [← hjB, h0, map_zero, map_zero]))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmax_dvd : ∀ r : R, ¬ IsUnit r ↔ ϖ ∣ r := fun r => ⟨fun h => by
      by_cases hr0 : r = 0
      · exact hr0 ▸ dvd_zero ϖ
      · obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
        cases n with
        | zero => exact absurd (by simp [hu]) h
        | succ k => exact ⟨(u : R) * ϖ ^ k, by rw [hu, pow_succ']; ring⟩,
     fun ⟨q, hq⟩ hu => hϖ.not_isUnit (IsUnit.of_mul_eq_one (q * ↑hu.unit⁻¹)
       (by rw [← mul_assoc, ← hq, hu.mul_val_inv]))⟩
  have hϖn : j ϖ ≠ 0 := fun h0 => hϖ.ne_zero (hj_inj (h0.trans (map_zero j).symm))
  have hju_inv : ∀ u : Rˣ, j (↑u⁻¹) = (j u)⁻¹ := fun u => eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have hdiv_form : ∀ s : curveKC C, s ≠ 0 → ∃ (u : Rˣ) (m : ℤ), s = j u * j ϖ ^ m := fun s hs => by
    obtain ⟨a, b, hb, rfl⟩ : ∃ a b : B, b ≠ 0 ∧ algebraMap B (curveKC C) a / algebraMap B (curveKC C) b = s := by
      obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := B) s
      exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, h⟩
    have ha : a ≠ 0 := fun h0 => hs (by simp [h0])
    obtain ⟨na, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hbnzR ha) hϖ
    obtain ⟨nb, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hbnzR hb) hϖ
    refine ⟨ua * ub⁻¹, (na : ℤ) - nb, ?_⟩
    have hubn : j ub ≠ 0 := fun h0 => ub.ne_zero (hj_inj (h0.trans (map_zero j).symm))
    rw [← hjB a, ← hjB b, hua, hub, Units.val_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hju_inv ub, zpow_sub₀ hϖn, zpow_natCast, zpow_natCast]; field_simp [hubn]
  let Vset : Set C.AmbientFrac := {z | ∃ r : R, (j r).1 = z}
  let _ : Algebra ℂ R := ((algebraMap B R).comp (algebraMap ℂ B)).toAlgebra
  have hVp : C.IsPlaceSet Vset := dvr_isPlaceSet C j hj_inj
    (fun c => (congr_arg sVal ((hjB _).trans
      (algebraMap_apply ℂ B (curveKC C) c).symm)).trans (curveKC_algC_val C c))
    ϖ hϖ hϖn hdiv_form
  exact ⟨⟨Vset, hVp⟩, dvr_place_spec C P hPm j hjB hj_inj htnz (fun hb => hbnzR hb)
    ϖ hϖ hmax_dvd hdiv_form ⟨Vset, hVp⟩ (fun _ => Iff.rfl)⟩
lemma place_isMax_add {C : X0.IrredCurve} (V : C.Place) {x y : C.AmbientFrac}
    (hx : V.IsMax x) (hy : V.IsMax y) : V.IsMax (x + y) := by
  have h1V : (1 : C.AmbientFrac) ∈ V.1 := by
    simpa [IrredCurve.toFrac] using V.2.2.1 1
  have h0V : (0 : C.AmbientFrac) ∈ V.1 := by
    simpa [IrredCurve.toFrac] using V.2.2.1 0
  refine ⟨V.2.2.2.1 x hx.1 y hy.1, ?_⟩
  by_cases h0 : x + y = 0
  · exact Or.inl h0
  · right; intro hinv
    rcases hx.2 with rfl | hxn
    · rw [zero_add] at hinv h0; exact (hy.2.resolve_left h0) hinv
    · rcases hy.2 with rfl | hyn
      · rw [add_zero] at hinv h0; exact hxn hinv
      · have hxn0 : x ≠ 0 := fun hz => hxn (by simp [hz, h0V])
        have hyn0 : y ≠ 0 := fun hz => hyn (by simp [hz, h0V])
        rcases V.2.2.2.2.2.2.1 (x * y⁻¹)
          ((curveKC C).mul_mem (V.2.1 x hx.1) ((curveKC C).inv_mem (V.2.1 y hy.1)))
          (mul_ne_zero hxn0 (inv_ne_zero hyn0)) with h1 | h2
        · have : y⁻¹ = (x + y)⁻¹ * (x * y⁻¹ + 1) := by field_simp [hyn0, h0]
          exact hyn (this ▸ V.2.2.2.2.2.1 _ hinv _ (V.2.2.2.1 _ h1 _ h1V))
        · rw [mul_inv_rev, inv_inv] at h2
          have : x⁻¹ = (x + y)⁻¹ * (1 + y * x⁻¹) := by field_simp [hxn0, h0]
          exact hxn (this ▸ V.2.2.2.2.2.1 _ hinv _ (V.2.2.2.1 _ h1V _ h2))
lemma place_isMax_mul {C : X0.IrredCurve} (V : C.Place) {a x : C.AmbientFrac}
    (ha : a ∈ V.1) (hx : V.IsMax x) : V.IsMax (a * x) := by
  refine ⟨V.2.2.2.2.2.1 a ha x hx.1, ?_⟩
  by_cases h0 : a * x = 0
  · exact Or.inl h0
  · right; intro hi
    have hanz := left_ne_zero_of_mul h0
    have hxn := right_ne_zero_of_mul h0
    have : x⁻¹ = a * (a * x)⁻¹ := by field_simp [hanz, hxn]
    exact (hx.2.resolve_left hxn) (this ▸ V.2.2.2.2.2.1 a ha _ hi)
lemma dedekind_quot_pow_finrank {B : Type*} [CommRing B] [IsDedekindDomain B]
    [Algebra ℂ B] (P : Ideal B) (hPm : P.IsMaximal) (hPnb : P ≠ ⊥)
    (hres : Function.Surjective (algebraMap ℂ (B ⧸ P))) :
    ∀ k : ℕ, Module.Finite ℂ (B ⧸ P ^ k) ∧ finrank ℂ (B ⧸ P ^ k) = k := by
  let _ : Field (B ⧸ P) := Ideal.Quotient.field P
  have h1 : Module.Finite ℂ (B ⧸ P) ∧ finrank ℂ (B ⧸ P) = 1 := by
    let e : ℂ ≃ₗ[ℂ] B ⧸ P := LinearEquiv.ofBijective (Algebra.linearMap ℂ (B ⧸ P))
      ⟨(algebraMap ℂ (B ⧸ P)).injective, hres⟩
    exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq, Module.finrank_self]⟩
  intro k; induction k with
  | zero =>
    rw [pow_zero, one_eq_top]
    have : Subsingleton (B ⧸ (⊤ : Ideal B)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact ⟨Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] B ⧸ (⊤ : Ideal B)) (fun x => ⟨0, Subsingleton.elim _ x⟩), Module.finrank_zero_of_subsingleton⟩
  | succ k ih =>
    have hne : P ^ (k + 1) ≠ P ^ k := fun he => hPm.ne_top <| by
      have h1 : P = 1 := mul_left_cancel₀ (pow_ne_zero k hPnb) (by rw [← pow_succ, he, mul_one])
      rwa [one_eq_top] at h1
    obtain ⟨x, hxk, hxnk⟩ : ∃ x ∈ P ^ k, x ∉ P ^ (k + 1) := by
      by_contra h; push Not at h
      exact hne (le_antisymm (pow_le_pow_right k.le_succ) h)
    have hxn : x ≠ 0 := fun h0 => hxnk (h0 ▸ (P ^ (k + 1)).zero_mem)
    obtain ⟨J, hJ⟩ := dvd_iff_le.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hxk))
    have hnPJ : ¬ J ≤ P := fun hle => hxnk (by
      rw [pow_succ]; exact (hJ ▸ Ideal.mul_mono_right hle) (subset_span rfl))
    have hsup : J ⊔ P = ⊤ := by_contra fun hnt => hnPJ (le_sup_left.trans (hPm.eq_of_le hnt le_sup_right).symm.le)
    obtain ⟨j, hj, p, hp, hjp⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : (1 : B) ∈ _)
    have hgen : ∀ y ∈ P ^ k, ∃ c : ℂ, y - algebraMap ℂ B c * x ∈ P ^ (k + 1) := fun y hy => by
      have hyj : y * j ∈ span {x} := hJ ▸ Ideal.mul_mem_mul hy hj
      obtain ⟨r, hr⟩ := mem_span_singleton.mp hyj
      obtain ⟨c, hc⟩ := hres (Ideal.Quotient.mk P r)
      have hrp : r - algebraMap ℂ B c ∈ P := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hc.symm
      refine ⟨c, ?_⟩
      have hdecomp : y - algebraMap ℂ B c * x = x * (r - algebraMap ℂ B c) + y * p := by
        calc y - algebraMap ℂ B c * x = y * (j + p) - algebraMap ℂ B c * x := by rw [hjp, mul_one]
          _ = y * j - algebraMap ℂ B c * x + y * p := by ring
          _ = x * (r - algebraMap ℂ B c) + y * p := by rw [hr]; ring
      rw [hdecomp, pow_succ]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hxk hrp) (Ideal.mul_mem_mul hy hp)
    let f : (B ⧸ P ^ (k + 1)) →ₗ[ℂ] (B ⧸ P ^ k) := Submodule.mapQ (P ^ (k + 1)) (P ^ k) LinearMap.id (pow_le_pow_right k.le_succ)
    have hf_surj : Function.Surjective f := fun z => by
      obtain ⟨b, rfl⟩ := mk_surjective z
      exact ⟨Ideal.Quotient.mk _ b, rfl⟩
    let g : ℂ →ₗ[ℂ] LinearMap.ker f :=
      { toFun := fun c => ⟨Ideal.Quotient.mk _ (algebraMap ℂ B c * x), by
          change Ideal.Quotient.mk (P ^ k) _ = 0
          exact eq_zero_iff_mem.mpr (mul_mem_left _ _ hxk)⟩
        map_add' := fun a b => sExt (by
          change Ideal.Quotient.mk (P ^ (k + 1)) _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
          rw [map_add, add_mul, map_add])
        map_smul' := fun a b => sExt (by
          change Ideal.Quotient.mk (P ^ (k + 1)) _ = _
          simp [smul_def, map_mul, mul_assoc]) }
    have hg_bij : Function.Bijective g := ⟨fun a b hab => by_contra fun hne' => hxnk (by
         have hm : algebraMap ℂ B (a - b) * x ∈ P ^ (k + 1) := by
           rw [map_sub, sub_mul]; exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
             (congr_arg sVal hab)
         have h1 := mul_mem_left _ (algebraMap ℂ B (a - b)⁻¹) hm
         rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne'), map_one, one_mul]
           at h1),
       fun ⟨z, hz⟩ => by
         obtain ⟨y, rfl⟩ := mk_surjective z
         have hyk : y ∈ P ^ k := eq_zero_iff_mem.mp hz
         obtain ⟨c, hc⟩ := hgen y hyk
         exact ⟨c, sExt ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
           (by simpa [neg_sub] using (P ^ (k + 1)).neg_mem hc))⟩⟩
    let eg : ℂ ≃ₗ[ℂ] LinearMap.ker f := LinearEquiv.ofBijective g hg_bij
    have : Module.Finite ℂ (LinearMap.ker f) := Module.Finite.equiv eg
    have : Module.Finite ℂ (B ⧸ P ^ k) := ih.1
    have hker_dim : finrank ℂ (LinearMap.ker f) = 1 := by
      rw [← eg.finrank_eq, Module.finrank_self]
    have : Module.Finite ℂ ((B ⧸ P ^ (k + 1)) ⧸ LinearMap.ker f) := Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective f hf_surj).symm
    have hfin : Module.Finite ℂ (B ⧸ P ^ (k + 1)) := Module.Finite.of_submodule_quotient (LinearMap.ker f)
    have hdim := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, ih.2, hker_dim] at hdim
    exact ⟨hfin, hdim.symm⟩
lemma ded_zero_sum (C : X0.IrredCurve) {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra ℂ B] [Algebra B (curveKC C)] [IsScalarTower ℂ B (curveKC C)]
    [IsFractionRing B (curveKC C)] (g : curveKC C) (gB : B) (hgB_val : algebraMap B (curveKC C) gB = g)
    (hgB_nz : gB ≠ 0) (hgB_nu : ¬ IsUnit gB) (rk : ℕ)
    (hdim_Ig : finrank ℂ (B ⧸ span ({gB} : Set B)) = rk ∧ Module.Finite ℂ (B ⧸ span ({gB} : Set B)))
    (hBV_all : ∀ V : C.Place, V.IsMax g.1 → ∀ b : B, (algebraMap B (curveKC C) b).1 ∈ V.1) :
    ∃ (ordPos : C.Place →₀ ℤ), (∀ V : C.Place, V.IsMax g.1 → 0 < ordPos V ∧ V.HasOrder g.1 (ordPos V)) ∧ (∀ V : C.Place, ¬ V.IsMax g.1 → ordPos V = 0) ∧
      (∀ V : C.Place, V.IsMax g.1 → ∀ s : curveKC C, s ≠ 0 → ∃ m : ℤ, V.HasOrder s.1 m) ∧
      ordPos.sum (fun _ m => m) = (rk : ℤ) := by
  classical
  let Ig : Ideal B := span {gB}
  have hIg_nb : Ig ≠ ⊥ := fun h => hgB_nz (span_singleton_eq_bot.mp h)
  have hIg_nt : Ig ≠ ⊤ := Ideal.span_singleton_eq_top.not.mpr hgB_nu
  let fac : Multiset (Ideal B) := normalizedFactors Ig
  let S : Finset (Ideal B) := fac.toFinset
  let eOf : Ideal B → ℕ := fun P => fac.count P
  have hS : ∀ P ∈ S, P.IsMaximal ∧ P ≠ ⊥ ∧ 0 < eOf P := fun P hP => by
    have hmem : P ∈ fac := Multiset.mem_toFinset.mp hP
    have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hmem
    have hpr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_normalized_factor P hmem)
    exact ⟨Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hpr) hpr.ne_zero, hpr.ne_zero, Multiset.count_pos.mpr hmem⟩
  have hIg_eq : ∏ P ∈ S, P ^ eOf P = Ig := (Finset.prod_multiset_count fac).symm.trans (Ideal.prod_normalizedFactors_eq_self hIg_nb)
  have hresP : ∀ P ∈ S, Function.Surjective (algebraMap ℂ (B ⧸ P)) := fun P hP z => by
    have hPm := (hS P hP).1; let _ : P.IsMaximal := hPm
    let _ : Field (B ⧸ P) := Ideal.Quotient.field P
    have hle : Ig ≤ P := by
      rw [← hIg_eq]
      exact dvd_iff_le.mp ((dvd_pow_self P (hS P hP).2.2.ne').trans
        (Finset.dvd_prod_of_mem (fun Q => Q ^ eOf Q) hP))
    let π : (B ⧸ Ig) →ₗ[ℂ] (B ⧸ P) := Submodule.mapQ Ig P LinearMap.id hle
    have : Module.Finite ℂ (B ⧸ Ig) := hdim_Ig.2
    have : Module.Finite ℂ (B ⧸ P) := Module.Finite.of_surjective π fun w => by
      obtain ⟨y, rfl⟩ := mk_surjective w; exact ⟨Ideal.Quotient.mk Ig y, rfl⟩
    exact Function.Surjective.of_comp (g := (id : _ → _)) (Algebra.IsAlgebraic.of_finite ℂ (B ⧸ P) |> fun _ => IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := B ⧸ P)).2 z
  have hsum_e : ∑ P ∈ S, eOf P = rk := by
    have hcop : Set.Pairwise (S : Set (Ideal B)) fun P₁ P₂ => IsCoprime (P₁ ^ eOf P₁) (P₂ ^ eOf P₂) := fun P₁ h1 P₂ h2 hne => IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.mpr
        (by_contra fun hnt => hne (((hS P₁ h1).1.eq_of_le hnt le_sup_left).trans
          ((hS P₂ h2).1.eq_of_le hnt le_sup_right).symm)))
    have hinf_eq : (⨅ P : S, P.1 ^ eOf P.1) = Ig := by
      have hpr_inf : ∀ (T : Finset (Ideal B)), Set.Pairwise (T : Set (Ideal B)) (fun P₁ P₂ => IsCoprime (P₁ ^ eOf P₁) (P₂ ^ eOf P₂)) → ∏ P ∈ T, P ^ eOf P = ⨅ P ∈ T, P ^ eOf P := fun T => by
        induction T using Finset.induction_on with
        | empty => intro _; simp [one_eq_top]
        | @insert Q T hQT ih =>
          intro hcT
          rw [Finset.prod_insert hQT, Finset.iInf_insert, ← ih (hcT.mono (Finset.subset_insert Q T))]
          obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp
            (IsCoprime.prod_right fun R hR => hcT (mem_insert_self Q T) (mem_insert_of_mem hR)
                (fun h => hQT (h ▸ hR)))
          refine le_antisymm Ideal.mul_le_inf fun x ⟨hx1, hx2⟩ => ?_
          rw [show x = x * a + x * b by rw [← mul_add, hab, mul_one], mul_comm x a]
          exact add_mem _ (Ideal.mul_mem_mul ha hx2) (Ideal.mul_mem_mul hx1 hb)
      rw [← hIg_eq, hpr_inf S hcop, iInf_subtype]
    let eCRT : (B ⧸ Ig) ≃ₐ[ℂ] ∀ P : S, B ⧸ (P.1 ^ eOf P.1) :=
      { (quotEquivOfEq hinf_eq.symm).trans
          (Ideal.quotientInfRingEquivPiQuotient (fun P : S => P.1 ^ eOf P.1)
            (fun P₁ P₂ hne => hcop P₁.2 P₂.2 (Subtype.coe_ne_coe.mpr hne))) with
        commutes' := fun _ => rfl }
    have hfp : ∀ P : S, Module.Finite ℂ (B ⧸ (P.1 ^ eOf P.1)) ∧ finrank ℂ (B ⧸ (P.1 ^ eOf P.1)) = eOf P.1 := fun P => dedekind_quot_pow_finrank P.1 (hS P.1 P.2).1 (hS P.1 P.2).2.1 (hresP P.1 P.2) (eOf P.1)
    have : ∀ P : S, Module.Finite ℂ (B ⧸ (P.1 ^ eOf P.1)) := fun P => (hfp P).1
    have h1 := LinearEquiv.finrank_eq eCRT.toLinearEquiv
    rw [hdim_Ig.1, Module.finrank_pi_fintype ℂ] at h1
    simp_rw [(hfp _).2] at h1
    exact (Finset.sum_attach S eOf).symm.trans h1.symm
  have heOf_dvd : ∀ P ∈ S, P ^ eOf P ∣ Ig ∧ ¬ P ^ (eOf P + 1) ∣ Ig := fun P hP => ⟨by rw [← hIg_eq]; exact Finset.dvd_prod_of_mem (fun Q => Q ^ eOf Q) hP, fun hd => by
      have hp := (hS P hP).1.isPrime
      have hcnt : eOf P + 1 ≤ fac.count P := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero _ (hS P hP).2.1) hIg_nb).mp hd |> fun hle => by
            have := Multiset.count_le_of_le P hle
            have hnf := UniqueFactorizationMonoid.normalizedFactors_irreducible
              (irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP))
            rw [UniqueFactorizationMonoid.normalizedFactors_pow, hnf, Multiset.nsmul_singleton] at this
            rw [Multiset.count_replicate, if_pos (UniqueFactorizationMonoid.normalize_normalized_factor P (Multiset.mem_toFinset.mp hP))] at this; exact this
      change eOf P + 1 ≤ eOf P at hcnt; omega⟩
  have hpl_ex := fun P : S => dvr_placeOf_dedekind C P.1 (hS P.1 P.2).1 (hS P.1 P.2).2.1
  choose plOf hpl_mem hpl_max hpl_tot hpl_ord using hpl_ex
  have hpl_g : ∀ P : S, (plOf P).IsMax g.1 ∧ (plOf P).HasOrder g.1 (eOf P.1 : ℤ) := fun P => by
    have ho : (plOf P).HasOrder g.1 (eOf P.1 : ℤ) := hgB_val ▸ hpl_ord P gB (eOf P.1) hgB_nz (heOf_dvd P.1 P.2).1 (heOf_dvd P.1 P.2).2
    exact ⟨(hpl_max P g).mpr ⟨gB, 1, dvd_iff_le.mp ((dvd_pow_self P.1 (hS P.1 P.2).2.2.ne').trans (heOf_dvd P.1 P.2).1) (subset_span rfl), fun h1 => (hS P.1 P.2).1.ne_top (eq_top_of_isUnit_mem _ h1 isUnit_one), by rw [map_one, mul_one, hgB_val]⟩, ho⟩
  have hpl_inj : Function.Injective plOf := fun P₁ P₂ heq => sExt <| by_contra fun hne => by
    have hnle : ¬ P₁.1 ≤ P₂.1 := fun hle => hne ((hS P₁.1 P₁.2).1.eq_of_le (hS P₂.1 P₂.2).1.ne_top hle)
    obtain ⟨b, hb1, hb2⟩ := Set.not_subset.mp hnle
    have hbn : algebraMap B (curveKC C) b ≠ 0 := fun h0 => hb2 ((frInj B (curveKC C) (h0.trans (map_zero _).symm)) ▸ P₂.1.zero_mem)
    have hm1 : (plOf P₁).IsMax (algebraMap B (curveKC C) b).1 := (hpl_max P₁ _).mpr ⟨b, 1, hb1, fun h1 => (hS P₁.1 P₁.2).1.ne_top (eq_top_of_isUnit_mem _ h1 isUnit_one), by rw [map_one, mul_one]⟩
    rw [heq] at hm1
    exact (hm1.2.resolve_left fun h0 => hbn (sExt h0))
      ((hpl_mem P₂ (algebraMap B (curveKC C) b)⁻¹).mpr ⟨1, b, hb2, by rw [map_one]; exact inv_mul_cancel₀ hbn⟩)
  have hpl_surj : ∀ V : C.Place, V.IsMax g.1 → ∃ P : S, plOf P = V := fun V hVg => by
    have hBV := hBV_all V hVg
    let PV : Ideal B :=
      { carrier := {b : B | V.IsMax (algebraMap B (curveKC C) b).1}
        add_mem' := fun ha hb => by
          change V.IsMax _; rw [map_add]; exact place_isMax_add V ha hb
        zero_mem' := by
          change V.IsMax _; rw [map_zero]
          exact ⟨by simpa [IrredCurve.toFrac] using V.2.2.1 0, Or.inl rfl⟩
        smul_mem' := fun r {x} hx => by
          change V.IsMax _; rw [smul_eq_mul, map_mul]; exact place_isMax_mul V (hBV r) hx }
    have hPVp : PV.IsPrime := ⟨fun ht => by
        have h1 : V.IsMax (algebraMap B (curveKC C) 1).1 := (Ideal.eq_top_iff_one PV).mp ht
        rw [map_one] at h1; exact (h1.2.resolve_left one_ne_zero) (by simpa using h1.1),
      fun {a b} hab => by_contra fun hnor => by
        push Not at hnor
        have ha : a ∉ PV := hnor.1; have hb : b ∉ PV := hnor.2
        have han : (algebraMap B (curveKC C) a).1 ≠ 0 := fun h0 => ha ⟨hBV a, Or.inl h0⟩
        have hbn : (algebraMap B (curveKC C) b).1 ≠ 0 := fun h0 => hb ⟨hBV b, Or.inl h0⟩
        have hai : ((algebraMap B (curveKC C) a).1)⁻¹ ∈ V.1 := by_contra fun h => ha ⟨hBV a, Or.inr h⟩
        have hbi : ((algebraMap B (curveKC C) b).1)⁻¹ ∈ V.1 := by_contra fun h => hb ⟨hBV b, Or.inr h⟩
        have habm : V.IsMax ((algebraMap B (curveKC C) a).1 * (algebraMap B (curveKC C) b).1) := by
          change V.IsMax (algebraMap B (curveKC C) (a * b)).1 at hab; rwa [map_mul] at hab
        exact (habm.2.resolve_left (mul_ne_zero han hbn))
          (by rw [mul_inv_rev]; exact V.2.2.2.2.2.1 _ hbi _ hai)⟩
    have hgPV : gB ∈ PV := by change V.IsMax _; rwa [hgB_val]
    have hPV_mem : PV ∈ S := by
      have hle : ∏ P ∈ S, P ^ eOf P ≤ PV := hIg_eq.symm ▸ span_le.mpr (Set.singleton_subset_iff.mpr hgPV)
      obtain ⟨P, hPS, hP⟩ := hPVp.prod_le.mp hle
      have hPP := hPVp.le_of_pow_le hP
      rwa [(hS P hPS).1.eq_of_le hPVp.ne_top hPP] at hPS
    refine ⟨⟨PV, hPV_mem⟩, sExt (Set.ext fun s => ?_)⟩
    have hsub : (plOf ⟨PV, hPV_mem⟩).1 ⊆ V.1 := fun x hx => by
      obtain ⟨b, t, ht, hxt⟩ := (hpl_mem ⟨PV, hPV_mem⟩ ⟨x, (plOf ⟨PV, hPV_mem⟩).2.1 x hx⟩).mp hx
      have htn : (algebraMap B (curveKC C) t).1 ≠ 0 := fun h0 => ht ⟨hBV t, Or.inl h0⟩
      have hti : ((algebraMap B (curveKC C) t).1)⁻¹ ∈ V.1 := by_contra fun h => ht ⟨hBV t, Or.inr h⟩
      have hxeq : x = (algebraMap B (curveKC C) b).1 * ((algebraMap B (curveKC C) t).1)⁻¹ := eq_mul_inv_of_mul_eq₀ htn (congr_arg sVal hxt)
      rw [hxeq]; exact V.2.2.2.2.2.1 _ (hBV b) _ hti
    refine ⟨fun h => hsub h, fun hsV => by_contra fun hns => ?_⟩
    have hsn : s ≠ 0 := fun h0 => hns (h0 ▸ by
      simpa [IrredCurve.toFrac] using (plOf ⟨PV, hPV_mem⟩).2.2.1 0)
    have hsi : s⁻¹ ∈ (plOf ⟨PV, hPV_mem⟩).1 := ((plOf ⟨PV, hPV_mem⟩).2.2.2.2.2.2.1 s (V.2.1 s hsV) hsn).resolve_left hns
    obtain ⟨b, t, ht, hst⟩ := (hpl_mem ⟨PV, hPV_mem⟩ ⟨s⁻¹, (plOf ⟨PV, hPV_mem⟩).2.1 _ hsi⟩).mp hsi
    have hbm : b ∈ PV := by_contra fun hnb => hns (by
      have hbn : algebraMap B (curveKC C) b ≠ 0 := fun h0 => hnb ⟨hBV b, Or.inl (congr_arg sVal h0)⟩
      exact (hpl_mem ⟨PV, hPV_mem⟩ ⟨s, V.2.1 s hsV⟩).mpr ⟨t, b, hnb, by
        have h1 := congr_arg (⟨s, V.2.1 s hsV⟩ * ·) hst
        have hs0 : (⟨s, V.2.1 s hsV⟩ : curveKC C) ≠ 0 := fun h => hsn (congr_arg sVal h)
        exact sExt (by
          have hv : s⁻¹ * (algebraMap B (curveKC C) t).1 = (algebraMap B (curveKC C) b).1 :=
            congr_arg sVal hst
          change s * (algebraMap B (curveKC C) b).1 = (algebraMap B (curveKC C) t).1
          rw [← hv, ← mul_assoc, mul_inv_cancel₀ hsn, one_mul])⟩)
    have htm : t ∈ PV := by
      have h1 : (algebraMap B (curveKC C) t).1 = s * (algebraMap B (curveKC C) b).1 := by
        have hv : s⁻¹ * (algebraMap B (curveKC C) t).1 = (algebraMap B (curveKC C) b).1 :=
          congr_arg sVal hst
        rw [← hv, ← mul_assoc, mul_inv_cancel₀ hsn, one_mul]
      change V.IsMax _; rw [h1]; exact place_isMax_mul V hsV hbm
    exact ht htm
  let supp : Finset C.Place := S.attach.image plOf
  let fn : C.Place → ℤ := fun V => if h : ∃ P : S, plOf P = V then (eOf h.choose.1 : ℤ) else 0
  have hfn : ∀ P : S, fn (plOf P) = (eOf P.1 : ℤ) := fun P => by
    have hex : ∃ Q : S, plOf Q = plOf P := ⟨P, rfl⟩
    simp only [fn, dif_pos hex]; rw [hpl_inj hex.choose_spec]
  let ordPos : C.Place →₀ ℤ := Finsupp.onFinset supp fn fun V hVn => if hex : ∃ P : S, plOf P = V then
      Finset.mem_image.mpr ⟨hex.choose, Finset.mem_attach _ _, hex.choose_spec⟩
    else absurd (dif_neg hex : fn V = 0) hVn
  refine ⟨ordPos, ?_, ?_, ?_, ?_⟩
  · intro V hVg; obtain ⟨P, rfl⟩ := hpl_surj V hVg
    have hfv : ordPos (plOf P) = (eOf P.1 : ℤ) := hfn P
    rw [hfv]; exact ⟨by exact_mod_cast (hS P.1 P.2).2.2, (hpl_g P).2⟩
  · intro V hVg; change fn V = 0; simp only [fn]; split_ifs with hex
    · exact absurd (hex.choose_spec ▸ (hpl_g hex.choose).1) hVg
    · rfl
  · intro V hVg; obtain ⟨P, rfl⟩ := hpl_surj V hVg; exact hpl_tot P
  · rw [Finsupp.sum_of_support_subset _ (Finsupp.support_onFinset_subset) _ (fun _ _ => rfl)]
    change ∑ V ∈ S.attach.image plOf, fn V = _
    rw [Finset.sum_image fun P _ Q _ h => hpl_inj h]
    simp_rw [hfn, ← Nat.cast_sum, Finset.sum_attach S eOf, hsum_e]
lemma ic_mem_pl (C : X0.IrredCurve) (g : curveKC C)
    (hg : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ g)
    {A : Type} [CommRing A] [Algebra ℂ[X] A] [Algebra A RatC]
    [hpX : (span ({pX} : Set ℂ[X])).IsPrime]
    [AtPrime A (span ({pX} : Set ℂ[X]))]
    (hcAR : ∀ q : ℂ[X], algebraMap A RatC (algebraMap ℂ[X] A q) = algebraMap ℂ[X] RatC q)
    (V : C.Place) (hVg : V.IsMax g.1) :
    ∀ x : curveKC C, (∃ P : A[X], P.Monic ∧ Polynomial.eval₂ ((ratCLift hg).toRingHom.comp (algebraMap A RatC)) x P = 0) → x.1 ∈ V.1 := by
  let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra
  let _ : Algebra A (curveKC C) := ((ratCLift hg).toRingHom.comp (algebraMap A RatC)).toAlgebra
  let prX : Ideal ℂ[X] := span {pX}
  intro x hxint
  have hpolV : ∀ q : ℂ[X], (ratCLift hg (algebraMap _ RatC q)).1 ∈ V.1 := fun q => by
    have hrl : ∀ f : ℂ[X], ratCLift hg (algebraMap _ RatC f) = paev g f := lift_eq _
    rw [hrl]
    refine Polynomial.induction_on' q (fun a b ha hb => by rw [map_add]; exact V.2.2.2.1 _ ha _ hb) fun n c => ?_
    rw [Polynomial.aeval_monomial]
    have hgp : ∀ k : ℕ, (g ^ k).1 ∈ V.1 := fun k => by
      induction k with
      | zero => simpa [IrredCurve.toFrac] using V.2.2.1 1
      | succ k ih => exact V.2.2.2.2.2.1 _ ih _ hVg.1
    exact V.2.2.2.2.2.1 _ (by rw [curveKC_algC_val]; exact V.2.2.1 c) _ (hgp n)
  have hAV : ∀ a : A, (algebraMap A (curveKC C) a).1 ∈ V.1 := fun a => by
    obtain ⟨⟨p, q⟩, rfl⟩ := mk'_surjective prX.primeCompl a
    have hq0 : q.1.eval 0 ≠ 0 := fun h =>
      have hd : pX ∣ q.1 := by simpa using dvd_iff_isRoot.mpr h
      q.2 (mem_span_singleton.mpr hd)
    obtain ⟨r, hr⟩ : pX - pC 0 ∣ q.1 - pC (q.1.eval 0) := dvd_iff_isRoot.mpr (by simp)
    rw [map_zero, sub_zero] at hr
    have hqeq : ratCLift hg (algebraMap _ RatC q.1) = algebraMap ℂ (curveKC C) (q.1.eval 0) + g * ratCLift hg (algebraMap _ RatC r) := by
      have h1 := congr_arg (fun f => ratCLift hg (algebraMap _ RatC f)) (eq_add_of_sub_eq hr)
      rw [map_add, map_add, map_mul, map_mul, ratCLift_X] at h1
      have hc0 : ratCLift hg (algebraMap ℂ[X] RatC (pC (q.1.eval 0))) = algebraMap ℂ (curveKC C) (q.1.eval 0) := (ratCLift hg).commutes _
      exact h1.trans (by rw [hc0]; exact add_comm _ _)
    have hqn : ratCLift hg (algebraMap _ RatC q.1) ≠ 0 := fun h0 => hq0 (by
      have := (ratCLift hg).injective (h0.trans (map_zero _).symm)
      rw [frInj ℂ[X] RatC (this.trans (map_zero _).symm), Polynomial.eval_zero])
    have hqi : ((ratCLift hg (algebraMap _ RatC q.1))⁻¹).1 ∈ V.1 := by_contra fun hni => by
      have hcm := place_isMax_add V ⟨hpolV q.1, Or.inr hni⟩
        (place_isMax_mul V (V.2.2.2.2.1 _ (hpolV r)) hVg)
      have hce : (ratCLift hg (algebraMap _ RatC q.1)).1 + (-(ratCLift hg (algebraMap _ RatC r)).1) * g.1 = C.toFrac (mC (q.1.eval 0)) := by
        have hv := congr_arg sVal hqeq; simp only [Subfield.coe_add, Subfield.coe_mul] at hv
        rw [curveKC_algC_val] at hv; linear_combination hv
      rw [hce] at hcm
      exact (hcm.2.resolve_left (by
          rw [← curveKC_algC_val]; exact fun h0 => hq0 ((algebraMap ℂ (curveKC C)).injective
            ((sExt h0 : algebraMap ℂ (curveKC C) (q.1.eval 0) = 0).trans (map_zero _).symm))))
        (by simpa only [← toFracC_C_inv_mul C hq0, inv_eq_of_mul_eq_one_left (toFracC_C_inv_mul C hq0)]
              using V.2.2.1 (q.1.eval 0)⁻¹)
    have hmk : algebraMap A (curveKC C) (mk' A p q) = ratCLift hg (algebraMap _ RatC p) * (ratCLift hg (algebraMap _ RatC q.1))⁻¹ := eq_mul_inv_of_mul_eq₀ hqn (by
        change ratCLift hg (algebraMap A RatC (mk' A p q)) * ratCLift hg (algebraMap _ RatC q.1) = ratCLift hg (algebraMap _ RatC p)
        rw [← map_mul, ← hcAR, ← map_mul, show mk' A p q * algebraMap ℂ[X] A q.1 = algebraMap ℂ[X] A p by rw [mul_comm]; exact mk'_spec' A p q, hcAR])
    rw [hmk]; exact V.2.2.2.2.2.1 _ (hpolV p) _ hqi
  by_contra hnb
  have hbn : x.1 ≠ 0 := fun h0 => hnb (h0 ▸ by simpa [IrredCurve.toFrac] using V.2.2.1 0)
  have hbi : (x.1)⁻¹ ∈ V.1 := (V.2.2.2.2.2.2.1 x.1 x.2 hbn).resolve_left hnb
  obtain ⟨P, hPm, hP0⟩ : IsIntegral A x := hxint
  have hsum : x.1 ^ P.natDegree = -∑ k ∈ range P.natDegree, (algebraMap A (curveKC C) (P.coeff k)).1 * x.1 ^ k := eq_neg_of_add_eq_zero_right (by
    rw [eval₂_eq_sum_range, sum_range_succ, hPm.coeff_natDegree, map_one, one_mul] at hP0
    have hv := congr_arg (curveKC C).subtype hP0
    rw [map_add, map_sum] at hv
    simp only [map_mul, map_pow, map_zero, Subfield.coe_subtype] at hv
    exact hv)
  obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by simp [h0] at hsum
  have hbeq : x.1 = -∑ k ∈ range (d + 1), (algebraMap A (curveKC C) (P.coeff k)).1 * (x.1)⁻¹ ^ (d - k) := mul_right_cancel₀ (pow_ne_zero d hbn) (by
      rw [← pow_succ', ← hd, hsum, neg_mul, sum_mul]; congr 1
      refine sum_congr rfl fun k hk => ?_
      have hle : k ≤ d := by simp only [mem_range] at hk; omega
      rw [mul_assoc]; congr 1
      rw [show x.1 ^ d = x.1 ^ (d - k) * x.1 ^ k by rw [← pow_add, Nat.sub_add_cancel hle], ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hbn, one_pow, one_mul])
  have hbp : ∀ n : ℕ, (x.1)⁻¹ ^ n ∈ V.1 := fun n => by
    induction n with
    | zero => simpa [IrredCurve.toFrac] using V.2.2.1 1
    | succ n ih => rw [pow_succ]; exact V.2.2.2.2.2.1 _ ih _ hbi
  have hsm : ∀ s : Finset ℕ, ∑ k ∈ s, (algebraMap A (curveKC C) (P.coeff k)).1 * (x.1)⁻¹ ^ (d - k) ∈ V.1 := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa [IrredCurve.toFrac] using V.2.2.1 0
    | @insert k s hk ih =>
      rw [sum_insert hk]; exact V.2.2.2.1 _ (V.2.2.2.2.2.1 _ (hAV _) _ (hbp _)) _ ih
  exact hnb (hbeq ▸ V.2.2.2.2.1 _ (hsm _))
lemma dvr_quot_dim {A K L B : Type} [CommRing A] [IsDomain A] [Field K] [Field L]
    [CommRing B] [IsDomain B] [Algebra ℂ A] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Module.Finite K L]
    [Algebra A B] [Algebra.IsIntegral A B] [Algebra B L] [IsScalarTower A B L] [Algebra ℂ B] [IsScalarTower ℂ A B]
    [Module.Finite A B] [Free A B] [IsFractionRing B L]
    (xA : A) (resA : A →+* ℂ) (hxA0 : resA xA = 0) (hresC : ∀ c : ℂ, resA (algebraMap ℂ A c) = c)
    (hres_sub : ∀ a : A, a - algebraMap ℂ A (resA a) ∈ span ({xA} : Set A))
    (gB : B) (hgB_eq : gB = algebraMap A B xA) :
    finrank ℂ (B ⧸ span ({gB} : Set B)) = finrank K L ∧ Module.Finite ℂ (B ⧸ span ({gB} : Set B)) := by
  classical
  subst hgB_eq
  let Ig : Ideal B := span {algebraMap A B xA}
  let ι := Free.ChooseBasisIndex A B
  let b : Basis ι A B := Free.chooseBasis A B
  let bq : ι → B ⧸ Ig := fun i => Ideal.Quotient.mk Ig (b i)
  have hli : LinearIndependent ℂ bq := Fintype.linearIndependent_iff.mpr fun c hc => by
    have hm : ∑ i, algebraMap ℂ B (c i) * b i ∈ Ig := eq_zero_iff_mem.mp
      (by simpa [bq, smul_def] using hc)
    obtain ⟨y, hy⟩ := mem_span_singleton.mp hm
    intro i
    have hci := congr_arg (fun z => b.repr z i) hy
    have hlhs : b.repr (∑ j, algebraMap ℂ A (c j) • b j) i = algebraMap ℂ A (c i) := by
      have hsu : ∀ (f : ι → (ι →₀ A)), (∑ x, f x) i = ∑ x, f x i := fun f => map_sum (Finsupp.lapply i : (ι →₀ A) →ₗ[A] A) f Finset.univ; rw [map_sum, hsu]; simp only [LinearEquiv.map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, single_apply, sum_ite_eq', mem_univ, ↓reduceIte]
    have hrhs : b.repr (xA • y) i = xA * b.repr y i := by simp
    have heq : algebraMap ℂ A (c i) = xA * b.repr y i := by
      have hsc : ∑ j, algebraMap ℂ A (c j) • b j = ∑ j, c j • b j := sum_congr rfl fun j _ => IsScalarTower.algebraMap_smul A (c j) (b j)
      rw [← hlhs, ← hrhs, hsc]; refine congr_arg (fun z => b.repr z i) ?_; simpa only [smul_def] using hy
    have h0 := congr_arg resA heq
    rw [hresC, map_mul, hxA0, zero_mul] at h0
    exact h0
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range bq) := fun z _ => by
    obtain ⟨y, rfl⟩ := mk_surjective z
    have hy : Ideal.Quotient.mk Ig y = ∑ i, resA (b.repr y i) • bq i := by
      have hsub : y - ∑ i, algebraMap ℂ A (resA (b.repr y i)) • b i ∈ Ig := by
        rw [show y - ∑ i, algebraMap ℂ A (resA (b.repr y i)) • b i = (∑ i, b.repr y i • b i) - ∑ i, algebraMap ℂ A (resA (b.repr y i)) • b i from
          congr_arg (· - _) (b.sum_repr y).symm, ← sum_sub_distrib]
        refine Ig.sum_mem fun i _ => ?_
        rw [← sub_smul]
        obtain ⟨q, hq⟩ := mem_span_singleton.mp (hres_sub (b.repr y i))
        rw [hq, smul_def, map_mul, mul_assoc]; exact mem_span_singleton.mpr ⟨_, rfl⟩
      have hq0 := eq_zero_iff_mem.mpr hsub
      rw [map_sub, sub_eq_zero] at hq0
      refine hq0.trans ?_
      rw [map_sum]; exact sum_congr rfl fun i _ => by
        simp only [bq, smul_def, map_mul, ← algebraMap_apply ℂ A B]; rfl
    rw [hy]; exact sum_mem _ fun i _ => smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bC : Basis ι ℂ (B ⧸ Ig) := Basis.mk hli hsp
  have hrk : finrank A B = finrank K L := by
    have h1 := Module.finrank_eq_card_chooseBasisIndex (R := A) (M := B)
    let bK : Basis ι K L := Basis.mk
      (Fintype.linearIndependent_iff.mpr fun c hc => by
        have hpr : ∀ i, ∃ (a : A) (s : nonZeroDivisors A), mk' K a s = c i := fun i => by obtain ⟨⟨a, s⟩, h⟩ := mk'_surjective (nonZeroDivisors A) (c i); exact ⟨a, s, h⟩
        choose an sn hsn using hpr
        let S : A := ∏ i : ι, (sn i).1
        have hSn : algebraMap A K S ≠ 0 := to_map_ne_zero_of_mem_nonZeroDivisors
            (Submonoid.prod_mem _ fun i _ => (sn i).2)
        have hci : ∀ i, algebraMap A K S * c i = algebraMap A K (an i * (Finset.univ.erase i).prod fun j => (sn j).1) := fun i => by
          rw [show S = (sn i).1 * (Finset.univ.erase i).prod (fun j => (sn j).1) from
            (mul_prod_erase _ _ (mem_univ i)).symm, map_mul, map_mul,
            mul_right_comm, ← hsn i, mk'_spec']
        have hB0 : ∑ i : ι, (an i * (Finset.univ.erase i).prod fun j => (sn j).1) • b i = 0 := frInj B L (by
            have := congr_arg (algebraMap A K S • ·) hc
            simp only [smul_sum, smul_zero, ← mul_smul, hci] at this
            rw [map_sum, map_zero, ← this]; exact sum_congr rfl fun i _ => by
              rw [smul_def, smul_def, map_mul, ← algebraMap_apply A B L, algebraMap_apply A K L])
        intro i
        have hai := Fintype.linearIndependent_iff.mp b.linearIndependent _ hB0 i
        exact mul_left_cancel₀ hSn (by rw [hci, hai, map_zero, mul_zero]))
      (fun z _ => by
        obtain ⟨⟨y, s⟩, rfl⟩ := mk'_surjective (nonZeroDivisors B) z
        have hsn : (s : B) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
        obtain ⟨Q, hQm, hQ0⟩ := Algebra.IsIntegral.isIntegral (R := A) (s : B)
        let c0 : ℕ := Nat.find (show ∃ k, Q.coeff k ≠ 0 from ⟨Q.natDegree, by simp [hQm]⟩)
        have hmin : ∀ k < c0, Q.coeff k = 0 := fun k hk => not_not.mp (Nat.find_min _ hk)
        have hac : Q.coeff c0 ≠ 0 := Nat.find_spec (show ∃ k, Q.coeff k ≠ 0 from ⟨Q.natDegree, by simp [hQm]⟩)
        have hdiv : ∃ b' : B, (s : B) * b' = algebraMap A B (-Q.coeff c0) := by
          let b' : B := ∑ k ∈ (range (Q.natDegree + 1)).filter (c0 < ·), algebraMap A B (Q.coeff k) * (s : B) ^ (k - c0 - 1)
          refine ⟨b', mul_left_cancel₀ (pow_ne_zero c0 hsn) ?_⟩
          have h0 : Polynomial.eval₂ (algebraMap A B) (s : B) Q = 0 := hQ0
          rw [eval₂_eq_sum_range] at h0
          have hsp : ∑ k ∈ range (Q.natDegree + 1), algebraMap A B (Q.coeff k) * (s : B) ^ k = algebraMap A B (Q.coeff c0) * (s : B) ^ c0 + (s : B) ^ c0 * ((s : B) * b') := by
            have hc0r : c0 ∈ range (Q.natDegree + 1) := mem_range.mpr
              (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hac))
            rw [← add_sum_erase _ _ hc0r]; congr 1
            simp only [b', mul_sum]
            rw [← Finset.sum_filter_add_sum_filter_not _ (c0 < ·)]
            have hz : ∑ x ∈ ((range (Q.natDegree + 1)).erase c0).filter (fun x => ¬ c0 < x), algebraMap A B (Q.coeff x) * (s : B) ^ x = 0 := sum_eq_zero fun k hk => by
              simp only [mem_filter, mem_erase] at hk
              rw [hmin k (by omega), map_zero, zero_mul]
            rw [hz, add_zero, show ((range (Q.natDegree + 1)).erase c0).filter (c0 < ·) = (range (Q.natDegree + 1)).filter (c0 < ·) by
              ext k; simp only [mem_filter, mem_erase]
              exact ⟨fun hk => ⟨hk.1.2, hk.2⟩, fun hk => ⟨⟨by omega, hk.1⟩, hk.2⟩⟩]
            refine sum_congr rfl fun k hk => ?_
            have hlt : c0 < k := (mem_filter.mp hk).2
            have : (s : B) ^ k = (s : B) ^ c0 * (s : B) * (s : B) ^ (k - c0 - 1) := by
              rw [← pow_succ, ← pow_add, show c0 + 1 + (k - c0 - 1) = k by omega]
            rw [this]; ring
          rw [hsp] at h0; rw [map_neg]; linear_combination h0
        obtain ⟨b', hb'⟩ := hdiv
        let a0 : A := -Q.coeff c0
        have ha0 : algebraMap A K a0 ≠ 0 := (map_ne_zero_iff _ (frInj A K)).mpr (neg_ne_zero.mpr hac)
        have hzeq : mk' L y s = (algebraMap A K a0)⁻¹ • algebraMap B L (y * b') := by
          have hsnK : algebraMap B L (s : B) ≠ 0 := to_map_ne_zero_of_mem_nonZeroDivisors s.2
          apply mul_right_cancel₀ hsnK
          have ha0_eq : algebraMap B L b' * algebraMap B L (s : B) = algebraMap K L (algebraMap A K a0) := by
            rw [← map_mul, mul_comm, hb', ← algebraMap_apply A B L, algebraMap_apply A K L]
          rw [mk'_spec, smul_def, map_mul]
          exact (calc algebraMap K L (algebraMap A K a0)⁻¹ * (algebraMap B L y * algebraMap B L b') * algebraMap B L (s : B)
              = algebraMap B L y * (algebraMap K L (algebraMap A K a0)⁻¹ * (algebraMap B L b' * algebraMap B L (s : B))) := by ring
            _ = algebraMap B L y := by rw [ha0_eq, ← map_mul, inv_mul_cancel₀ ha0, map_one, mul_one]).symm
        change mk' L y s ∈ _
        rw [hzeq, ← b.sum_repr (y * b'), map_sum, smul_sum]
        refine sum_mem _ fun i _ => ?_
        rw [show algebraMap B L (b.repr (y * b') i • b i) = algebraMap A K (b.repr (y * b') i) • algebraMap B L (b i) by
          rw [smul_def, smul_def, map_mul, ← algebraMap_apply A B L, algebraMap_apply A K L],
          smul_smul]
        exact smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    rw [h1, finrank_eq_card_basis bK]
  exact ⟨(finrank_eq_card_basis bC).trans ((finrank_eq_card_basis b).symm.trans hrk), Module.Finite.of_basis bC⟩
lemma exists_resA_atX (prX : Ideal ℂ[X]) (hpX_eq : prX = span {pX})
    [prX.IsPrime] {A : Type} [CommRing A] [IsLocalRing A] [Algebra ℂ[X] A] [AtPrime A prX]
    (hmaxA : maximalIdeal A = span {algebraMap ℂ[X] A pX}) :
    ∃ resA : A →+* ℂ, resA (algebraMap ℂ[X] A pX) = 0 ∧ (∀ c : ℂ, resA ((algebraMap ℂ[X] A).comp pC c) = c) ∧ (∀ a : A, a - (algebraMap ℂ[X] A).comp pC (resA a) ∈ span ({algebraMap ℂ[X] A pX} : Set A)) := by
  let xA : A := algebraMap ℂ[X] A pX
  have hev0 : ∀ y : prX.primeCompl, IsUnit (Polynomial.evalRingHom 0 y.1) := fun y => Ne.isUnit fun h => y.2 (hpX_eq ▸ mem_span_singleton.mpr (by
      have hd : pX - pC 0 ∣ y.1 := dvd_iff_isRoot.mpr h
      rwa [map_zero, sub_zero] at hd))
  let resA : A →+* ℂ := IsLocalization.lift (M := prX.primeCompl) hev0
  have hresC : ∀ c : ℂ, resA ((algebraMap ℂ[X] A).comp pC c) = c := fun c => by
    change resA (algebraMap ℂ[X] A (pC c)) = c
    rw [lift_eq (M := prX.primeCompl) hev0]; simp
  have hres_sub : ∀ a : A, a - (algebraMap ℂ[X] A).comp pC (resA a) ∈ span {xA} := fun a => by
    rw [← hmaxA, mem_maximalIdeal]; intro hu
    have h1 := congr_arg resA hu.unit.inv_mul
    rw [map_mul, map_one, show (hu.unit : A) = a - (algebraMap ℂ[X] A).comp pC (resA a) from rfl, map_sub, hresC, sub_self, mul_zero] at h1
    exact zero_ne_one h1
  exact ⟨resA, by rw [lift_eq (M := prX.primeCompl) hev0]; exact Polynomial.eval_X, hresC, hres_sub⟩
lemma not_unit_unif {A K L : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsIntegrallyClosed A] [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] {xA : A}
    (hmax : xA ∈ maximalIdeal A) (hxnz : algebraMap A K xA ≠ 0) :
    ¬ IsUnit (algebraMap A (integralClosure A L) xA) := fun hu => by
  have hi : IsIntegral A (algebraMap A K xA)⁻¹ := by
    let uinv : integralClosure A L := ↑hu.unit⁻¹
    have hval : (uinv : L) = (algebraMap A L xA)⁻¹ := eq_inv_of_mul_eq_one_left
      (congr_arg sVal hu.unit.inv_mul)
    obtain ⟨Q, hQm, hQ0⟩ := hval ▸ uinv.2
    exact ⟨Q, hQm, (algebraMap K L).injective (by
      rw [map_zero, Polynomial.hom_eval₂, ← algebraMap_eq A K L, map_inv₀, ← algebraMap_apply A K L]; exact hQ0)⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have h1 : xA * a = 1 := frInj A K
    (by rw [map_mul, map_one, ha, mul_inv_cancel₀ hxnz])
  exact (maximalIdeal.isMaximal A).ne_top
    (eq_top_of_isUnit_mem _ hmax (IsUnit.of_mul_eq_one a h1))
lemma place_zero_sum_aux (C : X0.IrredCurve) (g : curveKC C)
    (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra ℂ A] [Algebra A RatC] [IsFractionRing A RatC]
    [Algebra RatC (curveKC C)] [Module.Finite RatC (curveKC C)] [Algebra.IsSeparable RatC (curveKC C)]
    [Algebra A (curveKC C)] [IsScalarTower A RatC (curveKC C)]
    (hCAK : ∀ c : ℂ, algebraMap A (curveKC C) (algebraMap ℂ A c) = algebraMap ℂ (curveKC C) c)
    (xA : A) (hmaxA : maximalIdeal A = span {xA})
    (hxK : algebraMap A (curveKC C) xA = g) (hg0 : g ≠ 0)
    (resA : A →+* ℂ) (hxA0 : resA xA = 0) (hresC : ∀ c : ℂ, resA (algebraMap ℂ A c) = c)
    (hres_sub : ∀ a : A, a - algebraMap ℂ A (resA a) ∈ span {xA})
    (hmem : ∀ V : C.Place, V.IsMax g.1 → ∀ x : curveKC C, IsIntegral A x → x.1 ∈ V.1) :
    ∃ (ordPos : C.Place →₀ ℤ), (∀ V : C.Place, V.IsMax g.1 → 0 < ordPos V ∧ V.HasOrder g.1 (ordPos V)) ∧ (∀ V : C.Place, ¬ V.IsMax g.1 → ordPos V = 0) ∧
      (∀ V : C.Place, V.IsMax g.1 → ∀ s : curveKC C, s ≠ 0 → ∃ m : ℤ, V.HasOrder s.1 m) ∧
      ordPos.sum (fun _ m => m) = (finrank RatC (curveKC C) : ℤ) := by
  let B := integralClosure A (curveKC C)
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A RatC (curveKC C) B
  have : IsNoetherian A B := IsIntegralClosure.isNoetherian A RatC (curveKC C) B
  have : Module.Finite A B := Module.IsNoetherian.finite A B
  have : IsFractionRing B (curveKC C) := IsIntegralClosure.isFractionRing_of_finite_extension A RatC (curveKC C) B
  have : Module.IsTorsionFree A B := (Module.isTorsionFree_iff_smul_eq_zero (R := A) (M := B)).mpr fun {a x} hax => (mul_eq_zero.mp (show algebraMap A (curveKC C) a * x.1 = 0 from
        (smul_def a x.1).symm.trans (congr_arg sVal hax))).imp
        (fun h0 => frInj A RatC (by
          rw [map_zero]; exact (algebraMap RatC (curveKC C)).injective (by
            rw [map_zero, ← algebraMap_apply A RatC (curveKC C)]; exact h0)))
        sExt
  have : Free A B := Module.free_of_finite_type_torsion_free' (R := A) (M := B)
  let _ : Algebra ℂ B := ((algebraMap A B).comp (algebraMap ℂ A)).toAlgebra
  have : IsScalarTower ℂ B (curveKC C) := of_algebraMap_eq fun c => (hCAK c).symm
  have : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' rfl
  let gB : B := algebraMap A B xA
  have hgB_nz : gB ≠ 0 := fun h0 => hg0 (hxK.symm.trans (congr_arg sVal h0))
  have hgB_nu : ¬ IsUnit gB := not_unit_unif (K := RatC) (L := curveKC C)
    (hmaxA.symm ▸ subset_span rfl) fun h0 => hg0 (by
      rw [← hxK, algebraMap_apply A RatC (curveKC C), h0, map_zero])
  exact ded_zero_sum C g gB hxK hgB_nz hgB_nu (finrank RatC (curveKC C))
    (dvr_quot_dim (K := RatC) (L := curveKC C) xA resA hxA0 hresC hres_sub gB rfl)
    fun V hVg b => hmem V hVg b.1 b.2
lemma place_zero_sum (C : X0.IrredCurve) (g : curveKC C)
    (hg : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ g)
    (hfin : let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra
      Module.Finite RatC (curveKC C)) :
    let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra
    ∃ (ordPos : C.Place →₀ ℤ), (∀ V : C.Place, V.IsMax g.1 → 0 < ordPos V ∧ V.HasOrder g.1 (ordPos V)) ∧ (∀ V : C.Place, ¬ V.IsMax g.1 → ordPos V = 0) ∧
      (∀ V : C.Place, V.IsMax g.1 → ∀ s : curveKC C, s ≠ 0 → ∃ m : ℤ, V.HasOrder s.1 m) ∧
      ordPos.sum (fun _ m => m) = (finrank RatC (curveKC C) : ℤ) := by
  classical
  let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra
  have : Module.Finite RatC (curveKC C) := hfin
  let prX : Ideal ℂ[X] := span {pX}
  have : prX.IsPrime := (span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  let A : Type := Localization.AtPrime prX
  have hyu : ∀ y : prX.primeCompl, IsUnit (algebraMap ℂ[X] RatC y.1) := fun y => ((map_ne_zero_iff _ (frInj ℂ[X] RatC)).mpr
      fun h0 => y.2 (by rw [h0]; exact prX.zero_mem)).isUnit
  let _ : Algebra A RatC := (IsLocalization.lift (M := prX.primeCompl) hyu).toAlgebra
  have hcAR : ∀ q : ℂ[X], algebraMap A RatC (algebraMap ℂ[X] A q) = algebraMap ℂ[X] RatC q := lift_eq (M := prX.primeCompl) hyu
  have : IsScalarTower ℂ[X] A RatC := of_algebraMap_eq fun q => (hcAR q).symm
  have : IsFractionRing A RatC := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization prX.primeCompl A RatC
  let _ : Algebra A (curveKC C) := ((algebraMap RatC (curveKC C)).comp (algebraMap A RatC)).toAlgebra
  have : IsScalarTower A RatC (curveKC C) := of_algebraMap_eq fun _ => rfl
  let _ : Algebra ℂ A := ((algebraMap ℂ[X] A).comp pC).toAlgebra
  have hCAK : ∀ c : ℂ, algebraMap A (curveKC C) (algebraMap ℂ A c) = algebraMap ℂ (curveKC C) c := fun c => by
      change ratCLift hg (algebraMap A RatC (algebraMap ℂ[X] A (pC c))) = _
      rw [hcAR]; exact (ratCLift hg).commutes c
  have : IsDiscreteValuationRing A := AtPrime.isDiscreteValuationRing_of_dedekind_domain ℂ[X]
      (fun h => Polynomial.X_ne_zero (span_singleton_eq_bot.mp h)) A
  have : CharZero RatC := ⟨fun m n h => Nat.cast_injective (R := ℂ) (Polynomial.C_injective
    (frInj ℂ[X] RatC (by simpa only [map_natCast] using h)))⟩
  have : Algebra.IsSeparable RatC ↥(curveKC C) := Algebra.IsSeparable.of_integral RatC ↥(curveKC C)
  let xA : A := algebraMap ℂ[X] A pX
  have hmaxA : maximalIdeal A = span {xA} := by
    rw [← AtPrime.map_eq_maximalIdeal prX A, Ideal.map_span, Set.image_singleton]
  obtain ⟨resA, hxA0, hresC, hres_sub⟩ := exists_resA_atX prX rfl (A := A) hmaxA
  exact place_zero_sum_aux C g A hCAK xA hmaxA
    (by change ratCLift hg (algebraMap A RatC xA) = g; rw [hcAR, ratCLift_X])
    (fun h0 => hg 0 (by rw [map_zero, h0])) resA hxA0 hresC hres_sub
    (ic_mem_pl C g hg hcAR)
lemma adjoin_integral_inv_and_finite {F L : Type*} [Field F] [Field L] [Algebra F L]
    {x : L} (hx : IsIntegral F x) :
    Module.Finite F (Algebra.adjoin F ({x} : Set L)) ∧ ∀ w ∈ Algebra.adjoin F ({x} : Set L), w ≠ 0 → w⁻¹ ∈ Algebra.adjoin F ({x} : Set L) := by
  have heq : (Algebra.adjoin F ({x} : Set L) : Set L) = (adjoin F ({x} : Set L) : Set L) :=
    congr_arg SetLike.coe (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hx.isAlgebraic).symm
  have : Module.Finite F (adjoin F ({x} : Set L)) := adjoin.finiteDimensional hx
  have hiff : ∀ z : L, z ∈ Algebra.adjoin F ({x} : Set L) ↔ z ∈ adjoin F ({x} : Set L) := fun z => Set.ext_iff.mp heq z
  let e : adjoin F ({x} : Set L) ≃ₗ[F] Algebra.adjoin F ({x} : Set L) :=
    { toFun := fun z => ⟨z.1, (hiff z.1).mpr z.2⟩, invFun := fun z => ⟨z.1, (hiff z.1).mp z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact ⟨Module.Finite.equiv e, fun w hw _ => (hiff w⁻¹).mpr (IntermediateField.inv_mem _ ((hiff w).mp hw))⟩
lemma isAlg_ratC_of_poly_rel {L : Type*} [Field L] [Algebra ℂ L] {g u : L}
    (hgL : ∀ c : ℂ, algebraMap ℂ L c ≠ g)
    (m : ℕ) (A : ℕ → ℂ[X]) (hAnz : ∃ j ∈ range m, A j ≠ 0)
    (hrel : ∑ j ∈ range m, paev u (A j) * g ^ j = 0) :
    let _ : Algebra RatC L := (ratCLift hgL).toRingHom.toAlgebra
    IsAlgebraic RatC u := by
  let _ : Algebra RatC L := (ratCLift hgL).toRingHom.toAlgebra
  let M : ℕ := (range m).sup fun j => (A j).natDegree + 1
  let B : ℕ → ℂ[X] := fun k => ∑ j ∈ range m, pC ((A j).coeff k) * pX ^ j
  let R : RatC[X] := ∑ k ∈ range M, pC (algebraMap ℂ[X] RatC (B k)) * pX ^ k
  obtain ⟨j₀, hj₀, hAj₀⟩ := hAnz
  have hk₀M : (A j₀).natDegree < M := le_sup (f := fun j => (A j).natDegree + 1) hj₀
  have hBk₀ : B (A j₀).natDegree ≠ 0 := fun h0 => (leadingCoeff_ne_zero.mpr hAj₀) (by
    have hc := congr_arg (fun p => p.coeff j₀) h0
    simp only [B, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
    rwa [sum_eq_single j₀ (fun j _ hj => if_neg (Ne.symm hj)) (fun h => absurd hj₀ h), if_pos rfl] at hc)
  have hRnz : R ≠ 0 := fun h0 => hBk₀ (frInj ℂ[X] RatC (by
    have hc := congr_arg (fun p => p.coeff (A j₀).natDegree) h0
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
    rw [sum_eq_single (A j₀).natDegree (fun k _ hk => if_neg (Ne.symm hk))
      (fun h => absurd (mem_range.mpr hk₀M) h), if_pos rfl] at hc
    exact hc.trans (map_zero _).symm))
  refine ⟨R, hRnz, ?_⟩
  have hevB : ∀ k, algebraMap RatC L (algebraMap ℂ[X] RatC (B k)) = ∑ j ∈ range m, algebraMap ℂ L ((A j).coeff k) * g ^ j := fun k => by
    change ratCLift hgL (algebraMap ℂ[X] RatC (B k)) = _; simp [ratCLift, B, map_sum]
  simp only [R, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hevB, sum_mul]
  rw [sum_comm]
  refine (sum_congr rfl fun j hj => ?_).trans hrel
  have hjM : (A j).natDegree < M := le_sup (f := fun i => (A i).natDegree + 1) hj
  have hAeq : paev u (A j) = ∑ k ∈ range M, algebraMap ℂ L ((A j).coeff k) * u ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (A j) hjM]; simp [map_sum]
  rw [hAeq, sum_mul]; exact sum_congr rfl fun _ _ => by ring
lemma two_gen_finite {K L : Type} [Field K] [Algebra ℂ K] [Field L] [Algebra ℂ L]
    {g : K} (hg : ∀ c : ℂ, algebraMap ℂ K c ≠ g) (ι : K →ₐ[ℂ] L) (x y : L)
    (hgen : ∀ z : L, ∃ a b : ST, aeval ![x, y] b ≠ 0 ∧ z * aeval ![x, y] b = aeval ![x, y] a)
    (P : ST) (hPnz : P ≠ 0) (hP0 : aeval ![x, y] P = 0) :
    let _ : Algebra RatC K := (ratCLift hg).toRingHom.toAlgebra
    Module.Finite RatC K := by
  classical
  let _ : Algebra RatC K := (ratCLift hg).toRingHom.toAlgebra
  have hgL : ∀ c : ℂ, algebraMap ℂ L c ≠ ι g := fun c hc => hg c (ι.injective ((ι.commutes c).trans hc))
  let _ : Algebra RatC L := (ratCLift hgL).toRingHom.toAlgebra
  have hpMem : ∀ {E : Type} [Field E] [Algebra E L] (F : IntermediateField E L)
      (hC : ∀ c : ℂ, algebraMap ℂ L c ∈ F) {u : L} (hu : u ∈ F) (q : ℂ[X]),
      paev u q ∈ F := by
    intro E _ _ F hC u hu q
    exact
    Polynomial.induction_on' q (fun a b ha hb => by
      rw [map_add]; exact F.add_mem ha hb) fun k c => by
      change paev u (pmon k c) ∈ F
      rw [Polynomial.aeval_monomial]; exact F.mul_mem (hC c) (F.toSubalgebra.pow_mem hu k)
  have hsMem : ∀ {E : Type} [Field E] [Algebra E L] (F : IntermediateField E L)
      (hC : ∀ c : ℂ, algebraMap ℂ L c ∈ F) (hx : x ∈ F) (hy : y ∈ F) (q : ST),
      aeval ![x, y] q ∈ F := by
    intro E _ _ F hC hx hy q
    rw [q.as_sum, map_sum]; refine F.sum_mem fun e _ => ?_
    rw [aeval_monomial, pSup e (subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two]
    exact F.mul_mem (hC _) (F.mul_mem (F.toSubalgebra.pow_mem hx _) (F.toSubalgebra.pow_mem hy _))
  have hfinL : ∀ (hx : IsAlgebraic RatC x)
      (hy : IsAlgebraic (adjoin RatC ({x} : Set L)) y),
      Module.Finite RatC L := fun hx hy => by
    let F1 := adjoin RatC ({x} : Set L)
    have : Module.Finite RatC F1 := adjoin.finiteDimensional hx.isIntegral
    let F2 := adjoin F1 ({y} : Set L)
    have : Module.Finite F1 F2 := adjoin.finiteDimensional hy.isIntegral
    have hC : ∀ c : ℂ, algebraMap ℂ L c ∈ F2 := fun c => ((ratCLift hgL).commutes c).symm ▸
      F2.algebraMap_mem ⟨_, F1.algebraMap_mem (algebraMap ℂ RatC c)⟩
    have hx2 : x ∈ F2 := F2.algebraMap_mem ⟨x, mem_adjoin_simple_self RatC x⟩
    have hy2 : y ∈ F2 := mem_adjoin_simple_self F1 y
    have htop : ∀ z : L, z ∈ F2 := fun z => by
      obtain ⟨a, b, hbn, hz⟩ := hgen z
      exact ((eq_div_iff hbn).mpr hz) ▸ F2.div_mem (hsMem F2 hC hx2 hy2 a) (hsMem F2 hC hx2 hy2 b)
    have : Module.Finite F1 L := Module.Finite.equiv
      { toFun := (sVal : F2 → L), invFun := fun z => ⟨z, htop z⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact Module.Finite.trans F1 L
  let dP : ℕ := P.support.sup (fun e => e 1) + 1
  let pj : ℕ → ℂ[X] := fun j => ∑ e ∈ P.support, if e 1 = j then pC (P.coeff e) * pX ^ e 0 else 0
  have hPev : ∑ j ∈ range dP, paev x (pj j) * y ^ j = 0 := by
    refine Eq.trans ?_ hP0; conv_rhs => rw [P.as_sum, map_sum]
    simp only [pj, map_sum, sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun e he => ?_
    have hed : e 1 < dP := Nat.lt_succ_of_le (le_sup (f := fun e : Fin 2 →₀ ℕ => e 1) he)
    rw [sum_eq_single (e 1) (fun j _ hj => by rw [if_neg hj.symm, map_zero, zero_mul])
      (fun h => absurd (mem_range.mpr hed) h), if_pos rfl, aeval_monomial,
      pSup e (subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_two]; simp [mul_assoc]
  have hmkY : ∀ {E : Type} [Field E] [Algebra E L] (F : IntermediateField E L)
      (hC : ∀ c : ℂ, algebraMap ℂ L c ∈ F) (hxF : x ∈ F) {j₁ : ℕ} (hj₁ : j₁ ∈ range dP)
      (hxj₁ : paev x (pj j₁) ≠ 0), IsAlgebraic F y := by
    intro E _ _ F hC hxF j₁ hj₁ hxj₁
    let Qy : F[X] := ∑ j ∈ range dP, pC ⟨_, hpMem F hC hxF (pj j)⟩ * pX ^ j
    refine ⟨Qy, fun h0 => hxj₁ (by
      have hc := congr_arg (fun p => (p.coeff j₁).1) h0
      simp only [Qy, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_zero, ZeroMemClass.coe_zero] at hc
      rwa [sum_eq_single j₁ (fun j _ hj => by simp [Ne.symm hj])
        (fun h => absurd hj₁ h), if_pos rfl] at hc), ?_⟩
    simpa only [Qy, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, IntermediateField.algebraMap_apply] using hPev
  have : Module.Finite RatC L := by
    by_cases hex : ∃ j ∈ range dP, paev x (pj j) ≠ 0
    · obtain ⟨j₁, hj₁, hxj₁⟩ := hex
      let Kx := adjoin ℂ ({x} : Set L)
      have hyKx := hmkY Kx Kx.algebraMap_mem (mem_adjoin_simple_self ℂ x) hj₁ hxj₁
      let Fy := adjoin Kx ({y} : Set L)
      have : Module.Finite Kx Fy := adjoin.finiteDimensional hyKx.isIntegral
      have htopKx : ∀ z : L, z ∈ Fy := fun z => by
        obtain ⟨a, b, hbn, hz⟩ := hgen z
        have hC := fun c : ℂ => Fy.algebraMap_mem ⟨_, Kx.algebraMap_mem c⟩
        have hxF := Fy.algebraMap_mem ⟨x, mem_adjoin_simple_self ℂ x⟩
        have hyF := mem_adjoin_simple_self Kx y
        exact ((eq_div_iff hbn).mpr hz) ▸ Fy.div_mem (hsMem Fy hC hxF hyF a) (hsMem Fy hC hxF hyF b)
      have : Module.Finite Kx L := Module.Finite.equiv
        { toFun := (sVal : Fy → L), invFun := fun z => ⟨z, htopKx z⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      obtain ⟨Qg, hQgm, hQg0⟩ := Algebra.IsIntegral.isIntegral (R := Kx) (ι g)
      have hkx : ∀ w : Kx, ∃ a, ∃ b : ℂ[X], paev x b ≠ 0 ∧ w.1 * paev x b = paev x a := fun w => by
        let S : IntermediateField ℂ L :=
          { carrier := {z | ∃ a b : ℂ[X], paev x b ≠ 0 ∧
              z * paev x b = paev x a}
            add_mem' := fun ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ => ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, by
                simp only [map_add, map_mul]; linear_combination h₁ * paev x b₂ + h₂ * paev x b₁⟩
            zero_mem' := ⟨0, 1, by simp, by simp⟩
            mul_mem' := fun ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ => ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, by
                rw [map_mul, map_mul, mul_mul_mul_comm, h₁, h₂]⟩
            one_mem' := ⟨1, 1, by simp, by simp⟩
            algebraMap_mem' := fun c => ⟨pC c, 1, by simp, by simp⟩
            inv_mem' := fun {z} ⟨a, b, hb, h⟩ => if hz : z = 0 then ⟨0, 1, by simp, by simp [hz]⟩
              else ⟨b, a, by rw [← h]; exact mul_ne_zero hz hb, by rw [← h, inv_mul_cancel_left₀ hz]⟩ }
        have hxS : x ∈ S := ⟨pX, 1, by simp, by simp⟩
        exact (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxS)) w.2
      let m := Qg.natDegree + 1
      choose fa fb hfb hfab using fun j => hkx (Qg.coeff j)
      let D : ℂ[X] := ∏ j ∈ range m, fb j
      let A : ℕ → ℂ[X] := fun j => fa j * ((range m).erase j).prod fb
      have hAev : ∀ j ∈ range m, paev x (A j) = (Qg.coeff j).1 * paev x D := fun j hj => by
        dsimp only [A]
        rw [show D = fb j * ((range m).erase j).prod fb from
          (mul_prod_erase _ fb hj).symm, map_mul, map_mul, ← mul_assoc, ← hfab j]
      have hDnz : paev x D ≠ 0 := by
        rw [map_prod]; exact prod_ne_zero_iff.mpr fun j _ => hfb j
      have hxAlg : IsAlgebraic RatC x := isAlg_ratC_of_poly_rel hgL m A
        ⟨Qg.natDegree, mem_range.mpr (Nat.lt_succ_self _), fun h0 => hDnz (by
          have := hAev Qg.natDegree (mem_range.mpr (Nat.lt_succ_self _))
          rwa [h0, map_zero, hQgm.coeff_natDegree, OneMemClass.coe_one, one_mul, eq_comm] at this)⟩
        (by have hsum_eq : ∑ j ∈ range m, paev x (A j) * (ι g) ^ j = paev x D * paev (ι g) Qg := by
              have hQsum : paev (ι g) Qg = ∑ j ∈ range m, algebraMap Kx L (Qg.coeff j) * (ι g) ^ j := eval₂_eq_sum_range (algebraMap Kx L) (ι g)
              rw [hQsum, mul_sum]
              refine sum_congr rfl fun j hj => ?_
              rw [hAev j hj, IntermediateField.algebraMap_apply]; ring
            rw [hsum_eq, show paev (ι g) Qg = 0 from hQg0, mul_zero])
      exact hfinL hxAlg (hmkY _ (fun c => ((ratCLift hgL).commutes c).symm ▸
        IntermediateField.algebraMap_mem _ (algebraMap ℂ RatC c))
        (mem_adjoin_simple_self RatC x) hj₁ hxj₁)
    · push Not at hex
      obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr
        (fun h => hPnz (MvPolynomial.support_eq_empty.mp h))
      have hpj₀ : pj (e₀ 1) ≠ 0 := fun h0 => (mSup.mp he₀) (by
        have hc := congr_arg (fun p => p.coeff (e₀ 0)) h0
        simp only [pj, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
        rw [sum_eq_single e₀ (fun e _ he => by
            split_ifs with h1
            · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
              exact if_neg fun h0' => he (by ext i; fin_cases i; exacts [h0'.symm, h1])
            · exact Polynomial.coeff_zero _)
          (fun h => absurd he₀ h), if_pos rfl, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          if_pos rfl, mul_one] at hc
        exact hc)
      have hx0 := hex _ (mem_range.mpr (Nat.lt_succ_of_le
        (le_sup (f := fun e : Fin 2 →₀ ℕ => e 1) he₀)))
      obtain ⟨cx, hcx⟩ : ∃ cx : ℂ, algebraMap ℂ L cx = x := by
        by_contra hnc; push Not at hnc
        exact hpj₀ (aeval_injective_of_not_const hnc (hx0.trans (map_zero _).symm))
      obtain ⟨ag, bg, hbgn, hgy⟩ := hgen (ι g)
      let py : ST →ₐ[ℂ] ℂ[X] := aeval ![pC cx, pX]
      have hpy : ∀ q : ST, paev y (py q) = aeval ![x, y] q := fun q => by
        have he : (paev y).comp py = aeval ![x, y] := algHom_ext fun i => by fin_cases i <;> simp [py, hcx]
        exact AlgHom.congr_fun he q
      obtain ⟨Ry, hRyn, hRy0⟩ : IsAlgebraic RatC y := isAlg_ratC_of_poly_rel hgL 2
        (fun j => if j = 0 then py ag else -py bg)
        ⟨1, by simp, fun h0 => hbgn (by
          simp only [one_ne_zero, ↓reduceIte, neg_eq_zero] at h0; rw [← hpy, h0, map_zero])⟩
        (by simp only [sum_range_succ, Finset.sum_range_zero, zero_add, ↓reduceIte, one_ne_zero, pow_zero, pow_one, mul_one, map_neg, hpy]; linear_combination -hgy)
      refine hfinL ⟨pX - pC (algebraMap ℂ RatC cx), Polynomial.X_sub_C_ne_zero _, by
          simp [show algebraMap RatC L (algebraMap ℂ RatC cx) = x from
            ((ratCLift hgL).commutes cx).trans hcx]⟩ ?_
      exact ⟨Ry.map (algebraMap RatC _), (Polynomial.map_ne_zero_iff (algebraMap RatC _).injective).mpr hRyn, by rwa [Polynomial.aeval_map_algebraMap]⟩
  let ιlin : K →ₗ[RatC] L :=
    { toFun := ι, map_add' := map_add ι,
      map_smul' := fun r z => by
        change ι (ratCLift hg r * z) = ratCLift hgL r * ι z
        rw [map_mul]; congr 1
        have hc : (ι.comp (ratCLift hg)).toRingHom = (ratCLift hgL).toRingHom := by
          apply IsLocalization.ringHom_ext (nonZeroDivisors ℂ[X])
          refine Polynomial.ringHom_ext' (RingHom.ext fun c => by simp [ratCLift, ι.commutes]) ?_
          simp [ratCLift]
        exact DFunLike.congr_fun hc r }
  exact Module.Finite.of_injective ιlin ι.injective
lemma curveKC_finite (C : X0.IrredCurve) (g : curveKC C)
    (hg : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ g) :
    let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra
    Module.Finite RatC (curveKC C) := by
  have htwo_gen : ∀ (L : Type) [Field L] [Algebra ℂ L] (ι : curveKC C →ₐ[ℂ] L)
      (x y : L) (hgen : ∀ z : L, ∃ a b : ST, aeval ![x, y] b ≠ 0 ∧ z * aeval ![x, y] b = aeval ![x, y] a)
      (P : ST) (hPnz : P ≠ 0) (hP0 : aeval ![x, y] P = 0),
      let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra
      Module.Finite RatC (curveKC C) :=
    fun _ _ _ ι x y hgen P hPnz hP0 => two_gen_finite hg ι x y hgen P hPnz hP0
  have hline_emb : ∀ (a b : Fin 5), a ≠ b → C.1 = lnId a b → ∃ ι : curveKC C →ₐ[ℂ] RatC, True := fun a b hne hC => by
    let dehom : ST →ₐ[ℂ] ℂ[X] := aeval ![1, pX]
    have hhom_nz : ∀ (d : ℕ) (f : P4), f.IsHomogeneous d → f ∉ C.1 → dehom (lineProj a b f) ≠ 0 := by
      intro d f hfh hnf h0
      apply hnf; rw [hC]; change lineProj a b f = 0
      have hlh : (lineProj a b f).IsHomogeneous d := by
        rw [f.as_sum, map_sum]; refine isHomog_sum fun m hm => ?_
        have hmd : ∑ i : Fin 5, m i = d := by
          simpa [weight_apply, sum_fintype] using
            hfh (mSup.mp hm)
        rw [lineProj_monomial]
        by_cases hs : ∀ i : Fin 5, i ≠ a → i ≠ b → m i = 0
        · have hd' : d = m a + m b := by
            rw [← hmd, ← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ b⟩), sum_eq_zero fun i hi => hs i
                (mem_erase.mp (mem_erase.mp hi).2).1
                (mem_erase.mp hi).1, add_zero]
          rw [pSup m (s := ({a, b} : Finset (Fin 5))) (fun i hi => by
              simp only [mem_insert, mem_singleton]
              by_contra hn; push Not at hn
              exact Finsupp.mem_support_iff.mp hi (hs i hn.1 hn.2)) _ (fun _ _ => pow_zero _),
            prod_pair hne, hd']
          have hlp_a : lineProj a b (mX a) = mX 0 := by simp [lineProj]
          have hlp_b : lineProj a b (mX b) = mX 1 := by simp [lineProj, hne.symm]
          rw [hlp_a, hlp_b]
          simpa only [zero_add, one_mul] using (ihC (Fin 2) (f.coeff m)).mul
            (((ihX ℂ (0 : Fin 2)).pow (m a)).mul
              ((ihX ℂ (1 : Fin 2)).pow (m b)))
        · push Not at hs; obtain ⟨i, hia, hib, hmi⟩ := hs
          rw [Finsupp.prod, prod_eq_zero (Finsupp.mem_support_iff.mpr hmi)
            (by simp [lineProj, hia, hib, zero_pow hmi]), mul_zero]
          exact ih0 _ _ _
      ext m; rw [coeff_zero]; by_contra hcm
      have hmd : m 0 + m 1 = d := by
        simpa [weight_apply, sum_fintype, Fin.sum_univ_two] using hlh hcm
      have hc := congr_arg (fun F => F.coeff (m 1)) h0
      rw [(lineProj a b f).as_sum, map_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_zero, sum_eq_single m (fun k hk hkm => by
          have hkd : k 0 + k 1 = d := by
            simpa [weight_apply, sum_fintype, Fin.sum_univ_two] using
              hlh (mSup.mp hk)
          change (dehom (monomial k _)).coeff (m 1) = 0
          simp only [dehom, aeval_monomial, Polynomial.algebraMap_eq]
          rw [pSup _ (subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two]
          simp only [Fin.isValue, cons_val_zero, cons_val_one, one_pow, one_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [if_neg fun he => hkm (by ext j; fin_cases j <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at he ⊢; omega)), mul_zero])
        (fun hn => absurd (mSup.mpr hcm) hn)] at hc
      change (dehom (monomial m _)).coeff (m 1) = 0 at hc
      simp only [dehom, aeval_monomial, Polynomial.algebraMap_eq] at hc
      rw [pSup _ (subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two] at hc
      simp at hc; exact hcm hc
    let evalH : P4 → RatC := fun f => algebraMap ℂ[X] RatC (dehom (lineProj a b f))
    have hwd : ∀ d₁ f₁ g₁ d₂ f₂ g₂, f₁.IsHomogeneous d₁ → g₁.IsHomogeneous d₁ → g₁ ∉ C.1 → f₂.IsHomogeneous d₂ → g₂.IsHomogeneous d₂ → g₂ ∉ C.1 → C.toFrac f₁ * (C.toFrac g₁)⁻¹ = C.toFrac f₂ * (C.toFrac g₂)⁻¹ →
        evalH f₁ * (evalH g₁)⁻¹ = evalH f₂ * (evalH g₂)⁻¹ := by
      intro d₁ f₁ g₁ d₂ f₂ g₂ _ hg₁ hng₁ _ hg₂ hng₂ heq
      have h1 : evalH g₁ ≠ 0 := (map_ne_zero_iff _
        (frInj ℂ[X] RatC)).mpr (hhom_nz d₁ g₁ hg₁ hng₁)
      have h2 : evalH g₂ ≠ 0 := (map_ne_zero_iff _
        (frInj ℂ[X] RatC)).mpr (hhom_nz d₂ g₂ hg₂ hng₂)
      have hg1n := ctf_nz hng₁; have hg2n := ctf_nz hng₂
      have hmem : f₁ * g₂ - f₂ * g₁ ∈ C.1 := mem_curve_of_toFrac_eq C (by
        rw [tfc_mul, tfc_mul]
        calc C.toFrac f₁ * C.toFrac g₂
            = C.toFrac f₁ * (C.toFrac g₁)⁻¹ * C.toFrac g₁ * C.toFrac g₂ := by
                rw [inv_mul_cancel_right₀ hg1n]
          _ = C.toFrac f₂ * (C.toFrac g₂)⁻¹ * C.toFrac g₂ * C.toFrac g₁ := by rw [heq]; ring
          _ = C.toFrac f₂ * C.toFrac g₁ := by rw [inv_mul_cancel_right₀ hg2n])
      rw [hC] at hmem
      have hev : evalH f₁ * evalH g₂ = evalH f₂ * evalH g₁ := sub_eq_zero.mp (by
        simp only [evalH, ← map_mul, ← map_sub]; rw [show lineProj a b _ = 0 from hmem]; simp)
      apply mul_right_cancel₀ (mul_ne_zero h1 h2)
      calc evalH f₁ * (evalH g₁)⁻¹ * (evalH g₁ * evalH g₂)
          = evalH f₁ * (evalH g₁)⁻¹ * evalH g₁ * evalH g₂ := by ring
        _ = evalH f₂ * (evalH g₂)⁻¹ * evalH g₂ * evalH g₁ := by
            rw [inv_mul_cancel_right₀ h1, hev, inv_mul_cancel_right₀ h2]
        _ = _ := by ring
    let fn : curveKC C → RatC := fun s =>
      let d := choose s.2
      let f := choose (choose_spec s.2)
      let g := choose (choose_spec (choose_spec s.2))
      evalH f * (evalH g)⁻¹
    have hfn : ∀ (s : curveKC C) d f g, f.IsHomogeneous d → g.IsHomogeneous d → g ∉ C.1 → s.1 * C.toFrac g = C.toFrac f → fn s = evalH f * (evalH g)⁻¹ := by
      intro s d f g hf hg' hng hsg
      have hs := choose_spec (choose_spec (choose_spec s.2))
      exact hwd _ _ _ d f g hs.1 hs.2.1 hs.2.2.1 hf hg' hng
        ((eq_mul_inv_of_mul_eq₀ (ctf_nz hs.2.2.1) hs.2.2.2).symm.trans
          (eq_mul_inv_of_mul_eq₀ (ctf_nz hng) hsg))
    refine ⟨{
      toFun := fn
      map_one' := (hfn 1 0 1 1 (ih1 _ _)
        (ih1 _ _) C.2.1.2.1.one_notMem (by simp)).trans
        (by simp [evalH])
      map_mul' := fun s₁ s₂ => by
        obtain ⟨d₁, f₁, g₁, hf₁, hg₁, hng₁, h1⟩ := s₁.2
        obtain ⟨d₂, f₂, g₂, hf₂, hg₂, hng₂, h2⟩ := s₂.2
        rw [hfn s₁ d₁ f₁ g₁ hf₁ hg₁ hng₁ h1, hfn s₂ d₂ f₂ g₂ hf₂ hg₂ hng₂ h2, hfn (s₁ * s₂) (d₁ + d₂) (f₁ * f₂) (g₁ * g₂) (hf₁.mul hf₂) (hg₁.mul hg₂)
            (fun hm => (C.2.1.2.1.mem_or_mem hm).elim hng₁ hng₂)
            (by change s₁.1 * s₂.1 * C.toFrac (g₁ * g₂) = C.toFrac (f₁ * f₂)
                rw [tfc_mul, tfc_mul]
                calc _ = (s₁.1 * C.toFrac g₁) * (s₂.1 * C.toFrac g₂) := by ring
                  _ = _ := by rw [h1, h2])]
        simp only [evalH, map_mul, mul_inv_rev]; ring
      map_zero' := (hfn 0 0 0 1 (ih0 _ _ _)
        (ih1 _ _) C.2.1.2.1.one_notMem
        (by simp [IrredCurve.toFrac])).trans
        (by simp [evalH])
      map_add' := fun s₁ s₂ => by
        obtain ⟨d₁, f₁, g₁, hf₁, hg₁, hng₁, h1⟩ := s₁.2
        obtain ⟨d₂, f₂, g₂, hf₂, hg₂, hng₂, h2⟩ := s₂.2
        have he1 : evalH g₁ ≠ 0 := (map_ne_zero_iff _
          (frInj ℂ[X] RatC)).mpr (hhom_nz d₁ g₁ hg₁ hng₁)
        have he2 : evalH g₂ ≠ 0 := (map_ne_zero_iff _
          (frInj ℂ[X] RatC)).mpr (hhom_nz d₂ g₂ hg₂ hng₂)
        rw [hfn s₁ d₁ f₁ g₁ hf₁ hg₁ hng₁ h1, hfn s₂ d₂ f₂ g₂ hf₂ hg₂ hng₂ h2, hfn (s₁ + s₂) (d₁ + d₂) (f₁ * g₂ + g₁ * f₂) (g₁ * g₂)
            ((hf₁.mul hg₂).add (hg₁.mul hf₂)) (hg₁.mul hg₂)
            (fun hm => (C.2.1.2.1.mem_or_mem hm).elim hng₁ hng₂)
            (by change (s₁.1 + s₂.1) * C.toFrac (g₁ * g₂) = C.toFrac (f₁ * g₂ + g₁ * f₂)
                rw [toFracC_add, tfc_mul, tfc_mul, tfc_mul]
                linear_combination C.toFrac g₂ * h1 + C.toFrac g₁ * h2)]
        simp only [evalH, map_add, map_mul] at he1 he2 ⊢
        field_simp [he1, he2]
      commutes' := fun c => (hfn (algebraMap ℂ _ c) 0 (mC c) 1
        (ihC _ _) (ih1 _ _)
        C.2.1.2.1.one_notMem (by simp [IrredCurve.toFrac]; rfl)).trans
        (by simp [evalH]; rfl) }, trivial⟩
  have hratC_gen : ∀ z : RatC, ∃ a b : ST, aeval ![algebraMap ℂ[X] RatC pX, (0 : RatC)] b ≠ 0 ∧ z * aeval ![algebraMap ℂ[X] RatC pX, (0 : RatC)] b = aeval ![algebraMap ℂ[X] RatC pX, (0 : RatC)] a := by
    intro z
    obtain ⟨⟨p, q⟩, rfl⟩ := mk'_surjective (nonZeroDivisors ℂ[X]) z
    let lift : ℂ[X] → ST := fun F => F.support.sum fun n => mC (F.coeff n) * mX 0 ^ n
    have hlift : ∀ F : ℂ[X], aeval ![algebraMap ℂ[X] RatC pX, (0 : RatC)] (lift F) = algebraMap ℂ[X] RatC F := fun F => by
      conv_rhs => rw [F.as_sum_support]
      simp only [lift, map_sum, map_mul, map_pow, aeval_X, cons_val_zero, ← Polynomial.C_mul_X_pow_eq_monomial, aeval_C]
      refine sum_congr rfl fun n _ => ?_
      congr 1
    exact ⟨lift p, lift q.1, (hlift q.1).symm ▸
      to_map_ne_zero_of_mem_nonZeroDivisors q.2,
      by rw [hlift, hlift, mk'_spec]⟩
  rcases (isIrredCurve_iff C.1).mp C.2 with h1 | h2 | ⟨h, hh, hCh⟩
  · obtain ⟨ι, _⟩ := hline_emb 1 3 (Fin.ne_of_val_ne (by omega)) h1
    exact htwo_gen RatC ι (algebraMap _ RatC pX) 0 hratC_gen
      (mX 1) (irred_X_st 1).ne_zero (by simp)
  · obtain ⟨ι, _⟩ := hline_emb 2 3 (Fin.ne_of_val_ne (by omega)) h2
    exact htwo_gen RatC ι (algebraMap _ RatC pX) 0 hratC_gen
      (mX 1) (irred_X_st 1).ne_zero (by simp)
  · have : (span ({h} : Set ST)).IsPrime := (span_singleton_prime hh.ne_zero).mpr hh.prime
    let L : Type := FractionRing (ST ⧸ span ({h} : Set ST))
    let _ : Algebra ℂ L := ((algebraMap (ST ⧸ span ({h} : Set ST)) L).comp
      ((Ideal.Quotient.mk _).comp mC)).toAlgebra
    let evalH : P4 → L := fun f => algebraMap (ST ⧸ span ({h} : Set ST)) L (Ideal.Quotient.mk _ (hom0 f))
    have hhom_nz : ∀ (d : ℕ) (f : P4), f.IsHomogeneous d → f ∉ C.1 → evalH f ≠ 0 := by
      intro d f hfh hnf h0
      have hdvd : h ∣ hom0 f := mem_span_singleton.mp (eq_zero_iff_mem.mp
        (frInj _ L (h0.trans (map_zero _).symm)))
      exact hnf (hCh ▸ fun k => by
        by_cases hk : k = d
        · subst hk; rwa [(hc_self hfh)]
        · rw [homComp_ne hfh (Ne.symm hk), map_zero]; exact dvd_zero h)
    let fn : curveKC C → L := fun s =>
      let f := choose (choose_spec s.2)
      let g' := choose (choose_spec (choose_spec s.2))
      evalH f * (evalH g')⁻¹
    have hfn : ∀ (s : curveKC C) d f g', f.IsHomogeneous d → g'.IsHomogeneous d → g' ∉ C.1 → s.1 * C.toFrac g' = C.toFrac f → fn s = evalH f * (evalH g')⁻¹ := by
      intro s d f g' hf hg' hng hsg
      have hs := choose_spec (choose_spec (choose_spec s.2))
      set f₁ := choose (choose_spec s.2)
      set g₁ := choose (choose_spec (choose_spec s.2))
      have he1 := hhom_nz _ g₁ hs.2.1 hs.2.2.1
      have he2 := hhom_nz d g' hg' hng
      set d₁ := choose s.2
      have hg1n := ctf_nz hs.2.2.1; have hgn := ctf_nz hng
      have hmem : f₁ * g' - f * g₁ ∈ C.1 := mem_curve_of_toFrac_eq C (by
        rw [tfc_mul, tfc_mul]
        calc C.toFrac f₁ * C.toFrac g' = s.1 * C.toFrac g₁ * C.toFrac g' := by rw [hs.2.2.2]
          _ = s.1 * C.toFrac g' * C.toFrac g₁ := by ring
          _ = C.toFrac f * C.toFrac g₁ := by rw [hsg])
      rw [hCh] at hmem
      have hdvd : h ∣ hom0 (f₁ * g' - f * g₁) := by
        have hh1 : (f₁ * g').IsHomogeneous (d₁ + d) := hs.1.mul hg'
        have hh2 : (f * g₁).IsHomogeneous (d₁ + d) := add_comm d d₁ ▸ hf.mul hs.2.1
        have := hmem (d₁ + d); rwa [hc_self (hh1.sub hh2)] at this
      have hev : evalH f₁ * evalH g' = evalH f * evalH g₁ := sub_eq_zero.mp (by
        simp only [evalH, ← map_mul, ← map_sub]
        rw [eq_zero_iff_mem.mpr (mem_span_singleton.mpr hdvd), map_zero])
      change evalH f₁ * (evalH g₁)⁻¹ = evalH f * (evalH g')⁻¹
      apply mul_right_cancel₀ (mul_ne_zero he1 he2)
      calc evalH f₁ * (evalH g₁)⁻¹ * (evalH g₁ * evalH g')
          = evalH f₁ * (evalH g₁)⁻¹ * evalH g₁ * evalH g' := by ring
        _ = evalH f * (evalH g')⁻¹ * evalH g' * evalH g₁ := by
            rw [inv_mul_cancel_right₀ he1, hev, inv_mul_cancel_right₀ he2]
        _ = _ := by ring
    let ι : curveKC C →ₐ[ℂ] L :=
      { toFun := fn
        map_one' := (hfn 1 0 1 1 (ih1 _ _)
          (ih1 _ _) C.2.1.2.1.one_notMem (by simp [IrredCurve.toFrac])).trans
          (by simp [evalH])
        map_mul' := fun s₁ s₂ => by
          obtain ⟨d₁, f₁, g₁, hf₁, hg₁, hng₁, h1⟩ := s₁.2
          obtain ⟨d₂, f₂, g₂, hf₂, hg₂, hng₂, h2⟩ := s₂.2
          rw [hfn s₁ d₁ f₁ g₁ hf₁ hg₁ hng₁ h1, hfn s₂ d₂ f₂ g₂ hf₂ hg₂ hng₂ h2, hfn (s₁ * s₂) (d₁ + d₂) (f₁ * f₂) (g₁ * g₂) (hf₁.mul hf₂) (hg₁.mul hg₂)
              (fun hm => (C.2.1.2.1.mem_or_mem hm).elim hng₁ hng₂)
              (by change s₁.1 * s₂.1 * C.toFrac (g₁ * g₂) = C.toFrac (f₁ * f₂)
                  rw [tfc_mul, tfc_mul]
                  calc _ = (s₁.1 * C.toFrac g₁) * (s₂.1 * C.toFrac g₂) := by ring
                    _ = _ := by rw [h1, h2])]
          simp only [evalH, map_mul, mul_inv_rev]; ring
        map_zero' := (hfn 0 0 0 1 (ih0 _ _ _)
          (ih1 _ _) C.2.1.2.1.one_notMem (by simp [IrredCurve.toFrac])).trans
          (by simp [evalH])
        map_add' := fun s₁ s₂ => by
          obtain ⟨d₁, f₁, g₁, hf₁, hg₁, hng₁, h1⟩ := s₁.2
          obtain ⟨d₂, f₂, g₂, hf₂, hg₂, hng₂, h2⟩ := s₂.2
          have he1 := hhom_nz d₁ g₁ hg₁ hng₁
          have he2 := hhom_nz d₂ g₂ hg₂ hng₂
          rw [hfn s₁ d₁ f₁ g₁ hf₁ hg₁ hng₁ h1, hfn s₂ d₂ f₂ g₂ hf₂ hg₂ hng₂ h2, hfn (s₁ + s₂) (d₁ + d₂) (f₁ * g₂ + g₁ * f₂) (g₁ * g₂)
              ((hf₁.mul hg₂).add (hg₁.mul hf₂)) (hg₁.mul hg₂)
              (fun hm => (C.2.1.2.1.mem_or_mem hm).elim hng₁ hng₂)
              (by change (s₁.1 + s₂.1) * C.toFrac (g₁ * g₂) = C.toFrac (f₁ * g₂ + g₁ * f₂)
                  rw [toFracC_add, tfc_mul, tfc_mul, tfc_mul]
                  linear_combination C.toFrac g₂ * h1 + C.toFrac g₁ * h2)]
          have he12 : evalH (g₁ * g₂) = evalH g₁ * evalH g₂ := by simp [evalH]
          have hefg : evalH (f₁ * g₂ + g₁ * f₂) = evalH f₁ * evalH g₂ + evalH g₁ * evalH f₂ := by simp [evalH]
          rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, div_add_div _ _ he1 he2, he12, hefg]
        commutes' := fun c => (hfn (algebraMap ℂ _ c) 0 (mC c) 1
          (ihC _ _) (ih1 _ _)
          C.2.1.2.1.one_notMem (by simp [IrredCurve.toFrac]; rfl)).trans (by simp [evalH]; rfl) }
    let xL : L := algebraMap _ L (Ideal.Quotient.mk (span ({h} : Set ST)) (mX 0))
    let yL : L := algebraMap _ L (Ideal.Quotient.mk (span ({h} : Set ST)) (mX 1))
    have haevL : ∀ w : ST, aeval ![xL, yL] w = algebraMap _ L (Ideal.Quotient.mk (span ({h} : Set ST)) w) := fun w => by
      have hc : (aeval ![xL, yL]).toRingHom = (algebraMap _ L).comp (Ideal.Quotient.mk (span ({h} : Set ST))) := by
        apply ringHom_ext
        · intro c; simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; rw [show algebraMap ℂ L c = algebraMap (ST ⧸ span ({h} : Set ST)) L (algebraMap ℂ _ c) from rfl]; rfl
        · intro j; fin_cases j <;> simp [xL, yL]
      exact DFunLike.congr_fun hc w
    refine htwo_gen L ι xL yL (fun z => ?_) h hh.ne_zero
      (by rw [haevL, show Ideal.Quotient.mk (span ({h} : Set ST)) h = 0 from
            eq_zero_iff_mem.mpr (subset_span rfl), map_zero])
    obtain ⟨⟨qa, qb⟩, rfl⟩ := mk'_surjective (nonZeroDivisors (ST ⧸ span ({h} : Set ST))) z
    obtain ⟨a, rfl⟩ := mk_surjective qa
    obtain ⟨b, hb⟩ := mk_surjective qb.1
    exact ⟨a, b, by rw [haevL, hb]; exact to_map_ne_zero_of_mem_nonZeroDivisors qb.2, by rw [haevL, haevL, hb, mk'_spec]⟩

/-! ### Section 4B: Place orders, product formula, projective centers, and intersection pairing -/

lemma place_hasOrder_all {C : X0.IrredCurve} (V : C.Place) {s : C.AmbientFrac}
    (hs : C.IsRatFunc s) (hsnz : s ≠ 0) : ∃ m : ℤ, V.HasOrder s m := by
  obtain ⟨w, hw, hnw⟩ := V.2.2.2.2.2.2.2
  have hwnz : w ≠ 0 := fun h0 => hnw (h0 ▸ by simpa [IrredCurve.toFrac] using V.2.2.1 0)
  let g : curveKC C := ⟨w⁻¹, (curveKC C).inv_mem hw⟩
  have hgmax : V.IsMax g.1 := ⟨(V.2.2.2.2.2.2.1 w hw hwnz).resolve_left hnw, Or.inr (by simpa [g] using hnw)⟩
  have hg_nc : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ g := fun c hc => by
    by_cases hc0 : c = 0
    · exact inv_ne_zero hwnz (by simpa [g, hc0, IrredCurve.toFrac] using
        (congr_arg sVal hc).symm)
    · apply hnw
      have h1 : w = C.toFrac (mC c⁻¹) := by
        have := congr_arg sVal hc
        rw [curveKC_algC_val] at this; change C.toFrac (mC c) = w⁻¹ at this
        rw [← inv_inv w, ← this]
        exact inv_eq_of_mul_eq_one_left (toFracC_C_inv_mul C hc0)
      rw [h1]; exact V.2.2.1 c⁻¹
  obtain ⟨_, _, _, hall, _⟩ := place_zero_sum C g hg_nc (curveKC_finite C g hg_nc)
  exact hall V hgmax ⟨s, hs⟩ (fun h0 => hsnz (congr_arg sVal h0))
lemma place_hasOrder_unit {C : X0.IrredCurve} (V : C.Place) {u : C.AmbientFrac}
    (hunz : u ≠ 0) (hu : u ∈ V.1) (hui : u⁻¹ ∈ V.1) : V.HasOrder u 0 := by
  obtain ⟨_, π, _, hπ, _, hmπ, hgen, _, _, _⟩ := place_hasOrder_all V (V.2.1 u hu) hunz
  exact ⟨π, u, hπ, hunz, hmπ, hgen, hu, hui, by simp⟩
lemma place_hasOrder_unique {C : X0.IrredCurve} {V : C.Place} {s : C.AmbientFrac} {m₁ m₂ : ℤ}
    (h1 : V.HasOrder s m₁) (h2 : V.HasOrder s m₂) : m₁ = m₂ := by
  have h1V : (1 : C.AmbientFrac) ∈ V.1 := by
    simpa [IrredCurve.toFrac] using V.2.2.1 1
  have hmul : ∀ {a b}, a ∈ V.1 → b ∈ V.1 → a * b ∈ V.1 := fun ha hb => V.2.2.2.2.2.1 _ ha _ hb
  have hpow : ∀ {a} (k : ℕ), a ∈ V.1 → a ^ k ∈ V.1 := fun k ha => by
    induction k with
    | zero => simpa using h1V
    | succ k ih => rw [pow_succ]; exact hmul ih ha
  obtain ⟨π₁, u₁, hπ₁, hu₁, hmπ₁, hgen₁, hu₁V, hui₁V, hs₁⟩ := h1
  obtain ⟨π₂, u₂, _, hu₂, hmπ₂, hgen₂, hu₂V, hui₂V, hs₂⟩ := h2
  obtain ⟨b₁, hb₁V, hb₁⟩ := hgen₁ π₂ hmπ₂
  obtain ⟨b₂, hb₂V, hb₂⟩ := hgen₂ π₁ hmπ₁
  have hb₁₂ : b₂ * b₁ = 1 := mul_left_cancel₀ hπ₁ (by
    calc π₁ * (b₂ * b₁) = π₂ * b₂ := by rw [hb₁]; ring
      _ = π₁ * 1 := by rw [← hb₂, mul_one])
  have hb1nz : b₁ ≠ 0 := right_ne_zero_of_mul (hb₁₂ ▸ one_ne_zero)
  have hbz : ∀ m : ℤ, b₁ ^ m ∈ V.1 := fun m => by
    cases m with
    | ofNat k => simpa using hpow k hb₁V
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow, inv_eq_of_mul_eq_one_left hb₁₂]; exact hpow (k + 1) hb₂V
  have hfalse : ∀ (k : ℕ) {w}, w ∈ V.1 → π₁ ^ (k + 1) * w = 1 → False := fun k w hw heq => (hmπ₁.2.resolve_left hπ₁) (inv_eq_of_mul_eq_one_right (by
      rw [pow_succ', mul_assoc] at heq; exact heq) ▸ hmul (hpow k hmπ₁.1) hw)
  have heq : u₁ * π₁ ^ m₁ = (u₂ * b₁ ^ m₂) * π₁ ^ m₂ := by
    rw [← hs₁, hs₂, hb₁, mul_zpow]; ring
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, hk⟩ := Int.lt.dest hlt
    refine hfalse k (hmul (hmul hu₂V (hbz m₂)) hui₁V) ?_
    have : π₁ ^ (m₂ - m₁) * (u₂ * b₁ ^ m₂ * u₁⁻¹) = 1 := by
      rw [zpow_sub₀ hπ₁]; field_simp [hπ₁, hu₁]; linear_combination heq.symm
    rwa [show m₂ - m₁ = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast] at this
  · obtain ⟨k, hk⟩ := Int.lt.dest hgt
    refine hfalse k (hmul hu₁V (hmul hui₂V (hbz (-m₂)))) ?_
    have : π₁ ^ (m₁ - m₂) * (u₁ * (u₂⁻¹ * (b₁ ^ m₂)⁻¹)) = 1 := by
      rw [zpow_sub₀ hπ₁]; field_simp [hπ₁, hu₂, zpow_ne_zero m₂ hb1nz]; linear_combination heq
    rwa [show m₁ - m₂ = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast, ← zpow_neg] at this
lemma place_hasOrder_mul {C : X0.IrredCurve} {V : C.Place} {s₁ s₂ : C.AmbientFrac} {m₁ m₂ : ℤ}
    (h1 : V.HasOrder s₁ m₁) (h2 : V.HasOrder s₂ m₂) : V.HasOrder (s₁ * s₂) (m₁ + m₂) := by
  have h1V : (1 : C.AmbientFrac) ∈ V.1 := by
    simpa [IrredCurve.toFrac] using V.2.2.1 1
  have hmul : ∀ {a b}, a ∈ V.1 → b ∈ V.1 → a * b ∈ V.1 := fun ha hb => V.2.2.2.2.2.1 _ ha _ hb
  have hpow : ∀ {a} (k : ℕ), a ∈ V.1 → a ^ k ∈ V.1 := fun k ha => by
    induction k with
    | zero => simpa using h1V
    | succ k ih => rw [pow_succ]; exact hmul ih ha
  obtain ⟨π₁, u₁, hπ₁, hu₁, hmπ₁, hgen₁, hu₁V, hui₁V, hs₁⟩ := h1
  obtain ⟨π₂, u₂, _, hu₂, hmπ₂, hgen₂, hu₂V, hui₂V, hs₂⟩ := h2
  obtain ⟨b₁, hb₁V, hb₁⟩ := hgen₁ π₂ hmπ₂
  obtain ⟨b₂, hb₂V, hb₂⟩ := hgen₂ π₁ hmπ₁
  have hb₁₂ : b₂ * b₁ = 1 := mul_left_cancel₀ hπ₁ (by
    calc π₁ * (b₂ * b₁) = π₂ * b₂ := by rw [hb₁]; ring
      _ = π₁ * 1 := by rw [← hb₂, mul_one])
  have hb1nz : b₁ ≠ 0 := right_ne_zero_of_mul (hb₁₂ ▸ one_ne_zero)
  have hbz : ∀ m : ℤ, b₁ ^ m ∈ V.1 := fun m => by
    cases m with
    | ofNat k => simpa using hpow k hb₁V
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow, inv_eq_of_mul_eq_one_left hb₁₂]; exact hpow (k + 1) hb₂V
  refine ⟨π₁, u₁ * u₂ * b₁ ^ m₂, hπ₁, mul_ne_zero (mul_ne_zero hu₁ hu₂) (zpow_ne_zero m₂ hb1nz), hmπ₁, hgen₁, hmul (hmul hu₁V hu₂V) (hbz m₂), ?_, by rw [hs₁, hs₂, hb₁, mul_zpow, zpow_add₀ hπ₁]; ring⟩
  rw [show (u₁ * u₂ * b₁ ^ m₂)⁻¹ = u₁⁻¹ * u₂⁻¹ * b₁ ^ (-m₂) by
    rw [zpow_neg, mul_inv_rev, mul_inv_rev]; ring]
  exact hmul (hmul hui₁V hui₂V) (hbz (-m₂))
lemma place_hasOrder_inv {C : X0.IrredCurve} {V : C.Place} {s : C.AmbientFrac} {m : ℤ}
    (h : V.HasOrder s m) : V.HasOrder s⁻¹ (-m) := by
  obtain ⟨π, u, hπ, hu, hmπ, hgen, huV, huiV, hs⟩ := h
  exact ⟨π, u⁻¹, hπ, inv_ne_zero hu, hmπ, hgen, huiV, by simpa using huV, by rw [hs, mul_inv_rev, ← zpow_neg, mul_comm]⟩
lemma place_product_formula (C : X0.IrredCurve) (g : curveKC C) (hgnz : g ≠ 0) :
    ∃ ord : C.Place →₀ ℤ, (∀ V : C.Place, V.HasOrder g.1 (ord V)) ∧ ord.sum (fun _ m => m) = 0 := by
  have hg1nz : g.1 ≠ 0 := fun h0 => hgnz (sExt h0)
  by_cases hgc : ∃ c : ℂ, algebraMap ℂ (curveKC C) c = g
  · obtain ⟨c, rfl⟩ := hgc
    have hcnz : c ≠ 0 := fun h0 => hgnz (by simp [h0])
    refine ⟨0, fun V => place_hasOrder_unit V hg1nz (by rw [curveKC_algC_val]; exact V.2.2.1 c) ?_, by simp⟩
    have : ((algebraMap ℂ (curveKC C) c).1)⁻¹ = C.toFrac (mC c⁻¹) := by
      rw [curveKC_algC_val]; exact inv_eq_of_mul_eq_one_left (toFracC_C_inv_mul C hcnz)
    rw [this]; exact V.2.2.1 c⁻¹
  · push Not at hgc
    have hgi_nc : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ g⁻¹ := fun c hc => hgc c⁻¹ (by rw [map_inv₀, hc, inv_inv])
    obtain ⟨oPos, hPos1, hPos0, _, hSumPos⟩ := place_zero_sum C g hgc (curveKC_finite C g hgc)
    obtain ⟨oNeg, hNeg1, hNeg0, _, hSumNeg⟩ := place_zero_sum C g⁻¹ hgi_nc (curveKC_finite C g⁻¹ hgi_nc)
    have hrank_eq :
        (let _ : Algebra RatC (curveKC C) := (ratCLift hgc).toRingHom.toAlgebra; finrank RatC (curveKC C)) =
        (let _ : Algebra RatC (curveKC C) := (ratCLift hgi_nc).toRingHom.toAlgebra; finrank RatC (curveKC C)) := by
      let xR : RatC := algebraMap ℂ[X] RatC pX
      have hxR_nc : ∀ c : ℂ, algebraMap ℂ RatC c ≠ xR⁻¹ := fun c hc => by
        by_cases hc0 : c = 0
        · subst hc0; rw [map_zero] at hc
          exact inv_ne_zero ((map_ne_zero_iff _ (frInj ℂ[X] RatC)).mpr
            Polynomial.X_ne_zero) hc.symm
        · have : pX * pC c = 1 := frInj ℂ[X] RatC (by
              rw [map_mul, map_one]; change xR * algebraMap ℂ RatC c = 1
              rw [hc, mul_inv_cancel₀ ((map_ne_zero_iff _
                (frInj ℂ[X] RatC)).mpr Polynomial.X_ne_zero)])
          have hd := congr_arg natDegree this
          rw [natDegree_mul Polynomial.X_ne_zero (Polynomial.C_ne_zero.mpr hc0), natDegree_X, natDegree_C, Polynomial.natDegree_one] at hd; omega
      let invRat : RatC →+* RatC := (ratCLift hxR_nc).toRingHom
      have hinv_comp : invRat.comp invRat = RingHom.id RatC := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors ℂ[X])
        apply Polynomial.ringHom_ext
        · intro c
          change ratCLift hxR_nc (ratCLift hxR_nc (algebraMap ℂ RatC c)) = algebraMap ℂ RatC c
          rw [(ratCLift hxR_nc).commutes, (ratCLift hxR_nc).commutes]
        · change invRat (invRat xR) = xR
          have h1 : invRat xR = xR⁻¹ := ratCLift_X hxR_nc
          rw [h1, map_inv₀, h1, inv_inv]
      let eRat : RatC ≃+* RatC :=
        { invRat with
          invFun := invRat
          left_inv := fun r => DFunLike.congr_fun hinv_comp r
          right_inv := fun r => DFunLike.congr_fun hinv_comp r }
      have hcompat : (ratCLift hgc).toRingHom.comp eRat.toRingHom = (ratCLift hgi_nc).toRingHom := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors ℂ[X])
        apply Polynomial.ringHom_ext
        · intro c
          change ratCLift hgc (ratCLift hxR_nc (algebraMap ℂ RatC c)) = ratCLift hgi_nc (algebraMap ℂ RatC c)
          rw [(ratCLift hxR_nc).commutes, (ratCLift hgc).commutes, (ratCLift hgi_nc).commutes]
        · change ratCLift hgc (ratCLift hxR_nc xR) = ratCLift hgi_nc xR
          rw [ratCLift_X hxR_nc, map_inv₀, ratCLift_X hgc, ratCLift_X hgi_nc]
      let a1 : Algebra RatC (curveKC C) := (ratCLift hgc).toRingHom.toAlgebra
      let a2 : Algebra RatC (curveKC C) := (ratCLift hgi_nc).toRingHom.toAlgebra
      have hle : ∀ {x₁ x₂ : curveKC C} (h₁ : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ x₁) (h₂ : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ x₂)
          (σ : RatC ≃+* RatC),
          (ratCLift h₁).toRingHom.comp σ.toRingHom = (ratCLift h₂).toRingHom →
          (let _ := (ratCLift h₁).toRingHom.toAlgebra; finrank RatC (curveKC C)) =
          (let _ := (ratCLift h₂).toRingHom.toAlgebra; finrank RatC (curveKC C)) := by
        have haux : ∀ {K L : Type} [Field K] [Field L] (f₁ f₂ : K →+* L) (σ : K ≃+* K), (∀ r, f₁ (σ r) = f₂ r) → (∀ (n : ℕ) (v : Fin n → L), (∀ c : Fin n → K, ∑ i, f₁ (c i) * v i = 0 → c = 0) →
              (∀ x : L, ∃ c : Fin n → K, x = ∑ i, f₁ (c i) * v i) →
              (let _ := f₂.toAlgebra; finrank K L) = n) := by
          intro K L _ _ f₁ f₂ σ hσ n v hli hsp
          let _ : Algebra K L := f₂.toAlgebra
          have halg : ∀ r : K, algebraMap K L r = f₂ r := fun _ => rfl
          have hli₂ : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun c hc => by
            have hc' : ∑ i, f₁ (σ (c i)) * v i = 0 := by
              simpa only [smul_def, halg, ← hσ] using hc
            exact fun i => σ.injective ((congr_fun (hli (σ ∘ c) hc') i).trans (map_zero σ).symm)
          have hsp₂ : ⊤ ≤ Submodule.span K (Set.range v) := fun x _ => by
            obtain ⟨c, rfl⟩ := hsp x
            have : ∑ i, f₁ (c i) * v i = ∑ i, (σ.symm (c i)) • v i := sum_congr rfl fun i _ => by
                rw [smul_def, halg, ← hσ, RingEquiv.apply_symm_apply]
            rw [this]
            exact sum_mem _ fun i _ => smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          exact (finrank_eq_card_basis (Basis.mk hli₂ hsp₂)).trans (Fintype.card_fin n)
        intro x₁ x₂ h₁ h₂ σ hσ
        let _ : Algebra RatC (curveKC C) := (ratCLift h₁).toRingHom.toAlgebra
        have : Module.Finite RatC (curveKC C) := curveKC_finite C _ h₁
        set n := finrank RatC (curveKC C)
        let b : Basis (Fin n) RatC (curveKC C) := Module.finBasis RatC (curveKC C)
        refine (haux (ratCLift h₁).toRingHom (ratCLift h₂).toRingHom σ
          (fun r => RingHom.congr_fun hσ r) n (fun i => b i) (fun c hc => funext fun i => ?_) (fun x => ?_)).symm
        · exact Fintype.linearIndependent_iff.mp b.linearIndependent c
            ((sum_congr rfl fun _ _ => rfl).trans hc) i
        · exact ⟨b.repr x, (b.sum_repr x).symm.trans (sum_congr rfl fun _ _ => rfl)⟩
      exact hle hgc hgi_nc eRat hcompat
    refine ⟨oPos - oNeg, fun V => ?_, ?_⟩
    · simp only [coe_sub, Pi.sub_apply]
      by_cases hm1 : V.IsMax g.1
      · have hnm2 : ¬ V.IsMax g.1⁻¹ := fun hm2 => (hm1.2.resolve_left hg1nz) hm2.1
        rw [hNeg0 V hnm2, sub_zero]; exact (hPos1 V hm1).2
      · rw [hPos0 V hm1, zero_sub]
        by_cases hm2 : V.IsMax g.1⁻¹
        · simpa using place_hasOrder_inv (hNeg1 V hm2).2
        · rw [hNeg0 V hm2, neg_zero]
          rcases V.2.2.2.2.2.2.1 g.1 g.2 hg1nz with hgV | hgiV
          · exact place_hasOrder_unit V hg1nz hgV (by_contra fun hn => hm1 ⟨hgV, Or.inr hn⟩)
          · exact place_hasOrder_unit V hg1nz
              (by_contra fun hn => hm2 ⟨hgiV, Or.inr (by simpa using hn)⟩) hgiV
    · rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), hSumPos, hSumNeg, hrank_eq, sub_self]
lemma place_exists_residue {C : X0.IrredCurve} (V : C.Place) {s : C.AmbientFrac} (hs : s ∈ V.1) :
    ∃ c : ℂ, V.IsMax (s - C.toFrac (mC c)) := by
  have hsub : ∀ a ∈ V.1, ∀ b ∈ V.1, a - b ∈ V.1 := fun a ha b hb => sub_eq_add_neg a b ▸ V.2.2.2.1 a ha (-b) (V.2.2.2.2.1 b hb)
  by_contra hall; push Not at hall
  have hinv : ∀ c : ℂ, (s - C.toFrac (mC c))⁻¹ ∈ V.1 := fun c =>
    by_contra fun hn => hall c ⟨hsub _ hs _ (V.2.2.1 c), Or.inr hn⟩
  have hs_nc : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ ⟨s, V.2.1 s hs⟩ := fun c hc => by
    have h0 : s - C.toFrac (mC c) = 0 :=
      by have h1 := congr_arg sVal hc; rw [curveKC_algC_val] at h1; exact sub_eq_zero.mpr h1.symm
    exact hall c ⟨hsub _ hs _ (V.2.2.1 c), Or.inl h0⟩
  have h1V : (1 : C.AmbientFrac) ∈ V.1 := by
    simpa [IrredCurve.toFrac] using V.2.2.1 1
  have hpoly_inv : ∀ (n : ℕ) (q : ℂ[X]), q.natDegree = n → q ≠ 0 → ((paev (⟨s, V.2.1 s hs⟩ : curveKC C) q).1)⁻¹ ∈ V.1 := by
    intro n; induction n with
    | zero =>
      intro q hq hqn
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq] at hqn ⊢
      have hcn : q.coeff 0 ≠ 0 := fun h => hqn (by simp [h])
      have : ((paev (⟨s, V.2.1 s hs⟩ : curveKC C) (pC (q.coeff 0))).1)⁻¹ = C.toFrac (mC (q.coeff 0)⁻¹) := by
        rw [Polynomial.aeval_C, curveKC_algC_val]; exact inv_eq_of_mul_eq_one_left (toFracC_C_inv_mul C hcn)
      rw [this]; exact V.2.2.1 _
    | succ n ih =>
      intro q hq hqn
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q
        (by rw [degree_eq_natDegree hqn]; exact_mod_cast (by omega : q.natDegree ≠ 0))
      obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr hc
      have hrn : r ≠ 0 := fun h => hqn (by simp [hr, h])
      have hrd : r.natDegree = n := by
        have := natDegree_mul (Polynomial.X_sub_C_ne_zero c) hrn
        rw [← hr, Polynomial.natDegree_X_sub_C] at this; omega
      have : (paev (⟨s, V.2.1 s hs⟩ : curveKC C) q).1 = (s - C.toFrac (mC c)) * (paev (⟨s, V.2.1 s hs⟩ : curveKC C) r).1 := by
        rw [hr, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Subfield.coe_mul, Subfield.coe_sub, curveKC_algC_val]
      rw [this, mul_inv_rev]
      exact V.2.2.2.2.2.1 _ (ih r hrd hrn) _ (hinv c)
  have hpowV : ∀ a ∈ V.1, ∀ k : ℕ, a ^ k ∈ V.1 := fun a ha k => by
    induction k with
    | zero => simpa using h1V
    | succ k ih => rw [pow_succ]; exact V.2.2.2.2.2.1 _ ih a ha
  have hpolyV : ∀ q : ℂ[X], (paev (⟨s, V.2.1 s hs⟩ : curveKC C) q).1 ∈ V.1 := fun q => Polynomial.induction_on' q
      (fun a b ha hb => by rw [map_add]; exact V.2.2.2.1 _ ha _ hb) fun n c => by
        rw [Polynomial.aeval_monomial, Subfield.coe_mul, curveKC_algC_val, SubmonoidClass.coe_pow]; exact V.2.2.2.2.2.1 _ (V.2.2.1 c) _ (hpowV s hs n)
  have hRatV : ∀ r : RatC, (ratCLift hs_nc r).1 ∈ V.1 := fun r => by
    obtain ⟨⟨p, q⟩, rfl⟩ := mk'_surjective (nonZeroDivisors ℂ[X]) r
    have hqn : q.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.2
    have hqnz : (paev (⟨s, V.2.1 s hs⟩ : curveKC C) q.1).1 ≠ 0 := fun h0 => hqn (aeval_injective_of_not_const hs_nc ((sExt h0).trans (map_zero _).symm))
    have : (ratCLift hs_nc (mk' RatC p q)).1 = (paev (⟨s, V.2.1 s hs⟩ : curveKC C) p).1 * ((paev (⟨s, V.2.1 s hs⟩ : curveKC C) q.1).1)⁻¹ := eq_mul_inv_of_mul_eq₀ hqnz (congr_arg sVal (by
        have h1 := congr_arg (ratCLift hs_nc) (mk'_spec RatC p q)
        have halg : ∀ f : ℂ[X], ratCLift hs_nc (algebraMap ℂ[X] RatC f) = paev (⟨s, V.2.1 s hs⟩ : curveKC C) f := lift_eq _
        simpa only [map_mul, halg] using h1))
    rw [this]; exact V.2.2.2.2.2.1 _ (hpolyV p) _ (hpoly_inv q.1.natDegree q.1 rfl hqn)
  let _ : Algebra RatC (curveKC C) := (ratCLift hs_nc).toRingHom.toAlgebra
  have : Module.Finite RatC (curveKC C) := curveKC_finite C _ hs_nc
  have : Algebra.IsIntegral RatC (curveKC C) := Algebra.IsIntegral.of_finite _ _
  obtain ⟨w, hw, hnw⟩ := V.2.2.2.2.2.2.2
  have hwnz : w ≠ 0 := fun h0 => hnw (h0 ▸ by simpa [IrredCurve.toFrac] using V.2.2.1 0)
  have hwi : w⁻¹ ∈ V.1 := (V.2.2.2.2.2.2.1 w hw hwnz).resolve_left hnw
  obtain ⟨Q, hQm, hQ0⟩ := Algebra.IsIntegral.isIntegral (R := RatC) (⟨w, hw⟩ : curveKC C)
  have hsum : w ^ Q.natDegree = -∑ i ∈ range Q.natDegree, (ratCLift hs_nc (Q.coeff i)).1 * w ^ i := eq_neg_of_add_eq_zero_right (by
    rw [eval₂_eq_sum_range, sum_range_succ,
      show Q.coeff Q.natDegree = 1 from hQm, map_one, one_mul] at hQ0
    have h1 := congr_arg (curveKC C).subtype hQ0
    rw [map_add, map_sum] at h1
    simp only [map_mul, map_pow, map_zero, Subfield.coe_subtype] at h1
    have hsum_eq : ∑ i ∈ range Q.natDegree, (ratCLift hs_nc (Q.coeff i)).1 * w ^ i = ∑ i ∈ range Q.natDegree, (algebraMap RatC (curveKC C) (Q.coeff i)).1 * w ^ i := sum_congr rfl fun _ _ => rfl
    rw [hsum_eq]; exact h1)
  have hdpos : 0 < Q.natDegree := Nat.pos_of_ne_zero fun h0 => by
    simp [h0] at hsum
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
  have hweq : w = -∑ i ∈ range (m + 1), (ratCLift hs_nc (Q.coeff i)).1 * (w⁻¹) ^ (m - i) := mul_right_cancel₀ (pow_ne_zero m hwnz) (by
    rw [← pow_succ', show m + 1 = Q.natDegree by omega, hsum, neg_mul, sum_mul]; congr 1
    refine sum_congr rfl fun i hi => ?_
    have hle : i ≤ m := by simp only [mem_range] at hi; omega
    rw [mul_assoc]; congr 1
    have hwi' : (w⁻¹) ^ (m - i) * w ^ m = w ^ i := by
      rw [show w ^ m = w ^ (m - i) * w ^ i by rw [← pow_add, Nat.sub_add_cancel hle], ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hwnz, one_pow, one_mul]
    exact hwi'.symm)
  have hfin_sum : ∀ (l : Finset ℕ) (f : ℕ → C.AmbientFrac), (∀ i ∈ l, f i ∈ V.1) → ∑ i ∈ l, f i ∈ V.1 := fun l f hf => by
    induction l using Finset.induction_on with
    | empty => simpa [IrredCurve.toFrac] using V.2.2.1 0
    | @insert a l ha ih =>
      rw [sum_insert ha]; exact V.2.2.2.1 _ (hf a (mem_insert_self a l)) _
        (ih fun i hi => hf i (mem_insert_of_mem hi))
  exact hnw (hweq ▸ V.2.2.2.2.1 _ (hfin_sum _ _ fun i _ => V.2.2.2.2.2.1 _ (hRatV (Q.coeff i)) _ (hpowV _ hwi _)))
lemma place_exists_center {C : X0.IrredCurve} (V : C.Place) :
    ∃ p : C.locus, V.HasCenter p.1 := by
  classical
  have h1V : (1 : C.AmbientFrac) ∈ V.1 := by
    simpa [IrredCurve.toFrac] using V.2.2.1 1
  have h0V : (0 : C.AmbientFrac) ∈ V.1 := by
    simpa [IrredCurve.toFrac] using V.2.2.1 0
  have hex_k : ∃ k : Fin 5, zVar k ∉ C.1 ∧ ∀ j : Fin 5, C.toFrac (zVar j) * (C.toFrac (zVar k))⁻¹ ∈ V.1 := by
    have hne_all : ∃ k₀ : Fin 5, zVar k₀ ∉ C.1 := by
      by_contra hall; push Not at hall
      exact C.2.1.2.2.2 (span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hall j))
    have hstep : ∀ (s : Finset (Fin 5)), (∃ k ∈ s, zVar k ∉ C.1) → ∃ k ∈ s, zVar k ∉ C.1 ∧ ∀ j ∈ s, C.toFrac (zVar j) * (C.toFrac (zVar k))⁻¹ ∈ V.1 := by
      intro s; induction s using Finset.induction_on with
      | empty => rintro ⟨_, hm, _⟩; exact absurd hm (Finset.notMem_empty _)
      | @insert a s ha ih =>
        intro hex
        by_cases hs : ∃ k ∈ s, zVar k ∉ C.1
        · obtain ⟨k, hks, hnk, hall⟩ := ih hs
          by_cases haC : zVar a ∈ C.1
          · refine ⟨k, mem_insert_of_mem hks, hnk, fun j hj => ?_⟩
            rcases mem_insert.mp hj with rfl | hjs
            · have : C.toFrac (zVar j) = 0 := (toFracC_eq_zero_iff C _).mpr haC
              rw [this, zero_mul]; exact h0V
            · exact hall j hjs
          · have hrat : C.IsRatFunc (C.toFrac (zVar a) * (C.toFrac (zVar k))⁻¹) := ⟨1, zVar a, zVar k, ihX _ _, ihX _ _, hnk, inv_mul_cancel_right₀ (ctf_nz hnk) _⟩
            rcases V.2.2.2.2.2.2.1 _ hrat
              (mul_ne_zero (ctf_nz haC) (inv_ne_zero (ctf_nz hnk)))
              with hak | hka
            · refine ⟨k, mem_insert_of_mem hks, hnk, fun j hj => ?_⟩
              rcases mem_insert.mp hj with rfl | hjs
              · exact hak
              · exact hall j hjs
            · have hka' : C.toFrac (zVar k) * (C.toFrac (zVar a))⁻¹ ∈ V.1 := by
                rwa [mul_inv_rev, inv_inv] at hka
              refine ⟨a, mem_insert_self a s, haC, fun j hj => ?_⟩
              rcases mem_insert.mp hj with rfl | hjs
              · rw [mul_inv_cancel₀ (ctf_nz haC)]; exact h1V
              · rw [show C.toFrac (zVar j) * (C.toFrac (zVar a))⁻¹ = (C.toFrac (zVar j) * (C.toFrac (zVar k))⁻¹) * (C.toFrac (zVar k) * (C.toFrac (zVar a))⁻¹) by
                      field_simp [ctf_nz hnk, ctf_nz haC]]
                exact V.2.2.2.2.2.1 _ (hall j hjs) _ hka'
        · obtain ⟨k, hkm, hnk⟩ := hex
          have hka : k = a := (mem_insert.mp hkm).resolve_right fun h => hs ⟨k, h, hnk⟩
          subst hka
          refine ⟨k, mem_insert_self k s, hnk, fun j hj => ?_⟩
          rcases mem_insert.mp hj with rfl | hjs
          · rw [mul_inv_cancel₀ (ctf_nz hnk)]; exact h1V
          · have hjC : zVar j ∈ C.1 := by_contra fun h => hs ⟨j, hjs, h⟩
            have : C.toFrac (zVar j) = 0 := by
              simp [IrredCurve.toFrac, eq_zero_iff_mem.mpr hjC]
            rw [this, zero_mul]; exact h0V
    obtain ⟨k₀, hk₀⟩ := hne_all
    obtain ⟨k, _, hnk, hall⟩ := hstep Finset.univ ⟨k₀, mem_univ k₀, hk₀⟩
    exact ⟨k, hnk, fun j => hall j (mem_univ j)⟩
  obtain ⟨k, hnk, hrV⟩ := hex_k
  have hzk : C.toFrac (zVar k) ≠ 0 := ctf_nz hnk
  let r : Fin 5 → C.AmbientFrac := fun j => C.toFrac (zVar j) * (C.toFrac (zVar k))⁻¹
  let w : Fin 5 → ℂ := fun j => choose (place_exists_residue V (hrV j))
  have hw_res : ∀ j : Fin 5, V.IsMax (r j - C.toFrac (mC (w j))) := fun j => choose_spec (place_exists_residue V (hrV j))
  have hconst_not_max : ∀ {c : ℂ}, V.IsMax (C.toFrac (mC c)) → c = 0 := by
    intro c hm; by_contra hcn
    have hi : (C.toFrac (mC c))⁻¹ = C.toFrac (mC c⁻¹) := inv_eq_of_mul_eq_one_left (toFracC_C_inv_mul C hcn)
    rcases hm.2 with h0 | hni
    · exact one_ne_zero (by
        have h1 := toFracC_C_inv_mul C hcn; rw [h0, mul_zero] at h1; exact h1.symm)
    · exact hni (hi ▸ V.2.2.1 c⁻¹)
  have hwk : w k = 1 := by
    have hm := hw_res k
    have hrk : r k = C.toFrac (mC 1) := by
      simp only [r, mul_inv_cancel₀ hzk]; simp [IrredCurve.toFrac]
    rw [hrk, ← toFracC_sub, ← map_sub] at hm
    exact (sub_eq_zero.mp (hconst_not_max hm)).symm
  have hwnz : w ≠ 0 := fun h0 => one_ne_zero (hwk.symm.trans (congr_fun h0 k))
  have hhom_res : ∀ {d : ℕ} {f : P4}, f.IsHomogeneous d → C.toFrac f * (C.toFrac (zVar k) ^ d)⁻¹ ∈ V.1 ∧ V.IsMax (C.toFrac f * (C.toFrac (zVar k) ^ d)⁻¹ - C.toFrac (mC (eval w f))) := by
    have hcongr_mul : ∀ {a₁ a₂ : C.AmbientFrac} {c₁ c₂ : ℂ}, a₁ ∈ V.1 → a₂ ∈ V.1 → V.IsMax (a₁ - C.toFrac (mC c₁)) → V.IsMax (a₂ - C.toFrac (mC c₂)) → V.IsMax (a₁ * a₂ - C.toFrac (mC (c₁ * c₂))) := by
      intro a₁ a₂ c₁ c₂ ha₁ ha₂ h1 h2
      have : a₁ * a₂ - C.toFrac (mC (c₁ * c₂)) = a₂ * (a₁ - C.toFrac (mC c₁)) + C.toFrac (mC c₁) * (a₂ - C.toFrac (mC c₂)) := by
        simp only [IrredCurve.toFrac, map_mul]; ring
      rw [this]
      exact place_isMax_add V (place_isMax_mul V ha₂ h1) (place_isMax_mul V (V.2.2.1 c₁) h2)
    have hpow_res : ∀ (j : Fin 5) (n : ℕ), r j ^ n ∈ V.1 ∧ V.IsMax (r j ^ n - C.toFrac (mC (w j ^ n))) := fun j n => by
      induction n with
      | zero => exact ⟨by simpa using h1V, by
          simp [IrredCurve.toFrac]; exact ⟨h0V, Or.inl rfl⟩⟩
      | succ n ih =>
        rw [pow_succ, pow_succ]
        exact ⟨V.2.2.2.2.2.1 _ ih.1 _ (hrV j), hcongr_mul ih.1 (hrV j) ih.2 (hw_res j)⟩
    intro d f hfh
    have htf_sum : ∀ (s : Finset (Fin 5 →₀ ℕ)) (F : (Fin 5 →₀ ℕ) → P4), C.toFrac (∑ m ∈ s, F m) = ∑ m ∈ s, C.toFrac (F m) := fun _ _ => by
      simp only [IrredCurve.toFrac, map_sum]
    have hflhs : C.toFrac f * (C.toFrac (zVar k) ^ d)⁻¹ = ∑ m ∈ f.support, C.toFrac (monomial m (f.coeff m)) * (C.toFrac (zVar k) ^ d)⁻¹ := by
      conv_lhs => rw [f.as_sum]; rw [htf_sum, sum_mul]
    have hfrhs : C.toFrac (mC (eval w f)) = ∑ m ∈ f.support, C.toFrac (mC (eval w (monomial m (f.coeff m)))) := by
      rw [show eval w f = ∑ m ∈ f.support, eval w (monomial m (f.coeff m)) by
        conv_lhs => rw [f.as_sum]; rw [map_sum], map_sum, htf_sum]
    rw [hflhs, hfrhs]
    have hterm : ∀ m ∈ f.support, C.toFrac (monomial m (f.coeff m)) * (C.toFrac (zVar k) ^ d)⁻¹ ∈ V.1 ∧ V.IsMax (C.toFrac (monomial m (f.coeff m)) * (C.toFrac (zVar k) ^ d)⁻¹ -
          C.toFrac (mC (eval w (monomial m (f.coeff m))))) := by
      intro m hm
      have hmd : ∑ j : Fin 5, m j = d := by
        simpa [weight_apply, sum_fintype] using
          hfh (mSup.mp hm)
      have hratio : C.toFrac (monomial m (f.coeff m)) * (C.toFrac (zVar k) ^ d)⁻¹ = C.toFrac (mC (f.coeff m)) * ∏ j : Fin 5, r j ^ m j := by
        rw [monomial_eq, tfc_mul, pSup _ (subset_univ _) _ (fun _ _ => pow_zero _),
          show ∀ F : Fin 5 → P4, C.toFrac (∏ j : Fin 5, F j) = ∏ j : Fin 5, C.toFrac (F j)
            from fun _ => by simp [IrredCurve.toFrac, map_prod], mul_assoc]
        congr 1
        rw [show (∏ j : Fin 5, r j ^ m j) = (∏ j : Fin 5, C.toFrac (zVar j) ^ m j) * ∏ j : Fin 5, (C.toFrac (zVar k))⁻¹ ^ m j by
              simp only [r, mul_pow, prod_mul_distrib],
          prod_pow_eq_pow_sum, hmd, inv_pow]
        simp only [toFracC_pow, zVar]
      have hev : eval w (monomial m (f.coeff m)) = f.coeff m * ∏ j : Fin 5, w j ^ m j := by
        rw [eval_monomial, pSup _ (subset_univ _) _ (fun _ _ => pow_zero _)]
      have hprod : ∀ s : Finset (Fin 5), (∏ j ∈ s, r j ^ m j) ∈ V.1 ∧ V.IsMax ((∏ j ∈ s, r j ^ m j) - C.toFrac (mC (∏ j ∈ s, w j ^ m j))) := by
        intro s; induction s using Finset.induction_on with
        | empty => exact ⟨by simpa using h1V, by
            simp [IrredCurve.toFrac]; exact ⟨h0V, Or.inl rfl⟩⟩
        | @insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.prod_insert hj]
          exact ⟨V.2.2.2.2.2.1 _ (hpow_res j (m j)).1 _ ih.1, hcongr_mul (hpow_res j (m j)).1 ih.1 (hpow_res j (m j)).2 ih.2⟩
      rw [hratio, hev]
      refine ⟨V.2.2.2.2.2.1 _ (V.2.2.1 _) _ (hprod Finset.univ).1, ?_⟩
      have : C.toFrac (mC (f.coeff m)) * ∏ j : Fin 5, r j ^ m j - C.toFrac (mC (f.coeff m * ∏ j : Fin 5, w j ^ m j)) = C.toFrac (mC (f.coeff m)) * ((∏ j : Fin 5, r j ^ m j) - C.toFrac (mC (∏ j : Fin 5, w j ^ m j))) := by
        simp only [IrredCurve.toFrac, map_mul]; ring
      rw [this]; exact place_isMax_mul V (V.2.2.1 _) (hprod Finset.univ).2
    have hsum_all : ∀ s : Finset (Fin 5 →₀ ℕ), (∀ m ∈ s, m ∈ f.support) → (∑ m ∈ s, C.toFrac (monomial m (f.coeff m)) * (C.toFrac (zVar k) ^ d)⁻¹) ∈ V.1 ∧ V.IsMax ((∑ m ∈ s, C.toFrac (monomial m (f.coeff m)) *
            (C.toFrac (zVar k) ^ d)⁻¹) -
          ∑ m ∈ s, C.toFrac (mC (eval w
            (monomial m (f.coeff m))))) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; exact ⟨by simpa using h0V, by simp; exact ⟨h0V, Or.inl rfl⟩⟩
      | @insert m s hm ih =>
        intro hs
        have h1 := hterm m (hs m (mem_insert_self m s))
        have h2 := ih fun m' hm' => hs m' (mem_insert_of_mem hm')
        rw [sum_insert hm, sum_insert hm]
        refine ⟨V.2.2.2.1 _ h1.1 _ h2.1, ?_⟩
        have heq : ∀ a b c e : C.AmbientFrac, (a + b) - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
        rw [heq]; exact place_isMax_add V h1.2 h2.2
    exact hsum_all f.support fun _ h => h
  have hwC : mkProjPt w hwnz ∈ projZeroLocus C.1 := fun d f hf hfh => vanishesAt_of_eval hfh hwnz <| by
      have hm := (hhom_res hfh).2
      rw [(toFracC_eq_zero_iff C f).mpr hf, zero_mul, zero_sub] at hm
      have hm' : V.IsMax (C.toFrac (mC (-eval w f))) := by
        rwa [map_neg, show C.toFrac (-mC (eval w f)) = -C.toFrac (mC (eval w f)) by
            simp [IrredCurve.toFrac]]
      exact neg_eq_zero.mp (hconst_not_max hm')
  let p : X0.carrier := ⟨mkProjPt w hwnz, fun d f hf hfh => hwC d f (C.2.1.2.2.1 hf) hfh⟩
  have hunit_of_nonvan : ∀ {d : ℕ} {g : P4}, g.IsHomogeneous d → eval w g ≠ 0 → (C.toFrac g * (C.toFrac (zVar k) ^ d)⁻¹)⁻¹ ∈ V.1 := by
    intro d g hgh hgnv
    by_contra hni
    have hgm : V.IsMax (C.toFrac g * (C.toFrac (zVar k) ^ d)⁻¹) := ⟨(hhom_res hgh).1, Or.inr hni⟩
    have hcm : V.IsMax (C.toFrac (mC (-eval w g))) := by
      have h1 := place_isMax_add V (hhom_res hgh).2
        (show V.IsMax (-(C.toFrac g * (C.toFrac (zVar k) ^ d)⁻¹)) from
          by simpa using place_isMax_mul V (V.2.2.2.2.1 1 h1V) hgm)
      rw [show C.toFrac g * (C.toFrac (zVar k) ^ d)⁻¹ - C.toFrac (mC (eval w g)) + -(C.toFrac g * (C.toFrac (zVar k) ^ d)⁻¹) = -C.toFrac (mC (eval w g)) by ring] at h1
      rwa [map_neg, show C.toFrac (-mC (eval w g)) = -C.toFrac (mC (eval w g)) by
          simp [IrredCurve.toFrac]]
    exact hgnv (neg_eq_zero.mp (hconst_not_max hcm))
  refine ⟨⟨p, hwC⟩, hwC, fun s ⟨d, f, g, hfh, hgh, hngv, hsg⟩ => ?_⟩
  have hgw : eval w g ≠ 0 := fun h0 => hngv fun v hv hvp => by
    exact vanishesAt_of_eval hgh hwnz h0 v hv hvp
  have hgnC : g ∉ C.1 := fun hm => hngv (hwC d g hm hgh)
  have hs_eq : s = (C.toFrac f * (C.toFrac (zVar k) ^ d)⁻¹) * (C.toFrac g * (C.toFrac (zVar k) ^ d)⁻¹)⁻¹ := by
    rw [eq_mul_inv_of_mul_eq₀ (ctf_nz hgnC) hsg]
    field_simp [ctf_nz hgnC, pow_ne_zero d hzk]
  refine ⟨hs_eq ▸ V.2.2.2.2.2.1 _ (hhom_res hfh).1 _ (hunit_of_nonvan hgh hgw), fun hsnz hsinv => ?_⟩
  refine ⟨d, g, f, hgh, hfh, fun hfv => ?_, by rw [← hsg, ← mul_assoc, inv_mul_cancel₀ hsnz, one_mul]⟩
  have hfw : eval w f = 0 := hfv w hwnz rfl
  have hfm : V.IsMax (C.toFrac f * (C.toFrac (zVar k) ^ d)⁻¹) := by
    have h1 := (hhom_res hfh).2
    rwa [hfw, map_zero, (toFracC_eq_zero_iff C 0).mpr C.1.zero_mem, sub_zero] at h1
  have hgm : V.IsMax (C.toFrac g * (C.toFrac (zVar k) ^ d)⁻¹) := by
    have hfnz : C.toFrac f ≠ 0 := fun h0 => hsnz ((mul_eq_zero.mp (hsg.trans h0)).resolve_right (ctf_nz hgnC))
    have heq : C.toFrac g * (C.toFrac (zVar k) ^ d)⁻¹ = s⁻¹ * (C.toFrac f * (C.toFrac (zVar k) ^ d)⁻¹) := by
      rw [hs_eq, mul_inv_rev, inv_inv]
      field_simp [hfnz, pow_ne_zero d hzk]
    exact heq ▸ place_isMax_mul V hsinv hfm
  exact (hgm.2.resolve_left (mul_ne_zero (ctf_nz hgnC)
    (inv_ne_zero (pow_ne_zero d hzk)))) (hunit_of_nonvan hgh hgw)
lemma restrictsUnitAt_exists {C : X0.IrredCurve} {p : X0.carrier} (hp : p ∈ C.locus)
    {r : X0.AmbientFrac} (hr : X0.IsUnitAt p r) :
    ∃ u : C.AmbientFrac, X0.RestrictsUnitAt C p r u := by
  obtain ⟨hrnz, ⟨d₁, f₁, g₁, hf₁, hg₁, hng₁, h1⟩, ⟨d₂, f₂, g₂, hf₂, hg₂, hng₂, h2⟩⟩ := hr
  have hnf₁ : ¬ vanishesAt f₁ p.1 := fun hfv => by
    have hmem : f₁ * f₂ - g₁ * g₂ ∈ IX := mem_IX_of_toFrac_eq (by
      rw [toFracX_mul, toFracX_mul, ← h1, ← h2]
      calc r * X0.toFrac g₁ * (r⁻¹ * X0.toFrac g₂)
          = r * r⁻¹ * (X0.toFrac g₁ * X0.toFrac g₂) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hrnz, one_mul])
    have hev := (van_iff ((hf₁.mul hf₂).sub (hg₁.mul hg₂)) p.1).mp
      (p.2 (d₁ + d₂) _ hmem ((hf₁.mul hf₂).sub (hg₁.mul hg₂)))
    simp only [map_sub, map_mul, (van_iff hf₁ p.1).mp hfv, zero_mul, zero_sub, neg_eq_zero] at hev
    exact (mul_eq_zero.mp hev).elim
      (fun h0 => hng₁ ((van_iff hg₁ p.1).mpr h0))
      (fun h0 => hng₂ ((van_iff hg₂ p.1).mpr h0))
  have hngC : g₁ ∉ C.1 := fun hm => hng₁ (hp d₁ g₁ hm hg₁)
  have hnfC : f₁ ∉ C.1 := fun hm => hnf₁ (hp d₁ f₁ hm hf₁)
  exact ⟨C.toFrac f₁ * (C.toFrac g₁)⁻¹, mul_ne_zero (ctf_nz hnfC) (inv_ne_zero (ctf_nz hngC)), d₁, f₁, g₁, hf₁, hg₁, hng₁, hnf₁, h1, inv_mul_cancel_right₀ (ctf_nz hngC) _⟩
lemma restrictsUnitAt_unique {C : X0.IrredCurve} {p : X0.carrier} (hp : p ∈ C.locus)
    {r : X0.AmbientFrac} {u₁ u₂ : C.AmbientFrac}
    (h1 : X0.RestrictsUnitAt C p r u₁) (h2 : X0.RestrictsUnitAt C p r u₂) : u₁ = u₂ := by
  obtain ⟨_, d₁, f₁, g₁, hf₁, hg₁, hng₁, _, hr₁, hu₁⟩ := h1
  obtain ⟨_, d₂, f₂, g₂, hf₂, hg₂, hng₂, _, hr₂, hu₂⟩ := h2
  have hg1X : X0.toFrac g₁ ≠ 0 := fun h0 => hng₁ (p.2 d₁ g₁ (eq_zero_iff_mem.mp
    (frInj _ _ (h0.trans (map_zero _).symm))) hg₁)
  have hg2X : X0.toFrac g₂ ≠ 0 := fun h0 => hng₂ (p.2 d₂ g₂ (eq_zero_iff_mem.mp
    (frInj _ _ (h0.trans (map_zero _).symm))) hg₂)
  have hmem : f₁ * g₂ - f₂ * g₁ ∈ IX := mem_IX_of_toFrac_eq (by
    rw [toFracX_mul, toFracX_mul, ← hr₁, ← hr₂]; ring)
  have hCeq : C.toFrac f₁ * C.toFrac g₂ = C.toFrac f₂ * C.toFrac g₁ := sub_eq_zero.mp (by
    rw [← tfc_mul, ← tfc_mul, ← toFracC_sub]
    exact (toFracC_eq_zero_iff C _).mpr (C.2.1.2.2.1 hmem))
  have hg1C : C.toFrac g₁ ≠ 0 := ctf_nz fun hm => hng₁ (hp d₁ g₁ hm hg₁)
  have hg2C : C.toFrac g₂ ≠ 0 := ctf_nz fun hm => hng₂ (hp d₂ g₂ hm hg₂)
  apply mul_right_cancel₀ (mul_ne_zero hg1C hg2C)
  calc u₁ * (C.toFrac g₁ * C.toFrac g₂) = (u₁ * C.toFrac g₁) * C.toFrac g₂ := by ring
    _ = C.toFrac f₂ * C.toFrac g₁ := by rw [hu₁, hCeq]
    _ = u₂ * (C.toFrac g₁ * C.toFrac g₂) := by rw [← hu₂]; ring
lemma restrictsUnitAt_place_order_zero {C : X0.IrredCurve} {V : C.Place} {p : X0.carrier}
    (hVp : V.HasCenter p) {r : X0.AmbientFrac} {u : C.AmbientFrac}
    (hu : X0.RestrictsUnitAt C p r u) : V.HasOrder u 0 := by
  obtain ⟨hunz, d, f, g, hf, hg, hng, hnf, _, hug⟩ := hu
  have huV : u ∈ V.1 := (hVp.2 u ⟨d, f, g, hf, hg, hng, hug⟩).1
  have huiV : u⁻¹ ∈ V.1 := (hVp.2 u⁻¹ ⟨d, g, f, hg, hf, hnf, by rw [← hug, ← mul_assoc, inv_mul_cancel₀ hunz, one_mul]⟩).1
  exact place_hasOrder_unit V hunz huV huiV
lemma curve_isPrimeDivisor (C : X0.IrredCurve) : X0.IsPrimeDivisorIdeal C.1 := (isPrimeDivisor_iff C.1).mpr ((isIrredCurve_iff C.1).mp C.2)
lemma curve_open_overlap (C : X0.IrredCurve) {U₁ U₂ : Set X0.carrier}
    (hU₁ : X0.IsZariskiOpen U₁) (hU₂ : X0.IsZariskiOpen U₂)
    {p₁ p₂ : C.locus} (hp₁ : p₁.1 ∈ U₁) (hp₂ : p₂.1 ∈ U₂) :
    ∃ q : C.locus, q.1 ∈ U₁ ∧ q.1 ∈ U₂ := by
  obtain ⟨d₁, f₁, hf₁, hnv₁, hs₁⟩ := exists_open_nonvanish hU₁ hp₁
  obtain ⟨d₂, f₂, hf₂, hnv₂, hs₂⟩ := exists_open_nonvanish hU₂ hp₂
  have hnot : f₁ * f₂ ∉ C.1 := fun hm => (C.2.1.2.1.mem_or_mem hm).elim (fun h => hnv₁ (p₁.2 d₁ f₁ h hf₁))
      (fun h => hnv₂ (p₂.2 d₂ f₂ h hf₂))
  obtain ⟨q, hqC, hqnv⟩ := exists_pt_on_divisor_not_vanish (curve_isPrimeDivisor C)
    (hf₁.mul hf₂) hnot
  exact ⟨⟨q, hqC⟩, hs₁ q fun hv => hqnv ((van_iff (hf₁.mul hf₂) q.1).mpr
      (by rw [map_mul, (van_iff hf₁ q.1).mp hv, zero_mul])),
    hs₂ q fun hv => hqnv ((van_iff (hf₁.mul hf₂) q.1).mpr
      (by rw [map_mul, (van_iff hf₂ q.1).mp hv, mul_zero]))⟩
lemma curve_finite_subcover (C : X0.IrredCurve) (U : C.locus → Set X0.carrier)
    (hU : ∀ p, X0.IsZariskiOpen (U p) ∧ p.1 ∈ U p) :
    ∃ F : Finset C.locus, ∀ q : C.locus, ∃ p ∈ F, q.1 ∈ U p := by
  classical
  let S : Set P4 := {f : P4 | ∃ (p : C.locus) (d : ℕ), f.IsHomogeneous d ∧ ∀ q : X0.carrier, ¬ vanishesAt f q.1 → q ∈ U p}
  have hTex : ∃ T : Finset P4, (↑T : Set P4) ⊆ S ∧ span (↑T : Set P4) = span S := by
      obtain ⟨T₀, hT₀⟩ := (IsNoetherian.noetherian (span S) : (span S).FG)
      have : ∀ t ∈ T₀, ∃ F_t : Finset P4, (↑F_t : Set P4) ⊆ S ∧ t ∈ span (↑F_t : Set P4) := fun t ht => by
          have htS : t ∈ span S := hT₀ ▸ Submodule.subset_span ht
          exact Submodule.mem_span_finite_of_mem_span htS
      choose Ft hFt using this
      let T : Finset P4 := T₀.attach.biUnion fun t => Ft t.1 t.2
      refine ⟨T, fun f hf => ?_, le_antisymm (Ideal.span_mono ?_) ?_⟩
      · obtain ⟨t, _, hft⟩ := Finset.mem_biUnion.mp hf; exact (hFt t.1 t.2).1 hft
      · intro f hf; obtain ⟨t, _, hft⟩ := Finset.mem_biUnion.mp hf; exact (hFt t.1 t.2).1 hft
      · rw [← hT₀]; refine span_le.mpr fun t ht => Ideal.span_mono (fun f hf => Finset.mem_coe.mpr
            (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, hf⟩)) (hFt t ht).2
  obtain ⟨T, hTS, hspan⟩ := hTex
  choose pOf dOf hOf using fun f : T => hTS f.2
  refine ⟨T.attach.image fun f => pOf ⟨f.1, f.2⟩, fun q => ?_⟩
  obtain ⟨dq, fq, hfqh, hnvq, hsubq⟩ := exists_open_nonvanish (hU q).1 (hU q).2
  have hfqS : fq ∈ span (T : Set P4) := hspan.symm ▸ subset_span ⟨q, dq, hfqh, hsubq⟩
  have hnotall : ∃ f : T, ¬ vanishesAt f.1 q.1.1 := by
    by_contra hall; push Not at hall
    have hev : ∀ g ∈ span (T : Set P4), eval q.1.1.rep g = 0 := fun g hg => span_induction
        (fun x hx => (hall ⟨x, hx⟩) q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep)
        (by simp) (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun _ _ _ h2 => by simp [h2]) hg
    exact hnvq ((van_iff hfqh q.1.1).mpr (hev fq hfqS))
  obtain ⟨f, hnv⟩ := hnotall
  exact ⟨pOf f, Finset.mem_image.mpr ⟨⟨f.1, f.2⟩, Finset.mem_attach _ _, rfl⟩, (hOf f).2 q.1 hnv⟩
theorem hasIntersectionPairing_X0 : X0.HasIntersectionPairing := by
  classical
  intro D C
  obtain ⟨p₀', hp₀C, _⟩ := exists_pt_on_divisor_not_vanish (curve_isPrimeDivisor C)
    (ih1 (Fin 5) ℂ) C.2.1.2.1.one_notMem
  let p₀ : C.locus := ⟨p₀', hp₀C⟩
  have hsec_ratio : ∀ (s₁ s₂ : C.locus → C.AmbientFrac), X0.IsRestrictedSection D C s₁ → X0.IsRestrictedSection D C s₂ → ∀ p : C.locus, s₁ p * (s₂ p)⁻¹ = s₁ p₀ * (s₂ p₀)⁻¹ := by
    intro s₁ s₂ hs₁ hs₂ p
    obtain ⟨U₁p, hU₁p, hp₁, hc₁p⟩ := hs₁.2 p
    obtain ⟨U₂p, hU₂p, hp₂, hc₂p⟩ := hs₂.2 p
    obtain ⟨U₁0, hU₁0, h0₁, hc₁0⟩ := hs₁.2 p₀
    obtain ⟨U₂0, hU₂0, h0₂, hc₂0⟩ := hs₂.2 p₀
    obtain ⟨q, ⟨hqp1, hqp2⟩, ⟨hq01, hq02⟩⟩ := curve_open_overlap C
      (isZariskiOpen_inter hU₁p hU₂p) (isZariskiOpen_inter hU₁0 hU₂0) ⟨hp₁, hp₂⟩ ⟨h0₁, h0₂⟩
    obtain ⟨u₁p, hu₁p, he₁p⟩ := hc₁p q hqp1
    obtain ⟨u₂p, hu₂p, he₂p⟩ := hc₂p q hqp2
    obtain ⟨u₁0, hu₁0, he₁0⟩ := hc₁0 q hq01
    obtain ⟨u₂0, hu₂0, he₂0⟩ := hc₂0 q hq02
    have hup := restrictsUnitAt_unique q.2 hu₁p hu₂p; subst hup
    have hu0 := restrictsUnitAt_unique q.2 hu₁0 hu₂0; subst hu0
    have hq_p : s₁ q * (s₂ q)⁻¹ = s₁ p * (s₂ p)⁻¹ := by
      rw [he₁p, he₂p]; field_simp [hu₁p.1, (hs₁.1 p).1, (hs₂.1 p).1]
    have hq_0 : s₁ q * (s₂ q)⁻¹ = s₁ p₀ * (s₂ p₀)⁻¹ := by
      rw [he₁0, he₂0]; field_simp [hu₁0.1, (hs₁.1 p₀).1, (hs₂.1 p₀).1]
    exact hq_p.symm.trans hq_0
  choose Uof hUof using fun p : C.locus => D.compat p.1
  have htrans : ∀ (p q : C.locus), q.1 ∈ Uof p → ∃ u : C.AmbientFrac, X0.RestrictsUnitAt C q.1 (D.localEq q.1 * (D.localEq p.1)⁻¹) u := fun p q hq => restrictsUnitAt_exists q.2 ((hUof p).2.2 q.1 hq)
  let sec : C.locus → C.AmbientFrac := fun p =>
    let hq := curve_open_overlap C (hUof p).1 (hUof p₀).1 (hUof p).2.1 (hUof p₀).2.1
    let q := choose hq
    let up := choose (htrans p q (choose_spec hq).1)
    let u0 := choose (htrans p₀ q (choose_spec hq).2)
    up⁻¹ * u0
  have hcocycle : ∀ (p₁ p₂ q : C.locus) (u₁ u₂ u₁₂ : C.AmbientFrac), X0.RestrictsUnitAt C q.1 (D.localEq q.1 * (D.localEq p₁.1)⁻¹) u₁ → X0.RestrictsUnitAt C q.1 (D.localEq q.1 * (D.localEq p₂.1)⁻¹) u₂ →
      X0.RestrictsUnitAt C q.1 (D.localEq p₁.1 * (D.localEq p₂.1)⁻¹) u₁₂ →
      u₂ = u₁ * u₁₂ := by
    intro p₁ p₂ q u₁ u₂ u₁₂ h1 h2 h12
    refine restrictsUnitAt_unique q.2 h2 ⟨mul_ne_zero h1.1 h12.1, ?_⟩
    obtain ⟨_, d₁, f₁, g₁, hf₁, hg₁, hng₁, hnf₁, hr₁, hu₁⟩ := h1
    obtain ⟨_, d₂, f₂, g₂, hf₂, hg₂, hng₂, hnf₂, hr₂, hu₂⟩ := h12
    have hnv : ∀ {e₁ e₂} {a b : P4}, a.IsHomogeneous e₁ → b.IsHomogeneous e₂ → ¬ vanishesAt a q.1.1 → ¬ vanishesAt b q.1.1 → ¬ vanishesAt (a * b) q.1.1 := fun ha hb hna hnb hv => (mul_eq_zero.mp (by
        simpa [map_mul] using hv q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep)).elim
        (fun h0 => hna ((van_iff ha q.1.1).mpr h0))
        (fun h0 => hnb ((van_iff hb q.1.1).mpr h0))
    refine ⟨d₁ + d₂, f₁ * f₂, g₁ * g₂, hf₁.mul hf₂, hg₁.mul hg₂, hnv hg₁ hg₂ hng₁ hng₂, hnv hf₁ hf₂ hnf₁ hnf₂, ?_, ?_⟩
    · rw [toFracX_mul, toFracX_mul, show D.localEq q.1 * (D.localEq p₂.1)⁻¹ * (X0.toFrac g₁ * X0.toFrac g₂) = (D.localEq q.1 * (D.localEq p₁.1)⁻¹ * X0.toFrac g₁) * (D.localEq p₁.1 * (D.localEq p₂.1)⁻¹ * X0.toFrac g₂) by
          field_simp [D.ne_zero p₁.1, D.ne_zero p₂.1], hr₁, hr₂]
    · rw [tfc_mul, tfc_mul]
      calc u₁ * u₁₂ * (C.toFrac g₁ * C.toFrac g₂) = (u₁ * C.toFrac g₁) * (u₁₂ * C.toFrac g₂) := by ring
        _ = _ := by rw [hu₁, hu₂]
  have hsec_spec : ∀ (p q : C.locus) (hqp : q.1 ∈ Uof p) (hq0 : q.1 ∈ Uof p₀)
      (up u0 : C.AmbientFrac),
      X0.RestrictsUnitAt C q.1 (D.localEq q.1 * (D.localEq p.1)⁻¹) up →
      X0.RestrictsUnitAt C q.1 (D.localEq q.1 * (D.localEq p₀.1)⁻¹) u0 →
      sec p = up⁻¹ * u0 := by
    intro p q hqp hq0 up u0 hup hu0
    set hq' := curve_open_overlap C (hUof p).1 (hUof p₀).1 (hUof p).2.1 (hUof p₀).2.1
    set q' := choose hq'
    set up' := choose (htrans p q' (choose_spec hq').1)
    set u0' := choose (htrans p₀ q' (choose_spec hq').2)
    have hup' : X0.RestrictsUnitAt C q'.1 (D.localEq q'.1 * (D.localEq p.1)⁻¹) up' := choose_spec (htrans p q' (choose_spec hq').1)
    have hu0' : X0.RestrictsUnitAt C q'.1 (D.localEq q'.1 * (D.localEq p₀.1)⁻¹) u0' := choose_spec (htrans p₀ q' (choose_spec hq').2)
    obtain ⟨q₁, hq₁a, hq₁b⟩ := curve_open_overlap C (hUof q).1 (hUof q').1
      (hUof q).2.1 (hUof q').2.1
    obtain ⟨q'', ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := curve_open_overlap C
      (isZariskiOpen_inter (hUof p).1 (hUof p₀).1)
      (isZariskiOpen_inter (hUof q).1 (hUof q').1)
      (p₁ := q) (p₂ := q₁) ⟨hqp, hq0⟩ ⟨hq₁a, hq₁b⟩
    obtain ⟨vp, hvp⟩ := htrans p q'' h1
    obtain ⟨v0, hv0⟩ := htrans p₀ q'' h2
    obtain ⟨vq, hvq⟩ := htrans q q'' h3
    obtain ⟨vq', hvq'⟩ := htrans q' q'' h4
    have hpush : ∀ (x y : C.locus) (u : C.AmbientFrac), X0.RestrictsUnitAt C x.1 (D.localEq x.1 * (D.localEq y.1)⁻¹) u → q''.1 ∈ Uof x → q''.1 ∈ Uof y →
        X0.RestrictsUnitAt C q''.1 (D.localEq x.1 * (D.localEq y.1)⁻¹) u := by
      intro x y u hux hqx hqy
      obtain ⟨vx, hvx⟩ := htrans x q'' hqx
      obtain ⟨vy, hvy⟩ := htrans y q'' hqy
      have hunit_xy : X0.IsUnitAt q''.1 (D.localEq x.1 * (D.localEq y.1)⁻¹) := by
        have := isUnitAt_mul (isUnitAt_inv ((hUof x).2.2 q''.1 hqx)) ((hUof y).2.2 q''.1 hqy)
        convert this using 1
        field_simp [D.ne_zero q''.1, D.ne_zero x.1, D.ne_zero y.1]
      obtain ⟨w, hw⟩ := restrictsUnitAt_exists q''.2 hunit_xy
      suffices u = w by rwa [this]
      obtain ⟨_, d₁, f₁, g₁, _, _, hng₁, _, hr₁, hu₁⟩ := hux
      obtain ⟨_, d₂, f₂, g₂, _, _, hng₂, _, hr₂, hu₂⟩ := hw
      have hmem : f₁ * g₂ - f₂ * g₁ ∈ IX := mem_IX_of_toFrac_eq (by
        rw [toFracX_mul, toFracX_mul, ← hr₁, ← hr₂]; ring)
      have hg1C := ctf_nz (C := C) fun hm => hng₁ (x.2 d₁ g₁ hm ‹_›)
      have hg2C := ctf_nz (C := C) fun hm => hng₂ (q''.2 d₂ g₂ hm ‹_›)
      apply mul_right_cancel₀ (mul_ne_zero hg1C hg2C)
      have hCe : C.toFrac f₁ * C.toFrac g₂ = C.toFrac f₂ * C.toFrac g₁ := sub_eq_zero.mp (by
        rw [← tfc_mul, ← tfc_mul, ← toFracC_sub]
        exact (toFracC_eq_zero_iff C _).mpr (C.2.1.2.2.1 hmem))
      calc u * (C.toFrac g₁ * C.toFrac g₂) = (u * C.toFrac g₁) * C.toFrac g₂ := by ring
        _ = C.toFrac f₂ * C.toFrac g₁ := by rw [hu₁, hCe]
        _ = w * (C.toFrac g₁ * C.toFrac g₂) := by rw [← hu₂]; ring
    have e1 := hcocycle q p q'' vq vp up hvq hvp (hpush q p up hup h3 h1)
    have e2 := hcocycle q p₀ q'' vq v0 u0 hvq hv0 (hpush q p₀ u0 hu0 h3 h2)
    have e3 := hcocycle q' p q'' vq' vp up' hvq' hvp (hpush q' p up' hup' h4 h1)
    have e4 := hcocycle q' p₀ q'' vq' v0 u0' hvq' hv0 (hpush q' p₀ u0' hu0' h4 h2)
    change up'⁻¹ * u0' = up⁻¹ * u0
    have ha : up = vq⁻¹ * vp := by rw [e1, inv_mul_cancel_left₀ hvq.1]
    have hb : u0 = vq⁻¹ * v0 := by rw [e2, inv_mul_cancel_left₀ hvq.1]
    have hc : up' = vq'⁻¹ * vp := by rw [e3, inv_mul_cancel_left₀ hvq'.1]
    have hd : u0' = vq'⁻¹ * v0 := by rw [e4, inv_mul_cancel_left₀ hvq'.1]
    rw [ha, hb, hc, hd]; field_simp [hvq.1, hvq'.1, hvp.1]
  have hsec : X0.IsRestrictedSection D C sec := by
    have hrat_u : ∀ {q : C.locus} {r u}, X0.RestrictsUnitAt C q.1 r u → C.IsRatFunc u := by
      rintro q r u ⟨_, d, f, g, hf, hg, hng, _, _, hug⟩
      exact ⟨d, f, g, hf, hg, fun hm => hng (q.2 d g hm hg), hug⟩
    refine ⟨fun p => ?_, fun p => ⟨Uof p, (hUof p).1, (hUof p).2.1, fun q hqp => ?_⟩⟩
    · obtain ⟨q, hqp, hq0⟩ := curve_open_overlap C (hUof p).1 (hUof p₀).1
        (hUof p).2.1 (hUof p₀).2.1
      obtain ⟨up, hup⟩ := htrans p q hqp
      obtain ⟨u0, hu0⟩ := htrans p₀ q hq0
      rw [hsec_spec p q hqp hq0 up u0 hup hu0]
      exact ⟨mul_ne_zero (inv_ne_zero hup.1) hu0.1, (curveKC C).mul_mem ((curveKC C).inv_mem (hrat_u hup)) (hrat_u hu0)⟩
    · obtain ⟨u, hu⟩ := htrans p q hqp
      refine ⟨u, hu, ?_⟩
      obtain ⟨q', ⟨h1, h2⟩, h3⟩ := curve_open_overlap C
        (isZariskiOpen_inter (hUof q).1 (hUof p).1) (hUof p₀).1
        ⟨(hUof q).2.1, hqp⟩ (hUof p₀).2.1
      obtain ⟨vq, hvq⟩ := htrans q q' h1
      obtain ⟨vp, hvp⟩ := htrans p q' h2
      obtain ⟨v0, hv0⟩ := htrans p₀ q' h3
      have hu' : X0.RestrictsUnitAt C q'.1 (D.localEq q.1 * (D.localEq p.1)⁻¹) u := by
        obtain ⟨w, hw⟩ := restrictsUnitAt_exists q'.2 (by
          have h0 := isUnitAt_mul (isUnitAt_inv ((hUof q).2.2 q'.1 h1)) ((hUof p).2.2 q'.1 h2)
          rwa [show (D.localEq q'.1 * (D.localEq q.1)⁻¹)⁻¹ * (D.localEq q'.1 * (D.localEq p.1)⁻¹) = D.localEq q.1 * (D.localEq p.1)⁻¹ by
              field_simp [D.ne_zero q'.1, D.ne_zero q.1, D.ne_zero p.1]] at h0)
        suffices he : u = w by rwa [he]
        obtain ⟨_, d₁, f₁, g₁, _, hg₁, hng₁, _, hr₁, hu₁⟩ := hu
        obtain ⟨_, d₂, f₂, g₂, _, hg₂, hng₂, _, hr₂, hu₂⟩ := hw
        have hmem : f₁ * g₂ - f₂ * g₁ ∈ IX := mem_IX_of_toFrac_eq (by
          rw [toFracX_mul, toFracX_mul, ← hr₁, ← hr₂]; ring)
        have hg1C := ctf_nz (C := C) fun hm => hng₁ (q.2 d₁ g₁ hm hg₁)
        have hg2C := ctf_nz (C := C) fun hm => hng₂ (q'.2 d₂ g₂ hm hg₂)
        apply mul_right_cancel₀ (mul_ne_zero hg1C hg2C)
        have hCe : C.toFrac f₁ * C.toFrac g₂ = C.toFrac f₂ * C.toFrac g₁ := sub_eq_zero.mp (by
          rw [← tfc_mul, ← tfc_mul, ← toFracC_sub]
          exact (toFracC_eq_zero_iff C _).mpr (C.2.1.2.2.1 hmem))
        calc u * (C.toFrac g₁ * C.toFrac g₂) = (u * C.toFrac g₁) * C.toFrac g₂ := by ring
          _ = C.toFrac f₂ * C.toFrac g₁ := by rw [hu₁, hCe]
          _ = w * (C.toFrac g₁ * C.toFrac g₂) := by rw [← hu₂]; ring
      have he := hcocycle q p q' vq vp u hvq hvp hu'
      rw [hsec_spec q q' h1 h3 vq v0 hvq hv0, hsec_spec p q' h2 h3 vp v0 hvp hv0, he]
      field_simp [hvq.1, hu.1]
  choose Vsec hVsec using fun p : C.locus => hsec.2 p
  obtain ⟨Fcov, hFcov⟩ := curve_finite_subcover C Vsec fun p => ⟨(hVsec p).1, (hVsec p).2.1⟩
  choose ordOf hordOf using fun p : C.locus => place_product_formula C ⟨sec p, (hsec.1 p).2⟩
      (fun h0 => (hsec.1 p).1 (congr_arg sVal h0))
  let bigPlaces : Finset C.Place := Fcov.biUnion fun p => (ordOf p).support
  let ordFn : C.Place → ℤ := fun V =>
    let pV := choose (place_exists_center V)
    choose (place_hasOrder_all V (hsec.1 pV).2 (hsec.1 pV).1)
  have hordFn : ∀ (V : C.Place) (q : C.locus), V.HasCenter q.1 → V.HasOrder (sec q) (ordFn V) := by
    intro V q hVq
    let pV := choose (place_exists_center V)
    have hpV : V.HasCenter pV.1 := choose_spec (place_exists_center V)
    have hoV : V.HasOrder (sec pV) (ordFn V) := choose_spec (place_hasOrder_all V (hsec.1 pV).2 (hsec.1 pV).1)
    obtain ⟨p₁, _, hq1⟩ := hFcov q
    obtain ⟨p₂, _, hp2⟩ := hFcov pV
    obtain ⟨u₁, hu₁, he₁⟩ := (hVsec p₁).2.2 q hq1
    obtain ⟨u₂, hu₂, he₂⟩ := (hVsec p₂).2.2 pV hp2
    have ho1 : V.HasOrder (sec q) (ordOf p₁ V) := by
      rw [he₁]; simpa using place_hasOrder_mul (restrictsUnitAt_place_order_zero hVq hu₁)
        ((hordOf p₁).1 V)
    have ho2 : V.HasOrder (sec pV) (ordOf p₂ V) := by
      rw [he₂]; simpa using place_hasOrder_mul (restrictsUnitAt_place_order_zero hpV hu₂)
        ((hordOf p₂).1 V)
    have hq_in_2 : q.1 ∈ Vsec p₁ := hq1
    have hsep : q.1 = pV.1 := sExt <| by
      obtain ⟨k, hkq⟩ : ∃ k : Fin 5, q.1.1.rep k ≠ 0 := Function.ne_iff.mp q.1.1.rep_nonzero
      have hkp : pV.1.1.rep k ≠ 0 := by
        by_contra h0
        obtain ⟨j, hjp⟩ : ∃ j : Fin 5, pV.1.1.rep j ≠ 0 := Function.ne_iff.mp pV.1.1.rep_nonzero
        have hzk : zVar k ∉ C.1 := fun hm => hkq (by
          simpa [zVar] using q.2 1 (zVar k) hm (ihX _ _)
            q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep)
        have hzj : zVar j ∉ C.1 := fun hm => hjp (by
          simpa [zVar] using pV.2 1 (zVar j) hm (ihX _ _)
            pV.1.1.rep pV.1.1.rep_nonzero pV.1.1.mk_rep)
        have hrq : C.IsRegularAt q.1 (C.toFrac (zVar j) * (C.toFrac (zVar k))⁻¹) := ⟨1, zVar j, zVar k, ihX _ _, ihX _ _, fun hv => hkq (by simpa [zVar] using hv q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep),
            inv_mul_cancel_right₀ (ctf_nz hzk) _⟩
        have hrp : C.IsRegularAt pV.1 (C.toFrac (zVar k) * (C.toFrac (zVar j))⁻¹) := ⟨1, zVar k, zVar j, ihX _ _, ihX _ _, fun hv => hjp (by simpa [zVar] using hv pV.1.1.rep pV.1.1.rep_nonzero pV.1.1.mk_rep),
            inv_mul_cancel_right₀ (ctf_nz hzj) _⟩
        have hinvV : (C.toFrac (zVar k) * (C.toFrac (zVar j))⁻¹)⁻¹ ∈ V.1 := by
          have := (hVq.2 _ hrq).1; rwa [mul_inv_rev, inv_inv]
        obtain ⟨d, f, g, hfh, hgh, hngv, hrel⟩ := (hpV.2 _ hrp).2
          (mul_ne_zero (ctf_nz hzk) (inv_ne_zero (ctf_nz hzj))) hinvV
        have hmem : zVar j * g - zVar k * f ∈ C.1 := mem_curve_of_toFrac_eq C (by
          rw [tfc_mul, tfc_mul, ← hrel, mul_inv_rev, inv_inv]
          field_simp [ctf_nz hzk])
        have hev := pV.2 (1 + d) _ hmem
          (((ihX _ _).mul hgh).sub
            ((ihX _ _).mul hfh))
          pV.1.1.rep pV.1.1.rep_nonzero pV.1.1.mk_rep
        simp only [zVar, map_sub, map_mul, eval_X, h0, zero_mul, sub_zero] at hev
        exact hngv ((van_iff hgh pV.1.1).mpr ((mul_eq_zero.mp hev).resolve_left hjp))
      have hcoord : ∀ j : Fin 5, q.1.1.rep j * (q.1.1.rep k)⁻¹ = pV.1.1.rep j * (pV.1.1.rep k)⁻¹ := fun j => by
        by_contra hne
        let c := q.1.1.rep j * (q.1.1.rep k)⁻¹
        let lin : P4 := zVar j - mC c * zVar k
        have hlinh : lin.IsHomogeneous 1 := (ihX ℂ j).sub (IsHom.C_mul (ihX ℂ k) c)
        have hlinp : ¬ vanishesAt lin pV.1.1 := fun hv => hne (eq_of_sub_eq_zero (by
          have := hv pV.1.1.rep pV.1.1.rep_nonzero pV.1.1.mk_rep
          simp only [lin, zVar, map_sub, map_mul, eval_X, eval_C] at this
          have h1 : pV.1.1.rep j = c * pV.1.1.rep k := sub_eq_zero.mp this
          rw [h1, mul_inv_cancel_right₀ hkp, sub_self])).symm
        have hlinC : lin ∉ C.1 := fun hm => hlinp (pV.2 1 lin hm hlinh)
        have hzkC : zVar k ∉ C.1 := fun hm => hkq (by
          simpa [zVar] using q.2 1 (zVar k) hm
            (ihX _ _) q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep)
        have hreg_q : C.IsRegularAt q.1 (C.toFrac lin * (C.toFrac (zVar k))⁻¹) := ⟨1, lin, zVar k, hlinh, ihX _ _, fun hv => hkq (by simpa [zVar] using hv q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep),
            inv_mul_cancel_right₀ (ctf_nz hzkC) _⟩
        have hreg_p : C.IsRegularAt pV.1 ((C.toFrac lin * (C.toFrac (zVar k))⁻¹)⁻¹) := ⟨1, zVar k, lin, ihX _ _, hlinh, hlinp, by
            rw [mul_inv_rev, inv_inv, inv_mul_cancel_right₀ (ctf_nz hlinC)]⟩
        obtain ⟨d, f, g, hfh, hgh, hngv, hrel⟩ := (hVq.2 _ hreg_q).2
          (mul_ne_zero (ctf_nz hlinC) (inv_ne_zero (ctf_nz hzkC)))
          (hpV.2 _ hreg_p).1
        rw [mul_inv_rev, inv_inv, mul_comm] at hrel
        have hmem : zVar k * g - lin * f ∈ C.1 := mem_curve_of_toFrac_eq C (by
          rw [tfc_mul, tfc_mul, ← hrel]
          field_simp [ctf_nz hlinC])
        have hev := q.2 (1 + d) _ hmem
          (((ihX _ _).mul hgh).sub (hlinh.mul hfh))
          q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep
        have hlinq : eval q.1.1.rep lin = 0 := by
          simp [lin, zVar, c, inv_mul_cancel_right₀ hkq]
        simp only [zVar, map_sub, map_mul, eval_X, hlinq, zero_mul, sub_zero] at hev
        exact hngv ((van_iff hgh q.1.1).mpr ((mul_eq_zero.mp hev).resolve_left hkq))
      rw [← q.1.1.mk_rep, ← pV.1.1.mk_rep, mk_eq_mk_iff]
      refine ⟨Units.mk0 (q.1.1.rep k * (pV.1.1.rep k)⁻¹)
        (mul_ne_zero hkq (inv_ne_zero hkp)), funext fun j => ?_⟩
      simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
      calc q.1.1.rep k * (pV.1.1.rep k)⁻¹ * pV.1.1.rep j
          = q.1.1.rep k * (pV.1.1.rep j * (pV.1.1.rep k)⁻¹) := by ring
        _ = q.1.1.rep j := by rw [← hcoord j]; field_simp [hkq]
    exact (show q = pV from sExt hsep) ▸ hoV
  have hsupp : ∀ V : C.Place, ordFn V ≠ 0 → V ∈ bigPlaces := by
    intro V hne
    obtain ⟨q, hVq⟩ := place_exists_center V
    obtain ⟨p, hpF, hqp⟩ := hFcov q
    obtain ⟨u, hu, heq⟩ := (hVsec p).2.2 q hqp
    have ho1 := hordFn V q hVq
    have ho2 : V.HasOrder (sec q) (ordOf p V) := by
      rw [heq]; simpa using place_hasOrder_mul (restrictsUnitAt_place_order_zero hVq hu)
        ((hordOf p).1 V)
    exact Finset.mem_biUnion.mpr ⟨p, hpF, Finsupp.mem_support_iff.mpr (place_hasOrder_unique ho1 ho2 ▸ hne)⟩
  let ord : C.Place →₀ ℤ := Finsupp.onFinset bigPlaces ordFn hsupp
  refine ⟨ord.sum (fun _ m => m), ⟨sec, ord, hsec, fun V q hVq => by simpa [ord, Finsupp.onFinset_apply] using hordFn V q hVq, rfl⟩, ?_⟩
  rintro k' ⟨sec', ord', hsec', hord', rfl⟩
  let g : curveKC C := ⟨sec' p₀ * (sec p₀)⁻¹, (curveKC C).mul_mem (hsec'.1 p₀).2 ((curveKC C).inv_mem (hsec.1 p₀).2)⟩
  have hgnz : g ≠ 0 := fun h0 => mul_ne_zero (hsec'.1 p₀).1 (inv_ne_zero (hsec.1 p₀).1)
    (congr_arg sVal h0)
  obtain ⟨og, hog, hsum0⟩ := place_product_formula C g hgnz
  have hoeq : ord' - ord = og := Finsupp.ext fun V => by
    obtain ⟨q, hVq⟩ := place_exists_center V
    have h1 := hord' V q hVq
    have h2 : V.HasOrder (sec q) (ord V) := by
      simpa [ord, Finsupp.onFinset_apply] using hordFn V q hVq
    have hdiff := place_hasOrder_mul h1 (place_hasOrder_inv h2)
    rw [hsec_ratio sec' sec hsec' hsec q] at hdiff
    simpa [sub_eq_add_neg] using place_hasOrder_unique hdiff (hog V)
  have : (ord' - ord).sum (fun _ m => m) = 0 := by rw [hoeq, hsum0]
  rw [Finsupp.sum_sub_index (fun _ _ _ => rfl)] at this
  exact sub_eq_zero.mp this
lemma intersect_eq_iff (D : X0.CartierDivisor) (C : X0.IrredCurve) (k : ℤ) :
    X0.intersect D C = k ↔ X0.HasIntersection D C k := by
  obtain ⟨k₀, hk₀, huni⟩ := hasIntersectionPairing_X0 D C
  have hex : ∃ m : ℤ, X0.HasIntersection D C m := ⟨k₀, hk₀⟩
  have hval : X0.intersect D C = k₀ := by
    simp only [ProjectiveVariety.intersect, dif_pos hex]
    exact huni _ (choose_spec hex)
  rw [hval]
  exact ⟨fun h => h ▸ hk₀, fun h => (huni k h).symm⟩
lemma intersect_prin (r : X0.AmbientFrac) (hr : r ≠ 0) (hrat : X0.IsRatFunc r)
    (C : X0.IrredCurve) : X0.intersect (prinCartier r hr hrat) C = 0 :=
  (intersect_eq_iff _ C 0).mpr ⟨fun _ => 1, 0, ⟨fun _ => ⟨one_ne_zero, (curveKC C).one_mem⟩, fun p => ⟨Set.univ, isZariskiOpen_univ, trivial, fun q _ => ⟨1, ⟨one_ne_zero, 0, 1, 1, ih1 _ _,
          ih1 _ _, one_not_vanishesAt q.1.1, one_not_vanishesAt q.1.1,
          by simp [prinCartier, mul_inv_cancel₀ hr], by simp⟩, by simp⟩⟩⟩,
    fun V _ _ => place_hasOrder_unit V one_ne_zero
      (by simpa [IrredCurve.toFrac] using V.2.2.1 1)
      (by simpa [IrredCurve.toFrac] using V.2.2.1 1),
    by simp⟩
lemma intersect_zero (C : X0.IrredCurve) : X0.intersect zeroCartier C = 0 := intersect_prin 1 one_ne_zero ⟨0, 1, 1, ih1 _ _, ih1 _ _, isPrime_IX.one_notMem, by simp⟩ C
lemma intersect_add (D₁ D₂ : X0.CartierDivisor) (C : X0.IrredCurve) :
    X0.intersect (addCartier D₁ D₂) C = X0.intersect D₁ C + X0.intersect D₂ C := by
  obtain ⟨s₁, o₁, hs₁, ho₁, hk₁⟩ := (intersect_eq_iff D₁ C _).mp rfl
  obtain ⟨s₂, o₂, hs₂, ho₂, hk₂⟩ := (intersect_eq_iff D₂ C _).mp rfl
  refine (intersect_eq_iff _ C _).mpr ⟨fun p => s₁ p * s₂ p, o₁ + o₂, ⟨fun p => ⟨mul_ne_zero (hs₁.1 p).1 (hs₂.1 p).1, (curveKC C).mul_mem (hs₁.1 p).2 (hs₂.1 p).2⟩, fun p => by
        obtain ⟨U₁, hU₁, hp₁, hc₁⟩ := hs₁.2 p
        obtain ⟨U₂, hU₂, hp₂, hc₂⟩ := hs₂.2 p
        refine ⟨U₁ ∩ U₂, isZariskiOpen_inter hU₁ hU₂, ⟨hp₁, hp₂⟩, fun q ⟨hq₁, hq₂⟩ => ?_⟩
        obtain ⟨u₁, ⟨hu₁, d₁, f₁, g₁, hf₁, hg₁, hng₁, hnf₁, hr₁, hcu₁⟩, he₁⟩ := hc₁ q hq₁
        obtain ⟨u₂, ⟨hu₂, d₂, f₂, g₂, hf₂, hg₂, hng₂, hnf₂, hr₂, hcu₂⟩, he₂⟩ := hc₂ q hq₂
        have hnv : ∀ {e₁ e₂} {a b : P4}, a.IsHomogeneous e₁ → b.IsHomogeneous e₂ → ¬ vanishesAt a q.1.1 → ¬ vanishesAt b q.1.1 → ¬ vanishesAt (a * b) q.1.1 := fun ha hb hna hnb hv => (mul_eq_zero.mp (by
            simpa [map_mul] using hv q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep)).elim
            (fun h0 => hna ((van_iff ha q.1.1).mpr h0))
            (fun h0 => hnb ((van_iff hb q.1.1).mpr h0))
        refine ⟨u₁ * u₂, ⟨mul_ne_zero hu₁ hu₂, d₁ + d₂, f₁ * f₂, g₁ * g₂, hf₁.mul hf₂, hg₁.mul hg₂, hnv hg₁ hg₂ hng₁ hng₂, hnv hf₁ hf₂ hnf₁ hnf₂, ?_, ?_⟩, by dsimp only; rw [he₁, he₂]; ring⟩
        · simp only [addCartier, mul_inv_rev, toFracX_mul]
          calc _ = (D₁.localEq q.1 * (D₁.localEq p.1)⁻¹ * X0.toFrac g₁) * (D₂.localEq q.1 * (D₂.localEq p.1)⁻¹ * X0.toFrac g₂) := by ring
            _ = _ := by rw [hr₁, hr₂]
        · rw [tfc_mul, tfc_mul]
          calc _ = (u₁ * C.toFrac g₁) * (u₂ * C.toFrac g₂) := by ring
            _ = _ := by rw [hcu₁, hcu₂]⟩,
    fun V q hVq => place_hasOrder_mul (ho₁ V q hVq) (ho₂ V q hVq),
    by rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hk₁, hk₂]⟩
lemma intersect_neg (D : X0.CartierDivisor) (C : X0.IrredCurve) :
    X0.intersect (negCartier D) C = -X0.intersect D C := by
  have := intersect_add D (negCartier D) C
  have h0 : X0.intersect (addCartier D (negCartier D)) C = 0 := by
    refine (intersect_eq_iff _ C 0).mpr ⟨fun _ => 1, 0, ⟨fun _ => ⟨one_ne_zero, (curveKC C).one_mem⟩, fun p => ⟨Set.univ, isZariskiOpen_univ, trivial, fun q _ => ⟨1, ⟨one_ne_zero, 0, 1, 1, ih1 _ _,
            ih1 _ _, one_not_vanishesAt q.1.1, one_not_vanishesAt q.1.1,
            by simp [addCartier, negCartier, mul_inv_cancel₀ (D.ne_zero q.1), mul_inv_cancel₀ (D.ne_zero p.1)], by simp⟩, by simp⟩⟩⟩,
      fun V _ _ => place_hasOrder_unit V one_ne_zero
        (by simpa [IrredCurve.toFrac] using V.2.2.1 1)
        (by simpa [IrredCurve.toFrac] using V.2.2.1 1),
      by simp⟩
  omega
lemma intersect_zsmul (m : ℤ) (D : X0.CartierDivisor) (C : X0.IrredCurve) :
    X0.intersect (zsmulCartier m D) C = m * X0.intersect D C := by
  have hnat : ∀ k : ℕ, X0.intersect (nsmulCartier k D) C = (k : ℤ) * X0.intersect D C := fun k => by
    induction k with
    | zero => simp [nsmulCartier, intersect_zero]
    | succ k ih => simp only [nsmulCartier, intersect_add, ih, Nat.cast_succ]; ring
  cases m with
  | ofNat k => simpa [zsmulCartier] using hnat k
  | negSucc k => simp only [zsmulCartier, intersect_neg, hnat, Int.negSucc_eq, Nat.cast_add, Nat.cast_one]; ring
lemma intersect_of_localEquiv {D₁ D₂ : X0.CartierDivisor} (h : CartierLocalEquiv D₁ D₂)
    (C : X0.IrredCurve) : X0.intersect D₁ C = X0.intersect D₂ C := by
  have hdiff : X0.intersect (addCartier D₁ (negCartier D₂)) C = 0 := by
    let E := addCartier D₁ (negCartier D₂)
    choose u hu using fun p : C.locus => restrictsUnitAt_exists p.2 (h p.1)
    refine (intersect_eq_iff E C 0).mpr ⟨u, 0, ⟨fun p => ⟨(hu p).1, by
        obtain ⟨_, d, f, g, hf, hg, hng, _, _, hug⟩ := hu p
        exact ⟨d, f, g, hf, hg, fun hm => hng (p.2 d g hm hg), hug⟩⟩,
        fun p => by
          obtain ⟨_, d₁, f₁, g₁, hf₁, hg₁, hng₁, hnf₁, hr₁, hu₁⟩ := hu p
          obtain ⟨U, hU, hpU, hc⟩ := E.compat p.1
          refine ⟨U, hU, hpU, fun q hq => ?_⟩
          obtain ⟨v, hv⟩ := restrictsUnitAt_exists q.2 (hc q.1 hq)
          refine ⟨v, hv, ?_⟩
          obtain ⟨_, d₂, f₂, g₂, _, hg₂, hng₂, _, hr₂, hu₂⟩ := hu q
          obtain ⟨_, d₃, f₃, g₃, _, hg₃, hng₃, _, hr₃, hv₃⟩ := hv
          have hmem : f₂ * (g₃ * g₁) - (f₃ * f₁) * g₂ ∈ IX := mem_IX_of_toFrac_eq (by
            simp only [toFracX_mul, ← hr₁, ← hr₂, ← hr₃, E, addCartier, negCartier]
            field_simp [D₁.ne_zero p.1, D₂.ne_zero p.1])
          have h1C := ctf_nz (C := C) fun hm => hng₁ (p.2 d₁ g₁ hm hg₁)
          have h2C := ctf_nz (C := C) fun hm => hng₂ (q.2 d₂ g₂ hm hg₂)
          have h3C := ctf_nz (C := C) fun hm => hng₃ (q.2 d₃ g₃ hm hg₃)
          apply mul_right_cancel₀ (mul_ne_zero h2C (mul_ne_zero h3C h1C))
          have hCe : C.toFrac f₂ * (C.toFrac g₃ * C.toFrac g₁) = (C.toFrac f₃ * C.toFrac f₁) * C.toFrac g₂ := sub_eq_zero.mp (by
            rw [← tfc_mul, ← tfc_mul, ← tfc_mul, ← tfc_mul, ← toFracC_sub]
            exact (toFracC_eq_zero_iff C _).mpr (C.2.1.2.2.1 hmem))
          calc u q * (C.toFrac g₂ * (C.toFrac g₃ * C.toFrac g₁))
              = (u q * C.toFrac g₂) * (C.toFrac g₃ * C.toFrac g₁) := by ring
            _ = (v * C.toFrac g₃) * (u p * C.toFrac g₁) * C.toFrac g₂ := by rw [hu₂, hCe, hv₃, hu₁]
            _ = v * u p * (C.toFrac g₂ * (C.toFrac g₃ * C.toFrac g₁)) := by ring⟩,
      fun V q hVq => restrictsUnitAt_place_order_zero hVq (hu q), by simp⟩
  rw [intersect_add, intersect_neg] at hdiff; omega
theorem two_intersect_decomp (D : X0.CartierDivisor) :
    ∃ a b : ℤ, ∀ C : X0.IrredCurve, 2 * X0.intersect D C = a * X0.intersect cF1 C + b * X0.intersect cF2 C := by
  obtain ⟨a, b, r, hr, hrat, hle⟩ := two_cartier_decomp D
  refine ⟨a, b, fun C => ?_⟩
  have := intersect_of_localEquiv hle C
  rwa [intersect_zsmul, intersect_add, intersect_prin, zero_add, intersect_add, intersect_zsmul, intersect_zsmul] at this

/-! ### Section 4C: Exact intersection numbers `(F_1 · C, F_2 · C)` on all curves `C ⊆ X_0` -/

open scoped Classical in
lemma intersect_basepointFree_aux (C : X0.IrredCurve) (D : X0.CartierDivisor)
    (a₀ a₁ b₀ b₁ : Fin 4)
    (hD : ∀ p : X0.carrier, D.localEq p = if p ∈ chartU a₀ ∪ chartU a₁ then 1
      else X0.toFrac (zVar a₀.castSucc) * (X0.toFrac (zVar b₀.castSucc))⁻¹)
    (hrat_eq : X0.toFrac (zVar a₀.castSucc) * (X0.toFrac (zVar b₀.castSucc))⁻¹ = X0.toFrac (zVar a₁.castSucc) * (X0.toFrac (zVar b₁.castSucc))⁻¹)
    (hcover : ∀ p : X0.carrier, p ∈ (chartU a₀ ∪ chartU a₁) ∪ (chartU b₀ ∪ chartU b₁)) :
    (zVar a₀.castSucc ∈ C.1 ∧ zVar a₁.castSucc ∈ C.1 → X0.intersect D C = 0) ∧
    ((∀ p : C.locus, p.1 ∈ chartU a₀ ∪ chartU a₁) → X0.intersect D C = 0) ∧
    (∀ (g : curveKC C), (zVar b₀.castSucc ∉ C.1 → g.1 = C.toFrac (zVar a₀.castSucc) * (C.toFrac (zVar b₀.castSucc))⁻¹) → (zVar b₁.castSucc ∉ C.1 → g.1 = C.toFrac (zVar a₁.castSucc) * (C.toFrac (zVar b₁.castSucc))⁻¹) →
      (zVar b₀.castSucc ∉ C.1 ∨ zVar b₁.castSucc ∉ C.1) →
      ∀ hg : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ g, X0.intersect D C = ((let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra; finrank RatC (curveKC C)) : ℤ)) := by
  classical
  have hU_a : X0.IsZariskiOpen (chartU a₀ ∪ chartU a₁) := isZariskiOpen_union (isZariskiOpen_chartU a₀) (isZariskiOpen_chartU a₁)
  have hU_b : X0.IsZariskiOpen (chartU b₀ ∪ chartU b₁) := isZariskiOpen_union (isZariskiOpen_chartU b₀) (isZariskiOpen_chartU b₁)
  have hrnz : X0.toFrac (zVar a₀.castSucc) * (X0.toFrac (zVar b₀.castSucc))⁻¹ ≠ 0 := mul_ne_zero (tfZ_nz a₀) (inv_ne_zero (tfZ_nz b₀))
  refine ⟨fun ⟨ha0, ha1⟩ => ?_, fun hall => ?_, fun g hgb0 hgb1 hbor hg => ?_⟩
  · have hnotA : ∀ p : C.locus, p.1 ∉ chartU a₀ ∪ chartU a₁ := fun p hp => hp.elim (fun h => h (p.2 1 _ ha0 (ihX _ _)))
        (fun h => h (p.2 1 _ ha1 (ihX _ _)))
    refine (intersect_eq_iff D C 0).mpr ⟨fun _ => 1, 0, ⟨fun _ => ⟨one_ne_zero, (curveKC C).one_mem⟩, fun p => ⟨Set.univ, isZariskiOpen_univ, trivial, fun q _ => ⟨1, ⟨one_ne_zero, 0, 1, 1, ih1 _ _,
            ih1 _ _, one_not_vanishesAt q.1.1, one_not_vanishesAt q.1.1,
            by rw [hD q.1, hD p.1, if_neg (hnotA q), if_neg (hnotA p), mul_inv_cancel₀ hrnz, one_mul], by simp⟩, by simp⟩⟩⟩,
      fun V _ _ => place_hasOrder_unit V one_ne_zero
        (by simpa [IrredCurve.toFrac] using V.2.2.1 1)
        (by simpa [IrredCurve.toFrac] using V.2.2.1 1), by simp⟩
  · refine (intersect_eq_iff D C 0).mpr ⟨fun _ => 1, 0, ⟨fun _ => ⟨one_ne_zero, (curveKC C).one_mem⟩, fun p => ⟨Set.univ, isZariskiOpen_univ, trivial, fun q _ => ⟨1, ⟨one_ne_zero, 0, 1, 1, ih1 _ _,
            ih1 _ _, one_not_vanishesAt q.1.1, one_not_vanishesAt q.1.1,
            by rw [hD q.1, hD p.1, if_pos (hall q), if_pos (hall p)]; simp, by simp⟩, by simp⟩⟩⟩,
      fun V _ _ => place_hasOrder_unit V one_ne_zero
        (by simpa [IrredCurve.toFrac] using V.2.2.1 1)
        (by simpa [IrredCurve.toFrac] using V.2.2.1 1), by simp⟩
  · have hgnz : g.1 ≠ 0 := fun h0 => hg 0 ((map_zero _).trans (sExt h0.symm))
    have hgab : ∀ q : C.locus, q.1 ∈ chartU a₀ ∪ chartU a₁ → q.1 ∈ chartU b₀ ∪ chartU b₁ → X0.RestrictsUnitAt C q.1
          (X0.toFrac (zVar a₀.castSucc) * (X0.toFrac (zVar b₀.castSucc))⁻¹) g.1 := by
      intro q hqa hqb
      have hcase : ∀ (ai bi : Fin 4), X0.toFrac (zVar a₀.castSucc) * (X0.toFrac (zVar b₀.castSucc))⁻¹ = X0.toFrac (zVar ai.castSucc) * (X0.toFrac (zVar bi.castSucc))⁻¹ → (zVar bi.castSucc ∉ C.1 →
            g.1 = C.toFrac (zVar ai.castSucc) * (C.toFrac (zVar bi.castSucc))⁻¹) →
          q.1 ∈ chartU ai → q.1 ∈ chartU bi →
          X0.RestrictsUnitAt C q.1
            (X0.toFrac (zVar a₀.castSucc) * (X0.toFrac (zVar b₀.castSucc))⁻¹) g.1 := by
        intro ai bi hre hge hqai hqbi
        have hnbi : zVar bi.castSucc ∉ C.1 := fun hm => hqbi (q.2 1 _ hm (ihX _ _))
        exact ⟨hgnz, 1, zVar ai.castSucc, zVar bi.castSucc, ihX _ _, ihX _ _, hqbi, hqai, by rw [hre, inv_mul_cancel_right₀ (tfZ_nz bi)], by rw [hge hnbi, inv_mul_cancel_right₀ (ctf_nz hnbi)]⟩
      have hcross : X0.toFrac (zVar a₀.castSucc) * X0.toFrac (zVar b₁.castSucc) = X0.toFrac (zVar a₁.castSucc) * X0.toFrac (zVar b₀.castSucc) := by
        have hb0n := tfZ_nz b₀; have hb1n := tfZ_nz b₁
        calc X0.toFrac (zVar a₀.castSucc) * X0.toFrac (zVar b₁.castSucc)
            = X0.toFrac (zVar a₀.castSucc) * (X0.toFrac (zVar b₀.castSucc))⁻¹ * X0.toFrac (zVar b₀.castSucc) * X0.toFrac (zVar b₁.castSucc) := by
                  rw [inv_mul_cancel_right₀ hb0n]
          _ = X0.toFrac (zVar a₁.castSucc) * (X0.toFrac (zVar b₁.castSucc))⁻¹ * X0.toFrac (zVar b₁.castSucc) * X0.toFrac (zVar b₀.castSucc) := by
                  rw [hrat_eq]; ring
          _ = _ := by rw [inv_mul_cancel_right₀ hb1n]
      have hcmem : zVar a₀.castSucc * zVar b₁.castSucc - zVar a₁.castSucc * zVar b₀.castSucc ∈ IX := mem_IX_of_toFrac_eq (by rw [toFracX_mul, toFracX_mul, hcross])
      have hcev := q.1.2 2 _ hcmem
        (((ihX _ _).mul (ihX _ _)).sub
          ((ihX _ _).mul (ihX _ _)))
        q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep
      simp only [map_sub, map_mul, sub_eq_zero] at hcev
      rcases hqa with ha0 | ha1 <;> rcases hqb with hb0 | hb1
      · exact hcase a₀ b₀ rfl hgb0 ha0 hb0
      · have hnz : eval q.1.1.rep (zVar a₁.castSucc) * eval q.1.1.rep (zVar b₀.castSucc) ≠ 0 := hcev ▸ mul_ne_zero
            (fun h0 => ha0 ((van_iff (ihX _ _) q.1.1).mpr h0))
            (fun h0 => hb1 ((van_iff (ihX _ _) q.1.1).mpr h0))
        exact hcase a₀ b₀ rfl hgb0 ha0 fun hv =>
          right_ne_zero_of_mul hnz (hv q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep)
      · have hnz : eval q.1.1.rep (zVar a₀.castSucc) * eval q.1.1.rep (zVar b₁.castSucc) ≠ 0 := hcev.symm ▸ mul_ne_zero
            (fun h0 => ha1 ((van_iff (ihX _ _) q.1.1).mpr h0))
            (fun h0 => hb0 ((van_iff (ihX _ _) q.1.1).mpr h0))
        exact hcase a₀ b₀ rfl hgb0 (fun hv =>
          left_ne_zero_of_mul hnz (hv q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep)) hb0
      · exact hcase a₁ b₁ hrat_eq hgb1 ha1 hb1
    let sec : C.locus → C.AmbientFrac := fun p => if p.1 ∈ chartU a₀ ∪ chartU a₁ then 1 else g.1
    have hsec : X0.IsRestrictedSection D C sec := by
      refine ⟨fun p => by dsimp only [sec]; split_ifs; exacts [⟨one_ne_zero, (curveKC C).one_mem⟩, ⟨hgnz, g.2⟩], fun p => ?_⟩
      by_cases hpa : p.1 ∈ chartU a₀ ∪ chartU a₁
      · refine ⟨chartU a₀ ∪ chartU a₁, hU_a, hpa, fun q hqa => ⟨1, ⟨one_ne_zero, 0, 1, 1, ih1 _ _, ih1 _ _, one_not_vanishesAt q.1.1, one_not_vanishesAt q.1.1,
            by rw [hD q.1, hD p.1, if_pos hqa, if_pos hpa]; simp, by simp⟩,
          by simp only [sec, if_pos hqa, if_pos hpa, one_mul]⟩⟩
      · have hpb : p.1 ∈ chartU b₀ ∪ chartU b₁ := (hcover p.1).resolve_left hpa
        refine ⟨chartU b₀ ∪ chartU b₁, hU_b, hpb, fun q hqb => ?_⟩
        by_cases hqa : q.1 ∈ chartU a₀ ∪ chartU a₁
        · obtain ⟨_, d, f, g', hf, hg', hng', hnf, hr', hug'⟩ := hgab q hqa hqb
          refine ⟨g.1⁻¹, ⟨inv_ne_zero hgnz, d, g', f, hg', hf, hnf, hng', ?_, by rw [← hug', ← mul_assoc, inv_mul_cancel₀ hgnz, one_mul]⟩, by simp only [sec, if_pos hqa, if_neg hpa, inv_mul_cancel₀ hgnz]⟩
          rw [hD q.1, hD p.1, if_pos hqa, if_neg hpa, one_mul, ← hr', ← mul_assoc, inv_mul_cancel₀ hrnz, one_mul]
        · exact ⟨1, ⟨one_ne_zero, 0, 1, 1, ih1 _ _, ih1 _ _, one_not_vanishesAt q.1.1, one_not_vanishesAt q.1.1, by rw [hD q.1, hD p.1, if_neg hqa, if_neg hpa, mul_inv_cancel₀ hrnz, one_mul],
            by simp⟩, by simp only [sec, if_neg hqa, if_neg hpa, one_mul]⟩
    obtain ⟨ordPos, hPos1, hPos0, _, hSum⟩ := place_zero_sum C g hg (curveKC_finite C g hg)
    refine (intersect_eq_iff D C _).mpr ⟨sec, ordPos, hsec, fun V q hVq => ?_, hSum⟩
    by_cases hqa : q.1 ∈ chartU a₀ ∪ chartU a₁
    · have hnmax : ¬ V.IsMax g.1 := fun hm => by
        have hcase : ∀ (ai bi : Fin 4), q.1 ∈ chartU ai → (zVar bi.castSucc ∉ C.1 → g.1 = C.toFrac (zVar ai.castSucc) * (C.toFrac (zVar bi.castSucc))⁻¹) → zVar bi.castSucc ∉ C.1 → False := fun ai bi hqai hge hnbi => by
          have hnai : zVar ai.castSucc ∉ C.1 := fun hm' => hqai (q.2 1 _ hm' (ihX _ _))
          have hreg : C.IsRegularAt q.1 g.1⁻¹ := ⟨1, zVar bi.castSucc, zVar ai.castSucc, ihX _ _, ihX _ _, hqai, by
              rw [hge hnbi, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel₀ (ctf_nz hnai), mul_one]⟩
          exact (hm.2.resolve_left hgnz) (hVq.2 g.1⁻¹ hreg).1
        have hcross : zVar a₀.castSucc * zVar b₁.castSucc - zVar a₁.castSucc * zVar b₀.castSucc ∈ C.1 := C.2.1.2.2.1 <| mem_IX_of_toFrac_eq (by
            have hb0n := tfZ_nz b₀; have hb1n := tfZ_nz b₁
            rw [toFracX_mul, toFracX_mul]
            calc X0.toFrac (zVar a₀.castSucc) * X0.toFrac (zVar b₁.castSucc)
                = X0.toFrac (zVar a₀.castSucc) * (X0.toFrac (zVar b₀.castSucc))⁻¹ * X0.toFrac (zVar b₀.castSucc) * X0.toFrac (zVar b₁.castSucc) := by
                      rw [inv_mul_cancel_right₀ hb0n]
              _ = X0.toFrac (zVar a₁.castSucc) * (X0.toFrac (zVar b₁.castSucc))⁻¹ * X0.toFrac (zVar b₁.castSucc) * X0.toFrac (zVar b₀.castSucc) := by
                      rw [hrat_eq]; ring
              _ = _ := by rw [inv_mul_cancel_right₀ hb1n])
        rcases hqa with ha0 | ha1
        · by_cases hb0 : zVar b₀.castSucc ∉ C.1
          · exact hcase a₀ b₀ ha0 hgb0 hb0
          · push Not at hb0
            have hb1 := hbor.resolve_left (not_not.mpr hb0)
            have hprod : zVar a₀.castSucc * zVar b₁.castSucc ∈ C.1 := by
              have h1 := C.1.add_mem hcross (C.1.mul_mem_left (zVar a₁.castSucc) hb0); rwa [sub_add_cancel] at h1
            exact (C.2.1.2.1.mem_or_mem hprod).elim
              (fun h => ha0 (q.2 1 _ h (ihX _ _))) hb1
        · by_cases hb1 : zVar b₁.castSucc ∉ C.1
          · exact hcase a₁ b₁ ha1 hgb1 hb1
          · push Not at hb1
            have hb0 := hbor.resolve_right (not_not.mpr hb1)
            have hprod : zVar a₁.castSucc * zVar b₀.castSucc ∈ C.1 := by
              have h1 := C.1.sub_mem (C.1.mul_mem_left (zVar a₀.castSucc) hb1) hcross; rwa [sub_sub_cancel] at h1
            exact (C.2.1.2.1.mem_or_mem hprod).elim
              (fun h => ha1 (q.2 1 _ h (ihX _ _))) hb0
      simp only [sec, if_pos hqa, hPos0 V hnmax]
      exact place_hasOrder_unit V one_ne_zero
        (by simpa [IrredCurve.toFrac] using V.2.2.1 1)
        (by simpa [IrredCurve.toFrac] using V.2.2.1 1)
    · have hqb : q.1 ∈ chartU b₀ ∪ chartU b₁ := (hcover q.1).resolve_left hqa
      have hmax : V.IsMax g.1 := by
        have hcase : ∀ (ai bi : Fin 4), q.1 ∈ chartU bi → q.1 ∉ chartU ai → (zVar bi.castSucc ∉ C.1 → g.1 = C.toFrac (zVar ai.castSucc) * (C.toFrac (zVar bi.castSucc))⁻¹) → V.IsMax g.1 := fun ai bi hqbi hnqai hge => by
          have hnbi : zVar bi.castSucc ∉ C.1 := fun hm => hqbi (q.2 1 _ hm (ihX _ _))
          have hreg : C.IsRegularAt q.1 g.1 := ⟨1, zVar ai.castSucc, zVar bi.castSucc, ihX _ _, ihX _ _, hqbi, by
              rw [hge hnbi, inv_mul_cancel_right₀ (ctf_nz hnbi)]⟩
          refine ⟨(hVq.2 g.1 hreg).1, Or.inr fun hgi => ?_⟩
          obtain ⟨d, f, g', hf, hg', hng', hrel⟩ := (hVq.2 g.1 hreg).2 hgnz hgi
          have hnai : zVar ai.castSucc ∉ C.1 := fun hm => hgnz (by
            rw [hge hnbi]; simp [IrredCurve.toFrac, eq_zero_iff_mem.mpr hm])
          have hmem : zVar bi.castSucc * g' - zVar ai.castSucc * f ∈ C.1 := mem_curve_of_toFrac_eq C (by
              rw [tfc_mul, tfc_mul, ← hrel, hge hnbi, mul_inv_rev, inv_inv]
              field_simp [ctf_nz hnai])
          have hev := q.2 (1 + d) _ hmem
            (((ihX _ _).mul hg').sub
              ((ihX _ _).mul hf))
            q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep
          have hai0 := (not_not.mp hnqai) q.1.1.rep q.1.1.rep_nonzero q.1.1.mk_rep
          simp only [map_sub, map_mul, hai0, zero_mul, sub_zero] at hev
          exact hng' ((van_iff hg' q.1.1).mpr ((mul_eq_zero.mp hev).resolve_left
            fun h0 => hqbi ((van_iff (ihX _ _) q.1.1).mpr h0)))
        rcases hqb with hb0 | hb1
        · exact hcase a₀ b₀ hb0 (fun h => hqa (Or.inl h)) hgb0
        · exact hcase a₁ b₁ hb1 (fun h => hqa (Or.inr h)) hgb1
      simp only [sec, if_neg hqa]; exact (hPos1 V hmax).2
lemma finrank_ratCLift_eq_one {K : Type*} [Field K] [Algebra ℂ K] {g : K}
    (hg : ∀ c : ℂ, algebraMap ℂ K c ≠ g)
    (hgen : ∀ s : K, ∃ p q : ℂ[X], paev g q ≠ 0 ∧ s * paev g q = paev g p) :
    (let _ : Algebra RatC K := (ratCLift hg).toRingHom.toAlgebra; finrank RatC K) = 1 := by
  let _ : Algebra RatC K := (ratCLift hg).toRingHom.toAlgebra
  have hsurj : Function.Surjective (ratCLift hg) := fun s => by
    obtain ⟨p, q, hqn, hsq⟩ := hgen s
    have hq : q ≠ 0 := fun h0 => hqn (by simp [h0])
    refine ⟨mk' RatC p ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq⟩, ?_⟩
    apply mul_right_cancel₀ hqn
    have h1 := congr_arg (ratCLift hg)
      (mk'_spec RatC p ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq⟩)
    simpa [map_mul, ratCLift, hsq] using h1
  let e : RatC ≃ₗ[RatC] K :=
    { RingEquiv.ofBijective (ratCLift hg).toRingHom ⟨(ratCLift hg).injective, hsurj⟩ with
      map_smul' := fun r x => map_mul (ratCLift hg) r x }
  rw [← e.finrank_eq, Module.finrank_self]
lemma finrank_ratCLift_sq {K : Type*} [Field K] [Algebra ℂ K] [CharZero K] {u g : K}
    (hu2 : u ^ 2 = g) (hg : ∀ c : ℂ, algebraMap ℂ K c ≠ g)
    (hgen : ∀ s : K, ∃ p q : ℂ[X], paev u q ≠ 0 ∧ s * paev u q = paev u p) :
    (let _ : Algebra RatC K := (ratCLift hg).toRingHom.toAlgebra; finrank RatC K) = 2 := by
  let _ : Algebra RatC K := (ratCLift hg).toRingHom.toAlgebra
  have hnot_mem : u ∉ Set.range (ratCLift hg) := by
    rintro ⟨r, hr⟩
    obtain ⟨⟨p, q⟩, rfl⟩ := mk'_surjective (nonZeroDivisors ℂ[X]) r
    have hq : q.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.2
    have hu_nc : ∀ c : ℂ, algebraMap ℂ K c ≠ u := fun c hc => hg (c ^ 2) (by rw [map_pow, hc, hu2])
    have heq : u * paev (u ^ 2) q.1 = paev (u ^ 2) p := by
      have h1 := congr_arg (ratCLift hg) (mk'_spec RatC p q)
      have halg : ∀ f : ℂ[X], ratCLift hg (algebraMap ℂ[X] RatC f) = paev g f := lift_eq _
      rw [map_mul, hr, halg, halg, ← hu2] at h1; exact h1
    let F : ℂ[X] := pX * q.1.comp (pX ^ 2) - p.comp (pX ^ 2)
    have hF0 : paev u F = 0 := by simp [F, Polynomial.aeval_comp, heq]
    have hFeq := aeval_injective_of_not_const hu_nc (hF0.trans (map_zero _).symm)
    have hdeg := congr_arg (fun Q => Q.natDegree % 2) (sub_eq_zero.mp hFeq)
    have hq2 : q.1.comp (pX ^ 2) ≠ 0 := fun h0 => hq (by
      have := congr_arg (fun Q => Q.coeff (2 * q.1.natDegree)) h0
      rw [Polynomial.coeff_zero] at this
      have hnd : (q.1.comp (pX ^ 2)).natDegree = 2 * q.1.natDegree := by
        rw [natDegree_comp, natDegree_X_pow]; ring
      rw [← hnd] at this
      have hlc : (q.1.comp (pX ^ 2)).leadingCoeff = q.1.leadingCoeff := by
        rw [Polynomial.leadingCoeff_comp (by simp)]; simp
      exact (leadingCoeff_ne_zero.mpr hq (hlc.symm.trans this)).elim)
    by_cases hp : p = 0
    · exact mul_ne_zero Polynomial.X_ne_zero hq2 (by simpa [hp] using sub_eq_zero.mp hFeq)
    · rw [natDegree_mul Polynomial.X_ne_zero hq2, natDegree_X, natDegree_comp, natDegree_comp, natDegree_X_pow] at hdeg
      omega
  let v : Fin 2 → K := ![1, u]
  have hli : LinearIndependent RatC v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    simp only [Fin.sum_univ_two, Fin.isValue, v, cons_val_zero, cons_val_one, smul_def, mul_one] at hc
    have hc1 : c 1 = 0 := by_contra fun hn => hnot_mem ⟨-(c 0 * (c 1)⁻¹), by
      rw [map_neg, map_mul, map_inv₀]
      have h1 : algebraMap RatC K (c 1) ≠ 0 := (map_ne_zero_iff _ (ratCLift hg).injective).mpr hn
      have h2 : algebraMap RatC K (c 1) * u = -algebraMap RatC K (c 0) := eq_neg_of_add_eq_zero_right hc
      calc -(algebraMap RatC K (c 0) * (algebraMap RatC K (c 1))⁻¹)
          = -algebraMap RatC K (c 0) * (algebraMap RatC K (c 1))⁻¹ := by ring
        _ = u := by rw [← h2, mul_right_comm, mul_inv_cancel₀ h1, one_mul]⟩
    have hc0 : c 0 = 0 := (ratCLift hg).injective (by simpa [hc1] using hc)
    intro i; fin_cases i <;> assumption
  have hv0 : (1 : K) ∈ Submodule.span RatC (Set.range v) := Submodule.subset_span ⟨(0 : Fin 2), rfl⟩
  have hv1 : u ∈ Submodule.span RatC (Set.range v) := Submodule.subset_span ⟨(1 : Fin 2), rfl⟩
  have hu_int : IsIntegral RatC u := ⟨pX ^ 2 - pC (algebraMap ℂ[X] RatC pX), Polynomial.monic_X_pow_sub_C _ (by omega), by
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]; rw [hu2]; change g - ratCLift hg _ = 0; rw [ratCLift_X, sub_self]⟩
  have hpow : ∀ n : ℕ, u ^ n ∈ Submodule.span RatC (Set.range v) := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simpa only [pow_zero] using hv0
      | 1 => simpa only [pow_one] using hv1
      | k + 2 =>
        rw [pow_add, mul_comm, hu2, ← ratCLift_X hg]
        exact smul_mem _ (algebraMap ℂ[X] RatC pX) (ih k (by omega))
  have hadj_le : ∀ w ∈ Algebra.adjoin RatC ({u} : Set K), w ∈ Submodule.span RatC (Set.range v) := fun w hw => by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw; obtain ⟨Q, rfl⟩ := hw
    exact Polynomial.induction_on' Q (fun a b ha hb => by
      change paev u (a + b) ∈ _; rw [map_add]; exact add_mem _ ha hb) fun n r => by
      change paev u (pmon n r) ∈ _
      rw [Polynomial.aeval_monomial]; exact smul_mem _ r (hpow n)
  have hsp : Submodule.span RatC (Set.range v) = ⊤ := eq_top_iff.mpr fun s _ => by
    obtain ⟨_, hinv⟩ := adjoin_integral_inv_and_finite hu_int
    obtain ⟨p, q, hqn, hsq⟩ := hgen s
    have hm : ∀ F : ℂ[X], paev u F ∈ Algebra.adjoin RatC ({u} : Set K) := fun F => Polynomial.induction_on' F (fun a b ha hb => by
        rw [map_add]; exact Subalgebra.add_mem _ ha hb)
        fun n c => by
          change paev u (pmon n c) ∈ _
          rw [Polynomial.aeval_monomial, ← (ratCLift hg).commutes c]
          exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
            (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton RatC u) n)
    rw [eq_mul_inv_of_mul_eq₀ hqn hsq]
    exact hadj_le _ (Subalgebra.mul_mem _ (hm p) (hinv _ (hm q) hqn))
  rw [finrank_eq_card_basis (Basis.mk hli hsp.ge), Fintype.card_fin]
lemma irred_X_sub_C_st (i : Fin 2) (c : ℂ) :
    Irreducible (mX i - mC c : ST) := by
  have hd : (mX i - mC c : ST).totalDegree = 1 := le_antisymm
    ((totalDegree_sub _ _).trans (max_le (by simp) (by simp)))
    (by
      have hm : single i 1 ∈ (mX i - mC c : ST).support := by
        rw [mSup, coeff_sub, coeff_X, coeff_C, if_neg (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))]; norm_num
      simpa using le_totalDegree hm)
  refine ⟨fun hu => by
    have := st_totalDegree_mul hu.ne_zero (hu.unit⁻¹ : STˣ).ne_zero
    have hmul : (mX i - mC c : ST) * (hu.unit⁻¹ : STˣ) = 1 := hu.mul_val_inv
    rw [hmul, totalDegree_one, hd] at this; omega, fun a b hab => ?_⟩
  have habn : a * b ≠ 0 := fun h0 => by rw [hab, h0] at hd; simp at hd
  have han : a ≠ 0 := left_ne_zero_of_mul habn
  have hbn : b ≠ 0 := right_ne_zero_of_mul habn
  rw [hab, st_totalDegree_mul han hbn] at hd
  rcases (show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega) with ha0 | hb0
  · have hw := totalDegree_eq_zero_iff_eq_C.mp ha0
    exact Or.inl (hw.symm ▸ (Ne.isUnit fun h => han (by rw [hw, h, map_zero])).map mC)
  · have hw := totalDegree_eq_zero_iff_eq_C.mp hb0
    exact Or.inr (hw.symm ▸ (Ne.isUnit fun h => hbn (by rw [hw, h, map_zero])).map mC)
lemma curve_toFrac_dehom_eq (C : X0.IrredCurve) (φ : P4 →+* C.AmbientFrac)
    (hφC : ∀ a : ℂ, φ (mC a) = C.toFrac (mC a))
    (hvar : ∀ k : Fin 5, C.toFrac (zVar k) * (C.toFrac (zVar 0))⁻¹ = φ (zVar k))
    (d : ℕ) (r : P4) (hrh : r.IsHomogeneous d) :
    C.toFrac r * (C.toFrac (zVar 0) ^ d)⁻¹ = φ r := by
  have htf_r : C.toFrac r = ∑ m ∈ r.support, C.toFrac (monomial m (r.coeff m)) := by
    let tf : P4 →+* C.AmbientFrac := (algebraMap (P4 ⧸ C.1) C.AmbientFrac).comp (Ideal.Quotient.mk C.1)
    change tf r = ∑ m ∈ r.support, tf _; conv_lhs => rw [r.as_sum]; exact map_sum tf _ _
  rw [htf_r, sum_mul, show φ r = ∑ m ∈ r.support, φ (monomial m (r.coeff m)) by
    conv_lhs => rw [r.as_sum]; exact map_sum φ _ _]
  refine sum_congr rfl fun m hm => ?_
  have hmd : ∑ k : Fin 5, m k = d := by
    simpa [weight_apply, sum_fintype] using hrh (mSup.mp hm)
  rw [monomial_eq, pSup m (subset_univ _) _ (fun _ _ => pow_zero _), tfc_mul, map_mul φ, hφC, map_prod φ, mul_assoc]
  refine congr_arg (C.toFrac (mC (r.coeff m)) * ·) ?_
  have hpr1 : C.toFrac (∏ k : Fin 5, mX k ^ m k) = ∏ k : Fin 5, C.toFrac (zVar k) ^ m k := by
    simp only [IrredCurve.toFrac, map_prod, map_pow, zVar]
  have hpr2 : (C.toFrac (zVar 0) ^ d)⁻¹ = ∏ k : Fin 5, (C.toFrac (zVar 0))⁻¹ ^ m k := by
    rw [← inv_pow, ← hmd, ← prod_pow_eq_pow_sum]
  rw [hpr1, hpr2, ← prod_mul_distrib]
  exact prod_congr rfl fun k _ => by
    rw [← mul_pow, map_pow φ]; exact congr_arg (· ^ m k) (hvar k)
lemma finrank_two_of_linear (C : X0.IrredCurve) (h : ST) (hh : Irreducible h)
    (hCh : C.1 = pIrred h) (i : Fin 2) (c : ℂ) (hc0 : c ≠ 0)
    (hass : Associated h (mX i - mC c))
    (g : curveKC C) (hg : ∀ c' : ℂ, algebraMap ℂ (curveKC C) c' ≠ g)
    (hnbj : zVar (if (1 - i : Fin 2) = 1 then (1 : Fin 4) else 2).castSucc ∉ C.1)
    (hge : g.1 = C.toFrac (zVar 0) * (C.toFrac (zVar (if (1 - i : Fin 2) = 1 then (1 : Fin 4) else 2).castSucc))⁻¹) :
    (let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra;
      finrank RatC (curveKC C)) = 2 := by
  let j : Fin 2 := 1 - i
  have hhom1 : ∀ (a b : Fin 5) (r : ℂ), (zVar a - mC r * zVar b).IsHomogeneous 1 := fun a b r => (ihX ℂ a).sub
      (IsHom.C_mul (ihX ℂ b) r)
  have hz0 : zVar 0 ∉ C.1 := z0_notMem_primeOfIrred hh ∘ (hCh ▸ ·)
  have : CharZero (curveKC C) := curveKC_charZero C
  have hz4 : zVar 4 ∉ C.1 := fun hm => by
    rw [hCh] at hm
    have hd : (mX i - mC c) ∣ mX 0 * mX 1 := hass.dvd_iff_dvd_left.mp (by
        simpa [hc_self (ihX ℂ (4 : Fin 5)), zVar, hom0]
          using hm 1)
    have := congr_arg (eval (fun k => if k = i then c else 1)) hd.choose_spec
    fin_cases i <;> simp [hc0] at this
  let u : curveKC C := ⟨C.toFrac (mC c * zVar 0) * (C.toFrac (zVar 4))⁻¹, 1, mC c * zVar 0, zVar 4, IsHom.C_mul (ihX ℂ (0 : Fin 5)) c, ihX _ _, hz4, inv_mul_cancel_right₀ (ctf_nz hz4) _⟩
  let bj : Fin 4 := if j = 1 then 1 else 2
  let bi : Fin 4 := if i = 1 then 1 else 2
  have hmem_z4 : zVar 4 ^ 2 - mC (c ^ 2) * zVar 0 * zVar bj.castSucc ∈ C.1 := by
    rw [hCh]; intro k
    have hhom : (zVar 4 ^ 2 - mC (c ^ 2) * zVar 0 * zVar bj.castSucc).IsHomogeneous 2 :=
      (by have h4 := (ihX ℂ (4 : Fin 5)).pow 2
          have h0b := (IsHom.C_mul
            (ihX ℂ (0 : Fin 5)) (c ^ 2)).mul
            (ihX ℂ bj.castSucc)
          exact h4.sub h0b)
    by_cases hk : k = 2
    · subst hk; rw [(hc_self hhom)]
      refine hass.dvd_iff_dvd_left.mpr
        ⟨mX j ^ 2 * (mX i + mC c), ?_⟩
      fin_cases i <;> (simp [j, bj, zVar, hom0]; ring)
    · rw [homComp_ne hhom (Ne.symm hk), map_zero]; exact dvd_zero h
  have hu2 : u ^ 2 = g := sExt <| by
    have h4eq : C.toFrac (zVar 4) ^ 2 = C.toFrac (mC (c ^ 2)) * C.toFrac (zVar 0) * C.toFrac (zVar bj.castSucc) := sub_eq_zero.mp (by
      rw [← toFracC_pow, ← tfc_mul, ← tfc_mul, ← toFracC_sub]
      exact (toFracC_eq_zero_iff C _).mpr hmem_z4)
    change (C.toFrac (mC c * zVar 0) * (C.toFrac (zVar 4))⁻¹) ^ 2 = g.1
    rw [hge, tfc_mul, mul_pow, mul_pow, inv_pow, h4eq, map_pow, toFracC_pow]
    have h4nz : C.toFrac (mC c) ^ 2 * C.toFrac (zVar 0) * C.toFrac (zVar bj.castSucc) ≠ 0 := by
      rw [← toFracC_pow, ← map_pow, ← h4eq]; exact pow_ne_zero 2 (ctf_nz hz4)
    refine (mul_inv_eq_iff_eq_mul₀ h4nz).mpr ?_
    have hcr : ∀ x y z zi : C.AmbientFrac, zi * z = 1 → x * zi * (y * x * z) = y * x ^ 2 := fun x y z zi h => by
      calc x * zi * (y * x * z) = y * x ^ 2 * (zi * z) := by ring
        _ = y * x ^ 2 := by rw [h, mul_one]
    exact (hcr _ _ _ _ (inv_mul_cancel₀ (ctf_nz hnbj))).symm
  have hrk2 : (let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra; finrank RatC (curveKC C)) = 2 := by
    refine finrank_ratCLift_sq hu2 hg fun s => ?_
    let ui : curveKC C := u⁻¹
    have hunz : u ≠ 0 := fun h0 => hg 0 (by rw [map_zero, ← hu2, h0, zero_pow (by norm_num)])
    have hui_val : ui.1 = C.toFrac (mC c⁻¹) * C.toFrac (zVar 4) * (C.toFrac (zVar 0))⁻¹ := by
      change (u.1)⁻¹ = _
      have hu_eq : u.1 = C.toFrac (mC c) * C.toFrac (zVar 0) * (C.toFrac (zVar 4))⁻¹ := by change C.toFrac (mC c * zVar 0) * _ = _; rw [tfc_mul]
      refine inv_eq_of_mul_eq_one_left ?_
      rw [hu_eq]
      have hring : ∀ x y z xi yi zi : C.AmbientFrac, (xi * z * yi) * (x * y * zi) = (xi * x) * (z * zi) * (yi * y) := fun _ _ _ _ _ _ => by ring
      rw [hring, toFracC_C_inv_mul C hc0, mul_inv_cancel₀ (ctf_nz hz4), inv_mul_cancel₀ (ctf_nz hz0), one_mul, mul_one]
    let evj : ST →ₐ[ℂ] ℂ[X] := aeval (if i = 1 then ![pX, pC c]
        else ![pC c, pX])
    have hhom_ui : ∀ (d : ℕ) (r : P4), r.IsHomogeneous d → C.toFrac r * (C.toFrac (zVar 0) ^ d)⁻¹ = (paev ui (evj (hom0 r))).1 := by
      intro d r hrh
      have hvar : ∀ k : Fin 5, C.toFrac (zVar k) * (C.toFrac (zVar 0))⁻¹ = (paev ui (evj (hom0 (zVar k)))).1 := by
        have hbi_eq : C.toFrac (zVar bi.castSucc) = C.toFrac (mC (c ^ 2)) * C.toFrac (zVar 0) := sub_eq_zero.mp (by
          rw [← tfc_mul, ← toFracC_sub]
          have hm : zVar bi.castSucc - mC (c ^ 2) * zVar 0 ∈ C.1 := by
            rw [hCh]; intro m
            have hh1 : (zVar bi.castSucc - mC (c ^ 2) * zVar 0).IsHomogeneous 1 := (hhom1 _ _ (c ^ 2))
            by_cases hm1 : m = 1
            · subst hm1; rw [(hc_self hh1)]
              refine hass.dvd_iff_dvd_left.mpr ⟨mX i + mC c, ?_⟩
              fin_cases i <;> (simp [bi, hom0, zVar]; ring)
            · rw [homComp_ne hh1 (Ne.symm hm1), map_zero]; exact dvd_zero h
          exact (toFracC_eq_zero_iff C _).mpr hm)
        have hbj_eq : C.toFrac (zVar bj.castSucc) * (C.toFrac (zVar 0))⁻¹ = ui.1 ^ 2 := by
          have hu2v : u.1 ^ 2 = g.1 := congr_arg (curveKC C).subtype hu2
          have h1 : ui.1 ^ 2 = g.1⁻¹ := by change (u.1)⁻¹ ^ 2 = _; rw [inv_pow, hu2v]
          rw [h1]
          rw [hge, mul_inv_rev, inv_inv, mul_comm]
        have hz3_eq : C.toFrac (zVar 3) * (C.toFrac (zVar 0))⁻¹ = (C.toFrac (zVar 1) * (C.toFrac (zVar 0))⁻¹) * (C.toFrac (zVar 2) * (C.toFrac (zVar 0))⁻¹) := by
          have hq1 : C.toFrac (zVar 0) * C.toFrac (zVar 3) = C.toFrac (zVar 1) * C.toFrac (zVar 2) := sub_eq_zero.mp (by
            rw [← tfc_mul, ← tfc_mul, ← toFracC_sub]
            exact (toFracC_eq_zero_iff C _).mpr
              (C.2.1.2.2.1 (subset_span (by simp) : Q1 ∈ IX)))
          field_simp [ctf_nz hz0]; linear_combination hq1
        have hz4_eq : C.toFrac (zVar 4) * (C.toFrac (zVar 0))⁻¹ = C.toFrac (mC c) * ui.1 := by
          rw [hui_val, ← mul_assoc, ← mul_assoc, ← tfc_mul, ← map_mul, mul_inv_cancel₀ hc0]; simp [IrredCurve.toFrac]
        have hbi' : C.toFrac (zVar bi.castSucc) * (C.toFrac (zVar 0))⁻¹ = (algebraMap ℂ (curveKC C) c).1 ^ 2 := by
          rw [hbi_eq, mul_inv_cancel_right₀ (ctf_nz hz0), map_pow, toFracC_pow, curveKC_algC_val]
        have h3' : C.toFrac (zVar 3) * (C.toFrac (zVar 0))⁻¹ = (algebraMap ℂ (curveKC C) c).1 ^ 2 * ui.1 ^ 2 := by
          fin_cases i
          · change C.toFrac (zVar 2) * (C.toFrac (zVar 0))⁻¹ = _ at hbi'
            change C.toFrac (zVar 1) * (C.toFrac (zVar 0))⁻¹ = _ at hbj_eq
            rw [hz3_eq, hbj_eq, hbi']; ring
          · change C.toFrac (zVar 1) * (C.toFrac (zVar 0))⁻¹ = _ at hbi'
            change C.toFrac (zVar 2) * (C.toFrac (zVar 0))⁻¹ = _ at hbj_eq
            rw [hz3_eq, hbi', hbj_eq]
        have h4' : C.toFrac (zVar 4) * (C.toFrac (zVar 0))⁻¹ = (algebraMap ℂ (curveKC C) c).1 * ui.1 := by
          rw [curveKC_algC_val]; exact hz4_eq
        have hevjX : ∀ t : Fin 2, (paev ui (evj (mX t))).1 = if t = i then (algebraMap ℂ (curveKC C) c).1 else ui.1 := fun t => by
          fin_cases i <;> fin_cases t <;> simp [evj]
        have hhomk : ∀ k : Fin 5, (paev ui (evj (hom0 (zVar k)))).1 = ![1, (paev ui (evj (mX 1))).1 ^ 2, (paev ui (evj (mX 0))).1 ^ 2, (paev ui (evj (mX 0))).1 ^ 2 * (paev ui (evj (mX 1))).1 ^ 2,
              (paev ui (evj (mX 0))).1 * (paev ui (evj (mX 1))).1] k := fun k => by
          fin_cases k <;> simp [zVar, hom0, map_mul, map_pow]
        intro k; rw [hhomk k, hevjX 0, hevjX 1]
        fin_cases i
        · change C.toFrac (zVar 2) * (C.toFrac (zVar 0))⁻¹ = _ at hbi'
          change C.toFrac (zVar 1) * (C.toFrac (zVar 0))⁻¹ = _ at hbj_eq
          fin_cases k
          · exact mul_inv_cancel₀ (ctf_nz hz0)
          · simpa using hbj_eq
          · simpa using hbi'
          · change _ = ((if (0 : Fin 2) = 0 then _ else _) ^ 2 * (if (1 : Fin 2) = 0 then _ else _) ^ 2)
            rw [if_pos rfl, if_neg one_ne_zero]; exact h3'
          · change _ = ((if (0 : Fin 2) = 0 then _ else _) * (if (1 : Fin 2) = 0 then _ else _))
            rw [if_pos rfl, if_neg one_ne_zero]; exact h4'
        · change C.toFrac (zVar 1) * (C.toFrac (zVar 0))⁻¹ = _ at hbi'
          change C.toFrac (zVar 2) * (C.toFrac (zVar 0))⁻¹ = _ at hbj_eq
          fin_cases k
          · exact mul_inv_cancel₀ (ctf_nz hz0)
          · simpa using hbi'
          · simpa using hbj_eq
          · change _ = ((if (0 : Fin 2) = 1 then _ else _) ^ 2 * (if (1 : Fin 2) = 1 then _ else _) ^ 2)
            rw [if_neg zero_ne_one, if_pos rfl]; exact (h3'.trans (mul_comm _ _))
          · change _ = ((if (0 : Fin 2) = 1 then _ else _) * (if (1 : Fin 2) = 1 then _ else _))
            rw [if_neg zero_ne_one, if_pos rfl]; exact (h4'.trans (mul_comm _ _))
      exact curve_toFrac_dehom_eq C
        ((curveKC C).subtype.comp ((paev ui).toRingHom.comp (evj.comp hom0).toRingHom))
        (fun a => by
          change (paev ui ((evj.comp hom0) (algebraMap ℂ P4 a))).1 = _
          rw [AlgHom.commutes, AlgHom.commutes, curveKC_algC_val])
        hvar d r hrh
    obtain ⟨d, f, q, hfh, hqh, hnq, hsq⟩ := s.2
    let pf := evj (hom0 f)
    let pq := evj (hom0 q)
    let M := max pf.natDegree pq.natDegree
    let rev : ℂ[X] → ℂ[X] := fun F => F.support.sum fun n => pmon (M - n) (F.coeff n)
    have hrev : ∀ F : ℂ[X], F.natDegree ≤ M → u ^ M * paev ui F = paev u (rev F) := fun F hFM => by
      conv_lhs => rw [F.as_sum_support]
      simp only [rev, map_sum, mul_sum, Polynomial.aeval_monomial]
      refine sum_congr rfl fun n hn => ?_
      have hle : n ≤ M := (le_natDegree_of_ne_zero
        (Polynomial.mem_support_iff.mp hn)).trans hFM
      rw [← mul_assoc, mul_comm (u ^ M), mul_assoc]; congr 1
      have hpow_sub : ∀ {F : Type} [Field F] {x : F}, x ≠ 0 → ∀ {a b : ℕ}, b ≤ a → x ^ a * (x⁻¹) ^ b = x ^ (a - b) := fun {_ _ x} hx {a b} hba => by
        rw [show x ^ a = x ^ (a - b) * x ^ b by rw [← pow_add, Nat.sub_add_cancel hba], mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
      exact hpow_sub hunz hle
    have hpq_nz : paev u (rev pq) ≠ 0 := fun h0 => by
      have hui_q : (paev ui pq).1 = 0 := congr_arg sVal
        ((mul_eq_zero.mp ((hrev pq (le_max_right _ _)).trans h0)).resolve_left
          (pow_ne_zero M hunz))
      exact mul_ne_zero (ctf_nz hnq)
        (inv_ne_zero (pow_ne_zero d (ctf_nz hz0)))
        ((hhom_ui d q hqh).trans hui_q)
    refine ⟨rev pf, rev pq, hpq_nz, sExt ?_⟩
    rw [← hrev pf (le_max_left _ _), ← hrev pq (le_max_right _ _)]
    change s.1 * ((u ^ M).1 * (paev ui pq).1) = (u ^ M).1 * (paev ui pf).1
    have hmul3 : ∀ {F : Type} [CommRing F] (a b c d e x y : F), x = c * e → y = d * e → a * c = d → a * (b * x) = b * y := fun _ _ _ _ _ _ _ hx hy hac => by rw [hx, hy, ← hac]; ring
    exact hmul3 s.1 (u ^ M).1 (C.toFrac q) (C.toFrac f) (C.toFrac (zVar 0) ^ d)⁻¹ _ _
      (hhom_ui d q hqh).symm (hhom_ui d f hfh).symm hsq
  exact hrk2
lemma intersect_F1_F2_lines :
    (X0.intersect cF1 curveC10 = 0 ∧ X0.intersect cF2 curveC10 = 1) ∧
    (X0.intersect cF1 curveC1inf = 0 ∧ X0.intersect cF2 curveC1inf = 1) ∧
    (X0.intersect cF1 curveC20 = 1 ∧ X0.intersect cF2 curveC20 = 0) ∧
    (X0.intersect cF1 curveC2inf = 1 ∧ X0.intersect cF2 curveC2inf = 0) := by
  classical
  have hhom1 : ∀ (x y : Fin 5) (r : ℂ), (zVar x - mC r * zVar y).IsHomogeneous 1 := fun x y r => (ihX ℂ x).sub
      (by simpa only [zVar, zero_add] using
        (ihC (Fin 5) r).mul (ihX ℂ y))
  have hF1 := fun C => intersect_basepointFree_aux C cF1 0 2 1 3 (fun _ => rfl)
    z0_div_z1_eq_z2_div_z3 (fun p => by
      obtain ⟨i, hi⟩ := exists_mem_chartU p; fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inr (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr (Or.inr hi))
  have hF2 := fun C => intersect_basepointFree_aux C cF2 0 1 2 3 (fun _ => rfl)
    z0_div_z2_eq_z1_div_z3 (fun p => by
      obtain ⟨i, hi⟩ := exists_mem_chartU p; fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi))
  have hline_deg1 : ∀ (C : X0.IrredCurve) (a b : Fin 4), a ≠ b → C.1 = lnId a.castSucc b.castSucc → ∃ (g : curveKC C) (hg : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ g), zVar b.castSucc ∉ C.1 ∧
        g.1 = C.toFrac (zVar a.castSucc) * (C.toFrac (zVar b.castSucc))⁻¹ ∧
        (let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra; finrank RatC (curveKC C)) = 1 := by
    intro C a b hab hC
    have hne : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_inj.mp h)
    have hna : zVar a.castSucc ∉ C.1 := by rw [hC]; simp [lnId, lineProj, zVar]
    have hnb : zVar b.castSucc ∉ C.1 := by rw [hC]; simp [lnId, lineProj, zVar, hne.symm]
    let g : curveKC C := ⟨C.toFrac (zVar a.castSucc) * (C.toFrac (zVar b.castSucc))⁻¹, 1, zVar a.castSucc, zVar b.castSucc, ihX _ _, ihX _ _, hnb, inv_mul_cancel_right₀ (ctf_nz hnb) _⟩
    have hg : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ g := fun c hc => by
      have hmem : zVar a.castSucc - mC c * zVar b.castSucc ∈ C.1 := mem_curve_of_toFrac_eq C (by
          have h1 : C.toFrac (mC c) = C.toFrac (zVar a.castSucc) * (C.toFrac (zVar b.castSucc))⁻¹ := (curveKC_algC_val C c).symm.trans (congr_arg sVal hc)
          rw [tfc_mul, h1, inv_mul_cancel_right₀ (ctf_nz hnb)])
      rw [hC] at hmem
      have := congr_arg (eval ![1, 0]) (show lineProj _ _ _ = 0 from hmem)
      simp [lineProj, zVar, hne.symm] at this
    refine ⟨g, hg, hnb, rfl, finrank_ratCLift_eq_one hg fun s => ?_⟩
    obtain ⟨d, f, q, hfh, hqh, hnq, hsq⟩ := s.2
    let dehom : ST →ₐ[ℂ] ℂ[X] := aeval ![pX, 1]
    have hev : ∀ (r : P4), r.IsHomogeneous d → C.toFrac r = (paev g (dehom (lineProj a.castSucc b.castSucc r))).1 * C.toFrac (zVar b.castSucc) ^ d := fun r hrh => by
      let cl : P4 →+* P4 := eval₂Hom mC
        (fun j => if j = a.castSucc then zVar a.castSucc
          else if j = b.castSucc then zVar b.castSucc else 0)
      have hdiff : r - cl r ∈ C.1 := by
        rw [hC]; change lineProj _ _ _ = 0; rw [map_sub, sub_eq_zero]
        have hc : (lineProj a.castSucc b.castSucc).toRingHom.comp cl = (lineProj a.castSucc b.castSucc).toRingHom := by
          apply ringHom_ext
          · intro c; simp [cl]
          · intro j; simp only [cl, RingHom.coe_comp, Function.comp_apply, eval₂Hom_X']
            by_cases hja : j = a.castSucc
            · subst hja; simp [lineProj, zVar]
            · by_cases hjb : j = b.castSucc
              · subst hjb; simp [lineProj, zVar, hne.symm]
              · simp [hja, hjb, lineProj]
        exact (DFunLike.congr_fun hc r).symm
      have hceq : C.toFrac r = C.toFrac (cl r) := sub_eq_zero.mp (by rw [← toFracC_sub]; exact (toFracC_eq_zero_iff C _).mpr hdiff)
      have hts : ∀ (s : Finset (Fin 5 →₀ ℕ)) (F : (Fin 5 →₀ ℕ) → P4), C.toFrac (∑ m ∈ s, F m) = ∑ m ∈ s, C.toFrac (F m) := fun _ _ => by
        simp only [IrredCurve.toFrac, map_sum]
      rw [show C.toFrac r = ∑ m ∈ r.support, C.toFrac (cl (monomial m (r.coeff m))) by
            rw [hceq]; conv_lhs => rw [r.as_sum]; rw [map_sum, hts],
          show (paev g (dehom (lineProj a.castSucc b.castSucc r))).1 * C.toFrac (zVar b.castSucc) ^ d = ∑ m ∈ r.support, (paev g (dehom (lineProj a.castSucc b.castSucc
              (monomial m (r.coeff m))))).1 * C.toFrac (zVar b.castSucc) ^ d by
            conv_lhs => rw [r.as_sum]
            rw [map_sum, map_sum, map_sum]; change (curveKC C).subtype (∑ m ∈ r.support, _) * _ = _; rw [map_sum, sum_mul]; rfl]
      refine sum_congr rfl fun m hm => ?_
      have hmd : ∑ j : Fin 5, m j = d := by
        simpa [weight_apply, sum_fintype] using
          hrh (mSup.mp hm)
      by_cases hsupp : ∀ j : Fin 5, j ≠ a.castSucc → j ≠ b.castSucc → m j = 0
      · have hd' : d = m a.castSucc + m b.castSucc := by
          rw [← hmd, ← add_sum_erase _ _ (mem_univ a.castSucc), ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ _⟩), sum_eq_zero fun j hj => hsupp j
              (mem_erase.mp (mem_erase.mp hj).2).1
              (mem_erase.mp hj).1, add_zero]
        have hsub_ab : m.support ⊆ ({a.castSucc, b.castSucc} : Finset (Fin 5)) := fun j hj => by
          simp only [mem_insert, mem_singleton]; by_contra hn; push Not at hn
          exact Finsupp.mem_support_iff.mp hj (hsupp j hn.1 hn.2)
        rw [show cl (monomial m (r.coeff m)) = _ from eval₂Hom_monomial _ _ _ _, lineProj_monomial, pSup m hsub_ab _ (fun _ _ => pow_zero _), pSup m hsub_ab _ (fun _ _ => pow_zero _), prod_pair hne, prod_pair hne]
        have hla : lineProj a.castSucc b.castSucc (mX a.castSucc) = mX 0 := by
          simp [lineProj]
        have hlb : lineProj a.castSucc b.castSucc (mX b.castSucc) = mX 1 := by
          simp [lineProj, hne.symm]
        rw [if_pos rfl, if_neg hne.symm, if_pos rfl, hla, hlb]
        simp only [map_mul, map_pow, dehom, aeval_X, cons_val_zero, cons_val_one, one_pow, mul_one, aeval_C, Polynomial.algebraMap_eq, Polynomial.aeval_C, Polynomial.aeval_X, Subfield.coe_mul, SubmonoidClass.coe_pow,
          curveKC_algC_val, tfc_mul, toFracC_pow]
        simp only [g, mul_pow, inv_pow, hd', pow_add]
        have hbnz_pow : C.toFrac (zVar b.castSucc) ^ m a.castSucc ≠ 0 := pow_ne_zero _ (ctf_nz hnb)
        calc C.toFrac (mC (r.coeff m)) * (C.toFrac (zVar a.castSucc) ^ m a.castSucc * C.toFrac (zVar b.castSucc) ^ m b.castSucc)
            = C.toFrac (mC (r.coeff m)) * C.toFrac (zVar a.castSucc) ^ m a.castSucc * ((C.toFrac (zVar b.castSucc) ^ m a.castSucc)⁻¹ * C.toFrac (zVar b.castSucc) ^ m a.castSucc) *
                C.toFrac (zVar b.castSucc) ^ m b.castSucc := by
              rw [inv_mul_cancel₀ hbnz_pow, mul_one]; ring
          _ = _ := by ring
      · push Not at hsupp; obtain ⟨j, hja, hjb, hmj⟩ := hsupp
        rw [show cl (monomial m (r.coeff m)) = _ from eval₂Hom_monomial _ _ _ _, lineProj_monomial, Finsupp.prod, Finsupp.prod, prod_eq_zero (Finsupp.mem_support_iff.mpr hmj)
            (by simp [hja, hjb, zero_pow hmj]),
          prod_eq_zero (Finsupp.mem_support_iff.mpr hmj)
            (by simp [lineProj, hja, hjb, zero_pow hmj])]
        simp [IrredCurve.toFrac]
    have hqnz : paev g (dehom (lineProj a.castSucc b.castSucc q)) ≠ 0 := fun h0 => ctf_nz hnq (by rw [hev q hqh, h0]; simp)
    refine ⟨dehom (lineProj a.castSucc b.castSucc f), dehom (lineProj a.castSucc b.castSucc q), hqnz, sExt ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero d (ctf_nz hnb))
    change s.1 * (paev g _).1 * _ = (paev g _).1 * _
    rw [mul_assoc, ← hev q hqh, hsq, hev f hfh]
  have hc10 : X0.intersect cF1 curveC10 = 0 ∧ X0.intersect cF2 curveC10 = 1 := by
    refine ⟨(hF1 curveC10).2.1 fun p => by
      obtain ⟨i, hi⟩ := exists_mem_chartU p.1
      fin_cases i
      · exact Or.inl hi
      · exact absurd (p.2 1 (zVar 1) (by simp [curveC10, lnId, lineProj, zVar])
          (ihX _ _)) hi
      · exact Or.inr hi
      · exact absurd (p.2 1 (zVar 3) (by simp [curveC10, lnId, lineProj, zVar])
          (ihX _ _)) hi, ?_⟩
    obtain ⟨g, hg, hnb, hge, hrk⟩ := hline_deg1 curveC10 0 2 (Fin.ne_of_val_ne (by omega)) rfl
    rw [(hF2 curveC10).2.2 g (fun _ => hge)
      (fun hn => absurd (by simp [curveC10, lnId, lineProj, zVar] : zVar 3 ∈ curveC10.1) hn)
      (Or.inl hnb) hg]; exact congr_arg Nat.cast hrk
  have hc1i : X0.intersect cF1 curveC1inf = 0 ∧ X0.intersect cF2 curveC1inf = 1 := by
    refine ⟨(hF1 curveC1inf).1 ⟨by simp [curveC1inf, lnId, lineProj, zVar], by simp [curveC1inf, lnId, lineProj, zVar]⟩, ?_⟩
    obtain ⟨g, hg, hnb, hge, hrk⟩ := hline_deg1 curveC1inf 1 3 (Fin.ne_of_val_ne (by omega)) rfl
    rw [(hF2 curveC1inf).2.2 g
      (fun hn => absurd (by simp [curveC1inf, lnId, lineProj, zVar] : zVar 2 ∈ curveC1inf.1) hn)
      (fun _ => hge) (Or.inr hnb) hg]; exact congr_arg Nat.cast hrk
  have hc20 : X0.intersect cF1 curveC20 = 1 ∧ X0.intersect cF2 curveC20 = 0 := by
    refine ⟨?_, (hF2 curveC20).2.1 fun p => by
      obtain ⟨i, hi⟩ := exists_mem_chartU p.1
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
      · exact absurd (p.2 1 (zVar 2) (by simp [curveC20, lnId, lineProj, zVar])
          (ihX _ _)) hi
      · exact absurd (p.2 1 (zVar 3) (by simp [curveC20, lnId, lineProj, zVar])
          (ihX _ _)) hi⟩
    obtain ⟨g, hg, hnb, hge, hrk⟩ := hline_deg1 curveC20 0 1 (Fin.ne_of_val_ne (by omega)) rfl
    rw [(hF1 curveC20).2.2 g (fun _ => hge)
      (fun hn => absurd (by simp [curveC20, lnId, lineProj, zVar] : zVar 3 ∈ curveC20.1) hn)
      (Or.inl hnb) hg]; exact congr_arg Nat.cast hrk
  have hc2i : X0.intersect cF1 curveC2inf = 1 ∧ X0.intersect cF2 curveC2inf = 0 := by
    refine ⟨?_, (hF2 curveC2inf).1 ⟨by simp [curveC2inf, lnId, lineProj, zVar], by simp [curveC2inf, lnId, lineProj, zVar]⟩⟩
    obtain ⟨g, hg, hnb, hge, hrk⟩ := hline_deg1 curveC2inf 2 3 (Fin.ne_of_val_ne (by omega)) rfl
    rw [(hF1 curveC2inf).2.2 g
      (fun hn => absurd (by simp [curveC2inf, lnId, lineProj, zVar] : zVar 1 ∈ curveC2inf.1) hn)
      (fun _ => hge) (Or.inr hnb) hg]; exact congr_arg Nat.cast hrk
  exact ⟨hc10, hc1i, hc20, hc2i⟩
theorem int_F12 :
    (X0.intersect cF1 curveC10 = 0 ∧ X0.intersect cF2 curveC10 = 1) ∧
    (X0.intersect cF1 curveC1inf = 0 ∧ X0.intersect cF2 curveC1inf = 1) ∧
    (X0.intersect cF1 curveC20 = 1 ∧ X0.intersect cF2 curveC20 = 0) ∧
    (X0.intersect cF1 curveC2inf = 1 ∧ X0.intersect cF2 curveC2inf = 0) ∧
    (∀ C : X0.IrredCurve, 0 ≤ X0.intersect cF1 C ∧ 0 ≤ X0.intersect cF2 C ∧ (X0.intersect cF1 C = 0 ∧ X0.intersect cF2 C = 1 ↔ C = curveC10 ∨ C = curveC1inf) ∧ (X0.intersect cF1 C = 1 ∧ X0.intersect cF2 C = 0 ↔
        C = curveC20 ∨ C = curveC2inf) ∧
      ¬ (X0.intersect cF1 C = 0 ∧ X0.intersect cF2 C = 0)) := by
  classical
  have hhom1 : ∀ (x y : Fin 5) (r : ℂ), (zVar x - mC r * zVar y).IsHomogeneous 1 := fun x y r => (ihX ℂ x).sub
      (by simpa only [zVar, zero_add] using
        (ihC (Fin 5) r).mul (ihX ℂ y))
  have hF1 := fun C => intersect_basepointFree_aux C cF1 0 2 1 3 (fun _ => rfl)
    z0_div_z1_eq_z2_div_z3 (fun p => by
      obtain ⟨i, hi⟩ := exists_mem_chartU p; fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inr (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr (Or.inr hi))
  have hF2 := fun C => intersect_basepointFree_aux C cF2 0 1 2 3 (fun _ => rfl)
    z0_div_z2_eq_z1_div_z3 (fun p => by
      obtain ⟨i, hi⟩ := exists_mem_chartU p; fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi))
  obtain ⟨hc10, hc1i, hc20, hc2i⟩ := intersect_F1_F2_lines
  have hprime_F : ∀ (C : X0.IrredCurve) (h : ST) (hh : Irreducible h), C.1 = pIrred h → (if ∃ c : ℂ, Associated h (mX 1 - mC c) then
        X0.intersect cF1 C = 0 else 1 ≤ X0.intersect cF1 C) ∧
      (if ∃ c : ℂ, Associated h (mX 0 - mC c) then
        X0.intersect cF2 C = 0 else 1 ≤ X0.intersect cF2 C) ∧
      (∀ c : ℂ, c ≠ 0 → Associated h (mX 1 - mC c) → X0.intersect cF2 C = 2) ∧
      (∀ c : ℂ, c ≠ 0 → Associated h (mX 0 - mC c) → X0.intersect cF1 C = 2) := by
    intro C h hh hCh
    have hz0 : zVar 0 ∉ C.1 := hCh ▸ z0_notMem_primeOfIrred hh
    have hlin_zero : ∀ (i : Fin 2) (bi : Fin 4) (c : ℂ), (if i = 1 then bi = 1 else bi = 2) → Associated h (mX i - mC c) → (if i = 1 then X0.intersect cF1 C = 0 else X0.intersect cF2 C = 0) := by
      intro i bi c hbi hass
      have hmem1 : zVar bi.castSucc - mC (c ^ 2) * zVar 0 ∈ C.1 := by
        rw [hCh]; intro k
        have hhom : (zVar bi.castSucc - mC (c ^ 2) * zVar 0).IsHomogeneous 1 := (hhom1 _ _ (c ^ 2))
        by_cases hk : k = 1
        · subst hk; rw [(hc_self hhom)]
          refine hass.dvd_iff_dvd_left.mpr ⟨mX i + mC c, ?_⟩
          fin_cases i <;> (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one] at hbi; subst hbi; simp [hom0, zVar]; ring)
        · rw [homComp_ne hhom (Ne.symm hk), map_zero]; exact dvd_zero h
      have hmem3 : zVar 3 - mC (c ^ 2) * zVar (if i = 1 then 2 else 1) ∈ C.1 := by
        rw [hCh]; intro k
        have hhom : (zVar 3 - mC (c ^ 2) * zVar (if i = 1 then 2 else 1)).IsHomogeneous 1 := (hhom1 _ _ (c ^ 2))
        by_cases hk : k = 1
        · subst hk; rw [(hc_self hhom)]
          refine hass.dvd_iff_dvd_left.mpr
            ⟨mX (1 - i) ^ 2 * (mX i + mC c), ?_⟩
          fin_cases i <;> (simp [hom0, zVar]; ring)
        · rw [homComp_ne hhom (Ne.symm hk), map_zero]; exact dvd_zero h
      have hvan4 : ∀ p : C.locus, vanishesAt (zVar 0) p.1.1 → vanishesAt (zVar (if i = 1 then 2 else 1)) p.1.1 → False := fun p hv0 hv2 => by
        have hr0 := hv0 p.1.1.rep p.1.1.rep_nonzero p.1.1.mk_rep
        have hr2 := hv2 p.1.1.rep p.1.1.rep_nonzero p.1.1.mk_rep
        have hr1 : p.1.1.rep bi.castSucc = 0 := by
          have := p.2 1 _ hmem1 ((hhom1 _ _ (c ^ 2))) p.1.1.rep p.1.1.rep_nonzero p.1.1.mk_rep
          simp only [zVar, map_sub, map_mul, eval_X, eval_C] at hr0 this
          rw [hr0, mul_zero, sub_zero] at this; exact this
        have hr3 : p.1.1.rep 3 = 0 := by
          have := p.2 1 _ hmem3 ((hhom1 _ _ (c ^ 2))) p.1.1.rep p.1.1.rep_nonzero p.1.1.mk_rep
          simp only [zVar, map_sub, map_mul, eval_X, eval_C] at hr2 this
          rw [hr2, mul_zero, sub_zero] at this; exact this
        have hr0' : p.1.1.rep 0 = 0 := (eval_X (0 : Fin 5)).symm.trans hr0
        have h10 : p.1.1.rep 1 = 0 := by
          fin_cases i
          · exact (eval_X (1 : Fin 5)).symm.trans hr2
          · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte] at hbi; subst hbi; exact hr1
        have h20 : p.1.1.rep 2 = 0 := by
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte] at hbi; subst hbi; exact hr1
          · exact (eval_X (2 : Fin 5)).symm.trans hr2
        obtain ⟨k, hk⟩ := exists_mem_chartU p.1
        have hrepk : eval p.1.1.rep (zVar k.castSucc) = 0 := by
          rw [zVar, eval_X]; fin_cases k; exacts [hr0', h10, h20, hr3]
        exact hk ((van_iff (ihX _ _) p.1.1).mpr hrepk)
      fin_cases i
      · exact (hF2 C).2.1 fun p => by_contra fun hn => hvan4 p (not_not.mp fun h0 => hn (Or.inl h0)) (not_not.mp fun h1 => hn (Or.inr h1))
      · exact (hF1 C).2.1 fun p => by_contra fun hn => hvan4 p (not_not.mp fun h0 => hn (Or.inl h0)) (not_not.mp fun h2 => hn (Or.inr h2))
    have hnonlin_pos : ∀ (i : Fin 2), (¬ ∃ c : ℂ, Associated h (mX i - mC c)) → ∃ (g : curveKC C) (hg : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ g),
          (if i = 1 then zVar 1 ∉ C.1 ∧ g.1 = C.toFrac (zVar 0) * (C.toFrac (zVar 1))⁻¹ ∧ (zVar 3 ∉ C.1 → g.1 = C.toFrac (zVar 2) * (C.toFrac (zVar 3))⁻¹)
            else zVar 2 ∉ C.1 ∧ g.1 = C.toFrac (zVar 0) * (C.toFrac (zVar 2))⁻¹ ∧ (zVar 3 ∉ C.1 → g.1 = C.toFrac (zVar 1) * (C.toFrac (zVar 3))⁻¹)) ∧
          (if i = 1 then X0.intersect cF1 C else X0.intersect cF2 C) = ((let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra; finrank RatC (curveKC C)) : ℤ) := by
      intro i hnot
      let bi : Fin 4 := if i = 1 then 1 else 2
      let ai : Fin 4 := if i = 1 then 2 else 1
      have hnb : zVar bi.castSucc ∉ C.1 := fun hm => by
        rw [hCh] at hm
        have hd : h ∣ mX i ^ 2 := by
          have : h ∣ hom0 (hCp 1 (mX bi.castSucc)) := hm 1
          rw [hc_self (ihX ℂ bi.castSucc)] at this
          fin_cases i <;> simpa [bi, zVar, hom0] using this
        have hirr : Irreducible (mX i : ST) := by
          fin_cases i; exacts [(irred_X_st 0), (irred_X_st 1)]
        exact hnot ⟨0, by simpa using hh.associated_of_dvd hirr (hh.prime.dvd_of_dvd_pow hd)⟩
      let g : curveKC C := ⟨C.toFrac (zVar 0) * (C.toFrac (zVar bi.castSucc))⁻¹, 1, zVar 0, zVar bi.castSucc, ihX _ _, ihX _ _, hnb, inv_mul_cancel_right₀ (ctf_nz hnb) _⟩
      have hg : ∀ c : ℂ, algebraMap ℂ (curveKC C) c ≠ g := fun c hc => by
        by_cases hc0 : c = 0
        · exact mul_ne_zero (ctf_nz hz0) (inv_ne_zero (ctf_nz hnb))
            (by simpa [g, hc0, IrredCurve.toFrac] using
              (congr_arg sVal hc).symm)
        · have hmem : zVar 0 - mC c * zVar bi.castSucc ∈ C.1 := mem_curve_of_toFrac_eq C (by
              have h1 : C.toFrac (mC c) = C.toFrac (zVar 0) * (C.toFrac (zVar bi.castSucc))⁻¹ := (curveKC_algC_val C c).symm.trans (congr_arg sVal hc)
              rw [tfc_mul, h1, inv_mul_cancel_right₀ (ctf_nz hnb)])
          rw [hCh] at hmem
          have hhom : (zVar 0 - mC c * zVar bi.castSucc).IsHomogeneous 1 := ((hhom1 _ _ c))
          have hd : h ∣ 1 - mC c * mX i ^ 2 := by
            have := hmem 1; rw [(hc_self hhom)] at this
            fin_cases i <;> simpa [bi, zVar, hom0] using this
          obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (pX ^ 2 - pC c⁻¹)
            (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
          have hr2 : r ^ 2 = c⁻¹ := sub_eq_zero.mp (by simpa using hr)
          have hfac : 1 - mC c * mX i ^ 2 = mC (-c) * (mX i - mC r) * (mX i + mC r) := by
            have hcr : c * r ^ 2 = 1 := by rw [hr2, mul_inv_cancel₀ hc0]
            calc 1 - mC c * mX i ^ 2
                = mC (c * r ^ 2) - mC c * mX i ^ 2 := by
                    rw [hcr, map_one]
              _ = _ := by simp only [map_mul, map_pow, map_neg]; ring
          rw [hfac, mul_assoc] at hd
          have hd2 := (hh.prime.dvd_or_dvd hd).resolve_left fun hdc => hh.not_isUnit (isUnit_of_dvd_unit hdc
              ((Ne.isUnit (neg_ne_zero.mpr hc0)).map mC))
          rcases hh.prime.dvd_or_dvd hd2 with h1 | h2
          · exact hnot ⟨r, hh.associated_of_dvd (irred_X_sub_C_st i r) h1⟩
          · exact hnot ⟨-r, hh.associated_of_dvd (irred_X_sub_C_st i (-r))
              (by simpa [sub_eq_add_neg] using h2)⟩
      have hz3 : zVar 3 ∉ C.1 → g.1 = C.toFrac (zVar ai.castSucc) * (C.toFrac (zVar 3))⁻¹ := by
        intro hn3
        have hq1 : C.toFrac (zVar 0) * C.toFrac (zVar 3) = C.toFrac (zVar 1) * C.toFrac (zVar 2) := sub_eq_zero.mp (by
          rw [← tfc_mul, ← tfc_mul, ← toFracC_sub]
          exact (toFracC_eq_zero_iff C _).mpr
            (C.2.1.2.2.1 (subset_span (by simp) : Q1 ∈ IX)))
        dsimp only [g]; field_simp [ctf_nz hnb, ctf_nz hn3]
        fin_cases i
        · change C.toFrac (zVar 0) * C.toFrac (zVar 3) = C.toFrac (zVar 2) * C.toFrac (zVar 1)
          linear_combination hq1
        · change C.toFrac (zVar 0) * C.toFrac (zVar 3) = C.toFrac (zVar 1) * C.toFrac (zVar 2)
          exact hq1
      refine ⟨g, hg, ?_, ?_⟩
      · fin_cases i
        · exact ⟨hnb, rfl, hz3⟩
        · exact ⟨hnb, rfl, hz3⟩
      · fin_cases i
        · change (if (0 : Fin 2) = 1 then _ else _) = _; rw [if_neg zero_ne_one]
          exact (hF2 C).2.2 g (fun _ => rfl) hz3 (Or.inl hnb) hg
        · change (if (1 : Fin 2) = 1 then _ else _) = _; rw [if_pos rfl]
          exact (hF1 C).2.2 g (fun _ => rfl) hz3 (Or.inl hnb) hg
    have hdeg2 : ∀ (i : Fin 2) (c : ℂ), c ≠ 0 → Associated h (mX i - mC c) → (if i = 1 then X0.intersect cF2 C = 2 else X0.intersect cF1 C = 2) := by
      intro i c hc0 hass
      let j : Fin 2 := 1 - i
      have hnotj : ¬ ∃ c' : ℂ, Associated h (mX j - mC c') := by
        rintro ⟨c', hass'⟩
        obtain ⟨u, hu⟩ := hass.symm.trans hass'
        have h1 := congr_arg (eval (fun k => if k = i then c else c' + 1)) hu
        have h2 := congr_arg (eval (fun k => if k = i then c else c' + 2)) hu
        fin_cases i <;> simp [j] at h1 h2
      obtain ⟨g, hg, hgspec, hint_eq⟩ := hnonlin_pos j hnotj
      have hrk2 := finrank_two_of_linear C h hh hCh i c hc0 hass g hg
        (by fin_cases i <;> exact hgspec.1) (by fin_cases i <;> exact hgspec.2.1)
      fin_cases i
      · exact hint_eq.trans (congr_arg Nat.cast hrk2)
      · exact hint_eq.trans (congr_arg Nat.cast hrk2)
    refine ⟨?_, ?_, fun c hc ha => hdeg2 1 c hc ha, fun c hc ha => hdeg2 0 c hc ha⟩
    · split_ifs with h1
      · obtain ⟨c, hc⟩ := h1; exact hlin_zero 1 1 c rfl hc
      · obtain ⟨g, hg, _, heq⟩ := hnonlin_pos 1 h1
        have := curveKC_finite C g hg
        let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra
        have hpos : 0 < finrank RatC (curveKC C) := Module.finrank_pos
        change 1 ≤ X0.intersect cF1 C; simp only [↓reduceIte] at heq; rw [heq]; omega
    · split_ifs with h0
      · obtain ⟨c, hc⟩ := h0; exact hlin_zero 0 2 c rfl hc
      · obtain ⟨g, hg, _, heq⟩ := hnonlin_pos 0 h0
        have := curveKC_finite C g hg
        let _ : Algebra RatC (curveKC C) := (ratCLift hg).toRingHom.toAlgebra
        have hpos : 0 < finrank RatC (curveKC C) := Module.finrank_pos
        change 1 ≤ X0.intersect cF2 C; simp only [zero_ne_one, ↓reduceIte] at heq
        rw [heq]; omega
  refine ⟨hc10, hc1i, hc20, hc2i, fun C => ?_⟩
  rcases (isIrredCurve_iff C.1).mp C.2 with h1 | h2 | ⟨h, hh, hCh⟩
  · have hCe : C = curveC1inf := sExt h1; subst hCe
    refine ⟨by omega, by omega, by simp [hc1i], ?_, by omega⟩
    simp only [hc1i, zero_ne_one, one_ne_zero, and_self, false_iff, not_or]
    exact ⟨fun h => (by simp [curveC1inf, lnId, lineProj, zVar] : zVar 3 ∉ curveC1inf.1)
        ((SetLike.ext_iff.mp (congr_arg sVal h) _).mpr (by simp [curveC20, lnId, lineProj, zVar])),
      fun h => (by simp [curveC1inf, lnId, lineProj, zVar] : zVar 1 ∉ curveC1inf.1)
        ((SetLike.ext_iff.mp (congr_arg sVal h) _).mpr (by simp [curveC2inf, lnId, lineProj, zVar]))⟩
  · have hCe : C = curveC2inf := sExt h2; subst hCe
    refine ⟨by omega, by omega, ?_, by simp [hc2i], by omega⟩
    simp only [hc2i, one_ne_zero, zero_ne_one, and_self, false_iff, not_or]
    exact ⟨fun h => (by simp [curveC2inf, lnId, lineProj, zVar] : zVar 3 ∉ curveC2inf.1)
        ((SetLike.ext_iff.mp (congr_arg sVal h) _).mpr (by simp [curveC10, lnId, lineProj, zVar])),
      fun h => (by simp [curveC2inf, lnId, lineProj, zVar] : zVar 2 ∉ curveC2inf.1)
        ((SetLike.ext_iff.mp (congr_arg sVal h) _).mpr (by simp [curveC1inf, lnId, lineProj, zVar]))⟩
  · obtain ⟨hp1, hp2, hd21, hd20⟩ := hprime_F C h hh hCh
    by_cases hl1 : ∃ c : ℂ, Associated h (mX 1 - mC c)
    · rw [if_pos hl1] at hp1
      obtain ⟨c, hc⟩ := hl1
      by_cases hc0 : c = 0
      · subst hc0; simp only [map_zero, sub_zero] at hc
        have hCe : C = curveC10 := sExt (hCh.trans
          (((primeOfIrred_eq_iff hh (irred_X_st 1)).mpr (Or.inl hc)).trans line02_eq_primeOfIrred.symm))
        subst hCe
        refine ⟨by omega, by omega, by simp [hc10], ?_, by omega⟩
        simp only [hc10, zero_ne_one, one_ne_zero, and_self, false_iff, not_or]
        exact ⟨fun he => (by simp [curveC10, lnId, lineProj, zVar] : zVar 2 ∉ curveC10.1)
            ((SetLike.ext_iff.mp (congr_arg sVal he) _).mpr (by simp [curveC20, lnId, lineProj, zVar])),
          fun he => (by simp [curveC10, lnId, lineProj, zVar] : zVar 0 ∉ curveC10.1)
            ((SetLike.ext_iff.mp (congr_arg sVal he) _).mpr (by simp [curveC2inf, lnId, lineProj, zVar]))⟩
      · have h2 := hd21 c hc0 hc
        have hne10 : C ≠ curveC10 := fun he => by rw [he, hc10.2] at h2; omega
        have hne1i : C ≠ curveC1inf := fun he => by rw [he, hc1i.2] at h2; omega
        have hne20 : C ≠ curveC20 := fun he => by rw [he, hc20.2] at h2; omega
        have hne2i : C ≠ curveC2inf := fun he => by rw [he, hc2i.2] at h2; omega
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩ <;> simp [hp1, h2, hne10, hne1i, hne20, hne2i]
    · rw [if_neg hl1] at hp1
      by_cases hl0 : ∃ c : ℂ, Associated h (mX 0 - mC c)
      · rw [if_pos hl0] at hp2
        obtain ⟨c, hc⟩ := hl0
        by_cases hc0 : c = 0
        · subst hc0; simp only [map_zero, sub_zero] at hc
          have hCe : C = curveC20 := sExt (hCh.trans
            (((primeOfIrred_eq_iff hh (irred_X_st 0)).mpr (Or.inl hc)).trans
              line01_eq_primeOfIrred.symm))
          subst hCe
          refine ⟨by omega, by omega, ?_, by simp [hc20], by omega⟩
          simp only [hc20, one_ne_zero, zero_ne_one, and_self, false_iff, not_or]
          exact ⟨fun he => (by simp [curveC20, lnId, lineProj, zVar] : zVar 1 ∉ curveC20.1)
              ((SetLike.ext_iff.mp (congr_arg sVal he) _).mpr (by simp [curveC10, lnId, lineProj, zVar])),
            fun he => (by simp [curveC20, lnId, lineProj, zVar] : zVar 0 ∉ curveC20.1)
              ((SetLike.ext_iff.mp (congr_arg sVal he) _).mpr (by simp [curveC1inf, lnId, lineProj, zVar]))⟩
        · have h1 := hd20 c hc0 hc
          have hne10 : C ≠ curveC10 := fun he => by rw [he, hc10.1] at h1; omega
          have hne1i : C ≠ curveC1inf := fun he => by rw [he, hc1i.1] at h1; omega
          have hne20 : C ≠ curveC20 := fun he => by rw [he, hc20.1] at h1; omega
          have hne2i : C ≠ curveC2inf := fun he => by rw [he, hc2i.1] at h1; omega
          refine ⟨by omega, by omega, ?_, ?_, by omega⟩ <;>
            simp [h1, hp2, hne10, hne1i, hne20, hne2i]
      · rw [if_neg hl0] at hp2
        have hne10 : C ≠ curveC10 := fun he => by rw [he, hc10.1] at hp1; omega
        have hne1i : C ≠ curveC1inf := fun he => by rw [he, hc1i.1] at hp1; omega
        have hne20 : C ≠ curveC20 := fun he => by rw [he, hc20.2] at hp2; omega
        have hne2i : C ≠ curveC2inf := fun he => by rw [he, hc2i.2] at hp2; omega
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · simp [show X0.intersect cF1 C ≠ 0 by omega, hne10, hne1i]
        · simp [show X0.intersect cF2 C ≠ 0 by omega, hne20, hne2i]

/-! ## Section 5: Picard rank 2, Mori cone, extremal rays, and reducible covered loci -/

theorem hasPicardRank2_X0 : X0.HasPicardRank 2 := by
  obtain ⟨hc10, _, hc20, _, _⟩ := int_F12
  let v : Fin 2 → X0.N1Div := ![Submodule.Quotient.mk (single cF1 (1 : ℝ)), Submodule.Quotient.mk (single cF2 (1 : ℝ))]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two] at hc
    have hc' : X0.divPairing (c 0 • single cF1 1 + c 1 • single cF2 1) = 0 := LinearMap.mem_ker.mp ((Submodule.Quotient.mk_eq_zero _).mp hc)
    simp only [map_add, map_smul, divPairing, lsum_single] at hc'
    have h0 := congr_fun hc' curveC20
    have h1 := congr_fun hc' curveC10
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, hc20.1, hc20.2, hc10.1, hc10.2, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    intro i; fin_cases i <;> assumption
  have hsp : Submodule.span ℝ (Set.range v) = ⊤ := eq_top_iff.mpr fun z _ => by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine Finsupp.induction w (by simp) fun D r w' _ _ ih => ?_
    rw [Submodule.Quotient.mk_add]; refine add_mem _ ?_ ih
    obtain ⟨a, b, hab⟩ := two_intersect_decomp D
    have heq : (Submodule.Quotient.mk (single D r) : X0.N1Div) = (r * (a : ℝ) / 2) • v 0 + (r * (b : ℝ) / 2) • v 1 := by
      simp only [v, Fin.isValue, cons_val_zero, cons_val_one, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      refine (Submodule.Quotient.eq _).mpr (LinearMap.mem_ker.mpr (funext fun C => ?_))
      simp only [map_sub, map_add, map_smul, divPairing, lsum_single, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hC : (X0.intersect D C : ℝ) = ((a : ℝ) / 2) * (X0.intersect cF1 C : ℝ) + ((b : ℝ) / 2) * (X0.intersect cF2 C : ℝ) := by
        have : (2 : ℝ) * (X0.intersect D C : ℝ) = (a : ℝ) * (X0.intersect cF1 C : ℝ) + (b : ℝ) * (X0.intersect cF2 C : ℝ) := by exact_mod_cast hab C
        linarith
      rw [hC]; ring
    rw [heq]
    exact add_mem _ (smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let b := Basis.mk hli hsp.ge
  exact ⟨hasIntersectionPairing_X0, Module.Finite.of_basis b, by rw [finrank_eq_card_basis b, Fintype.card_fin]⟩
def n1Eqv : X0.N1Curve ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.ofBijective
    (Submodule.liftQ (LinearMap.ker X0.curvePairing)
      { toFun := fun w => (X0.curvePairing w cF1, X0.curvePairing w cF2)
        map_add' := fun u v => by simp
        map_smul' := fun c u => by simp }
      fun w hw => by
        change (X0.curvePairing w cF1, X0.curvePairing w cF2) = (0, 0)
        rw [LinearMap.mem_ker.mp hw]; rfl)
    ⟨fun x y hxy => by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine (Submodule.Quotient.eq _).mpr (LinearMap.mem_ker.mpr (funext fun D => ?_))
      have h1 : X0.curvePairing (u - v) cF1 = 0 := by
        simpa [sub_eq_zero] using congr_arg Prod.fst hxy
      have h2 : X0.curvePairing (u - v) cF2 = 0 := by
        simpa [sub_eq_zero] using congr_arg Prod.snd hxy
      obtain ⟨a, b, hab⟩ := two_intersect_decomp D
      have hrel : X0.curvePairing (u - v) D = ((a : ℝ) / 2) * X0.curvePairing (u - v) cF1 + ((b : ℝ) / 2) * X0.curvePairing (u - v) cF2 := by
        simp only [curvePairing, lsum_apply, Finsupp.sum, Finset.sum_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun C _ => ?_
        have hC : (X0.intersect D C : ℝ) = ((a : ℝ) / 2) * (X0.intersect cF1 C : ℝ) + ((b : ℝ) / 2) * (X0.intersect cF2 C : ℝ) := by
          have : (2 : ℝ) * (X0.intersect D C : ℝ) = (a : ℝ) * (X0.intersect cF1 C : ℝ) + (b : ℝ) * (X0.intersect cF2 C : ℝ) := by exact_mod_cast hab C
          linarith
        rw [hC]; ring
      rw [hrel, h1, h2, mul_zero, mul_zero, add_zero]; rfl,
    fun ⟨x, y⟩ => by
      obtain ⟨hc10, _, hc20, _, _⟩ := int_F12
      refine ⟨x • X0.curveClass curveC20 + y • X0.curveClass curveC10, ?_⟩
      change (X0.curvePairing (x • single curveC20 1 + y • single curveC10 1) cF1, X0.curvePairing (x • single curveC20 1 + y • single curveC10 1) cF2) = (x, y)
      simp [map_add, curvePairing, lsum_single, hc10, hc20]⟩
lemma moriCone_image (z : X0.N1Curve) :
    z ∈ X0.moriCone ↔ 0 ≤ (n1Eqv z).1 ∧ 0 ≤ (n1Eqv z).2 := by
  obtain ⟨hc10, _, hc20, _, hall⟩ := int_F12
  constructor
  · rintro ⟨w, hw, rfl⟩
    change 0 ≤ X0.curvePairing w cF1 ∧ 0 ≤ X0.curvePairing w cF2
    simp only [curvePairing, lsum_apply, Finsupp.sum, Finset.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨sum_nonneg fun C _ => mul_nonneg (hw C) (Int.cast_nonneg_iff.mpr (hall C).1), sum_nonneg fun C _ => mul_nonneg (hw C) (Int.cast_nonneg_iff.mpr (hall C).2.1)⟩
  · rintro ⟨hx, hy⟩
    refine ⟨single curveC20 (n1Eqv z).1 + single curveC10 (n1Eqv z).2, fun C => add_nonneg (by simp [single_apply]; split_ifs <;> linarith)
        (by simp [single_apply]; split_ifs <;> linarith),
      n1Eqv.injective ?_⟩
    change (X0.curvePairing _ cF1, X0.curvePairing _ cF2) = n1Eqv z
    ext <;> simp [map_add, curvePairing, lsum_single, hc10, hc20]
theorem extremalRays_X0 :
    rayOf (X0.curveClass curveC10) ≠ rayOf (X0.curveClass curveC20) ∧
    {R : Set X0.N1Curve | IsExtremalRay X0.moriCone R} = {rayOf (X0.curveClass curveC10), rayOf (X0.curveClass curveC20)} := by
  obtain ⟨hc10, _, hc20, _, _⟩ := int_F12
  have he1 : n1Eqv (X0.curveClass curveC10) = (0, 1) := by
    change (X0.curvePairing _ cF1, X0.curvePairing _ cF2) = (0, 1)
    simp [curvePairing, lsum_single, hc10]
  have he2 : n1Eqv (X0.curveClass curveC20) = (1, 0) := by
    change (X0.curvePairing _ cF1, X0.curvePairing _ cF2) = (1, 0)
    simp [curvePairing, lsum_single, hc20]
  have hmem_r1 : ∀ z, z ∈ rayOf (X0.curveClass curveC10) ↔ (n1Eqv z).1 = 0 ∧ 0 ≤ (n1Eqv z).2 := fun z => by
    constructor
    · rintro ⟨t, ht, rfl⟩; simp [he1, ht]
    · rintro ⟨h1, h2⟩
      exact ⟨(n1Eqv z).2, h2, n1Eqv.injective (by ext <;> simp [he1, h1])⟩
  have hmem_r2 : ∀ z, z ∈ rayOf (X0.curveClass curveC20) ↔ 0 ≤ (n1Eqv z).1 ∧ (n1Eqv z).2 = 0 := fun z => by
    constructor
    · rintro ⟨t, ht, rfl⟩; simp [he2, ht]
    · rintro ⟨h1, h2⟩
      exact ⟨(n1Eqv z).1, h1, n1Eqv.injective (by ext <;> simp [he2, h2])⟩
  refine ⟨fun heq => by
    have : X0.curveClass curveC10 ∈ rayOf (X0.curveClass curveC20) := heq ▸ ⟨1, zero_le_one, by simp⟩
    have := (hmem_r2 _).mp this; simp [he1] at this, Set.ext fun R => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨v, hvK, hvnz, rfl⟩, hext⟩
    obtain ⟨hv1, hv2⟩ := (moriCone_image v).mp hvK
    by_cases h1 : (n1Eqv v).1 = 0
    · have h2pos : 0 < (n1Eqv v).2 := lt_of_le_of_ne hv2 fun h2 => hvnz
        (n1Eqv.injective (by ext <;> simp [h1, h2.symm]))
      left; ext z; rw [hmem_r1]; constructor
      · rintro ⟨t, ht, rfl⟩; simp [h1]; exact mul_nonneg ht hv2
      · rintro ⟨hz1, hz2⟩
        exact ⟨(n1Eqv z).2 / (n1Eqv v).2, div_nonneg hz2 hv2, n1Eqv.injective (by ext <;> simp [h1, hz1, div_mul_cancel₀ _ h2pos.ne'])⟩
    · by_cases h2 : (n1Eqv v).2 = 0
      · have h1pos : 0 < (n1Eqv v).1 := lt_of_le_of_ne hv1 (Ne.symm h1)
        right; ext z; rw [hmem_r2]; constructor
        · rintro ⟨t, ht, rfl⟩; simp [h2]; exact mul_nonneg ht hv1
        · rintro ⟨hz1, hz2⟩
          exact ⟨(n1Eqv z).1 / (n1Eqv v).1, div_nonneg hz1 hv1, n1Eqv.injective (by ext <;> simp [h2, hz2, div_mul_cancel₀ _ h1pos.ne'])⟩
      · exfalso
        let x := (n1Eqv v).1 • X0.curveClass curveC20
        let y := (n1Eqv v).2 • X0.curveClass curveC10
        have hxK : x ∈ X0.moriCone := (moriCone_image x).mpr (by simp [x, he2, hv1])
        have hyK : y ∈ X0.moriCone := (moriCone_image y).mpr (by simp [y, he1, hv2])
        have hsum : x + y = v := n1Eqv.injective (by ext <;> simp [x, y, he1, he2])
        obtain ⟨⟨t, _, htx⟩, _⟩ := hext x hxK y hyK (hsum ▸ ⟨1, zero_le_one, by simp⟩)
        have ht1 := congr_arg (fun w => (n1Eqv w).1) htx
        have ht2 := congr_arg (fun w => (n1Eqv w).2) htx
        simp only [x, map_smul, he2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero] at ht1 ht2
        rcases mul_eq_zero.mp ht2.symm with rfl | h20
        · simp at ht1; exact h1 ht1
        · exact h2 h20
  · rintro (rfl | rfl)
    · refine ⟨⟨X0.curveClass curveC10, (moriCone_image _).mpr (by simp [he1]), fun h0 => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h0] using (congr_arg Prod.snd he1).symm), rfl⟩, fun x hx y hy hxy => ?_⟩
      obtain ⟨hx1, hx2⟩ := (moriCone_image x).mp hx
      obtain ⟨hy1, hy2⟩ := (moriCone_image y).mp hy
      obtain ⟨hsum1, _⟩ := (hmem_r1 _).mp hxy
      simp only [map_add, Prod.fst_add] at hsum1
      exact ⟨(hmem_r1 x).mpr ⟨by linarith, hx2⟩, (hmem_r1 y).mpr ⟨by linarith, hy2⟩⟩
    · refine ⟨⟨X0.curveClass curveC20, (moriCone_image _).mpr (by simp [he2]), fun h0 => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h0] using (congr_arg Prod.fst he2).symm), rfl⟩, fun x hx y hy hxy => ?_⟩
      obtain ⟨hx1, hx2⟩ := (moriCone_image x).mp hx
      obtain ⟨hy1, hy2⟩ := (moriCone_image y).mp hy
      obtain ⟨_, hsum2⟩ := (hmem_r2 _).mp hxy
      simp only [map_add, Prod.snd_add] at hsum2
      exact ⟨(hmem_r2 x).mpr ⟨hx1, by linarith⟩, (hmem_r2 y).mpr ⟨hy1, by linarith⟩⟩
lemma isZariskiClosed_union {Z₁ Z₂ : Set X0.carrier}
    (h1 : X0.IsZariskiClosed Z₁) (h2 : X0.IsZariskiClosed Z₂) :
    X0.IsZariskiClosed (Z₁ ∪ Z₂) := by
  have ho := isZariskiOpen_inter (U := Z₁ᶜ) (V := Z₂ᶜ)
    (by simpa [ProjectiveVariety.IsZariskiOpen] using h1)
    (by simpa [ProjectiveVariety.IsZariskiOpen] using h2)
  obtain ⟨I, hIh, hI⟩ := ho
  exact ⟨I, hIh, by
    ext p; have := Set.ext_iff.mp hI p
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred] at this ⊢
    tauto⟩
lemma isReducible_coveredLocus (C₀ Cinf : X0.IrredCurve)
    (hchar : ∀ E : X0.EffectiveCurve, E.NumEquiv C₀ ↔ E.1 = single C₀ 1 ∨ E.1 = single Cinf 1)
    (p₀ pinf : X0.carrier) (hp₀ : p₀ ∈ C₀.locus ∧ p₀ ∉ Cinf.locus)
    (hpinf : pinf ∈ Cinf.locus ∧ pinf ∉ C₀.locus) :
    X0.IsReducibleSubvariety (X0.coveredLocus C₀) := by
  have heq : X0.coveredLocus C₀ = C₀.locus ∪ Cinf.locus := Set.ext fun p => by
    constructor
    · rintro ⟨E, hnum, C, hCE, hpC⟩
      rcases (hchar E).mp hnum with h0 | h1
      · rw [h0, Finsupp.mem_support_iff] at hCE
        exact Or.inl ((by_contra fun h => hCE (single_eq_of_ne (Ne.symm h))) ▸ hpC)
      · rw [h1, Finsupp.mem_support_iff] at hCE
        exact Or.inr ((by_contra fun h => hCE (single_eq_of_ne (Ne.symm h))) ▸ hpC)
    · rintro (h0 | h1)
      · exact ⟨⟨single C₀ 1, Finsupp.single_ne_zero.mpr one_ne_zero⟩, (hchar _).mpr (Or.inl rfl), C₀, by simp, h0⟩
      · exact ⟨⟨single Cinf 1, Finsupp.single_ne_zero.mpr one_ne_zero⟩, (hchar _).mpr (Or.inr rfl), Cinf, by simp, h1⟩
  have hcl0 : X0.IsZariskiClosed C₀.locus := ⟨C₀.1, C₀.2.1.1, rfl⟩
  have hcl1 : X0.IsZariskiClosed Cinf.locus := ⟨Cinf.1, Cinf.2.1.1, rfl⟩
  rw [heq]
  refine ⟨isZariskiClosed_union hcl0 hcl1, ⟨p₀, Or.inl hp₀.1⟩, fun ⟨_, _, hirr⟩ => ?_⟩
  rcases hirr C₀.locus Cinf.locus hcl0 hcl1 Set.Subset.rfl with hsub | hsub
  · exact hpinf.2 (hsub (Or.inr hpinf.1))
  · exact hp₀.2 (hsub (Or.inl hp₀.1))
lemma isReducible_Z1_and_Z2 :
    X0.IsReducibleSubvariety (X0.coveredLocus curveC10) ∧
    X0.IsReducibleSubvariety (X0.coveredLocus curveC20) := by
  obtain ⟨hc10, hc1i, hc20, hc2i, hall⟩ := int_F12
  let hmk (v : Fin 5 → ℂ) (hv : v ≠ 0)
      (h1 : v 0 * v 3 - v 1 * v 2 = 0) (h2 : v 4 ^ 2 - v 0 * v 3 = 0) : X0.carrier :=
    ⟨mkProjPt v hv, fun _ f hf hfh => vanishesAt_of_eval hfh hv <| span_induction (by rintro _ (rfl | rfl) <;> simpa [Q1, Q2, zVar])
        (by simp) (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ b => by simp [b]) hf⟩
  have hv0 : (![1, 0, 0, 0, 0] : Fin 5 → ℂ) ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 0)
  have hv1 : (![0, 1, 0, 0, 0] : Fin 5 → ℂ) ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 1)
  have hv2 : (![0, 0, 1, 0, 0] : Fin 5 → ℂ) ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 2)
  let p0 := hmk ![1, 0, 0, 0, 0] hv0 (by simp) (by simp)
  let p1 := hmk ![0, 1, 0, 0, 0] hv1 (by simp) (by simp)
  let p2 := hmk ![0, 0, 1, 0, 0] hv2 (by simp) (by simp)
  have hline_mem : ∀ (a b : Fin 5) (p : X0.carrier), (∀ j : Fin 5, j ≠ a → j ≠ b → p.1.rep j = 0) → p.1 ∈ projZeroLocus (lnId a b) := by
    intro a b p hrep d f hf hfh
    refine (van_iff hfh p.1).mpr ?_
    have heq : (eval ![p.1.rep a, p.1.rep b]).comp (lineProj a b).toRingHom = eval p.1.rep := by
      apply ringHom_ext
      · intro c; simp
      · intro j; simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lineProj, aeval_X, eval_X]
        split_ifs with hja hjb
        · subst hja; simp
        · subst hjb; simp
        · simp [hrep j hja hjb]
    rw [← DFunLike.congr_fun heq f]; change eval _ (lineProj a b f) = 0
    rw [show lineProj a b f = 0 from hf, map_zero]
  have hrep_zero : ∀ (v : Fin 5 → ℂ) (hv : v ≠ 0) (j : Fin 5), v j = 0 → (mkProjPt v hv).rep j = 0 := fun v hv j hvj => by
    have : mkProjPt v hv = Projectivization.mk ℂ (mkProjPt v hv).rep (mkProjPt v hv).rep_nonzero := (mk_rep _).symm
    obtain ⟨u, hu⟩ := (mk_eq_mk_iff ℂ _ _ _ _).mp this.symm
    have := congr_fun hu j; simp [hvj] at this; exact this.symm
  have hrep_nz : ∀ (v : Fin 5 → ℂ) (hv : v ≠ 0) (j : Fin 5), v j ≠ 0 → ¬ vanishesAt (zVar j) (mkProjPt v hv) := fun v hv j hvj hvan => hvj (by simpa [zVar] using hvan v hv rfl)
  have hnum_eq : ∀ (C₀ Cinf : X0.IrredCurve), X0.intersect cF1 Cinf = X0.intersect cF1 C₀ → X0.intersect cF2 Cinf = X0.intersect cF2 C₀ → ∀ D : X0.CartierDivisor, X0.intersect D Cinf = X0.intersect D C₀ := by
    intro C₀ Cinf h1 h2 D
    obtain ⟨a, b, hab⟩ := two_intersect_decomp D
    have e1 := hab Cinf; have e2 := hab C₀; rw [h1, h2] at e1; omega
  have hsingle : ∀ (C₀ Cinf : X0.IrredCurve) (D₀ D₁ : X0.CartierDivisor), X0.intersect D₀ C₀ = 0 → X0.intersect D₁ C₀ = 1 → (∀ C, 0 ≤ X0.intersect D₀ C ∧ 0 ≤ X0.intersect D₁ C) →
      (∀ C, ¬ (X0.intersect D₀ C = 0 ∧ X0.intersect D₁ C = 0)) →
      (∀ C, X0.intersect D₀ C = 0 ∧ X0.intersect D₁ C = 1 ↔ C = C₀ ∨ C = Cinf) →
      X0.intersect cF1 Cinf = X0.intersect cF1 C₀ →
      X0.intersect cF2 Cinf = X0.intersect cF2 C₀ →
      ∀ E : X0.EffectiveCurve, E.NumEquiv C₀ ↔ E.1 = single C₀ 1 ∨ E.1 = single Cinf 1 := by
    intro C₀ Cinf D₀ D₁ h00 h10 hnn hn00 hiff hf1 hf2 E
    constructor
    · intro hE
      have hs0 : ∑ C ∈ E.1.support, (E.1 C : ℤ) * X0.intersect D₀ C = 0 := (hE D₀).trans h00
      have hs1 : ∑ C ∈ E.1.support, (E.1 C : ℤ) * X0.intersect D₁ C = 1 := (hE D₁).trans h10
      have ha0 : ∀ C ∈ E.1.support, X0.intersect D₀ C = 0 := fun C hC => (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (Int.natCast_nonneg _) (hnn x).1).mp hs0 C hC)).resolve_left
          (Int.natCast_ne_zero.mpr (Finsupp.mem_support_iff.mp hC))
      have ha1 : ∀ C ∈ E.1.support, 1 ≤ (E.1 C : ℤ) * X0.intersect D₁ C := fun C hC => by
        have p1 : 1 ≤ (E.1 C : ℤ) := Int.ofNat_le.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hC))
        have p2 : 1 ≤ X0.intersect D₁ C := by
          have := (hnn C).2; have : X0.intersect D₁ C ≠ 0 := fun h => hn00 C ⟨ha0 C hC, h⟩; omega
        nlinarith
      obtain ⟨C, hCE⟩ := support_nonempty_iff.mpr E.2
      have hsing : E.1.support = {C} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hCE, fun C' hC' => by
        by_contra hne
        rw [← add_sum_erase _ _ hCE, ← add_sum_erase _ _ (mem_erase.mpr ⟨hne, hC'⟩)] at hs1
        have hr : 0 ≤ ∑ x ∈ (E.1.support.erase C).erase C', (E.1 x : ℤ) * X0.intersect D₁ x := sum_nonneg fun x _ => mul_nonneg (Int.natCast_nonneg _) (hnn x).2
        have := ha1 C hCE; have := ha1 C' hC'; omega⟩
      rw [hsing, Finset.sum_singleton] at hs1
      have p1 : 1 ≤ (E.1 C : ℤ) := Int.ofNat_le.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hCE))
      have p2 : 1 ≤ X0.intersect D₁ C := by
        have := (hnn C).2; have : X0.intersect D₁ C ≠ 0 := fun h => hn00 C ⟨ha0 C hCE, h⟩; omega
      have hEC : E.1 C = 1 := by exact_mod_cast (show (E.1 C : ℤ) = 1 by nlinarith)
      have hD1 : X0.intersect D₁ C = 1 := by rw [hEC] at hs1; simpa using hs1
      have hEe : E.1 = single C 1 := Finsupp.ext fun x => by
        by_cases hx : x = C
        · subst hx; simp [hEC]
        · rw [single_eq_of_ne hx]
          exact Finsupp.notMem_support_iff.mp (hsing ▸ notMem_singleton.mpr hx)
      rcases (hiff C).mp ⟨ha0 C hCE, hD1⟩ with rfl | rfl
      · exact Or.inl hEe
      · exact Or.inr hEe
    · rintro (h0 | h1) D
      · simp [h0]
      · simp [h1, hnum_eq C₀ Cinf hf1 hf2 D]
  refine ⟨isReducible_coveredLocus curveC10 curveC1inf
      (hsingle curveC10 curveC1inf cF1 cF2 hc10.1 hc10.2
        (fun C => ⟨(hall C).1, (hall C).2.1⟩) (fun C => (hall C).2.2.2.2)
        (fun C => (hall C).2.2.1) (hc1i.1.trans hc10.1.symm) (hc1i.2.trans hc10.2.symm))
      p0 p1
      ⟨hline_mem 0 2 p0 fun j h0 h2 => hrep_zero ![1, 0, 0, 0, 0] hv0 j (by fin_cases j <;> first | rfl | contradiction), fun hm => hrep_nz ![1, 0, 0, 0, 0] hv0 0 (by simp)
          (hm 1 (zVar 0) (by simp [curveC1inf, lnId, lineProj, zVar])
            (ihX _ _))⟩
      ⟨hline_mem 1 3 p1 fun j h1 h3 => hrep_zero ![0, 1, 0, 0, 0] hv1 j (by fin_cases j <;> first | rfl | contradiction), fun hm => hrep_nz ![0, 1, 0, 0, 0] hv1 1 (by simp)
          (hm 1 (zVar 1) (by simp [curveC10, lnId, lineProj, zVar])
            (ihX _ _))⟩,
    isReducible_coveredLocus curveC20 curveC2inf
      (hsingle curveC20 curveC2inf cF2 cF1 hc20.2 hc20.1
        (fun C => ⟨(hall C).2.1, (hall C).1⟩) (fun C h => (hall C).2.2.2.2 ⟨h.2, h.1⟩)
        (fun C => by rw [and_comm]; exact (hall C).2.2.2.1)
        (hc2i.1.trans hc20.1.symm) (hc2i.2.trans hc20.2.symm))
      p0 p2
      ⟨hline_mem 0 1 p0 fun j h0 h1 => hrep_zero ![1, 0, 0, 0, 0] hv0 j (by fin_cases j <;> first | rfl | contradiction), fun hm => hrep_nz ![1, 0, 0, 0, 0] hv0 0 (by simp)
          (hm 1 (zVar 0) (by simp [curveC2inf, lnId, lineProj, zVar])
            (ihX _ _))⟩
      ⟨hline_mem 2 3 p2 fun j h2 h3 => hrep_zero ![0, 0, 1, 0, 0] hv2 j (by fin_cases j <;> first | rfl | contradiction), fun hm => hrep_nz ![0, 0, 1, 0, 0] hv2 2 (by simp)
          (hm 1 (zVar 2) (by simp [curveC20, lnId, lineProj, zVar])
            (ihX _ _))⟩⟩
end
end MO292053Proof

/-- Affirmative resolution of MO 292053: the normal `ℚ`-factorial complex projective surface
`X_0 = V_+(z_0 z_3 - z_1 z_2, z_4^2 - z_0 z_3) ⊆ ℙ^4(ℂ)` (isomorphic to `(ℙ^1 × ℙ^1) / μ_2`) has
Picard rank `2` and exactly two extremal rays `R_1 = ℝ_{≥ 0}[C_{1,0}]` and
`R_2 = ℝ_{≥ 0}[C_{2,0}]` of `NE(X_0)`, whose covered loci `Z_1 = C_{1,0} ∪ C_{1,∞}` and
`Z_2 = C_{2,0} ∪ C_{2,∞}` are both reducible subvarieties of `X_0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_292053.main :=
  ⟨4, MO292053Proof.X0,
    OMA.S_mo_292053.rayOf (MO292053Proof.X0.curveClass MO292053Proof.curveC10),
    OMA.S_mo_292053.rayOf (MO292053Proof.X0.curveClass MO292053Proof.curveC20),
    MO292053Proof.curveC10, MO292053Proof.curveC20,
    MO292053Proof.isQFactorial_X0,
    MO292053Proof.hasPicardRank2_X0,
    MO292053Proof.extremalRays_X0.1,
    MO292053Proof.extremalRays_X0.2,
    rfl, rfl,
    MO292053Proof.isReducible_Z1_and_Z2.1,
    MO292053Proof.isReducible_Z1_and_Z2.2⟩
