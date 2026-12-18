import OMAReductions.R_mo_490214_R1
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-
Mixed-parity Faulhaber coprimality, mo-490214.R1.H3.
Bernoulli localization and monic-descent helpers are adapted from
the accepted H2 proof and its checked helper sources; see
https://github.com/lefttosolve2/open-math-agents/blob/7c1f457041fe61b6e2f2ca3770d7cd4a19184ee0/proofs/mo-490214.R1.H2.lean.
The residue certificates below are symbolic identities checked by Lean.
-/
/- Proof module: H3Lift16. -/
section
namespace H3.Lift16
open Polynomial
variable {W : Type*} [CommRing W] {K : Type*} [Field K] [CharP K 2]
private theorem digit (ρ : W →+* K) (hs : Function.Surjective ρ)
    (ker : ∀ z : W, ρ z=0 → (2:W) ∣ z) (p : W[X]) (q x : W)
    (hq : (2:W) ∣ q) (hx : q ∣ p.eval x) (hd : ρ (p.derivative.eval x)≠0) :
    ∃ y, ρ y=ρ x ∧ (2*q) ∣ p.eval y := by
  obtain ⟨q₀,hq₀⟩ := hq
  obtain ⟨e,he⟩ := hx
  let D := p.derivative.eval x
  have hu : ρ D≠0 := hd
  obtain ⟨v,hv⟩ := hs (-ρ e/ρ D)
  have hres : ρ (e+D*v)=0 := by rw [map_add,map_mul,hv]; field_simp; ring
  obtain ⟨f,hf⟩ := ker _ hres
  obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add p x (q*v)
  refine ⟨x+q*v,?_,f+c*q₀*v^2,?_⟩
  · have z2 : (2:K)=0 := CharP.cast_eq_zero K 2
    rw [map_add,map_mul,hq₀,map_mul,map_ofNat,z2,zero_mul,zero_mul,add_zero]
  · rw [←hc,he]
    change c*(q*v)^2+D*(q*v)+q*e=2*q*(f+c*q₀*v^2)
    calc
      _ = q*(e+D*v)+q*q*(c*v^2) := by ring
      _ = _ := by rw [hf,hq₀];ring
theorem simple (ρ : W →+* K) (hs : Function.Surjective ρ)
    (ker : ∀ z : W, ρ z=0 → (2:W) ∣ z) (p : W[X]) (a : K)
    (h0 : (p.map ρ).eval a=0) (hd0 : (p.map ρ).derivative.eval a≠0) :
    ∃ y, ρ y=a ∧ (16:W) ∣ p.eval y := by
  obtain ⟨x,hx⟩ := hs a
  have hd (u : W) (hu : ρ u=a) : ρ (p.derivative.eval u)≠0 := by
    rw [←eval_map_apply,←derivative_map,hu]
    exact hd0
  have hr : (2:W) ∣ p.eval x := by
    apply ker
    rw [←eval_map_apply,hx]
    exact h0
  obtain ⟨y1,hyd1,h4⟩ := digit ρ hs ker p 2 x (dvd_refl _) hr (hd x hx)
  have hy1 := hyd1.trans hx
  have h4' : (4:W) ∣ p.eval y1 := by simpa only [show (2:W)*2=4 by ring] using h4
  have dv4 : (2:W) ∣ 4 := ⟨2, by ring⟩
  obtain ⟨y2,hyd2,h8⟩ := digit ρ hs ker p 4 y1 dv4 h4' (hd y1 hy1)
  have hy2 := hyd2.trans hy1
  have h8' : (8:W) ∣ p.eval y2 := by simpa only [show (2:W)*4=8 by ring] using h8
  have dv8 : (2:W) ∣ 8 := ⟨4, by ring⟩
  obtain ⟨y3,hyd3,h16⟩ := digit ρ hs ker p 8 y2 dv8 h8' (hd y2 hy2)
  exact ⟨y3,hyd3.trans hy2,by simpa only [show (2:W)*8=16 by ring] using h16⟩
theorem common (ρ : W →+* K) (hs : Function.Surjective ρ)
    (ker : ∀ z : W, ρ z=0 → (2:W) ∣ z) (p f g : W[X]) (a : K)
    (hdvf : p ∣ f) (hdvg : p ∣ g)
    (h0 : (p.map ρ).eval a=0) (hd0 : (p.map ρ).derivative.eval a≠0) :
    ∃ y, ρ y=a ∧ (16:W) ∣ f.eval y ∧ (16:W) ∣ g.eval y := by
  obtain ⟨y,hy,hp⟩ := simple ρ hs ker p a h0 hd0
  obtain ⟨t,rt⟩ := hdvf
  obtain ⟨s,rs⟩ := hdvg
  refine ⟨y,hy,?_,?_⟩
  · rw [rt,eval_mul];exact dvd_mul_of_dvd_left hp _
  · rw [rs,eval_mul];exact dvd_mul_of_dvd_left hp _
end H3.Lift16
end

/- Proof module: Duplication. -/
section
noncomputable section
open Polynomial Finset
namespace H2Bernoulli
private def halfDiff (n : ℕ) : ℚ[X] :=
  C ((2 : ℚ)^n) *
    ((Polynomial.bernoulli n).comp (C (1/2) * X) +
      (Polynomial.bernoulli n).comp (C (1/2) * (1+X))) -
    C 2 * Polynomial.bernoulli n
private lemma halfDiff_eval_shift (n : ℕ) (x : ℚ) :
    (halfDiff n).eval (1+x) = (halfDiff n).eval x := by
  cases n with
  | zero => simp [halfDiff]
  | succ n =>
    simp only [halfDiff, eval_sub, eval_mul, eval_C, eval_add, eval_comp, eval_X, eval_one]
    rw [show (1/2:ℚ)*(1+(1+x)) = 1+(1/2)*x by ring,
      bernoulli_eval_one_add (n+1) ((1/2)*x), bernoulli_eval_one_add (n+1) x,
      Nat.add_sub_cancel]
    have hpow : (2:ℚ)^(n+1) * ((1/2:ℚ)*x)^n = 2*x^n := by
      rw [pow_succ, mul_pow, show (1/2:ℚ) = (2:ℚ)⁻¹ by norm_num, inv_pow]
      field_simp
    linear_combination ((n+1:ℕ):ℚ) * hpow
private lemma halfDiff_constant (n : ℕ) : halfDiff n = C ((halfDiff n).eval 0) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  intro x hx
  obtain ⟨k, rfl⟩ := hx
  simp only [Set.mem_ofPred_eq, eval_C]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_comm (k:ℚ) 1, halfDiff_eval_shift, ih]
private lemma halfDiff_derivative (n : ℕ) :
    (halfDiff (n+1)).derivative = (n+1:ℚ[X]) * halfDiff n := by
  simp only [halfDiff, derivative_sub, derivative_C_mul, derivative_add, derivative_comp,
    derivative_bernoulli_add_one, derivative_X, derivative_one, zero_add,
    mul_comp, one_comp, natCast_comp, add_comp, mul_one, pow_succ]
  have hc : C ((2:ℚ)^n * 2) * C (1/2) = C ((2:ℚ)^n) := by
    rw [← map_mul]
    congr 1
    ring
  linear_combination ((n+1:ℚ[X]) *
    ((Polynomial.bernoulli n).comp (C (1/2) * X) +
      (Polynomial.bernoulli n).comp (C (1/2) * (1+X)))) * hc
theorem bernoulli_duplication (n : ℕ) :
    C (2 : ℚ) * Polynomial.bernoulli n =
    C ((2 : ℚ)^n) *
      ((Polynomial.bernoulli n).comp (C (1/2) * X) +
        (Polynomial.bernoulli n).comp (C (1/2) * (1+X))) := by
  have h := halfDiff_derivative n
  rw [halfDiff_constant (n+1), derivative_C] at h
  have hn : (n+1 : ℚ[X]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rcases mul_eq_zero.mp h.symm with hn' | hz
  · exact False.elim (hn hn')
  · exact (sub_eq_zero.mp hz).symm
end H2Bernoulli
end
end

/- Proof module: Expansion. -/
section
noncomputable section
open Polynomial Finset
namespace H2Bernoulli
theorem bernoulli_scaled_half (n : ℕ) (p : ℚ[X]) :
    C ((2 : ℚ)^n) * (Polynomial.bernoulli n).comp (C (1/2) * p) =
      ∑ k ∈ range (n+1),
        C ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * p^(n-k) := by
  rw [Polynomial.bernoulli, Polynomial.sum_comp, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow]
  simp only [← mul_assoc, ← map_mul]
  suffices h : (2:ℚ)^n * _root_.bernoulli k * (n.choose k : ℚ) * (1/2)^(n-k) =
      (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) by rw [h]
  have kn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hpow : (2:ℚ)^n * (1/2)^(n-k) = 2^k := by
    nth_rw 1 [← Nat.sub_add_cancel kn]
    rw [pow_add, show (1/2:ℚ) = (2:ℚ)⁻¹ by norm_num, inv_pow]
    field_simp
  linear_combination (_root_.bernoulli k * (n.choose k : ℚ)) * hpow
theorem bernoulli_duplication_sum (n : ℕ) :
    C (2 : ℚ) * Polynomial.bernoulli n =
      (∑ k ∈ range (n+1),
        C ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * X^(n-k)) +
      ∑ k ∈ range (n+1),
        C ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * (1+X)^(n-k) := by
  rw [bernoulli_duplication, mul_add, bernoulli_scaled_half, bernoulli_scaled_half]
theorem bernoulli_duplication_aeval (n : ℕ) {A : Type*} [CommRing A] [Algebra ℚ A] (y : A) :
    algebraMap ℚ A 2 * aeval y (Polynomial.bernoulli n) =
      (∑ k ∈ range (n+1),
        algebraMap ℚ A ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * y^(n-k)) +
      ∑ k ∈ range (n+1),
        algebraMap ℚ A ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * (1+y)^(n-k) := by
  simpa only [map_mul, map_add, map_pow, map_sum, aeval_C, aeval_X, map_one]
    using congrArg (fun p : ℚ[X] => aeval y p) (bernoulli_duplication_sum n)
end H2Bernoulli
end
end

/- Proof module: Recurrence. -/
section
noncomputable section
open Polynomial Finset
namespace H2Bernoulli
theorem scaledBernoulli_recurrence (n : ℕ) :
    (1-(2:ℚ)^n) * (2*_root_.bernoulli n) =
      ∑ k ∈ range n, (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) := by
  have h := congrArg (Polynomial.eval 0) (bernoulli_duplication_sum n)
  simp only [eval_mul, eval_C, bernoulli_eval_zero, eval_add, eval_finsetSum, eval_pow, eval_X,
    eval_one, add_zero, one_pow, mul_one] at h
  rw [sum_range_succ _ n, sum_range_succ _ n] at h
  have hz : (∑ k ∈ range n,
      (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) * 0^(n-k)) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hk)), mul_zero]
  rw [hz] at h
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, zero_add] at h
  linear_combination h
end H2Bernoulli
end
end

/- Proof module: TwoLocal. -/
section
noncomputable section
open Finset
namespace H2Bernoulli
def twoPrime : Ideal ℤ := Ideal.span ({(2:ℤ)} : Set ℤ)
instance : twoPrime.IsPrime := by
  unfold twoPrime
  exact (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_two)
abbrev TwoLocal := Localization.AtPrime twoPrime
theorem twoPrime_compl (z : ℤ) : z ∈ twoPrime.primeCompl ↔ ¬ (2 : ℤ) ∣ z := by
  rw [Ideal.mem_primeCompl_iff, twoPrime, Ideal.mem_span_singleton]
private theorem rat_units (s : twoPrime.primeCompl) :
    IsUnit (Int.castRingHom ℚ s) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply (twoPrime_compl s).mp s.property
  change ((s : ℤ) : ℚ) = 0 at h
  have hz : (s : ℤ) = 0 := by exact_mod_cast h
  rw [hz]
  exact dvd_zero _
private theorem res_units (s : twoPrime.primeCompl) :
    IsUnit (Int.castRingHom (ZMod 2) s) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact (twoPrime_compl s).mp s.property ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
def twoToRat : TwoLocal →+* ℚ := IsLocalization.lift (M := twoPrime.primeCompl) rat_units
def twoResidue : TwoLocal →+* ZMod 2 := IsLocalization.lift (M := twoPrime.primeCompl) res_units
instance : Algebra TwoLocal ℚ := twoToRat.toAlgebra
instance twoScalarTower :
    @IsScalarTower ℤ TwoLocal ℚ
      (Algebra.toSMul (R := ℤ) (A := TwoLocal))
      (Algebra.toSMul (R := TwoLocal) (A := ℚ))
      (Algebra.toSMul (R := ℤ) (A := ℚ)) :=
  IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq rat_units x).symm
instance : IsFractionRing TwoLocal ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization twoPrime.primeCompl TwoLocal ℚ
theorem twoToRat_injective : Function.Injective twoToRat :=
  IsFractionRing.injective TwoLocal ℚ
instance : IsDiscreteValuationRing TwoLocal :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (P := twoPrime)
    (by exact Ideal.span_singleton_eq_bot.not.mpr (by norm_num : (2:ℤ) ≠ 0)) TwoLocal
@[simp] theorem twoToRat_intCast (z : ℤ) : twoToRat (z : TwoLocal) = (z : ℚ) :=
  map_intCast _ _
@[simp] theorem twoResidue_intCast (z : ℤ) : twoResidue (z : TwoLocal) = (z : ZMod 2) :=
  map_intCast _ _
@[simp] theorem twoToRat_two : twoToRat (2 : TwoLocal) = 2 := by
  rw [map_ofNat]
@[simp] theorem twoResidue_two : twoResidue (2 : TwoLocal) = 0 := by
  rw [map_ofNat]
  decide +kernel
theorem twoResidue_ker : RingHom.ker twoResidue = Ideal.span ({(2:TwoLocal)} : Set TwoLocal) := by
  ext z
  obtain ⟨⟨a,b⟩, rfl⟩ := IsLocalization.mk'_surjective twoPrime.primeCompl (S := TwoLocal) z
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hz
    have hn : (a : ZMod 2) = 0 := by
      simpa using (IsLocalization.lift_mk'_spec res_units a 0 b).mp hz
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
    refine ⟨IsLocalization.mk' TwoLocal c b, ?_⟩
    rw [hc]
    simpa using (IsLocalization.mul_mk'_eq_mk'_of_mul (S:=TwoLocal) 2 c b).symm
  · rintro ⟨c,hc⟩
    rw [hc, map_mul, twoResidue_two, zero_mul]
theorem twoResidue_surjective : Function.Surjective twoResidue :=
  ZMod.ringHom_surjective twoResidue
theorem twoLocal_unit_of_red_ne_zero {z : TwoLocal} (h : twoResidue z ≠ 0) : IsUnit z := by
  obtain ⟨⟨a,b⟩, rfl⟩ := IsLocalization.mk'_surjective twoPrime.primeCompl (S := TwoLocal) z
  apply (IsLocalization.AtPrime.isUnit_mk'_iff TwoLocal twoPrime a b).mpr
  apply (twoPrime_compl a).mpr
  intro ha
  apply h
  exact (IsLocalization.lift_mk'_spec res_units a 0 b).mpr (by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha)
end H2Bernoulli
end
end

/- Proof module: BernoulliLocal. -/
section
noncomputable section
open Finset
namespace H2Bernoulli
theorem bernoulli_scaled_integral (n : ℕ) :
    ∃ b : TwoLocal, twoToRat b = 2 * _root_.bernoulli n := by
  induction n using Nat.strong_induction_on with
  | h n hi =>
    by_cases hn : n = 0
    · subst n
      exact ⟨2, by simp⟩
    have hterm : ∀ k ∈ range n, (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) ∈
        twoToRat.range := by
      intro k hk
      cases k with
      | zero => exact ⟨1, by simp⟩
      | succ k =>
        obtain ⟨b,hb⟩ := hi (k+1) (mem_range.mp hk)
        refine ⟨(2:TwoLocal)^k * b * ((n.choose (k+1) : ℕ) : TwoLocal), ?_⟩
        rw [map_mul, map_mul, map_pow, map_ofNat, map_natCast, hb, pow_succ]
        ring
    obtain ⟨t,ht⟩ := twoToRat.range.sum_mem hterm
    have hu : IsUnit (1 - (2 : TwoLocal)^n) := by
      apply twoLocal_unit_of_red_ne_zero
      simp [twoResidue_two, zero_pow hn]
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
    have hvr : (1-(2:ℚ)^n) * twoToRat v = 1 := by
      simpa only [map_mul, map_sub, map_one, map_pow, map_ofNat] using congrArg twoToRat hv
    refine ⟨v*t, ?_⟩
    rw [map_mul,ht,← scaledBernoulli_recurrence n, ← mul_assoc,
      mul_comm (twoToRat v) (1-(2:ℚ)^n), hvr, one_mul]
def bernoulliScaledLocal (n : ℕ) : TwoLocal := (bernoulli_scaled_integral n).choose
@[simp] theorem twoToRat_bernoulliScaledLocal (n : ℕ) :
    twoToRat (bernoulliScaledLocal n) = 2 * _root_.bernoulli n :=
  (bernoulli_scaled_integral n).choose_spec
@[simp] theorem bernoulliScaledLocal_zero : bernoulliScaledLocal 0 = 2 := by
  apply twoToRat_injective
  simp
@[simp] theorem bernoulliScaledLocal_one : bernoulliScaledLocal 1 = -1 := by
  apply twoToRat_injective
  norm_num [_root_.bernoulli_one]
def bernoulliWeightedLocal : ℕ → TwoLocal
  | 0 => 1
  | k+1 => 2^k * bernoulliScaledLocal (k+1)
@[simp] theorem twoToRat_bernoulliWeightedLocal (k : ℕ) :
    twoToRat (bernoulliWeightedLocal k) = (2:ℚ)^k * _root_.bernoulli k := by
  cases k with
  | zero => simp [bernoulliWeightedLocal]
  | succ k =>
    simp only [bernoulliWeightedLocal, map_mul, map_pow, map_ofNat, twoToRat_bernoulliScaledLocal,
      pow_succ]
    ring
@[simp] theorem twoResidue_bernoulliWeightedLocal_zero :
    twoResidue (bernoulliWeightedLocal 0) = 1 := by simp [bernoulliWeightedLocal]
@[simp] theorem twoResidue_bernoulliWeightedLocal_one :
    twoResidue (bernoulliWeightedLocal 1) = 1 := by
  simp [bernoulliWeightedLocal]
theorem twoResidue_bernoulliWeightedLocal_ge_two {k : ℕ} (hk : 2 ≤ k) :
    twoResidue (bernoulliWeightedLocal k) = 0 := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2, by omega⟩
  change twoResidue ((2:TwoLocal)^(l+1)*bernoulliScaledLocal (l+2)) = 0
  rw [map_mul,map_pow,twoResidue_two,zero_pow (by omega),zero_mul]
theorem bernoulliScaledLocal_recurrence (n : ℕ) :
    (1 - (2 : TwoLocal)^n) * bernoulliScaledLocal n =
      ∑ k ∈ range n, bernoulliWeightedLocal k * (n.choose k : TwoLocal) := by
  apply twoToRat_injective
  simp only [map_mul,map_sub,map_one,map_pow,map_ofNat,twoToRat_bernoulliScaledLocal,map_sum,
    twoToRat_bernoulliWeightedLocal,map_natCast]
  exact scaledBernoulli_recurrence n
theorem twoResidue_bernoulliScaledLocal (n : ℕ) (hn : 2 ≤ n) :
    twoResidue (bernoulliScaledLocal n) = 1 - (n : ZMod 2) := by
  have h := congrArg twoResidue (bernoulliScaledLocal_recurrence n)
  simp only [map_mul,map_sub,map_one,map_pow,twoResidue_two,map_sum,map_natCast,
    zero_pow (by omega : n ≠ 0),sub_zero,one_mul] at h
  rw [h, show range n = range (2+(n-2)) by congr 1; omega, sum_range_add]
  have hz : (∑ k ∈ range (n-2),
      twoResidue (bernoulliWeightedLocal (2+k)) * (n.choose (2+k) : ZMod 2)) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rw [twoResidue_bernoulliWeightedLocal_ge_two (by omega), zero_mul]
  rw [hz,add_zero]
  simp [sum_range_succ, ZModModule.sub_eq_add, add_comm]
end H2Bernoulli
end
end

/- Proof module: PolynomialLocal. -/
section
noncomputable section
open Finset Polynomial
namespace H2Bernoulli
def bernoulliNumeratorLocal (n : ℕ) : TwoLocal[X] :=
  ∑ k ∈ range (n+1),
    C (bernoulliWeightedLocal k * (n.choose k : TwoLocal)) * (X^(n-k)+(1+X)^(n-k))
@[simp] theorem map_twoToRat_bernoulliNumeratorLocal (n : ℕ) :
    (bernoulliNumeratorLocal n).map twoToRat = C 2 * Polynomial.bernoulli n := by
  simp only [bernoulliNumeratorLocal, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    map_mul twoToRat, twoToRat_bernoulliWeightedLocal, map_natCast twoToRat, mul_add,
    sum_add_distrib]
  exact (bernoulli_duplication_sum n).symm
theorem coeff_bernoulliNumeratorLocal (n i : ℕ) :
    (bernoulliNumeratorLocal n).coeff i =
      if i ≤ n then bernoulliScaledLocal (n-i) * (n.choose i : TwoLocal) else 0 := by
  apply twoToRat_injective
  rw [← Polynomial.coeff_map, map_twoToRat_bernoulliNumeratorLocal, Polynomial.coeff_C_mul,
    Polynomial.coeff_bernoulli]
  split_ifs <;> simp [mul_assoc]
theorem map_twoResidue_bernoulliNumeratorLocal (n : ℕ) (hn : 1 ≤ n) :
    (bernoulliNumeratorLocal n).map twoResidue =
      X^n+(1+X)^n + (n : (ZMod 2)[X]) * (X^(n-1)+(1+X)^(n-1)) := by
  simp only [bernoulliNumeratorLocal, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    map_mul twoResidue, map_natCast twoResidue]
  rw [show range (n+1) = range (2+(n-1)) by congr 1; omega, sum_range_add]
  have hx : (∑ k ∈ range (n-1),
      C (twoResidue (bernoulliWeightedLocal (2+k)) * (n.choose (2+k) : ZMod 2)) *
        (X^(n-(2+k))+(1+X)^(n-(2+k)))) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rw [twoResidue_bernoulliWeightedLocal_ge_two (by omega), zero_mul, map_zero, zero_mul]
  rw [hx,add_zero]
  simp [sum_range_succ, Nat.choose_one_right]
theorem map_twoResidue_bernoulliNumeratorLocal_odd (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    (bernoulliNumeratorLocal n).map twoResidue =
      X*(X+1)*((X+1)^(n-2)+X^(n-2)) := by
  have hOdd : (n : (ZMod 2)[X]) = 1 := by
    rw [← map_natCast C, ho.natCast_zmod_two, map_one]
  rw [map_twoResidue_bernoulliNumeratorLocal n (by omega),hOdd,one_mul]
  have hbig (p : (ZMod 2)[X]) : p^n=p^(n-2)*p^2 := by
    nth_rw 1 [show n = (n-2)+2 by omega]
    exact pow_add _ _ _
  have hsmall (p : (ZMod 2)[X]) : p^(n-1)=p^(n-2)*p := by
    nth_rw 1 [show n-1 = (n-2)+1 by omega]
    rw [pow_succ]
  rw [hbig X, hbig (1+X), hsmall X, hsmall (1+X)]
  have htwo : (1+X : (ZMod 2)[X]) + 1 = X := by
    rw [add_comm 1 X, add_assoc, ← two_mul (1 : (ZMod 2)[X]), ← map_ofNat C]
    have h : (2 : ZMod 2) = 0 := by decide +kernel
    simp [h]
  calc
    _ = X*(X+1)*X^(n-2) + (1+X)*((1+X)+1)*(1+X)^(n-2) := by ring
    _ = _ := by rw [htwo]; ring
end H2Bernoulli
end
end

/- Proof module: H3Dup. -/
section
namespace H3.Dup
noncomputable section
open Polynomial Finset H2Bernoulli
variable {C : Type*} [CommRing C]
def centered (ρ : TwoLocal →+* C) (n : ℕ) (x : C) : C :=
  (bernoulliNumeratorLocal n).eval₂ ρ x - (bernoulliNumeratorLocal n).eval₂ ρ 0
private def S (n : ℕ) (x : C) : C :=
  x^n+(1+x)^n-((0:C)^n+1)
private def term (ρ : TwoLocal →+* C) (n : ℕ) (x : C) (j : ℕ) : C :=
  ρ (bernoulliWeightedLocal j)*(n.choose j:C)*S (n-j) x
private theorem expansion (ρ : TwoLocal →+* C) (n : ℕ) (x : C) :
    centered ρ n x = ∑ j ∈ range (n+1), term ρ n x j := by
  unfold centered bernoulliNumeratorLocal
  simp only [eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_add,eval₂_X,eval₂_one,eval₂_pow,
    map_mul,map_natCast,add_zero,one_pow]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold term S
  simp only [eval₂_natCast]
  ring
private theorem weightOne (ρ : TwoLocal →+* C) : ρ (bernoulliWeightedLocal 1) = -1 := by
  simp [bernoulliWeightedLocal]
private theorem weightTwo (ρ : TwoLocal →+* C) (eight : (8:C)=0) :
    ρ (bernoulliWeightedLocal 2) = 6 := by
  have hh : (3:TwoLocal)*bernoulliWeightedLocal 2=2 := by
    apply twoToRat_injective
    simp only [map_mul,map_ofNat,twoToRat_bernoulliWeightedLocal]
    norm_num [_root_.bernoulli_two]
  have h3 := congrArg ρ hh
  simp only [map_mul,map_ofNat] at h3
  have h9 : (9:C)=1 := by linear_combination eight
  calc
    _ = 9*ρ (bernoulliWeightedLocal 2) := by rw [h9,one_mul]
    _ = 3*(3*ρ (bernoulliWeightedLocal 2)) := by ring
    _ = 6 := by rw [h3]; ring
private theorem weightThree (ρ : TwoLocal →+* C) :
    ρ (bernoulliWeightedLocal 3) = 0 := by
  have hh : bernoulliWeightedLocal 3=0 := by
    apply twoToRat_injective
    simp only [map_zero,twoToRat_bernoulliWeightedLocal,bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1<3),mul_zero]
  rw [hh,map_zero]
private theorem weightTail (ρ : TwoLocal →+* C) (eight : (8:C)=0) (j : ℕ) (hj : 4≤j) :
    ρ (bernoulliWeightedLocal j) = 0 := by
  obtain ⟨v,rfl⟩ : ∃ v, j=(3+v)+1 := ⟨j-4,by omega⟩
  change ρ ((2:TwoLocal)^(3+v)*bernoulliScaledLocal _) = 0
  rw [map_mul,map_pow,map_ofNat,pow_add]
  have h : (2:C)^3=0 := by calc
    (2:C)^3=8 := by ring
    _=0 := eight
  rw [h,zero_mul,zero_mul]
private theorem firstThree (ρ : TwoLocal →+* C) (eight : (8:C)=0)
    (n : ℕ) (hn : 3≤n) (x : C) :
    centered ρ n x = S n x-(n:C)*S (n-1) x+6*(n.choose 2:C)*S (n-2) x := by
  rw [expansion,show range (n+1)=range (4+(n+1-4)) by congr 1;omega,sum_range_add]
  have ht : (∑ i ∈ range (n+1-4),term ρ n x (4+i))=0 := by
    apply sum_eq_zero
    intro i _
    unfold term
    rw [weightTail ρ eight _ (by omega), zero_mul,zero_mul]
  rw [ht,add_zero]
  simp only [sum_range_succ,sum_range_zero,zero_add,term,Nat.choose_zero_right,Nat.cast_one,
    Nat.choose_one_right, weightOne,weightTwo ρ eight,weightThree,Nat.sub_zero,zero_mul,add_zero]
  simp [bernoulliWeightedLocal]
  ring
theorem modEight (ρ : TwoLocal →+* C) (eight : (8:C)=0) (n : ℕ) (hn : 3≤n) (x : C) :
    centered ρ n x =
      (x^n+(x+1)^n-1)-(n:C)*(x^(n-1)+(x+1)^(n-1)-1)+
      3*(n:C)*((n:C)-1)*(x^(n-2)+(x+1)^(n-2)-1) := by
  have hn0 : n≠0 := by omega
  have hn1 : n-1≠0 := by omega
  have hn2 : n-2≠0 := by omega
  have hbin : (n:C)*((n:C)-1)=(n.choose 2:C)*2 := by
    obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    have h := Nat.add_one_mul_choose_eq m 1
    simp only [Nat.choose_one_right] at h
    have hc := congrArg (fun z : ℕ => (z:C)) h
    push_cast at hc ⊢
    convert hc using 1; ring
  rw [firstThree ρ eight n hn x]
  simp only [S,zero_pow hn0,zero_pow hn1,zero_pow hn2,zero_add,add_comm (1:C) x]
  linear_combination -3*(x^(n-2)+(x+1)^(n-2)-1)*hbin
end
end H3.Dup
end

/- Proof module: H3Residue. -/
section
namespace H3.Residue
open H2Bernoulli
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 1500000 in
private theorem sqInject {x y : K} (h : x^2=y^2) : x=y := by
  have h0 : (x-y)^2=0 := calc
    _ = x^2-y^2 := by grind only
    _ = 0 := sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp h0)
set_option maxHeartbeats 1500000 in
theorem evenBinomial (ι : TwoLocal →+* K) (d : ℕ) (hd : 3≤2*d) (a : K)
    (hzero : H3.Dup.centered ι (2*d) a=0) : a^d+(1+a)^d=1 := by
  have e2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have e8 : (8:K)=0 := by linear_combination 4*e2
  have ne : ((2*d:ℕ):K)=0 := by push_cast;rw [e2,zero_mul]
  rw [H3.Dup.modEight ι e8 _ hd] at hzero
  rw [ne] at hzero
  simp only [zero_mul,sub_zero,mul_zero,add_zero] at hzero
  have hsum : a^(2*d)+(1+a)^(2*d)=1 := by
    simpa only [add_comm (1:K) a] using sub_eq_zero.mp hzero
  apply sqInject
  calc
    _ = (a^d)^2+((1+a)^d)^2 := by grind only
    _ = a^(2*d)+(1+a)^(2*d) := by simp only [←pow_mul,Nat.mul_comm d 2]
    _ = 1^2 := by rw [hsum,one_pow]
set_option maxHeartbeats 1500000 in
theorem normalize [IsAlgClosed K] (ι : TwoLocal →+* K) (a : K) (ha : a≠0) (ha1 : a≠1)
    (L d : ℕ) (hd : 3≤2*d) (hodd : a^L=(1+a)^L)
    (hz : H3.Dup.centered ι (2*d) a=0) :
    ∃ t : K, t≠0 ∧ t≠1 ∧ t^2*(1+a)=a ∧ a*(1+t)^2=t^2 ∧
      (t^2)^L=1 ∧ 1+t^d=(1+t)^d := by
  have hb : 1+a≠0 := by
    intro h;apply ha1
    calc
      a=(1+a)+1 := by grind only
      _=1 := by rw [h,zero_add]
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (a/(1+a)) (n:=2) (by decide)
  have ht' : t^2*(1+a)=a := (eq_div_iff hb).mp ht
  have ht0 : t≠0 := by intro h;rw [h,zero_pow (by decide),zero_mul] at ht';exact ha ht'.symm
  have ht1 : t≠1 := by
    intro h;rw [h,one_pow,one_mul] at ht'
    grind only
  have htA : a*(1+t)^2=t^2 := by grind only
  have htB : (1+a)*(1+t)^2=1 := by grind only
  refine ⟨t,ht0,ht1,ht',htA,?_,?_⟩
  · have H := congrArg (fun z : K => z^L) ht'
    change (t^2*(1+a))^L=a^L at H
    rw [mul_pow,hodd] at H
    apply mul_right_cancel₀ (pow_ne_zero L hb)
    simpa using H
  · have H := evenBinomial ι d hd a hz
    apply sqInject
    calc
      _ = 1+(t^2)^d := by rw [pow_right_comm t 2 d]; grind only
      _ = ((1+a)*(1+t)^2)^d+(a*(1+t)^2)^d := by rw [htA,htB,one_pow]
      _ = (a^d+(1+a)^d)*((1+t)^2)^d := by rw [mul_pow,mul_pow]; ring
      _ = _ := by rw [H,one_mul,pow_right_comm]
end H3.Residue
end

/- Proof module: H3Simple. -/
section
namespace H3.Simple
open Polynomial
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 1200000 in
theorem geometric (p : K[X]) (a : K) (k : ℕ)
    (hp : p ∣ (X+1)^(2*k+1)+X^(2*k+1))
    (ha : p.eval a=0) :
    a≠0 ∧ a≠1 ∧ a^(2*k+1)=(1+a)^(2*k+1) ∧ p.derivative.eval a≠0 := by
  let L := 2*k+1
  let F := ((X+1)^(2*k+1)+X^(2*k+1):K[X])
  obtain ⟨q,hq⟩ := hp
  change F=p*q at hq
  have hF : F.eval a=0 := by rw [hq,eval_mul,ha,zero_mul]
  have hsum : (1+a)^(2*k+1)+a^(2*k+1)=0 := by
    simpa only [F,eval_add,eval_pow,eval_X,eval_one,add_comm a 1] using hF
  have ha0 : a≠0 := by
    intro hh;rw [hh,add_zero,one_pow,zero_pow (by omega),add_zero] at hsum;exact one_ne_zero hsum
  have ha1 : a≠1 := by
    intro hh
    have h := hsum
    have h2 : (1:K)+1=0 := by grind only
    rw [hh,h2,zero_pow (by omega),one_pow,zero_add] at h;exact one_ne_zero h
  have he : a^(2*k+1)=(1+a)^(2*k+1) := by grind only
  have coef : ((2*k:ℕ):K)+1=1 := by
    push_cast
    rw [show (2:K)=0 from CharP.cast_eq_zero K 2,zero_mul,zero_add]
  have hder : F.derivative.eval a = (1+a)^(2*k)+a^(2*k) := by
    simp only [F,derivative_add,derivative_pow_succ,eval_add,eval_mul,eval_pow,eval_C,eval_X,
      eval_one,derivative_X,derivative_one,add_zero,coef,one_mul,mul_one,add_comm a 1]
  refine ⟨ha0,ha1,he,?_⟩
  intro h0
  have hz : F.derivative.eval a=0 := by
    rw [hq,derivative_mul,eval_add,eval_mul,eval_mul,h0,ha,zero_mul,zero_mul,add_zero]
  have hcontra : a^(2*k+1)=0 := by
    calc
      _ = (1+a)^(2*k+1)*a+a^(2*k+1)*(1+a) := by rw [←he];grind only
      _ = F.derivative.eval a*(a*(1+a)) := by rw [hder,pow_succ (1+a) (2*k),pow_succ a (2*k)];ring
      _ = 0 := by rw [hz,zero_mul]
  exact pow_ne_zero _ ha0 hcontra
set_option maxHeartbeats 1200000 in
theorem everyCommonRoot {W : Type*} [CommRing W] (ρ : W →+* K)
    (surj : Function.Surjective ρ) (ker : ∀ z : W, ρ z=0 → (2:W) ∣ z)
    (p f g : W[X]) (a : K) (k : ℕ)
    (hf : p ∣ f) (hg : p ∣ g)
    (hred : p.map ρ ∣ (X+1)^(2*k+1)+X^(2*k+1)) (ha : (p.map ρ).eval a=0) :
    a≠0 ∧ a≠1 ∧ a^(2*k+1)=(1+a)^(2*k+1) ∧
    ∃ y : W, ρ y=a ∧ (16:W)∣f.eval y ∧ (16:W)∣g.eval y := by
  obtain ⟨hu,hv,hw,hd⟩ := geometric _ _ _ hred ha
  exact ⟨hu,hv,hw,H3.Lift16.common ρ surj ker p f g a hf hg ha hd⟩
end H3.Simple
end

/- Proof module: H3Witt. -/
section
namespace H3.Witt
noncomputable section
open H2Bernoulli
variable (K : Type*) [Field K] [CharP K 2] [PerfectRing K 2]
set_option maxHeartbeats 900000 in
abbrev W := WittVector 2 K
set_option maxHeartbeats 900000 in
abbrev red : W K →+* K := WittVector.constantCoeff
set_option maxHeartbeats 900000 in
abbrev tau : K →* W K := WittVector.teichmuller 2
set_option maxHeartbeats 900000 in
abbrev sigma : W K →+* W K := WittVector.map (_root_.frobenius K 2)
set_option maxHeartbeats 900000 in
abbrev twoToK : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
set_option maxHeartbeats 900000 in
theorem red_surj : Function.Surjective (red K) := WittVector.constantCoeff_surjective 2
set_option maxHeartbeats 900000 in
theorem red_ker (z : W K) : red K z=0 ↔ (2:W K)∣z := by
  rw [←Ideal.mem_span_singleton]
  exact (WittVector.mem_span_p_iff_coeff_zero_eq_zero z).symm
set_option maxHeartbeats 900000 in
theorem red_tau (a : K) : red K (tau K a)=a := WittVector.teichmuller_coeff_zero 2 a
set_option maxHeartbeats 900000 in
theorem sigma_tau (a : K) : sigma K (tau K a)=(tau K a)^2 := by
  change WittVector.map (_root_.frobenius K 2) (WittVector.teichmuller 2 a) = _
  rw [WittVector.map_teichmuller]
  exact map_pow (tau K) a 2
set_option maxHeartbeats 900000 in
theorem unit_of_red (z : W K) (h : red K z≠0) : IsUnit z :=
  WittVector.isUnit_of_coeff_zero_ne_zero z h
set_option maxHeartbeats 900000 in
theorem charZeroW : CharZero (W K) := by
  rw [CharZero.charZero_iff_forall_prime_ne_zero]
  intro q hq hzero
  have hz : (q:K)=0 := by simpa only [map_natCast,map_zero] using congrArg (red K) hzero
  have h2q := (CharP.cast_eq_zero_iff K 2 q).mp hz
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q
  rw [←he] at hzero
  exact (WittVector.p_nonzero 2 K) hzero
set_option maxHeartbeats 900000 in
private theorem odd_units (s : twoPrime.primeCompl) : IsUnit (Int.castRingHom (W K) s) := by
  apply unit_of_red
  change red K ((s:ℤ):W K) ≠ 0
  rw [map_intCast]
  intro h
  have hz : ((s:ℤ):ZMod 2)=0 := by
    apply (twoToK K).injective
    simpa only [map_intCast,map_zero] using h
  exact (twoPrime_compl s).mp s.property ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
set_option maxHeartbeats 900000 in
def liftTwo : TwoLocal →+* W K := IsLocalization.lift (M:=twoPrime.primeCompl) (odd_units K)
set_option maxHeartbeats 900000 in
theorem commute : (red K).comp (liftTwo K)=(twoToK K).comp twoResidue := by
  apply IsLocalization.ringHom_ext twoPrime.primeCompl
  exact Subsingleton.elim _ _
end
end H3.Witt
end

/- Proof module: Standard. -/
section
open Polynomial
namespace FaulhaberH2
noncomputable section
theorem standard_factor_dvd (j : ℕ) (hj : Odd j) (hmin : 1 < j) :
    (X * (X-1) * (C (2:ℚ) * X-1)) ∣ C (2:ℚ) * Polynomial.bernoulli j := by
  let p := C (2:ℚ) * Polynomial.bernoulli j
  have h0 : p.eval 0 = 0 := by simp [p, bernoulli_eq_zero_of_odd hj hmin]
  have h1 : p.eval 1 = 0 := by simp [p, bernoulli'_eq_zero_of_odd hj hmin]
  have hhalf : p.eval (1/2) = 0 := by
    have hs := Polynomial.bernoulli_eval_one_sub j (1/2:ℚ)
    rw [show (1:ℚ)-1/2=1/2 by norm_num, hj.neg_one_pow] at hs
    have hv : (Polynomial.bernoulli j).eval (1/2) = 0 := by
      have hz : (2:ℚ) * (Polynomial.bernoulli j).eval (1/2) = 0 := by
        rw [two_mul]
        exact add_eq_zero_iff_eq_neg.mpr (by simpa using hs)
      exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
    rw [show p.eval (1/2) = 2*(Polynomial.bernoulli j).eval (1/2) by simp [p], hv, mul_zero]
  have hX : X ∣ p := by simpa using Polynomial.dvd_iff_isRoot.mpr h0
  have hX1 : X-1 ∣ p := by simpa using Polynomial.dvd_iff_isRoot.mpr h1
  have h2X1 : C (2:ℚ)*X-1 ∣ p := by
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr hhalf
    refine ⟨C (1/2:ℚ)*q, ?_⟩
    rw [hq]
    have hlin : (C (2:ℚ)*X-1)*C (1/2:ℚ) = X-C (1/2:ℚ) := by
      rw [sub_mul, one_mul, mul_right_comm (C (2:ℚ)), ← map_mul]
      norm_num
    rw [← mul_assoc, hlin]
  have hcop0 : IsCoprime (X:ℚ[X]) (X-1) := ⟨1,-1,by ring⟩
  have hcop1 : IsCoprime (X*(X-1):ℚ[X]) (C (2:ℚ)*X-1) := by
    refine ⟨-4, C (2:ℚ)*X-1, ?_⟩
    norm_num only [map_ofNat]
    ring
  exact hcop1.mul_dvd (hcop0.mul_dvd hX hX1) h2X1
theorem bernoulli_monic (j : ℕ) : (Polynomial.bernoulli j).Monic := by
  have hdeg : (Polynomial.bernoulli j).natDegree ≤ j :=
    natDegree_le_iff_coeff_eq_zero.mpr fun a ha => by
      rw [coeff_bernoulli, if_neg (not_le_of_gt ha)]
  have hcoeff : (Polynomial.bernoulli j).coeff j = 1 := by
    simp [coeff_bernoulli]
  have he := natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hcoeff]; exact one_ne_zero)
  rw [Monic, leadingCoeff, he, hcoeff]
theorem standard_factor_monic_quotient (j : ℕ) (hj : Odd j) (hmin : 1 < j) :
    ∃ p : ℚ[X], p.Monic ∧
      C (2:ℚ) * Polynomial.bernoulli j = (X * (X-1)) * (p * (C (2:ℚ)*X-1)) := by
  obtain ⟨p, hp⟩ := standard_factor_dvd j hj hmin
  have hlin : (C (2:ℚ)*X-1 : ℚ[X]).leadingCoeff = 2 := by
    have he : (C (2:ℚ)*X-1 : ℚ[X]) = C (2:ℚ)*(X-C (1/2:ℚ)) := by
      rw [mul_sub, ← map_mul]
      norm_num
    rw [he, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]
  have hmonic : (X*(X-1):ℚ[X]).Monic := by
    exact monic_X.mul (by simpa using (monic_X_sub_C (1:ℚ)))
  have hc := congrArg Polynomial.leadingCoeff hp
  simp only [leadingCoeff_mul, leadingCoeff_C, (bernoulli_monic j).leadingCoeff,
    hmonic.leadingCoeff, hlin, mul_one, one_mul] at hc
  refine ⟨p, ?_, hp.trans (by ac_rfl)⟩
  exact (mul_right_cancel₀ (by norm_num : (2:ℚ) ≠ 0) (by simpa [mul_comm] using hc.symm) : p.leadingCoeff = 1)
end
end FaulhaberH2
end

/- Proof module: CoeffLift. -/
section
open Polynomial
namespace FaulhaberH2
variable {A R : Type*} [CommRing A] [CommRing R]
theorem coeff_lift_of_linear_mul {f : A →+* R} (p : R[X]) (a : A)
    (h : ∀ n, (p * (C (f a) * X - 1)).coeff n ∈ Set.range f) :
    ∀ n, p.coeff n ∈ Set.range f := by
  have heq : p * (C (f a) * X - 1) = (p * C (f a)) * X - p := by
    rw [mul_sub, mul_one, mul_assoc]
  rw [heq] at h
  intro n
  induction n with
  | zero =>
    obtain ⟨w, hw⟩ := h 0
    rw [coeff_sub, coeff_mul_X_zero, zero_sub] at hw
    exact ⟨-w, by rw [map_neg, hw, neg_neg]⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨w, hw⟩ := h (n+1)
    rw [coeff_sub, coeff_mul_X, coeff_mul_C] at hw
    exact ⟨v*a-w, by rw [map_sub, map_mul, hv, hw, sub_sub_cancel]⟩
theorem exists_lift_of_monic_mul {f : A →+* R} {q : A[X]}
    (hq : q.Monic) {p : R[X]} {z : A[X]} (hz : z.map f = q.map f * p) :
    ∃ p' : A[X], p'.map f = p := by
  use z /ₘ q
  rw [map_divByMonic f hq, hz, mul_divByMonic_cancel_left p (hq.map f)]
theorem standard_factor_coeff_lift {f : A →+* R} {q : A[X]}
    (hq : q.Monic) {p : R[X]} {a : A} {z : A[X]}
    (hz : z.map f = q.map f * (p * (C (f a) * X - 1))) :
    ∃ p' : A[X], p'.map f = p := by
  obtain ⟨w, hw⟩ := exists_lift_of_monic_mul hq hz
  apply (Polynomial.mem_lifts p).mp
  apply (Polynomial.lifts_iff_coeff_lifts p).mpr
  apply coeff_lift_of_linear_mul p a
  intro n
  use w.coeff n
  rw [← Polynomial.coeff_map, hw]
end FaulhaberH2
end

/- Proof module: LocalStandard. -/
section
open Polynomial H2Bernoulli
namespace FaulhaberH2
noncomputable section
theorem exists_local_monic_residual (j : ℕ) (hj : Odd j) (hmin : 3 ≤ j) :
    ∃ p : TwoLocal[X], p.Monic ∧
      bernoulliNumeratorLocal j =
        (X * (X-1)) * (p * (C (2:TwoLocal)*X-1)) ∧
      p.map twoResidue = (X+1)^(j-2)+X^(j-2) := by
  obtain ⟨q,hqm,hq⟩ := standard_factor_monic_quotient j hj (by omega)
  have hm : (X*(X-1):TwoLocal[X]).Monic :=
    monic_X.mul (by simpa using (monic_X_sub_C (1:TwoLocal)))
  have he : (bernoulliNumeratorLocal j).map twoToRat =
      (X*(X-1):TwoLocal[X]).map twoToRat * (q * (C (twoToRat 2)*X-1)) := by
    rw [map_twoToRat_bernoulliNumeratorLocal, hq]
    simp
  obtain ⟨p,hp⟩ := standard_factor_coeff_lift hm he
  have hl : p.Monic := by
    have h := congrArg Polynomial.leadingCoeff hp
    rw [Polynomial.leadingCoeff_map_of_injective twoToRat_injective, hqm.leadingCoeff] at h
    exact twoToRat_injective (h.trans (map_one _).symm)
  have hfactor : bernoulliNumeratorLocal j =
      (X*(X-1))*(p*(C (2:TwoLocal)*X-1)) := by
    apply Polynomial.map_injective twoToRat twoToRat_injective
    rw [he]; simp only [Polynomial.map_mul, hp]
    simp
  refine ⟨p, hl, hfactor, ?_⟩
  have hred := congrArg (Polynomial.map twoResidue) hfactor
  rw [map_twoResidue_bernoulliNumeratorLocal_odd j hmin hj] at hred
  have hone : (-1 : (ZMod 2)[X])=1 := by
    rw [← Polynomial.C_1, ← map_neg]
    congr 1
  have hnorm : (Polynomial.map twoResidue : TwoLocal[X] → (ZMod 2)[X])
      ((X*(X-1))*(p*(C (2:TwoLocal)*X-1))) =
      (X*(X+1))*(p.map twoResidue) := by
    simp [sub_eq_add_neg, hone]
  rw [hnorm] at hred
  have nx : (X*(X+1):(ZMod 2)[X]) ≠ 0 := by
    apply mul_ne_zero X_ne_zero
    intro h
    have hv := congrArg (Polynomial.eval (0 : ZMod 2)) h
    simp at hv
  exact (mul_left_cancel₀ nx hred).symm
end
end FaulhaberH2
end

/- Proof module: GcdDescend. -/
section
open Polynomial H2Bernoulli
namespace FaulhaberH2
noncomputable section
theorem local_dvd_of_monic_map_dvd {a b : TwoLocal[X]} (ha : a.Monic)
    (h : a.map twoToRat ∣ b.map twoToRat) : a ∣ b := by
  have hr : (b.map twoToRat) %ₘ (a.map twoToRat) = 0 :=
    (modByMonic_eq_zero_iff_dvd (ha.map _)).mpr h
  rw [← map_modByMonic twoToRat ha, ← Polynomial.map_zero twoToRat] at hr
  exact (modByMonic_eq_zero_iff_dvd ha).mp
    (Polynomial.map_injective twoToRat twoToRat_injective hr)
theorem local_monic_common_factor {p q : TwoLocal[X]} (hp : p.Monic)
    (hnc : ¬ IsCoprime (p.map twoToRat) (q.map twoToRat)) :
    ∃ h : TwoLocal[X], h.Monic ∧ 0 < h.natDegree ∧ h ∣ p ∧ h ∣ q := by
  classical
  let g : ℚ[X] := EuclideanDomain.gcd (p.map twoToRat) (q.map twoToRat)
  have gp : g ∣ p.map twoToRat := EuclideanDomain.gcd_dvd_left _ _
  have gq : g ∣ q.map twoToRat := EuclideanDomain.gcd_dvd_right _ _
  have gn : ¬ IsUnit g := fun hu => hnc (EuclideanDomain.gcd_isUnit_iff.mp hu)
  have g0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (hp.map twoToRat).ne_zero gp
  obtain ⟨h, hh⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd
      (R := TwoLocal) (K := ℚ) hp (show g ∣ p.map (algebraMap TwoLocal ℚ) from gp)
  change h.map twoToRat * C g.leadingCoeff = g at hh
  have gc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr g0
  have hm : h.Monic := by
    apply twoToRat_injective
    have hc := congrArg Polynomial.leadingCoeff hh
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_injective twoToRat_injective] at hc
    rw [map_one]
    exact mul_right_cancel₀ gc (hc.trans (one_mul _).symm)
  have ug : IsUnit (C g.leadingCoeff) := (gc.isUnit).map C
  have da : h.map twoToRat ∣ g := ⟨_, hh.symm⟩
  have nhu : ¬IsUnit h := fun hu =>
    gn (hh ▸ (hu.map (mapRingHom twoToRat)).mul ug)
  exact ⟨h,hm,hm.natDegree_pos_of_not_isUnit nhu,
    local_dvd_of_monic_map_dvd hm (da.trans gp),
    local_dvd_of_monic_map_dvd hm (da.trans gq)⟩
end
end FaulhaberH2
end

/- Proof module: H3Source. -/
section
namespace H3.Source
open Polynomial H2Bernoulli
noncomputable section
variable (K : Type*) [Field K] [CharP K 2] [PerfectRing K 2] [IsAlgClosed K]
def centerPoly (n : ℕ) : TwoLocal[X] :=
  bernoulliNumeratorLocal n - C ((bernoulliNumeratorLocal n).eval 0)
theorem centerPoly_eval {W : Type*} [CommRing W] (ι : TwoLocal →+* W)
    (n : ℕ) (y : W) : ((centerPoly n).map ι).eval y = H3.Dup.centered ι n y := by
  unfold centerPoly H3.Dup.centered
  simp only [Polynomial.map_sub,Polynomial.map_C, eval_sub,eval_C,eval_map]
  rw [←map_zero ι,eval₂_at_apply]
private theorem oddDiv (M : ℕ) (p : TwoLocal[X])
    (hm : bernoulliNumeratorLocal M=(X*(X-1))*(p*(C (2:TwoLocal)*X-1))) :
    p ∣ centerPoly M := by
  unfold centerPoly
  rw [hm]
  simp only [eval_mul,eval_X,zero_mul,C_0,sub_zero]
  refine ⟨(X*(X-1))*(C (2:TwoLocal)*X-1),?_⟩
  ring
theorem common_all (k N : ℕ) (p h : TwoLocal[X])
    (hD : h∣p) (hE : h∣centerPoly N)
    (hM : bernoulliNumeratorLocal (2*k+3)=(X*(X-1))*(p*(C (2:TwoLocal)*X-1)))
    (hR : p.map twoResidue=(X+1)^(2*k+1)+X^(2*k+1)) :
    ∀ a : K, (h.map ((H3.Witt.twoToK K).comp twoResidue)).eval a=0 →
    a≠0 ∧ a≠1 ∧ a^(2*k+1)=(1+a)^(2*k+1) ∧
    ∃ y : H3.Witt.W K, H3.Witt.red K y=a ∧
       (16:H3.Witt.W K)∣ H3.Dup.centered (H3.Witt.liftTwo K) (2*k+3) y ∧
       (16:H3.Witt.W K)∣ H3.Dup.centered (H3.Witt.liftTwo K) N y := by
  intro a ha
  let ι := H3.Witt.liftTwo K
  let ρ := H3.Witt.red K
  let κ := H3.Witt.twoToK K
  have coh : ρ.comp ι=κ.comp twoResidue := H3.Witt.commute K
  have hpmap : (p.map ι).map ρ=(X+1)^(2*k+1)+X^(2*k+1) := by
    rw [map_map,coh,←map_map,hR]
    simp
  have hhmap : (h.map ι).map ρ=h.map (κ.comp twoResidue) := by rw [map_map,coh]
  have h1 : h.map ι ∣ (centerPoly (2*k+3)).map ι :=
    map_dvd (mapRingHom ι) (dvd_trans hD (oddDiv _ _ hM))
  have h2 : h.map ι ∣ (centerPoly N).map ι := map_dvd (mapRingHom ι) hE
  have hr : (h.map ι).map ρ ∣ (X+1)^(2*k+1)+X^(2*k+1) := by
    rw [←hpmap]
    exact map_dvd (mapRingHom ρ) (map_dvd (mapRingHom ι) hD)
  have H := H3.Simple.everyCommonRoot ρ (H3.Witt.red_surj K)
    (fun z hz => (H3.Witt.red_ker K z).mp hz)
    (h.map ι) ((centerPoly (2*k+3)).map ι) ((centerPoly N).map ι) a k h1 h2 hr
    (by rw [hhmap]; exact ha)
  simpa only [centerPoly_eval] using H
theorem descent (k N : ℕ) (p : TwoLocal[X]) (hpm : p.Monic)
    (hM : bernoulliNumeratorLocal (2*k+3)=(X*(X-1))*(p*(C (2:TwoLocal)*X-1)))
    (hR : p.map twoResidue=(X+1)^(2*k+1)+X^(2*k+1))
    (hnc : ¬IsCoprime (p.map twoToRat) ((centerPoly N).map twoToRat)) :
    ∃ h : TwoLocal[X], h.Monic ∧ 0<h.natDegree ∧ h∣p ∧ h∣centerPoly N ∧
      (∃ a : K, (h.map ((H3.Witt.twoToK K).comp twoResidue)).eval a=0) ∧
      ∀ a : K, (h.map ((H3.Witt.twoToK K).comp twoResidue)).eval a=0 →
      a≠0 ∧ a≠1 ∧ a^(2*k+1)=(1+a)^(2*k+1) ∧
      ∃ y : H3.Witt.W K, H3.Witt.red K y=a ∧
         (16:H3.Witt.W K)∣H3.Dup.centered (H3.Witt.liftTwo K) (2*k+3) y ∧
         (16:H3.Witt.W K)∣H3.Dup.centered (H3.Witt.liftTwo K) N y := by
  obtain ⟨h,hm,hd,hD,hE⟩ := FaulhaberH2.local_monic_common_factor hpm hnc
  refine ⟨h,hm,hd,hD,hE,?_,common_all K k N p h hD hE hM hR⟩
  apply IsAlgClosed.exists_root
  rw [hm.degree_map]
  exact (natDegree_pos_iff_degree_pos.mp hd).ne'
end
end H3.Source
end

/- Proof module: H3Four. -/
section
namespace H3.Four
open H2Bernoulli
variable {C : Type*} [CommRing C]
variable {K : Type*} [Field K] [CharP K 2]
private theorem sqFour (four : (4:C)=0) {x y : C} (hp : (2:C)∣x-y) : x^2=y^2 := by
  obtain ⟨v,hv⟩ := hp
  have hx : x=y+2*v := by rw [←hv];ring
  rw [hx]
  calc
    _ = y^2+4*(y*v+v^2) := by ring
    _ = _ := by rw [four,zero_mul,add_zero]
theorem binomial (ι : TwoLocal →+* C) (four : (4:C)=0) (j : ℕ) (hj : 3≤4*j)
    (a b x : C) (ha : (2:C)∣x-a) (hb : (2:C)∣(x+1)-b)
    (hf : H3.Dup.centered ι (4*j) x=0) : a^(4*j)+b^(4*j)-1=0 := by
  have eight : (8:C)=0 := by linear_combination 2*four
  rw [H3.Dup.modEight ι eight _ hj] at hf
  have coeff : ((4*j:ℕ):C)=0 := by push_cast;rw [four,zero_mul]
  rw [coeff] at hf
  simp only [zero_mul,sub_zero,mul_zero,add_zero] at hf
  have hn : 4*j=2*(2*j) := by omega
  rw [hn,pow_mul x,pow_mul (x+1),sqFour four ha,sqFour four hb] at hf
  simpa only [hn,pow_mul a 2,pow_mul b 2] using hf
variable {W : Type*} [CommRing W] [IsDomain W] [CharZero W]
theorem noTeichSolution (ρ : W →+* K) (σ : W →+* W)
    (a b : W) (ha : ρ a≠0) (hb : ρ b≠0) (hA : σ a=a^2) (hB : σ b=b^2)
    (m : ℕ) (hs : (4:W)∣a^m+b^m-1) : False := by
  obtain ⟨z,hz⟩ := hs
  have hsum : a^m+b^m=1+4*z := by rw [←hz];ring
  have hf := congrArg σ hz
  simp only [map_sub,map_add,map_pow,map_one,map_mul,map_ofNat,hA,hB] at hf
  have hsq : (a^m)^2+(b^m)^2-1=4*σ z := by
    simpa only [pow_right_comm a 2 m,pow_right_comm b 2 m] using hf
  have he : 2*(a^m*b^m) = 4*(2*z+4*z^2-σ z) := by
    calc
      _ = (a^m+b^m)^2-((a^m)^2+(b^m)^2-1)-1 := by ring
      _ = _ := by rw [hsum,hsq];ring
  have hprod : a^m*b^m=2*(2*z+4*z^2-σ z) := by
    apply mul_left_cancel₀ (a:=(2:W)) (by norm_num)
    linear_combination he
  have hk := congrArg ρ hprod
  simp only [map_mul,map_pow,map_ofNat] at hk
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  rw [h2,zero_mul] at hk
  exact mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb) hk
theorem excludes (ι : TwoLocal →+* C) (π : W →+* C) (ρ : C →+* K) (σ : W →+* W)
    (ker4 : ∀ z : W, π z=0 → (4:W)∣z) (four : (4:C)=0)
    (A B : W) (x : C) (ha : (2:C)∣x-π A) (hb : (2:C)∣(x+1)-π B)
    (hA : σ A=A^2) (hB : σ B=B^2) (hnA : ρ (π A)≠0) (hnB : ρ (π B)≠0)
    (j : ℕ) (hj : 3≤4*j) (hf : H3.Dup.centered ι (4*j) x=0) : False := by
  apply noTeichSolution (ρ.comp π) σ A B hnA hnB hA hB (4*j)
  apply ker4
  simpa only [map_sub,map_add,map_pow,map_one] using binomial ι four j hj (π A) (π B) x ha hb hf
end H3.Four
end

/- Proof module: H3Universal. -/
section
namespace H3.Universal
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
def R (t w : K) : K := (1+t)*w^2+t^2*w+t^3*(1+t)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private theorem normId (a b c u v w : K) :
    a*v^2 + b*u*v + c*u^2 =
      a*(u*w+v)^2 + b*u*(u*w+v) + u^2*(a*w^2+b*w+c) := by grind only
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private theorem forceE (t w q u v E s : K) (ht : t ≠ 1)
    (hr : R t w = 0) (hq : q = 0)
    (reduction : u*w + v = (1+t)^7*q+s*R t w)
    (norm : (1+t)*v^2+t^2*u*v+t^3*(1+t)*u^2 = (1+t)^7*E) : E=0 := by
  have hl : u*w+v=0 := by rw [reduction,hq,hr]; simp
  have hR : (1+t)*w^2+t^2*w+t^3*(1+t)=0 := hr
  have ha : 1+t ≠ 0 := by
    intro hz
    apply ht
    calc
      t = (1+t)+1 := by grind only
      _ = 1 := by rw [hz,zero_add]
  have h := normId (1+t) (t^2) (t^3*(1+t)) u v w
  rw [hl,hR] at h
  have hprod : (1+t)^7*E=0 := by simpa [norm] using h
  exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ ha)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
def Q2_0 (t w : K) : K := (t^10 + t^12 + t^16 + t^22 + t^24) + (t^8 + t^10 + t^12 + t^16 + t^18 + t^20)*w^2 + (t^6 + t^10 + t^14 + t^18)*w^4 + (t^4 + t^6 + t^8 + t^12 + t^14 + t^16)*w^6 + ((1 : K) + t^2 + t^8 + t^12 + t^14)*w^8
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
def E2_0 (t : K) : K := (t^20 + t^26 + t^28 + t^32 + t^36 + t^38 + t^40 + t^42 + t^44 + t^48 + t^52 + t^54 + t^60)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private def u2_0 (t : K) : K := (t^10 + t^14 + t^16 + t^20 + t^30)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private def v2_0 (t : K) : K := (t^10 + t^12 + t^14 + t^16 + t^17 + t^19 + t^21 + t^22 + t^31 + t^33)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private def s2_0 (t w : K) : K := (t^8 + t^11 + t^12 + t^13 + t^14 + t^15 + t^17 + t^18 + t^27 + t^28 + t^29) + (t^10 + t^11 + t^14 + t^15 + t^26 + t^27)*w + (t^8 + t^9 + t^10 + t^12 + t^14 + t^17 + t^19 + t^23 + t^24 + t^26)*w^2 + (t^8 + t^9 + t^10 + t^11 + t^12 + t^13 + t^14 + t^15 + t^18 + t^19 + t^20 + t^21)*w^3 + (t^3 + t^6 + t^13 + t^14 + t^16 + t^17 + t^20 + t^23)*w^4 + (t^2 + t^3 + t^4 + t^5 + t^6 + t^7 + t^8 + t^9 + t^10 + t^11 + t^16 + t^17 + t^18 + t^19 + t^20 + t^21)*w^5 + ((1 : K) + t^10 + t^14 + t^20)*w^6
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private theorem reduction2_0 (t w : K) :
    u2_0 t*w+v2_0 t = (1+t)^7*Q2_0 t w+s2_0 t w*R t w := by
  unfold u2_0 v2_0 Q2_0 s2_0 R
  grind only
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private theorem norm2_0 (t : K) :
    (1+t)*(v2_0 t)^2+t^2*(u2_0 t)*(v2_0 t)+t^3*(1+t)*(u2_0 t)^2 =
      (1+t)^7*E2_0 t := by
  unfold u2_0 v2_0 E2_0
  grind only
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
theorem eliminates2_0 (t w : K) (ht : t ≠ 1) (hr : R t w=0) (hq : Q2_0 t w=0) :
    E2_0 t=0 :=
  forceE t w _ _ _ _ _ ht hr hq (reduction2_0 t w) (norm2_0 t)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
theorem factors2_0 (t : K) :
    E2_0 t = (t)^20*((1 : K) + t + t^2)^4*((1 : K) + t + t^3 + t^7 + t^8)^2*((1 : K) + t + t^5 + t^7 + t^8)^2 := by
  unfold E2_0
  grind only
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
def Q2_2 (t w : K) : K := (t^8 + t^10 + t^20 + t^22 + t^24) + (t^8 + t^10 + t^12 + t^16 + t^18 + t^20)*w^2 + (t^6 + t^10 + t^14 + t^18)*w^4 + (t^4 + t^6 + t^8 + t^12 + t^14 + t^16)*w^6 + ((1 : K) + t^2 + t^4 + t^14 + t^16)*w^8
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
def E2_2 (t : K) : K := (t^16 + t^28 + t^32 + t^40 + t^48 + t^52 + t^64)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private def u2_2 (t : K) : K := (t^10 + t^14 + t^16 + t^18 + t^20 + t^22 + t^26)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private def v2_2 (t : K) : K := (t^8 + t^9 + t^11 + t^12 + t^14 + t^24 + t^27 + t^29 + t^30 + t^31 + t^32 + t^33 + t^34 + t^35)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private def s2_2 (t w : K) : K := (t^8 + t^11 + t^12 + t^14 + t^15 + t^16 + t^18 + t^19 + t^20 + t^21 + t^23 + t^24 + t^25 + t^29 + t^31) + (t^10 + t^11 + t^12 + t^13 + t^18 + t^19 + t^22 + t^23 + t^28 + t^29)*w + (t^8 + t^9 + t^11 + t^12 + t^16 + t^17 + t^18 + t^19 + t^20 + t^22 + t^23 + t^26 + t^27 + t^28)*w^2 + (t^8 + t^9 + t^16 + t^17 + t^22 + t^23 + t^24 + t^25)*w^3 + (t^3 + t^6 + t^7 + t^8 + t^9 + t^13 + t^14 + t^16 + t^17 + t^20 + t^24 + t^25)*w^4 + (t^2 + t^3 + t^4 + t^5 + t^8 + t^9 + t^10 + t^11 + t^16 + t^17 + t^18 + t^19 + t^20 + t^21 + t^22 + t^23)*w^5 + ((1 : K) + t^4 + t^6 + t^10 + t^14 + t^22)*w^6
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private theorem reduction2_2 (t w : K) :
    u2_2 t*w+v2_2 t = (1+t)^7*Q2_2 t w+s2_2 t w*R t w := by
  unfold u2_2 v2_2 Q2_2 s2_2 R
  grind only
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private theorem norm2_2 (t : K) :
    (1+t)*(v2_2 t)^2+t^2*(u2_2 t)*(v2_2 t)+t^3*(1+t)*(u2_2 t)^2 =
      (1+t)^7*E2_2 t := by
  unfold u2_2 v2_2 E2_2
  grind only
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
theorem eliminates2_2 (t w : K) (ht : t ≠ 1) (hr : R t w=0) (hq : Q2_2 t w=0) :
    E2_2 t=0 :=
  forceE t w _ _ _ _ _ ht hr hq (reduction2_2 t w) (norm2_2 t)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
theorem factors2_2 (t : K) :
    E2_2 t = (t)^16*((1 : K) + t + t^2)^12*((1 : K) + t + t^3)^4*((1 : K) + t^2 + t^3)^4 := by
  unfold E2_2
  grind only
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
def Q6_0 (t w : K) : K := (t^10 + t^20 + t^22) + (t^8 + t^10 + t^12 + t^16 + t^18 + t^20)*w^2 + (t^6 + t^10 + t^14 + t^18)*w^4 + (t^4 + t^6 + t^8 + t^12 + t^14 + t^16)*w^6 + (t^2 + t^4 + t^14)*w^8
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
def E6_0 (t : K) : K := (t^20 + t^26 + t^28 + t^30 + t^34 + t^36 + t^38 + t^40 + t^42 + t^44 + t^46 + t^50 + t^52 + t^54 + t^60)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private def u6_0 (t : K) : K := (t^10 + t^16 + t^18 + t^20 + t^22 + t^26 + t^30)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private def v6_0 (t : K) : K := (t^10 + t^12 + t^16 + t^18 + t^19 + t^25 + t^26 + t^29 + t^31 + t^33)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private def s6_0 (t w : K) : K := (t^8 + t^9 + t^11 + t^14 + t^16 + t^18 + t^19 + t^20 + t^21 + t^23 + t^24 + t^28 + t^29) + (t^8 + t^9 + t^18 + t^19 + t^22 + t^23 + t^24 + t^25 + t^26 + t^27)*w + (t^6 + t^7 + t^8 + t^9 + t^16 + t^17 + t^18 + t^19 + t^20 + t^26)*w^2 + (t^6 + t^7 + t^16 + t^17)*w^3 + (t^4 + t^5 + t^6 + t^13 + t^14 + t^16 + t^17 + t^19 + t^21 + t^23)*w^4 + (t^4 + t^5 + t^6 + t^7 + t^8 + t^9 + t^10 + t^11 + t^16 + t^17 + t^20 + t^21)*w^5 + (t^2 + t^10 + t^14 + t^16 + t^18 + t^20)*w^6
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private theorem reduction6_0 (t w : K) :
    u6_0 t*w+v6_0 t = (1+t)^7*Q6_0 t w+s6_0 t w*R t w := by
  unfold u6_0 v6_0 Q6_0 s6_0 R
  grind only
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private theorem norm6_0 (t : K) :
    (1+t)*(v6_0 t)^2+t^2*(u6_0 t)*(v6_0 t)+t^3*(1+t)*(u6_0 t)^2 =
      (1+t)^7*E6_0 t := by
  unfold u6_0 v6_0 E6_0
  grind only
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
theorem eliminates6_0 (t w : K) (ht : t ≠ 1) (hr : R t w=0) (hq : Q6_0 t w=0) :
    E6_0 t=0 :=
  forceE t w _ _ _ _ _ ht hr hq (reduction6_0 t w) (norm6_0 t)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
theorem factors6_0 (t : K) :
    E6_0 t = (t)^20*((1 : K) + t + t^2)^2*((1 : K) + t^2 + t^5)^2*((1 : K) + t^3 + t^5)^2*((1 : K) + t + t^2 + t^4 + t^6 + t^7 + t^8)^2 := by
  unfold E6_0
  grind only
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
def Q6_2 (t w : K) : K := (t^8 + t^10 + t^12 + t^16 + t^22) + (t^8 + t^10 + t^12 + t^16 + t^18 + t^20)*w^2 + (t^6 + t^10 + t^14 + t^18)*w^4 + (t^4 + t^6 + t^8 + t^12 + t^14 + t^16)*w^6 + (t^2 + t^8 + t^12 + t^14 + t^16)*w^8
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
def E6_2 (t : K) : K := (t^16 + t^24 + t^28 + t^30 + t^34 + t^40 + t^46 + t^50 + t^52 + t^56 + t^64)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private def u6_2 (t : K) : K := (t^10 + t^16 + t^20)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private def v6_2 (t : K) : K := (t^8 + t^9 + t^11 + t^12 + t^17 + t^18 + t^21 + t^22 + t^24 + t^25 + t^26 + t^27 + t^30 + t^31 + t^32 + t^33 + t^34 + t^35)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private def s6_2 (t w : K) : K := (t^8 + t^9 + t^11 + t^13 + t^14 + t^17 + t^18 + t^25 + t^27 + t^29 + t^31) + (t^8 + t^9 + t^12 + t^13 + t^14 + t^15 + t^24 + t^25 + t^28 + t^29)*w + (t^6 + t^7 + t^8 + t^9 + t^10 + t^11 + t^14 + t^17 + t^19 + t^22 + t^24 + t^26 + t^27 + t^28)*w^2 + (t^6 + t^7 + t^10 + t^11 + t^12 + t^13 + t^14 + t^15 + t^18 + t^19 + t^20 + t^21 + t^22 + t^23 + t^24 + t^25)*w^3 + (t^4 + t^5 + t^6 + t^7 + t^8 + t^9 + t^13 + t^14 + t^16 + t^17 + t^19 + t^21 + t^24 + t^25)*w^4 + (t^4 + t^5 + t^8 + t^9 + t^10 + t^11 + t^16 + t^17 + t^20 + t^21 + t^22 + t^23)*w^5 + (t^2 + t^4 + t^6 + t^10 + t^14 + t^16 + t^18 + t^22)*w^6
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private theorem reduction6_2 (t w : K) :
    u6_2 t*w+v6_2 t = (1+t)^7*Q6_2 t w+s6_2 t w*R t w := by
  unfold u6_2 v6_2 Q6_2 s6_2 R
  grind only
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
private theorem norm6_2 (t : K) :
    (1+t)*(v6_2 t)^2+t^2*(u6_2 t)*(v6_2 t)+t^3*(1+t)*(u6_2 t)^2 =
      (1+t)^7*E6_2 t := by
  unfold u6_2 v6_2 E6_2
  grind only
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
theorem eliminates6_2 (t w : K) (ht : t ≠ 1) (hr : R t w=0) (hq : Q6_2 t w=0) :
    E6_2 t=0 :=
  forceE t w _ _ _ _ _ ht hr hq (reduction6_2 t w) (norm6_2 t)
set_option maxHeartbeats 4000000 in set_option maxRecDepth 12000 in
theorem factors6_2 (t : K) :
    E6_2 t = (t)^16*((1 : K) + t + t^2 + t^3 + t^4)^2*((1 : K) + t + t^4 + t^8 + t^10 + t^12 + t^16 + t^19 + t^20)^2 := by
  unfold E6_2
  grind only
end H3.Universal
end

/- Proof module: H3Carry. -/
section
namespace H3.Carry
section Defs
variable {S : Type*} [CommRing S]
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
def G (n h c a b : S) : S :=
  let J := 1+a^2
  let x := a^2+h*J
  let f := fun z : S => z^2 - n*z*J + c*J^2
  (1+a)^4*(b^4*f x+a^4*f (x+J))-a^4*(1+b)^4*J^2*(1-n+c)
end Defs
section Transfer
variable {W : Type*} [CommRing W] [IsDomain W] [CharZero W]
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem extract {g p q k l : W} (σ : W →+* W) (hg : (8:W) ∣ g)
    (eqg : g=2*p+8*k) (eqcp : σ p - p^2 = 2*q+4*l) :
    (2:W) ∣ p ∧ (2:W) ∣ q := by
  obtain ⟨v,hv⟩ := hg
  have hp : p=4*(v-k) := by
    apply mul_left_cancel₀ (a:=(2:W)) (by norm_num)
    calc
      _ = g-8*k := by rw [eqg]; ring
      _ = _ := by rw [hv]; ring
  constructor
  · exact ⟨2*(v-k),by rw [hp]; ring⟩
  · refine ⟨σ (v-k) - 4*(v-k)^2 - l, ?_⟩
    apply mul_left_cancel₀ (a:=(2:W)) (by norm_num)
    calc
      _ = (σ p-p^2)-4*l := by rw [eqcp]; ring
      _ = _ := by rw [hp]; simp only [map_mul, map_ofNat]; ring
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
omit [IsDomain W] [CharZero W] in
private theorem killsEven (ρ : W →+* K) {p : W} (hp : (2:W) ∣ p) : ρ p = 0 := by
  obtain ⟨z,rfl⟩ := hp
  rw [map_mul, map_ofNat]
  have h2 : (2 : K)=0 := CharP.cast_eq_zero K 2
  rw [h2,zero_mul]
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem squareForcesR (t w : K) (ht : t ≠ 1)
    (hz : (1+t)^4*(H3.Universal.R t w)^2=0) : H3.Universal.R t w=0 := by
  have ha : 1+t ≠ 0 := by
    intro h; apply ht
    calc
      t = (1+t)+1 := by grind only
      _ = 1 := by rw [h,zero_add]
  exact (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ha))
end Transfer
section Row2_0
variable {S : Type*} [CommRing S]
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def p2_0 (a b : S) : S := 2*a^5 + 3*a^6 + 2*a^7 + a^8 + 3*a^10 + 3*a^12 + 2*a^4*b + 2*a^8*b + a^4*b^2 + 2*a^6*b^2 + a^8*b^2 + 2*a^4*b^3 + 2*a^8*b^3 + 3*b^4 + 3*a^2*b^4 + a^4*b^4 + 2*a^5*b^4 + 3*a^6*b^4 + 2*a^7*b^4
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def q2_0 (a b : S) : S := a^10 + a^12 + a^16 + a^22 + a^24 + a^8*b^2 + a^10*b^2 + a^12*b^2 + a^16*b^2 + a^18*b^2 + a^20*b^2 + a^6*b^4 + a^10*b^4 + a^14*b^4 + a^18*b^4 + a^4*b^6 + a^6*b^6 + a^8*b^6 + a^12*b^6 + a^14*b^6 + a^16*b^6 + b^8 + a^2*b^8 + a^8*b^8 + a^12*b^8 + a^14*b^8
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def k2_0 (a b : S) : S := 2*a^5 + 3*a^6 + 7*a^7 + 8*a^8 + 8*a^9 + 5*a^10 + 3*a^11 - 3*a^4*b - 5*a^6*b - 3*a^8*b - 4*a^4*b^2 - 8*a^6*b^2 - 4*a^8*b^2 - 3*a^4*b^3 - 5*a^6*b^3 - 3*a^8*b^3 + 3*a*b^4 + 5*a^2*b^4 + 8*a^3*b^4 + 8*a^4*b^4 + 7*a^5*b^4 + 3*a^6*b^4 + 2*a^7*b^4
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def l2_0 (a b : S) : S := -a^10 - 3*a^11 - 4*a^12 - 4*a^13 - 2*a^14 - 4*a^15 - 5*a^16 - 6*a^17 - 6*a^18 - 3*a^19 - 3*a^20 - 5*a^22 - 2*a^24 - 2*a^9*b - 3*a^10*b - 2*a^11*b - a^12*b - 2*a^13*b - 6*a^14*b - 2*a^15*b - 4*a^16*b - 3*a^18*b - 3*a^20*b - a^8*b^2 - a^9*b^2 - 2*a^10*b^2 - 3*a^11*b^2 - 6*a^12*b^2 - 3*a^13*b^2 - 4*a^14*b^2 - a^15*b^2 - 6*a^16*b^2 - 5*a^18*b^2 - 2*a^20*b^2 - a^8*b^3 - 2*a^9*b^3 - 5*a^10*b^3 - 2*a^11*b^3 - 3*a^12*b^3 - 2*a^13*b^3 - 8*a^14*b^3 - 2*a^15*b^3 - 5*a^16*b^3 - 3*a^18*b^3 - 3*a^20*b^3 - 3*a^5*b^4 - 5*a^6*b^4 - 6*a^7*b^4 - 8*a^8*b^4 - 4*a^9*b^4 - 11*a^10*b^4 - 7*a^11*b^4 - 23*a^12*b^4 - 7*a^13*b^4 - 11*a^14*b^4 - 4*a^15*b^4 - 8*a^16*b^4 - 6*a^17*b^4 - 5*a^18*b^4 - 3*a^19*b^4 - 3*a^4*b^5 - 3*a^6*b^5 - 5*a^8*b^5 - 2*a^9*b^5 - 8*a^10*b^5 - 2*a^11*b^5 - 3*a^12*b^5 - 2*a^13*b^5 - 5*a^14*b^5 - 2*a^15*b^5 - a^16*b^5 - 2*a^4*b^6 - 5*a^6*b^6 - 6*a^8*b^6 - a^9*b^6 - 4*a^10*b^6 - 3*a^11*b^6 - 6*a^12*b^6 - 3*a^13*b^6 - 2*a^14*b^6 - a^15*b^6 - a^16*b^6 - 3*a^4*b^7 - 3*a^6*b^7 - 4*a^8*b^7 - 2*a^9*b^7 - 6*a^10*b^7 - 2*a^11*b^7 - a^12*b^7 - 2*a^13*b^7 - 3*a^14*b^7 - 2*a^15*b^7 - 2*b^8 - 5*a^2*b^8 - 3*a^4*b^8 - 3*a^5*b^8 - 6*a^6*b^8 - 6*a^7*b^8 - 5*a^8*b^8 - 4*a^9*b^8 - 2*a^10*b^8 - 4*a^11*b^8 - 4*a^12*b^8 - 3*a^13*b^8 - a^14*b^8
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem g2_0 (a b : S) :
    G 2 0 6 a b = 2*p2_0 a b + 8*k2_0 a b := by
  unfold G p2_0 k2_0
  ring
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem pc2_0 (a b : S) :
    p2_0 (a^2) (b^2) - (p2_0 a b)^2 = 2*q2_0 a b + 4*l2_0 a b := by
  unfold p2_0 q2_0 l2_0
  ring
variable {W : Type*} [CommRing W] [IsDomain W] [CharZero W]
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem pmod2_0 (t w : K) :
    p2_0 t w = (1+t)^4*(H3.Universal.R t w)^2 := by
  unfold p2_0 H3.Universal.R
  grind only
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
omit [CharP K 2] in
private theorem qmod2_0 (t w : K) :
    q2_0 t w = H3.Universal.Q2_0 t w := by
  unfold q2_0 H3.Universal.Q2_0
  ring
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
theorem residue2_0 (ρ : W →+* K) (σ : W →+* W) (a b : W)
    (ha : σ a = a^2) (hb : σ b = b^2) (ht : ρ a ≠ 1)
    (hg : (8:W) ∣ G 2 0 6 a b) :
    H3.Universal.R (ρ a) (ρ b) = 0 ∧ H3.Universal.Q2_0 (ρ a) (ρ b)=0 := by
  have hc : σ (p2_0 a b) - (p2_0 a b)^2 = 2*q2_0 a b + 4*l2_0 a b := by
    have hmap : σ (p2_0 a b) = p2_0 (σ a) (σ b) := by simp only [p2_0, map_pow, map_add, map_mul, map_ofNat, map_one, map_zero]
    rw [hmap,ha,hb]
    exact pc2_0 a b
  obtain ⟨hp,hq⟩ := extract σ hg (g2_0 a b) hc
  have hpm : ρ (p2_0 a b) = p2_0 (ρ a) (ρ b) := by simp only [p2_0, map_pow, map_add, map_mul, map_ofNat, map_one, map_zero]
  have hqm : ρ (q2_0 a b) = q2_0 (ρ a) (ρ b) := by simp only [q2_0, map_pow, map_add, map_mul, map_ofNat, map_one, map_zero]
  have z := killsEven ρ hp
  have z' := killsEven ρ hq
  rw [hpm,pmod2_0] at z
  rw [hqm,qmod2_0] at z'
  exact ⟨squareForcesR _ _ ht z, z'⟩
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
theorem eliminate2_0 (ρ : W →+* K) (σ : W →+* W) (a b : W)
    (ha : σ a=a^2) (hb : σ b=b^2) (ht : ρ a≠1)
    (hg : (8:W) ∣ G 2 0 6 a b) :
    H3.Universal.E2_0 (ρ a)=0 := by
  obtain ⟨hr,hq⟩ := residue2_0 ρ σ a b ha hb ht hg
  exact H3.Universal.eliminates2_0 _ _ ht hr hq
end Row2_0
section Row2_2
variable {S : Type*} [CommRing S]
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def p2_2 (a b : S) : S := 2*a^4 + 2*a^5 + a^6 + 2*a^7 + 3*a^8 + a^10 + 3*a^12 + 2*a^4*b + 2*a^8*b + a^4*b^2 + 2*a^6*b^2 + a^8*b^2 + 2*a^4*b^3 + 2*a^8*b^3 + 3*b^4 + a^2*b^4 + 3*a^4*b^4 + 2*a^5*b^4 + a^6*b^4 + 2*a^7*b^4 + 2*a^8*b^4
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def q2_2 (a b : S) : S := a^8 + a^10 + a^20 + a^22 + a^24 + a^8*b^2 + a^10*b^2 + a^12*b^2 + a^16*b^2 + a^18*b^2 + a^20*b^2 + a^6*b^4 + a^10*b^4 + a^14*b^4 + a^18*b^4 + a^4*b^6 + a^6*b^6 + a^8*b^6 + a^12*b^6 + a^14*b^6 + a^16*b^6 + b^8 + a^2*b^8 + a^4*b^8 + a^14*b^8 + a^16*b^8
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def k2_2 (a b : S) : S := 4*a^5 + 8*a^6 + 15*a^7 + 18*a^8 + 18*a^9 + 13*a^10 + 7*a^11 + a^12 - 3*a^4*b - 5*a^6*b - 3*a^8*b - 4*a^4*b^2 - 8*a^6*b^2 - 4*a^8*b^2 - 3*a^4*b^3 - 5*a^6*b^3 - 3*a^8*b^3 + 3*a*b^4 + 6*a^2*b^4 + 10*a^3*b^4 + 11*a^4*b^4 + 11*a^5*b^4 + 7*a^6*b^4 + 4*a^7*b^4
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def l2_2 (a b : S) : S := -a^8 - 2*a^9 - 2*a^10 - 3*a^11 - 5*a^12 - 4*a^13 - 3*a^14 - 4*a^15 - 5*a^16 - 4*a^17 - 3*a^18 - 3*a^19 - 5*a^20 - 2*a^22 - 2*a^24 - 2*a^8*b - 2*a^9*b - a^10*b - 2*a^11*b - 5*a^12*b - 2*a^13*b - 2*a^14*b - 2*a^15*b - 6*a^16*b - a^18*b - 3*a^20*b - 2*a^8*b^2 - a^9*b^2 - 3*a^10*b^2 - 3*a^11*b^2 - 6*a^12*b^2 - 3*a^13*b^2 - 4*a^14*b^2 - a^15*b^2 - 5*a^16*b^2 - 4*a^18*b^2 - 2*a^20*b^2 - 3*a^8*b^3 - 2*a^9*b^3 - 3*a^10*b^3 - 2*a^11*b^3 - 7*a^12*b^3 - 2*a^13*b^3 - 4*a^14*b^3 - 2*a^15*b^3 - 7*a^16*b^3 - a^18*b^3 - 3*a^20*b^3 - 3*a^4*b^4 - 3*a^5*b^4 - 3*a^6*b^4 - 4*a^7*b^4 - 10*a^8*b^4 - 6*a^9*b^4 - 9*a^10*b^4 - 7*a^11*b^4 - 21*a^12*b^4 - 7*a^13*b^4 - 9*a^14*b^4 - 6*a^15*b^4 - 10*a^16*b^4 - 4*a^17*b^4 - 3*a^18*b^4 - 3*a^19*b^4 - 3*a^20*b^4 - 3*a^4*b^5 - a^6*b^5 - 7*a^8*b^5 - 2*a^9*b^5 - 4*a^10*b^5 - 2*a^11*b^5 - 7*a^12*b^5 - 2*a^13*b^5 - 3*a^14*b^5 - 2*a^15*b^5 - 3*a^16*b^5 - 2*a^4*b^6 - 4*a^6*b^6 - 5*a^8*b^6 - a^9*b^6 - 4*a^10*b^6 - 3*a^11*b^6 - 6*a^12*b^6 - 3*a^13*b^6 - 3*a^14*b^6 - a^15*b^6 - 2*a^16*b^6 - 3*a^4*b^7 - a^6*b^7 - 6*a^8*b^7 - 2*a^9*b^7 - 2*a^10*b^7 - 2*a^11*b^7 - 5*a^12*b^7 - 2*a^13*b^7 - a^14*b^7 - 2*a^15*b^7 - 2*a^16*b^7 - 2*b^8 - 2*a^2*b^8 - 5*a^4*b^8 - 3*a^5*b^8 - 3*a^6*b^8 - 4*a^7*b^8 - 5*a^8*b^8 - 4*a^9*b^8 - 3*a^10*b^8 - 4*a^11*b^8 - 5*a^12*b^8 - 3*a^13*b^8 - 2*a^14*b^8 - 2*a^15*b^8 - a^16*b^8
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem g2_2 (a b : S) :
    G 2 2 6 a b = 2*p2_2 a b + 8*k2_2 a b := by
  unfold G p2_2 k2_2
  ring
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem pc2_2 (a b : S) :
    p2_2 (a^2) (b^2) - (p2_2 a b)^2 = 2*q2_2 a b + 4*l2_2 a b := by
  unfold p2_2 q2_2 l2_2
  ring
variable {W : Type*} [CommRing W] [IsDomain W] [CharZero W]
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem pmod2_2 (t w : K) :
    p2_2 t w = (1+t)^4*(H3.Universal.R t w)^2 := by
  unfold p2_2 H3.Universal.R
  grind only
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
omit [CharP K 2] in
private theorem qmod2_2 (t w : K) :
    q2_2 t w = H3.Universal.Q2_2 t w := by
  unfold q2_2 H3.Universal.Q2_2
  ring
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
theorem residue2_2 (ρ : W →+* K) (σ : W →+* W) (a b : W)
    (ha : σ a = a^2) (hb : σ b = b^2) (ht : ρ a ≠ 1)
    (hg : (8:W) ∣ G 2 2 6 a b) :
    H3.Universal.R (ρ a) (ρ b) = 0 ∧ H3.Universal.Q2_2 (ρ a) (ρ b)=0 := by
  have hc : σ (p2_2 a b) - (p2_2 a b)^2 = 2*q2_2 a b + 4*l2_2 a b := by
    have hmap : σ (p2_2 a b) = p2_2 (σ a) (σ b) := by simp only [p2_2, map_pow, map_add, map_mul, map_ofNat, map_one, map_zero]
    rw [hmap,ha,hb]
    exact pc2_2 a b
  obtain ⟨hp,hq⟩ := extract σ hg (g2_2 a b) hc
  have hpm : ρ (p2_2 a b) = p2_2 (ρ a) (ρ b) := by simp only [p2_2, map_pow, map_add, map_mul, map_ofNat, map_one, map_zero]
  have hqm : ρ (q2_2 a b) = q2_2 (ρ a) (ρ b) := by simp only [q2_2, map_pow, map_add, map_mul, map_ofNat, map_one, map_zero]
  have z := killsEven ρ hp
  have z' := killsEven ρ hq
  rw [hpm,pmod2_2] at z
  rw [hqm,qmod2_2] at z'
  exact ⟨squareForcesR _ _ ht z, z'⟩
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
theorem eliminate2_2 (ρ : W →+* K) (σ : W →+* W) (a b : W)
    (ha : σ a=a^2) (hb : σ b=b^2) (ht : ρ a≠1)
    (hg : (8:W) ∣ G 2 2 6 a b) :
    H3.Universal.E2_2 (ρ a)=0 := by
  obtain ⟨hr,hq⟩ := residue2_2 ρ σ a b ha hb ht hg
  exact H3.Universal.eliminates2_2 _ _ ht hr hq
end Row2_2
section Row6_0
variable {S : Type*} [CommRing S]
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def p6_0 (a b : S) : S := 2*a^5 + a^6 + 2*a^7 + 3*a^8 + a^10 + a^12 + 2*a^4*b + 2*a^8*b + a^4*b^2 + 2*a^6*b^2 + a^8*b^2 + 2*a^4*b^3 + 2*a^8*b^3 + b^4 + a^2*b^4 + 3*a^4*b^4 + 2*a^5*b^4 + a^6*b^4 + 2*a^7*b^4
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def q6_0 (a b : S) : S := a^10 + a^20 + a^22 + a^8*b^2 + a^10*b^2 + a^12*b^2 + a^16*b^2 + a^18*b^2 + a^20*b^2 + a^6*b^4 + a^10*b^4 + a^14*b^4 + a^18*b^4 + a^4*b^6 + a^6*b^6 + a^8*b^6 + a^12*b^6 + a^14*b^6 + a^16*b^6 + a^2*b^8 + a^4*b^8 + a^14*b^8
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def k6_0 (a b : S) : S := -2*a^5 - 3*a^6 - 7*a^7 - 9*a^8 - 8*a^9 - 6*a^10 - 3*a^11 - a^12 + a^4*b + 3*a^6*b + a^8*b + 2*a^4*b^2 + 4*a^6*b^2 + 2*a^8*b^2 + a^4*b^3 + 3*a^6*b^3 + a^8*b^3 + a*b^4 + a^2*b^4 - 2*a^4*b^4 - 3*a^5*b^4 - 2*a^6*b^4 - 2*a^7*b^4
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def l6_0 (a b : S) : S := -a^10 - a^11 - 2*a^12 - 4*a^13 - 2*a^14 - 4*a^15 - 2*a^16 - 2*a^17 - 2*a^18 - a^19 - 2*a^20 - a^22 - 2*a^9*b - a^10*b - 2*a^11*b - 3*a^12*b - 2*a^13*b - 2*a^14*b - 2*a^15*b - 4*a^16*b - a^18*b - a^20*b - a^8*b^2 - a^9*b^2 - a^10*b^2 - 3*a^11*b^2 - 5*a^12*b^2 - 3*a^13*b^2 - 4*a^14*b^2 - a^15*b^2 - 4*a^16*b^2 - 2*a^18*b^2 - a^20*b^2 - a^8*b^3 - 2*a^9*b^3 - 3*a^10*b^3 - 2*a^11*b^3 - 5*a^12*b^3 - 2*a^13*b^3 - 4*a^14*b^3 - 2*a^15*b^3 - 5*a^16*b^3 - a^18*b^3 - a^20*b^3 - a^5*b^4 - a^6*b^4 - 2*a^7*b^4 - 4*a^8*b^4 - 4*a^9*b^4 - 7*a^10*b^4 - 5*a^11*b^4 - 15*a^12*b^4 - 5*a^13*b^4 - 7*a^14*b^4 - 4*a^15*b^4 - 4*a^16*b^4 - 2*a^17*b^4 - a^18*b^4 - a^19*b^4 - a^4*b^5 - a^6*b^5 - 5*a^8*b^5 - 2*a^9*b^5 - 4*a^10*b^5 - 2*a^11*b^5 - 5*a^12*b^5 - 2*a^13*b^5 - 3*a^14*b^5 - 2*a^15*b^5 - a^16*b^5 - a^4*b^6 - 2*a^6*b^6 - 4*a^8*b^6 - a^9*b^6 - 4*a^10*b^6 - 3*a^11*b^6 - 5*a^12*b^6 - 3*a^13*b^6 - a^14*b^6 - a^15*b^6 - a^16*b^6 - a^4*b^7 - a^6*b^7 - 4*a^8*b^7 - 2*a^9*b^7 - 2*a^10*b^7 - 2*a^11*b^7 - 3*a^12*b^7 - 2*a^13*b^7 - a^14*b^7 - 2*a^15*b^7 - a^2*b^8 - 2*a^4*b^8 - a^5*b^8 - 2*a^6*b^8 - 2*a^7*b^8 - 2*a^8*b^8 - 4*a^9*b^8 - 2*a^10*b^8 - 4*a^11*b^8 - 2*a^12*b^8 - a^13*b^8 - a^14*b^8
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem g6_0 (a b : S) :
    G 6 0 2 a b = 2*p6_0 a b + 8*k6_0 a b := by
  unfold G p6_0 k6_0
  ring
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem pc6_0 (a b : S) :
    p6_0 (a^2) (b^2) - (p6_0 a b)^2 = 2*q6_0 a b + 4*l6_0 a b := by
  unfold p6_0 q6_0 l6_0
  ring
variable {W : Type*} [CommRing W] [IsDomain W] [CharZero W]
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem pmod6_0 (t w : K) :
    p6_0 t w = (1+t)^4*(H3.Universal.R t w)^2 := by
  unfold p6_0 H3.Universal.R
  grind only
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
omit [CharP K 2] in
private theorem qmod6_0 (t w : K) :
    q6_0 t w = H3.Universal.Q6_0 t w := by
  unfold q6_0 H3.Universal.Q6_0
  ring
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
theorem residue6_0 (ρ : W →+* K) (σ : W →+* W) (a b : W)
    (ha : σ a = a^2) (hb : σ b = b^2) (ht : ρ a ≠ 1)
    (hg : (8:W) ∣ G 6 0 2 a b) :
    H3.Universal.R (ρ a) (ρ b) = 0 ∧ H3.Universal.Q6_0 (ρ a) (ρ b)=0 := by
  have hc : σ (p6_0 a b) - (p6_0 a b)^2 = 2*q6_0 a b + 4*l6_0 a b := by
    have hmap : σ (p6_0 a b) = p6_0 (σ a) (σ b) := by simp only [p6_0, map_pow, map_add, map_mul, map_ofNat, map_one, map_zero]
    rw [hmap,ha,hb]
    exact pc6_0 a b
  obtain ⟨hp,hq⟩ := extract σ hg (g6_0 a b) hc
  have hpm : ρ (p6_0 a b) = p6_0 (ρ a) (ρ b) := by simp only [p6_0, map_pow, map_add, map_mul, map_ofNat, map_one, map_zero]
  have hqm : ρ (q6_0 a b) = q6_0 (ρ a) (ρ b) := by simp only [q6_0, map_pow, map_add, map_mul, map_ofNat, map_one, map_zero]
  have z := killsEven ρ hp
  have z' := killsEven ρ hq
  rw [hpm,pmod6_0] at z
  rw [hqm,qmod6_0] at z'
  exact ⟨squareForcesR _ _ ht z, z'⟩
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
theorem eliminate6_0 (ρ : W →+* K) (σ : W →+* W) (a b : W)
    (ha : σ a=a^2) (hb : σ b=b^2) (ht : ρ a≠1)
    (hg : (8:W) ∣ G 6 0 2 a b) :
    H3.Universal.E6_0 (ρ a)=0 := by
  obtain ⟨hr,hq⟩ := residue6_0 ρ σ a b ha hb ht hg
  exact H3.Universal.eliminates6_0 _ _ ht hr hq
end Row6_0
section Row6_2
variable {S : Type*} [CommRing S]
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def p6_2 (a b : S) : S := 2*a^4 + 2*a^5 + 3*a^6 + 2*a^7 + a^8 + 3*a^10 + a^12 + 2*a^4*b + 2*a^8*b + a^4*b^2 + 2*a^6*b^2 + a^8*b^2 + 2*a^4*b^3 + 2*a^8*b^3 + b^4 + 3*a^2*b^4 + a^4*b^4 + 2*a^5*b^4 + 3*a^6*b^4 + 2*a^7*b^4 + 2*a^8*b^4
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def q6_2 (a b : S) : S := a^8 + a^10 + a^12 + a^16 + a^22 + a^8*b^2 + a^10*b^2 + a^12*b^2 + a^16*b^2 + a^18*b^2 + a^20*b^2 + a^6*b^4 + a^10*b^4 + a^14*b^4 + a^18*b^4 + a^4*b^6 + a^6*b^6 + a^8*b^6 + a^12*b^6 + a^14*b^6 + a^16*b^6 + a^2*b^8 + a^8*b^8 + a^12*b^8 + a^14*b^8 + a^16*b^8
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def k6_2 (a b : S) : S := -a^4 - 4*a^5 - 7*a^6 - 11*a^7 - 12*a^8 - 10*a^9 - 7*a^10 - 3*a^11 - a^12 + a^4*b + 3*a^6*b + a^8*b + 2*a^4*b^2 + 4*a^6*b^2 + 2*a^8*b^2 + a^4*b^3 + 3*a^6*b^3 + a^8*b^3 - b^4 - 3*a*b^4 - 7*a^2*b^4 - 10*a^3*b^4 - 12*a^4*b^4 - 11*a^5*b^4 - 7*a^6*b^4 - 4*a^7*b^4 - a^8*b^4
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private def l6_2 (a b : S) : S := -a^8 - 2*a^9 - 4*a^10 - 5*a^11 - 5*a^12 - 4*a^13 - 5*a^14 - 4*a^15 - 6*a^16 - 4*a^17 - 3*a^18 - a^19 - 2*a^20 - 2*a^22 - 2*a^8*b - 2*a^9*b - 3*a^10*b - 2*a^11*b - 3*a^12*b - 2*a^13*b - 6*a^14*b - 2*a^15*b - 2*a^16*b - 3*a^18*b - a^20*b - 2*a^8*b^2 - a^9*b^2 - 4*a^10*b^2 - 3*a^11*b^2 - 7*a^12*b^2 - 3*a^13*b^2 - 4*a^14*b^2 - a^15*b^2 - 5*a^16*b^2 - 3*a^18*b^2 - a^20*b^2 - 3*a^8*b^3 - 2*a^9*b^3 - 5*a^10*b^3 - 2*a^11*b^3 - 5*a^12*b^3 - 2*a^13*b^3 - 8*a^14*b^3 - 2*a^15*b^3 - 3*a^16*b^3 - 3*a^18*b^3 - a^20*b^3 - a^4*b^4 - a^5*b^4 - 5*a^6*b^4 - 4*a^7*b^4 - 8*a^8*b^4 - 6*a^9*b^4 - 11*a^10*b^4 - 9*a^11*b^4 - 21*a^12*b^4 - 9*a^13*b^4 - 11*a^14*b^4 - 6*a^15*b^4 - 8*a^16*b^4 - 4*a^17*b^4 - 5*a^18*b^4 - a^19*b^4 - a^20*b^4 - a^4*b^5 - 3*a^6*b^5 - 3*a^8*b^5 - 2*a^9*b^5 - 8*a^10*b^5 - 2*a^11*b^5 - 5*a^12*b^5 - 2*a^13*b^5 - 5*a^14*b^5 - 2*a^15*b^5 - 3*a^16*b^5 - a^4*b^6 - 3*a^6*b^6 - 5*a^8*b^6 - a^9*b^6 - 4*a^10*b^6 - 3*a^11*b^6 - 7*a^12*b^6 - 3*a^13*b^6 - 4*a^14*b^6 - a^15*b^6 - 2*a^16*b^6 - a^4*b^7 - 3*a^6*b^7 - 2*a^8*b^7 - 2*a^9*b^7 - 6*a^10*b^7 - 2*a^11*b^7 - 3*a^12*b^7 - 2*a^13*b^7 - 3*a^14*b^7 - 2*a^15*b^7 - 2*a^16*b^7 - 2*a^2*b^8 - 2*a^4*b^8 - a^5*b^8 - 3*a^6*b^8 - 4*a^7*b^8 - 6*a^8*b^8 - 4*a^9*b^8 - 5*a^10*b^8 - 4*a^11*b^8 - 5*a^12*b^8 - 5*a^13*b^8 - 4*a^14*b^8 - 2*a^15*b^8 - a^16*b^8
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem g6_2 (a b : S) :
    G 6 2 2 a b = 2*p6_2 a b + 8*k6_2 a b := by
  unfold G p6_2 k6_2
  ring
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem pc6_2 (a b : S) :
    p6_2 (a^2) (b^2) - (p6_2 a b)^2 = 2*q6_2 a b + 4*l6_2 a b := by
  unfold p6_2 q6_2 l6_2
  ring
variable {W : Type*} [CommRing W] [IsDomain W] [CharZero W]
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
private theorem pmod6_2 (t w : K) :
    p6_2 t w = (1+t)^4*(H3.Universal.R t w)^2 := by
  unfold p6_2 H3.Universal.R
  grind only
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
omit [CharP K 2] in
private theorem qmod6_2 (t w : K) :
    q6_2 t w = H3.Universal.Q6_2 t w := by
  unfold q6_2 H3.Universal.Q6_2
  ring
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
theorem residue6_2 (ρ : W →+* K) (σ : W →+* W) (a b : W)
    (ha : σ a = a^2) (hb : σ b = b^2) (ht : ρ a ≠ 1)
    (hg : (8:W) ∣ G 6 2 2 a b) :
    H3.Universal.R (ρ a) (ρ b) = 0 ∧ H3.Universal.Q6_2 (ρ a) (ρ b)=0 := by
  have hc : σ (p6_2 a b) - (p6_2 a b)^2 = 2*q6_2 a b + 4*l6_2 a b := by
    have hmap : σ (p6_2 a b) = p6_2 (σ a) (σ b) := by simp only [p6_2, map_pow, map_add, map_mul, map_ofNat, map_one, map_zero]
    rw [hmap,ha,hb]
    exact pc6_2 a b
  obtain ⟨hp,hq⟩ := extract σ hg (g6_2 a b) hc
  have hpm : ρ (p6_2 a b) = p6_2 (ρ a) (ρ b) := by simp only [p6_2, map_pow, map_add, map_mul, map_ofNat, map_one, map_zero]
  have hqm : ρ (q6_2 a b) = q6_2 (ρ a) (ρ b) := by simp only [q6_2, map_pow, map_add, map_mul, map_ofNat, map_one, map_zero]
  have z := killsEven ρ hp
  have z' := killsEven ρ hq
  rw [hpm,pmod6_2] at z
  rw [hqm,qmod6_2] at z'
  exact ⟨squareForcesR _ _ ht z, z'⟩
set_option maxHeartbeats 5000000 in set_option maxRecDepth 18000 in
theorem eliminate6_2 (ρ : W →+* K) (σ : W →+* W) (a b : W)
    (ha : σ a=a^2) (hb : σ b=b^2) (ht : ρ a≠1)
    (hg : (8:W) ∣ G 6 2 2 a b) :
    H3.Universal.E6_2 (ρ a)=0 := by
  obtain ⟨hr,hq⟩ := residue6_2 ρ σ a b ha hb ht hg
  exact H3.Universal.eliminates6_2 _ _ ht hr hq
end Row6_2
end H3.Carry
end

/- Proof module: H3Scaling. -/
section
namespace H3.Scaling
variable {C : Type*} [CommRing C]
set_option maxHeartbeats 600000 in
theorem denominatorCleared (n h c a b x r s : C)
    (hx : x*(1+a^2)=a^2+h*(1+a^2))
    (hr : a^4*(1+b)^4*r = b^4*(1+a)^4)
    (hs : (1+b)^4*s = (1+a)^4)
    (he : r*(x^2-n*x+c)+s*((x+1)^2-n*(x+1)+c)-(1-n+c)=0) :
    H3.Carry.G n h c a b=0 := by
  let J := 1+a^2
  let A := x^2-n*x+c
  let B := (x+1)^2-n*(x+1)+c
  change x*J=a^2+h*J at hx
  have hh : a^2+h*J+J=(x+1)*J := by rw [←hx]; ring
  have hz (z : C) : (z*J)^2-n*(z*J)*J+c*J^2 = (z^2-n*z+c)*J^2 := by ring
  change r*A+s*B-(1-n+c)=0 at he
  unfold H3.Carry.G
  change (1+a)^4 * (b^4*((a^2+h*J)^2-n*(a^2+h*J)*J+c*J^2)+
    a^4*((a^2+h*J+J)^2-n*(a^2+h*J+J)*J+c*J^2)) -
    a^4*(1+b)^4*J^2*(1-n+c)=0
  rw [hh,← hx,hz,hz]
  change (1+a)^4*(b^4*(A*J^2)+a^4*(B*J^2)) - a^4*(1+b)^4*J^2*(1-n+c)=0
  calc
    _ = (b^4*(1+a)^4)*A*J^2+a^4*((1+a)^4)*B*J^2-
       a^4*(1+b)^4*J^2*(1-n+c) := by ring
    _ = a^4*(1+b)^4*J^2*(r*A+s*B-(1-n+c)) := by rw [←hr,←hs];ring
    _ = 0 := by rw [he,mul_zero]
set_option maxHeartbeats 600000 in
theorem expandEven (L : ℕ) (n c x : C)
    (he : (x^(L+2)+(x+1)^(L+2)-1)
            - n*(x^(L+1)+(x+1)^(L+1)-1)
            + c*(x^L+(x+1)^L-1) = 0) :
    x^L*(x^2-n*x+c) + (x+1)^L*((x+1)^2-n*(x+1)+c) - (1-n+c)=0 := by
  rw [pow_add,pow_add,pow_add,pow_add] at he
  linear_combination he
end H3.Scaling
end

/- Proof module: H3Normalize. -/
section
namespace H3.Normalize
variable {K : Type*} [Field K] [CharP K 2]
variable {C : Type*} [CommRing C]
set_option maxHeartbeats 600000 in
theorem baseIdentities (k : ℕ) (t w x : K)
    (hx : x*(1+t)^2=t^2) (hw : w=t^(2*k+1)) (hW : 1+w=(1+t)^(2*k+1)) :
    t*(1+w)*x^k=w*(1+t) ∧ (1+w)*(1+x)^k=1+t := by
  have h1 : (1+t)^2*(1+x)=1 := by
    calc
      _ = (1+t)^2+x*(1+t)^2 := by ring
      _ = 1 := by rw [hx]; grind only
  constructor
  · calc
      _ = (1+t)*t*((1+t)^2*x)^k := by rw [hW,pow_succ,pow_mul,mul_pow]; ring
      _ = (1+t)*t*(t^2)^k := by rw [mul_comm ((1+t)^2) x,hx]
      _ = _ := by rw [hw,pow_succ t (2*k),pow_mul t 2 k]; ring
  · calc
      _ = (1+t)*((1+t)^2*(1+x))^k := by rw [hW,pow_succ,pow_mul,mul_pow]; ring
      _ = _ := by rw [h1,one_pow,mul_one]
set_option maxHeartbeats 600000 in
omit [CharP K 2] in
theorem fourthOfReduction (ρ : C →+* K)
    (ker2 : ∀ x y : C, ρ x = ρ y → (2:C) ∣ x-y)
    (zero8 : (8:C)=0) {x y : C} (h : ρ x=ρ y) : x^4=y^4 := by
  obtain ⟨z,hz⟩ := ker2 x y h
  have heq : x=y+2*z := by rw [←hz];ring
  rw [heq]
  calc
    _ = y^4+8*(y^3*z+3*y^2*z^2+4*y*z^3+2*z^4) := by ring
    _ = y^4 := by rw [zero8,zero_mul,add_zero]
set_option maxHeartbeats 600000 in
theorem powers (ρ : C →+* K) (ker2 : ∀ x y : C, ρ x=ρ y → (2:C) ∣ x-y)
    (zero8 : (8:C)=0) (k : ℕ) (a b x : C)
    (hx : ρ x*(1+ρ a)^2=(ρ a)^2)
    (hw : ρ b=(ρ a)^(2*k+1)) (hW : 1+ρ b=(1+ρ a)^(2*k+1)) :
    a^4*(1+b)^4*x^(4*k)=b^4*(1+a)^4 ∧
    (1+b)^4*(1+x)^(4*k)=(1+a)^4 := by
  obtain ⟨hr,hs⟩ := baseIdentities k _ _ _ hx hw hW
  have hr' : ρ (a*(1+b)*x^k) = ρ (b*(1+a)) := by simpa using hr
  have hs' : ρ ((1+b)*(1+x)^k) = ρ (1+a) := by simpa using hs
  have pr := fourthOfReduction ρ ker2 zero8 hr'
  have ps := fourthOfReduction ρ ker2 zero8 hs'
  have lift (y : C) : (y^k)^4 = y^(4*k) := by rw [←pow_mul,Nat.mul_comm k 4]
  exact ⟨by simpa only [mul_pow,lift] using pr, by simpa only [mul_pow,lift] using ps⟩
set_option maxHeartbeats 600000 in
theorem evenToG (ρ : C →+* K) (ker2 : ∀ x y : C, ρ x=ρ y → (2:C) ∣ x-y)
    (zero8 : (8:C)=0) (k : ℕ) (n h c a b x : C)
    (ht : ρ x*(1+ρ a)^2=(ρ a)^2)
    (hw : ρ b=(ρ a)^(2*k+1)) (hW : 1+ρ b=(1+ρ a)^(2*k+1))
    (hx : x*(1+a^2)=a^2+h*(1+a^2))
    (he : (x^(4*k+2)+(x+1)^(4*k+2)-1)-
          n*(x^(4*k+1)+(x+1)^(4*k+1)-1)+
          c*(x^(4*k)+(x+1)^(4*k)-1)=0) : H3.Carry.G n h c a b = 0 := by
  obtain ⟨hr,hs⟩ := powers ρ ker2 zero8 k a b x ht hw hW
  apply H3.Scaling.denominatorCleared n h c a b x (x^(4*k)) ((x+1)^(4*k)) hx hr
  · simpa only [add_comm (1:C) x] using hs
  · exact H3.Scaling.expandEven _ _ _ _ he
end H3.Normalize
end

/- Proof module: H3Even. -/
section
namespace H3.Even
open H2Bernoulli
variable {C : Type*} [CommRing C]
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 1000000 in
private theorem shiftedPowers (eight : (8:C)=0) (x y : C) (hc : (4:C) ∣ x-y) (s : ℕ) :
    x^(2*s)=y^(2*s) ∧ 2*x^(2*s+1)=2*y^(2*s+1) := by
  obtain ⟨z,hz⟩ := hc
  have heq : x=y+4*z := by rw [←hz]; ring
  have h2 : 2*x=2*y := by
    rw [heq]
    calc
      _ = 2*y+8*z := by ring
      _ = _ := by rw [eight,zero_mul,add_zero]
  have hsq : x^2=y^2 := by
    rw [heq]
    calc
      _ = y^2+8*(y*z+2*z^2) := by ring
      _ = _ := by rw [eight,zero_mul,add_zero]
  have hh : x^(2*s)=y^(2*s) := by rw [pow_mul,pow_mul,hsq]
  exact ⟨hh, by rw [pow_succ,pow_succ,hh];linear_combination (y^(2*s))*h2⟩
set_option maxHeartbeats 1000000 in
theorem invariant (ρ : TwoLocal →+* C) (eight : (8:C)=0) (k : ℕ)
    (hn : 3≤4*k+2) (x y : C) (hc : (4:C) ∣ x-y) :
    H3.Dup.centered ρ (4*k+2) x=H3.Dup.centered ρ (4*k+2) y := by
  let n := 4*k+2
  have ha : (4:C) ∣ (x+1)-(y+1) := by simpa only [add_sub_add_right_eq_sub] using hc
  have hx0 := (shiftedPowers eight x y hc (2*k+1)).1
  have hy0 := (shiftedPowers eight (x+1) (y+1) ha (2*k+1)).1
  have hx1 := (shiftedPowers eight x y hc (2*k)).2
  have hy1 := (shiftedPowers eight (x+1) (y+1) ha (2*k)).2
  have hx2 := (shiftedPowers eight x y hc (2*k)).1
  have hy2 := (shiftedPowers eight (x+1) (y+1) ha (2*k)).1
  have e0 : 2*(2*k+1)=n := by dsimp [n];omega
  have e1 : 2*(2*k)+1=n-1 := by dsimp [n];omega
  have e2 : 2*(2*k)=n-2 := by dsimp [n];omega
  rw [e0] at hx0 hy0
  rw [e1] at hx1 hy1
  rw [e2] at hx2 hy2
  change H3.Dup.centered ρ n x=H3.Dup.centered ρ n y
  rw [H3.Dup.modEight ρ eight n hn x,H3.Dup.modEight ρ eight n hn y,hx0,hy0,hx2,hy2]
  have cn : (n:C)=2*(2*(k:C)+1) := by dsimp [n]; push_cast;ring
  rw [cn]
  linear_combination -(2*(k:C)+1)*(hx1+hy1)
set_option maxHeartbeats 1000000 in
theorem toG (ι : TwoLocal →+* C) (ρ : C →+* K)
    (ker2 : ∀ x y : C, ρ x=ρ y → (2:C) ∣ x-y) (eight : (8:C)=0)
    (k : ℕ) (hn : 3≤4*k+2) (h a b x y : C)
    (ht : ρ x*(1+ρ a)^2=(ρ a)^2)
    (hw : ρ b=(ρ a)^(2*k+1)) (hW : 1+ρ b=(1+ρ a)^(2*k+1))
    (hx : x*(1+a^2)=a^2+h*(1+a^2))
    (hxy : (4:C) ∣ x-y) (hy : H3.Dup.centered ι (4*k+2) y=0) :
    H3.Carry.G ((4*k+2:ℕ):C) h (3*((4*k+2:ℕ):C)*(((4*k+2:ℕ):C)-1)) a b = 0 := by
  have he := (invariant ι eight k hn x y hxy).trans hy
  rw [H3.Dup.modEight ι eight _ hn] at he
  apply H3.Normalize.evenToG ρ ker2 eight k _ _ _ a b x ht hw hW hx
  have h₁ : 4*k+2-1=4*k+1 := by omega
  have h₂ : 4*k+2-2=4*k := by omega
  simpa only [h₁,h₂] using he
set_option maxHeartbeats 1000000 in
private theorem natResidue (eight : (8:C)=0) (n : ℕ) : (n:C)=((n%8:ℕ):C) := by
  have h := Nat.mod_add_div n 8
  have he := congrArg (fun v : ℕ => (v:C)) h
  push_cast at he
  rw [eight,zero_mul,add_zero] at he
  exact he.symm
set_option maxHeartbeats 1000000 in
private theorem transferG {W : Type*} [CommRing W] (π : W →+* C) (n h c a b : W) :
    π (H3.Carry.G n h c a b)=H3.Carry.G (π n) (π h) (π c) (π a) (π b) := by
  simp [H3.Carry.G]
variable {W : Type*} [CommRing W] [IsDomain W] [CharZero W]
set_option maxHeartbeats 1000000 in
theorem eliminate2_0 (ι : TwoLocal →+* C) (π : W →+* C) (ρ : C →+* K) (σ : W →+* W)
    (ker8 : ∀ z : W, π z=0 → (8:W) ∣ z)
    (ker2 : ∀ x y : C, ρ x=ρ y → (2:C) ∣ x-y) (eight : (8:C)=0)
    (k : ℕ) (hn : 3≤4*k+2) (hr : (4*k+2)%8=2) (A B : W) (x y : C)
    (hsA : σ A=A^2) (hsB : σ B=B^2) (hA : ρ (π A)≠1)
    (ht : ρ x*(1+ρ (π A))^2=(ρ (π A))^2)
    (hw : ρ (π B)=(ρ (π A))^(2*k+1))
    (hW : 1+ρ (π B)=(1+ρ (π A))^(2*k+1))
    (hx : x*(1+(π A)^2)=(π A)^2+0*(1+(π A)^2))
    (hxy : (4:C) ∣ x-y) (hy : H3.Dup.centered ι (4*k+2) y=0) :
    H3.Universal.E2_0 (ρ (π A))=0 := by
  apply H3.Carry.eliminate2_0 (ρ.comp π) σ A B hsA hsB hA
  apply ker8
  rw [transferG]
  have hg := toG ι ρ ker2 eight k hn 0 (π A) (π B) x y ht hw hW hx hxy hy
  have hres := natResidue eight (4*k+2)
  rw [hr] at hres
  norm_num only [Nat.cast_ofNat] at hres
  rw [hres] at hg
  have cc : 3*(2:C)*(2-1)=6 := by ring
  rw [cc] at hg
  simpa only [map_ofNat,map_zero] using hg
set_option maxHeartbeats 1000000 in
theorem eliminate2_2 (ι : TwoLocal →+* C) (π : W →+* C) (ρ : C →+* K) (σ : W →+* W)
    (ker8 : ∀ z : W, π z=0 → (8:W) ∣ z)
    (ker2 : ∀ x y : C, ρ x=ρ y → (2:C) ∣ x-y) (eight : (8:C)=0)
    (k : ℕ) (hn : 3≤4*k+2) (hr : (4*k+2)%8=2) (A B : W) (x y : C)
    (hsA : σ A=A^2) (hsB : σ B=B^2) (hA : ρ (π A)≠1)
    (ht : ρ x*(1+ρ (π A))^2=(ρ (π A))^2)
    (hw : ρ (π B)=(ρ (π A))^(2*k+1))
    (hW : 1+ρ (π B)=(1+ρ (π A))^(2*k+1))
    (hx : x*(1+(π A)^2)=(π A)^2+2*(1+(π A)^2))
    (hxy : (4:C) ∣ x-y) (hy : H3.Dup.centered ι (4*k+2) y=0) :
    H3.Universal.E2_2 (ρ (π A))=0 := by
  apply H3.Carry.eliminate2_2 (ρ.comp π) σ A B hsA hsB hA
  apply ker8
  rw [transferG]
  have hg := toG ι ρ ker2 eight k hn 2 (π A) (π B) x y ht hw hW hx hxy hy
  have hres := natResidue eight (4*k+2)
  rw [hr] at hres
  norm_num only [Nat.cast_ofNat] at hres
  rw [hres] at hg
  have cc : 3*(2:C)*(2-1)=6 := by ring
  rw [cc] at hg
  simpa only [map_ofNat,map_zero] using hg
set_option maxHeartbeats 1000000 in
theorem eliminate6_0 (ι : TwoLocal →+* C) (π : W →+* C) (ρ : C →+* K) (σ : W →+* W)
    (ker8 : ∀ z : W, π z=0 → (8:W) ∣ z)
    (ker2 : ∀ x y : C, ρ x=ρ y → (2:C) ∣ x-y) (eight : (8:C)=0)
    (k : ℕ) (hn : 3≤4*k+2) (hr : (4*k+2)%8=6) (A B : W) (x y : C)
    (hsA : σ A=A^2) (hsB : σ B=B^2) (hA : ρ (π A)≠1)
    (ht : ρ x*(1+ρ (π A))^2=(ρ (π A))^2)
    (hw : ρ (π B)=(ρ (π A))^(2*k+1))
    (hW : 1+ρ (π B)=(1+ρ (π A))^(2*k+1))
    (hx : x*(1+(π A)^2)=(π A)^2+0*(1+(π A)^2))
    (hxy : (4:C) ∣ x-y) (hy : H3.Dup.centered ι (4*k+2) y=0) :
    H3.Universal.E6_0 (ρ (π A))=0 := by
  apply H3.Carry.eliminate6_0 (ρ.comp π) σ A B hsA hsB hA
  apply ker8
  rw [transferG]
  have hg := toG ι ρ ker2 eight k hn 0 (π A) (π B) x y ht hw hW hx hxy hy
  have hres := natResidue eight (4*k+2)
  rw [hr] at hres
  norm_num only [Nat.cast_ofNat] at hres
  rw [hres] at hg
  have cc : 3*(6:C)*(6-1)=2 := by linear_combination 11*eight
  rw [cc] at hg
  simpa only [map_ofNat,map_zero] using hg
set_option maxHeartbeats 1000000 in
theorem eliminate6_2 (ι : TwoLocal →+* C) (π : W →+* C) (ρ : C →+* K) (σ : W →+* W)
    (ker8 : ∀ z : W, π z=0 → (8:W) ∣ z)
    (ker2 : ∀ x y : C, ρ x=ρ y → (2:C) ∣ x-y) (eight : (8:C)=0)
    (k : ℕ) (hn : 3≤4*k+2) (hr : (4*k+2)%8=6) (A B : W) (x y : C)
    (hsA : σ A=A^2) (hsB : σ B=B^2) (hA : ρ (π A)≠1)
    (ht : ρ x*(1+ρ (π A))^2=(ρ (π A))^2)
    (hw : ρ (π B)=(ρ (π A))^(2*k+1))
    (hW : 1+ρ (π B)=(1+ρ (π A))^(2*k+1))
    (hx : x*(1+(π A)^2)=(π A)^2+2*(1+(π A)^2))
    (hxy : (4:C) ∣ x-y) (hy : H3.Dup.centered ι (4*k+2) y=0) :
    H3.Universal.E6_2 (ρ (π A))=0 := by
  apply H3.Carry.eliminate6_2 (ρ.comp π) σ A B hsA hsB hA
  apply ker8
  rw [transferG]
  have hg := toG ι ρ ker2 eight k hn 2 (π A) (π B) x y ht hw hW hx hxy hy
  have hres := natResidue eight (4*k+2)
  rw [hr] at hres
  norm_num only [Nat.cast_ofNat] at hres
  rw [hres] at hg
  have cc : 3*(6:C)*(6-1)=2 := by linear_combination 11*eight
  rw [cc] at hg
  simpa only [map_ofNat,map_zero] using hg
end H3.Even
end

/- Proof module: H3Odd. -/
section
namespace H3.Odd
open H2Bernoulli
variable {C : Type*} [CommRing C]
set_option maxHeartbeats 2000000 in
private theorem twoPow (u v : C) (hu : 2*u=2*v) (k : ℕ) : 2*u^k=2*v^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (2*u^k)*u := by rw [pow_succ];ring
      _ = (2*v^k)*u := by rw [ih]
      _ = v^k*(2*u) := by ring
      _ = v^k*(2*v) := by rw [hu]
      _ = _ := by rw [pow_succ];ring
set_option maxHeartbeats 2000000 in
private theorem congrSq (four : (4:C)=0) {x y : C} (hh : (2:C) ∣ x-y) : x^2=y^2 := by
  obtain ⟨v,hv⟩ := hh
  have hs : x=y+2*v := by rw [←hv]; ring
  rw [hs]
  calc
    _ = y^2+4*(y*v+v^2) := by ring
    _ = _ := by rw [four,zero_mul,add_zero]
set_option maxHeartbeats 2000000 in
theorem evaluation (ι : TwoLocal →+* C) (four : (4:C)=0) (k : ℕ) (x b y : C)
    (hx : x+b=1) (hy : (2:C) ∣ y-x) (hord : x^(2*k+1)=b^(2*k+1)) :
    H3.Dup.centered ι (2*k+3) y =
      (1-((2*k+3:ℕ):C)+(y-x))*x^(2*k+1) := by
  have eight : (8:C)=0 := by linear_combination 2*four
  have hs1 := congrSq four hy
  obtain ⟨z,hz⟩ := hy
  have hx' : b=1-x := by rw [←hx];ring
  have hy' : y=x+2*z := by rw [←hz];ring
  have hz' : (2:C) ∣ (y+1)-b := by
    refine ⟨x+z,?_⟩
    rw [hx',hy'];ring
  have hs2 := congrSq four hz'
  have h22 : 2*y=2*x := by rw [hy'];linear_combination z*four
  have h23 : 2*(y+1)=2*b := by rw [hx',hy'];linear_combination (x+z)*four
  let W := x^(2*k+1)
  have hX : x^(2*(k+1)) = W*x := by
    change x^(2*(k+1))=x^(2*k+1)*x
    rw [←pow_succ];congr 1
  have hB : b^(2*(k+1)) = W*b := by
    rw [show W=b^(2*k+1) from hord,←pow_succ];congr 1
  have e2 : 2*k+2=2*(k+1) := by omega
  have yX : y^(2*k+2)=W*x := by rw [e2,pow_mul,hs1,←pow_mul,hX]
  have yB : (y+1)^(2*k+2)=W*b := by rw [e2,pow_mul,hs2,←pow_mul,hB]
  have hfirst : y^(2*k+3)+(y+1)^(2*k+3)-1 = W*(1+(y-x))-1 := by
    rw [show 2*k+3=(2*k+2)+1 by omega,pow_succ y (2*k+2),pow_succ (y+1) (2*k+2),yX,yB,hx']
    ring
  have hsecond : y^(2*k+2)+(y+1)^(2*k+2)-1 = W-1 := by rw [yX,yB,←mul_add,hx,mul_one]
  have hL : 2*(y^(2*k+1)+(y+1)^(2*k+1))=0 := by
    rw [mul_add,twoPow y x h22,twoPow (y+1) b h23,←hord]
    linear_combination x^(2*k+1)*four
  have htail :
      3*(2*(k:C)+3)*(2*(k:C)+3-1)*(y^(2*k+1)+(y+1)^(2*k+1)-1)
      = -3*(2*(k:C)+3)*(2*(k:C)+3-1) := by
    linear_combination 3*(2*(k:C)+3)*((k:C)+1)*hL
  rw [H3.Dup.modEight ι eight (2*k+3) (by omega) y]
  rw [show 2*k+3-1=2*k+2 by omega,show 2*k+3-2=2*k+1 by omega,hfirst,hsecond]
  push_cast
  rw [htail]
  change W*(1+(y-x))-1-(2*(k:C)+3)*(W-1) +
    -(3:C)*(2*(k:C)+3)*(2*(k:C)+3-1) = (1-(2*(k:C)+3)+(y-x))*W
  linear_combination -((k:C)+1)*(3*(k:C)+4)*four
set_option maxHeartbeats 2000000 in
theorem select (ι : TwoLocal →+* C) (four : (4:C)=0) (k : ℕ) (x b y : C)
    (hx : x+b=1) (hy : (2:C) ∣ y-x) (hord : x^(2*k+1)=b^(2*k+1))
    (hu : IsUnit x) (hy0 : H3.Dup.centered ι (2*k+3) y=0) :
    y=x+(((2*k+3:ℕ):C)-1) := by
  have he := (evaluation ι four k x b y hx hy hord).symm.trans hy0
  have hw : IsUnit (x^(2*k+1)) := hu.pow _
  have hzero : 1-((2*k+3:ℕ):C)+(y-x)=0 := hw.mul_left_eq_zero.mp he
  linear_combination hzero
end H3.Odd
end

/- Proof module: H3Quotient. -/
section
namespace H3.Quotient
open H2Bernoulli
noncomputable section
variable {W : Type*} [CommRing W]
abbrev I (W : Type*) [CommRing W] (n : ℕ) : Ideal W := Ideal.span {(n:W)}
abbrev T (W : Type*) [CommRing W] (n : ℕ) := W ⧸ I W n
abbrev π (W : Type*) [CommRing W] (n : ℕ) : W →+* T W n := Ideal.Quotient.mk _
theorem kernel (n : ℕ) (z : W) : π W n z=0 ↔ (n:W)∣z := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton
theorem killed (n : ℕ) : (n:T W n)=0 := by
  rw [←map_natCast (π W n) n]
  exact (kernel n _).mpr (dvd_refl _)
theorem kernelDiff (n : ℕ) (x y : W) : π W n x=π W n y ↔ (n:W)∣x-y := by
  rw [←kernel n,map_sub,sub_eq_zero]
theorem congr_map (f : W →+* T W 8) (x y : W) (hx : π W 4 x=π W 4 y) :
    (4:T W 8)∣f x-f y := by
  have h := map_dvd f ((kernelDiff 4 x y).mp hx)
  simpa only [map_ofNat,map_natCast,Nat.cast_ofNat,map_sub] using h
variable {V : Type*} [CommRing V]
def down (ρ : W →+* V) (n : ℕ) (h : (n:V)=0) : T W n →+* V :=
  Ideal.Quotient.lift _ ρ (by
    intro x hx
    obtain ⟨z,hz⟩ := (Ideal.mem_span_singleton.mp hx)
    rw [hz,map_mul,map_natCast,h,zero_mul])
theorem down_apply (ρ : W →+* V) (n : ℕ) (h : (n:V)=0) (x : W) :
    down ρ n h (π W n x)=ρ x := rfl
theorem down_ker2 (ρ : W →+* V) (ker : ∀ z : W, ρ z=0 → (2:W)∣z)
    (n : ℕ) (h : (n:V)=0) (x y : T W n) (he : down ρ n h x=down ρ n h y) :
    (2:T W n)∣x-y := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
  have heq : ρ u=ρ v := he
  have hh := map_dvd (π W n) (ker (u-v) (by rw [map_sub,heq,sub_self]))
  exact (by simpa only [map_ofNat,map_sub] using hh)
theorem centered_map {U : Type*} [CommRing U] (ι : TwoLocal →+* W) (f : W →+* U)
    (n : ℕ) (x : W) : H3.Dup.centered (f.comp ι) n (f x)=f (H3.Dup.centered ι n x) := by
  unfold H3.Dup.centered
  rw [map_sub,Polynomial.hom_eval₂,Polynomial.hom_eval₂,map_zero]
theorem centerZero (ι : TwoLocal →+* W) (s n : ℕ) (x : W)
    (hs : (s:W)∣H3.Dup.centered ι n x) :
    H3.Dup.centered ((π W s).comp ι) n (π W s x)=0 := by
  rw [centered_map]
  exact (kernel s _).mpr hs
theorem centerReduced (ι : TwoLocal →+* W) (f : W →+* V) (n : ℕ) (x : W)
    (hs : (16:W)∣H3.Dup.centered ι n x) (h16 : (16:V)=0) :
    H3.Dup.centered (f.comp ι) n (f x)=0 := by
  obtain ⟨u,hu⟩ := hs
  rw [centered_map,hu,map_mul,map_ofNat,h16,zero_mul]
theorem castMod (n m : ℕ) : (m:T W n)=((m%n:ℕ):T W n) := by
  have h := congrArg (fun a : ℕ => (a:T W n)) (Nat.mod_add_div m n)
  push_cast at h
  rw [killed,zero_mul,add_zero] at h
  exact h.symm
end
end H3.Quotient
end

/- Proof module: H3Choose. -/
section
namespace H3.Choose
open H3.Witt H3.Quotient H2Bernoulli
noncomputable section
variable (K : Type*) [Field K] [CharP K 2] [PerfectRing K 2]
set_option maxHeartbeats 1000000 in
theorem reps (a t : K) (L : ℕ) (ha : a≠0) (ht : t≠1)
    (he : a*(1+t)^2=t^2) (ho : (t^2)^L=1) :
    ∃ x b : W K, x+b=1 ∧ x^L=b^L ∧ red K x=a ∧ IsUnit x ∧
      x*(1+(tau K t)^2)=(tau K t)^2 := by
  let A := tau K t
  let J := 1+A^2
  have hA : red K A=t := red_tau K t
  have h1t : 1+t≠0 := by
    intro hh;apply ht
    calc
      t=(1+t)+1 := by grind only
      _=1 := by rw [hh,zero_add]
  have hJ : red K J=(1+t)^2 := by
    simp only [J,map_add,map_one,map_pow,hA]
    grind only
  have hJ0 : red K J≠0 := hJ ▸ pow_ne_zero _ h1t
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (unit_of_red K J hJ0)
  let x := A^2*b
  have hJT : x*J=A^2 := by
    calc
      _ = A^2*(J*b) := by dsimp [x];ring
      _ = A^2 := by rw [hb,mul_one]
  have hxa : red K x=a := by
    apply mul_right_cancel₀ hJ0
    calc
      _ = red K (x*J) := (map_mul _ _ _).symm
      _ = t^2 := by rw [hJT,map_pow,hA]
      _ = a*red K J := by rw [hJ,he]
  have hAo : (A^2)^L=1 := by
    calc
      _ = tau K ((t^2)^L) := by simp only [A,map_pow]
      _ = 1 := by rw [ho,map_one]
  refine ⟨x,b,?_,?_,hxa,unit_of_red K x (hxa ▸ ha),hJT⟩
  · calc
      _ = J*b := by dsimp only [x,J]; ring
      _ = 1 := hb
  · dsimp only [x];rw [mul_pow,hAo,one_mul]
set_option maxHeartbeats 1000000 in
theorem selected (a : K) (k : ℕ) (x b y : W K)
    (hx : x+b=1) (hord : x^(2*k+1)=b^(2*k+1))
    (hxa : red K x=a) (hya : red K y=a) (hu : IsUnit x)
    (hy0 : (16:W K)∣H3.Dup.centered (liftTwo K) (2*k+3) y) :
    ((2*k+3)%4=1 → (4:W K)∣x-y) ∧ ((2*k+3)%4=3 → (4:W K)∣(x+2)-y) := by
  let W' := W K
  let f := π (W K) 4
  have hd : (2:W K)∣y-x := (red_ker K _).mp (by rw [map_sub,hya,hxa,sub_self])
  have h4 : (4:T (W K) 4)=0 := killed 4
  have h16 : (16:T (W K) 4)=0 := by linear_combination 4*h4
  have hm := H3.Odd.select (f.comp (liftTwo K)) h4 k (f x) (f b) (f y)
    (by rw [←map_add,hx,map_one])
    (by simpa only [map_ofNat,map_sub] using map_dvd f hd)
    (by rw [←map_pow,←map_pow,hord])
    (hu.map f) (centerReduced _ f _ _ hy0 h16)
  constructor
  · intro h
    apply (kernelDiff 4 x y).mp
    change f x=f y
    rw [hm,castMod 4 (2*k+3),h]
    norm_num
  · intro h
    apply (kernelDiff 4 (x+2) y).mp
    change f (x+2)=f y
    rw [hm,castMod 4 (2*k+3),h,map_add,map_ofNat]
    push_cast
    ring
end
end H3.Choose
end

/- Proof module: H3EvenCurves. -/
section
namespace H3.Full
open H2Bernoulli
variable {C : Type*} [CommRing C]
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 1000000 in
private theorem natResidue (eight : (8:C)=0) (n : ℕ) : (n:C)=((n%8:ℕ):C) := by
  have h := Nat.mod_add_div n 8
  have he := congrArg (fun v : ℕ => (v:C)) h
  push_cast at he
  rw [eight,zero_mul,add_zero] at he
  exact he.symm
set_option maxHeartbeats 1000000 in
private theorem transferG {W : Type*} [CommRing W] (π : W →+* C) (n h c a b : W) :
    π (H3.Carry.G n h c a b)=H3.Carry.G (π n) (π h) (π c) (π a) (π b) := by
  simp [H3.Carry.G]
variable {W : Type*} [CommRing W] [IsDomain W] [CharZero W]
set_option maxHeartbeats 1000000 in
theorem eliminate2_0 (ι : TwoLocal →+* C) (π : W →+* C) (ρ : C →+* K) (σ : W →+* W)
    (ker8 : ∀ z : W, π z=0 → (8:W) ∣ z)
    (ker2 : ∀ x y : C, ρ x=ρ y → (2:C) ∣ x-y) (eight : (8:C)=0)
    (k : ℕ) (hn : 3≤4*k+2) (hr : (4*k+2)%8=2) (A B : W) (x y : C)
    (hsA : σ A=A^2) (hsB : σ B=B^2) (hA : ρ (π A)≠1)
    (ht : ρ x*(1+ρ (π A))^2=(ρ (π A))^2)
    (hw : ρ (π B)=(ρ (π A))^(2*k+1))
    (hW : 1+ρ (π B)=(1+ρ (π A))^(2*k+1))
    (hx : x*(1+(π A)^2)=(π A)^2+0*(1+(π A)^2))
    (hxy : (4:C) ∣ x-y) (hy : H3.Dup.centered ι (4*k+2) y=0) :
    H3.Universal.R (ρ (π A)) (ρ (π B))=0 ∧ H3.Universal.E2_0 (ρ (π A))=0 := by
  suffices h : (8:W)∣H3.Carry.G 2 0 6 A B from
    ⟨(H3.Carry.residue2_0 (ρ.comp π) σ A B hsA hsB hA h).1,
      H3.Carry.eliminate2_0 (ρ.comp π) σ A B hsA hsB hA h⟩
  apply ker8
  rw [transferG]
  have hg := H3.Even.toG ι ρ ker2 eight k hn 0 (π A) (π B) x y ht hw hW hx hxy hy
  have hres := natResidue eight (4*k+2)
  rw [hr] at hres
  norm_num only [Nat.cast_ofNat] at hres
  rw [hres] at hg
  have cc : 3*(2:C)*(2-1)=6 := by ring
  rw [cc] at hg
  simpa only [map_ofNat,map_zero] using hg
set_option maxHeartbeats 1000000 in
theorem eliminate2_2 (ι : TwoLocal →+* C) (π : W →+* C) (ρ : C →+* K) (σ : W →+* W)
    (ker8 : ∀ z : W, π z=0 → (8:W) ∣ z)
    (ker2 : ∀ x y : C, ρ x=ρ y → (2:C) ∣ x-y) (eight : (8:C)=0)
    (k : ℕ) (hn : 3≤4*k+2) (hr : (4*k+2)%8=2) (A B : W) (x y : C)
    (hsA : σ A=A^2) (hsB : σ B=B^2) (hA : ρ (π A)≠1)
    (ht : ρ x*(1+ρ (π A))^2=(ρ (π A))^2)
    (hw : ρ (π B)=(ρ (π A))^(2*k+1))
    (hW : 1+ρ (π B)=(1+ρ (π A))^(2*k+1))
    (hx : x*(1+(π A)^2)=(π A)^2+2*(1+(π A)^2))
    (hxy : (4:C) ∣ x-y) (hy : H3.Dup.centered ι (4*k+2) y=0) :
    H3.Universal.R (ρ (π A)) (ρ (π B))=0 ∧ H3.Universal.E2_2 (ρ (π A))=0 := by
  suffices h : (8:W)∣H3.Carry.G 2 2 6 A B from
    ⟨(H3.Carry.residue2_2 (ρ.comp π) σ A B hsA hsB hA h).1,
      H3.Carry.eliminate2_2 (ρ.comp π) σ A B hsA hsB hA h⟩
  apply ker8
  rw [transferG]
  have hg := H3.Even.toG ι ρ ker2 eight k hn 2 (π A) (π B) x y ht hw hW hx hxy hy
  have hres := natResidue eight (4*k+2)
  rw [hr] at hres
  norm_num only [Nat.cast_ofNat] at hres
  rw [hres] at hg
  have cc : 3*(2:C)*(2-1)=6 := by ring
  rw [cc] at hg
  simpa only [map_ofNat,map_zero] using hg
set_option maxHeartbeats 1000000 in
theorem eliminate6_0 (ι : TwoLocal →+* C) (π : W →+* C) (ρ : C →+* K) (σ : W →+* W)
    (ker8 : ∀ z : W, π z=0 → (8:W) ∣ z)
    (ker2 : ∀ x y : C, ρ x=ρ y → (2:C) ∣ x-y) (eight : (8:C)=0)
    (k : ℕ) (hn : 3≤4*k+2) (hr : (4*k+2)%8=6) (A B : W) (x y : C)
    (hsA : σ A=A^2) (hsB : σ B=B^2) (hA : ρ (π A)≠1)
    (ht : ρ x*(1+ρ (π A))^2=(ρ (π A))^2)
    (hw : ρ (π B)=(ρ (π A))^(2*k+1))
    (hW : 1+ρ (π B)=(1+ρ (π A))^(2*k+1))
    (hx : x*(1+(π A)^2)=(π A)^2+0*(1+(π A)^2))
    (hxy : (4:C) ∣ x-y) (hy : H3.Dup.centered ι (4*k+2) y=0) :
    H3.Universal.R (ρ (π A)) (ρ (π B))=0 ∧ H3.Universal.E6_0 (ρ (π A))=0 := by
  suffices h : (8:W)∣H3.Carry.G 6 0 2 A B from
    ⟨(H3.Carry.residue6_0 (ρ.comp π) σ A B hsA hsB hA h).1,
      H3.Carry.eliminate6_0 (ρ.comp π) σ A B hsA hsB hA h⟩
  apply ker8
  rw [transferG]
  have hg := H3.Even.toG ι ρ ker2 eight k hn 0 (π A) (π B) x y ht hw hW hx hxy hy
  have hres := natResidue eight (4*k+2)
  rw [hr] at hres
  norm_num only [Nat.cast_ofNat] at hres
  rw [hres] at hg
  have cc : 3*(6:C)*(6-1)=2 := by linear_combination 11*eight
  rw [cc] at hg
  simpa only [map_ofNat,map_zero] using hg
set_option maxHeartbeats 1000000 in
theorem eliminate6_2 (ι : TwoLocal →+* C) (π : W →+* C) (ρ : C →+* K) (σ : W →+* W)
    (ker8 : ∀ z : W, π z=0 → (8:W) ∣ z)
    (ker2 : ∀ x y : C, ρ x=ρ y → (2:C) ∣ x-y) (eight : (8:C)=0)
    (k : ℕ) (hn : 3≤4*k+2) (hr : (4*k+2)%8=6) (A B : W) (x y : C)
    (hsA : σ A=A^2) (hsB : σ B=B^2) (hA : ρ (π A)≠1)
    (ht : ρ x*(1+ρ (π A))^2=(ρ (π A))^2)
    (hw : ρ (π B)=(ρ (π A))^(2*k+1))
    (hW : 1+ρ (π B)=(1+ρ (π A))^(2*k+1))
    (hx : x*(1+(π A)^2)=(π A)^2+2*(1+(π A)^2))
    (hxy : (4:C) ∣ x-y) (hy : H3.Dup.centered ι (4*k+2) y=0) :
    H3.Universal.R (ρ (π A)) (ρ (π B))=0 ∧ H3.Universal.Q6_2 (ρ (π A)) (ρ (π B))=0 ∧ H3.Universal.E6_2 (ρ (π A))=0 := by
  suffices h : (8:W)∣H3.Carry.G 6 2 2 A B from
    ⟨(H3.Carry.residue6_2 (ρ.comp π) σ A B hsA hsB hA h).1,
      (H3.Carry.residue6_2 (ρ.comp π) σ A B hsA hsB hA h).2,
      H3.Carry.eliminate6_2 (ρ.comp π) σ A B hsA hsB hA h⟩
  apply ker8
  rw [transferG]
  have hg := H3.Even.toG ι ρ ker2 eight k hn 2 (π A) (π B) x y ht hw hW hx hxy hy
  have hres := natResidue eight (4*k+2)
  rw [hr] at hres
  norm_num only [Nat.cast_ofNat] at hres
  rw [hres] at hg
  have cc : 3*(6:C)*(6-1)=2 := by linear_combination 11*eight
  rw [cc] at hg
  simpa only [map_ofNat,map_zero] using hg
end H3.Full
end

/- Proof module: H3WittEven. -/
section
namespace H3.WittEven
open H3.Witt H3.Quotient H3.Choose H2Bernoulli
noncomputable section
variable (K : Type*) [Field K] [CharP K 2] [PerfectRing K 2] [IsAlgClosed K]
set_option maxHeartbeats 1500000 in
theorem excludesFour (j : ℕ) (hn : 3≤4*j) (y : W K)
    (ha0 : red K y≠0) (ha1 : red K y≠1)
    (hy : (16:W K)∣H3.Dup.centered (liftTwo K) (4*j) y) : False := by
  letI : CharZero (W K) := charZeroW K
  let f := π (W K) 4
  have h4 : (4:T (W K) 4)=0 := killed 4
  have h4k : (4:K)=0 := by grind only
  let r := down (red K) 4 h4k
  let A := tau K (red K y)
  let B := tau K (red K y+1)
  have ha : red K A=red K y := red_tau K _
  have hb : red K B=red K y+1 := red_tau K _
  have h0 : red K y+1≠0 := by
    intro h;apply ha1
    calc
      _ = (red K y+1)+1 := by grind only
      _ = 1 := by rw [h,zero_add]
  have d1 : (2:W K)∣y-A := (red_ker K _).mp (by rw [map_sub,ha,sub_self])
  have d2 : (2:W K)∣(y+1)-B := (red_ker K _).mp (by rw [map_sub,map_add,map_one,hb,sub_self])
  apply H3.Four.excludes (f.comp (liftTwo K)) f r (sigma K) (fun z hz => (kernel 4 z).mp hz)
     h4 A B (f y) _ _ (sigma_tau K _) (sigma_tau K _) _ _ j hn
     (centerReduced _ f _ _ hy (by linear_combination 4*h4))
  · simpa only [map_ofNat,map_sub] using map_dvd f d1
  · simpa only [map_ofNat,map_sub,map_add,map_one] using map_dvd f d2
  · change red K A ≠ 0
    rwa [ha]
  · change red K B ≠ 0
    rwa [hb]
set_option maxHeartbeats 1500000 in
def Branch (M N d : ℕ) (t : K) : Prop :=
  (N%8=2 ∧ M%4=1 ∧ H3.Universal.R t (t^d)=0 ∧ H3.Universal.E2_0 t=0) ∨
  (N%8=2 ∧ M%4=3 ∧ H3.Universal.R t (t^d)=0 ∧ H3.Universal.E2_2 t=0) ∨
  (N%8=6 ∧ M%4=1 ∧ H3.Universal.R t (t^d)=0 ∧ H3.Universal.E6_0 t=0) ∨
  (N%8=6 ∧ M%4=3 ∧ H3.Universal.R t (t^d)=0 ∧ H3.Universal.Q6_2 t (t^d)=0 ∧ H3.Universal.E6_2 t=0)
set_option maxHeartbeats 1500000 in
theorem positive (l k : ℕ) (hn : 3≤4*k+2) (a : K) (y : W K)
    (ha0 : a≠0) (ha1 : a≠1) (hya : red K y=a)
    (hodd : a^(2*l+1)=(1+a)^(2*l+1))
    (hm : (16:W K)∣H3.Dup.centered (liftTwo K) (2*l+3) y)
    (hy : (16:W K)∣H3.Dup.centered (liftTwo K) (4*k+2) y) :
    ∃ t : K, t≠0 ∧ t≠1 ∧ t^2*(1+a)=a ∧ a*(1+t)^2=t^2 ∧
      (t^2)^(2*l+1)=1 ∧ 1+t^(2*k+1)=(1+t)^(2*k+1) ∧
      Branch K (2*l+3) (4*k+2) (2*k+1) t := by
  letI : CharZero (W K) := charZeroW K
  have h16k : (16:K)=0 := by grind only
  have hne : 2*(2*k+1)=4*k+2 := by omega
  have he := centerReduced _ (red K) _ _ hy h16k
  rw [hya,←hne] at he
  obtain ⟨t,ht0,ht1,ht,hat,hord,hw⟩ := H3.Residue.normalize _ a ha0 ha1
    (2*l+1) (2*k+1) (by omega) hodd he
  refine ⟨t,ht0,ht1,ht,hat,hord,hw,?_⟩
  obtain ⟨x,b,hxb,hob,hxa,hux,hjx⟩ := reps K a t _ ha0 ht1 hat hord
  obtain ⟨sel0,sel2⟩ := selected K a l x b y hxb hob hxa hya hux hm
  let A := tau K t
  let B := tau K (t^(2*k+1))
  let f := π (W K) 8
  have hk8 : (8:K)=0 := by grind only
  let r := down (red K) 8 hk8
  have eight : (8:T (W K) 8)=0 := killed 8
  have kr : ∀ z : W K, f z=0 → (8:W K)∣z := fun z hz => (kernel 8 z).mp hz
  have kr2 : ∀ u v, r u=r v → (2:T (W K) 8)∣u-v :=
    down_ker2 (red K) (fun z zz => (red_ker K z).mp zz) 8 hk8
  have hA : r (f A)=t := red_tau K _
  have hB : r (f B)=t^(2*k+1) := red_tau K _
  have huA : r (f A)≠1 := by rwa [hA]
  have h1 := sigma_tau K t
  have h2 := sigma_tau K (t^(2*k+1))
  have y0 := centerReduced _ f _ _ hy (show (16:T (W K) 8)=0 by linear_combination 2*eight)
  have ht0' : r (f x)*(1+r (f A))^2=(r (f A))^2 := by
    change red K x*(1+red K A)^2=(red K A)^2
    rw [hxa,red_tau];exact hat
  have ht2' : r (f (x+2))*(1+r (f A))^2=(r (f A))^2 := by
    change red K (x+2)*(1+red K A)^2=(red K A)^2
    rw [map_add,map_ofNat,show (2:K)=0 from CharP.cast_eq_zero K 2,add_zero,hxa,red_tau]
    exact hat
  have hw' : r (f B)=(r (f A))^(2*k+1) := by rw [hA,hB]
  have hW' : 1+r (f B)=(1+r (f A))^(2*k+1) := by rwa [hA,hB]
  have hx0 : f x*(1+(f A)^2)=(f A)^2+0*(1+(f A)^2) := by
    simp only [zero_mul,add_zero]
    simpa only [A,map_mul,map_add,map_one,map_pow] using congrArg f hjx
  have hx2 : f (x+2)*(1+(f A)^2)=(f A)^2+2*(1+(f A)^2) := by
    rw [map_add,map_ofNat,add_mul]
    simpa only [zero_mul,add_zero] using congrArg (fun u => u+2*(1+(f A)^2)) hx0
  have s0 (hm1 : (2*l+3)%4=1) : (4:T (W K) 8)∣f x-f y := by
    simpa only [map_ofNat,map_sub] using map_dvd f (sel0 hm1)
  have s2 (hm3 : (2*l+3)%4=3) : (4:T (W K) 8)∣f (x+2)-f y := by
    simpa only [map_ofNat,map_sub] using map_dvd f (sel2 hm3)
  rcases (show (4*k+2)%8=2 ∨ (4*k+2)%8=6 by omega) with n2|n6
  · rcases (show (2*l+3)%4=1 ∨ (2*l+3)%4=3 by omega) with m1|m3
    · refine Or.inl ⟨n2,m1,?_⟩
      rw [←hB,←hA]
      exact H3.Full.eliminate2_0 _ f r (sigma K) kr kr2 eight k hn n2 A B _ _ h1 h2 huA ht0' hw' hW' hx0 (s0 m1) y0
    · refine Or.inr (Or.inl ⟨n2,m3,?_⟩)
      rw [←hB,←hA]
      exact H3.Full.eliminate2_2 _ f r (sigma K) kr kr2 eight k hn n2 A B _ _ h1 h2 huA ht2' hw' hW' hx2 (s2 m3) y0
  · rcases (show (2*l+3)%4=1 ∨ (2*l+3)%4=3 by omega) with m1|m3
    · refine Or.inr (Or.inr (Or.inl ⟨n6,m1,?_⟩))
      rw [←hB,←hA]
      exact H3.Full.eliminate6_0 _ f r (sigma K) kr kr2 eight k hn n6 A B _ _ h1 h2 huA ht0' hw' hW' hx0 (s0 m1) y0
    · refine Or.inr (Or.inr (Or.inr ⟨n6,m3,?_⟩))
      rw [←hB,←hA]
      exact H3.Full.eliminate6_2 _ f r (sigma K) kr kr2 eight k hn n6 A B _ _ h1 h2 huA ht2' hw' hW' hx2 (s2 m3) y0
end
end H3.WittEven
end

/- Proof module: H3Degree. -/
section
namespace H3.Degree
open H3.Witt Polynomial H2Bernoulli
noncomputable section
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 650000 in
def quad (K : Type*) [Field K] : K[X] := X^2+X+1
set_option maxHeartbeats 650000 in
theorem quad_degree : (quad K).natDegree=2 := by
  simpa only [quad, C_1,one_mul] using (natDegree_quadratic (R:=K) (b:=1) (c:=1) one_ne_zero)
set_option maxHeartbeats 650000 in
theorem t_to_a (a t : K) (he : t^2*(1+a)=a) (ht : 1+t+t^2=0) :
    a=t ∧ 1+a+a^2=0 := by
  have ht2 : t^2=t+1 := by grind only
  have ht3 : t*t=t+1 := by simpa only [pow_two] using ht2
  have ht0 : t≠0 := by intro h;rw [h,zero_pow (by decide),zero_add] at ht2;exact zero_ne_one ht2
  have hh : a*t=t*t := by rw [ht3,ht2] at *;grind only
  have hh' := mul_right_cancel₀ ht0 hh
  exact ⟨hh',hh' ▸ ht⟩
set_option maxHeartbeats 650000 in
theorem dvd_quad [IsAlgClosed K] (p : K[X]) (k : ℕ) (hp : p.Monic)
    (hgeo : p∣(X+1)^(2*k+1)+X^(2*k+1))
    (hall : ∀a:K,p.eval a=0 → 1+a+a^2=0) : p∣quad K := by
  classical
  have hq0 : quad K≠0 := fun hz => by
    have zz := quad_degree (K:=K);rw [hz,natDegree_zero] at zz;omega
  apply (IsAlgClosed.splits p).dvd_of_roots_le_roots hp.ne_zero
  apply Multiset.le_iff_count.mpr
  intro a
  by_cases hr : a∈p.roots
  · have hv := (mem_roots hp.ne_zero).mp hr
    have hd := (H3.Simple.geometric p a k hgeo hv).2.2.2
    have hrootq : (quad K).IsRoot a := by
      change (quad K).eval a=0
      simp only [quad, eval_add,eval_pow,eval_X,eval_one]
      rw [add_comm (a^2+a) 1,add_comm (a^2) a,←add_assoc]
      exact hall a hv
    have hlo := Multiset.count_pos.mpr ((mem_roots hq0).mpr hrootq)
    have hup : p.roots.count a≤1 := by
      rw [count_roots]
      by_contra! hh
      have h := isRoot_iterate_derivative_of_lt_rootMultiplicity (n:=1) hh
      exact hd (by simpa only [Function.iterate_one,IsRoot.def] using h)
    omega
  · rw [Multiset.count_eq_zero_of_notMem hr];exact Nat.zero_le _
set_option maxHeartbeats 650000 in
theorem exactly_two (K : Type*) [Field K] [CharP K 2] [IsAlgClosed K]
    (h : TwoLocal[X]) (hm : h.Monic) (hn : 0<h.natDegree) (k : ℕ)
    (hgeo : (h.map twoResidue)∣(X+1)^(2*k+1)+X^(2*k+1))
    (hall : ∀a:K,(h.map ((twoToK K).comp twoResidue)).eval a=0 → 1+a+a^2=0) :
    h.natDegree=2 := by
  let h0 := h.map twoResidue
  let hK := h0.map (twoToK K)
  have deg0 : h0.natDegree=h.natDegree := hm.natDegree_map _
  have degK : hK.natDegree=h.natDegree := ((hm.map twoResidue).natDegree_map _).trans deg0
  have hgK : hK∣(X+1)^(2*k+1)+X^(2*k+1) := by
    have dvd' := map_dvd (mapRingHom (twoToK K)) hgeo
    change hK ∣ (((X+1)^(2*k+1)+X^(2*k+1):(ZMod 2)[X]).map (twoToK K)) at dvd'
    simpa only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one] using dvd'
  have hh := dvd_quad hK k ((hm.map _).map _) hgK (fun a ha => hall a (by simpa only [hK,h0,map_map] using ha))
  have hq0 : quad K≠0 := fun hz => by
    have zz := quad_degree (K:=K);rw [hz,natDegree_zero] at zz;omega
  have hu := natDegree_le_of_dvd hh hq0
  rw [quad_degree,degK] at hu
  by_contra! hne
  have hh1 : h0.natDegree=1 := by omega
  have hs : h0.Splits := Splits.of_degree_eq_one (degree_eq_iff_natDegree_eq_of_pos (by decide : 0<1) |>.mpr hh1)
  obtain ⟨x,hx⟩ := hs.exists_eval_eq_zero (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  obtain ⟨hx0,hx1,-,-⟩ := H3.Simple.geometric h0 x k hgeo hx
  have small (z : ZMod 2) : z=0 ∨ z=1 := by decide +revert
  exact (small x).elim hx0 hx1
end
end H3.Degree
end

/- Proof module: H3WittTower. -/
section
namespace H3.WittTower
open H3.Witt H3.Quotient
noncomputable section
variable (K : Type*) [Field K] [CharP K 2] [PerfectRing K 2]
theorem half_nonzero (d : ℕ) (hd : 0<d) : (d:T (W K) (2*d)) ≠ 0 := by
  letI : CharZero (W K) := charZeroW K
  intro hz
  rw [←map_natCast (π (W K) (2*d)) d] at hz
  obtain ⟨z,hz⟩ := (kernel _ _).mp hz
  push_cast at hz
  have hh : (d:W K) * (1-2*z)=0 := by linear_combination hz
  have hd' : (d:W K)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  have hh' := congrArg (red K) ((mul_eq_zero.mp hh).resolve_left hd')
  simp only [map_sub,map_one,map_mul,map_ofNat,map_zero] at hh'
  rw [show (2:K)=0 from CharP.cast_eq_zero K 2,zero_mul,sub_zero] at hh'
  exact one_ne_zero hh'
theorem char8 : CharP (T (W K) 8) 8 := by
  let R := T (W K) 8
  let r := ringChar R
  have d8 : r∣8 := (CharP.cast_eq_zero_iff R r 8).mp (killed 8)
  have nd4 : ¬r∣4 := fun h => half_nonzero K 4 (by decide) ((CharP.cast_eq_zero_iff R r 4).mpr h)
  have bound := Nat.le_of_dvd (by decide : 0<8) d8
  have H : r=8 := by interval_cases r <;> norm_num at *
  exact (congrArg (CharP R) H).mp (inferInstance : CharP R r)
theorem char16 : CharP (T (W K) 16) 16 := by
  let R := T (W K) 16
  let r := ringChar R
  have d16 : r∣16 := (CharP.cast_eq_zero_iff R r 16).mp (killed 16)
  have nd8 : ¬r∣8 := fun h => half_nonzero K 8 (by decide) ((CharP.cast_eq_zero_iff R r 8).mpr h)
  have bound := Nat.le_of_dvd (by decide : 0<16) d16
  have H : r=16 := by interval_cases r <;> norm_num at *
  exact (congrArg (CharP R) H).mp (inferInstance : CharP R r)
abbrev mid : T (W K) 16 →+* T (W K) 8 :=
  down (π (W K) 8) 16 (by have e : (8:T (W K) 8)=0 := killed 8; linear_combination 2*e)
abbrev low : T (W K) 8 →+* K := down (red K) 8 (by grind only)
theorem surj8 : Function.Surjective (low K) := by
  intro a;exact ⟨π (W K) 8 (tau K a),red_tau K a⟩
theorem surj16 : Function.Surjective ((low K).comp (mid K)) := by
  intro a;exact ⟨π (W K) 16 (tau K a),red_tau K a⟩
theorem kerLow (z : T (W K) 8) (hz : low K z=0) : (2:T (W K) 8)∣z := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (by simpa only [map_ofNat] using map_dvd (π (W K) 8) ((red_ker K u).mp hz))
theorem kerLowMid (z : T (W K) 16) (hz : (low K).comp (mid K) z=0) : (2:T (W K) 16)∣z := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (by simpa only [map_ofNat] using map_dvd (π (W K) 16) ((red_ker K u).mp hz))
theorem kerMid (z : T (W K) 16) (hz : mid K z=0) : (8:T (W K) 16)∣z := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (by simpa only [map_natCast,Nat.cast_ofNat,map_ofNat] using map_dvd (π (W K) 16) ((kernel 8 u).mp hz))
end
end H3.WittTower
end

/- Proof module: H3SmallFields. -/
section
namespace H3.SmallFields
open H3.Universal (R Q6_2)
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
omit [CharP K 2] in
private theorem dbl {a b c : K} (k : ℕ) (he : a^k=b) (hb : b*b=c) :
    a^(k+k)=c := by rw [pow_add,he,hb]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
omit [CharP K 2] in
private theorem dblOne {a b c d : K} (k : ℕ) (he : a^k=b) (hb : b*b=c) (hc : c*a=d) :
    a^((k+k)+1)=d := by rw [pow_succ,pow_add,he,hb,hc]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem s_ne_zero (x : K) (ht : x≠1) : 1+x≠0 := by
  intro h
  apply ht
  calc
    x=(1+x)+1 := by clear ht h; grind only
    _=1 := by rw [h,zero_add]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem roots {x y a b : K} (ht : x≠1) (hR : R x y=0)
    (hl : (1+x)*(a+b)=x^2) (hc : (1+x)*a*b=x^3*(1+x)) : y=a ∨ y=b := by
  have h : ((1+x)*(y-a))*(y-b)=0 := calc
    _ = (1+x)*y^2 - ((1+x)*(a+b))*y + (1+x)*a*b := by ring
    _ = 0 := by rw [hl,hc]; unfold R at hR; clear ht hl hc; grind only
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact False.elim (s_ne_zero x ht h)
    · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
omit [CharP K 2] in
private theorem pow_from_root {x : K} (d n : ℕ) (h : x^n=1) : (x^d)^n=1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,h,one_pow]
namespace F18b
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
def fAt (x : K) : K := ((1 : K) + x + x^3 + x^7 + x^8)
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem splitLinear (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*((x^2 + x^3 + x^5)+((1 : K) + x^3 + x^5 + x^7)) = x^2 := by
  calc
    _ = x^2 + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem splitConst (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*(x^2 + x^3 + x^5)*((1 : K) + x^3 + x^5 + x^7) = x^3*(1+x) := by
  calc
    _ = x^3*(1+x) + (x^2 + x^5) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_2_2 (x : K) (_hf : fAt x = 0) :
    (x) * (x) = (x^2) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_4_4 (x : K) (_hf : fAt x = 0) :
    (x^2) * (x^2) = (x^4) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_10_2 (x : K) (_hf : fAt x = 0) :
    (x^4) * (x) = (x^5) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_20_20 (x : K) (hf : fAt x = 0) :
    (x^5) * (x^5) = ((1 : K) + x^4 + x^5 + x^7) := by
  calc
    _ = ((1 : K) + x^4 + x^5 + x^7) + ((1 : K) + x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_b1_b1 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^4 + x^5 + x^7) * ((1 : K) + x^4 + x^5 + x^7) = (x^2 + x^4 + x^6 + x^7) := by
  calc
    _ = (x^2 + x^4 + x^6 + x^7) + ((1 : K) + x + x^3 + x^4 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_d4_2 (x : K) (hf : fAt x = 0) :
    (x^2 + x^4 + x^6 + x^7) * (x) = ((1 : K) + x + x^5) := by
  calc
    _ = ((1 : K) + x + x^5) + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_23_23 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^5) * ((1 : K) + x + x^5) = (x^2 + x^4 + x^5 + x^7) := by
  calc
    _ = (x^2 + x^4 + x^5 + x^7) + ((1 : K) + x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_b4_b4 (x : K) (hf : fAt x = 0) :
    (x^2 + x^4 + x^5 + x^7) * (x^2 + x^4 + x^5 + x^7) = ((1 : K) + x^2 + x^6 + x^7) := by
  calc
    _ = ((1 : K) + x^2 + x^6 + x^7) + ((1 : K) + x + x^3 + x^4 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_c5_2 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^6 + x^7) * (x) = ((1 : K)) := by
  calc
    _ = ((1 : K)) + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem t85 (x : K) (hf : fAt x = 0) : (x)^85 = ((1 : K)) := by
  have h1 : (x)^1 = (x) := pow_one _
  have h2 : (x)^2 = (x^2) := dbl 1 h1 (m_2_2 x hf)
  have h5 : (x)^5 = (x^5) := dblOne 2 h2 (m_4_4 x hf) (m_10_2 x hf)
  have h10 : (x)^10 = ((1 : K) + x^4 + x^5 + x^7) := dbl 5 h5 (m_20_20 x hf)
  have h21 : (x)^21 = ((1 : K) + x + x^5) := dblOne 10 h10 (m_b1_b1 x hf) (m_d4_2 x hf)
  have h42 : (x)^42 = (x^2 + x^4 + x^5 + x^7) := dbl 21 h21 (m_23_23 x hf)
  have h85 : (x)^85 = ((1 : K)) := dblOne 42 h42 (m_b4_b4 x hf) (m_c5_2 x hf)
  exact h85
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_2c_2c (x : K) (hf : fAt x = 0) :
    (x^2 + x^3 + x^5) * (x^2 + x^3 + x^5) = ((1 : K) + x^5 + x^6 + x^7) := by
  calc
    _ = ((1 : K) + x^5 + x^6 + x^7) + ((1 : K) + x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_e1_e1 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^5 + x^6 + x^7) * ((1 : K) + x^5 + x^6 + x^7) = (x + x^2) := by
  calc
    _ = (x + x^2) + ((1 : K) + x^2 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_6_2c (x : K) (_hf : fAt x = 0) :
    (x + x^2) * (x^2 + x^3 + x^5) = (x^3 + x^5 + x^6 + x^7) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_e8_e8 (x : K) (hf : fAt x = 0) :
    (x^3 + x^5 + x^6 + x^7) * (x^3 + x^5 + x^6 + x^7) = ((1 : K) + x + x^2 + x^6) := by
  calc
    _ = ((1 : K) + x + x^2 + x^6) + ((1 : K) + x^2 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_47_47 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^6) * ((1 : K) + x + x^2 + x^6) = (x^2 + x^3 + x^6) := by
  calc
    _ = (x^2 + x^3 + x^6) + ((1 : K) + x + x^2 + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_4c_2c (x : K) (hf : fAt x = 0) :
    (x^2 + x^3 + x^6) * (x^2 + x^3 + x^5) = (x^2 + x^5 + x^7) := by
  calc
    _ = (x^2 + x^5 + x^7) + (x^2 + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_a4_a4 (x : K) (hf : fAt x = 0) :
    (x^2 + x^5 + x^7) * (x^2 + x^5 + x^7) = (x + x^2 + x^3 + x^6) := by
  calc
    _ = (x + x^2 + x^3 + x^6) + (x + x^3 + x^4 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_4e_4e (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^6) * (x + x^2 + x^3 + x^6) = ((1 : K) + x^2 + x^3) := by
  calc
    _ = ((1 : K) + x^2 + x^3) + ((1 : K) + x + x^2 + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_d_2c (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^3) * (x^2 + x^3 + x^5) = ((1 : K) + x + x^2 + x^4 + x^5 + x^6) := by
  calc
    _ = ((1 : K) + x + x^2 + x^4 + x^5 + x^6) + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_85 (x : K) (hf : fAt x = 0) : (x^2 + x^3 + x^5)^85 = ((1 : K) + x + x^2 + x^4 + x^5 + x^6) := by
  have h1 : (x^2 + x^3 + x^5)^1 = (x^2 + x^3 + x^5) := pow_one _
  have h2 : (x^2 + x^3 + x^5)^2 = ((1 : K) + x^5 + x^6 + x^7) := dbl 1 h1 (m_2c_2c x hf)
  have h5 : (x^2 + x^3 + x^5)^5 = (x^3 + x^5 + x^6 + x^7) := dblOne 2 h2 (m_e1_e1 x hf) (m_6_2c x hf)
  have h10 : (x^2 + x^3 + x^5)^10 = ((1 : K) + x + x^2 + x^6) := dbl 5 h5 (m_e8_e8 x hf)
  have h21 : (x^2 + x^3 + x^5)^21 = (x^2 + x^5 + x^7) := dblOne 10 h10 (m_47_47 x hf) (m_4c_2c x hf)
  have h42 : (x^2 + x^3 + x^5)^42 = (x + x^2 + x^3 + x^6) := dbl 21 h21 (m_a4_a4 x hf)
  have h85 : (x^2 + x^3 + x^5)^85 = ((1 : K) + x + x^2 + x^4 + x^5 + x^6) := dblOne 42 h42 (m_4e_4e x hf) (m_d_2c x hf)
  exact h85
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_85_ne_sum (x : K) (hf : fAt x = 0) : (x + x^2 + x^4 + x^5 + x^6) ≠ 0 := by
  have h : ((1 : K) + x^3 + x^4)*fAt x + ((1 : K) + x + x^2 + x^4 + x^5 + x^6)*(x + x^2 + x^4 + x^5 + x^6) = 1 := by
    unfold fAt
    clear hf
    grind only
  intro hp
  rw [hf,hp,mul_zero,mul_zero,add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_85_ne (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^4 + x^5 + x^6) ≠ ((1 : K)) := by
  intro h
  have hz : (x + x^2 + x^4 + x^5 + x^6) = 0 := calc
    _ = ((1 : K) + x + x^2 + x^4 + x^5 + x^6)+((1 : K)) := by clear hf h; grind only
    _ = ((1 : K))+((1 : K)) := congrArg (fun z : K => z+((1 : K))) h
    _ = 0 := by clear hf h; grind only
  exact w1_85_ne_sum x hf hz
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_a9_a9 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^3 + x^5 + x^7) * ((1 : K) + x^3 + x^5 + x^7) = ((1 : K) + x + x^2 + x^3 + x^4) := by
  calc
    _ = ((1 : K) + x + x^2 + x^3 + x^4) + (x + x^3 + x^4 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_1f_1f (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^3 + x^4) * ((1 : K) + x + x^2 + x^3 + x^4) = (x + x^2 + x^3 + x^4 + x^6 + x^7) := by
  calc
    _ = (x + x^2 + x^3 + x^4 + x^6 + x^7) + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_de_a9 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^4 + x^6 + x^7) * ((1 : K) + x^3 + x^5 + x^7) = ((1 : K) + x + x^2 + x^4 + x^5 + x^6) := by
  calc
    _ = ((1 : K) + x + x^2 + x^4 + x^5 + x^6) + ((1 : K) + x + x^2 + x^3 + x^4 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_77_77 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^4 + x^5 + x^6) * ((1 : K) + x + x^2 + x^4 + x^5 + x^6) = (x + x^2 + x^4 + x^5 + x^6) := by
  calc
    _ = (x + x^2 + x^4 + x^5 + x^6) + ((1 : K) + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_76_76 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^4 + x^5 + x^6) * (x + x^2 + x^4 + x^5 + x^6) = ((1 : K) + x + x^2 + x^4 + x^5 + x^6) := by
  calc
    _ = ((1 : K) + x + x^2 + x^4 + x^5 + x^6) + ((1 : K) + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_77_a9 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^4 + x^5 + x^6) * ((1 : K) + x^3 + x^5 + x^7) = (x^3 + x^5 + x^6) := by
  calc
    _ = (x^3 + x^5 + x^6) + ((1 : K) + x^2 + x^5) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_68_68 (x : K) (hf : fAt x = 0) :
    (x^3 + x^5 + x^6) * (x^3 + x^5 + x^6) = (x^3 + x^5 + x^7) := by
  calc
    _ = (x^3 + x^5 + x^7) + (x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_a8_a8 (x : K) (hf : fAt x = 0) :
    (x^3 + x^5 + x^7) * (x^3 + x^5 + x^7) = (x + x^2 + x^3 + x^4) := by
  calc
    _ = (x + x^2 + x^3 + x^4) + (x + x^3 + x^4 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_1e_a9 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^4) * ((1 : K) + x^3 + x^5 + x^7) = (x + x^2 + x^4 + x^5 + x^6) := by
  calc
    _ = (x + x^2 + x^4 + x^5 + x^6) + (x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_85 (x : K) (hf : fAt x = 0) : ((1 : K) + x^3 + x^5 + x^7)^85 = (x + x^2 + x^4 + x^5 + x^6) := by
  have h1 : ((1 : K) + x^3 + x^5 + x^7)^1 = ((1 : K) + x^3 + x^5 + x^7) := pow_one _
  have h2 : ((1 : K) + x^3 + x^5 + x^7)^2 = ((1 : K) + x + x^2 + x^3 + x^4) := dbl 1 h1 (m_a9_a9 x hf)
  have h5 : ((1 : K) + x^3 + x^5 + x^7)^5 = ((1 : K) + x + x^2 + x^4 + x^5 + x^6) := dblOne 2 h2 (m_1f_1f x hf) (m_de_a9 x hf)
  have h10 : ((1 : K) + x^3 + x^5 + x^7)^10 = (x + x^2 + x^4 + x^5 + x^6) := dbl 5 h5 (m_77_77 x hf)
  have h21 : ((1 : K) + x^3 + x^5 + x^7)^21 = (x^3 + x^5 + x^6) := dblOne 10 h10 (m_76_76 x hf) (m_77_a9 x hf)
  have h42 : ((1 : K) + x^3 + x^5 + x^7)^42 = (x^3 + x^5 + x^7) := dbl 21 h21 (m_68_68 x hf)
  have h85 : ((1 : K) + x^3 + x^5 + x^7)^85 = (x + x^2 + x^4 + x^5 + x^6) := dblOne 42 h42 (m_a8_a8 x hf) (m_1e_a9 x hf)
  exact h85
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_85_ne_sum (x : K) (hf : fAt x = 0) : ((1 : K) + x + x^2 + x^4 + x^5 + x^6) ≠ 0 := by
  have h : ((1 : K) + x^3 + x^4)*fAt x + (x + x^2 + x^4 + x^5 + x^6)*((1 : K) + x + x^2 + x^4 + x^5 + x^6) = 1 := by
    unfold fAt
    clear hf
    grind only
  intro hp
  rw [hf,hp,mul_zero,mul_zero,add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_85_ne (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^4 + x^5 + x^6) ≠ ((1 : K)) := by
  intro h
  have hz : ((1 : K) + x + x^2 + x^4 + x^5 + x^6) = 0 := calc
    _ = (x + x^2 + x^4 + x^5 + x^6)+((1 : K)) := by clear hf h; grind only
    _ = ((1 : K))+((1 : K)) := congrArg (fun z : K => z+((1 : K))) h
    _ = 0 := by clear hf h; grind only
  exact w2_85_ne_sum x hf hz
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
theorem exclude (x : K) (hf : fAt x=0) (ht : x≠1) (d : ℕ)
    (hr : R x (x^d)=0) : False := by
  have h85 := pow_from_root d 85 (t85 x hf)
  rcases roots ht hr (splitLinear x hf) (splitConst x hf) with h | h
  · rw [h,w1_85 x hf] at h85
    exact w1_85_ne x hf h85
  · rw [h,w2_85 x hf] at h85
    exact w2_85_ne x hf h85
end F18b
namespace F1a3
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
def fAt (x : K) : K := ((1 : K) + x + x^5 + x^7 + x^8)
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem splitLinear (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*(((1 : K) + x + x^2 + x^5)+(x + x^3 + x^4 + x^5 + x^7)) = x^2 := by
  calc
    _ = x^2 + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem splitConst (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*((1 : K) + x + x^2 + x^5)*(x + x^3 + x^4 + x^5 + x^7) = x^3*(1+x) := by
  calc
    _ = x^3*(1+x) + (x + x^2 + x^3 + x^5) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_2_2 (x : K) (_hf : fAt x = 0) :
    (x) * (x) = (x^2) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_4_4 (x : K) (_hf : fAt x = 0) :
    (x^2) * (x^2) = (x^4) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_10_2 (x : K) (_hf : fAt x = 0) :
    (x^4) * (x) = (x^5) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_20_20 (x : K) (hf : fAt x = 0) :
    (x^5) * (x^5) = ((1 : K) + x^3 + x^5 + x^6) := by
  calc
    _ = ((1 : K) + x^3 + x^5 + x^6) + ((1 : K) + x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_69_69 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^3 + x^5 + x^6) * ((1 : K) + x^3 + x^5 + x^6) = ((1 : K) + x + x^2 + x^3 + x^5) := by
  calc
    _ = ((1 : K) + x + x^2 + x^3 + x^5) + (x + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_2f_2 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^3 + x^5) * (x) = (x + x^2 + x^3 + x^4 + x^6) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_5e_5e (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^4 + x^6) * (x + x^2 + x^3 + x^4 + x^6) = (x^4 + x^5 + x^6 + x^7) := by
  calc
    _ = (x^4 + x^5 + x^6 + x^7) + (x^2 + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_f0_f0 (x : K) (hf : fAt x = 0) :
    (x^4 + x^5 + x^6 + x^7) * (x^4 + x^5 + x^6 + x^7) = ((1 : K) + x^4 + x^6 + x^7) := by
  calc
    _ = ((1 : K) + x^4 + x^6 + x^7) + ((1 : K) + x + x^2 + x^3 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_d1_2 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^4 + x^6 + x^7) * (x) = ((1 : K)) := by
  calc
    _ = ((1 : K)) + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem t85 (x : K) (hf : fAt x = 0) : (x)^85 = ((1 : K)) := by
  have h1 : (x)^1 = (x) := pow_one _
  have h2 : (x)^2 = (x^2) := dbl 1 h1 (m_2_2 x hf)
  have h5 : (x)^5 = (x^5) := dblOne 2 h2 (m_4_4 x hf) (m_10_2 x hf)
  have h10 : (x)^10 = ((1 : K) + x^3 + x^5 + x^6) := dbl 5 h5 (m_20_20 x hf)
  have h21 : (x)^21 = (x + x^2 + x^3 + x^4 + x^6) := dblOne 10 h10 (m_69_69 x hf) (m_2f_2 x hf)
  have h42 : (x)^42 = (x^4 + x^5 + x^6 + x^7) := dbl 21 h21 (m_5e_5e x hf)
  have h85 : (x)^85 = ((1 : K)) := dblOne 42 h42 (m_f0_f0 x hf) (m_d1_2 x hf)
  exact h85
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_27_27 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^5) * ((1 : K) + x + x^2 + x^5) = (x^2 + x^3 + x^4 + x^5 + x^6) := by
  calc
    _ = (x^2 + x^3 + x^4 + x^5 + x^6) + ((1 : K) + x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_7c_7c (x : K) (hf : fAt x = 0) :
    (x^2 + x^3 + x^4 + x^5 + x^6) * (x^2 + x^3 + x^4 + x^5 + x^6) = ((1 : K) + x^2 + x^3 + x^4 + x^7) := by
  calc
    _ = ((1 : K) + x^2 + x^3 + x^4 + x^7) + ((1 : K) + x + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_9d_27 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^3 + x^4 + x^7) * ((1 : K) + x + x^2 + x^5) = (x^2 + x^4 + x^5 + x^6) := by
  calc
    _ = (x^2 + x^4 + x^5 + x^6) + ((1 : K) + x^2 + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_74_74 (x : K) (hf : fAt x = 0) :
    (x^2 + x^4 + x^5 + x^6) * (x^2 + x^4 + x^5 + x^6) = ((1 : K) + x^2 + x^3 + x^4 + x^6 + x^7) := by
  calc
    _ = ((1 : K) + x^2 + x^3 + x^4 + x^6 + x^7) + ((1 : K) + x + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_dd_dd (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^3 + x^4 + x^6 + x^7) * ((1 : K) + x^2 + x^3 + x^4 + x^6 + x^7) = ((1 : K) + x^3 + x^5 + x^6 + x^7) := by
  calc
    _ = ((1 : K) + x^3 + x^5 + x^6 + x^7) + (x^3 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_e9_27 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^3 + x^5 + x^6 + x^7) * ((1 : K) + x + x^2 + x^5) = ((1 : K) + x^2 + x^6) := by
  calc
    _ = ((1 : K) + x^2 + x^6) + (x + x^2 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_45_45 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^6) * ((1 : K) + x^2 + x^6) = (x + x^2 + x^4) := by
  calc
    _ = (x + x^2 + x^4) + ((1 : K) + x^2 + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_16_16 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^4) * (x + x^2 + x^4) = ((1 : K) + x + x^2 + x^4 + x^5 + x^7) := by
  calc
    _ = ((1 : K) + x + x^2 + x^4 + x^5 + x^7) + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_b7_27 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^4 + x^5 + x^7) * ((1 : K) + x + x^2 + x^5) = (x^3 + x^5) := by
  calc
    _ = (x^3 + x^5) + ((1 : K) + x + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_85 (x : K) (hf : fAt x = 0) : ((1 : K) + x + x^2 + x^5)^85 = (x^3 + x^5) := by
  have h1 : ((1 : K) + x + x^2 + x^5)^1 = ((1 : K) + x + x^2 + x^5) := pow_one _
  have h2 : ((1 : K) + x + x^2 + x^5)^2 = (x^2 + x^3 + x^4 + x^5 + x^6) := dbl 1 h1 (m_27_27 x hf)
  have h5 : ((1 : K) + x + x^2 + x^5)^5 = (x^2 + x^4 + x^5 + x^6) := dblOne 2 h2 (m_7c_7c x hf) (m_9d_27 x hf)
  have h10 : ((1 : K) + x + x^2 + x^5)^10 = ((1 : K) + x^2 + x^3 + x^4 + x^6 + x^7) := dbl 5 h5 (m_74_74 x hf)
  have h21 : ((1 : K) + x + x^2 + x^5)^21 = ((1 : K) + x^2 + x^6) := dblOne 10 h10 (m_dd_dd x hf) (m_e9_27 x hf)
  have h42 : ((1 : K) + x + x^2 + x^5)^42 = (x + x^2 + x^4) := dbl 21 h21 (m_45_45 x hf)
  have h85 : ((1 : K) + x + x^2 + x^5)^85 = (x^3 + x^5) := dblOne 42 h42 (m_16_16 x hf) (m_b7_27 x hf)
  exact h85
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_85_ne_sum (x : K) (hf : fAt x = 0) : ((1 : K) + x^3 + x^5) ≠ 0 := by
  have h : ((1 : K) + x + x^2)*fAt x + (x^3 + x^5)*((1 : K) + x^3 + x^5) = 1 := by
    unfold fAt
    clear hf
    grind only
  intro hp
  rw [hf,hp,mul_zero,mul_zero,add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_85_ne (x : K) (hf : fAt x = 0) :
    (x^3 + x^5) ≠ ((1 : K)) := by
  intro h
  have hz : ((1 : K) + x^3 + x^5) = 0 := calc
    _ = (x^3 + x^5)+((1 : K)) := by clear hf h; grind only
    _ = ((1 : K))+((1 : K)) := congrArg (fun z : K => z+((1 : K))) h
    _ = 0 := by clear hf h; grind only
  exact w1_85_ne_sum x hf hz
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_ba_ba (x : K) (hf : fAt x = 0) :
    (x + x^3 + x^4 + x^5 + x^7) * (x + x^3 + x^4 + x^5 + x^7) = (x + x^4 + x^7) := by
  calc
    _ = (x + x^4 + x^7) + (x + x^4 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_92_92 (x : K) (hf : fAt x = 0) :
    (x + x^4 + x^7) * (x + x^4 + x^7) = ((1 : K) + x + x^3 + x^4 + x^5 + x^7) := by
  calc
    _ = ((1 : K) + x + x^3 + x^4 + x^5 + x^7) + ((1 : K) + x^2 + x^4 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_bb_ba (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^3 + x^4 + x^5 + x^7) * (x + x^3 + x^4 + x^5 + x^7) = (x^3 + x^5) := by
  calc
    _ = (x^3 + x^5) + (x + x^4 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_28_28 (x : K) (hf : fAt x = 0) :
    (x^3 + x^5) * (x^3 + x^5) = ((1 : K) + x^3 + x^5) := by
  calc
    _ = ((1 : K) + x^3 + x^5) + ((1 : K) + x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_29_29 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^3 + x^5) * ((1 : K) + x^3 + x^5) = (x^3 + x^5) := by
  calc
    _ = (x^3 + x^5) + ((1 : K) + x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_28_ba (x : K) (hf : fAt x = 0) :
    (x^3 + x^5) * (x + x^3 + x^4 + x^5 + x^7) = (x + x^4 + x^5 + x^6) := by
  calc
    _ = (x + x^4 + x^5 + x^6) + (x + x^2 + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_72_72 (x : K) (hf : fAt x = 0) :
    (x + x^4 + x^5 + x^6) * (x + x^4 + x^5 + x^6) = ((1 : K) + x^3 + x^6 + x^7) := by
  calc
    _ = ((1 : K) + x^3 + x^6 + x^7) + ((1 : K) + x + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_c9_c9 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^3 + x^6 + x^7) * ((1 : K) + x^3 + x^6 + x^7) = (x + x^3 + x^4 + x^6) := by
  calc
    _ = (x + x^3 + x^4 + x^6) + ((1 : K) + x^3 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_5a_ba (x : K) (hf : fAt x = 0) :
    (x + x^3 + x^4 + x^6) * (x + x^3 + x^4 + x^5 + x^7) = ((1 : K) + x^3 + x^5) := by
  calc
    _ = ((1 : K) + x^3 + x^5) + ((1 : K) + x + x^3 + x^4 + x^5) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_85 (x : K) (hf : fAt x = 0) : (x + x^3 + x^4 + x^5 + x^7)^85 = ((1 : K) + x^3 + x^5) := by
  have h1 : (x + x^3 + x^4 + x^5 + x^7)^1 = (x + x^3 + x^4 + x^5 + x^7) := pow_one _
  have h2 : (x + x^3 + x^4 + x^5 + x^7)^2 = (x + x^4 + x^7) := dbl 1 h1 (m_ba_ba x hf)
  have h5 : (x + x^3 + x^4 + x^5 + x^7)^5 = (x^3 + x^5) := dblOne 2 h2 (m_92_92 x hf) (m_bb_ba x hf)
  have h10 : (x + x^3 + x^4 + x^5 + x^7)^10 = ((1 : K) + x^3 + x^5) := dbl 5 h5 (m_28_28 x hf)
  have h21 : (x + x^3 + x^4 + x^5 + x^7)^21 = (x + x^4 + x^5 + x^6) := dblOne 10 h10 (m_29_29 x hf) (m_28_ba x hf)
  have h42 : (x + x^3 + x^4 + x^5 + x^7)^42 = ((1 : K) + x^3 + x^6 + x^7) := dbl 21 h21 (m_72_72 x hf)
  have h85 : (x + x^3 + x^4 + x^5 + x^7)^85 = ((1 : K) + x^3 + x^5) := dblOne 42 h42 (m_c9_c9 x hf) (m_5a_ba x hf)
  exact h85
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_85_ne_sum (x : K) (hf : fAt x = 0) : (x^3 + x^5) ≠ 0 := by
  have h : ((1 : K) + x + x^2)*fAt x + ((1 : K) + x^3 + x^5)*(x^3 + x^5) = 1 := by
    unfold fAt
    clear hf
    grind only
  intro hp
  rw [hf,hp,mul_zero,mul_zero,add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_85_ne (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^3 + x^5) ≠ ((1 : K)) := by
  intro h
  have hz : (x^3 + x^5) = 0 := calc
    _ = ((1 : K) + x^3 + x^5)+((1 : K)) := by clear hf h; grind only
    _ = ((1 : K))+((1 : K)) := congrArg (fun z : K => z+((1 : K))) h
    _ = 0 := by clear hf h; grind only
  exact w2_85_ne_sum x hf hz
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
theorem exclude (x : K) (hf : fAt x=0) (ht : x≠1) (d : ℕ)
    (hr : R x (x^d)=0) : False := by
  have h85 := pow_from_root d 85 (t85 x hf)
  rcases roots ht hr (splitLinear x hf) (splitConst x hf) with h | h
  · rw [h,w1_85 x hf] at h85
    exact w1_85_ne x hf h85
  · rw [h,w2_85 x hf] at h85
    exact w2_85_ne x hf h85
end F1a3
namespace Fb
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
def fAt (x : K) : K := ((1 : K) + x + x^3)
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_2_2 (x : K) (_hf : fAt x = 0) :
    (x) * (x) = (x^2) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_4_2 (x : K) (hf : fAt x = 0) :
    (x^2) * (x) = ((1 : K) + x) := by
  calc
    _ = ((1 : K) + x) + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_3_3 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x) * ((1 : K) + x) = ((1 : K) + x^2) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_5_2 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2) * (x) = ((1 : K)) := by
  calc
    _ = ((1 : K)) + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem t7 (x : K) (hf : fAt x = 0) : (x)^7 = ((1 : K)) := by
  have h1 : (x)^1 = (x) := pow_one _
  have h3 : (x)^3 = ((1 : K) + x) := dblOne 1 h1 (m_2_2 x hf) (m_4_2 x hf)
  have h7 : (x)^7 = ((1 : K)) := dblOne 3 h3 (m_3_3 x hf) (m_5_2 x hf)
  exact h7
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem sa (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*((1 : K) + x^2) = x^2 := by
  calc
    _ = x^2 + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem sb (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*((1 : K) + x) = x^3*(1+x) := by
  calc
    _ = x^3*(1+x) + ((1 : K) + x) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem u (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2)^2*((1 : K) + x^2) = (x + x^2) := by
  calc
    _ = (x + x^2) + ((1 : K) + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem v (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2)^2*((1 : K) + x)+((1 : K) + x)^2 = ((1 : K) + x + x^2) := by
  calc
    _ = ((1 : K) + x + x^2) + ((1 : K) + x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem j (x : K) (hf : fAt x = 0) :
    (x + x^2)^2*((1 : K) + x^2) = 1 := by
  calc
    _ = 1 + ((1 : K) + x + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem ct (x : K) (hf : fAt x = 0) :
    (x + x^2)^2*((1 : K) + x)+((1 : K) + x + x^2)^2 = ((1 : K) + x^2) := by
  calc
    _ = ((1 : K) + x^2) + (x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem ct_ne (x : K) (hf : fAt x = 0) : ((1 : K) + x^2) ≠ 0 := by
  have h : ((1 : K))*fAt x + (x)*((1 : K) + x^2) = 1 := by
    unfold fAt
    clear hf
    grind only
  intro hp
  rw [hf,hp,mul_zero,mul_zero,add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
theorem exclude (x : K) (hf : fAt x=0) (ht : x≠1) (d : ℕ)
    (hr : R x (x^d)=0) : False := by
  let y := x^d
  have hR : R x y=0 := hr
  have e2 : y^2 = ((1 : K) + x^2)*y+((1 : K) + x) := by
    apply mul_left_cancel₀ (s_ne_zero x ht)
    rw [mul_add,← mul_assoc,sa x hf,sb x hf]
    unfold R at hR
    clear hr hf ht
    grind only
  have e4 : y^4 = (x + x^2)*y+((1 : K) + x + x^2) := calc
    _ = (y^2)^2 := (pow_mul y 2 2)
    _ = (((1 : K) + x^2)^2*((1 : K) + x^2))*y+(((1 : K) + x^2)^2*((1 : K) + x)+((1 : K) + x)^2) := by
      rw [e2]
      have h : (((1 : K) + x^2)*y+((1 : K) + x))^2 = ((1 : K) + x^2)^2*y^2+((1 : K) + x)^2 := by
        clear * - x y
        grind only
      rw [h,e2]
      ring
    _ = _ := by rw [u x hf,v x hf]
  have e8 : y^8 = y+((1 : K) + x^2) := calc
    _ = (y^4)^2 := (pow_mul y 4 2)
    _ = ((x + x^2)^2*((1 : K) + x^2))*y+((x + x^2)^2*((1 : K) + x)+((1 : K) + x + x^2)^2) := by
      rw [e4]
      have h : ((x + x^2)*y+((1 : K) + x + x^2))^2 = (x + x^2)^2*y^2+((1 : K) + x + x^2)^2 := by
        clear * - x y
        grind only
      rw [h,e2]
      ring
    _ = _ := by rw [j x hf,ct x hf,one_mul]
  have h8 : y^8=y := by
    rw [show (8:ℕ)=7+1 by decide,pow_succ]
    change (x^d)^7*y=y
    rw [pow_from_root d 7 (t7 x hf),one_mul]
  have hb : y+((1 : K) + x^2)=y+0 := by rw [← e8,h8,add_zero]
  exact ct_ne x hf (add_left_cancel hb)
end Fb
namespace Fd
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
def fAt (x : K) : K := ((1 : K) + x^2 + x^3)
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_2_2 (x : K) (_hf : fAt x = 0) :
    (x) * (x) = (x^2) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_4_2 (x : K) (hf : fAt x = 0) :
    (x^2) * (x) = ((1 : K) + x^2) := by
  calc
    _ = ((1 : K) + x^2) + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_5_5 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2) * ((1 : K) + x^2) = (x + x^2) := by
  calc
    _ = (x + x^2) + ((1 : K) + x) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_6_2 (x : K) (hf : fAt x = 0) :
    (x + x^2) * (x) = ((1 : K)) := by
  calc
    _ = ((1 : K)) + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem t7 (x : K) (hf : fAt x = 0) : (x)^7 = ((1 : K)) := by
  have h1 : (x)^1 = (x) := pow_one _
  have h3 : (x)^3 = ((1 : K) + x^2) := dblOne 1 h1 (m_2_2 x hf) (m_4_2 x hf)
  have h7 : (x)^7 = ((1 : K)) := dblOne 3 h3 (m_5_5 x hf) (m_6_2 x hf)
  exact h7
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem sa (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*((1 : K) + x + x^2) = x^2 := by
  calc
    _ = x^2 + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem sb (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*((1 : K) + x^2) = x^3*(1+x) := by
  calc
    _ = x^3*(1+x) + ((1 : K) + x) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem u (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2)^2*((1 : K) + x + x^2) = ((1 : K) + x) := by
  calc
    _ = ((1 : K) + x) + (x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem v (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2)^2*((1 : K) + x^2)+((1 : K) + x^2)^2 = ((1 : K)) := by
  calc
    _ = ((1 : K)) + ((1 : K) + x^2 + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem j (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)^2*((1 : K) + x + x^2) = 1 := by
  calc
    _ = 1 + (x) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem ct (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)^2*((1 : K) + x^2)+((1 : K))^2 = ((1 : K) + x + x^2) := by
  calc
    _ = ((1 : K) + x + x^2) + ((1 : K) + x) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem ct_ne (x : K) (hf : fAt x = 0) : ((1 : K) + x + x^2) ≠ 0 := by
  have h : (x)*fAt x + ((1 : K) + x^2)*((1 : K) + x + x^2) = 1 := by
    unfold fAt
    clear hf
    grind only
  intro hp
  rw [hf,hp,mul_zero,mul_zero,add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
theorem exclude (x : K) (hf : fAt x=0) (ht : x≠1) (d : ℕ)
    (hr : R x (x^d)=0) : False := by
  let y := x^d
  have hR : R x y=0 := hr
  have e2 : y^2 = ((1 : K) + x + x^2)*y+((1 : K) + x^2) := by
    apply mul_left_cancel₀ (s_ne_zero x ht)
    rw [mul_add,← mul_assoc,sa x hf,sb x hf]
    unfold R at hR
    clear hr hf ht
    grind only
  have e4 : y^4 = ((1 : K) + x)*y+((1 : K)) := calc
    _ = (y^2)^2 := (pow_mul y 2 2)
    _ = (((1 : K) + x + x^2)^2*((1 : K) + x + x^2))*y+(((1 : K) + x + x^2)^2*((1 : K) + x^2)+((1 : K) + x^2)^2) := by
      rw [e2]
      have h : (((1 : K) + x + x^2)*y+((1 : K) + x^2))^2 = ((1 : K) + x + x^2)^2*y^2+((1 : K) + x^2)^2 := by
        clear * - x y
        grind only
      rw [h,e2]
      ring
    _ = _ := by rw [u x hf,v x hf]
  have e8 : y^8 = y+((1 : K) + x + x^2) := calc
    _ = (y^4)^2 := (pow_mul y 4 2)
    _ = (((1 : K) + x)^2*((1 : K) + x + x^2))*y+(((1 : K) + x)^2*((1 : K) + x^2)+((1 : K))^2) := by
      rw [e4]
      have h : (((1 : K) + x)*y+((1 : K)))^2 = ((1 : K) + x)^2*y^2+((1 : K))^2 := by
        clear * - x y
        grind only
      rw [h,e2]
      ring
    _ = _ := by rw [j x hf,ct x hf,one_mul]
  have h8 : y^8=y := by
    rw [show (8:ℕ)=7+1 by decide,pow_succ]
    change (x^d)^7*y=y
    rw [pow_from_root d 7 (t7 x hf),one_mul]
  have hb : y+((1 : K) + x + x^2)=y+0 := by rw [← e8,h8,add_zero]
  exact ct_ne x hf (add_left_cancel hb)
end Fd
namespace F25
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
def fAt (x : K) : K := ((1 : K) + x^2 + x^5)
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem splitLinear (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*(((1 : K) + x + x^3)+(x^2 + x^4)) = x^2 := by
  calc
    _ = x^2 + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem splitConst (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*((1 : K) + x + x^3)*(x^2 + x^4) = x^3*(1+x) := by
  calc
    _ = x^3*(1+x) + (x^2 + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_2_2 (x : K) (_hf : fAt x = 0) :
    (x) * (x) = (x^2) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_4_4 (x : K) (_hf : fAt x = 0) :
    (x^2) * (x^2) = (x^4) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_10_10 (x : K) (hf : fAt x = 0) :
    (x^4) * (x^4) = ((1 : K) + x^2 + x^3) := by
  calc
    _ = ((1 : K) + x^2 + x^3) + ((1 : K) + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_d_2 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x^2 + x^3) * (x) = (x + x^3 + x^4) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_1a_1a (x : K) (hf : fAt x = 0) :
    (x + x^3 + x^4) * (x + x^3 + x^4) = ((1 : K) + x) := by
  calc
    _ = ((1 : K) + x) + ((1 : K) + x + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem t_to_s (x : K) (hf : fAt x = 0) : (x)^18 = ((1 : K) + x) := by
  have h1 : (x)^1 = (x) := pow_one _
  have h2 : (x)^2 = (x^2) := dbl 1 h1 (m_2_2 x hf)
  have h4 : (x)^4 = (x^4) := dbl 2 h2 (m_4_4 x hf)
  have h9 : (x)^9 = (x + x^3 + x^4) := dblOne 4 h4 (m_10_10 x hf) (m_d_2 x hf)
  have h18 : (x)^18 = ((1 : K) + x) := dbl 9 h9 (m_1a_1a x hf)
  exact h18
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_b_b (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^3) * ((1 : K) + x + x^3) = ((1 : K) + x + x^2 + x^3) := by
  calc
    _ = ((1 : K) + x + x^2 + x^3) + (x) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_f_f (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^3) * ((1 : K) + x + x^2 + x^3) = ((1 : K) + x + x^2 + x^3 + x^4) := by
  calc
    _ = ((1 : K) + x + x^2 + x^3 + x^4) + (x) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_1f_1f (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^3 + x^4) * ((1 : K) + x + x^2 + x^3 + x^4) = (x + x^4) := by
  calc
    _ = (x + x^4) + ((1 : K) + x + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_12_b (x : K) (hf : fAt x = 0) :
    (x + x^4) * ((1 : K) + x + x^3) = ((1 : K) + x + x^2 + x^4) := by
  calc
    _ = ((1 : K) + x + x^2 + x^4) + ((1 : K) + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_17_17 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^4) * ((1 : K) + x + x^2 + x^4) = (x^3 + x^4) := by
  calc
    _ = (x^3 + x^4) + ((1 : K) + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_pow (x : K) (hf : fAt x = 0) : ((1 : K) + x + x^3)^18 = (x^3 + x^4) := by
  have h1 : ((1 : K) + x + x^3)^1 = ((1 : K) + x + x^3) := pow_one _
  have h2 : ((1 : K) + x + x^3)^2 = ((1 : K) + x + x^2 + x^3) := dbl 1 h1 (m_b_b x hf)
  have h4 : ((1 : K) + x + x^3)^4 = ((1 : K) + x + x^2 + x^3 + x^4) := dbl 2 h2 (m_f_f x hf)
  have h9 : ((1 : K) + x + x^3)^9 = ((1 : K) + x + x^2 + x^4) := dblOne 4 h4 (m_1f_1f x hf) (m_12_b x hf)
  have h18 : ((1 : K) + x + x^3)^18 = (x^3 + x^4) := dbl 9 h9 (m_17_17 x hf)
  exact h18
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_bad_sum (x : K) (hf : fAt x = 0) : (x + x^4) ≠ 0 := by
  have h : ((1 : K))*fAt x + (x)*(x + x^4) = 1 := by
    unfold fAt
    clear hf
    grind only
  intro hp
  rw [hf,hp,mul_zero,mul_zero,add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_bad (x : K) (hf : fAt x = 0) :
    (x^3 + x^4) ≠ (x + x^3) := by
  intro h
  have hz : (x + x^4) = 0 := calc
    _ = (x^3 + x^4)+(x + x^3) := by clear hf h; grind only
    _ = (x + x^3)+(x + x^3) := congrArg (fun z : K => z+(x + x^3)) h
    _ = 0 := by clear hf h; grind only
  exact w1_bad_sum x hf hz
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_sum (x : K) : 1+((1 : K) + x + x^3)=(x + x^3) := by grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_14_14 (x : K) (hf : fAt x = 0) :
    (x^2 + x^4) * (x^2 + x^4) = ((1 : K) + x^2 + x^3 + x^4) := by
  calc
    _ = ((1 : K) + x^2 + x^3 + x^4) + ((1 : K) + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_1d_1d (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^3 + x^4) * ((1 : K) + x^2 + x^3 + x^4) = (x + x^2 + x^4) := by
  calc
    _ = (x + x^2 + x^4) + ((1 : K) + x + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_16_16 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^4) * (x + x^2 + x^4) = ((1 : K) + x^3 + x^4) := by
  calc
    _ = ((1 : K) + x^3 + x^4) + ((1 : K) + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_19_14 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^3 + x^4) * (x^2 + x^4) = (x) := by
  calc
    _ = (x) + (x + x^2 + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_pow (x : K) (hf : fAt x = 0) : (x^2 + x^4)^18 = (x^2) := by
  have h1 : (x^2 + x^4)^1 = (x^2 + x^4) := pow_one _
  have h2 : (x^2 + x^4)^2 = ((1 : K) + x^2 + x^3 + x^4) := dbl 1 h1 (m_14_14 x hf)
  have h4 : (x^2 + x^4)^4 = (x + x^2 + x^4) := dbl 2 h2 (m_1d_1d x hf)
  have h9 : (x^2 + x^4)^9 = (x) := dblOne 4 h4 (m_16_16 x hf) (m_19_14 x hf)
  have h18 : (x^2 + x^4)^18 = (x^2) := dbl 9 h9 (m_2_2 x hf)
  exact h18
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_bad_sum (x : K) (hf : fAt x = 0) : ((1 : K) + x^4) ≠ 0 := by
  have h : ((1 : K) + x^2 + x^3)*fAt x + (x^3 + x^4)*((1 : K) + x^4) = 1 := by
    unfold fAt
    clear hf
    grind only
  intro hp
  rw [hf,hp,mul_zero,mul_zero,add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_bad (x : K) (hf : fAt x = 0) :
    (x^2) ≠ ((1 : K) + x^2 + x^4) := by
  intro h
  have hz : ((1 : K) + x^4) = 0 := calc
    _ = (x^2)+((1 : K) + x^2 + x^4) := by clear hf h; grind only
    _ = ((1 : K) + x^2 + x^4)+((1 : K) + x^2 + x^4) := congrArg (fun z : K => z+((1 : K) + x^2 + x^4)) h
    _ = 0 := by clear hf h; grind only
  exact w2_bad_sum x hf hz
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_sum (x : K) : 1+(x^2 + x^4)=((1 : K) + x^2 + x^4) := by grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
theorem exclude (x : K) (hf : fAt x=0) (ht : x≠1) (d : ℕ)
    (hr : R x (x^d)=0) (hh : 1+x^d=(1+x)^d) : False := by
  have he : (x^d)^18 = 1+x^d := by
    rw [hh,← t_to_s x hf,← pow_mul,← pow_mul,Nat.mul_comm]
  rcases roots ht hr (splitLinear x hf) (splitConst x hf) with h | h
  · rw [h,w1_pow x hf,w1_sum] at he
    exact w1_bad x hf he
  · rw [h,w2_pow x hf,w2_sum] at he
    exact w2_bad x hf he
end F25
namespace F29
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
def fAt (x : K) : K := ((1 : K) + x^3 + x^5)
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem splitLinear (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*(((1 : K) + x^2 + x^3)+(x + x^2 + x^4)) = x^2 := by
  calc
    _ = x^2 + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem splitConst (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*((1 : K) + x^2 + x^3)*(x + x^2 + x^4) = x^3*(1+x) := by
  calc
    _ = x^3*(1+x) + (x + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_2_2 (x : K) (_hf : fAt x = 0) :
    (x) * (x) = (x^2) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_4_2 (x : K) (_hf : fAt x = 0) :
    (x^2) * (x) = (x^3) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_8_8 (x : K) (hf : fAt x = 0) :
    (x^3) * (x^3) = (x + x^4) := by
  calc
    _ = (x + x^4) + (x) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_12_2 (x : K) (hf : fAt x = 0) :
    (x + x^4) * (x) = ((1 : K) + x^2 + x^3) := by
  calc
    _ = ((1 : K) + x^2 + x^3) + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_d_d (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^3) * ((1 : K) + x^2 + x^3) = ((1 : K) + x) := by
  calc
    _ = ((1 : K) + x) + (x) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem t_to_s (x : K) (hf : fAt x = 0) : (x)^14 = ((1 : K) + x) := by
  have h1 : (x)^1 = (x) := pow_one _
  have h3 : (x)^3 = (x^3) := dblOne 1 h1 (m_2_2 x hf) (m_4_2 x hf)
  have h7 : (x)^7 = ((1 : K) + x^2 + x^3) := dblOne 3 h3 (m_8_8 x hf) (m_12_2 x hf)
  have h14 : (x)^14 = ((1 : K) + x) := dbl 7 h7 (m_d_d x hf)
  exact h14
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_3_d (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x) * ((1 : K) + x^2 + x^3) = ((1 : K) + x + x^2 + x^4) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_17_17 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^4) * ((1 : K) + x + x^2 + x^4) = ((1 : K) + x + x^2 + x^3) := by
  calc
    _ = ((1 : K) + x + x^2 + x^3) + (x + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_f_d (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^3) * ((1 : K) + x^2 + x^3) = ((1 : K) + x^3 + x^4) := by
  calc
    _ = ((1 : K) + x^3 + x^4) + (x) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_19_19 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^3 + x^4) * ((1 : K) + x^3 + x^4) = ((1 : K) + x^3) := by
  calc
    _ = ((1 : K) + x^3) + (x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_pow (x : K) (hf : fAt x = 0) : ((1 : K) + x^2 + x^3)^14 = ((1 : K) + x^3) := by
  have h1 : ((1 : K) + x^2 + x^3)^1 = ((1 : K) + x^2 + x^3) := pow_one _
  have h3 : ((1 : K) + x^2 + x^3)^3 = ((1 : K) + x + x^2 + x^4) := dblOne 1 h1 (m_d_d x hf) (m_3_d x hf)
  have h7 : ((1 : K) + x^2 + x^3)^7 = ((1 : K) + x^3 + x^4) := dblOne 3 h3 (m_17_17 x hf) (m_f_d x hf)
  have h14 : ((1 : K) + x^2 + x^3)^14 = ((1 : K) + x^3) := dbl 7 h7 (m_19_19 x hf)
  exact h14
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_bad_sum (x : K) (hf : fAt x = 0) : ((1 : K) + x^2) ≠ 0 := by
  have h : ((1 : K))*fAt x + (x^3)*((1 : K) + x^2) = 1 := by
    unfold fAt
    clear hf
    grind only
  intro hp
  rw [hf,hp,mul_zero,mul_zero,add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_bad (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^3) ≠ (x^2 + x^3) := by
  intro h
  have hz : ((1 : K) + x^2) = 0 := calc
    _ = ((1 : K) + x^3)+(x^2 + x^3) := by clear hf h; grind only
    _ = (x^2 + x^3)+(x^2 + x^3) := congrArg (fun z : K => z+(x^2 + x^3)) h
    _ = 0 := by clear hf h; grind only
  exact w1_bad_sum x hf hz
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w1_sum (x : K) : 1+((1 : K) + x^2 + x^3)=(x^2 + x^3) := by grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_16_16 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^4) * (x + x^2 + x^4) = (x + x^2 + x^3) := by
  calc
    _ = (x + x^2 + x^3) + (x + x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_e_16 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3) * (x + x^2 + x^4) = ((1 : K) + x + x^3 + x^4) := by
  calc
    _ = ((1 : K) + x + x^3 + x^4) + ((1 : K) + x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_1b_1b (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^3 + x^4) * ((1 : K) + x + x^3 + x^4) = ((1 : K) + x^2 + x^3) := by
  calc
    _ = ((1 : K) + x^2 + x^3) + (x^3) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem m_d_16 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^3) * (x + x^2 + x^4) = (x^3) := by
  calc
    _ = (x^3) + (x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_pow (x : K) (hf : fAt x = 0) : (x + x^2 + x^4)^14 = (x + x^4) := by
  have h1 : (x + x^2 + x^4)^1 = (x + x^2 + x^4) := pow_one _
  have h3 : (x + x^2 + x^4)^3 = ((1 : K) + x + x^3 + x^4) := dblOne 1 h1 (m_16_16 x hf) (m_e_16 x hf)
  have h7 : (x + x^2 + x^4)^7 = (x^3) := dblOne 3 h3 (m_1b_1b x hf) (m_d_16 x hf)
  have h14 : (x + x^2 + x^4)^14 = (x + x^4) := dbl 7 h7 (m_8_8 x hf)
  exact h14
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_bad_sum (x : K) (hf : fAt x = 0) : ((1 : K) + x^2) ≠ 0 := by
  have h : ((1 : K))*fAt x + (x^3)*((1 : K) + x^2) = 1 := by
    unfold fAt
    clear hf
    grind only
  intro hp
  rw [hf,hp,mul_zero,mul_zero,add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_bad (x : K) (hf : fAt x = 0) :
    (x + x^4) ≠ ((1 : K) + x + x^2 + x^4) := by
  intro h
  have hz : ((1 : K) + x^2) = 0 := calc
    _ = (x + x^4)+((1 : K) + x + x^2 + x^4) := by clear hf h; grind only
    _ = ((1 : K) + x + x^2 + x^4)+((1 : K) + x + x^2 + x^4) := congrArg (fun z : K => z+((1 : K) + x + x^2 + x^4)) h
    _ = 0 := by clear hf h; grind only
  exact w2_bad_sum x hf hz
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem w2_sum (x : K) : 1+(x + x^2 + x^4)=((1 : K) + x + x^2 + x^4) := by grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
theorem exclude (x : K) (hf : fAt x=0) (ht : x≠1) (d : ℕ)
    (hr : R x (x^d)=0) (hh : 1+x^d=(1+x)^d) : False := by
  have he : (x^d)^14 = 1+x^d := by
    rw [hh,← t_to_s x hf,← pow_mul,← pow_mul,Nat.mul_comm]
  rcases roots ht hr (splitLinear x hf) (splitConst x hf) with h | h
  · rw [h,w1_pow x hf,w1_sum] at he
    exact w1_bad x hf he
  · rw [h,w2_pow x hf,w2_sum] at he
    exact w2_bad x hf he
end F29
namespace F1f
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
def fAt (x : K) : K := ((1 : K) + x + x^2 + x^3 + x^4)
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem splitLinear (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)*(((1 : K))+(x^3)) = x^2 := by
  calc
    _ = x^2 + ((1 : K)) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem splitConst (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x)*((1 : K))*(x^3) = x^3*(1+x) := by
  clear _hf
  grind only
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem carry_eval (x : K) (hf : fAt x=0) :
    Q6_2 x (x^3) = (x + x^2) := by
  calc
    _ = (x + x^2) + (x + x^3 + x^6 + x^9 + x^10 + x^12 + x^13 + x^17 + x^18 + x^22 + x^23 + x^27 + x^28 + x^32 + x^33 + x^34 + x^35 + x^36)*fAt x := by unfold Q6_2 fAt; clear hf; grind only
    _ = _ := by rw [hf,mul_zero,add_zero]
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
private theorem carry_ne (x : K) (hf : fAt x = 0) : (x + x^2) ≠ 0 := by
  have h : ((1 : K))*fAt x + ((1 : K) + x^2)*(x + x^2) = 1 := by
    unfold fAt
    clear hf
    grind only
  intro hp
  rw [hf,hp,mul_zero,mul_zero,add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 3000000 in set_option maxRecDepth 12000 in
theorem exclude (x : K) (hf : fAt x=0) (ht : x≠1) (d : ℕ)
    (hr : R x (x^d)=0) (hh : 1+x^d=(1+x)^d) (hq : Q6_2 x (x^d)=0) : False := by
  rcases roots ht hr (splitLinear x hf) (splitConst x hf) with h | h
  · have hz : (1:K)+1=0 := by clear hf ht hr hh hq h; grind only
    rw [h,hz] at hh
    exact (pow_ne_zero _ (s_ne_zero x ht)) hh.symm
  · rw [h,carry_eval x hf] at hq
    exact carry_ne x hf hq
end F1f
end H3.SmallFields
end

/- Proof module: H3Degree20Field. -/
section
namespace H3.Field20
variable {K : Type*} [Field K] [CharP K 2]
def fAt (x : K) : K := ((1 : K) + x + x^4 + x^8 + x^10 + x^12 + x^16 + x^19 + x^20)
def w1At (x : K) : K := (x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)
def w2At (x : K) : K := ((1 : K) + x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)
set_option maxHeartbeats 2000000 in
omit [CharP K 2] in
private theorem dbl {x a b : K} (k : ℕ) (h : x^k = a) (h2 : a*a=b) :
    x^(k+k) = b := by rw [pow_add, h, h2]
set_option maxHeartbeats 2000000 in
omit [CharP K 2] in
private theorem dblOne {x a b c : K} (k : ℕ) (h : x^k=a) (h2 : a*a=b) (h3 : b*x=c) :
    x^((k+k)+1) = c := by rw [pow_succ, pow_add, h, h2, h3]
set_option maxHeartbeats 2000000 in
private theorem m_3_3 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x) * ((1 : K) + x) = ((1 : K) + x^2) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_5_5 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x^2) * ((1 : K) + x^2) = ((1 : K) + x^4) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_11_3 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x^4) * ((1 : K) + x) = ((1 : K) + x + x^4 + x^5) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_33_33 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x + x^4 + x^5) * ((1 : K) + x + x^4 + x^5) = ((1 : K) + x^2 + x^8 + x^10) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_505_3 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x^2 + x^8 + x^10) * ((1 : K) + x) = ((1 : K) + x + x^2 + x^3 + x^8 + x^9 + x^10 + x^11) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_f0f_f0f (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^3 + x^8 + x^9 + x^10 + x^11) * ((1 : K) + x + x^2 + x^3 + x^8 + x^9 + x^10 + x^11) = ((1 : K) + x + x^2 + x^3 + x^4 + x^5 + x^9 + x^10 + x^11 + x^12 + x^13 + x^14 + x^16 + x^17) := by
  calc
    _ = ((1 : K) + x + x^2 + x^3 + x^4 + x^5 + x^9 + x^10 + x^11 + x^12 + x^13 + x^14 + x^16 + x^17) + (x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_37e3f_3 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^3 + x^4 + x^5 + x^9 + x^10 + x^11 + x^12 + x^13 + x^14 + x^16 + x^17) * ((1 : K) + x) = ((1 : K) + x^6 + x^9 + x^15 + x^16 + x^18) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_58241_58241 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^6 + x^9 + x^15 + x^16 + x^18) * ((1 : K) + x^6 + x^9 + x^15 + x^16 + x^18) = ((1 : K) + x^2 + x^7 + x^9 + x^11 + x^12 + x^13 + x^16 + x^19) := by
  calc
    _ = ((1 : K) + x^2 + x^7 + x^9 + x^11 + x^12 + x^13 + x^16 + x^19) + (x^2 + x^3 + x^4 + x^5 + x^8 + x^9 + x^12 + x^13 + x^14 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_93a85_93a85 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^7 + x^9 + x^11 + x^12 + x^13 + x^16 + x^19) * ((1 : K) + x^2 + x^7 + x^9 + x^11 + x^12 + x^13 + x^16 + x^19) = ((1 : K) + x^2 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^12 + x^14 + x^18) := by
  calc
    _ = ((1 : K) + x^2 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^12 + x^14 + x^18) + (x^2 + x^3 + x^4 + x^9 + x^10 + x^12 + x^13 + x^15 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_457f5_3 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x^2 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^12 + x^14 + x^18) * ((1 : K) + x) = ((1 : K) + x + x^2 + x^3 + x^4 + x^11 + x^12 + x^13 + x^14 + x^15 + x^18 + x^19) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_cf81f_cf81f (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^3 + x^4 + x^11 + x^12 + x^13 + x^14 + x^15 + x^18 + x^19) * ((1 : K) + x + x^2 + x^3 + x^4 + x^11 + x^12 + x^13 + x^14 + x^15 + x^18 + x^19) = ((1 : K) + x + x^3 + x^5 + x^7 + x^9 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19) := by
  calc
    _ = ((1 : K) + x + x^3 + x^5 + x^7 + x^9 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19) + (x + x^3 + x^6 + x^7 + x^10 + x^14 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_fc2ab_fc2ab (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^3 + x^5 + x^7 + x^9 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19) * ((1 : K) + x + x^3 + x^5 + x^7 + x^9 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19) = (x^2 + x^3 + x^4 + x^5 + x^7 + x^9 + x^10 + x^14 + x^15 + x^16 + x^19) := by
  calc
    _ = (x^2 + x^3 + x^4 + x^5 + x^7 + x^9 + x^10 + x^14 + x^15 + x^16 + x^19) + ((1 : K) + x + x^2 + x^7 + x^13 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_9c6bc_9c6bc (x : K) (hf : fAt x = 0) :
    (x^2 + x^3 + x^4 + x^5 + x^7 + x^9 + x^10 + x^14 + x^15 + x^16 + x^19) * (x^2 + x^3 + x^4 + x^5 + x^7 + x^9 + x^10 + x^14 + x^15 + x^16 + x^19) = (x^2 + x^4 + x^6 + x^7 + x^9 + x^11 + x^12 + x^15 + x^19) := by
  calc
    _ = (x^2 + x^4 + x^6 + x^7 + x^9 + x^11 + x^12 + x^15 + x^19) + (x^2 + x^3 + x^4 + x^5 + x^12 + x^13 + x^15 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_89ad4_89ad4 (x : K) (hf : fAt x = 0) :
    (x^2 + x^4 + x^6 + x^7 + x^9 + x^11 + x^12 + x^15 + x^19) * (x^2 + x^4 + x^6 + x^7 + x^9 + x^11 + x^12 + x^15 + x^19) = ((1 : K) + x + x^2 + x^4 + x^5 + x^6 + x^8 + x^9 + x^10 + x^11 + x^12 + x^14 + x^16 + x^17 + x^18) := by
  calc
    _ = ((1 : K) + x + x^2 + x^4 + x^5 + x^6 + x^8 + x^9 + x^10 + x^11 + x^12 + x^14 + x^16 + x^17 + x^18) + ((1 : K) + x^2 + x^3 + x^5 + x^6 + x^8 + x^9 + x^10 + x^11 + x^13 + x^15 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_75f77_3 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^4 + x^5 + x^6 + x^8 + x^9 + x^10 + x^11 + x^12 + x^14 + x^16 + x^17 + x^18) * ((1 : K) + x) = ((1 : K) + x^3 + x^4 + x^7 + x^8 + x^13 + x^14 + x^15 + x^16 + x^19) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_9e199_9e199 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^3 + x^4 + x^7 + x^8 + x^13 + x^14 + x^15 + x^16 + x^19) * ((1 : K) + x^3 + x^4 + x^7 + x^8 + x^13 + x^14 + x^15 + x^16 + x^19) = (x^3 + x^4 + x^5 + x^6 + x^7 + x^9 + x^10 + x^11 + x^12 + x^13 + x^15 + x^19) := by
  calc
    _ = (x^3 + x^4 + x^5 + x^6 + x^7 + x^9 + x^10 + x^11 + x^12 + x^13 + x^15 + x^19) + ((1 : K) + x + x^2 + x^6 + x^12 + x^13 + x^15 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_8bef8_8bef8 (x : K) (hf : fAt x = 0) :
    (x^3 + x^4 + x^5 + x^6 + x^7 + x^9 + x^10 + x^11 + x^12 + x^13 + x^15 + x^19) * (x^3 + x^4 + x^5 + x^6 + x^7 + x^9 + x^10 + x^11 + x^12 + x^13 + x^15 + x^19) = (x + x^3 + x^4 + x^8 + x^9 + x^11 + x^12 + x^13 + x^14 + x^17) := by
  calc
    _ = (x + x^3 + x^4 + x^8 + x^9 + x^11 + x^12 + x^13 + x^14 + x^17) + (x + x^2 + x^4 + x^8 + x^9 + x^10 + x^11 + x^13 + x^15 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_27b1a_3 (x : K) (_hf : fAt x = 0) :
    (x + x^3 + x^4 + x^8 + x^9 + x^11 + x^12 + x^13 + x^14 + x^17) * ((1 : K) + x) = (x + x^2 + x^3 + x^5 + x^8 + x^10 + x^11 + x^15 + x^17 + x^18) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_68d2e_68d2e (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^5 + x^8 + x^10 + x^11 + x^15 + x^17 + x^18) * (x + x^2 + x^3 + x^5 + x^8 + x^10 + x^11 + x^15 + x^17 + x^18) = (x^3 + x^5 + x^11 + x^14 + x^15 + x^18) := by
  calc
    _ = (x^3 + x^5 + x^11 + x^14 + x^15 + x^18) + (x^2 + x^4 + x^8 + x^9 + x^10 + x^12 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_4c828_3 (x : K) (_hf : fAt x = 0) :
    (x^3 + x^5 + x^11 + x^14 + x^15 + x^18) * ((1 : K) + x) = (x^3 + x^4 + x^5 + x^6 + x^11 + x^12 + x^14 + x^16 + x^18 + x^19) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_d5878_d5878 (x : K) (hf : fAt x = 0) :
    (x^3 + x^4 + x^5 + x^6 + x^11 + x^12 + x^14 + x^16 + x^18 + x^19) * (x^3 + x^4 + x^5 + x^6 + x^11 + x^12 + x^14 + x^16 + x^18 + x^19) = ((1 : K) + x^2 + x^3 + x^4 + x^5 + x^8 + x^9 + x^10 + x^11 + x^14 + x^15 + x^18 + x^19) := by
  calc
    _ = ((1 : K) + x^2 + x^3 + x^4 + x^5 + x^8 + x^9 + x^10 + x^11 + x^14 + x^15 + x^18 + x^19) + ((1 : K) + x + x^3 + x^4 + x^5 + x^7 + x^8 + x^10 + x^11 + x^12 + x^14 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_ccf3d_3 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^3 + x^4 + x^5 + x^8 + x^9 + x^10 + x^11 + x^14 + x^15 + x^18 + x^19) * ((1 : K) + x) = (x^2 + x^4 + x^6 + x^10 + x^14 + x^18 + x^19) := by
  calc
    _ = (x^2 + x^4 + x^6 + x^10 + x^14 + x^18 + x^19) + (1 : K) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_c4454_c4454 (x : K) (hf : fAt x = 0) :
    (x^2 + x^4 + x^6 + x^10 + x^14 + x^18 + x^19) * (x^2 + x^4 + x^6 + x^10 + x^14 + x^18 + x^19) = (x^4 + x^10 + x^13 + x^14 + x^15 + x^16) := by
  calc
    _ = (x^4 + x^10 + x^13 + x^14 + x^15 + x^16) + (x^8 + x^9 + x^14 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_1e410_1e410 (x : K) (hf : fAt x = 0) :
    (x^4 + x^10 + x^13 + x^14 + x^15 + x^16) * (x^4 + x^10 + x^13 + x^14 + x^15 + x^16) = (x + x^2 + x^3 + x^8 + x^9 + x^12 + x^13 + x^14 + x^15 + x^19) := by
  calc
    _ = (x + x^2 + x^3 + x^8 + x^9 + x^12 + x^13 + x^14 + x^15 + x^19) + (x + x^3 + x^4 + x^7 + x^11 + x^12) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_8f30e_3 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^8 + x^9 + x^12 + x^13 + x^14 + x^15 + x^19) * ((1 : K) + x) = (1 : K) := by
  calc
    _ = (1 : K) + (1 : K) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem basePower (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)^95325 = (1 : K) := by
  have h1 : ((1 : K) + x)^1 = ((1 : K) + x) := pow_one _
  have h2 : ((1 : K) + x)^2 = ((1 : K) + x^2) := dbl 1 h1 (m_3_3 x hf)
  have h5 : ((1 : K) + x)^5 = ((1 : K) + x + x^4 + x^5) := dblOne 2 h2 (m_5_5 x hf) (m_11_3 x hf)
  have h11 : ((1 : K) + x)^11 = ((1 : K) + x + x^2 + x^3 + x^8 + x^9 + x^10 + x^11) := dblOne 5 h5 (m_33_33 x hf) (m_505_3 x hf)
  have h23 : ((1 : K) + x)^23 = ((1 : K) + x^6 + x^9 + x^15 + x^16 + x^18) := dblOne 11 h11 (m_f0f_f0f x hf) (m_37e3f_3 x hf)
  have h46 : ((1 : K) + x)^46 = ((1 : K) + x^2 + x^7 + x^9 + x^11 + x^12 + x^13 + x^16 + x^19) := dbl 23 h23 (m_58241_58241 x hf)
  have h93 : ((1 : K) + x)^93 = ((1 : K) + x + x^2 + x^3 + x^4 + x^11 + x^12 + x^13 + x^14 + x^15 + x^18 + x^19) := dblOne 46 h46 (m_93a85_93a85 x hf) (m_457f5_3 x hf)
  have h186 : ((1 : K) + x)^186 = ((1 : K) + x + x^3 + x^5 + x^7 + x^9 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19) := dbl 93 h93 (m_cf81f_cf81f x hf)
  have h372 : ((1 : K) + x)^372 = (x^2 + x^3 + x^4 + x^5 + x^7 + x^9 + x^10 + x^14 + x^15 + x^16 + x^19) := dbl 186 h186 (m_fc2ab_fc2ab x hf)
  have h744 : ((1 : K) + x)^744 = (x^2 + x^4 + x^6 + x^7 + x^9 + x^11 + x^12 + x^15 + x^19) := dbl 372 h372 (m_9c6bc_9c6bc x hf)
  have h1489 : ((1 : K) + x)^1489 = ((1 : K) + x^3 + x^4 + x^7 + x^8 + x^13 + x^14 + x^15 + x^16 + x^19) := dblOne 744 h744 (m_89ad4_89ad4 x hf) (m_75f77_3 x hf)
  have h2978 : ((1 : K) + x)^2978 = (x^3 + x^4 + x^5 + x^6 + x^7 + x^9 + x^10 + x^11 + x^12 + x^13 + x^15 + x^19) := dbl 1489 h1489 (m_9e199_9e199 x hf)
  have h5957 : ((1 : K) + x)^5957 = (x + x^2 + x^3 + x^5 + x^8 + x^10 + x^11 + x^15 + x^17 + x^18) := dblOne 2978 h2978 (m_8bef8_8bef8 x hf) (m_27b1a_3 x hf)
  have h11915 : ((1 : K) + x)^11915 = (x^3 + x^4 + x^5 + x^6 + x^11 + x^12 + x^14 + x^16 + x^18 + x^19) := dblOne 5957 h5957 (m_68d2e_68d2e x hf) (m_4c828_3 x hf)
  have h23831 : ((1 : K) + x)^23831 = (x^2 + x^4 + x^6 + x^10 + x^14 + x^18 + x^19) := dblOne 11915 h11915 (m_d5878_d5878 x hf) (m_ccf3d_3 x hf)
  have h47662 : ((1 : K) + x)^47662 = (x^4 + x^10 + x^13 + x^14 + x^15 + x^16) := dbl 23831 h23831 (m_c4454_c4454 x hf)
  have h95325 : ((1 : K) + x)^95325 = (1 : K) := dblOne 47662 h47662 (m_1e410_1e410 x hf) (m_8f30e_3 x hf)
  exact h95325
set_option maxHeartbeats 2000000 in
private theorem m_ca391_ca391 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) * ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) = (x + x^3 + x^4 + x^6 + x^7 + x^12 + x^15 + x^19) := by
  calc
    _ = (x + x^3 + x^4 + x^6 + x^7 + x^12 + x^15 + x^19) + ((1 : K) + x^3 + x^4 + x^5 + x^8 + x^10 + x^14 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_890da_890da (x : K) (hf : fAt x = 0) :
    (x + x^3 + x^4 + x^6 + x^7 + x^12 + x^15 + x^19) * (x + x^3 + x^4 + x^6 + x^7 + x^12 + x^15 + x^19) = (x + x^3 + x^4 + x^6 + x^10 + x^12 + x^13 + x^18 + x^19) := by
  calc
    _ = (x + x^3 + x^4 + x^6 + x^10 + x^12 + x^13 + x^18 + x^19) + (x + x^3 + x^5 + x^6 + x^8 + x^9 + x^10 + x^11 + x^13 + x^15 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_c345a_ca391 (x : K) (hf : fAt x = 0) :
    (x + x^3 + x^4 + x^6 + x^10 + x^12 + x^13 + x^18 + x^19) * ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) = (x + x^4 + x^5 + x^6 + x^7 + x^10 + x^11) := by
  calc
    _ = (x + x^4 + x^5 + x^6 + x^7 + x^10 + x^11) + (x^3 + x^4 + x^5 + x^6 + x^8 + x^9 + x^10 + x^11 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_cf2_cf2 (x : K) (hf : fAt x = 0) :
    (x + x^4 + x^5 + x^6 + x^7 + x^10 + x^11) * (x + x^4 + x^5 + x^6 + x^7 + x^10 + x^11) = (x + x^2 + x^3 + x^5 + x^6 + x^8 + x^9 + x^11 + x^13 + x^17 + x^18) := by
  calc
    _ = (x + x^2 + x^3 + x^5 + x^6 + x^8 + x^9 + x^11 + x^13 + x^17 + x^18) + (x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_62b6e_ca391 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^5 + x^6 + x^8 + x^9 + x^11 + x^13 + x^17 + x^18) * ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) = (x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 + x^14 + x^17 + x^18) := by
  calc
    _ = (x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 + x^14 + x^17 + x^18) + (x + x^3 + x^6 + x^8 + x^9 + x^10 + x^11 + x^12 + x^16 + x^17) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_64ff0_64ff0 (x : K) (hf : fAt x = 0) :
    (x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 + x^14 + x^17 + x^18) * (x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 + x^14 + x^17 + x^18) = (x + x^3 + x^4 + x^7 + x^8 + x^10 + x^11 + x^12 + x^15 + x^16 + x^19) := by
  calc
    _ = (x + x^3 + x^4 + x^7 + x^8 + x^10 + x^11 + x^12 + x^15 + x^16 + x^19) + (x + x^2 + x^4 + x^6 + x^8 + x^12 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_99d9a_ca391 (x : K) (hf : fAt x = 0) :
    (x + x^3 + x^4 + x^7 + x^8 + x^10 + x^11 + x^12 + x^15 + x^16 + x^19) * ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) = (x^3 + x^4 + x^10 + x^13 + x^14 + x^15 + x^19) := by
  calc
    _ = (x^3 + x^4 + x^10 + x^13 + x^14 + x^15 + x^19) + (x + x^2 + x^3 + x^4 + x^5 + x^7 + x^8 + x^10 + x^12 + x^14 + x^15 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_8e418_8e418 (x : K) (hf : fAt x = 0) :
    (x^3 + x^4 + x^10 + x^13 + x^14 + x^15 + x^19) * (x^3 + x^4 + x^10 + x^13 + x^14 + x^15 + x^19) = ((1 : K) + x + x^2 + x^3 + x^4 + x^5 + x^8 + x^10 + x^11 + x^12 + x^13 + x^18) := by
  calc
    _ = ((1 : K) + x + x^2 + x^3 + x^4 + x^5 + x^8 + x^10 + x^11 + x^12 + x^13 + x^18) + ((1 : K) + x^2 + x^5 + x^6 + x^7 + x^9 + x^10 + x^11 + x^13 + x^15 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_43d3f_43d3f (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^3 + x^4 + x^5 + x^8 + x^10 + x^11 + x^12 + x^13 + x^18) * ((1 : K) + x + x^2 + x^3 + x^4 + x^5 + x^8 + x^10 + x^11 + x^12 + x^13 + x^18) = (x + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 + x^14 + x^15 + x^17 + x^18) := by
  calc
    _ = (x + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 + x^14 + x^15 + x^17 + x^18) + ((1 : K) + x^2 + x^4 + x^6 + x^9 + x^11 + x^13 + x^14 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_6cffa_ca391 (x : K) (hf : fAt x = 0) :
    (x + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 + x^14 + x^15 + x^17 + x^18) * ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) = (x^2 + x^4 + x^5 + x^7 + x^9 + x^10 + x^15 + x^16) := by
  calc
    _ = (x^2 + x^4 + x^5 + x^7 + x^9 + x^10 + x^15 + x^16) + (x + x^3 + x^4 + x^5 + x^10 + x^11 + x^13 + x^14 + x^16 + x^17) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_186b4_186b4 (x : K) (hf : fAt x = 0) :
    (x^2 + x^4 + x^5 + x^7 + x^9 + x^10 + x^15 + x^16) * (x^2 + x^4 + x^5 + x^7 + x^9 + x^10 + x^15 + x^16) = (x + x^2 + x^3 + x^5 + x^7 + x^10 + x^11 + x^12 + x^13 + x^14 + x^17) := by
  calc
    _ = (x + x^2 + x^3 + x^5 + x^7 + x^10 + x^11 + x^12 + x^13 + x^14 + x^17) + (x + x^3 + x^8 + x^11 + x^12) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_27cae_27cae (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^5 + x^7 + x^10 + x^11 + x^12 + x^13 + x^14 + x^17) * (x + x^2 + x^3 + x^5 + x^7 + x^10 + x^11 + x^12 + x^13 + x^14 + x^17) = ((1 : K) + x + x^3 + x^11 + x^12 + x^13 + x^16 + x^18 + x^19) := by
  calc
    _ = ((1 : K) + x + x^3 + x^11 + x^12 + x^13 + x^16 + x^18 + x^19) + ((1 : K) + x^2 + x^8 + x^9 + x^11 + x^12 + x^13 + x^14) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_d380b_d380b (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^3 + x^11 + x^12 + x^13 + x^16 + x^18 + x^19) * ((1 : K) + x + x^3 + x^11 + x^12 + x^13 + x^16 + x^18 + x^19) = (x^3 + x^7 + x^8 + x^12 + x^17) := by
  calc
    _ = (x^3 + x^7 + x^8 + x^12 + x^17) + ((1 : K) + x + x^3 + x^5 + x^10 + x^11 + x^12 + x^14 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_21188_21188 (x : K) (hf : fAt x = 0) :
    (x^3 + x^7 + x^8 + x^12 + x^17) * (x^3 + x^7 + x^8 + x^12 + x^17) = ((1 : K) + x^2 + x^6 + x^7 + x^8 + x^11 + x^15 + x^18) := by
  calc
    _ = ((1 : K) + x^2 + x^6 + x^7 + x^8 + x^11 + x^15 + x^18) + ((1 : K) + x + x^4 + x^7 + x^9 + x^11 + x^12 + x^13 + x^14) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_489c5_ca391 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^6 + x^7 + x^8 + x^11 + x^15 + x^18) * ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) = (x + x^5 + x^6 + x^9 + x^13 + x^14 + x^15 + x^16 + x^18) := by
  calc
    _ = (x + x^5 + x^6 + x^9 + x^13 + x^14 + x^15 + x^16 + x^18) + ((1 : K) + x^2 + x^3 + x^4 + x^7 + x^8 + x^11 + x^14 + x^17) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_5e262_5e262 (x : K) (hf : fAt x = 0) :
    (x + x^5 + x^6 + x^9 + x^13 + x^14 + x^15 + x^16 + x^18) * (x + x^5 + x^6 + x^9 + x^13 + x^14 + x^15 + x^16 + x^18) = (x^4 + x^5 + x^8 + x^10 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18) := by
  calc
    _ = (x^4 + x^5 + x^8 + x^10 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18) + (x^2 + x^3 + x^5 + x^7 + x^9 + x^12 + x^13 + x^14 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_7f530_7f530 (x : K) (hf : fAt x = 0) :
    (x^4 + x^5 + x^8 + x^10 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18) * (x^4 + x^5 + x^8 + x^10 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18) = (x + x^5 + x^7 + x^11 + x^12 + x^13 + x^17 + x^18 + x^19) := by
  calc
    _ = (x + x^5 + x^7 + x^11 + x^12 + x^13 + x^17 + x^18 + x^19) + (x + x^2 + x^3 + x^4 + x^5 + x^11 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_e38a2_ca391 (x : K) (hf : fAt x = 0) :
    (x + x^5 + x^7 + x^11 + x^12 + x^13 + x^17 + x^18 + x^19) * ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) = ((1 : K) + x^2 + x^5 + x^6 + x^7 + x^8 + x^9 + x^11 + x^13 + x^15 + x^16 + x^18 + x^19) := by
  calc
    _ = ((1 : K) + x^2 + x^5 + x^6 + x^7 + x^8 + x^9 + x^11 + x^13 + x^15 + x^16 + x^18 + x^19) + ((1 : K) + x^2 + x^3 + x^5 + x^6 + x^8 + x^9 + x^10 + x^11 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_dabe5_dabe5 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^5 + x^6 + x^7 + x^8 + x^9 + x^11 + x^13 + x^15 + x^16 + x^18 + x^19) * ((1 : K) + x^2 + x^5 + x^6 + x^7 + x^8 + x^9 + x^11 + x^13 + x^15 + x^16 + x^18 + x^19) = (x + x^2 + x^5 + x^6 + x^11 + x^12 + x^13 + x^16 + x^17) := by
  calc
    _ = (x + x^2 + x^5 + x^6 + x^11 + x^12 + x^13 + x^16 + x^17) + ((1 : K) + x^2 + x^3 + x^4 + x^7 + x^8 + x^9 + x^11 + x^12 + x^14 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_33866_ca391 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^5 + x^6 + x^11 + x^12 + x^13 + x^16 + x^17) * ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) = ((1 : K) + x^4 + x^7 + x^9 + x^10 + x^14 + x^15 + x^16 + x^17) := by
  calc
    _ = ((1 : K) + x^4 + x^7 + x^9 + x^10 + x^14 + x^15 + x^16 + x^17) + ((1 : K) + x^2 + x^3 + x^4 + x^5 + x^8 + x^11 + x^12 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_3c691_3c691 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^4 + x^7 + x^9 + x^10 + x^14 + x^15 + x^16 + x^17) * ((1 : K) + x^4 + x^7 + x^9 + x^10 + x^14 + x^15 + x^16 + x^17) = (x + x^2 + x^5 + x^6 + x^11 + x^14 + x^15 + x^17 + x^19) := by
  calc
    _ = (x + x^2 + x^5 + x^6 + x^11 + x^14 + x^15 + x^17 + x^19) + ((1 : K) + x^2 + x^3 + x^5 + x^6 + x^9 + x^13 + x^14) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_ac866_ca391 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^5 + x^6 + x^11 + x^14 + x^15 + x^17 + x^19) * ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) = ((1 : K) + x^2 + x^9 + x^12 + x^17) := by
  calc
    _ = ((1 : K) + x^2 + x^9 + x^12 + x^17) + ((1 : K) + x^4 + x^5 + x^6 + x^7 + x^9 + x^11 + x^12 + x^13 + x^14 + x^16 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_21205_21205 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^9 + x^12 + x^17) * ((1 : K) + x^2 + x^9 + x^12 + x^17) = (x^2 + x^4 + x^7 + x^8 + x^11 + x^14 + x^15 + x^16) := by
  calc
    _ = (x^2 + x^4 + x^7 + x^8 + x^11 + x^14 + x^15 + x^16) + ((1 : K) + x + x^4 + x^7 + x^9 + x^11 + x^12 + x^13 + x^14) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_1c994_1c994 (x : K) (hf : fAt x = 0) :
    (x^2 + x^4 + x^7 + x^8 + x^11 + x^14 + x^15 + x^16) * (x^2 + x^4 + x^7 + x^8 + x^11 + x^14 + x^15 + x^16) = (x + x^3 + x^4 + x^6 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17) := by
  calc
    _ = (x + x^3 + x^4 + x^6 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17) + (x + x^2 + x^5 + x^6 + x^7 + x^11 + x^12) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_3f85a_ca391 (x : K) (hf : fAt x = 0) :
    (x + x^3 + x^4 + x^6 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17) * ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) = ((1 : K) + x + x^2 + x^3 + x^4 + x^6 + x^9 + x^10 + x^11 + x^12 + x^13 + x^14 + x^15 + x^17 + x^18 + x^19) := by
  calc
    _ = ((1 : K) + x + x^2 + x^3 + x^4 + x^6 + x^9 + x^10 + x^11 + x^12 + x^13 + x^14 + x^15 + x^17 + x^18 + x^19) + ((1 : K) + x + x^4 + x^5 + x^6 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem w1Power (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^95325 = ((1 : K) + x + x^2 + x^3 + x^4 + x^6 + x^9 + x^10 + x^11 + x^12 + x^13 + x^14 + x^15 + x^17 + x^18 + x^19) := by
  have h1 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^1 = ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) := pow_one _
  have h2 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^2 = (x + x^3 + x^4 + x^6 + x^7 + x^12 + x^15 + x^19) := dbl 1 h1 (m_ca391_ca391 x hf)
  have h5 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^5 = (x + x^4 + x^5 + x^6 + x^7 + x^10 + x^11) := dblOne 2 h2 (m_890da_890da x hf) (m_c345a_ca391 x hf)
  have h11 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^11 = (x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 + x^14 + x^17 + x^18) := dblOne 5 h5 (m_cf2_cf2 x hf) (m_62b6e_ca391 x hf)
  have h23 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^23 = (x^3 + x^4 + x^10 + x^13 + x^14 + x^15 + x^19) := dblOne 11 h11 (m_64ff0_64ff0 x hf) (m_99d9a_ca391 x hf)
  have h46 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^46 = ((1 : K) + x + x^2 + x^3 + x^4 + x^5 + x^8 + x^10 + x^11 + x^12 + x^13 + x^18) := dbl 23 h23 (m_8e418_8e418 x hf)
  have h93 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^93 = (x^2 + x^4 + x^5 + x^7 + x^9 + x^10 + x^15 + x^16) := dblOne 46 h46 (m_43d3f_43d3f x hf) (m_6cffa_ca391 x hf)
  have h186 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^186 = (x + x^2 + x^3 + x^5 + x^7 + x^10 + x^11 + x^12 + x^13 + x^14 + x^17) := dbl 93 h93 (m_186b4_186b4 x hf)
  have h372 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^372 = ((1 : K) + x + x^3 + x^11 + x^12 + x^13 + x^16 + x^18 + x^19) := dbl 186 h186 (m_27cae_27cae x hf)
  have h744 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^744 = (x^3 + x^7 + x^8 + x^12 + x^17) := dbl 372 h372 (m_d380b_d380b x hf)
  have h1489 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^1489 = (x + x^5 + x^6 + x^9 + x^13 + x^14 + x^15 + x^16 + x^18) := dblOne 744 h744 (m_21188_21188 x hf) (m_489c5_ca391 x hf)
  have h2978 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^2978 = (x^4 + x^5 + x^8 + x^10 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18) := dbl 1489 h1489 (m_5e262_5e262 x hf)
  have h5957 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^5957 = ((1 : K) + x^2 + x^5 + x^6 + x^7 + x^8 + x^9 + x^11 + x^13 + x^15 + x^16 + x^18 + x^19) := dblOne 2978 h2978 (m_7f530_7f530 x hf) (m_e38a2_ca391 x hf)
  have h11915 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^11915 = ((1 : K) + x^4 + x^7 + x^9 + x^10 + x^14 + x^15 + x^16 + x^17) := dblOne 5957 h5957 (m_dabe5_dabe5 x hf) (m_33866_ca391 x hf)
  have h23831 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^23831 = ((1 : K) + x^2 + x^9 + x^12 + x^17) := dblOne 11915 h11915 (m_3c691_3c691 x hf) (m_ac866_ca391 x hf)
  have h47662 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^47662 = (x^2 + x^4 + x^7 + x^8 + x^11 + x^14 + x^15 + x^16) := dbl 23831 h23831 (m_21205_21205 x hf)
  have h95325 : ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19)^95325 = ((1 : K) + x + x^2 + x^3 + x^4 + x^6 + x^9 + x^10 + x^11 + x^12 + x^13 + x^14 + x^15 + x^17 + x^18 + x^19) := dblOne 47662 h47662 (m_1c994_1c994 x hf) (m_3f85a_ca391 x hf)
  exact h95325
set_option maxHeartbeats 2000000 in
private theorem m_4509c_4509c (x : K) (hf : fAt x = 0) :
    (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) * (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) = ((1 : K) + x^2 + x^5 + x^9 + x^10 + x^11 + x^12 + x^13 + x^16 + x^17 + x^18 + x^19) := by
  calc
    _ = ((1 : K) + x^2 + x^5 + x^9 + x^10 + x^11 + x^12 + x^13 + x^16 + x^17 + x^18 + x^19) + ((1 : K) + x + x^6 + x^7 + x^8 + x^9 + x^11 + x^13 + x^14 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_f3e25_f3e25 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^5 + x^9 + x^10 + x^11 + x^12 + x^13 + x^16 + x^17 + x^18 + x^19) * ((1 : K) + x^2 + x^5 + x^9 + x^10 + x^11 + x^12 + x^13 + x^16 + x^17 + x^18 + x^19) = (x^3 + x^7 + x^9 + x^10 + x^11 + x^14 + x^16 + x^18) := by
  calc
    _ = (x^3 + x^7 + x^9 + x^10 + x^11 + x^14 + x^16 + x^18) + ((1 : K) + x + x^2 + x^5 + x^7 + x^9 + x^10 + x^13 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_54e88_4509c (x : K) (hf : fAt x = 0) :
    (x^3 + x^7 + x^9 + x^10 + x^11 + x^14 + x^16 + x^18) * (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) = (x^2 + x^3 + x^6 + x^7 + x^9 + x^16) := by
  calc
    _ = (x^2 + x^3 + x^6 + x^7 + x^9 + x^16) + (x^2 + x^5 + x^9 + x^12 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_102cc_102cc (x : K) (hf : fAt x = 0) :
    (x^2 + x^3 + x^6 + x^7 + x^9 + x^16) * (x^2 + x^3 + x^6 + x^7 + x^9 + x^16) = ((1 : K) + x^2 + x^7 + x^9 + x^10 + x^15) := by
  calc
    _ = ((1 : K) + x^2 + x^7 + x^9 + x^10 + x^15) + ((1 : K) + x + x^5 + x^7 + x^9 + x^10 + x^11 + x^12) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_8685_4509c (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^7 + x^9 + x^10 + x^15) * (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) = ((1 : K) + x + x^6 + x^8 + x^12 + x^13 + x^14 + x^15 + x^16 + x^19) := by
  calc
    _ = ((1 : K) + x + x^6 + x^8 + x^12 + x^13 + x^14 + x^15 + x^16 + x^19) + ((1 : K) + x^2 + x^4 + x^6 + x^8 + x^9 + x^10 + x^11 + x^12 + x^13) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_9f143_9f143 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^6 + x^8 + x^12 + x^13 + x^14 + x^15 + x^16 + x^19) * ((1 : K) + x + x^6 + x^8 + x^12 + x^13 + x^14 + x^15 + x^16 + x^19) = (x + x^2 + x^3 + x^4 + x^5 + x^6 + x^11 + x^13 + x^14 + x^16 + x^17 + x^18) := by
  calc
    _ = (x + x^2 + x^3 + x^4 + x^5 + x^6 + x^11 + x^13 + x^14 + x^16 + x^17 + x^18) + ((1 : K) + x^3 + x^4 + x^6 + x^12 + x^13 + x^15 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_7687e_4509c (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^4 + x^5 + x^6 + x^11 + x^13 + x^14 + x^16 + x^17 + x^18) * (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) = (x^2 + x^3 + x^11 + x^13 + x^14 + x^16 + x^18 + x^19) := by
  calc
    _ = (x^2 + x^3 + x^11 + x^13 + x^14 + x^16 + x^18 + x^19) + (x^2 + x^3 + x^4 + x^8 + x^10 + x^13 + x^14 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_d680c_d680c (x : K) (hf : fAt x = 0) :
    (x^2 + x^3 + x^11 + x^13 + x^14 + x^16 + x^18 + x^19) * (x^2 + x^3 + x^11 + x^13 + x^14 + x^16 + x^18 + x^19) = ((1 : K) + x^6 + x^7 + x^11 + x^13 + x^14 + x^16 + x^17 + x^18 + x^19) := by
  calc
    _ = ((1 : K) + x^6 + x^7 + x^11 + x^13 + x^14 + x^16 + x^17 + x^18 + x^19) + ((1 : K) + x + x^2 + x^3 + x^4 + x^6 + x^7 + x^8 + x^10 + x^11 + x^12 + x^14 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_f68c1_f68c1 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^6 + x^7 + x^11 + x^13 + x^14 + x^16 + x^17 + x^18 + x^19) * ((1 : K) + x^6 + x^7 + x^11 + x^13 + x^14 + x^16 + x^17 + x^18 + x^19) = ((1 : K) + x + x^2 + x^4 + x^6 + x^7 + x^9 + x^10 + x^12 + x^13 + x^14 + x^16 + x^18) := by
  calc
    _ = ((1 : K) + x + x^2 + x^4 + x^6 + x^7 + x^9 + x^10 + x^12 + x^13 + x^14 + x^16 + x^18) + (x + x^4 + x^6 + x^8 + x^9 + x^10 + x^13 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_576d7_4509c (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^4 + x^6 + x^7 + x^9 + x^10 + x^12 + x^13 + x^14 + x^16 + x^18) * (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) = (x^6 + x^8 + x^10 + x^12 + x^15 + x^17 + x^18) := by
  calc
    _ = (x^6 + x^8 + x^10 + x^12 + x^15 + x^17 + x^18) + (x^2 + x^3 + x^7 + x^8 + x^11 + x^12 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_69540_69540 (x : K) (hf : fAt x = 0) :
    (x^6 + x^8 + x^10 + x^12 + x^15 + x^17 + x^18) * (x^6 + x^8 + x^10 + x^12 + x^15 + x^17 + x^18) = ((1 : K) + x + x^2 + x^6 + x^7 + x^12 + x^13 + x^18) := by
  calc
    _ = ((1 : K) + x + x^2 + x^6 + x^7 + x^12 + x^13 + x^18) + ((1 : K) + x^2 + x^3 + x^8 + x^9 + x^10 + x^12 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_430c7_430c7 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^6 + x^7 + x^12 + x^13 + x^18) * ((1 : K) + x + x^2 + x^6 + x^7 + x^12 + x^13 + x^18) = (x^4 + x^6 + x^7 + x^10 + x^13 + x^14 + x^15 + x^16) := by
  calc
    _ = (x^4 + x^6 + x^7 + x^10 + x^13 + x^14 + x^15 + x^16) + ((1 : K) + x + x^4 + x^6 + x^9 + x^11 + x^13 + x^14 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_1e4d0_1e4d0 (x : K) (hf : fAt x = 0) :
    (x^4 + x^6 + x^7 + x^10 + x^13 + x^14 + x^15 + x^16) * (x^4 + x^6 + x^7 + x^10 + x^13 + x^14 + x^15 + x^16) = (x + x^2 + x^3 + x^8 + x^9 + x^13 + x^15 + x^19) := by
  calc
    _ = (x + x^2 + x^3 + x^8 + x^9 + x^13 + x^15 + x^19) + (x + x^3 + x^4 + x^7 + x^11 + x^12) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_8a30e_8a30e (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^8 + x^9 + x^13 + x^15 + x^19) * (x + x^2 + x^3 + x^8 + x^9 + x^13 + x^15 + x^19) = (x + x^2 + x^5 + x^7 + x^8 + x^9 + x^10 + x^12 + x^14 + x^15 + x^17 + x^19) := by
  calc
    _ = (x + x^2 + x^5 + x^7 + x^8 + x^9 + x^10 + x^12 + x^14 + x^15 + x^17 + x^19) + (x + x^2 + x^3 + x^8 + x^9 + x^10 + x^11 + x^13 + x^15 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_ad7a6_4509c (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^5 + x^7 + x^8 + x^9 + x^10 + x^12 + x^14 + x^15 + x^17 + x^19) * (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) = (x^3 + x^4 + x^5 + x^8 + x^9 + x^10 + x^12 + x^13 + x^14 + x^17 + x^19) := by
  calc
    _ = (x^3 + x^4 + x^5 + x^8 + x^9 + x^10 + x^12 + x^13 + x^14 + x^17 + x^19) + (x^4 + x^6 + x^11 + x^12 + x^13 + x^16 + x^17) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_a7738_a7738 (x : K) (hf : fAt x = 0) :
    (x^3 + x^4 + x^5 + x^8 + x^9 + x^10 + x^12 + x^13 + x^14 + x^17 + x^19) * (x^3 + x^4 + x^5 + x^8 + x^9 + x^10 + x^12 + x^13 + x^14 + x^17 + x^19) = (x + x^6 + x^7 + x^9 + x^11 + x^16 + x^17 + x^18 + x^19) := by
  calc
    _ = (x + x^6 + x^7 + x^9 + x^11 + x^16 + x^17 + x^18 + x^19) + (x + x^2 + x^3 + x^4 + x^6 + x^7 + x^8 + x^9 + x^12 + x^14 + x^15 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_f0ac2_f0ac2 (x : K) (hf : fAt x = 0) :
    (x + x^6 + x^7 + x^9 + x^11 + x^16 + x^17 + x^18 + x^19) * (x + x^6 + x^7 + x^9 + x^11 + x^16 + x^17 + x^18 + x^19) = (x + x^5 + x^6 + x^8 + x^10 + x^11 + x^12 + x^13 + x^15 + x^16 + x^17 + x^18 + x^19) := by
  calc
    _ = (x + x^5 + x^6 + x^8 + x^10 + x^11 + x^12 + x^13 + x^15 + x^16 + x^17 + x^18 + x^19) + (x + x^6 + x^7 + x^9 + x^10 + x^13 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_fbd62_4509c (x : K) (hf : fAt x = 0) :
    (x + x^5 + x^6 + x^8 + x^10 + x^11 + x^12 + x^13 + x^15 + x^16 + x^17 + x^18 + x^19) * (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) = (x + x^2 + x^3 + x^4 + x^7 + x^8 + x^9 + x^10 + x^11 + x^12 + x^14 + x^16 + x^17 + x^19) := by
  calc
    _ = (x + x^2 + x^3 + x^4 + x^7 + x^8 + x^9 + x^10 + x^11 + x^12 + x^14 + x^16 + x^17 + x^19) + (x + x^10 + x^13 + x^15 + x^17) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_b5f9e_b5f9e (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^4 + x^7 + x^8 + x^9 + x^10 + x^11 + x^12 + x^14 + x^16 + x^17 + x^19) * (x + x^2 + x^3 + x^4 + x^7 + x^8 + x^9 + x^10 + x^11 + x^12 + x^14 + x^16 + x^17 + x^19) = (x^2 + x^4 + x^6 + x^9 + x^10 + x^14 + x^15 + x^19) := by
  calc
    _ = (x^2 + x^4 + x^6 + x^9 + x^10 + x^14 + x^15 + x^19) + (x^8 + x^10 + x^11 + x^14 + x^15 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_8c654_4509c (x : K) (hf : fAt x = 0) :
    (x^2 + x^4 + x^6 + x^9 + x^10 + x^14 + x^15 + x^19) * (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) = ((1 : K) + x^2 + x^3 + x^4 + x^6 + x^7 + x^8 + x^10 + x^11 + x^12 + x^14 + x^15 + x^17 + x^19) := by
  calc
    _ = ((1 : K) + x^2 + x^3 + x^4 + x^6 + x^7 + x^8 + x^10 + x^11 + x^12 + x^14 + x^15 + x^17 + x^19) + ((1 : K) + x + x^3 + x^6 + x^9 + x^10 + x^14 + x^15 + x^16 + x^17) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_adddd_adddd (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^3 + x^4 + x^6 + x^7 + x^8 + x^10 + x^11 + x^12 + x^14 + x^15 + x^17 + x^19) * ((1 : K) + x^2 + x^3 + x^4 + x^6 + x^7 + x^8 + x^10 + x^11 + x^12 + x^14 + x^15 + x^17 + x^19) = (x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^9 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17) := by
  calc
    _ = (x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^9 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17) + ((1 : K) + x + x^3 + x^10 + x^12 + x^14 + x^15 + x^16 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_3fafc_4509c (x : K) (hf : fAt x = 0) :
    (x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^9 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17) * (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) = ((1 : K) + x^2 + x^4 + x^5 + x^6 + x^10 + x^13 + x^15 + x^16 + x^17 + x^18) := by
  calc
    _ = ((1 : K) + x^2 + x^4 + x^5 + x^6 + x^10 + x^13 + x^15 + x^16 + x^17 + x^18) + ((1 : K) + x + x^4 + x^5 + x^6 + x^8 + x^9 + x^10 + x^11 + x^13 + x^15) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_7a475_7a475 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^2 + x^4 + x^5 + x^6 + x^10 + x^13 + x^15 + x^16 + x^17 + x^18) * ((1 : K) + x^2 + x^4 + x^5 + x^6 + x^10 + x^13 + x^15 + x^16 + x^17 + x^18) = ((1 : K) + x + x^2 + x^3 + x^5 + x^6 + x^7 + x^8 + x^12 + x^14 + x^17) := by
  calc
    _ = ((1 : K) + x + x^2 + x^3 + x^5 + x^6 + x^7 + x^8 + x^12 + x^14 + x^17) + (x + x^3 + x^6 + x^7 + x^8 + x^11 + x^15 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_251ef_251ef (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^3 + x^5 + x^6 + x^7 + x^8 + x^12 + x^14 + x^17) * ((1 : K) + x + x^2 + x^3 + x^5 + x^6 + x^7 + x^8 + x^12 + x^14 + x^17) = (x + x^2 + x^3 + x^6 + x^8 + x^9 + x^13 + x^14 + x^17 + x^18) := by
  calc
    _ = (x + x^2 + x^3 + x^6 + x^8 + x^9 + x^13 + x^14 + x^17 + x^18) + ((1 : K) + x^3 + x^4 + x^5 + x^6 + x^8 + x^9 + x^11 + x^12 + x^13 + x^14) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_6634e_4509c (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^6 + x^8 + x^9 + x^13 + x^14 + x^17 + x^18) * (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) = (x + x^4 + x^9 + x^10 + x^11 + x^13 + x^14 + x^15 + x^16 + x^18 + x^19) := by
  calc
    _ = (x + x^4 + x^9 + x^10 + x^11 + x^13 + x^14 + x^15 + x^16 + x^18 + x^19) + (x + x^2 + x^4 + x^5 + x^7 + x^9 + x^11 + x^12 + x^16) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem w2Power (x : K) (hf : fAt x = 0) :
    (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^95325 = (x + x^4 + x^9 + x^10 + x^11 + x^13 + x^14 + x^15 + x^16 + x^18 + x^19) := by
  have h1 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^1 = (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) := pow_one _
  have h2 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^2 = ((1 : K) + x^2 + x^5 + x^9 + x^10 + x^11 + x^12 + x^13 + x^16 + x^17 + x^18 + x^19) := dbl 1 h1 (m_4509c_4509c x hf)
  have h5 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^5 = (x^2 + x^3 + x^6 + x^7 + x^9 + x^16) := dblOne 2 h2 (m_f3e25_f3e25 x hf) (m_54e88_4509c x hf)
  have h11 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^11 = ((1 : K) + x + x^6 + x^8 + x^12 + x^13 + x^14 + x^15 + x^16 + x^19) := dblOne 5 h5 (m_102cc_102cc x hf) (m_8685_4509c x hf)
  have h23 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^23 = (x^2 + x^3 + x^11 + x^13 + x^14 + x^16 + x^18 + x^19) := dblOne 11 h11 (m_9f143_9f143 x hf) (m_7687e_4509c x hf)
  have h46 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^46 = ((1 : K) + x^6 + x^7 + x^11 + x^13 + x^14 + x^16 + x^17 + x^18 + x^19) := dbl 23 h23 (m_d680c_d680c x hf)
  have h93 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^93 = (x^6 + x^8 + x^10 + x^12 + x^15 + x^17 + x^18) := dblOne 46 h46 (m_f68c1_f68c1 x hf) (m_576d7_4509c x hf)
  have h186 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^186 = ((1 : K) + x + x^2 + x^6 + x^7 + x^12 + x^13 + x^18) := dbl 93 h93 (m_69540_69540 x hf)
  have h372 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^372 = (x^4 + x^6 + x^7 + x^10 + x^13 + x^14 + x^15 + x^16) := dbl 186 h186 (m_430c7_430c7 x hf)
  have h744 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^744 = (x + x^2 + x^3 + x^8 + x^9 + x^13 + x^15 + x^19) := dbl 372 h372 (m_1e4d0_1e4d0 x hf)
  have h1489 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^1489 = (x^3 + x^4 + x^5 + x^8 + x^9 + x^10 + x^12 + x^13 + x^14 + x^17 + x^19) := dblOne 744 h744 (m_8a30e_8a30e x hf) (m_ad7a6_4509c x hf)
  have h2978 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^2978 = (x + x^6 + x^7 + x^9 + x^11 + x^16 + x^17 + x^18 + x^19) := dbl 1489 h1489 (m_a7738_a7738 x hf)
  have h5957 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^5957 = (x + x^2 + x^3 + x^4 + x^7 + x^8 + x^9 + x^10 + x^11 + x^12 + x^14 + x^16 + x^17 + x^19) := dblOne 2978 h2978 (m_f0ac2_f0ac2 x hf) (m_fbd62_4509c x hf)
  have h11915 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^11915 = ((1 : K) + x^2 + x^3 + x^4 + x^6 + x^7 + x^8 + x^10 + x^11 + x^12 + x^14 + x^15 + x^17 + x^19) := dblOne 5957 h5957 (m_b5f9e_b5f9e x hf) (m_8c654_4509c x hf)
  have h23831 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^23831 = ((1 : K) + x^2 + x^4 + x^5 + x^6 + x^10 + x^13 + x^15 + x^16 + x^17 + x^18) := dblOne 11915 h11915 (m_adddd_adddd x hf) (m_3fafc_4509c x hf)
  have h47662 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^47662 = ((1 : K) + x + x^2 + x^3 + x^5 + x^6 + x^7 + x^8 + x^12 + x^14 + x^17) := dbl 23831 h23831 (m_7a475_7a475 x hf)
  have h95325 : (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)^95325 = (x + x^4 + x^9 + x^10 + x^11 + x^13 + x^14 + x^15 + x^16 + x^18 + x^19) := dblOne 47662 h47662 (m_251ef_251ef x hf) (m_6634e_4509c x hf)
  exact h95325
set_option maxHeartbeats 2000000 in
private theorem residue1NeOne (x : K) (hf : fAt x = 0) : ((1 : K) + x + x^2 + x^3 + x^4 + x^6 + x^9 + x^10 + x^11 + x^12 + x^13 + x^14 + x^15 + x^17 + x^18 + x^19) ≠ 1 := by
  intro he
  have h : ((1 : K) + x^4 + x^5 + x^6 + x^7 + x^8 + x^13 + x^14 + x^17 + x^18) * fAt x + ((1 : K) + x + x^4 + x^7 + x^11 + x^12 + x^13 + x^14 + x^17 + x^18 + x^19) * (((1 : K) + x + x^2 + x^3 + x^4 + x^6 + x^9 + x^10 + x^11 + x^12 + x^13 + x^14 + x^15 + x^17 + x^18 + x^19) + 1) = 1 := by
    unfold fAt
    clear hf he
    grind only
  have htwo : (1 : K) + 1 = 0 := by grind only
  rw [hf, he, htwo, mul_zero, mul_zero, add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 2000000 in
private theorem residue2NeOne (x : K) (hf : fAt x = 0) : (x + x^4 + x^9 + x^10 + x^11 + x^13 + x^14 + x^15 + x^16 + x^18 + x^19) ≠ 1 := by
  intro he
  have h : (x + x^3 + x^5 + x^6 + x^8 + x^9 + x^12 + x^15 + x^16 + x^17 + x^18) * fAt x + ((1 : K) + x^2 + x^6 + x^7 + x^9 + x^10 + x^12 + x^13 + x^17 + x^18 + x^19) * ((x + x^4 + x^9 + x^10 + x^11 + x^13 + x^14 + x^15 + x^16 + x^18 + x^19) + 1) = 1 := by
    unfold fAt
    clear hf he
    grind only
  have htwo : (1 : K) + 1 = 0 := by grind only
  rw [hf, he, htwo, mul_zero, mul_zero, add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 2000000 in
private theorem splitLinear (x : K) (hf : fAt x = 0) :
    ((1 : K) + x) * ((x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) + ((1 : K) + x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18)) = x^2 := by
  calc
    _ = x^2 + (1 : K) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem splitConst (x : K) (hf : fAt x = 0) :
    ((1 : K) + x) * (x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) * ((1 : K) + x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) = (x^3 * (1+x)) := by
  calc
    _ = (x^3 * (1+x)) + (x^3 + x^4 + x^6 + x^7 + x^10 + x^11 + x^13 + x^14 + x^17 + x^18) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem w1BadPower (x : K) (hf : fAt x = 0) :
    (1 + w1At x)^95325 ≠ 1 := by
  have hb : 1 + w1At x = ((1 : K) + x^4 + x^7 + x^8 + x^9 + x^13 + x^15 + x^18 + x^19) := by unfold w1At; clear hf; grind only
  rw [hb, w1Power x hf]
  exact residue1NeOne x hf
set_option maxHeartbeats 2000000 in
private theorem w2BadPower (x : K) (hf : fAt x = 0) :
    (1 + w2At x)^95325 ≠ 1 := by
  have hb : 1 + w2At x = (x^2 + x^3 + x^4 + x^7 + x^12 + x^14 + x^18) := by unfold w2At; clear hf; grind only
  rw [hb, w2Power x hf]
  exact residue2NeOne x hf
set_option maxHeartbeats 2000000 in
theorem exclude (x w : K) (hf : fAt x = 0)
    (hr : (1+x)*w^2 + x^2*w + x^3*(1+x) = 0) (d : ℕ) :
    1+w ≠ (1+x)^d := by
  intro he
  have hb : (1+x)^95325 = 1 := basePower x hf
  have hs : 1+x ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 95325 ≠ 0)] at hb
    exact zero_ne_one hb
  have hp : (1+w)^95325 = 1 := calc
    _ = ((1+x)^d)^95325 := by rw [he]
    _ = ((1+x)^95325)^d := by rw [← pow_mul, ← pow_mul, Nat.mul_comm d 95325]
    _ = 1 := by rw [hb, one_pow]
  have hl : (1+x)*(w1At x + w2At x) = x^2 := splitLinear x hf
  have hc : (1+x)*w1At x*w2At x = x^3*(1+x) := splitConst x hf
  have hpz : ((1+x)*(w-w1At x))*(w-w2At x) = 0 := calc
    _ = (1+x)*w^2 - ((1+x)*(w1At x+w2At x))*w + (1+x)*w1At x*w2At x := by ring
    _ = 0 := by rw [hl, hc]; clear he hb hs hp hf hl hc; grind only
  rcases mul_eq_zero.mp hpz with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hs h
    · exact w1BadPower x hf ((sub_eq_zero.mp h) ▸ hp)
  · exact w2BadPower x hf ((sub_eq_zero.mp h) ▸ hp)
end H3.Field20
end

/- Proof module: H3Degree8Period. -/
section
namespace H3.Lift8Period
variable {R : Type*} [CommRing R]
set_option maxRecDepth 12000 in
def sym (n : ℕ) (a : R) : R := a^n + (a+1)^n - 1
set_option maxRecDepth 12000 in
def F (n : ℕ) (a : R) : R :=
    sym n a - (↑(n%16) : R) * sym (n-1) a +
    (↑((11*n*(n-1))%16) : R) * sym (n-2) a +
    (↑(8*(n%8/4)) : R) * sym (n-4) a
set_option maxRecDepth 12000 in
private theorem pow_of_mod2 [CharP R 16] (a z : R) (h : a^85 = 1+2*z) : a^680=1 := by
  calc
    _ = (a^85)^8 := by rw [← pow_mul]
    _ = _ := by rw [h]; clear h; grind only
set_option maxRecDepth 12000 in
theorem pow_period_exponent [CharP R 16] (a z : R) (h : a^85 = 1+2*z) (k : ℕ) :
    a^(k+680) = a^k := by rw [pow_add, pow_of_mod2 a z h, mul_one]
set_option maxRecDepth 12000 in
private theorem cast_mod_char (p n : ℕ) [CharP R p] : (↑(n%p) : R) = n := by
  rw [CharP.cast_eq_iff_mod_eq R p]
  exact Nat.mod_mod n p
set_option maxRecDepth 12000 in
private theorem cast16_char8 [CharP R 8] (n : ℕ) : (↑(n%16) : R) = n := by
  rw [CharP.cast_eq_iff_mod_eq R 8]
  exact Nat.mod_mod_of_dvd n (by decide : 8 ∣ 16)
set_option maxRecDepth 12000 in
private theorem symShift (a : R) (p : ℕ) (ha : a^p = 1) (hb : (a+1)^p = 1) (n : ℕ) :
    sym (n+p) a = sym n a := by unfold sym; rw [pow_add, pow_add, ha, hb, mul_one, mul_one]
set_option maxRecDepth 12000 in
private theorem F_period16_step [CharP R 16] (a z v : R)
    (ha : a^85 = 1+2*z) (hb : (a+1)^85 = 1+2*v)
    (n : ℕ) (hn : 4 ≤ n) : F (n+1360) a = F n a := by
  have aa : a^1360 = 1 := by
    change a^(680+680) = 1
    rw [pow_add, pow_of_mod2 a z ha, one_mul]
  have bb : (a+1)^1360 = 1 := by
    change (a+1)^(680+680) = 1
    rw [pow_add, pow_of_mod2 (a+1) v hb, one_mul]
  have e1 : n+1360-1 = (n-1)+1360 := by omega
  have e2 : n+1360-2 = (n-2)+1360 := by omega
  have e4 : n+1360-4 = (n-4)+1360 := by omega
  have e8 : (n+1360)%8 = n%8 := by omega
  have hzero : (↑(1360 : ℕ) : R) = 0 := by
    rw [← Nat.cast_zero (R := R), CharP.cast_eq_iff_mod_eq R 16]
  simp only [F, cast_mod_char 16, e1, e2, e4, e8, symShift a 1360 aa bb, Nat.cast_mul,
    Nat.cast_add, hzero, add_zero]
set_option maxRecDepth 12000 in
private theorem F_period8_step [CharP R 8] (a z v : R)
    (ha : a^85 = 1+2*z) (hb : (a+1)^85 = 1+2*v)
    (n : ℕ) (hn : 4 ≤ n) : F (n+680) a = F n a := by
  have aa : a^680 = 1 := by
    rw [show (680 : ℕ) = 85*8 by decide, pow_mul, ha]
    clear ha hb
    grind only
  have bb : (a+1)^680 = 1 := by
    rw [show (680 : ℕ) = 85*8 by decide, pow_mul, hb]
    clear ha hb
    grind only
  have e1 : n+680-1 = (n-1)+680 := by omega
  have e2 : n+680-2 = (n-2)+680 := by omega
  have e4 : n+680-4 = (n-4)+680 := by omega
  have e8 : (n+680)%8 = n%8 := by omega
  have hzero : (↑(680 : ℕ) : R) = 0 := by
    rw [← Nat.cast_zero (R := R), CharP.cast_eq_iff_mod_eq R 8]
  simp only [F, cast16_char8, e1, e2, e4, e8, symShift a 680 aa bb, Nat.cast_mul, Nat.cast_add,
    hzero, add_zero]
set_option maxRecDepth 12000 in
theorem period16 [CharP R 16] (a z v : R)
    (ha : a^85 = 1+2*z) (hb : (a+1)^85 = 1+2*v)
    (n k : ℕ) (hn : 4 ≤ n) : F (n+1360*k) a = F n a := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      rw [F_period16_step a z v ha hb (n+1360*k) (by omega), ih]
set_option maxRecDepth 12000 in
theorem period8 [CharP R 8] (a z v : R)
    (ha : a^85 = 1+2*z) (hb : (a+1)^85 = 1+2*v)
    (n k : ℕ) (hn : 4 ≤ n) : F (n+680*k) a = F n a := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      rw [F_period8_step a z v ha hb (n+680*k) (by omega), ih]
set_option maxRecDepth 12000 in
private theorem squareZero_pow (a h : R) (hh : h*h=0) (k : ℕ) :
    (a+h)^(k+1) = a^(k+1) + (↑(k+1) : R)*h*a^k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ (a+h), ih, pow_succ a (k+1), pow_succ a k, Nat.cast_succ, Nat.cast_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      calc
        _ = a^k*a*a + ((↑k : R)+1+1)*h*(a^k*a) + ((↑k : R)+1)*a^k*(h*h) := by ring
        _ = _ := by rw [hh, mul_zero, add_zero]
set_option maxRecDepth 12000 in
private theorem squareZero_scaled (a h c : R) (hh : h*h=0) (hc : c*h=0) (k : ℕ) :
    c*(a+h)^k = c*a^k := by
  cases k with
  | zero => simp
  | succ k =>
      rw [squareZero_pow a h hh]
      calc
        _ = c*a^(k+1) + (↑(k+1) : R)*a^k*(c*h) := by ring
        _ = _ := by rw [hc, mul_zero, add_zero]
set_option maxRecDepth 12000 in
private theorem squareZero_even [CharP R 16] (a v : R) (k : ℕ) (hk : k%2=0) :
    (a+8*v)^k = a^k := by
  have h : (a+8*v)^2 = a^2 := by clear hk; grind only
  have e : k=2*(k/2) := by omega
  nth_rw 1 2 [e]
  rw [pow_mul, pow_mul, h]
set_option maxRecDepth 12000 in
theorem even_lift_stable [CharP R 16] (a v : R) (n : ℕ) (hn : 4 ≤ n) (hpar : n%2=0) :
    F n (a+8*v) = F n a := by
  have hzero : (8*v : R)*(8*v) = 0 := by grind only
  have htwo : (2 : R)*(8*v) = 0 := by grind only
  have h8 : (↑(n%16) : R)*(8*v) = 0 := by
    have e : n%16 = 2*((n%16)/2) := by omega
    rw [e, Nat.cast_mul]
    change (2:R) * (↑(n%16/2) : R) * (8*v) = 0
    rw [mul_comm (2:R), mul_assoc, htwo, mul_zero]
  have h1 : (a+8*v+1) = (a+1)+8*v := by ring
  unfold F sym
  rw [h1]
  rw [squareZero_even a v n hpar, squareZero_even (a+1) v n hpar]
  rw [squareZero_even a v (n-2) (by omega), squareZero_even (a+1) v (n-2) (by omega)]
  rw [squareZero_even a v (n-4) (by omega), squareZero_even (a+1) v (n-4) (by omega)]
  simp only [mul_sub, mul_add]
  rw [squareZero_scaled a (8*v) (↑(n%16) : R) hzero h8,
    squareZero_scaled (a+1) (8*v) (↑(n%16) : R) hzero h8]
end H3.Lift8Period
end

/- Proof module: H3SamplePacked. -/
section
namespace H3.SampleCompute
open H3.Lift8Period
private structure Rep where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ
  deriving DecidableEq
private def K (c : ℕ) : Rep := ⟨c,0,0,0,0,0,0,0⟩
private def plus (m : ℕ) (p q : Rep) : Rep :=
  ⟨(p.a+q.a)%m,(p.b+q.b)%m,(p.c+q.c)%m,(p.d+q.d)%m,
    (p.e+q.e)%m,(p.f+q.f)%m,(p.g+q.g)%m,(p.h+q.h)%m⟩
private def smul (m c : ℕ) (p : Rep) : Rep :=
  ⟨(c*p.a)%m,(c*p.b)%m,(c*p.c)%m,(c*p.d)%m,
    (c*p.e)%m,(c*p.f)%m,(c*p.g)%m,(c*p.h)%m⟩
private def step (m : ℕ) (p : Rep) : Rep :=
  let z := (m-1)*p.h
  ⟨z%m,(p.a+z)%m,(p.b+z)%m,p.c,(p.d+z)%m,p.e,(p.f+z)%m,(p.g+z)%m⟩
private def term (m k : ℕ) (p q : Rep) : Rep := plus m (smul m k p) (step m q)
private def times (m : ℕ) (p q : Rep) : Rep :=
  term m q.a p <| term m q.b p <| term m q.c p <| term m q.d p <|
  term m q.e p <| term m q.f p <| term m q.g p <| smul m q.h p
private def power (m : ℕ) (p : Rep) (n : ℕ) : Rep :=
  if n = 0 then K 1 else
    let q := power m p (n/2)
    let s := times m q q
    if n%2 = 0 then s else times m s p
  termination_by n
  decreasing_by omega
private def neg (m : ℕ) (p : Rep) : Rep := smul m (m-1) p
private def subr (m : ℕ) (p q : Rep) : Rep := plus m p (neg m q)
private def symr (m n : ℕ) (p : Rep) : Rep :=
  subr m (plus m (power m p n) (power m (plus m p (K 1)) n)) (K 1)
private def Fr (m n : ℕ) (p : Rep) : Rep :=
  plus m
    (plus m
      (subr m (symr m n p) (smul m (n%16) (symr m (n-1) p)))
      (smul m ((11*n*(n-1))%16) (symr m (n-2) p)))
    (smul m (8*(n%8/4)) (symr m (n-4) p))
variable {R : Type*} [CommRing R]
private def ev (x : R) (p : Rep) : R :=
  p.a + p.b*x + p.c*x^2 + p.d*x^3 + p.e*x^4 + p.f*x^5 + p.g*x^6 + p.h*x^7
private theorem ev_K (x : R) (k : ℕ) : ev x (K k) = k := by simp [ev,K]
private theorem natCast_mod (m k : ℕ) [CharP R m] : (↑(k % m) : R) = k := by
  rw [CharP.cast_eq_iff_mod_eq R m, Nat.mod_mod]
private theorem minus_eq (m : ℕ) [CharP R m] (hm : 0<m) : (↑(m-1) : R) = -1 := by
  have h : (↑(m-1) : R)+1=0 := by
    have he : m-1+1=m := by omega
    have hc : (↑(m-1+1) : R)=0 := by rw [he, CharP.cast_eq_zero R m]
    simpa only [Nat.cast_add, Nat.cast_one] using hc
  exact eq_neg_of_add_eq_zero_left h
private theorem ev_plus (m : ℕ) [CharP R m] (x : R) (p q : Rep) :
    ev x (plus m p q) = ev x p + ev x q := by
  simp only [ev, plus, natCast_mod, Nat.cast_add]
  ring
private theorem ev_smul (m c : ℕ) [CharP R m] (x : R) (p : Rep) :
    ev x (smul m c p) = (↑c : R)*ev x p := by
  simp only [ev, smul, natCast_mod, Nat.cast_mul]
  ring
private def fx (x : R) : R := x^8+x^7+x^6+x^4+x^2+x+1
private theorem ev_step (m : ℕ) [CharP R m] (hm : 0<m) (x : R) (hx : fx x = 0)
    (p : Rep) : ev x (step m p) = x*ev x p := by
  have aux : x^8 = -(x^7+x^6+x^4+x^2+x+1) := by
    apply eq_neg_of_add_eq_zero_left
    unfold fx at hx
    linear_combination hx
  simp only [ev, step, natCast_mod, Nat.cast_add, Nat.cast_mul, minus_eq m hm]
  linear_combination -(p.h : R)*aux
private theorem ev_term (m k : ℕ) [CharP R m] (hm : 0<m) (x : R) (hx : fx x = 0)
    (p q : Rep) : ev x (term m k p q) = (↑k : R)*ev x p+x*ev x q := by
  rw [term, ev_plus, ev_smul, ev_step m hm x hx]
private theorem ev_times (m : ℕ) [CharP R m] (hm : 0<m) (x : R) (hx : fx x = 0)
    (p q : Rep) : ev x (times m p q) = ev x p * ev x q := by
  simp only [times, ev_term m _ hm x hx, ev_smul]
  simp only [ev]
  ring
private theorem ev_power (m : ℕ) [CharP R m] (hm : 0<m) (x : R) (hx : fx x = 0)
    (p : Rep) (n : ℕ) : ev x (power m p n) = (ev x p)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [power]
    by_cases hn : n=0
    · simp [hn, ev_K]
    · rw [if_neg hn]
      by_cases hp : n%2=0
      · rw [if_pos hp, ev_times m hm x hx, ih _ (by omega)]
        conv_rhs => rw [show n=n/2+n/2 by omega, pow_add]
      · rw [if_neg hp, ev_times m hm x hx, ev_times m hm x hx, ih _ (by omega)]
        conv_rhs => rw [show n=(n/2+n/2)+1 by omega, pow_succ, pow_add]
private theorem ev_subr (m : ℕ) [CharP R m] (hm : 0<m) (x : R) (p q : Rep) :
    ev x (subr m p q) = ev x p - ev x q := by
  rw [subr, neg, ev_plus, ev_smul, minus_eq m hm]
  ring
private theorem ev_symr (m n : ℕ) [CharP R m] (hm : 0<m) (x : R) (hx : fx x = 0)
    (p : Rep) : ev x (symr m n p) = sym n (ev x p) := by
  simp only [symr, ev_subr m hm, ev_plus, ev_power m hm x hx, ev_K, Nat.cast_one, sym]
private theorem ev_Fr (m n : ℕ) [CharP R m] (hm : 0<m) (x : R) (hx : fx x = 0)
    (p : Rep) : ev x (Fr m n p) = F n (ev x p) := by
  simp only [Fr, F, ev_plus, ev_subr m hm, ev_smul, ev_symr m _ hm x hx]
private def A0 : Rep := ⟨1,5,1,7,4,5,5,0⟩
private def A1 : Rep := ⟨5,5,1,7,4,5,5,0⟩
private def Q0 : Rep := ⟨0,8,0,8,8,0,0,8⟩
private def Q1 : Rep := ⟨0,8,8,0,0,0,8,0⟩
def a0 (x : R) : R := 1+5*x+x^2+7*x^3+4*x^4+5*x^5+5*x^6
def a1 (x : R) : R := 5+5*x+x^2+7*x^3+4*x^4+5*x^5+5*x^6
def q0 (x : R) : R := 8*x+8*x^3+8*x^4+8*x^7
def q1 (x : R) : R := 8*x+8*x^2+8*x^6
private theorem ev_A0 (x : R) : ev x A0 = a0 x := by simp [ev, A0, a0]
private theorem ev_A1 (x : R) : ev x A1 = a1 x := by simp [ev, A1, a1]
private theorem ev_Q0 (x : R) : ev x Q0 = q0 x := by simp [ev, Q0, q0]
private theorem ev_Q1 (x : R) : ev x Q1 = q1 x := by simp [ev, Q1, q1]
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem sound (m n : ℕ) [CharP R m] (hm : 0<m) (x : R) (hx : fx x = 0)
    {p q : Rep} (h : Fr m n p = q) : F n (ev x p) = ev x q := by
  rw [← ev_Fr m n hm x hx, h]
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private def packed (s : ℕ) : Rep :=
  ⟨s%16,(s/16)%16,(s/256)%16,(s/4096)%16,(s/65536)%16,
    (s/1048576)%16,(s/16777216)%16,(s/268435456)%16⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem p_even {m n : ℕ} {p q z : Rep} (hn : n ≠ 0) (hp : n%2=0)
    (hq : power m p (n/2)=q) (hz : times m q q=z) : power m p n=z := by
  rw [power, if_neg hn, if_pos hp, hq, hz]
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem p_odd {m n : ℕ} {p q z : Rep} (hn : n ≠ 0) (hp : n%2≠0)
    (hq : power m p (n/2)=q) (hz : times m (times m q q) p=z) : power m p n=z := by
  rw [power, if_neg hn, if_neg hp, hq, hz]
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem p_zero (m : ℕ) (p : Rep) : power m p 0=packed 1 := by
  rw [power, if_pos rfl]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_1 : power 8 (packed 0x5547151) 1 = packed 0x5547151 :=
  p_odd (by decide) (by decide) (p_zero 8 (packed 0x5547151)) rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_3 : power 8 (packed 0x5547151) 3 = packed 0x4102450 :=
  p_odd (by decide) (by decide) pc8_0a_1 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_6 : power 8 (packed 0x5547151) 6 = packed 0x51170554 :=
  p_even (by decide) (by decide) pc8_0a_3 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_13 : power 8 (packed 0x5547151) 13 = packed 0x52107365 :=
  p_odd (by decide) (by decide) pc8_0a_6 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_26 : power 8 (packed 0x5547151) 26 = packed 0x73543766 :=
  p_even (by decide) (by decide) pc8_0a_13 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_53 : power 8 (packed 0x5547151) 53 = packed 0x4052625 :=
  p_odd (by decide) (by decide) pc8_0a_26 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_52 : power 8 (packed 0x5547151) 52 = packed 0x32205271 :=
  p_even (by decide) (by decide) pc8_0a_26 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_12 : power 8 (packed 0x5547151) 12 = packed 0x4413646 :=
  p_even (by decide) (by decide) pc8_0a_6 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_25 : power 8 (packed 0x5547151) 25 = packed 0x35254553 :=
  p_odd (by decide) (by decide) pc8_0a_12 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_51 : power 8 (packed 0x5547151) 51 = packed 0x53255160 :=
  p_odd (by decide) (by decide) pc8_0a_25 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_24 : power 8 (packed 0x5547151) 24 = packed 0x54474773 :=
  p_even (by decide) (by decide) pc8_0a_12 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_49 : power 8 (packed 0x5547151) 49 = packed 0x50320344 :=
  p_odd (by decide) (by decide) pc8_0a_24 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_2 : power 8 (packed 0x5547151) 2 = packed 0x33042427 :=
  p_even (by decide) (by decide) pc8_0a_1 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_5 : power 8 (packed 0x5547151) 5 = packed 0x140404 :=
  p_odd (by decide) (by decide) pc8_0a_2 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_11 : power 8 (packed 0x5547151) 11 = packed 0x20075114 :=
  p_odd (by decide) (by decide) pc8_0a_5 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_23 : power 8 (packed 0x5547151) 23 = packed 0x51240373 :=
  p_odd (by decide) (by decide) pc8_0a_11 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_47 : power 8 (packed 0x5547151) 47 = packed 0x40576460 :=
  p_odd (by decide) (by decide) pc8_0a_23 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_94 : power 8 (packed 0x5547151) 94 = packed 0x702741 :=
  p_even (by decide) (by decide) pc8_0a_47 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_189 : power 8 (packed 0x5547151) 189 = packed 0x44405614 :=
  p_odd (by decide) (by decide) pc8_0a_94 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_188 : power 8 (packed 0x5547151) 188 = packed 0x77344255 :=
  p_even (by decide) (by decide) pc8_0a_94 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_46 : power 8 (packed 0x5547151) 46 = packed 0x62335326 :=
  p_even (by decide) (by decide) pc8_0a_23 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_93 : power 8 (packed 0x5547151) 93 = packed 0x10372274 :=
  p_odd (by decide) (by decide) pc8_0a_46 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_187 : power 8 (packed 0x5547151) 187 = packed 0x72523152 :=
  p_odd (by decide) (by decide) pc8_0a_93 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_92 : power 8 (packed 0x5547151) 92 = packed 0x61572127 :=
  p_even (by decide) (by decide) pc8_0a_46 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_185 : power 8 (packed 0x5547151) 185 = packed 0x50615532 :=
  p_odd (by decide) (by decide) pc8_0a_92 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_10 : power 8 (packed 0x5547151) 10 = packed 0x17170010 :=
  p_even (by decide) (by decide) pc8_0a_5 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_20 : power 8 (packed 0x5547151) 20 = packed 0x46607462 :=
  p_even (by decide) (by decide) pc8_0a_10 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_40 : power 8 (packed 0x5547151) 40 = packed 0x1400444 :=
  p_even (by decide) (by decide) pc8_0a_20 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_81 : power 8 (packed 0x5547151) 81 = packed 0x1337402 :=
  p_odd (by decide) (by decide) pc8_0a_40 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_162 : power 8 (packed 0x5547151) 162 = packed 0x44464675 :=
  p_even (by decide) (by decide) pc8_0a_81 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_325 : power 8 (packed 0x5547151) 325 = packed 0x22022720 :=
  p_odd (by decide) (by decide) pc8_0a_162 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_324 : power 8 (packed 0x5547151) 324 = packed 0x44444125 :=
  p_even (by decide) (by decide) pc8_0a_162 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_80 : power 8 (packed 0x5547151) 80 = packed 0x21720112 :=
  p_even (by decide) (by decide) pc8_0a_40 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_161 : power 8 (packed 0x5547151) 161 = packed 0x21152354 :=
  p_odd (by decide) (by decide) pc8_0a_80 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_323 : power 8 (packed 0x5547151) 323 = packed 0x36673054 :=
  p_odd (by decide) (by decide) pc8_0a_161 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_160 : power 8 (packed 0x5547151) 160 = packed 0x54262022 :=
  p_even (by decide) (by decide) pc8_0a_80 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_321 : power 8 (packed 0x5547151) 321 = packed 0x22734573 :=
  p_odd (by decide) (by decide) pc8_0a_160 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_7 : power 8 (packed 0x5547151) 7 = packed 0x67110125 :=
  p_odd (by decide) (by decide) pc8_0a_3 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_14 : power 8 (packed 0x5547151) 14 = packed 0x41036434 :=
  p_even (by decide) (by decide) pc8_0a_7 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_28 : power 8 (packed 0x5547151) 28 = packed 0x12334165 :=
  p_even (by decide) (by decide) pc8_0a_14 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_57 : power 8 (packed 0x5547151) 57 = packed 0x17614263 :=
  p_odd (by decide) (by decide) pc8_0a_28 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_115 : power 8 (packed 0x5547151) 115 = packed 0x75265742 :=
  p_odd (by decide) (by decide) pc8_0a_57 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_230 : power 8 (packed 0x5547151) 230 = packed 0x67515641 :=
  p_even (by decide) (by decide) pc8_0a_115 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_461 : power 8 (packed 0x5547151) 461 = packed 0x77031552 :=
  p_odd (by decide) (by decide) pc8_0a_230 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_460 : power 8 (packed 0x5547151) 460 = packed 0x6242236 :=
  p_even (by decide) (by decide) pc8_0a_230 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_114 : power 8 (packed 0x5547151) 114 = packed 0x11115731 :=
  p_even (by decide) (by decide) pc8_0a_57 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_229 : power 8 (packed 0x5547151) 229 = packed 0x33737227 :=
  p_odd (by decide) (by decide) pc8_0a_114 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_459 : power 8 (packed 0x5547151) 459 = packed 0x37307405 :=
  p_odd (by decide) (by decide) pc8_0a_229 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_228 : power 8 (packed 0x5547151) 228 = packed 0x5473223 :=
  p_even (by decide) (by decide) pc8_0a_114 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_457 : power 8 (packed 0x5547151) 457 = packed 0x53202004 :=
  p_odd (by decide) (by decide) pc8_0a_228 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_4 : power 8 (packed 0x5547151) 4 = packed 0x40141040 :=
  p_even (by decide) (by decide) pc8_0a_2 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_9 : power 8 (packed 0x5547151) 9 = packed 0x6564347 :=
  p_odd (by decide) (by decide) pc8_0a_4 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_18 : power 8 (packed 0x5547151) 18 = packed 0x77344611 :=
  p_even (by decide) (by decide) pc8_0a_9 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_37 : power 8 (packed 0x5547151) 37 = packed 0x45430741 :=
  p_odd (by decide) (by decide) pc8_0a_18 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_74 : power 8 (packed 0x5547151) 74 = packed 0x10540004 :=
  p_even (by decide) (by decide) pc8_0a_37 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_149 : power 8 (packed 0x5547151) 149 = packed 0x44503207 :=
  p_odd (by decide) (by decide) pc8_0a_74 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_298 : power 8 (packed 0x5547151) 298 = packed 0x72352633 :=
  p_even (by decide) (by decide) pc8_0a_149 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_597 : power 8 (packed 0x5547151) 597 = packed 0x37466065 :=
  p_odd (by decide) (by decide) pc8_0a_298 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_596 : power 8 (packed 0x5547151) 596 = packed 0x25541177 :=
  p_even (by decide) (by decide) pc8_0a_298 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_148 : power 8 (packed 0x5547151) 148 = packed 0x34557325 :=
  p_even (by decide) (by decide) pc8_0a_74 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_297 : power 8 (packed 0x5547151) 297 = packed 0x77341456 :=
  p_odd (by decide) (by decide) pc8_0a_148 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_595 : power 8 (packed 0x5547151) 595 = packed 0x66026205 :=
  p_odd (by decide) (by decide) pc8_0a_297 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_296 : power 8 (packed 0x5547151) 296 = packed 0x2155631 :=
  p_even (by decide) (by decide) pc8_0a_148 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0a_593 : power 8 (packed 0x5547151) 593 = packed 0x73625323 :=
  p_odd (by decide) (by decide) pc8_0a_296 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_1 : power 8 (packed 0x5547152) 1 = packed 0x5547152 :=
  p_odd (by decide) (by decide) (p_zero 8 (packed 0x5547152)) rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_3 : power 8 (packed 0x5547152) 3 = packed 0x14005321 :=
  p_odd (by decide) (by decide) pc8_0b_1 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_6 : power 8 (packed 0x5547152) 6 = packed 0x64077714 :=
  p_even (by decide) (by decide) pc8_0b_3 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_13 : power 8 (packed 0x5547152) 13 = packed 0x27226362 :=
  p_odd (by decide) (by decide) pc8_0b_6 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_26 : power 8 (packed 0x5547152) 26 = packed 0x7714330 :=
  p_even (by decide) (by decide) pc8_0b_13 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_53 : power 8 (packed 0x5547152) 53 = packed 0x57643707 :=
  p_odd (by decide) (by decide) pc8_0b_26 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_52 : power 8 (packed 0x5547152) 52 = packed 0x65454733 :=
  p_even (by decide) (by decide) pc8_0b_26 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_12 : power 8 (packed 0x5547152) 12 = packed 0x12466077 :=
  p_even (by decide) (by decide) pc8_0b_6 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_25 : power 8 (packed 0x5547152) 25 = packed 0x41137467 :=
  p_odd (by decide) (by decide) pc8_0b_12 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_51 : power 8 (packed 0x5547152) 51 = packed 0x75637300 :=
  p_odd (by decide) (by decide) pc8_0b_25 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_24 : power 8 (packed 0x5547152) 24 = packed 0x65607034 :=
  p_even (by decide) (by decide) pc8_0b_12 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_49 : power 8 (packed 0x5547152) 49 = packed 0x647610 :=
  p_odd (by decide) (by decide) pc8_0b_24 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_2 : power 8 (packed 0x5547152) 2 = packed 0x35240642 :=
  p_even (by decide) (by decide) pc8_0b_1 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_5 : power 8 (packed 0x5547152) 5 = packed 0x27140130 :=
  p_odd (by decide) (by decide) pc8_0b_2 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_11 : power 8 (packed 0x5547152) 11 = packed 0x71730732 :=
  p_odd (by decide) (by decide) pc8_0b_5 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_23 : power 8 (packed 0x5547152) 23 = packed 0x12512567 :=
  p_odd (by decide) (by decide) pc8_0b_11 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_47 : power 8 (packed 0x5547152) 47 = packed 0x70367216 :=
  p_odd (by decide) (by decide) pc8_0b_23 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_94 : power 8 (packed 0x5547152) 94 = packed 0x55757001 :=
  p_even (by decide) (by decide) pc8_0b_47 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_189 : power 8 (packed 0x5547152) 189 = packed 0x72126346 :=
  p_odd (by decide) (by decide) pc8_0b_94 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_188 : power 8 (packed 0x5547152) 188 = packed 0x7663345 :=
  p_even (by decide) (by decide) pc8_0b_94 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_46 : power 8 (packed 0x5547152) 46 = packed 0x21557077 :=
  p_even (by decide) (by decide) pc8_0b_23 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_93 : power 8 (packed 0x5547152) 93 = packed 0x12372237 :=
  p_odd (by decide) (by decide) pc8_0b_46 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_187 : power 8 (packed 0x5547152) 187 = packed 0x54163154 :=
  p_odd (by decide) (by decide) pc8_0b_93 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_92 : power 8 (packed 0x5547152) 92 = packed 0x60022316 :=
  p_even (by decide) (by decide) pc8_0b_46 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_185 : power 8 (packed 0x5547152) 185 = packed 0x66042364 :=
  p_odd (by decide) (by decide) pc8_0b_92 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_10 : power 8 (packed 0x5547152) 10 = packed 0x54262422 :=
  p_even (by decide) (by decide) pc8_0b_5 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_20 : power 8 (packed 0x5547152) 20 = packed 0x23667171 :=
  p_even (by decide) (by decide) pc8_0b_10 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_40 : power 8 (packed 0x5547152) 40 = packed 0x60756217 :=
  p_even (by decide) (by decide) pc8_0b_20 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_81 : power 8 (packed 0x5547152) 81 = packed 0x35476174 :=
  p_odd (by decide) (by decide) pc8_0b_40 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_162 : power 8 (packed 0x5547152) 162 = packed 0x57561032 :=
  p_even (by decide) (by decide) pc8_0b_81 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_325 : power 8 (packed 0x5547152) 325 = packed 0x50655530 :=
  p_odd (by decide) (by decide) pc8_0b_162 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_324 : power 8 (packed 0x5547152) 324 = packed 0x76277373 :=
  p_even (by decide) (by decide) pc8_0b_162 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_80 : power 8 (packed 0x5547152) 80 = packed 0x42766426 :=
  p_even (by decide) (by decide) pc8_0b_40 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_161 : power 8 (packed 0x5547152) 161 = packed 0x77525124 :=
  p_odd (by decide) (by decide) pc8_0b_80 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_323 : power 8 (packed 0x5547152) 323 = packed 0x76613412 :=
  p_odd (by decide) (by decide) pc8_0b_161 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_160 : power 8 (packed 0x5547152) 160 = packed 0x17174014 :=
  p_even (by decide) (by decide) pc8_0b_80 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_321 : power 8 (packed 0x5547152) 321 = packed 0x15451332 :=
  p_odd (by decide) (by decide) pc8_0b_160 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_7 : power 8 (packed 0x5547152) 7 = packed 0x44624750 :=
  p_odd (by decide) (by decide) pc8_0b_3 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_14 : power 8 (packed 0x5547152) 14 = packed 0x40016504 :=
  p_even (by decide) (by decide) pc8_0b_7 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_28 : power 8 (packed 0x5547152) 28 = packed 0x35400777 :=
  p_even (by decide) (by decide) pc8_0b_14 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_57 : power 8 (packed 0x5547152) 57 = packed 0x22423702 :=
  p_odd (by decide) (by decide) pc8_0b_28 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_115 : power 8 (packed 0x5547152) 115 = packed 0x64470264 :=
  p_odd (by decide) (by decide) pc8_0b_57 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_230 : power 8 (packed 0x5547152) 230 = packed 0x77074777 :=
  p_even (by decide) (by decide) pc8_0b_115 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_461 : power 8 (packed 0x5547152) 461 = packed 0x756333 :=
  p_odd (by decide) (by decide) pc8_0b_230 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_460 : power 8 (packed 0x5547152) 460 = packed 0x35141653 :=
  p_even (by decide) (by decide) pc8_0b_230 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_114 : power 8 (packed 0x5547152) 114 = packed 0x1250440 :=
  p_even (by decide) (by decide) pc8_0b_57 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_229 : power 8 (packed 0x5547152) 229 = packed 0x66504547 :=
  p_odd (by decide) (by decide) pc8_0b_114 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_459 : power 8 (packed 0x5547152) 459 = packed 0x77305425 :=
  p_odd (by decide) (by decide) pc8_0b_229 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_228 : power 8 (packed 0x5547152) 228 = packed 0x76534021 :=
  p_even (by decide) (by decide) pc8_0b_114 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_457 : power 8 (packed 0x5547152) 457 = packed 0x53264005 :=
  p_odd (by decide) (by decide) pc8_0b_228 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_4 : power 8 (packed 0x5547152) 4 = packed 0x66141407 :=
  p_even (by decide) (by decide) pc8_0b_2 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_9 : power 8 (packed 0x5547152) 9 = packed 0x75371207 :=
  p_odd (by decide) (by decide) pc8_0b_4 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_18 : power 8 (packed 0x5547152) 18 = packed 0x47223741 :=
  p_even (by decide) (by decide) pc8_0b_9 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_37 : power 8 (packed 0x5547152) 37 = packed 0x67742624 :=
  p_odd (by decide) (by decide) pc8_0b_18 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_74 : power 8 (packed 0x5547152) 74 = packed 0x30674100 :=
  p_even (by decide) (by decide) pc8_0b_37 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_149 : power 8 (packed 0x5547152) 149 = packed 0x20761440 :=
  p_odd (by decide) (by decide) pc8_0b_74 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_298 : power 8 (packed 0x5547152) 298 = packed 0x76550636 :=
  p_even (by decide) (by decide) pc8_0b_149 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_597 : power 8 (packed 0x5547152) 597 = packed 0x77404660 :=
  p_odd (by decide) (by decide) pc8_0b_298 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_596 : power 8 (packed 0x5547152) 596 = packed 0x1321552 :=
  p_even (by decide) (by decide) pc8_0b_298 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_148 : power 8 (packed 0x5547152) 148 = packed 0x12265440 :=
  p_even (by decide) (by decide) pc8_0b_74 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_297 : power 8 (packed 0x5547152) 297 = packed 0x60246417 :=
  p_odd (by decide) (by decide) pc8_0b_148 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_595 : power 8 (packed 0x5547152) 595 = packed 0x62066405 :=
  p_odd (by decide) (by decide) pc8_0b_297 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_296 : power 8 (packed 0x5547152) 296 = packed 0x46447511 :=
  p_even (by decide) (by decide) pc8_0b_148 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_0b_593 : power 8 (packed 0x5547152) 593 = packed 0x42452465 :=
  p_odd (by decide) (by decide) pc8_0b_296 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem plus_pc8_0 : plus 8 (packed 0x5547151) (K 1) = packed 0x5547152 := rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith8_0_53 : Fr 8 53 A0 = K 0 := by
  change Fr 8 53 (packed 0x5547151) = K 0
  simp only [Fr, symr, plus_pc8_0, show (53 : ℕ)-1 = 52 by decide, show (53 : ℕ)-2 = 51 by decide, show (53 : ℕ)-4 = 49 by decide,
    pc8_0a_53, pc8_0b_53, pc8_0a_52, pc8_0b_52, pc8_0a_51, pc8_0b_51, pc8_0a_49, pc8_0b_49]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith8_0_189 : Fr 8 189 A0 = K 0 := by
  change Fr 8 189 (packed 0x5547151) = K 0
  simp only [Fr, symr, plus_pc8_0, show (189 : ℕ)-1 = 188 by decide, show (189 : ℕ)-2 = 187 by decide, show (189 : ℕ)-4 = 185 by decide,
    pc8_0a_189, pc8_0b_189, pc8_0a_188, pc8_0b_188, pc8_0a_187, pc8_0b_187, pc8_0a_185, pc8_0b_185]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith8_0_325 : Fr 8 325 A0 = K 0 := by
  change Fr 8 325 (packed 0x5547151) = K 0
  simp only [Fr, symr, plus_pc8_0, show (325 : ℕ)-1 = 324 by decide, show (325 : ℕ)-2 = 323 by decide, show (325 : ℕ)-4 = 321 by decide,
    pc8_0a_325, pc8_0b_325, pc8_0a_324, pc8_0b_324, pc8_0a_323, pc8_0b_323, pc8_0a_321, pc8_0b_321]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith8_0_461 : Fr 8 461 A0 = K 0 := by
  change Fr 8 461 (packed 0x5547151) = K 0
  simp only [Fr, symr, plus_pc8_0, show (461 : ℕ)-1 = 460 by decide, show (461 : ℕ)-2 = 459 by decide, show (461 : ℕ)-4 = 457 by decide,
    pc8_0a_461, pc8_0b_461, pc8_0a_460, pc8_0b_460, pc8_0a_459, pc8_0b_459, pc8_0a_457, pc8_0b_457]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith8_0_597 : Fr 8 597 A0 = K 0 := by
  change Fr 8 597 (packed 0x5547151) = K 0
  simp only [Fr, symr, plus_pc8_0, show (597 : ℕ)-1 = 596 by decide, show (597 : ℕ)-2 = 595 by decide, show (597 : ℕ)-4 = 593 by decide,
    pc8_0a_597, pc8_0b_597, pc8_0a_596, pc8_0b_596, pc8_0a_595, pc8_0b_595, pc8_0a_593, pc8_0b_593]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_1 : power 8 (packed 0x5547155) 1 = packed 0x5547155 :=
  p_odd (by decide) (by decide) (p_zero 8 (packed 0x5547155)) rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_3 : power 8 (packed 0x5547155) 3 = packed 0x40102454 :=
  p_odd (by decide) (by decide) pc8_1a_1 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_7 : power 8 (packed 0x5547155) 7 = packed 0x23550565 :=
  p_odd (by decide) (by decide) pc8_1a_3 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_15 : power 8 (packed 0x5547155) 15 = packed 0x10215136 :=
  p_odd (by decide) (by decide) pc8_1a_7 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_30 : power 8 (packed 0x5547155) 30 = packed 0x73003706 :=
  p_even (by decide) (by decide) pc8_1a_15 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_60 : power 8 (packed 0x5547155) 60 = packed 0x23111205 :=
  p_even (by decide) (by decide) pc8_1a_30 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_121 : power 8 (packed 0x5547155) 121 = packed 0x77031512 :=
  p_odd (by decide) (by decide) pc8_1a_60 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_120 : power 8 (packed 0x5547155) 120 = packed 0x6242236 :=
  p_even (by decide) (by decide) pc8_1a_60 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_14 : power 8 (packed 0x5547155) 14 = packed 0x41036434 :=
  p_even (by decide) (by decide) pc8_1a_7 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_29 : power 8 (packed 0x5547155) 29 = packed 0x53711155 :=
  p_odd (by decide) (by decide) pc8_1a_14 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_59 : power 8 (packed 0x5547155) 59 = packed 0x77373227 :=
  p_odd (by decide) (by decide) pc8_1a_29 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_119 : power 8 (packed 0x5547155) 119 = packed 0x33303001 :=
  p_odd (by decide) (by decide) pc8_1a_59 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_58 : power 8 (packed 0x5547155) 58 = packed 0x5433667 :=
  p_even (by decide) (by decide) pc8_1a_29 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_117 : power 8 (packed 0x5547155) 117 = packed 0x17642004 :=
  p_odd (by decide) (by decide) pc8_1a_58 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_2 : power 8 (packed 0x5547155) 2 = packed 0x33042427 :=
  p_even (by decide) (by decide) pc8_1a_1 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_4 : power 8 (packed 0x5547155) 4 = packed 0x40141040 :=
  p_even (by decide) (by decide) pc8_1a_2 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_8 : power 8 (packed 0x5547155) 8 = packed 0x76150676 :=
  p_even (by decide) (by decide) pc8_1a_4 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_16 : power 8 (packed 0x5547155) 16 = packed 0x1321552 :=
  p_even (by decide) (by decide) pc8_1a_8 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_32 : power 8 (packed 0x5547155) 32 = packed 0x35240202 :=
  p_even (by decide) (by decide) pc8_1a_16 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_64 : power 8 (packed 0x5547155) 64 = packed 0x66141407 :=
  p_even (by decide) (by decide) pc8_1a_32 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_128 : power 8 (packed 0x5547155) 128 = packed 0x76316233 :=
  p_even (by decide) (by decide) pc8_1a_64 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_257 : power 8 (packed 0x5547155) 257 = packed 0x33062421 :=
  p_odd (by decide) (by decide) pc8_1a_128 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_256 : power 8 (packed 0x5547155) 256 = packed 0x25541177 :=
  p_even (by decide) (by decide) pc8_1a_128 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_31 : power 8 (packed 0x5547155) 31 = packed 0x15574024 :=
  p_odd (by decide) (by decide) pc8_1a_15 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_63 : power 8 (packed 0x5547155) 63 = packed 0x56335507 :=
  p_odd (by decide) (by decide) pc8_1a_31 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_127 : power 8 (packed 0x5547155) 127 = packed 0x73701456 :=
  p_odd (by decide) (by decide) pc8_1a_63 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_255 : power 8 (packed 0x5547155) 255 = packed 0x26062641 :=
  p_odd (by decide) (by decide) pc8_1a_127 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_126 : power 8 (packed 0x5547155) 126 = packed 0x2551231 :=
  p_even (by decide) (by decide) pc8_1a_63 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_253 : power 8 (packed 0x5547155) 253 = packed 0x77225323 :=
  p_odd (by decide) (by decide) pc8_1a_126 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_6 : power 8 (packed 0x5547155) 6 = packed 0x51170554 :=
  p_even (by decide) (by decide) pc8_1a_3 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_12 : power 8 (packed 0x5547155) 12 = packed 0x4413646 :=
  p_even (by decide) (by decide) pc8_1a_6 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_24 : power 8 (packed 0x5547155) 24 = packed 0x54474773 :=
  p_even (by decide) (by decide) pc8_1a_12 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_49 : power 8 (packed 0x5547155) 49 = packed 0x10324740 :=
  p_odd (by decide) (by decide) pc8_1a_24 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_98 : power 8 (packed 0x5547155) 98 = packed 0x12305367 :=
  p_even (by decide) (by decide) pc8_1a_49 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_196 : power 8 (packed 0x5547155) 196 = packed 0x33103766 :=
  p_even (by decide) (by decide) pc8_1a_98 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_393 : power 8 (packed 0x5547155) 393 = packed 0x44056661 :=
  p_odd (by decide) (by decide) pc8_1a_196 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_392 : power 8 (packed 0x5547155) 392 = packed 0x32205271 :=
  p_even (by decide) (by decide) pc8_1a_196 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_48 : power 8 (packed 0x5547155) 48 = packed 0x14463543 :=
  p_even (by decide) (by decide) pc8_1a_24 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_97 : power 8 (packed 0x5547155) 97 = packed 0x64231000 :=
  p_odd (by decide) (by decide) pc8_1a_48 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_195 : power 8 (packed 0x5547155) 195 = packed 0x35250517 :=
  p_odd (by decide) (by decide) pc8_1a_97 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_391 : power 8 (packed 0x5547155) 391 = packed 0x17651124 :=
  p_odd (by decide) (by decide) pc8_1a_195 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_194 : power 8 (packed 0x5547155) 194 = packed 0x14030737 :=
  p_even (by decide) (by decide) pc8_1a_97 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_389 : power 8 (packed 0x5547155) 389 = packed 0x10324740 :=
  p_odd (by decide) (by decide) pc8_1a_194 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_33 : power 8 (packed 0x5547155) 33 = packed 0x63205163 :=
  p_odd (by decide) (by decide) pc8_1a_16 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_66 : power 8 (packed 0x5547155) 66 = packed 0x4730133 :=
  p_even (by decide) (by decide) pc8_1a_33 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_132 : power 8 (packed 0x5547155) 132 = packed 0x60334622 :=
  p_even (by decide) (by decide) pc8_1a_66 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_264 : power 8 (packed 0x5547155) 264 = packed 0x40742345 :=
  p_even (by decide) (by decide) pc8_1a_132 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_529 : power 8 (packed 0x5547155) 529 = packed 0x5650 :=
  p_odd (by decide) (by decide) pc8_1a_264 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_528 : power 8 (packed 0x5547155) 528 = packed 0x77344255 :=
  p_even (by decide) (by decide) pc8_1a_264 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_65 : power 8 (packed 0x5547155) 65 = packed 0x41403535 :=
  p_odd (by decide) (by decide) pc8_1a_32 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_131 : power 8 (packed 0x5547155) 131 = packed 0x66317762 :=
  p_odd (by decide) (by decide) pc8_1a_65 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_263 : power 8 (packed 0x5547155) 263 = packed 0x14336230 :=
  p_odd (by decide) (by decide) pc8_1a_131 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_527 : power 8 (packed 0x5547155) 527 = packed 0x76127512 :=
  p_odd (by decide) (by decide) pc8_1a_263 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_262 : power 8 (packed 0x5547155) 262 = packed 0x25576567 :=
  p_even (by decide) (by decide) pc8_1a_131 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_525 : power 8 (packed 0x5547155) 525 = packed 0x54655572 :=
  p_odd (by decide) (by decide) pc8_1a_262 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_5 : power 8 (packed 0x5547155) 5 = packed 0x544404 :=
  p_odd (by decide) (by decide) pc8_1a_2 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_10 : power 8 (packed 0x5547155) 10 = packed 0x17170010 :=
  p_even (by decide) (by decide) pc8_1a_5 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_20 : power 8 (packed 0x5547155) 20 = packed 0x46607462 :=
  p_even (by decide) (by decide) pc8_1a_10 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_41 : power 8 (packed 0x5547155) 41 = packed 0x4775033 :=
  p_odd (by decide) (by decide) pc8_1a_20 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_83 : power 8 (packed 0x5547155) 83 = packed 0x77661363 :=
  p_odd (by decide) (by decide) pc8_1a_41 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_166 : power 8 (packed 0x5547155) 166 = packed 0x45553402 :=
  p_even (by decide) (by decide) pc8_1a_83 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_332 : power 8 (packed 0x5547155) 332 = packed 0x4424235 :=
  p_even (by decide) (by decide) pc8_1a_166 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_665 : power 8 (packed 0x5547155) 665 = packed 0x22022324 :=
  p_odd (by decide) (by decide) pc8_1a_332 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_664 : power 8 (packed 0x5547155) 664 = packed 0x44444125 :=
  p_even (by decide) (by decide) pc8_1a_332 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_82 : power 8 (packed 0x5547155) 82 = packed 0x5324244 :=
  p_even (by decide) (by decide) pc8_1a_41 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_165 : power 8 (packed 0x5547155) 165 = packed 0x25546752 :=
  p_odd (by decide) (by decide) pc8_1a_82 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_331 : power 8 (packed 0x5547155) 331 = packed 0x65116354 :=
  p_odd (by decide) (by decide) pc8_1a_165 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_663 : power 8 (packed 0x5547155) 663 = packed 0x32633410 :=
  p_odd (by decide) (by decide) pc8_1a_331 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_330 : power 8 (packed 0x5547155) 330 = packed 0x50266462 :=
  p_even (by decide) (by decide) pc8_1a_165 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1a_661 : power 8 (packed 0x5547155) 661 = packed 0x26730137 :=
  p_odd (by decide) (by decide) pc8_1a_330 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_1 : power 8 (packed 0x5547156) 1 = packed 0x5547156 :=
  p_odd (by decide) (by decide) (p_zero 8 (packed 0x5547156)) rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_3 : power 8 (packed 0x5547156) 3 = packed 0x50005321 :=
  p_odd (by decide) (by decide) pc8_1b_1 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_7 : power 8 (packed 0x5547156) 7 = packed 0x44660310 :=
  p_odd (by decide) (by decide) pc8_1b_3 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_15 : power 8 (packed 0x5547156) 15 = packed 0x62006320 :=
  p_odd (by decide) (by decide) pc8_1b_7 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_30 : power 8 (packed 0x5547156) 30 = packed 0x44414044 :=
  p_even (by decide) (by decide) pc8_1b_15 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_60 : power 8 (packed 0x5547156) 60 = packed 0x77070777 :=
  p_even (by decide) (by decide) pc8_1b_30 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_121 : power 8 (packed 0x5547156) 121 = packed 0x44352377 :=
  p_odd (by decide) (by decide) pc8_1b_60 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_120 : power 8 (packed 0x5547156) 120 = packed 0x35141653 :=
  p_even (by decide) (by decide) pc8_1b_60 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_14 : power 8 (packed 0x5547156) 14 = packed 0x40016504 :=
  p_even (by decide) (by decide) pc8_1b_7 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_29 : power 8 (packed 0x5547156) 29 = packed 0x65434266 :=
  p_odd (by decide) (by decide) pc8_1b_14 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_59 : power 8 (packed 0x5547156) 59 = packed 0x26540543 :=
  p_odd (by decide) (by decide) pc8_1b_29 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_119 : power 8 (packed 0x5547156) 119 = packed 0x33705461 :=
  p_odd (by decide) (by decide) pc8_1b_59 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_58 : power 8 (packed 0x5547156) 58 = packed 0x36530021 :=
  p_even (by decide) (by decide) pc8_1b_29 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_117 : power 8 (packed 0x5547156) 117 = packed 0x57660041 :=
  p_odd (by decide) (by decide) pc8_1b_58 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_2 : power 8 (packed 0x5547156) 2 = packed 0x35240642 :=
  p_even (by decide) (by decide) pc8_1b_1 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_4 : power 8 (packed 0x5547156) 4 = packed 0x66141407 :=
  p_even (by decide) (by decide) pc8_1b_2 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_8 : power 8 (packed 0x5547156) 8 = packed 0x76316233 :=
  p_even (by decide) (by decide) pc8_1b_4 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_16 : power 8 (packed 0x5547156) 16 = packed 0x25541177 :=
  p_even (by decide) (by decide) pc8_1b_8 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_32 : power 8 (packed 0x5547156) 32 = packed 0x33006463 :=
  p_even (by decide) (by decide) pc8_1b_16 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_64 : power 8 (packed 0x5547156) 64 = packed 0x40141040 :=
  p_even (by decide) (by decide) pc8_1b_32 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_128 : power 8 (packed 0x5547156) 128 = packed 0x76150676 :=
  p_even (by decide) (by decide) pc8_1b_64 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_257 : power 8 (packed 0x5547156) 257 = packed 0x73000220 :=
  p_odd (by decide) (by decide) pc8_1b_128 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_256 : power 8 (packed 0x5547156) 256 = packed 0x1321552 :=
  p_even (by decide) (by decide) pc8_1b_128 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_31 : power 8 (packed 0x5547156) 31 = packed 0x5163055 :=
  p_odd (by decide) (by decide) pc8_1b_15 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_63 : power 8 (packed 0x5547156) 63 = packed 0x16663446 :=
  p_odd (by decide) (by decide) pc8_1b_31 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_127 : power 8 (packed 0x5547156) 127 = packed 0x20646013 :=
  p_odd (by decide) (by decide) pc8_1b_63 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_255 : power 8 (packed 0x5547156) 255 = packed 0x62066001 :=
  p_odd (by decide) (by decide) pc8_1b_127 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_126 : power 8 (packed 0x5547156) 126 = packed 0x42003555 :=
  p_even (by decide) (by decide) pc8_1b_63 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_253 : power 8 (packed 0x5547156) 253 = packed 0x46412061 :=
  p_odd (by decide) (by decide) pc8_1b_126 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_6 : power 8 (packed 0x5547156) 6 = packed 0x64077714 :=
  p_even (by decide) (by decide) pc8_1b_3 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_12 : power 8 (packed 0x5547156) 12 = packed 0x12466077 :=
  p_even (by decide) (by decide) pc8_1b_6 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_24 : power 8 (packed 0x5547156) 24 = packed 0x65607034 :=
  p_even (by decide) (by decide) pc8_1b_12 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_49 : power 8 (packed 0x5547156) 49 = packed 0x247650 :=
  p_odd (by decide) (by decide) pc8_1b_24 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_98 : power 8 (packed 0x5547156) 98 = packed 0x5024504 :=
  p_even (by decide) (by decide) pc8_1b_49 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_196 : power 8 (packed 0x5547156) 196 = packed 0x3310374 :=
  p_even (by decide) (by decide) pc8_1b_98 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_393 : power 8 (packed 0x5547156) 393 = packed 0x53603343 :=
  p_odd (by decide) (by decide) pc8_1b_196 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_392 : power 8 (packed 0x5547156) 392 = packed 0x65454733 :=
  p_even (by decide) (by decide) pc8_1b_196 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_48 : power 8 (packed 0x5547156) 48 = packed 0x44562210 :=
  p_even (by decide) (by decide) pc8_1b_24 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_97 : power 8 (packed 0x5547156) 97 = packed 0x30604231 :=
  p_odd (by decide) (by decide) pc8_1b_48 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_195 : power 8 (packed 0x5547156) 195 = packed 0x45173427 :=
  p_odd (by decide) (by decide) pc8_1b_97 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_391 : power 8 (packed 0x5547156) 391 = packed 0x75637340 :=
  p_odd (by decide) (by decide) pc8_1b_195 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_194 : power 8 (packed 0x5547156) 194 = packed 0x61647034 :=
  p_even (by decide) (by decide) pc8_1b_97 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_389 : power 8 (packed 0x5547156) 389 = packed 0x247650 :=
  p_odd (by decide) (by decide) pc8_1b_194 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_33 : power 8 (packed 0x5547156) 33 = packed 0x73144437 :=
  p_odd (by decide) (by decide) pc8_1b_16 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_66 : power 8 (packed 0x5547156) 66 = packed 0x11431514 :=
  p_even (by decide) (by decide) pc8_1b_33 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_132 : power 8 (packed 0x5547156) 132 = packed 0x54747450 :=
  p_even (by decide) (by decide) pc8_1b_66 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_264 : power 8 (packed 0x5547156) 264 = packed 0x55717401 :=
  p_even (by decide) (by decide) pc8_1b_132 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_529 : power 8 (packed 0x5547156) 529 = packed 0x76122742 :=
  p_odd (by decide) (by decide) pc8_1b_264 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_528 : power 8 (packed 0x5547156) 528 = packed 0x7663345 :=
  p_even (by decide) (by decide) pc8_1b_264 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_65 : power 8 (packed 0x5547156) 65 = packed 0x40605444 :=
  p_odd (by decide) (by decide) pc8_1b_32 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_131 : power 8 (packed 0x5547156) 131 = packed 0x41331077 :=
  p_odd (by decide) (by decide) pc8_1b_65 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_263 : power 8 (packed 0x5547156) 263 = packed 0x16372277 :=
  p_odd (by decide) (by decide) pc8_1b_131 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_527 : power 8 (packed 0x5547156) 527 = packed 0x50567510 :=
  p_odd (by decide) (by decide) pc8_1b_263 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_262 : power 8 (packed 0x5547156) 262 = packed 0x20022352 :=
  p_even (by decide) (by decide) pc8_1b_131 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_525 : power 8 (packed 0x5547156) 525 = packed 0x66002764 :=
  p_odd (by decide) (by decide) pc8_1b_262 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_5 : power 8 (packed 0x5547156) 5 = packed 0x27544134 :=
  p_odd (by decide) (by decide) pc8_1b_2 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_10 : power 8 (packed 0x5547156) 10 = packed 0x54262422 :=
  p_even (by decide) (by decide) pc8_1b_5 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_20 : power 8 (packed 0x5547156) 20 = packed 0x23667171 :=
  p_even (by decide) (by decide) pc8_1b_10 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_41 : power 8 (packed 0x5547156) 41 = packed 0x6665575 :=
  p_odd (by decide) (by decide) pc8_1b_20 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_83 : power 8 (packed 0x5547156) 83 = packed 0x6416465 :=
  p_odd (by decide) (by decide) pc8_1b_41 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_166 : power 8 (packed 0x5547156) 166 = packed 0x77454730 :=
  p_even (by decide) (by decide) pc8_1b_83 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_332 : power 8 (packed 0x5547156) 332 = packed 0x53521436 :=
  p_even (by decide) (by decide) pc8_1b_166 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_665 : power 8 (packed 0x5547156) 665 = packed 0x10611174 :=
  p_odd (by decide) (by decide) pc8_1b_332 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_664 : power 8 (packed 0x5547156) 664 = packed 0x76277373 :=
  p_even (by decide) (by decide) pc8_1b_332 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_82 : power 8 (packed 0x5547156) 82 = packed 0x45674321 :=
  p_even (by decide) (by decide) pc8_1b_41 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_165 : power 8 (packed 0x5547156) 165 = packed 0x20544404 :=
  p_odd (by decide) (by decide) pc8_1b_82 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_331 : power 8 (packed 0x5547156) 331 = packed 0x77125524 :=
  p_odd (by decide) (by decide) pc8_1b_165 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_663 : power 8 (packed 0x5547156) 663 = packed 0x36617456 :=
  p_odd (by decide) (by decide) pc8_1b_331 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_330 : power 8 (packed 0x5547156) 330 = packed 0x17574014 :=
  p_even (by decide) (by decide) pc8_1b_165 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc8_1b_661 : power 8 (packed 0x5547156) 661 = packed 0x15455332 :=
  p_odd (by decide) (by decide) pc8_1b_330 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem plus_pc8_1 : plus 8 (packed 0x5547155) (K 1) = packed 0x5547156 := rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith8_1_121 : Fr 8 121 A1 = K 0 := by
  change Fr 8 121 (packed 0x5547155) = K 0
  simp only [Fr, symr, plus_pc8_1, show (121 : ℕ)-1 = 120 by decide, show (121 : ℕ)-2 = 119 by decide, show (121 : ℕ)-4 = 117 by decide,
    pc8_1a_121, pc8_1b_121, pc8_1a_120, pc8_1b_120, pc8_1a_119, pc8_1b_119, pc8_1a_117, pc8_1b_117]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith8_1_257 : Fr 8 257 A1 = K 0 := by
  change Fr 8 257 (packed 0x5547155) = K 0
  simp only [Fr, symr, plus_pc8_1, show (257 : ℕ)-1 = 256 by decide, show (257 : ℕ)-2 = 255 by decide, show (257 : ℕ)-4 = 253 by decide,
    pc8_1a_257, pc8_1b_257, pc8_1a_256, pc8_1b_256, pc8_1a_255, pc8_1b_255, pc8_1a_253, pc8_1b_253]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith8_1_393 : Fr 8 393 A1 = K 0 := by
  change Fr 8 393 (packed 0x5547155) = K 0
  simp only [Fr, symr, plus_pc8_1, show (393 : ℕ)-1 = 392 by decide, show (393 : ℕ)-2 = 391 by decide, show (393 : ℕ)-4 = 389 by decide,
    pc8_1a_393, pc8_1b_393, pc8_1a_392, pc8_1b_392, pc8_1a_391, pc8_1b_391, pc8_1a_389, pc8_1b_389]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith8_1_529 : Fr 8 529 A1 = K 0 := by
  change Fr 8 529 (packed 0x5547155) = K 0
  simp only [Fr, symr, plus_pc8_1, show (529 : ℕ)-1 = 528 by decide, show (529 : ℕ)-2 = 527 by decide, show (529 : ℕ)-4 = 525 by decide,
    pc8_1a_529, pc8_1b_529, pc8_1a_528, pc8_1b_528, pc8_1a_527, pc8_1b_527, pc8_1a_525, pc8_1b_525]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith8_1_665 : Fr 8 665 A1 = K 0 := by
  change Fr 8 665 (packed 0x5547155) = K 0
  simp only [Fr, symr, plus_pc8_1, show (665 : ℕ)-1 = 664 by decide, show (665 : ℕ)-2 = 663 by decide, show (665 : ℕ)-4 = 661 by decide,
    pc8_1a_665, pc8_1b_665, pc8_1a_664, pc8_1b_664, pc8_1a_663, pc8_1b_663, pc8_1a_661, pc8_1b_661]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_1 : power 16 (packed 0x5547151) 1 = packed 0x5547151 :=
  p_odd (by decide) (by decide) (p_zero 16 (packed 0x5547151)) rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_2 : power 16 (packed 0x5547151) 2 = packed 0x3b8ca42f :=
  p_even (by decide) (by decide) pc16_0a_1 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_4 : power 16 (packed 0x5547151) 4 = packed 0x48141840 :=
  p_even (by decide) (by decide) pc16_0a_2 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_8 : power 16 (packed 0x5547151) 8 = packed 0xfe9586f6 :=
  p_even (by decide) (by decide) pc16_0a_4 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_16 : power 16 (packed 0x5547151) 16 = packed 0x893a95da :=
  p_even (by decide) (by decide) pc16_0a_8 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_32 : power 16 (packed 0x5547151) 32 = packed 0xb5248a8a :=
  p_even (by decide) (by decide) pc16_0a_16 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_65 : power 16 (packed 0x5547151) 65 = packed 0x4100fd31 :=
  p_odd (by decide) (by decide) pc16_0a_32 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_131 : power 16 (packed 0x5547151) 131 = packed 0xeefd7fa6 :=
  p_odd (by decide) (by decide) pc16_0a_65 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_263 : power 16 (packed 0x5547151) 263 = packed 0x90ff6e34 :=
  p_odd (by decide) (by decide) pc16_0a_131 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_526 : power 16 (packed 0x5547151) 526 = packed 0x9b65d92 :=
  p_even (by decide) (by decide) pc16_0a_263 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_262 : power 16 (packed 0x5547151) 262 = packed 0x2dd7656f :=
  p_even (by decide) (by decide) pc16_0a_131 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_525 : power 16 (packed 0x5547151) 525 = packed 0xd8e155ba :=
  p_odd (by decide) (by decide) pc16_0a_262 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_524 : power 16 (packed 0x5547151) 524 = packed 0x1c7a0f8 :=
  p_even (by decide) (by decide) pc16_0a_262 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_130 : power 16 (packed 0x5547151) 130 = packed 0xe871ead7 :=
  p_even (by decide) (by decide) pc16_0a_65 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_261 : power 16 (packed 0x5547151) 261 = packed 0x7bd1855e :=
  p_odd (by decide) (by decide) pc16_0a_130 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_522 : power 16 (packed 0x5547151) 522 = packed 0x80c1b68e :=
  p_even (by decide) (by decide) pc16_0a_261 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_9 : power 16 (packed 0x5547151) 9 = packed 0x865e4b47 :=
  p_odd (by decide) (by decide) pc16_0a_4 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_18 : power 16 (packed 0x5547151) 18 = packed 0xff344e19 :=
  p_even (by decide) (by decide) pc16_0a_9 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_37 : power 16 (packed 0x5547151) 37 = packed 0x4d4b0fc9 :=
  p_odd (by decide) (by decide) pc16_0a_18 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_75 : power 16 (packed 0x5547151) 75 = packed 0x9c048c88 :=
  p_odd (by decide) (by decide) pc16_0a_37 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_150 : power 16 (packed 0x5547151) 150 = packed 0x63e2f971 :=
  p_even (by decide) (by decide) pc16_0a_75 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_301 : power 16 (packed 0x5547151) 301 = packed 0xaeb573aa :=
  p_odd (by decide) (by decide) pc16_0a_150 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_603 : power 16 (packed 0x5547151) 603 = packed 0x907fe6b4 :=
  p_odd (by decide) (by decide) pc16_0a_301 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_1206 : power 16 (packed 0x5547151) 1206 = packed 0x9b65d92 :=
  p_even (by decide) (by decide) pc16_0a_603 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_602 : power 16 (packed 0x5547151) 602 = packed 0xa5d7edef :=
  p_even (by decide) (by decide) pc16_0a_301 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_1205 : power 16 (packed 0x5547151) 1205 = packed 0xd8e155ba :=
  p_odd (by decide) (by decide) pc16_0a_602 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_1204 : power 16 (packed 0x5547151) 1204 = packed 0x1c7a0f8 :=
  p_even (by decide) (by decide) pc16_0a_602 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_300 : power 16 (packed 0x5547151) 300 = packed 0xe8f5e21f :=
  p_even (by decide) (by decide) pc16_0a_150 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_601 : power 16 (packed 0x5547151) 601 = packed 0x7bd98dde :=
  p_odd (by decide) (by decide) pc16_0a_300 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0a_1202 : power 16 (packed 0x5547151) 1202 = packed 0x80c1b68e :=
  p_even (by decide) (by decide) pc16_0a_601 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_1 : power 16 (packed 0x5547152) 1 = packed 0x5547152 :=
  p_odd (by decide) (by decide) (p_zero 16 (packed 0x5547152)) rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_2 : power 16 (packed 0x5547152) 2 = packed 0x352486c2 :=
  p_even (by decide) (by decide) pc16_0b_1 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_4 : power 16 (packed 0x5547152) 4 = packed 0x6e9c148f :=
  p_even (by decide) (by decide) pc16_0b_2 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_8 : power 16 (packed 0x5547152) 8 = packed 0x7eb9e2bb :=
  p_even (by decide) (by decide) pc16_0b_4 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_16 : power 16 (packed 0x5547152) 16 = packed 0xad5c99ff :=
  p_even (by decide) (by decide) pc16_0b_8 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_32 : power 16 (packed 0x5547152) 32 = packed 0x33006ceb :=
  p_even (by decide) (by decide) pc16_0b_16 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_65 : power 16 (packed 0x5547152) 65 = packed 0xc820144c :=
  p_odd (by decide) (by decide) pc16_0b_32 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_131 : power 16 (packed 0x5547152) 131 = packed 0x4dbb18ff :=
  p_odd (by decide) (by decide) pc16_0b_65 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_263 : power 16 (packed 0x5547152) 263 = packed 0x9637a6bf :=
  p_odd (by decide) (by decide) pc16_0b_131 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_526 : power 16 (packed 0x5547152) 526 = packed 0xa990d17f :=
  p_even (by decide) (by decide) pc16_0b_263 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_262 : power 16 (packed 0x5547152) 262 = packed 0xa00aa352 :=
  p_even (by decide) (by decide) pc16_0b_131 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_525 : power 16 (packed 0x5547152) 525 = packed 0xee04abec :=
  p_odd (by decide) (by decide) pc16_0b_262 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_524 : power 16 (packed 0x5547152) 524 = packed 0x88c16184 :=
  p_even (by decide) (by decide) pc16_0b_262 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_130 : power 16 (packed 0x5547152) 130 = packed 0x81488c8c :=
  p_even (by decide) (by decide) pc16_0b_65 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_261 : power 16 (packed 0x5547152) 261 = packed 0xa22d751c :=
  p_odd (by decide) (by decide) pc16_0b_130 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_522 : power 16 (packed 0x5547152) 522 = packed 0x5a0624b7 :=
  p_even (by decide) (by decide) pc16_0b_261 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_9 : power 16 (packed 0x5547152) 9 = packed 0xfdbf9a8f :=
  p_odd (by decide) (by decide) pc16_0b_4 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_18 : power 16 (packed 0x5547152) 18 = packed 0xcf2a3f41 :=
  p_even (by decide) (by decide) pc16_0b_9 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_37 : power 16 (packed 0x5547152) 37 = packed 0x6ff42ea4 :=
  p_odd (by decide) (by decide) pc16_0b_18 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_75 : power 16 (packed 0x5547152) 75 = packed 0xd5bf245a :=
  p_odd (by decide) (by decide) pc16_0b_37 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_150 : power 16 (packed 0x5547152) 150 = packed 0x866430a2 :=
  p_even (by decide) (by decide) pc16_0b_75 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_301 : power 16 (packed 0x5547152) 301 = packed 0x893f5c7f :=
  p_odd (by decide) (by decide) pc16_0b_150 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_603 : power 16 (packed 0x5547152) 603 = packed 0x9e37aebf :=
  p_odd (by decide) (by decide) pc16_0b_301 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_1206 : power 16 (packed 0x5547152) 1206 = packed 0xa990d17f :=
  p_even (by decide) (by decide) pc16_0b_603 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_602 : power 16 (packed 0x5547152) 602 = packed 0x200aa3da :=
  p_even (by decide) (by decide) pc16_0b_301 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_1205 : power 16 (packed 0x5547152) 1205 = packed 0xee04abec :=
  p_odd (by decide) (by decide) pc16_0b_602 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_1204 : power 16 (packed 0x5547152) 1204 = packed 0x88c16184 :=
  p_even (by decide) (by decide) pc16_0b_602 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_300 : power 16 (packed 0x5547152) 300 = packed 0x89c88444 :=
  p_even (by decide) (by decide) pc16_0b_150 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_601 : power 16 (packed 0x5547152) 601 = packed 0x2aa57d9c :=
  p_odd (by decide) (by decide) pc16_0b_300 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_0b_1202 : power 16 (packed 0x5547152) 1202 = packed 0x5a0624b7 :=
  p_even (by decide) (by decide) pc16_0b_601 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem plus_pc16_0 : plus 16 (packed 0x5547151) (K 1) = packed 0x5547152 := rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith16_0_526 : Fr 16 526 A0 = Q0 := by
  change Fr 16 526 (packed 0x5547151) = Q0
  simp only [Fr, symr, plus_pc16_0, show (526 : ℕ)-1 = 525 by decide, show (526 : ℕ)-2 = 524 by decide, show (526 : ℕ)-4 = 522 by decide,
    pc16_0a_526, pc16_0b_526, pc16_0a_525, pc16_0b_525, pc16_0a_524, pc16_0b_524, pc16_0a_522, pc16_0b_522]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith16_0_1206 : Fr 16 1206 A0 = Q1 := by
  change Fr 16 1206 (packed 0x5547151) = Q1
  simp only [Fr, symr, plus_pc16_0, show (1206 : ℕ)-1 = 1205 by decide, show (1206 : ℕ)-2 = 1204 by decide, show (1206 : ℕ)-4 = 1202 by decide,
    pc16_0a_1206, pc16_0b_1206, pc16_0a_1205, pc16_0b_1205, pc16_0a_1204, pc16_0b_1204, pc16_0a_1202, pc16_0b_1202]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_1 : power 16 (packed 0x5547155) 1 = packed 0x5547155 :=
  p_odd (by decide) (by decide) (p_zero 16 (packed 0x5547155)) rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_2 : power 16 (packed 0x5547155) 2 = packed 0x330c2ca7 :=
  p_even (by decide) (by decide) pc16_1a_1 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_4 : power 16 (packed 0x5547155) 4 = packed 0x48141840 :=
  p_even (by decide) (by decide) pc16_1a_2 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_8 : power 16 (packed 0x5547155) 8 = packed 0xfe9586f6 :=
  p_even (by decide) (by decide) pc16_1a_4 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_16 : power 16 (packed 0x5547155) 16 = packed 0x893a95da :=
  p_even (by decide) (by decide) pc16_1a_8 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_32 : power 16 (packed 0x5547155) 32 = packed 0xb5248a8a :=
  p_even (by decide) (by decide) pc16_1a_16 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_65 : power 16 (packed 0x5547155) 65 = packed 0xc9403d3d :=
  p_odd (by decide) (by decide) pc16_1a_32 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_131 : power 16 (packed 0x5547155) 131 = packed 0x6e39f76a :=
  p_odd (by decide) (by decide) pc16_1a_65 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_263 : power 16 (packed 0x5547155) 263 = packed 0x1cb3eab8 :=
  p_odd (by decide) (by decide) pc16_1a_131 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_526 : power 16 (packed 0x5547155) 526 = packed 0x89bed512 :=
  p_even (by decide) (by decide) pc16_1a_263 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_262 : power 16 (packed 0x5547155) 262 = packed 0xa55f6def :=
  p_even (by decide) (by decide) pc16_1a_131 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_525 : power 16 (packed 0x5547155) 525 = packed 0xdcedd57a :=
  p_odd (by decide) (by decide) pc16_1a_262 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_524 : power 16 (packed 0x5547155) 524 = packed 0x1c7a0f8 :=
  p_even (by decide) (by decide) pc16_1a_262 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_130 : power 16 (packed 0x5547155) 130 = packed 0xe0716a57 :=
  p_even (by decide) (by decide) pc16_1a_65 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_261 : power 16 (packed 0x5547155) 261 = packed 0x739905d6 :=
  p_odd (by decide) (by decide) pc16_1a_130 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_522 : power 16 (packed 0x5547155) 522 = packed 0x80c93e0e :=
  p_even (by decide) (by decide) pc16_1a_261 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_9 : power 16 (packed 0x5547155) 9 = packed 0x4e92430f :=
  p_odd (by decide) (by decide) pc16_1a_4 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_18 : power 16 (packed 0x5547155) 18 = packed 0x7fb4c699 :=
  p_even (by decide) (by decide) pc16_1a_9 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_37 : power 16 (packed 0x5547155) 37 = packed 0x81474309 :=
  p_odd (by decide) (by decide) pc16_1a_18 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_75 : power 16 (packed 0x5547155) 75 = packed 0x5cc48c88 :=
  p_odd (by decide) (by decide) pc16_1a_37 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_150 : power 16 (packed 0x5547155) 150 = packed 0x63627979 :=
  p_even (by decide) (by decide) pc16_1a_75 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_301 : power 16 (packed 0x5547155) 301 = packed 0x2e79fbe6 :=
  p_odd (by decide) (by decide) pc16_1a_150 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_603 : power 16 (packed 0x5547155) 603 = packed 0x1c336238 :=
  p_odd (by decide) (by decide) pc16_1a_301 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_1206 : power 16 (packed 0x5547155) 1206 = packed 0x89bed512 :=
  p_even (by decide) (by decide) pc16_1a_603 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_602 : power 16 (packed 0x5547155) 602 = packed 0x2d5fe56f :=
  p_even (by decide) (by decide) pc16_1a_301 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_1205 : power 16 (packed 0x5547155) 1205 = packed 0xdcedd57a :=
  p_odd (by decide) (by decide) pc16_1a_602 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_1204 : power 16 (packed 0x5547155) 1204 = packed 0x1c7a0f8 :=
  p_even (by decide) (by decide) pc16_1a_602 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_300 : power 16 (packed 0x5547155) 300 = packed 0xe8f5e21f :=
  p_even (by decide) (by decide) pc16_1a_150 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_601 : power 16 (packed 0x5547155) 601 = packed 0x73910d56 :=
  p_odd (by decide) (by decide) pc16_1a_300 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1a_1202 : power 16 (packed 0x5547155) 1202 = packed 0x80c93e0e :=
  p_even (by decide) (by decide) pc16_1a_601 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_1 : power 16 (packed 0x5547156) 1 = packed 0x5547156 :=
  p_odd (by decide) (by decide) (p_zero 16 (packed 0x5547156)) rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_2 : power 16 (packed 0x5547156) 2 = packed 0x3da40e42 :=
  p_even (by decide) (by decide) pc16_1b_1 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_4 : power 16 (packed 0x5547156) 4 = packed 0x6e9c148f :=
  p_even (by decide) (by decide) pc16_1b_2 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_8 : power 16 (packed 0x5547156) 8 = packed 0x7eb9e2bb :=
  p_even (by decide) (by decide) pc16_1b_4 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_16 : power 16 (packed 0x5547156) 16 = packed 0xad5c99ff :=
  p_even (by decide) (by decide) pc16_1b_8 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_32 : power 16 (packed 0x5547156) 32 = packed 0x33006ceb :=
  p_even (by decide) (by decide) pc16_1b_16 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_65 : power 16 (packed 0x5547156) 65 = packed 0xc860544c :=
  p_odd (by decide) (by decide) pc16_1b_32 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_131 : power 16 (packed 0x5547156) 131 = packed 0x49bb18ff :=
  p_odd (by decide) (by decide) pc16_1b_65 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_263 : power 16 (packed 0x5547156) 263 = packed 0x163f2a77 :=
  p_odd (by decide) (by decide) pc16_1b_131 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_526 : power 16 (packed 0x5547156) 526 = packed 0xa990d97f :=
  p_even (by decide) (by decide) pc16_1b_263 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_262 : power 16 (packed 0x5547156) 262 = packed 0xa0022bd2 :=
  p_even (by decide) (by decide) pc16_1b_131 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_525 : power 16 (packed 0x5547156) 525 = packed 0xee082fec :=
  p_odd (by decide) (by decide) pc16_1b_262 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_524 : power 16 (packed 0x5547156) 524 = packed 0x88c16184 :=
  p_even (by decide) (by decide) pc16_1b_262 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_130 : power 16 (packed 0x5547156) 130 = packed 0x1408404 :=
  p_even (by decide) (by decide) pc16_1b_65 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_261 : power 16 (packed 0x5547156) 261 = packed 0x26e57954 :=
  p_odd (by decide) (by decide) pc16_1b_130 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_522 : power 16 (packed 0x5547156) 522 = packed 0xd28e2c37 :=
  p_even (by decide) (by decide) pc16_1b_261 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_9 : power 16 (packed 0x5547156) 9 = packed 0xb573124b :=
  p_odd (by decide) (by decide) pc16_1b_4 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_18 : power 16 (packed 0x5547156) 18 = packed 0x4faab7c1 :=
  p_even (by decide) (by decide) pc16_1b_9 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_37 : power 16 (packed 0x5547156) 37 = packed 0x6fb02260 :=
  p_odd (by decide) (by decide) pc16_1b_18 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_75 : power 16 (packed 0x5547156) 75 = packed 0x1533205a :=
  p_odd (by decide) (by decide) pc16_1b_37 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_150 : power 16 (packed 0x5547156) 150 = packed 0x86e4b0a2 :=
  p_even (by decide) (by decide) pc16_1b_75 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_301 : power 16 (packed 0x5547156) 301 = packed 0x8d3f5c7f :=
  p_odd (by decide) (by decide) pc16_1b_150 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_603 : power 16 (packed 0x5547156) 603 = packed 0x1e3f2277 :=
  p_odd (by decide) (by decide) pc16_1b_301 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_1206 : power 16 (packed 0x5547156) 1206 = packed 0xa990d97f :=
  p_even (by decide) (by decide) pc16_1b_603 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_602 : power 16 (packed 0x5547156) 602 = packed 0x20022b5a :=
  p_even (by decide) (by decide) pc16_1b_301 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_1205 : power 16 (packed 0x5547156) 1205 = packed 0xee082fec :=
  p_odd (by decide) (by decide) pc16_1b_602 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_1204 : power 16 (packed 0x5547156) 1204 = packed 0x88c16184 :=
  p_even (by decide) (by decide) pc16_1b_602 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_300 : power 16 (packed 0x5547156) 300 = packed 0x89c88444 :=
  p_even (by decide) (by decide) pc16_1b_150 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_601 : power 16 (packed 0x5547156) 601 = packed 0xae6d71d4 :=
  p_odd (by decide) (by decide) pc16_1b_300 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem pc16_1b_1202 : power 16 (packed 0x5547156) 1202 = packed 0xd28e2c37 :=
  p_even (by decide) (by decide) pc16_1b_601 rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem plus_pc16_1 : plus 16 (packed 0x5547155) (K 1) = packed 0x5547156 := rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith16_1_526 : Fr 16 526 A1 = Q1 := by
  change Fr 16 526 (packed 0x5547155) = Q1
  simp only [Fr, symr, plus_pc16_1, show (526 : ℕ)-1 = 525 by decide, show (526 : ℕ)-2 = 524 by decide, show (526 : ℕ)-4 = 522 by decide,
    pc16_1a_526, pc16_1b_526, pc16_1a_525, pc16_1b_525, pc16_1a_524, pc16_1b_524, pc16_1a_522, pc16_1b_522]
  rfl
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
private theorem arith16_1_1206 : Fr 16 1206 A1 = Q0 := by
  change Fr 16 1206 (packed 0x5547155) = Q0
  simp only [Fr, symr, plus_pc16_1, show (1206 : ℕ)-1 = 1205 by decide, show (1206 : ℕ)-2 = 1204 by decide, show (1206 : ℕ)-4 = 1202 by decide,
    pc16_1a_1206, pc16_1b_1206, pc16_1a_1205, pc16_1b_1205, pc16_1a_1204, pc16_1b_1204, pc16_1a_1202, pc16_1b_1202]
  rfl
end H3.SampleCompute
namespace H3.Sample8
open H3.Lift8Period H3.SampleCompute
variable {R : Type*} [CommRing R] [CharP R 8]
def fAt (x : R) : R := x^8+x^7+x^6+x^4+x^2+x+1
def a0 (x : R) : R := 1+5*x+x^2+7*x^3+4*x^4+5*x^5+5*x^6
def a1 (x : R) : R := 5+5*x+x^2+7*x^3+4*x^4+5*x^5+5*x^6
theorem eval0_53 (x : R) (hx : fAt x = 0) :
    F 53 (a0 x) = 0 := by
  have h := sound 8 53 (by decide) x hx (arith8_0_53)
  rw [ev_A0, ev_K, Nat.cast_zero] at h
  exact h
theorem eval1_121 (x : R) (hx : fAt x = 0) :
    F 121 (a1 x) = 0 := by
  have h := sound 8 121 (by decide) x hx (arith8_1_121)
  rw [ev_A1, ev_K, Nat.cast_zero] at h
  exact h
theorem eval0_189 (x : R) (hx : fAt x = 0) :
    F 189 (a0 x) = 0 := by
  have h := sound 8 189 (by decide) x hx (arith8_0_189)
  rw [ev_A0, ev_K, Nat.cast_zero] at h
  exact h
theorem eval1_257 (x : R) (hx : fAt x = 0) :
    F 257 (a1 x) = 0 := by
  have h := sound 8 257 (by decide) x hx (arith8_1_257)
  rw [ev_A1, ev_K, Nat.cast_zero] at h
  exact h
theorem eval0_325 (x : R) (hx : fAt x = 0) :
    F 325 (a0 x) = 0 := by
  have h := sound 8 325 (by decide) x hx (arith8_0_325)
  rw [ev_A0, ev_K, Nat.cast_zero] at h
  exact h
theorem eval1_393 (x : R) (hx : fAt x = 0) :
    F 393 (a1 x) = 0 := by
  have h := sound 8 393 (by decide) x hx (arith8_1_393)
  rw [ev_A1, ev_K, Nat.cast_zero] at h
  exact h
theorem eval0_461 (x : R) (hx : fAt x = 0) :
    F 461 (a0 x) = 0 := by
  have h := sound 8 461 (by decide) x hx (arith8_0_461)
  rw [ev_A0, ev_K, Nat.cast_zero] at h
  exact h
theorem eval1_529 (x : R) (hx : fAt x = 0) :
    F 529 (a1 x) = 0 := by
  have h := sound 8 529 (by decide) x hx (arith8_1_529)
  rw [ev_A1, ev_K, Nat.cast_zero] at h
  exact h
theorem eval0_597 (x : R) (hx : fAt x = 0) :
    F 597 (a0 x) = 0 := by
  have h := sound 8 597 (by decide) x hx (arith8_0_597)
  rw [ev_A0, ev_K, Nat.cast_zero] at h
  exact h
theorem eval1_665 (x : R) (hx : fAt x = 0) :
    F 665 (a1 x) = 0 := by
  have h := sound 8 665 (by decide) x hx (arith8_1_665)
  rw [ev_A1, ev_K, Nat.cast_zero] at h
  exact h
end H3.Sample8
namespace H3.Sample16
open H3.Lift8Period H3.SampleCompute
variable {R : Type*} [CommRing R] [CharP R 16]
def fAt (x : R) : R := x^8+x^7+x^6+x^4+x^2+x+1
def a0 (x : R) : R := 1+5*x+x^2+7*x^3+4*x^4+5*x^5+5*x^6
def a1 (x : R) : R := 5+5*x+x^2+7*x^3+4*x^4+5*x^5+5*x^6
def res0_526 (x : R) : R := 8*x+8*x^3+8*x^4+8*x^7
theorem eval0_526 (x : R) (hx : fAt x = 0) :
    F 526 (a0 x) = res0_526 x := by
  have h := sound 16 526 (by decide) x hx (arith16_0_526)
  rw [ev_A0, ev_Q0] at h
  exact h
def res0_1206 (x : R) : R := 8*x+8*x^2+8*x^6
theorem eval0_1206 (x : R) (hx : fAt x = 0) :
    F 1206 (a0 x) = res0_1206 x := by
  have h := sound 16 1206 (by decide) x hx (arith16_0_1206)
  rw [ev_A0, ev_Q1] at h
  exact h
def res1_526 (x : R) : R := 8*x+8*x^2+8*x^6
theorem eval1_526 (x : R) (hx : fAt x = 0) :
    F 526 (a1 x) = res1_526 x := by
  have h := sound 16 526 (by decide) x hx (arith16_1_526)
  rw [ev_A1, ev_Q1] at h
  exact h
def res1_1206 (x : R) : R := 8*x+8*x^3+8*x^4+8*x^7
theorem eval1_1206 (x : R) (hx : fAt x = 0) :
    F 1206 (a1 x) = res1_1206 x := by
  have h := sound 16 1206 (by decide) x hx (arith16_1_1206)
  rw [ev_A1, ev_Q0] at h
  exact h
end H3.Sample16
end

/- Proof module: H3Degree8Field. -/
section
namespace H3.Field8
variable {K : Type*} [Field K] [CharP K 2]
def fAt (x : K) : K := ((1 : K) + x + x^2 + x^4 + x^6 + x^7 + x^8)
def w1At (x : K) : K := ((1 : K) + x + x^2 + x^4 + x^6 + x^7)
def w2At (x : K) : K := (x + x^2 + x^5 + x^6)
def aAt (x : K) : K := ((1 : K) + x + x^2 + x^3 + x^5 + x^6)
set_option maxHeartbeats 2000000 in
omit [CharP K 2] in
private theorem dbl {x a b : K} (k : ℕ) (h : x^k = a) (h2 : a*a=b) :
    x^(k+k) = b := by rw [pow_add, h, h2]
set_option maxHeartbeats 2000000 in
omit [CharP K 2] in
private theorem dblOne {x a b c : K} (k : ℕ) (h : x^k=a) (h2 : a*a=b) (h3 : b*x=c) :
    x^((k+k)+1) = c := by rw [pow_succ, pow_add, h, h2, h3]
set_option maxHeartbeats 2000000 in
private theorem m_2_2 (x : K) (_hf : fAt x = 0) :
    x * x = x^2 := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_4_4 (x : K) (_hf : fAt x = 0) :
    x^2 * x^2 = x^4 := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_10_10 (x : K) (hf : fAt x = 0) :
    x^4 * x^4 = ((1 : K) + x + x^2 + x^4 + x^6 + x^7) := by
  calc
    _ = ((1 : K) + x + x^2 + x^4 + x^6 + x^7) + (1 : K) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_d7_d7 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^4 + x^6 + x^7) * ((1 : K) + x + x^2 + x^4 + x^6 + x^7) = ((1 : K) + x + x^3 + x^5 + x^6 + x^7) := by
  calc
    _ = ((1 : K) + x + x^3 + x^5 + x^6 + x^7) + (x + x^4 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_eb_2 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^3 + x^5 + x^6 + x^7) * x = (1 : K) := by
  calc
    _ = (1 : K) + (1 : K) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
theorem t_pow17 (x : K) (hf : fAt x = 0) :
    x^17 = (1 : K) := by
  have h1 : x^1 = x := pow_one _
  have h2 : x^2 = x^2 := dbl 1 h1 (m_2_2 x hf)
  have h4 : x^4 = x^4 := dbl 2 h2 (m_4_4 x hf)
  have h8 : x^8 = ((1 : K) + x + x^2 + x^4 + x^6 + x^7) := dbl 4 h4 (m_10_10 x hf)
  have h17 : x^17 = (1 : K) := dblOne 8 h8 (m_d7_d7 x hf) (m_eb_2 x hf)
  exact h17
set_option maxHeartbeats 2000000 in
private theorem m_3_3 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x) * ((1 : K) + x) = ((1 : K) + x^2) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_5_5 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x^2) * ((1 : K) + x^2) = ((1 : K) + x^4) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_11_3 (x : K) (_hf : fAt x = 0) :
    ((1 : K) + x^4) * ((1 : K) + x) = ((1 : K) + x + x^4 + x^5) := by
  clear _hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem m_33_33 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^4 + x^5) * ((1 : K) + x + x^4 + x^5) = x^5 := by
  calc
    _ = x^5 + ((1 : K) + x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_20_20 (x : K) (hf : fAt x = 0) :
    x^5 * x^5 = (x + x^4 + x^5 + x^6 + x^7) := by
  calc
    _ = (x + x^4 + x^5 + x^6 + x^7) + (x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_f2_3 (x : K) (hf : fAt x = 0) :
    (x + x^4 + x^5 + x^6 + x^7) * ((1 : K) + x) = ((1 : K) + x^6 + x^7) := by
  calc
    _ = ((1 : K) + x^6 + x^7) + (1 : K) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_c1_c1 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^6 + x^7) * ((1 : K) + x^6 + x^7) = (x^3 + x^5) := by
  calc
    _ = (x^3 + x^5) + ((1 : K) + x + x^4 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_28_28 (x : K) (hf : fAt x = 0) :
    (x^3 + x^5) * (x^3 + x^5) = (x + x^4 + x^5 + x^7) := by
  calc
    _ = (x + x^4 + x^5 + x^7) + (x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_b2_3 (x : K) (hf : fAt x = 0) :
    (x + x^4 + x^5 + x^7) * ((1 : K) + x) = (1 : K) := by
  calc
    _ = (1 : K) + (1 : K) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
theorem s_pow85 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)^85 = (1 : K) := by
  have h1 : ((1 : K) + x)^1 = ((1 : K) + x) := pow_one _
  have h2 : ((1 : K) + x)^2 = ((1 : K) + x^2) := dbl 1 h1 (m_3_3 x hf)
  have h5 : ((1 : K) + x)^5 = ((1 : K) + x + x^4 + x^5) := dblOne 2 h2 (m_5_5 x hf) (m_11_3 x hf)
  have h10 : ((1 : K) + x)^10 = x^5 := dbl 5 h5 (m_33_33 x hf)
  have h21 : ((1 : K) + x)^21 = ((1 : K) + x^6 + x^7) := dblOne 10 h10 (m_20_20 x hf) (m_f2_3 x hf)
  have h42 : ((1 : K) + x)^42 = (x^3 + x^5) := dbl 21 h21 (m_c1_c1 x hf)
  have h85 : ((1 : K) + x)^85 = (1 : K) := dblOne 42 h42 (m_28_28 x hf) (m_b2_3 x hf)
  exact h85
set_option maxHeartbeats 2000000 in
private theorem s_pow5 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)^5 = ((1 : K) + x + x^4 + x^5) := by
  have h1 : ((1 : K) + x)^1 = ((1 : K) + x) := pow_one _
  have h2 : ((1 : K) + x)^2 = ((1 : K) + x^2) := dbl 1 h1 (m_3_3 x hf)
  have h5 : ((1 : K) + x)^5 = ((1 : K) + x + x^4 + x^5) := dblOne 2 h2 (m_5_5 x hf) (m_11_3 x hf)
  exact h5
set_option maxHeartbeats 2000000 in
private theorem m_11_11 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^4) * ((1 : K) + x^4) = (x + x^2 + x^4 + x^6 + x^7) := by
  calc
    _ = (x + x^2 + x^4 + x^6 + x^7) + (1 : K) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_d6_d6 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^4 + x^6 + x^7) * (x + x^2 + x^4 + x^6 + x^7) = (x + x^3 + x^5 + x^6 + x^7) := by
  calc
    _ = (x + x^3 + x^5 + x^6 + x^7) + (x + x^4 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_ea_3 (x : K) (hf : fAt x = 0) :
    (x + x^3 + x^5 + x^6 + x^7) * ((1 : K) + x) = ((1 : K) + x^3 + x^5 + x^6 + x^7) := by
  calc
    _ = ((1 : K) + x^3 + x^5 + x^6 + x^7) + (1 : K) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem s_pow17 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)^17 = ((1 : K) + x^3 + x^5 + x^6 + x^7) := by
  have h1 : ((1 : K) + x)^1 = ((1 : K) + x) := pow_one _
  have h2 : ((1 : K) + x)^2 = ((1 : K) + x^2) := dbl 1 h1 (m_3_3 x hf)
  have h4 : ((1 : K) + x)^4 = ((1 : K) + x^4) := dbl 2 h2 (m_5_5 x hf)
  have h8 : ((1 : K) + x)^8 = (x + x^2 + x^4 + x^6 + x^7) := dbl 4 h4 (m_11_11 x hf)
  have h17 : ((1 : K) + x)^17 = ((1 : K) + x^3 + x^5 + x^6 + x^7) := dblOne 8 h8 (m_d6_d6 x hf) (m_ea_3 x hf)
  exact h17
set_option maxHeartbeats 2000000 in
private theorem s_pow8 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x)^8 = (x + x^2 + x^4 + x^6 + x^7) := by
  have h1 : ((1 : K) + x)^1 = ((1 : K) + x) := pow_one _
  have h2 : ((1 : K) + x)^2 = ((1 : K) + x^2) := dbl 1 h1 (m_3_3 x hf)
  have h4 : ((1 : K) + x)^4 = ((1 : K) + x^4) := dbl 2 h2 (m_5_5 x hf)
  have h8 : ((1 : K) + x)^8 = (x + x^2 + x^4 + x^6 + x^7) := dbl 4 h4 (m_11_11 x hf)
  exact h8
set_option maxHeartbeats 2000000 in
private theorem m_67_67 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^5 + x^6) * ((1 : K) + x + x^2 + x^5 + x^6) = ((1 : K) + x^7) := by
  calc
    _ = ((1 : K) + x^7) + (x^2 + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_81_81 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^7) * ((1 : K) + x^7) = (x + x^2 + x^3 + x^6) := by
  calc
    _ = (x + x^2 + x^3 + x^6) + ((1 : K) + x^3 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_4e_67 (x : K) (hf : fAt x = 0) :
    (x + x^2 + x^3 + x^6) * ((1 : K) + x + x^2 + x^5 + x^6) = ((1 : K) + x^4 + x^6) := by
  calc
    _ = ((1 : K) + x^4 + x^6) + ((1 : K) + x^2 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_51_51 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x^4 + x^6) * ((1 : K) + x^4 + x^6) = (x^4 + x^5 + x^7) := by
  calc
    _ = (x^4 + x^5 + x^7) + ((1 : K) + x + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_b0_b0 (x : K) (hf : fAt x = 0) :
    (x^4 + x^5 + x^7) * (x^4 + x^5 + x^7) = (x + x^3 + x^5 + x^6) := by
  calc
    _ = (x + x^3 + x^5 + x^6) + (x + x^2 + x^3 + x^5 + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_6a_67 (x : K) (hf : fAt x = 0) :
    (x + x^3 + x^5 + x^6) * ((1 : K) + x + x^2 + x^5 + x^6) = ((1 : K) + x + x^3 + x^4 + x^5) := by
  calc
    _ = ((1 : K) + x + x^3 + x^4 + x^5) + ((1 : K) + x + x^2 + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_3b_3b (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^3 + x^4 + x^5) * ((1 : K) + x + x^3 + x^4 + x^5) = (x^5 + x^6) := by
  calc
    _ = (x^5 + x^6) + ((1 : K) + x + x^2) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_60_60 (x : K) (hf : fAt x = 0) :
    (x^5 + x^6) * (x^5 + x^6) = (x^2 + x^4 + x^7) := by
  calc
    _ = (x^2 + x^4 + x^7) + (x^2 + x^3 + x^4) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem m_94_67 (x : K) (hf : fAt x = 0) :
    (x^2 + x^4 + x^7) * ((1 : K) + x + x^2 + x^5 + x^6) = (x^2 + x^4 + x^5) := by
  calc
    _ = (x^2 + x^4 + x^5) + (x^3 + x^5) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem bad_pow85 (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^5 + x^6)^85 = (x^2 + x^4 + x^5) := by
  have h1 : ((1 : K) + x + x^2 + x^5 + x^6)^1 = ((1 : K) + x + x^2 + x^5 + x^6) := pow_one _
  have h2 : ((1 : K) + x + x^2 + x^5 + x^6)^2 = ((1 : K) + x^7) := dbl 1 h1 (m_67_67 x hf)
  have h5 : ((1 : K) + x + x^2 + x^5 + x^6)^5 = ((1 : K) + x^4 + x^6) := dblOne 2 h2 (m_81_81 x hf) (m_4e_67 x hf)
  have h10 : ((1 : K) + x + x^2 + x^5 + x^6)^10 = (x^4 + x^5 + x^7) := dbl 5 h5 (m_51_51 x hf)
  have h21 : ((1 : K) + x + x^2 + x^5 + x^6)^21 = ((1 : K) + x + x^3 + x^4 + x^5) := dblOne 10 h10 (m_b0_b0 x hf) (m_6a_67 x hf)
  have h42 : ((1 : K) + x + x^2 + x^5 + x^6)^42 = (x^5 + x^6) := dbl 21 h21 (m_3b_3b x hf)
  have h85 : ((1 : K) + x + x^2 + x^5 + x^6)^85 = (x^2 + x^4 + x^5) := dblOne 42 h42 (m_60_60 x hf) (m_94_67 x hf)
  exact h85
set_option maxHeartbeats 2000000 in
private theorem r5_ne (x : K) (hf : fAt x = 0) : ((1 : K) + x + x^4 + x^5) ≠ 1 := by
  intro he
  have h : ((1 : K) + x) * fAt x + (x^2 + x^3 + x^4) * (((1 : K) + x + x^4 + x^5) + 1) = 1 := by
    unfold fAt
    clear hf he
    grind only
  have htwo : (1 : K) + 1 = 0 := by grind only
  rw [hf, he, htwo, mul_zero, mul_zero, add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 2000000 in
private theorem r17_ne (x : K) (hf : fAt x = 0) : ((1 : K) + x^3 + x^5 + x^6 + x^7) ≠ 1 := by
  intro he
  have h : ((1 : K) + x + x^5) * fAt x + ((1 : K) + x + x^2 + x^6) * (((1 : K) + x^3 + x^5 + x^6 + x^7) + 1) = 1 := by
    unfold fAt
    clear hf he
    grind only
  have htwo : (1 : K) + 1 = 0 := by grind only
  rw [hf, he, htwo, mul_zero, mul_zero, add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 2000000 in
private theorem bad_ne (x : K) (hf : fAt x = 0) : (x^2 + x^4 + x^5) ≠ 1 := by
  intro he
  have h : ((1 : K) + x + x^2) * fAt x + (x^2 + x^4 + x^5) * ((x^2 + x^4 + x^5) + 1) = 1 := by
    unfold fAt
    clear hf he
    grind only
  have htwo : (1 : K) + 1 = 0 := by grind only
  rw [hf, he, htwo, mul_zero, mul_zero, add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 2000000 in
private theorem t_ne_one (x : K) (hf : fAt x = 0) : x ≠ 1 := by
  intro he
  have h : (1 : K) * fAt x + (x + x^4 + x^5 + x^7) * (x + 1) = 1 := by
    unfold fAt
    clear hf he
    grind only
  have htwo : (1 : K) + 1 = 0 := by grind only
  rw [hf, he, htwo, mul_zero, mul_zero, add_zero] at h
  exact zero_ne_one h
set_option maxHeartbeats 2000000 in
private theorem splitLinear (x : K) (hf : fAt x = 0) :
    ((1 : K) + x) * (((1 : K) + x + x^2 + x^4 + x^6 + x^7) + (x + x^2 + x^5 + x^6)) = x^2 := by
  calc
    _ = x^2 + (1 : K) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem splitConst (x : K) (hf : fAt x = 0) :
    ((1 : K) + x) * ((1 : K) + x + x^2 + x^4 + x^6 + x^7) * (x + x^2 + x^5 + x^6) = (x^3 * (1+x)) := by
  calc
    _ = (x^3 * (1+x)) + (x + x^6) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem a_mul_den (x : K) (hf : fAt x = 0) :
    ((1 : K) + x + x^2 + x^3 + x^5 + x^6) * (1+x^2) = x^2 := by
  calc
    _ = x^2 + (1 : K) * fAt x := by unfold fAt; clear hf; grind only
    _ = _ := by rw [hf, mul_zero, add_zero]
set_option maxHeartbeats 2000000 in
private theorem badPower (x : K) (hf : fAt x = 0) :
    (1 + w2At x)^85 ≠ 1 := by
  have hb : 1 + w2At x = ((1 : K) + x + x^2 + x^5 + x^6) := by unfold w2At; clear hf; grind only
  rw [hb, bad_pow85 x hf]
  exact bad_ne x hf
set_option maxHeartbeats 2000000 in
private theorem goodPower (x : K) (hf : fAt x = 0) :
    1 + w1At x = (1+x)^8 := by
  rw [s_pow8 x hf]
  unfold w1At
  clear hf
  grind only
set_option maxHeartbeats 2000000 in
private theorem div85_small : ∀ i : Fin 86, (i : ℕ) ∣ 85 →
    (i : ℕ) = 1 ∨ (i : ℕ) = 5 ∨ (i : ℕ) = 17 ∨ (i : ℕ) = 85 := by decide
set_option maxHeartbeats 2000000 in
private theorem div17_small : ∀ i : Fin 18, (i : ℕ) ∣ 17 →
    (i : ℕ) = 1 ∨ (i : ℕ) = 17 := by decide
set_option maxHeartbeats 2000000 in
theorem t_order (x : K) (hf : fAt x = 0) : orderOf x = 17 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0 < 17) (t_pow17 x hf)
  intro p hp hd
  have hb : p < 18 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 17) hd)
  rcases div17_small ⟨p, hb⟩ hd with hp1 | hp17
  · exact False.elim (hp.ne_one hp1)
  · change p = 17 at hp17
    subst p
    simpa using t_ne_one x hf
set_option maxHeartbeats 2000000 in
theorem s_order (x : K) (hf : fAt x = 0) : orderOf (1+x) = 85 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0 < 85) (s_pow85 x hf)
  intro p hp hd
  have hb : p < 86 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 85) hd)
  rcases div85_small ⟨p, hb⟩ hd with hp1 | hp5 | hp17 | hp85
  · exact False.elim (hp.ne_one hp1)
  · change p = 5 at hp5
    subst p
    change (1+x)^17 ≠ 1
    rw [s_pow17 x hf]
    exact r17_ne x hf
  · change p = 17 at hp17
    subst p
    change (1+x)^5 ≠ 1
    rw [s_pow5 x hf]
    exact r5_ne x hf
  · change p = 85 at hp85
    subst p
    exact False.elim ((by decide : ¬ Nat.Prime 85) hp)
set_option maxHeartbeats 2000000 in
private theorem denom_ne (x : K) (hf : fAt x = 0) : 1+x^2 ≠ 0 := by
  intro h
  have hs : (1+x)^2 = 1+x^2 := by clear hf h; grind only
  rw [h] at hs
  have h0 : (1+x) = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hs
  have hx : x = 1 := by clear hs h hf; grind only
  exact t_ne_one x hf hx
set_option maxHeartbeats 2000000 in
theorem a_formula (x : K) (hf : fAt x = 0) : x^2 / (1+x^2) = aAt x := by
  apply (div_eq_iff (denom_ne x hf)).2
  exact (a_mul_den x hf).symm
set_option maxHeartbeats 2000000 in
theorem class_d85 (x w : K) (hf : fAt x = 0)
    (hr : (1+x)*w^2 + x^2*w + x^3*(1+x) = 0) (d : ℕ)
    (he : 1+w = (1+x)^d) : d % 85 = 8 := by
  have hb : (1+x)^85 = 1 := s_pow85 x hf
  have hs : 1+x ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 85 ≠ 0)] at hb
    exact zero_ne_one hb
  have hp : (1+w)^85 = 1 := calc
    _ = ((1+x)^d)^85 := by rw [he]
    _ = ((1+x)^85)^d := by rw [← pow_mul, ← pow_mul, Nat.mul_comm d 85]
    _ = 1 := by rw [hb, one_pow]
  have hl : (1+x)*(w1At x + w2At x) = x^2 := splitLinear x hf
  have hc : (1+x)*w1At x*w2At x = x^3*(1+x) := splitConst x hf
  have hpz : ((1+x)*(w-w1At x))*(w-w2At x) = 0 := calc
    _ = (1+x)*w^2 - ((1+x)*(w1At x+w2At x))*w + (1+x)*w1At x*w2At x := by ring
    _ = 0 := by rw [hl, hc]; clear he hb hs hp hf hl hc; grind only
  have hw : w = w1At x := by
    rcases mul_eq_zero.mp hpz with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact False.elim (hs h)
      · exact sub_eq_zero.mp h
    · exact False.elim (badPower x hf ((sub_eq_zero.mp h) ▸ hp))
  have he' : (1+x)^d = (1+x)^8 := he.symm.trans (hw ▸ goodPower x hf)
  have hfin : IsOfFinOrder (1+x) := isOfFinOrder_iff_pow_eq_one.2 ⟨85, by decide, hb⟩
  have hm := hfin.pow_inj_mod.mp he'
  rw [s_order x hf] at hm
  exact hm
set_option maxHeartbeats 2000000 in
theorem class_d340 (x w : K) (hf : fAt x = 0)
    (hr : (1+x)*w^2 + x^2*w + x^3*(1+x) = 0) (d : ℕ)
    (he : 1+w = (1+x)^d) (hn : (2*d) % 8 = 6) : d % 340 = 263 := by
  have hd := class_d85 x w hf hr d he
  omega
set_option maxHeartbeats 2000000 in
theorem class_M68 (x : K) (hf : fAt x = 0) (M : ℕ) (hM : 2 ≤ M)
    (hu : (x^2)^(M-2) = 1) (hm : M % 4 = 1) : M % 68 = 53 := by
  rw [← pow_mul] at hu
  have hd := orderOf_dvd_of_pow_eq_one hu
  rw [t_order x hf, Nat.dvd_iff_mod_eq_zero] at hd
  omega
end H3.Field8
end

/- Proof module: H3Degree8Unique. -/
section
namespace H3.Lift8Period
variable {R K : Type*} [CommRing R] [Field K] [CharP K 2]
private def dividedPow (a b : R) : ℕ → R
  | 0 => 0
  | n+1 => b*dividedPow a b n + a^n
private theorem dividedPow_identity (a b : R) (n : ℕ) :
    (b-a)*dividedPow a b n = b^n-a^n := by
  induction n with
  | zero => simp [dividedPow]
  | succ n ih =>
      rw [dividedPow, pow_succ, pow_succ]
      calc
        _ = b*((b-a)*dividedPow a b n)+(b-a)*a^n := by ring
        _ = _ := by rw [ih]; ring
omit [CharP K 2] in
private theorem map_dividedPow (φ : R →+* K) (a b : R) (h : φ b = φ a) (n : ℕ) :
    φ (dividedPow a b n) = (↑n : K)*(φ a)^(n-1) := by
  induction n with
  | zero => simp [dividedPow]
  | succ n ih =>
      rw [dividedPow, map_add, map_mul, ih, h, map_pow]
      cases n with
      | zero => simp
      | succ k =>
          simp only [Nat.succ_sub_one, Nat.cast_succ]
          rw [pow_succ (φ a) k]
          ring
private def ds (n : ℕ) (a b : R) : R :=
    dividedPow a b n + dividedPow (a+1) (b+1) n
private theorem ds_identity (n : ℕ) (a b : R) : (b-a)*ds n a b = sym n b - sym n a := by
  have he : b-a = (b+1)-(a+1) := by ring
  unfold ds sym
  rw [mul_add, dividedPow_identity a b, he, dividedPow_identity (a+1) (b+1)]
  ring
private def fSecant (n : ℕ) (a b : R) : R :=
    ds n a b - (↑(n%16) : R) * ds (n-1) a b +
    (↑((11*n*(n-1))%16) : R) * ds (n-2) a b +
    (↑(8*(n%8/4)) : R) * ds (n-4) a b
private theorem secant_id (n : ℕ) (a b : R) : (b-a)*fSecant n a b = F n b - F n a := by
  unfold fSecant F
  calc
    _ = (b-a)*ds n a b - (↑(n%16) : R)*((b-a)*ds (n-1) a b) +
          (↑((11*n*(n-1))%16) : R)*((b-a)*ds (n-2) a b) +
          (↑(8*(n%8/4)) : R)*((b-a)*ds (n-4) a b) := by ring
    _ = _ := by simp only [ds_identity]; ring
omit [CharP K 2] in
private theorem map_ds (φ : R →+* K) (a b : R) (h : φ b = φ a) (n : ℕ) :
    φ (ds n a b) =
      (↑n : K)*((φ a)^(n-1)+(φ a+1)^(n-1)) := by
  have h' : φ (b+1) = φ (a+1) := by simp [h]
  simp only [ds, map_add, map_dividedPow φ a b h, map_dividedPow φ (a+1) (b+1) h', map_one,
    mul_add]
private theorem castParity (n : ℕ) : (↑n : K) = ↑(n%2) := by
  rw [CharP.cast_eq_iff_mod_eq K 2, Nat.mod_mod]
private theorem castMod16 (n : ℕ) : (↑(n%16) : K) = ↑n := by
  rw [CharP.cast_eq_iff_mod_eq K 2]
  exact Nat.mod_mod_of_dvd n (by decide : 2 ∣ 16)
private theorem map_fSecant_odd (φ : R →+* K) (a b : R) (h : φ b = φ a) (n : ℕ)
    (hn : n%2=1) :
    φ (fSecant n a b) = (φ a)^(n-1)+(φ a+1)^(n-1) := by
  have h1 : (↑n : K) = 1 := by rw [castParity n, hn, Nat.cast_one]
  have h0 : (↑(n-1) : K) = 0 := by
    rw [castParity (n-1), show (n-1)%2=0 by omega]
    exact Nat.cast_zero
  have h8 : (↑(8 : ℕ) : K) = 0 := by
    rw [← Nat.cast_zero (R := K), CharP.cast_eq_iff_mod_eq K 2]
  simp only [fSecant, map_add, map_sub, map_mul, map_natCast, map_ds φ a b h,
    castMod16, Nat.cast_mul, h1, h0, h8, mul_zero, zero_mul, one_mul, sub_zero, add_zero]
theorem odd_lift_unique [CharP R 8] (φ : R →+* K) (onto : Function.Surjective φ)
    (ideal2 : ∀ x : R, φ x=0 → ∃ y : R, x=2*y)
    (a b : R) (h : φ b = φ a) (n : ℕ) (hn : n%2 = 1)
    (hs : (φ a)^(n-1)+(φ a+1)^(n-1) ≠ 0)
    (hF : F n b = F n a) : b=a := by
  have he : φ (fSecant n a b) ≠ 0 := by rwa [map_fSecant_odd φ a b h n hn]
  obtain ⟨y, hy⟩ := onto (φ (fSecant n a b))⁻¹
  have hz : φ (fSecant n a b*y-1)=0 := by
    rw [map_sub, map_mul, map_one, hy, mul_inv_cancel₀ he, sub_self]
  obtain ⟨z, hz'⟩ := ideal2 _ hz
  have hz'' : fSecant n a b*y = 1+2*z := by
    calc
      _ = 1 + (fSecant n a b*y-1) := by ring
      _ = _ := by rw [hz']
  have hpow : (fSecant n a b*y)^8=1 := by
    rw [hz'']
    clear * - z
    grind only
  have hm : (b-a)*fSecant n a b = 0 := by rw [secant_id, hF, sub_self]
  apply sub_eq_zero.mp
  calc
    b-a = (b-a)*((fSecant n a b*y)^8) := by rw [hpow, mul_one]
    _ = ((b-a)*fSecant n a b)*y*((fSecant n a b*y)^7) := by
      rw [show (8 : ℕ)=7+1 by decide, pow_succ]
      ring
    _ = 0 := by rw [hm, zero_mul, zero_mul]
theorem derivative_nonzero (a : K) (n : ℕ) (hn : 2 ≤ n)
    (ha : a ≠ 0) (hs : a^(n-2) = (a+1)^(n-2)) :
    a^(n-1)+(a+1)^(n-1) ≠ 0 := by
  have e : n-1=(n-2)+1 := by omega
  rw [e, pow_succ, pow_succ, ← hs]
  have h₀ : a^(n-2)*a + a^(n-2)*(a+1) = a^(n-2) := by
    clear hs ha e hn
    grind only
  rw [h₀]
  exact pow_ne_zero _ ha
end H3.Lift8Period
end

/- Proof module: H3Degree8ResidueBridge. -/
section
namespace H3.Field8
variable {K : Type*} [Field K] [CharP K 2]
theorem a_pow85 (t : K) (ht : fAt t = 0) :
    aAt t ^ 85 = 1 ∧ (aAt t + 1)^85 = 1 := by
  have hc : (1+t)^2 = 1+t^2 := by clear ht; grind only
  have hten : t^85 = 1 := by
    rw [show (85 : ℕ) = 17*5 by decide, pow_mul, t_pow17 t ht, one_pow]
  have hden : (1+t^2)^85 = 1 := by
    rw [← hc, ← pow_mul, Nat.mul_comm, pow_mul, s_pow85 t ht, one_pow]
  have hne : (1+t^2) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 85 ≠ 0)] at hden
    exact zero_ne_one hden
  have hb : t^2 / (1+t^2) + 1 = 1 / (1+t^2) := by
    apply (eq_div_iff hne).2
    rw [add_mul, one_mul, div_mul_cancel₀ _ hne]
    clear hden hc hten hne ht
    grind only
  constructor
  · rw [← a_formula t ht, div_pow, ← pow_mul, Nat.mul_comm, pow_mul, hten, hden,
      one_pow]; simp
  · rw [← a_formula t ht, hb, div_pow, hden, one_pow]; simp
theorem powers_lift {R : Type*} [CommRing R] (φ : R →+* K)
    (ideal2 : ∀ x : R, φ x=0 → ∃ y : R, x=2*y)
    (x : R) (t : K) (ht : fAt t = 0) (he : φ x = aAt t) :
    (∃ z : R, x^85 = 1+2*z) ∧ (∃ v : R, (x+1)^85 = 1+2*v) := by
  have h := a_pow85 t ht
  have ha : φ (x^85-1) = 0 := by
    rw [map_sub, map_pow, he, h.1, map_one, sub_self]
  have hb : φ ((x+1)^85-1) = 0 := by
    rw [map_sub, map_pow, map_add, he, map_one, h.2, sub_self]
  obtain ⟨z,hz⟩ := ideal2 _ ha
  obtain ⟨v,hv⟩ := ideal2 _ hb
  constructor
  · exact ⟨z, by rw [← hz]; ring⟩
  · exact ⟨v, by rw [← hv]; ring⟩
end H3.Field8
end

/- Proof module: H3Degree8Newton. -/
section
namespace H3.Field8
variable {R K : Type*} [CommRing R] [Field K] [CharP K 2]
def monicLift (x : R) : R := x^8+x^7+x^6+x^4+x^2+x+1
omit [CharP K 2] in
theorem map_monicLift (φ : R →+* K) (x : R) :
    φ (monicLift x) = monicLift (φ x) := by simp [monicLift]
theorem lift_mod2_agrees (t : K) : monicLift t = fAt t := by
  unfold monicLift fAt
  grind only
private def delta (a b : R) : ℕ → R
  | 0 => 0
  | n+1 => b*delta a b n+a^n
private theorem delta_id (a b : R) (n : ℕ) :
    (b-a)*delta a b n = b^n-a^n := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
      rw [delta, pow_succ, pow_succ]
      calc
        _ = b*((b-a)*delta a b n)+(b-a)*a^n := by ring
        _ = _ := by rw [ih]; ring
omit [CharP K 2] in
private theorem delta_map (φ : R →+* K) (a b : R) (h : φ b = φ a) (n : ℕ) :
    φ (delta a b n) = (↑n : K)*(φ a)^(n-1) := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
      rw [delta, map_add, map_mul, ih, h, map_pow]
      cases n with
      | zero => simp
      | succ k =>
          simp only [Nat.succ_sub_one, Nat.cast_succ]
          rw [pow_succ (φ a) k]
          ring
private def slope (a b : R) : R :=
    delta a b 8+delta a b 7+delta a b 6+delta a b 4+delta a b 2+1
private theorem slope_id (a b : R) : (b-a)*slope a b = monicLift b-monicLift a := by
  simp only [slope, monicLift, mul_add, delta_id, mul_one]
  ring
private theorem slope_mod2 (φ : R →+* K) (a b : R) (he : φ b = φ a) :
    φ (slope a b) = (φ a)^6+1 := by
  simp only [slope, map_add, map_one, delta_map φ a b he]
  grind only
private theorem deriv_unit (t : K) (ht : fAt t = 0) : t^6+1 ≠ 0 := by
  have he : t^2*fAt t + (1+t^2+t^3+t^4)*(t^6+1) = 1 := by
    unfold fAt
    clear ht
    grind only
  intro h
  rw [ht,h,mul_zero,mul_zero,add_zero] at he
  exact zero_ne_one he
private theorem lift_step (φ : R →+* K)
    (ideal2 : ∀ v : R, φ v=0 → ∃ u : R, v=2*u)
    (t : K) (v : R) (hv : φ v * (t^6+1) = 1)
    (a : R) (ha : φ a=t) (k : ℕ) (y : R) (hy : monicLift a = 2^k*y)
    (hz : φ (monicLift a) = 0) :
    ∃ b y' : R, φ b=t ∧ monicLift b = 2^(k+1)*y' := by
  let b : R := a-v*monicLift a
  have hb : φ b=t := by simp [b, ha, hz]
  have hm : φ (1-v*slope a b) = 0 := by
    rw [map_sub, map_one, map_mul, slope_mod2 φ a b (hb.trans ha.symm), ha, hv, sub_self]
  obtain ⟨u, hu⟩ := ideal2 _ hm
  refine ⟨b, y*u, hb, ?_⟩
  have hf := slope_id a b
  calc
    monicLift b = monicLift a + (b-a)*slope a b := by rw [hf]; ring
    _ = monicLift a*(1-v*slope a b) := by dsimp [b]; ring
    _ = 2^(k+1)*(y*u) := by rw [hy, hu, pow_succ]; ring
theorem exists_root_lift16 [CharP R 16] (φ : R →+* K)
    (onto : Function.Surjective φ)
    (ideal2 : ∀ x : R, φ x=0 → ∃ y : R, x=2*y)
    (t : K) (ht : fAt t = 0) :
    ∃ x : R, φ x = t ∧ monicLift x = 0 := by
  obtain ⟨v,hv'⟩ := onto (t^6+1)⁻¹
  have hv : φ v*(t^6+1)=1 := by rw [hv',inv_mul_cancel₀ (deriv_unit t ht)]
  obtain ⟨a,ha⟩ := onto t
  have hz (x : R) (hx : φ x=t) : φ (monicLift x)=0 := by
    rw [map_monicLift, hx, lift_mod2_agrees, ht]
  obtain ⟨y,hy⟩ := ideal2 _ (hz a ha)
  have hy' : monicLift a = 2^1*y := by simpa using hy
  obtain ⟨b,yb,hb,hb'⟩ := lift_step φ ideal2 t v hv a ha 1 y hy' (hz a ha)
  obtain ⟨c,yc,hc,hc'⟩ := lift_step φ ideal2 t v hv b hb 2 yb hb' (hz b hb)
  obtain ⟨d,yd,hd,hd'⟩ := lift_step φ ideal2 t v hv c hc 3 yc hc' (hz c hc)
  refine ⟨d,hd,?_⟩
  rw [hd']
  have hh : (2 : R)^(3+1)=0 := by grind only
  rw [hh,zero_mul]
end H3.Field8
end

/- Proof module: H3Degree8Model. -/
section
namespace H3.Field8
open H3.Lift8Period
variable {R S K : Type*} [CommRing R] [CharP R 16] [CommRing S] [CharP S 8] [Field K] [CharP K 2]
omit [CharP R 16] [CharP S 8] in
private theorem F_map (θ : R →+* S) (n : ℕ) (a : R) :
    θ (F n a) = F n (θ a) := by
  simp only [F, sym, map_add, map_sub, map_mul, map_pow, map_one, map_natCast]
private theorem qA_ne (t : K) (h : fAt t = 0) : t + t^3 + t^4 + t^7 ≠ 0 := by
  have iden : (1+t+t^2+t^3+t^4+t^5+t^6)*fAt t +
      (t+t^2+t^3+t^5+t^7)*(t+t^3+t^4+t^7)=1 := by
    unfold fAt
    clear h
    grind only
  intro hz
  rw [h,hz,mul_zero,mul_zero,add_zero] at iden
  exact zero_ne_one iden
private theorem qB_ne (t : K) (h : fAt t = 0) : t+t^2+t^6 ≠ 0 := by
  have iden : (1+t^3+t^5)*fAt t +
      (1+t^2+t^3+t^4+t^6+t^7)*(t+t^2+t^6)=1 := by
    unfold fAt
    clear h
    grind only
  intro hz
  rw [h,hz,mul_zero,mul_zero,add_zero] at iden
  exact zero_ne_one iden
omit [CharP K 2] in
private theorem eight_mul_ne (ψ : R →+* K) (onto : Function.Surjective ψ)
    (ideal2 : ∀ a : R, ψ a=0 → ∃ b : R, a=2*b) (q : R) (hq : ψ q ≠ 0) :
    (8 : R)*q ≠ 0 := by
  obtain ⟨b,hb⟩ := onto (ψ q)⁻¹
  have hz : ψ (q*b-1)=0 := by rw [map_sub,map_mul,hb,map_one,mul_inv_cancel₀ hq,sub_self]
  obtain ⟨z,hz'⟩ := ideal2 _ hz
  have hqb : q*b = 1+2*z := by
    calc
      _ = 1+(q*b-1) := by ring
      _ = _ := by rw [hz']
  have h80 : (↑(8 : ℕ) : R) ≠ 0 := by
    intro h
    have hh : (8 : ℕ)%16 = 0%16 :=
      (CharP.cast_eq_iff_mod_eq R 16).mp (by simpa only [Nat.cast_zero] using h)
    exact (by decide : ¬ (8 : ℕ)%16 = 0%16) hh
  change (8 : R) ≠ 0 at h80
  intro hh
  apply h80
  calc
    8 = 8*(1+2*z) := by clear * - z; grind only
    _ = (8*q)*b := by rw [← hqb]; ring
    _ = 0 := by rw [hh,zero_mul]
private def cand (x : R) (i : ℕ) : R :=
  if i%2=0 then H3.Sample16.a0 x else H3.Sample16.a1 x
omit [CharP R 16] in
private theorem cand_residue (ψ : R →+* K) (x : R) (t : K) (hx : ψ x=t) (i : ℕ) :
    ψ (cand x i) = aAt t := by
  unfold cand
  split <;> simp only [H3.Sample16.a0,H3.Sample16.a1,map_add,map_mul,map_pow,map_ofNat,map_one,hx,aAt]
  all_goals grind only
omit [CharP R 16] [CharP S 8] in
private theorem same_a0 (θ : R →+* S) (x : R) :
    θ (H3.Sample16.a0 x) = H3.Sample8.a0 (θ x) := by simp only [H3.Sample16.a0,H3.Sample8.a0,map_add,map_mul,map_pow,map_one,map_ofNat]
omit [CharP R 16] [CharP S 8] in
private theorem same_a1 (θ : R →+* S) (x : R) :
    θ (H3.Sample16.a1 x) = H3.Sample8.a1 (θ x) := by simp only [H3.Sample16.a1,H3.Sample8.a1,map_add,map_mul,map_pow,map_ofNat]
omit [CharP R 16] in
private theorem cand_oddEq (θ : R →+* S) (x : R) (hx : monicLift x = 0)
    (i : ℕ) (hi : i<10) :
    F (53+68*i) (θ (cand x i)) = 0 := by
  have hx' : H3.Sample8.fAt (θ x)=0 := by
    change monicLift (θ x) = 0
    simpa only [monicLift,map_add,map_pow,map_one,map_zero] using congrArg θ hx
  have he : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa only [cand, if_pos (by decide : 0%2=0), if_true, same_a0] using H3.Sample8.eval0_53 (θ x) hx'
  · simpa only [cand, if_neg (by decide : 1%2≠0), same_a1] using H3.Sample8.eval1_121 (θ x) hx'
  · simpa only [cand, if_pos (by decide : 2%2=0), if_true, same_a0] using H3.Sample8.eval0_189 (θ x) hx'
  · simpa only [cand, if_neg (by decide : 3%2≠0), same_a1] using H3.Sample8.eval1_257 (θ x) hx'
  · simpa only [cand, if_pos (by decide : 4%2=0), if_true, same_a0] using H3.Sample8.eval0_325 (θ x) hx'
  · simpa only [cand, if_neg (by decide : 5%2≠0), same_a1] using H3.Sample8.eval1_393 (θ x) hx'
  · simpa only [cand, if_pos (by decide : 6%2=0), if_true, same_a0] using H3.Sample8.eval0_461 (θ x) hx'
  · simpa only [cand, if_neg (by decide : 7%2≠0), same_a1] using H3.Sample8.eval1_529 (θ x) hx'
  · simpa only [cand, if_pos (by decide : 8%2=0), if_true, same_a0] using H3.Sample8.eval0_597 (θ x) hx'
  · simpa only [cand, if_neg (by decide : 9%2≠0), same_a1] using H3.Sample8.eval1_665 (θ x) hx'
private theorem cand_evenNe (ψ : R →+* K) (onto : Function.Surjective ψ)
    (ideal2 : ∀ a : R, ψ a=0 → ∃ b : R, a=2*b)
    (x : R) (t : K) (hx : monicLift x = 0) (hxt : ψ x=t) (ht : fAt t=0)
    (i j : ℕ) (hj : j<2) : F (526+680*j) (cand x i) ≠ 0 := by
  have hQ : (8 : R)*(x+x^3+x^4+x^7) ≠ 0 := by
    apply eight_mul_ne ψ onto ideal2
    simpa only [map_add,map_pow,hxt] using qA_ne t ht
  have hW : (8 : R)*(x+x^2+x^6) ≠ 0 := by
    apply eight_mul_ne ψ onto ideal2
    simpa only [map_add,map_pow,hxt] using qB_ne t ht
  have hx' : H3.Sample16.fAt x=0 := hx
  have h0 : H3.Sample16.res0_526 x = (8 : R)*(x+x^3+x^4+x^7) := by unfold H3.Sample16.res0_526; ring
  have h1 : H3.Sample16.res0_1206 x = (8 : R)*(x+x^2+x^6) := by unfold H3.Sample16.res0_1206; ring
  have h2 : H3.Sample16.res1_526 x = (8 : R)*(x+x^2+x^6) := by unfold H3.Sample16.res1_526; ring
  have h3 : H3.Sample16.res1_1206 x = (8 : R)*(x+x^3+x^4+x^7) := by unfold H3.Sample16.res1_1206; ring
  unfold cand
  obtain h|h : j=0∨j=1 := by omega
  · subst j
    change F 526 _ ≠ 0
    split
    · rw [H3.Sample16.eval0_526 x hx',h0]; exact hQ
    · rw [H3.Sample16.eval1_526 x hx',h2]; exact hW
  · subst j
    change F 1206 _ ≠ 0
    split
    · rw [H3.Sample16.eval0_1206 x hx',h1]; exact hW
    · rw [H3.Sample16.eval1_1206 x hx',h3]; exact hQ
theorem local_exclusion (θ : R →+* S) (φ : S →+* K)
    (onto2 : Function.Surjective φ) (onto16 : Function.Surjective (φ.comp θ))
    (ker2 : ∀ u : S, φ u=0 → ∃ v : S, u=2*v)
    (ker2_16 : ∀ u : R, (φ.comp θ) u=0 → ∃ v : R, u=2*v)
    (ker8 : ∀ u : R, θ u=0 → ∃ v : R, u=8*v)
    (t : K) (ht : fAt t=0) (a : R) (ha : (φ.comp θ) a = aAt t)
    (M d : ℕ) (hM : M%68=53) (hd : d%340=263)
    (hs : (aAt t)^(M-2) = (aAt t+1)^(M-2))
    (hodd : F M a=0) : F (2*d) a ≠ 0 := by
  let ψ : R →+* K := φ.comp θ
  obtain ⟨x,hxt,hx⟩ := exists_root_lift16 ψ onto16 ker2_16 t ht
  let i := (M/68)%10
  let j := (d/340)%2
  have hi : i<10 := Nat.mod_lt _ (by decide)
  have hj : j<2 := Nat.mod_lt _ (by decide)
  have hMi : M=(53+68*i)+680*(M/680) := by dsimp [i]; omega
  have hdj : 2*d=(526+680*j)+1360*(d/680) := by dsimp [j]; omega
  let b : R := cand x i
  have hb : ψ b=aAt t := cand_residue ψ x t hxt i
  have hsame : φ (θ a)=φ (θ b) := ha.trans hb.symm
  have hsmall : F (53+68*i) (θ b)=0 := cand_oddEq θ x hx i hi
  obtain ⟨⟨z,hz⟩,⟨v,hv⟩⟩ := powers_lift φ ker2 (θ b) t ht hb
  have hlarge : F M (θ b)=0 := by
    rw [hMi,period8 (θ b) z v hz hv _ _ (by omega), hsmall]
  have hactual : F M (θ a)=0 := by rw [← F_map θ, hodd, map_zero]
  have ha_ne : aAt t ≠ 0 := by
    have h := (a_pow85 t ht).1
    intro h0
    rw [h0,zero_pow (by decide : 85 ≠ 0)] at h
    exact zero_ne_one h
  have hderiv : (φ (θ b))^(M-1)+(φ (θ b)+1)^(M-1) ≠ 0 := by
    change (ψ b)^(M-1)+(ψ b+1)^(M-1) ≠ 0
    rw [hb]
    exact derivative_nonzero (aAt t) M (by omega) ha_ne hs
  have hi8 : θ a = θ b :=
    odd_lift_unique φ onto2 ker2 (θ b) (θ a) hsame M (by omega)
      hderiv (hactual.trans hlarge.symm)
  have hdif : θ (a-b)=0 := by rw [map_sub,hi8,sub_self]
  obtain ⟨k,hk⟩ := ker8 _ hdif
  have ha' : a=b+8*k := by
    calc
      _ = b+(a-b) := by ring
      _ = _ := by rw [hk]
  obtain ⟨⟨z',hz'⟩,⟨v',hv'⟩⟩ := powers_lift ψ ker2_16 b t ht hb
  rw [ha',even_lift_stable b k (2*d) (by omega) (by omega),hdj,
    period16 b z' v' hz' hv' _ _ (by omega)]
  exact cand_evenNe ψ onto16 ker2_16 x t hx hxt ht i j hj
end H3.Field8
end

/- Proof module: H3Degree8OddInput. -/
section
namespace H3.Field8
variable {K : Type*} [Field K] [CharP K 2]
theorem a_ratio (t : K) (ht : fAt t=0) : (aAt t+1)*t^2=aAt t := by
  have hc : (1+t)^2 = 1+t^2 := by clear ht; grind only
  have hn : 1+t^2 ≠ 0 := by
    intro h
    have hs : (1+t)^85=1 := s_pow85 t ht
    have h0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (hc.trans h)
    rw [h0,zero_pow (by decide : 85 ≠ 0)] at hs
    exact zero_ne_one hs
  have hb : t^2 / (1+t^2) + 1 = 1 / (1+t^2) := by
    apply (eq_div_iff hn).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ hn]
    clear hn ht hc
    grind only
  rw [← a_formula t ht,hb]
  ring
theorem a_odd_input (t : K) (ht : fAt t=0) (M : ℕ)
    (hu : (t^2)^(M-2)=1) : (aAt t)^(M-2) = (aAt t+1)^(M-2) := by
  calc
    _ = ((aAt t+1)*t^2)^(M-2) := congrArg (fun x : K => x^(M-2)) (a_ratio t ht).symm
    _ = _ := by rw [mul_pow, hu, mul_one]
end H3.Field8
end

/- Proof module: H3Degree8Branch. -/
section
namespace H3.Field8
open H3.Lift8Period
variable {R S K : Type*} [CommRing R] [CharP R 16] [CommRing S] [CharP S 8] [Field K] [CharP K 2]
theorem exclude_branch (θ : R →+* S) (φ : S →+* K)
    (onto2 : Function.Surjective φ) (onto16 : Function.Surjective (φ.comp θ))
    (ker2 : ∀ u : S, φ u=0 → ∃ v : S, u=2*v)
    (ker2_16 : ∀ u : R, (φ.comp θ) u=0 → ∃ v : R, u=2*v)
    (ker8 : ∀ u : R, θ u=0 → ∃ v : R, u=8*v)
    (t w : K) (ht : fAt t=0) (a : R) (ha : (φ.comp θ) a = aAt t)
    (M d : ℕ) (hM : 2≤M) (hm : M%4=1)
    (hu : (t^2)^(M-2) = 1) (hn : 2*d%8=6)
    (hr : (1+t)*w^2 + t^2*w + t^3*(1+t)=0)
    (hh : 1+w = (1+t)^d) (hodd : F M a=0) : F (2*d) a ≠ 0 :=
  local_exclusion θ φ onto2 onto16 ker2 ker2_16 ker8 t ht a ha M d
    (class_M68 t ht M hM hu hm) (class_d340 t w ht hr d hh hn)
    (a_odd_input t ht M hu) hodd
end H3.Field8
end

/- Proof module: H3DupMod16. -/
section
namespace H3.Dup
open Polynomial Finset H2Bernoulli
open scoped BigOperators
noncomputable section
variable {C : Type*} [CommRing C]
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private theorem chooseFour_step (n : ℕ) : ((n+8).choose 4)%2 = (n.choose 4)%2 := by
  rw [Nat.add_comm n 8,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, Nat.choose]
  omega
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private theorem chooseFour_steps (n k : ℕ) :
    ((n+8*k).choose 4)%2 = (n.choose 4)%2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,chooseFour_step,ih]
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
theorem chooseFourParity (n : ℕ) : (n.choose 4)%2 = (n%8)/4 := by
  have h := chooseFour_steps (n%8) (n/8)
  rw [Nat.mod_add_div] at h
  have tab : ∀ i : Fin 8, (i.val.choose 4)%2 = i.val/4 := by decide
  exact h.trans (tab ⟨n%8,Nat.mod_lt _ (by decide)⟩)
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private def SS (n : ℕ) (x : C) : C := x^n+(1+x)^n-((0:C)^n+1)
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private def term16 (ρ : TwoLocal →+* C) (n : ℕ) (x : C) (j : ℕ) : C :=
  ρ (bernoulliWeightedLocal j)*(n.choose j:C)*SS (n-j) x
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private theorem expand16 (ρ : TwoLocal →+* C) (n : ℕ) (x : C) :
    centered ρ n x = ∑ j ∈ range (n+1), term16 ρ n x j := by
  unfold centered bernoulliNumeratorLocal
  simp only [eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_add,eval₂_X,eval₂_one,eval₂_pow,
    map_mul,map_natCast,add_zero,one_pow]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold term16 SS
  simp only [eval₂_natCast]
  ring
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private theorem weight1 (ρ : TwoLocal →+* C) : ρ (bernoulliWeightedLocal 1) = -1 := by
  simp [bernoulliWeightedLocal]
variable [CharP C 16]
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private theorem weight2 (ρ : TwoLocal →+* C) :
    ρ (bernoulliWeightedLocal 2) = 22 := by
  have hh : (3:TwoLocal)*bernoulliWeightedLocal 2=2 := by
    apply twoToRat_injective
    simp only [map_mul,map_ofNat,twoToRat_bernoulliWeightedLocal]
    norm_num [_root_.bernoulli_two]
  have h3 := congrArg ρ hh
  simp only [map_mul,map_ofNat] at h3
  have h33 : (33:C)=1 := by grind only
  calc
    _ = 33*ρ (bernoulliWeightedLocal 2) := by rw [h33,one_mul]
    _ = 11*(3*ρ (bernoulliWeightedLocal 2)) := by ring
    _ = 22 := by rw [h3]; ring
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
omit [CharP C 16] in
private theorem weight3 (ρ : TwoLocal →+* C) :
    ρ (bernoulliWeightedLocal 3) = 0 := by
  have hh : bernoulliWeightedLocal 3=0 := by
    apply twoToRat_injective
    simp only [map_zero,twoToRat_bernoulliWeightedLocal,
      bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1<3),mul_zero]
  rw [hh,map_zero]
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private theorem weight4 (ρ : TwoLocal →+* C) :
    ρ (bernoulliWeightedLocal 4) = 8 := by
  have hh : (15:TwoLocal)*bernoulliWeightedLocal 4=-8 := by
    apply twoToRat_injective
    simp only [map_mul,map_ofNat,map_neg,twoToRat_bernoulliWeightedLocal]
    norm_num [_root_.bernoulli_eq_bernoulli'_of_ne_one (by decide : 4≠1),_root_.bernoulli'_four]
  have h := congrArg ρ hh
  simp only [map_mul,map_ofNat,map_neg] at h
  have h15 : (15:C)=-1 := by grind only
  rw [h15,neg_one_mul] at h
  exact neg_injective h
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private theorem weightTail16 (ρ : TwoLocal →+* C) (j : ℕ) (hj : 5≤j) :
    ρ (bernoulliWeightedLocal j) = 0 := by
  obtain ⟨v,rfl⟩ : ∃ v, j=(4+v)+1 := ⟨j-5,by omega⟩
  change ρ ((2:TwoLocal)^(4+v)*bernoulliScaledLocal _) = 0
  rw [map_mul,map_pow,map_ofNat,pow_add]
  have h : (2:C)^4=0 := by grind only
  rw [h,zero_mul,zero_mul]
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private theorem firstFive (ρ : TwoLocal →+* C) (n : ℕ) (hn : 5≤n) (x : C) :
    centered ρ n x = SS n x-(n:C)*SS (n-1) x+22*(n.choose 2:C)*SS (n-2) x+
      8*(n.choose 4:C)*SS (n-4) x := by
  rw [expand16,show range (n+1)=range (5+(n+1-5)) by congr 1; omega,sum_range_add]
  have ht : (∑ i ∈ range (n+1-5),term16 ρ n x (5+i))=0 := by
    apply sum_eq_zero
    intro i _
    unfold term16
    rw [weightTail16 ρ _ (by omega),zero_mul,zero_mul]
  rw [ht,add_zero]
  simp only [sum_range_succ,sum_range_zero,zero_add,term16,Nat.choose_zero_right,Nat.cast_one,
    Nat.choose_one_right,weight1,weight2,weight3,weight4,Nat.sub_zero,zero_mul,add_zero]
  simp [bernoulliWeightedLocal]
  ring
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private theorem cast_mod16 (n : ℕ) : (↑(n%16) : C) = n := by
  rw [CharP.cast_eq_iff_mod_eq C 16,Nat.mod_mod]
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private theorem coef4 (n : ℕ) :
    (8:C)*(n.choose 4:C) = (↑(8*(n%8/4)) : C) := by
  have h : (↑(8*n.choose 4) : C) = (↑(8*(n%8/4)) : C) := by
    rw [CharP.cast_eq_iff_mod_eq C 16]
    have hc := chooseFourParity n
    omega
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
private theorem coef2 (n : ℕ) (hn : 1≤n) :
    (22:C)*(n.choose 2:C) = (↑((11*n*(n-1))%16) : C) := by
  have hn' : (n:C)*((n:C)-1)=(n.choose 2:C)*2 := by
    obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    have h := Nat.add_one_mul_choose_eq m 1
    simp only [Nat.choose_one_right] at h
    have hc := congrArg (fun z : ℕ => (z:C)) h
    push_cast at hc ⊢
    convert hc using 1
    ring
  rw [cast_mod16,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_one,Nat.cast_ofNat]
  linear_combination -11*hn'
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
theorem modSixteen (ρ : TwoLocal →+* C) (n : ℕ) (hn : 5≤n) (x : C) :
    centered ρ n x = H3.Lift8Period.F n x := by
  have hn0 : n≠0 := by omega
  have hn1 : n-1≠0 := by omega
  have hn2 : n-2≠0 := by omega
  have hn4 : n-4≠0 := by omega
  rw [firstFive ρ n hn x,coef2 n (by omega),coef4 n]
  unfold H3.Lift8Period.F H3.Lift8Period.sym
  simp only [cast_mod16]
  simp only [SS,zero_pow hn0,zero_pow hn1,zero_pow hn2,zero_pow hn4,zero_add,add_comm (1:C) x]
end
end H3.Dup
end

/- Proof module: H3Sieve. -/
section
namespace H3.Sieve
open H3.Universal H3.Witt H3.Quotient H3.WittTower H3.WittEven
noncomputable section
variable {K : Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 1200000 in
theorem algebraic (M N d : ℕ) (t : K) (ht0 : t≠0) (ht1 : t≠1)
    (hw : 1+t^d=(1+t)^d) (row : Branch K M N d t)
    (h8 : N%8=6 → M%4=1 → R t (t^d)=0 → H3.Field8.fAt t≠0) : 1+t+t^2=0 := by
  rcases row with ⟨hn,hm,hr,he⟩ | ⟨hn,hm,hr,he⟩ | ⟨hn,hm,hr,he⟩ | ⟨hn,hm,hr,hq,he⟩
  · rw [factors2_0] at he
    simp [mul_eq_zero,ht0] at he
    rcases he with (hc | hf) | hg
    · exact hc
    · exact (H3.SmallFields.F18b.exclude t hf ht1 d hr).elim
    · exact (H3.SmallFields.F1a3.exclude t hg ht1 d hr).elim
  · rw [factors2_2] at he
    simp [mul_eq_zero,ht0] at he
    rcases he with (hc | hf) | hg
    · exact hc
    · exact (H3.SmallFields.Fb.exclude t hf ht1 d hr).elim
    · exact (H3.SmallFields.Fd.exclude t hg ht1 d hr).elim
  · rw [factors6_0] at he
    simp [mul_eq_zero,ht0] at he
    rcases he with ((hc | hf) | hg) | hh
    · exact hc
    · exact (H3.SmallFields.F25.exclude t hf ht1 d hr hw).elim
    · exact (H3.SmallFields.F29.exclude t hg ht1 d hr hw).elim
    · exact (h8 hn hm hr hh).elim
  · rw [factors6_2] at he
    simp [mul_eq_zero,ht0] at he
    rcases he with hf | hg
    · exact (H3.SmallFields.F1f.exclude t hf ht1 d hr hw hq).elim
    · exact (H3.Field20.exclude t (t^d) hg hr d hw).elim
set_option maxHeartbeats 1200000 in
theorem eigthToActual (K : Type*) [Field K] [CharP K 2] [PerfectRing K 2]
    (l k : ℕ) (a t : K) (y : W K) (ht : t≠1)
    (hya : red K y=a) (hat : a*(1+t)^2=t^2)
    (hord : (t^2)^(2*l+1)=1) (hw : 1+t^(2*k+1)=(1+t)^(2*k+1))
    (hm : (16:W K)∣H3.Dup.centered (liftTwo K) (2*l+3) y)
    (hy : (16:W K)∣H3.Dup.centered (liftTwo K) (4*k+2) y) :
    (4*k+2)%8=6 → (2*l+3)%4=1 → R t (t^(2*k+1))=0 → H3.Field8.fAt t≠0 := by
  intro hn hr hR hf
  letI : CharP (T (W K) 16) 16 := char16 K
  letI : CharP (T (W K) 8) 8 := char8 K
  let f := π (W K) 16
  let ι := f.comp (liftTwo K)
  have hn' : 2*(2*k+1)=4*k+2 := by omega
  have hzM : H3.Lift8Period.F (2*l+3) (f y)=0 := by
    rw [←H3.Dup.modSixteen ι _ (by omega)]
    exact centerZero (liftTwo K) 16 _ y hm
  have hzN : H3.Lift8Period.F (2*(2*k+1)) (f y)=0 := by
    rw [hn',←H3.Dup.modSixteen ι _ (by omega)]
    exact centerZero (liftTwo K) 16 _ y hy
  have h1t : 1+t≠0 := by
    intro h;apply ht
    calc
      _ = (1+t)+1 := by grind only
      _ = 1 := by rw [h,zero_add]
  have sqid : (1+t)^2=1+t^2 := by grind only
  have ha' : a=H3.Field8.aAt t := by
    rw [←H3.Field8.a_formula _ hf]
    apply (eq_div_iff (sqid ▸ pow_ne_zero 2 h1t)).mpr
    rwa [←sqid]
  apply H3.Field8.exclude_branch (mid K) (low K) (surj8 K) (surj16 K) (kerLow K)
    (kerLowMid K) (kerMid K) t (t^(2*k+1)) hf (f y) (hya.trans ha') (2*l+3) (2*k+1)
    (by omega) hr (by simpa only [show 2*l+3-2=2*l+1 from by omega] using hord)
    (by omega) hR hw hzM hzN
end
end H3.Sieve
end

/- Proof module: H3Residual. -/
section
namespace H3.Residual
open H3.Witt H3.Quotient H3.Degree H3.WittEven H3.Source Polynomial H2Bernoulli
noncomputable section
variable (K : Type*) [Field K] [CharP K 2] [PerfectRing K 2] [IsAlgClosed K]
set_option maxHeartbeats 1250000 in
theorem all_roots (l d : ℕ) (hd : 3≤2*d) (p h : TwoLocal[X])
    (hD : h∣p) (hE : h∣centerPoly (2*d))
    (hM : bernoulliNumeratorLocal (2*l+3)=(X*(X-1))*(p*(C (2:TwoLocal)*X-1)))
    (hR : p.map twoResidue=(X+1)^(2*l+1)+X^(2*l+1)) :
    ∀ a : K, (h.map ((twoToK K).comp twoResidue)).eval a=0 → 1+a+a^2=0 := by
  intro a ha
  obtain ⟨ha0,ha1,hodd,y,hya,hm,hy⟩ := common_all K l (2*d) p h hD hE hM hR a ha
  rcases (show d=2*(d/2) ∨ d=2*(d/2)+1 by omega) with hk | hk
  · have hn : 2*d=4*(d/2) := by omega
    rw [hn] at hy
    exact (excludesFour K (d/2) (by omega) y (hya.trans_ne ha0) (hya.trans_ne ha1) hy).elim
  · have hn : 2*d=4*(d/2)+2 := by omega
    rw [hn] at hy
    obtain ⟨t,ht0,ht1,ht,hat,hord,hw,row⟩ := positive K l (d/2) (by omega) a y ha0 ha1 hya hodd hm hy
    have h8 := H3.Sieve.eigthToActual K l (d/2) a t y ht1 hya hat hord hw hm hy
    exact (t_to_a a t ht (H3.Sieve.algebraic _ _ _ t ht0 ht1 hw row h8)).2
set_option maxHeartbeats 1250000 in
theorem local_degree (l d : ℕ) (hd : 3≤2*d) (p h : TwoLocal[X]) (hm : h.Monic)
    (hn : 0<h.natDegree) (hD : h∣p) (hE : h∣centerPoly (2*d))
    (hM : bernoulliNumeratorLocal (2*l+3)=(X*(X-1))*(p*(C (2:TwoLocal)*X-1)))
    (hR : p.map twoResidue=(X+1)^(2*l+1)+X^(2*l+1)) : h.natDegree=2 := by
  let K := AlgebraicClosure (ZMod 2)
  apply exactly_two K _ hm hn l _ (all_roots K l d hd p h hD hE hM hR)
  rw [←hR]
  exact map_dvd (mapRingHom twoResidue) hD
set_option maxHeartbeats 1250000 in
theorem rational_degree (l d : ℕ) (hd : 3≤2*d) (p : TwoLocal[X]) (hp : p.Monic)
    (hM : bernoulliNumeratorLocal (2*l+3)=(X*(X-1))*(p*(C (2:TwoLocal)*X-1)))
    (hR : p.map twoResidue=(X+1)^(2*l+1)+X^(2*l+1))
    (g : ℚ[X]) (gm : g.Monic) (gn : 0<g.natDegree)
    (gp : g∣p.map twoToRat) (gq : g∣(centerPoly (2*d)).map twoToRat) : g.natDegree=2 := by
  obtain ⟨h,hh⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (R:=TwoLocal) (K:=ℚ) hp
    (show g∣p.map (algebraMap TwoLocal ℚ) from gp)
  change h.map twoToRat * C g.leadingCoeff=g at hh
  rw [gm.leadingCoeff,C_1,mul_one] at hh
  have hm : h.Monic := by
    apply twoToRat_injective
    have z := congrArg Polynomial.leadingCoeff hh
    simpa only [Polynomial.leadingCoeff_map_of_injective twoToRat_injective,gm.leadingCoeff,map_one] using z
  have hn : h.natDegree=g.natDegree := by rw [←hh,hm.natDegree_map]
  rw [←hn]
  exact local_degree _ _ hd p h hm (hn ▸ gn)
    (FaulhaberH2.local_dvd_of_monic_map_dvd hm (by rw [hh];exact gp))
    (FaulhaberH2.local_dvd_of_monic_map_dvd hm (by rw [hh];exact gq)) hM hR
end
end H3.Residual
end

/- Proof module: H3Reflection. -/
section
namespace H3.Reflection
open H3.Source H3.Residual H2Bernoulli Polynomial
noncomputable section
set_option maxHeartbeats 1000000 in
def reflect (p : ℚ[X]) := p.comp (1-X)
set_option maxHeartbeats 1000000 in
def base : ℚ[X] := X*(X-1)*(C 2*X-1)
set_option maxHeartbeats 1000000 in
theorem base_ne : base≠0 := by
  intro z;have h := congrArg (Polynomial.eval (2:ℚ)) z
  norm_num [base,eval_mul,eval_sub] at h
set_option maxHeartbeats 1000000 in
theorem reflect_base : reflect base = -base := by
  simp only [reflect,base,mul_comp,X_comp,sub_comp,one_comp,C_comp]
  rw [map_ofNat]
  ring
set_option maxHeartbeats 1000000 in
theorem reflect_mul (p q : ℚ[X]) : reflect (p*q)=reflect p*reflect q := mul_comp ..
set_option maxHeartbeats 1000000 in
theorem map_center (n : ℕ) : (centerPoly n).map twoToRat =
    C (2:ℚ)*(Polynomial.bernoulli n - C ((Polynomial.bernoulli n).eval 0)) := by
  have he := Polynomial.eval_map_apply twoToRat (p:=bernoulliNumeratorLocal n) (0:TwoLocal)
  rw [map_zero,map_twoToRat_bernoulliNumeratorLocal,eval_mul,eval_C] at he
  unfold centerPoly
  rw [Polynomial.map_sub,Polynomial.map_C,map_twoToRat_bernoulliNumeratorLocal,←he,map_mul,mul_sub]
set_option maxHeartbeats 1000000 in
theorem q_sym (d : ℕ) : reflect ((centerPoly (2*d)).map twoToRat)=(centerPoly (2*d)).map twoToRat := by
  rw [map_center,reflect_mul]
  unfold reflect
  simp only [C_comp,sub_comp,Polynomial.bernoulli_comp_one_sub_X,Even.neg_one_pow (show Even (2*d) from ⟨d,by omega⟩),one_mul]
set_option maxHeartbeats 1000000 in
theorem p_sym (l : ℕ) (p : TwoLocal[X])
    (hM : bernoulliNumeratorLocal (2*l+3)=(X*(X-1))*(p*(C (2:TwoLocal)*X-1))) :
    reflect (p.map twoToRat)=p.map twoToRat := by
  have hp : base*(p.map twoToRat)=C (2:ℚ)*Polynomial.bernoulli (2*l+3) := by
    rw [←map_twoToRat_bernoulliNumeratorLocal,hM]
    simp only [base,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_C,map_ofNat]
    norm_num only [Polynomial.map_ofNat,map_ofNat]
    ring
  have hr := congrArg reflect hp
  rw [reflect_mul,reflect_mul,reflect_base] at hr
  have ho : Odd (2*l+3) := ⟨l+1,by omega⟩
  change -base*reflect (p.map twoToRat)= (C (2:ℚ)).comp (1-X) * (Polynomial.bernoulli _).comp (1-X) at hr
  rw [C_comp,Polynomial.bernoulli_comp_one_sub_X,ho.neg_one_pow,neg_one_mul] at hr
  apply mul_left_cancel₀ base_ne
  calc
    _ = C (2:ℚ)*Polynomial.bernoulli (2*l+3) := by linear_combination -hr
    _ = _ := hp.symm
set_option maxHeartbeats 1000000 in
theorem quadraticForm (g : ℚ[X]) (hm : g.Monic) (hg : g.natDegree=2) :
    g=X^2+C (g.coeff 1)*X+C (g.coeff 0) := by
  have z := g.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
  have cl : g.coeff 2=1 := by rw [←hg];exact hm.leadingCoeff
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one,cl,C_1,one_mul] at z
  calc
    _ = _ := z
    _ = _ := by ring
set_option maxHeartbeats 1000000 in
private theorem refl_form (b c : ℚ) :
    reflect (X^2+C b*X+C c)=X^2+C (-2-b)*X+C (1+b+c) := by
  simp only [reflect,add_comp,pow_comp,X_comp,mul_comp,C_comp,map_add,map_sub,map_neg,map_ofNat,map_one]
  ring
set_option maxHeartbeats 1000000 in
theorem rationalShape (l d : ℕ) (hd : 3≤2*d) (p : TwoLocal[X]) (hp : p.Monic)
    (hM : bernoulliNumeratorLocal (2*l+3)=(X*(X-1))*(p*(C (2:TwoLocal)*X-1)))
    (hR : p.map twoResidue=(X+1)^(2*l+1)+X^(2*l+1))
    (hNC : ¬IsCoprime (p.map twoToRat) ((centerPoly (2*d)).map twoToRat)) :
    ∃ c : ℚ, (X^2-X-C c : ℚ[X])∣p.map twoToRat ∧ (X^2-X-C c : ℚ[X])∣(centerPoly (2*d)).map twoToRat := by
  classical
  let P := p.map twoToRat
  let Q := (centerPoly (2*d)).map twoToRat
  let g0 := EuclideanDomain.gcd P Q
  let g := normalize g0
  have gp0 : g0∣P := EuclideanDomain.gcd_dvd_left ..
  have gq0 : g0∣Q := EuclideanDomain.gcd_dvd_right ..
  have gp : g∣P := by simpa only [g,normalize_dvd_iff] using gp0
  have gq : g∣Q := by simpa only [g,normalize_dvd_iff] using gq0
  have gm : g.Monic := monic_normalize (ne_zero_of_dvd_ne_zero (hp.map twoToRat).ne_zero gp0)
  have hgn : ¬IsUnit g := by
    intro hu;apply hNC
    apply EuclideanDomain.gcd_isUnit_iff.mp
    exact (associated_normalize g0).isUnit_iff.mpr hu
  have hg := rational_degree l d hd p hp hM hR g gm (gm.natDegree_pos_of_not_isUnit hgn) gp gq
  let b := g.coeff 1
  let c := g.coeff 0
  have hf : g=X^2+C b*X+C c := quadraticForm g gm hg
  have hrf : reflect g=X^2+C (-2-b)*X+C (1+b+c) := by rw [hf,refl_form]
  have hrefl (S : ℚ[X]) (hS : reflect S=S) (dvd : g∣S) : reflect g∣S := by
    obtain ⟨q,hq⟩ := dvd
    exact ⟨reflect q,by rw [←reflect_mul,←hq,hS]⟩
  have gr0 := EuclideanDomain.dvd_gcd (hrefl P (p_sym l p hM) gp) (hrefl Q (q_sym d) gq)
  have gr : reflect g∣g := by simpa only [g,dvd_normalize_iff] using gr0
  have rmonic : (reflect g).Monic := by
    rw [hrf]
    rw [add_assoc]
    apply monic_X_pow_add
    compute_degree <;> norm_num
  have rd : (reflect g).natDegree=2 := by
    rw [hrf]
    simpa only [C_1,one_mul] using
      (natDegree_quadratic (R:=ℚ) (b:=-2-b) (c:=1+b+c) one_ne_zero)
  have eqd := eq_of_monic_of_dvd_of_natDegree_le rmonic gm gr (by omega)
  have z := congrArg (fun f : ℚ[X] => f.eval 0) eqd.symm
  change (reflect g).eval 0=g.eval 0 at z
  rw [hrf,hf] at z
  simp only [eval_add,eval_pow,eval_X,eval_mul,eval_C,zero_pow (by decide : 2≠0),mul_zero,zero_add] at z
  have hb : b=-1 := by linarith
  have gshape : g=X^2-X-C (-c) := by rw [hf,hb,map_neg,map_neg,map_one];ring
  exact ⟨-c,gshape ▸ gp,gshape ▸ gq⟩
end
end H3.Reflection
end

/- Proof module: H3Metadata. -/
section
namespace H3.FinalBridge
open H3.Witt H3.Reflection H3.Residual H3.Source H2Bernoulli Polynomial
noncomputable section
set_option maxHeartbeats 1200000 in
theorem oddFraction (c : ℚ) (u : TwoLocal) (hu : twoToRat u=c) (h1 : twoResidue u≠0) :
    (¬(2:ℕ)∣c.den) ∧ ¬(2:ℤ)∣c.num := by
  have hred : twoResidue u=1 := by
    have small (x : ZMod 2) : x=0 ∨ x=1 := by decide +revert
    exact (small _).resolve_left h1
  have hEq : u*(c.den:TwoLocal)=(c.num:TwoLocal) := by
    apply twoToRat_injective
    rw [map_mul,map_natCast,map_intCast,hu]
    exact (div_eq_iff (Nat.cast_ne_zero.mpr c.den_ne_zero)).mp c.num_div_den |>.symm
  have h := congrArg twoResidue hEq
  simp only [map_mul,map_natCast,map_intCast,hred,one_mul] at h
  have q : ((2:ℕ)∣c.den) ↔ ((2:ℤ)∣c.num) := by
    exact ((CharP.cast_eq_zero_iff (ZMod 2) 2 c.den).symm).trans <| h ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd c.num 2)
  have hno : ¬(2:ℕ)∣c.den := by
    intro hd
    have hn : 2∣c.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (q.mp hd))
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) hn hd c.reduced
  exact ⟨hno,fun hn => hno (q.mpr hn)⟩
set_option maxHeartbeats 1200000 in
private theorem order3 {K : Type*} [Field K] [CharP K 2] (a : K) (L : ℕ)
    (ha0 : a≠0) (ha1 : a≠1) (hc : 1+a+a^2=0) (hL : a^L=(1+a)^L) : 3∣L := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have he : a^2=1+a := by grind only
  have h3 : a^3=1 := by calc
    _ = a*a^2 := by ring
    _ = a+a^2 := by calc
      a*a^2=a*(1+a) := by rw [he]
      _=a+a^2 := by ring
    _ = 1 := by grind only
  have H : a^L=(a^L)^2 := by rw [←he,pow_right_comm] at hL;exact hL
  have hone : a^L=1 := by
    apply mul_left_cancel₀ (pow_ne_zero L ha0)
    simpa only [←pow_two,mul_one] using H.symm
  rw [←(orderOf_eq_prime h3 ha1)]
  exact orderOf_dvd_of_pow_eq_one hone
set_option maxHeartbeats 1200000 in
theorem metadata (l d : ℕ) (hd : 3≤2*d) (p : TwoLocal[X]) (hp : p.Monic)
    (hM : bernoulliNumeratorLocal (2*l+3)=(X*(X-1))*(p*(C (2:TwoLocal)*X-1)))
    (hR : p.map twoResidue=(X+1)^(2*l+1)+X^(2*l+1))
    (c : ℚ) (gp : (X^2-X-C c : ℚ[X])∣p.map twoToRat)
    (gq : (X^2-X-C c : ℚ[X])∣(centerPoly (2*d)).map twoToRat) :
    (¬(2:ℕ)∣c.den) ∧ (¬(2:ℤ)∣c.num) ∧ (2*l+3)%3=2 := by
  let g := (X^2-X-C c : ℚ[X])
  have gm : g.Monic := by
    unfold g
    rw [sub_sub]
    apply monic_X_pow_sub
    compute_degree <;> norm_num
  obtain ⟨h,hh⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (R:=TwoLocal) (K:=ℚ) hp
    (show g∣p.map (algebraMap TwoLocal ℚ) from gp)
  change h.map twoToRat * C g.leadingCoeff=g at hh
  rw [gm.leadingCoeff,C_1,mul_one] at hh
  have hm : h.Monic := by
    apply twoToRat_injective
    have z := congrArg Polynomial.leadingCoeff hh
    simpa only [Polynomial.leadingCoeff_map_of_injective twoToRat_injective,gm.leadingCoeff,map_one] using z
  have hD := FaulhaberH2.local_dvd_of_monic_map_dvd hm (b:=p) (by rw [hh];exact gp)
  have hE := FaulhaberH2.local_dvd_of_monic_map_dvd hm (b:=centerPoly (2*d)) (by rw [hh];exact gq)
  have h0D : h.map twoResidue ∣ (X+1)^(2*l+1)+X^(2*l+1) := by
    rw [←hR];exact map_dvd (mapRingHom twoResidue) hD
  let u := -(h.coeff 0)
  have hu : twoToRat u=c := by
    have z := congrArg (fun f:ℚ[X] => f.eval 0) hh
    change twoToRat (-h.coeff 0)=c
    rw [map_neg,coeff_zero_eq_eval_zero]
    simp only [g,eval_sub,eval_pow,eval_X,zero_pow (by decide : 2≠0),eval_C,sub_zero,zero_sub] at z
    simpa only [←map_zero twoToRat,eval_map_apply,neg_neg] using congrArg Neg.neg z
  have h1 : twoResidue u≠0 := by
    intro hz
    have hh0 : (h.map twoResidue).eval 0=0 := by
      change twoResidue (-(h.coeff 0))=0 at hz
      rw [map_neg,neg_eq_zero] at hz
      rwa [←coeff_zero_eq_eval_zero,coeff_map]
    exact (H3.Simple.geometric _ 0 _ h0D hh0).1 rfl
  obtain ⟨hden,hnum⟩ := oddFraction c u hu h1
  refine ⟨hden,hnum,?_⟩
  let K := AlgebraicClosure (ZMod 2)
  let ρ := (twoToK K).comp twoResidue
  have gdn : g.natDegree=2 := by
    change (X^2-X-C c : ℚ[X]).natDegree=2
    compute_degree <;> norm_num
  have hd' : 0<(h.map ρ).natDegree := by rw [hm.natDegree_map,←hm.natDegree_map twoToRat,hh,gdn];decide
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (h.map ρ) (natDegree_pos_iff_degree_pos.mp hd').ne'
  have hc := all_roots K _ _ hd _ _ hD hE hM hR a ha
  obtain ⟨h0,h1,hpow,-⟩ := common_all K l (2*d) p h hD hE hM hR a ha
  have hr := order3 a (2*l+1) h0 h1 hc hpow
  omega
end
end H3.FinalBridge
end

/- Proof module: H3Upstream. -/
section
namespace H3.Upstream
open H3.Reflection H3.Source H2Bernoulli Polynomial OMA.S_mo_490214 OMA.R_mo_490214_R1
noncomputable section
set_option maxHeartbeats 1250000 in
theorem scale (n : ℕ) : (C ((n:ℚ)⁻¹*(1/2)) : ℚ[X])*C (2:ℚ)=C ((n:ℚ)⁻¹) := by
  rw [←map_mul];congr 1;ring
set_option maxHeartbeats 1250000 in
theorem shiftReal (n : ℕ) (hn : 1≤n) :
    faulhaber n = C (((n+1:ℕ):ℚ)⁻¹*(1/2)) *
      (((centerPoly (n+1)).map twoToRat).comp (X+1)) := by
  rw [map_center,mul_comp,C_comp,←mul_assoc,scale,sub_comp,C_comp]
  unfold faulhaber
  rw [Polynomial.bernoulli_eval_one,Polynomial.bernoulli_eval_zero,_root_.bernoulli_eq_bernoulli'_of_ne_one (by omega)]
set_option maxHeartbeats 1250000 in
theorem evenFirst (e l : ℕ) (he : 3<e) (hj : e+1=2*l+3) (p : TwoLocal[X])
    (hM : bernoulliNumeratorLocal (2*l+3)=(X*(X-1))*(p*(C (2:TwoLocal)*X-1))) :
    faulhaber e / faulhaber 1=C (((e+1:ℕ):ℚ)⁻¹)*((2*X+1)*(p.map twoToRat).comp (X+1)) := by
  have ho : Odd (2*l+3) := ⟨l+1,by omega⟩
  have hv : (bernoulliNumeratorLocal (2*l+3)).eval 0=0 := by
    rw [hM];simp only [eval_mul,eval_X,zero_mul]
  have hf : (centerPoly (2*l+3)).map twoToRat =
      (X*(X-1))*((p.map twoToRat)*(C (2:ℚ)*X-1)) := by
    unfold centerPoly
    rw [hv,C_0,sub_zero,hM]
    simp only [Polynomial.map_mul,Polynomial.map_X,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_C,map_ofNat]
    norm_num only [Polynomial.map_ofNat]
  let q := C (((e+1:ℕ):ℚ)⁻¹)*((2*X+1)*(p.map twoToRat).comp (X+1))
  have hmul : faulhaber e=faulhaber 1*q := by
    rw [shiftReal e (by omega),hj,hf,faulhaber_one]
    dsimp only [q]
    simp only [mul_comp,X_comp,sub_comp,C_comp,one_comp,map_ofNat]
    rw [hj,map_mul]
    norm_num only [ofNat_comp]
    ring
  change faulhaber e / faulhaber 1=q
  rw [hmul,mul_div_cancel_left₀ _ faulhaber_one_ne_zero]
set_option maxHeartbeats 1250000 in
theorem restore (e o l d : ℕ) (he : 3<e) (ho : 3<o) (heM : e+1=2*l+3)
    (hoN : o+1=2*d) (p : TwoLocal[X])
    (hM : bernoulliNumeratorLocal (2*l+3)=(X*(X-1))*(p*(C (2:TwoLocal)*X-1)))
    (hc : IsCoprime (p.map twoToRat) ((centerPoly (2*d)).map twoToRat)) :
    IsCoprime (faulhaber e/faulhaber 1) (faulhaber o/faulhaber 1) := by
  let O := faulhaber o / faulhaber 1
  let P := (p.map twoToRat).comp (X+1)
  have od : faulhaber 1 ∣ faulhaber o := faulhaber_one_dvd (by omega)
  have cancel : faulhaber 1 * O=faulhaber o := EuclideanDomain.mul_div_cancel' faulhaber_one_ne_zero od
  have do' : O∣faulhaber o := ⟨faulhaber 1,by rw [mul_comm,cancel]⟩
  have is0 : IsCoprime P (((centerPoly (2*d)).map twoToRat).comp (X+1)) :=
    hc.map (Polynomial.compRingHom (X+1:ℚ[X]))
  have cu : IsUnit (C ((((o+1:ℕ):ℚ)⁻¹)*(1/2)):ℚ[X]) := by
    apply IsUnit.map C;apply isUnit_iff_ne_zero.mpr;positivity
  have is1 : IsCoprime P (faulhaber o) := by
    rw [shiftReal o (by omega),hoN] at *
    exact (isCoprime_mul_unit_left_right cu _ _).mpr is0
  have isP : IsCoprime P O := is1.of_isCoprime_of_dvd_right do'
  have hne : O.eval (-1/2:ℚ)≠0 := by
    intro hv
    have z := congrArg (Polynomial.eval (-1/2:ℚ)) cancel
    rw [eval_mul,hv,mul_zero] at z
    exact faulhaber_eval_neg_half_ne_zero_of_odd (by omega) (show o%2=1 by omega) z.symm
  have hlin : IsCoprime (X-C (-1/2:ℚ)) O := (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    (fun dv => hne (Polynomial.dvd_iff_isRoot.mp dv))
  have hmul : (2*X+1:ℚ[X])=C 2*(X-C (-1/2:ℚ)) := by
    rw [mul_sub,←map_mul]
    norm_num [map_ofNat]
  have hs : IsCoprime (2*X+1:ℚ[X]) O := by
    rw [hmul]
    exact (isCoprime_mul_unit_left_left ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ)≠0)).map C) _ _).mpr hlin
  have eu : IsUnit (C (((e+1:ℕ):ℚ)⁻¹) : ℚ[X]) := IsUnit.map C (isUnit_iff_ne_zero.mpr (by positivity))
  rw [evenFirst e l he heM p hM]
  exact (isCoprime_mul_unit_left_left eu _ _).mpr (hs.mul_left isP)
end
end H3.Upstream
end

/- Proof module: H3QuadPadic. -/
section
open Finset
open scoped BigOperators
namespace H3.QuadPadic
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable def evalB (n : ℕ) (x : ℚ_[p]) : ℚ_[p] :=
  Polynomial.aeval x (Polynomial.bernoulli n)
private theorem sum_norm_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p])
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (h i (Finset.mem_insert_self _ _))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))
private theorem sum_norm_lt {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p])
    {r : ℝ} (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _)
      (max_lt_iff.mpr ⟨h i (Finset.mem_insert_self _ _),
        ih (fun j hj => h j (Finset.mem_insert_of_mem hj))⟩)
private theorem norm_nat_le (i : ℕ) : ‖(i : ℚ_[p])‖ ≤ 1 := by
  simpa using (Padic.norm_int_le_one (p := p) (i : ℤ))
private theorem norm_rat_prime_quot_le_one {q : ℕ} (hq : Nat.Prime q) :
    ‖(p : ℚ_[p]) / q‖ ≤ 1 := by
  by_cases h : q = p
  · subst q
    rw [div_self (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    exact le_of_eq norm_one
  · have hnd : ¬ p ∣ q := by
      intro hd
      exact h ((hq.eq_one_or_self_of_dvd p hd).resolve_left hp.out.ne_one).symm
    rw [norm_div, Padic.norm_natCast_eq_one_iff.mpr
      (hp.out.coprime_iff_not_dvd.mpr hnd), div_one]
    exact norm_nat_le p
theorem bernoulli_scaled_norm_le_one (n : ℕ) :
    ‖(p : ℚ_[p]) * ((bernoulli n : ℚ) : ℚ_[p])‖ ≤ 1 := by
  classical
  by_cases h : Even n
  · obtain ⟨k, hk⟩ := h
    rw [hk, ← two_mul]
    obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen k
    have hm' := congrArg (fun r : ℚ => (r : ℚ_[p])) hm
    push_cast at hm'
    have he : (p : ℚ_[p]) * (bernoulli (2*k) : ℚ_[p]) =
        (p : ℚ_[p]) * (m : ℚ_[p]) -
          ∑ q ∈ (range (2*k+2)).filter (fun q => Nat.Prime q ∧ (q-1) ∣ 2*k),
            (p : ℚ_[p]) / q := by
      rw [hm', mul_add, mul_sum]
      simp only [← mul_div_assoc, mul_one, add_sub_cancel_right]
    rw [he, sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_one₀ (norm_nat_le p) (norm_nonneg _) (Padic.norm_int_le_one m)
    · rw [norm_neg]
      exact sum_norm_le _ _ (by norm_num) (fun q hq =>
        norm_rat_prime_quot_le_one (Finset.mem_filter.mp hq).2.1)
  · by_cases hn : n ≤ 1
    · have hn' : n = 1 := by rw [Nat.even_iff] at h; omega
      subst n
      rw [bernoulli_one]
      push_cast
      rw [neg_div, mul_neg, norm_neg, ← mul_div_assoc, mul_one]
      exact norm_rat_prime_quot_le_one Nat.prime_two
    · rw [bernoulli_eq_zero_of_odd (Nat.not_even_iff_odd.mp h) (by omega)]
      simp
theorem evalB_one_add (n : ℕ) (x : ℚ_[p]) :
    evalB n (1 + x) = evalB n x + (n : ℚ_[p]) * x^(n-1) := by
  have h := congrArg (fun P : Polynomial ℚ => Polynomial.aeval x P)
    (Polynomial.bernoulli_comp_one_add_X n)
  simpa [evalB, Polynomial.aeval_comp, nsmul_eq_mul] using h
theorem evalB_nat_add (n a : ℕ) (z : ℚ_[p]) :
    evalB n (z + (a : ℚ_[p])) = evalB n z +
      (n : ℚ_[p]) * ∑ j ∈ range a, (z + (j : ℚ_[p]))^(n-1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : z + (a.succ : ℚ_[p]) = 1 + (z + (a : ℚ_[p])) := by push_cast; ring
    rw [e, evalB_one_add, ih, Finset.sum_range_succ, mul_add, add_assoc]
omit hp in
private theorem small_index_bound {i : ℕ} (h3 : 3 ≤ p) (hi : 3 ≤ i) :
    i ≤ p ^ (i - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have he : 3 + k - 2 = k + 1 := by omega
  rw [he]
  induction k with
  | zero => simpa using h3
  | succ k ih =>
    rw [pow_succ]
    calc
      3 + (k + 1) ≤ (3 + k) * p := by nlinarith
      _ ≤ p^(k+1) * p := Nat.mul_le_mul_right _ (ih (by omega) (by omega))
private theorem norm_index_inv_le_pow (h3 : 3 ≤ p) {i : ℕ} (hi : 2 ≤ i) :
    ‖(i : ℚ_[p])‖⁻¹ ≤ (p : ℝ)^(i-2) := by
  by_cases h : i = 2
  · subst i
    have hd : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
    rw [Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hd)]
    norm_num
  · have hq : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he : ‖(i : ℚ_[p])‖⁻¹ = ((p ^ padicValNat p i : ℕ) : ℝ) := by
      rw [← Rat.cast_natCast, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hq,
        padicValRat.of_nat, zpow_neg, zpow_natCast]
      push_cast
      exact inv_inv _
    rw [he]
    exact_mod_cast (Nat.le_of_dvd (show 0 < i by omega)
      (pow_padicValNat_dvd : p ^ padicValNat p i ∣ i)).trans
      (small_index_bound h3 (show 3 ≤ i by omega))
private theorem norm_pow_div_index_lt_one (h3 : 3 ≤ p) {i : ℕ} (hi : 2 ≤ i)
    {z : ℚ_[p]} (hz : ‖z‖ ≤ ‖(p : ℚ_[p])‖) :
    ‖z^(i-1) / (i : ℚ_[p])‖ < 1 := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [norm_div, norm_pow, div_eq_mul_inv]
  have hz' := hz
  rw [Padic.norm_p] at hz'
  calc
    ‖z‖^(i-1) * ‖(i : ℚ_[p])‖⁻¹ ≤ (p : ℝ)⁻¹^(i-1) * (p : ℝ)^(i-2) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz' _) (norm_index_inv_le_pow h3 hi)
        (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg (inv_nonneg.mpr hp0.le) _)
    _ = (p : ℝ)⁻¹ := by
      rw [show i-1=(i-2)+1 by omega, pow_succ, inv_pow]
      field_simp
    _ < 1 := by
      rw [← Padic.norm_p (p := p)]
      exact Padic.norm_p_lt_one
private theorem bernoulli_term_norm_lt_one (h3 : 3 ≤ p) {i : ℕ} (hi : 2 ≤ i)
    (k j : ℕ) {z : ℚ_[p]} (hz : ‖z‖ ≤ ‖(p : ℚ_[p])‖) :
    ‖(k : ℚ_[p]) * (bernoulli j : ℚ_[p]) / (i : ℚ_[p]) * z^i‖ < 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hi0 : (i : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpN : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.mpr hp0
  have hzp : ‖z / (p : ℚ_[p])‖ ≤ 1 := by
    rw [norm_div, div_le_one hpN]
    exact hz
  have e : (k : ℚ_[p]) * (bernoulli j : ℚ_[p]) / (i : ℚ_[p]) * z^i =
      ((k : ℚ_[p]) * ((p : ℚ_[p]) * (bernoulli j : ℚ_[p])) * (z / (p : ℚ_[p]))) *
        (z^(i-1) / (i : ℚ_[p])) := by
    have hpow : z^i = z^(i-1) * z := by rw [← pow_succ]; congr 1; omega
    rw [hpow]
    field_simp
  rw [e, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_right ?_ (norm_nonneg _) (norm_pow_div_index_lt_one h3 hi hz)
  rw [norm_mul, norm_mul]
  exact mul_le_one₀
    (mul_le_one₀ (norm_nat_le k) (norm_nonneg _) (bernoulli_scaled_norm_le_one j))
    (norm_nonneg _) hzp
private theorem evalB_sum (n : ℕ) (z : ℚ_[p]) :
    evalB n z = ∑ i ∈ range (n+1),
      (n.choose i : ℚ_[p]) * (bernoulli (n-i) : ℚ_[p]) * z^i := by
  rw [evalB, Polynomial.bernoulli_def, map_sum]
  simp [Polynomial.aeval_monomial, mul_comm]
private theorem normalized_choose {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (n.choose i : ℚ_[p]) / (n : ℚ_[p]) =
      ((n-1).choose (i-1) : ℚ_[p]) / (i : ℚ_[p]) := by
  have h := Nat.add_one_mul_choose_eq (n-1) (i-1)
  rw [show n-1+1=n by omega, show i-1+1=i by omega] at h
  have hc := congrArg (fun m : ℕ => (m : ℚ_[p])) h
  push_cast at hc
  have hn0 : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hi0 : (i : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
  field_simp
  simpa [mul_comm] using hc.symm
theorem centered_div_norm_lt_one (h3 : 3 ≤ p) {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    {z : ℚ_[p]} (hz : ‖z‖ ≤ ‖(p : ℚ_[p])‖) :
    ‖(evalB n z - (bernoulli n : ℚ_[p])) / (n : ℚ_[p])‖ < 1 := by
  have hOdd : Odd (n-1) := Nat.not_even_iff_odd.mp (by
    rw [Nat.even_sub (show 1 ≤ n by omega)]
    simp [he])
  have hzero := bernoulli_eq_zero_of_odd hOdd (by omega)
  have hsum : evalB n z - (bernoulli n : ℚ_[p]) =
      ∑ i ∈ range (n-1), (n.choose (i+2) : ℚ_[p]) *
        (bernoulli (n-(i+2)) : ℚ_[p]) * z^(i+2) := by
    rw [evalB_sum, show n+1 = (n-1)+1+1 by omega, Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp [hzero, Nat.add_assoc, sub_eq_add_neg]
  rw [hsum, Finset.sum_div]
  apply sum_norm_lt _ _ (by norm_num)
  intro i _
  have htc := normalized_choose (p := p) (n := n) (i := i+2) (by omega) (by omega)
  have hterm : ((n.choose (i+2) : ℚ_[p]) * (bernoulli (n-(i+2)) : ℚ_[p]) * z^(i+2)) / (n : ℚ_[p]) =
      (((n-1).choose (i+2-1) : ℚ_[p]) * (bernoulli (n-(i+2)) : ℚ_[p]) / ((i+2 : ℕ) : ℚ_[p])) * z^(i+2) := by
    calc
      _ = ((n.choose (i+2) : ℚ_[p]) / (n : ℚ_[p])) * (bernoulli (n-(i+2)) : ℚ_[p]) * z^(i+2) := by ring
      _ = _ := by rw [htc]; ring
  rw [hterm]
  exact bernoulli_term_norm_lt_one h3 (by omega) _ _ hz
private theorem shifted_power_norm_lt_one (z : ℚ_[p]) (hz : ‖z‖ < 1)
    (j k : ℕ) :
    ‖(z + (j : ℚ_[p]))^k - (j : ℚ_[p])^k‖ < 1 := by
  have hja : ‖z + (j : ℚ_[p])‖ ≤ 1 :=
    (Padic.nonarchimedean _ _).trans (max_le hz.le (norm_nat_le j))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have he : (z + (j : ℚ_[p]))^k * (z + (j : ℚ_[p])) -
        (j : ℚ_[p])^k * (j : ℚ_[p]) =
        ((z + (j : ℚ_[p]))^k - (j : ℚ_[p])^k) * (z + (j : ℚ_[p])) +
          (j : ℚ_[p])^k * z := by ring
    rw [he]
    refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt_iff.mpr ⟨?_, ?_⟩)
    · rw [mul_comm, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right hja (norm_nonneg _) ih
    · rw [norm_mul, norm_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_right
        (pow_le_one₀ (norm_nonneg _) (norm_nat_le j)) (norm_nonneg _) hz
theorem prefix_norm_lt_one (h3 : 3 ≤ p) {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (a : ℕ) {z : ℚ_[p]} (hz : ‖z‖ ≤ ‖(p : ℚ_[p])‖) :
    ‖(evalB n (z + (a : ℚ_[p])) - (bernoulli n : ℚ_[p])) / (n : ℚ_[p]) -
        ∑ j ∈ range a, (j : ℚ_[p])^(n-1)‖ < 1 := by
  have hn0 : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have eqn :
      (evalB n (z + (a : ℚ_[p])) - (bernoulli n : ℚ_[p])) / (n : ℚ_[p]) -
          ∑ j ∈ range a, (j : ℚ_[p])^(n-1) =
        (evalB n z - (bernoulli n : ℚ_[p])) / (n : ℚ_[p]) +
          ∑ j ∈ range a, ((z + (j : ℚ_[p]))^(n-1) - (j : ℚ_[p])^(n-1)) := by
    rw [evalB_nat_add, Finset.sum_sub_distrib]
    field_simp
    ring
  rw [eqn]
  refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt_iff.mpr ⟨?_, ?_⟩)
  · exact centered_div_norm_lt_one h3 hn he hz
  · exact sum_norm_lt _ _ zero_lt_one (fun j _ =>
      shifted_power_norm_lt_one z (hz.trans_lt Padic.norm_p_lt_one) j (n-1))
theorem dvd_prefix_of_eq_bernoulli (h3 : 3 ≤ p) {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (a : ℕ) {z : ℚ_[p]} (hz : ‖z‖ ≤ ‖(p : ℚ_[p])‖)
    (root : evalB n (z + (a : ℚ_[p])) = (bernoulli n : ℚ_[p])) :
    p ∣ ∑ j ∈ range a, j^(n-1) := by
  have h := prefix_norm_lt_one h3 hn he a hz
  rw [root, sub_self, zero_div, zero_sub, norm_neg] at h
  apply Padic.norm_natCast_lt_one_iff.mp
  push_cast
  exact h
end H3.QuadPadic
end

/- Proof module: H3QuadraticFinite. -/
section
namespace H3.QuadraticFinite
open Polynomial
open scoped BigOperators
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private def smallSum {A : Type*} [AddMonoid A] : ℕ → (ℕ → A) → A
  | 0, _ => 0
  | n+1, f => smallSum n f + f n
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private theorem smallSum_eq {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    smallSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [smallSum]
  | succ n ih => rw [smallSum, Finset.sum_range_succ, ih]
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private def tab (n : ℕ) : ℚ :=
  ([1, -1/2, 1/6, 0, -1/30, 0, 1/42, 0, -1/30, 0, 5/66, 0, -691/2730, 0,
    7/6, 0, -3617/510, 0, 43867/798, 0, -174611/330, 0, 854513/138, 0,
    -236364091/2730, 0, 8553103/6, 0, -23749461029/870, 0] : List ℚ).getD n 0
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private theorem tab_recurrence :
    ∀ i : Fin 30, 0 < i.val →
      smallSum (i.val+1) (fun k => (Nat.fast_choose (i.val+1) k : ℚ) * tab k) = 0 := by
  decide +kernel
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private theorem tab_bernoulli (n : ℕ) (hn : n<30) : tab n = _root_.bernoulli n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · subst n
      rw [_root_.bernoulli_zero]
      decide
    have hT := tab_recurrence ⟨n,hn⟩ (by simpa using Nat.pos_of_ne_zero hz)
    change smallSum (n+1) (fun k => (Nat.fast_choose (n+1) k : ℚ) * tab k) = 0 at hT
    rw [smallSum_eq, ← Nat.choose_eq_fast_choose, Finset.sum_range_succ] at hT
    have hB := _root_.sum_bernoulli (n+1)
    rw [if_neg (by omega : n+1 ≠ 1), Finset.sum_range_succ] at hB
    have e :
        (∑ i ∈ Finset.range n, ((n+1).choose i : ℚ)*tab i) =
        ∑ i ∈ Finset.range n, ((n+1).choose i : ℚ)*_root_.bernoulli i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hlt := Finset.mem_range.mp hi
      rw [ih i hlt (by omega)]
    rw [e] at hT
    apply mul_left_cancel₀ (a := ((n+1).choose n : ℚ))
    · rw [Nat.choose_succ_self_right]
      positivity
    · exact add_left_cancel (hT.trans hB.symm)
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
noncomputable def q : ℚ[X] := X^2-X-1
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private theorem small_deg : (X+1 : ℚ[X]).degree < 2 := by
  have h : (X+1 : ℚ[X]).degree ≤ 1 :=
    degree_add_le_of_degree_le (by rw [degree_X]; exact le_rfl) (by simp)
  exact h.trans_lt (by decide)
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private theorem q_form : q = X^2-(X+1) := by unfold q; ring
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private theorem q_monic : q.Monic := by rw [q_form]; exact monic_X_pow_sub small_deg
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private theorem q_degree : q.degree = 2 := by
  rw [q_form, degree_sub_eq_left_of_degree_lt]
  · simp
  · simpa using small_deg
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private def powers : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | n+1 => ((powers n).2, (powers n).1 + (powers n).2)
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private noncomputable def pairPoly (v : ℚ × ℚ) : ℚ[X] := C v.1 + C v.2*X
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private theorem power_pair (n : ℕ) :
    AdjoinRoot.mk q (X^n) = AdjoinRoot.mk q (pairPoly (powers n)) := by
  induction n with
  | zero => simp [powers,pairPoly]
  | succ n ih =>
      rw [pow_succ,map_mul,ih,← map_mul]
      have h : pairPoly (powers n)*X =
          pairPoly (powers (n+1)) + C (powers n).2*q := by
        unfold pairPoly q
        simp only [powers, map_add]
        ring
      rw [h,map_add,map_mul,AdjoinRoot.mk_self,mul_zero,add_zero]
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private def Bcoef (n k : ℕ) : ℚ := tab (n-(k+1)) * (Nat.fast_choose n (k+1) : ℚ)
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private def pairRem (n : ℕ) : ℚ × ℚ :=
    (smallSum n (fun k => Bcoef n k * (powers (k+1)).1),
     smallSum n (fun k => Bcoef n k * (powers (k+1)).2))
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private theorem pair_map (n : ℕ) (hn : n ≤ 29) :
    AdjoinRoot.mk q (Polynomial.bernoulli n - C ((Polynomial.bernoulli n).eval 0)) =
    AdjoinRoot.mk q (pairPoly (pairRem n)) := by
  unfold pairRem pairPoly
  rw [smallSum_eq,smallSum_eq,Polynomial.bernoulli_eval_zero,Polynomial.bernoulli_def,
    Finset.sum_range_succ']
  simp only [Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,Polynomial.monomial_zero_left,
    add_sub_cancel_right]
  rw [map_sum]
  calc
    _ = ∑ k ∈ Finset.range n,
        AdjoinRoot.mk q (C (Bcoef n k * (powers (k+1)).1) +
             C (Bcoef n k * (powers (k+1)).2)*X) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkt := Finset.mem_range.mp hk
      have hc : Bcoef n k = _root_.bernoulli (n-(k+1)) * (n.choose (k+1) : ℚ) := by
        unfold Bcoef
        rw [← Nat.choose_eq_fast_choose,tab_bernoulli (n-(k+1)) (by omega)]
      rw [← hc, ← C_mul_X_pow_eq_monomial, map_mul, power_pair, ← map_mul]
      congr 1
      unfold pairPoly
      simp only [map_mul]
      ring
    _ = _ := by
      simp only [map_add,map_mul,map_sum,Finset.sum_add_distrib,Finset.sum_mul]
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private theorem pair_zero (v : ℚ × ℚ) :
    AdjoinRoot.mk q (pairPoly v) = 0 ↔ v = (0,0) := by
  constructor
  · intro h
    have hl : (pairPoly v).degree ≤ 1 := by
      unfold pairPoly
      exact degree_add_le_of_degree_le (degree_C_le.trans (by decide)) (degree_C_mul_X_le _)
    have hp : pairPoly v = 0 := by
      by_contra hp
      exact (AdjoinRoot.mk_ne_zero_of_degree_lt q_monic hp (q_degree ▸ hl.trans_lt (by decide))) h
    have e0 := congrArg (fun p : ℚ[X] => p.coeff 0) hp
    have e1 := congrArg (fun p : ℚ[X] => p.coeff 1) hp
    apply Prod.ext
    · simpa [pairPoly] using e0
    · simpa [pairPoly] using e1
  · intro h
    subst v
    simp [pairPoly]
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private theorem exact_table :
    ∀ i : Fin 30, 3 ≤ i.val → (pairRem i.val = (0,0) ↔ i.val = 10 ∨ i.val = 11) := by
  decide +kernel
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
theorem quadratic_dvd_iff (n : ℕ) (hl : 3 ≤ n) (hr : n ≤ 29) :
    (X^2-X-1 : ℚ[X]) ∣ (Polynomial.bernoulli n - C ((Polynomial.bernoulli n).eval 0)) ↔
    n = 10 ∨ n = 11 := by
  change q ∣ _ ↔ _
  rw [← AdjoinRoot.mk_eq_zero, pair_map n hr, pair_zero]
  exact exact_table ⟨n, by omega⟩ hl
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
def prefix17 (a e : ℕ) : ZMod 17 :=
  smallSum a (fun k => (k : ZMod 17)^e)
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
theorem prefix17_rows :
    ([prefix17 5 1, prefix17 5 5, prefix17 5 9, prefix17 5 13] = [10,8,4,15]) ∧
    ([prefix17 6 1, prefix17 6 5, prefix17 6 9, prefix17 6 13] = [15,5,16,1]) ∧
    ([prefix17 7 1, prefix17 7 5, prefix17 7 9, prefix17 7 13] = [4,12,10,11]) := by
  decide
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
theorem prefix17_ne_zero (a r : ℕ) (ha : 5 ≤ a ∧ a ≤ 7) (hr : r < 4) :
    prefix17 a (1+4*r) ≠ 0 := by
  have h : ∀ i : Fin 8, ∀ j : Fin 4, 5 ≤ i.val → prefix17 i.val (1+4*j.val) ≠ 0 := by
    decide
  exact h ⟨a, by omega⟩ ⟨r, hr⟩ ha.1
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
private theorem units_pow16 :
    ∀ i : Fin 17, 0 < i.val → (i.val : ZMod 17)^16 = 1 := by
  decide
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
theorem prefix17_period (a e k : ℕ) (ha : a≤17) (he : 0<e) :
    prefix17 a (e+16*k) = prefix17 a e := by
  unfold prefix17
  rw [smallSum_eq, smallSum_eq]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  by_cases h0 : j=0
  · subst j
    simp only [Nat.cast_zero, zero_pow (by omega : e+16*k ≠ 0), zero_pow (by omega : e ≠ 0)]
  · have hu := units_pow16 ⟨j,by omega⟩ (Nat.pos_of_ne_zero h0)
    change (j : ZMod 17)^16=1 at hu
    rw [pow_add,pow_mul,hu,one_pow,mul_one]
set_option maxRecDepth 16000 in set_option maxHeartbeats 10000000 in
theorem prefix17_ne_zero_mod4 (a e : ℕ) (ha : 5 ≤ a ∧ a ≤ 7) (he : e%4=1) :
    prefix17 a e ≠ 0 := by
  have hh : e%16%4=1 := by omega
  have hrep : e%16=1+4*(e%16/4) := by omega
  have hr : e%16/4<4 := by omega
  have hpow := prefix17_period a (e%16) (e/16) (by omega) (by omega)
  rw [Nat.mod_add_div e 16] at hpow
  rw [hpow,hrep]
  exact prefix17_ne_zero a _ ha hr
end H3.QuadraticFinite
end

/- Proof module: H3Hensel. -/
section
open Polynomial Finset
open scoped BigOperators
namespace H3.QuadPadic
noncomputable def quad (c : ℚ) : ℚ[X] := X^2 - X - C c
noncomputable def centeredB (n : ℕ) : ℚ[X] := Polynomial.bernoulli n - C (_root_.bernoulli n)
variable {p : ℕ} [hp : Fact p.Prime]
theorem hensel_dvd_prefix (h3 : 3 ≤ p) {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (c : ℚ) (hc : ‖(c : ℚ_[p])‖ ≤ 1) (a : ℕ) (ha : 1 ≤ a)
    (hzero : ‖(a : ℚ_[p])^2 - (a : ℚ_[p]) - (c : ℚ_[p])‖ < 1)
    (hunit : ¬ p ∣ 2*a-1)
    (hdiv : quad c ∣ centeredB n) :
    p ∣ ∑ j ∈ range a, j^(n-1) := by
  let ci : ℤ_[p] := ⟨(c : ℚ_[p]), hc⟩
  let F : Polynomial ℤ_[p] := X^2-X-C ci
  have hF (x : ℤ_[p]) :
      (F.aeval x : ℚ_[p]) = (x : ℚ_[p])^2 - (x : ℚ_[p]) - (c : ℚ_[p]) := by
    simp [F]
    rfl
  have hF' :
      (F.derivative.aeval (a : ℤ_[p]) : ℚ_[p]) = ((2*a-1 : ℕ) : ℚ_[p]) := by
    rw [Nat.cast_sub (show 1 ≤ 2*a by omega)]
    norm_num [F]
    exact Or.inl (PadicInt.coe_natCast (p := p) 2)
  have hD : ‖F.derivative.aeval (a : ℤ_[p])‖ = 1 := by
    rw [PadicInt.norm_def, hF']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hunit)
  have hS : ‖F.aeval (a : ℤ_[p])‖ < ‖F.derivative.aeval (a : ℤ_[p])‖^2 := by
    rw [hD, one_pow, PadicInt.norm_def, hF]
    simpa using hzero
  obtain ⟨x, hx, hxlo, _, _⟩ := hensels_lemma hS
  rw [hD, PadicInt.norm_def] at hxlo
  let z : ℚ_[p] := (x : ℚ_[p]) - (a : ℚ_[p])
  have hzlt : ‖z‖ < 1 := by simpa [z] using hxlo
  have hz : ‖z‖ ≤ ‖(p : ℚ_[p])‖ := by
    rw [Padic.norm_p]
    have hh := (Padic.norm_le_pow_iff_norm_lt_pow_add_one z (-1)).mpr (by simpa using hzlt)
    simpa using hh
  have hxa : z + (a : ℚ_[p]) = (x : ℚ_[p]) := by simp [z]
  have hQ : (quad c).aeval (x : ℚ_[p]) = 0 := by
    have hu := hF x
    rw [hx] at hu
    simpa [quad] using hu.symm
  obtain ⟨R, hR⟩ := hdiv
  have hh := congrArg (fun f : ℚ[X] => f.aeval (x : ℚ_[p])) hR
  have hroot : evalB n (z + (a : ℚ_[p])) = (_root_.bernoulli n : ℚ_[p]) := by
    rw [hxa, ← sub_eq_zero]
    simpa [hQ, evalB, centeredB] using hh
  exact dvd_prefix_of_eq_bernoulli h3 hn he a hz hroot
theorem hensel_dvd_prefix_frac (h3 : 3 ≤ p) {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (k : ℤ) (b a : ℕ) (ha : 1 ≤ a) (hb : ¬ p ∣ b)
    (hzero : (p : ℤ) ∣ (b : ℤ) * ((a : ℤ)^2 - (a : ℤ)) - k)
    (hunit : ¬ p ∣ 2*a-1)
    (hdiv : quad ((k : ℚ) / b) ∣ centeredB n) :
    p ∣ ∑ j ∈ range a, j^(n-1) := by
  have hbn : ‖(b : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hb)
  have hb0 : (b : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [hbn]; norm_num)
  have hc : ‖(((k : ℚ) / b : ℚ) : ℚ_[p])‖ ≤ 1 := by
    push_cast
    rw [norm_div, hbn, div_one]
    exact Padic.norm_int_le_one k
  refine hensel_dvd_prefix h3 hn he ((k : ℚ) / b) hc a ha ?_ hunit hdiv
  have e : (a : ℚ_[p])^2 - (a : ℚ_[p]) - (((k : ℚ) / b : ℚ) : ℚ_[p]) =
      (((b : ℤ)*((a : ℤ)^2-(a : ℤ))-k : ℤ) : ℚ_[p]) / (b : ℚ_[p]) := by
    push_cast
    field_simp
  rw [e, norm_div, hbn, div_one]
  exact Padic.norm_intCast_lt_one_iff.mpr hzero
theorem not_dvd_quad_of_prime_dvd_num_sub_two (h5 : 5 ≤ p) {n : ℕ}
    (hn : 4 ≤ n) (he : Even n) (c : ℚ)
    (hnum : (p : ℤ) ∣ (c-2).num) (hden : ¬ p ∣ (c-2).den) :
    ¬ quad c ∣ centeredB n := by
  intro h
  let r := c-2
  let b := r.den
  let k := r.num + 2*(b : ℤ)
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have hc : c = (k : ℚ) / b := by
    dsimp [k]
    push_cast
    rw [add_div, mul_div_assoc, div_self hb0, mul_one]
    change c = (r.num : ℚ) / r.den + 2
    rw [Rat.num_div_den]
    dsimp only [r]
    ring
  have hzero : (p : ℤ) ∣ (b : ℤ) * ((2 : ℤ)^2-2) - k := by
    have e : (b : ℤ) * ((2 : ℤ)^2-2) - k = -(c-2).num := by
      dsimp [k, r, b]
      ring
    rw [e]
    exact dvd_neg.mpr hnum
  have hunit : ¬ p ∣ 2*2-1 := fun hd => by
    have ht := Nat.le_of_dvd (by decide : 0 < 2*2-1) hd
    omega
  have hd := hensel_dvd_prefix_frac (p := p) (by omega) hn he k b 2 (by decide)
    hden hzero hunit (hc ▸ h)
  have hend : p ∣ 1 := by
    simpa [Finset.sum_range_succ, show n-1 ≠ 0 by omega] using hd
  exact hp.out.ne_one (Nat.dvd_one.mp hend)
private theorem prefix17_eq_sum (a e : ℕ) :
    H3.QuadraticFinite.prefix17 a e = ∑ j ∈ range a, (j : ZMod 17)^e := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change H3.QuadraticFinite.prefix17 a e + (a : ZMod 17)^e = _
    rw [Finset.sum_range_succ, ih]
private theorem not_dvd_prefix17 (a e : ℕ) (ha : 5 ≤ a ∧ a ≤ 7) (he : e%4=1) :
    ¬ 17 ∣ ∑ j ∈ range a, j^e := by
  intro h
  obtain ⟨k, hk⟩ := h
  have hz : ((∑ j ∈ range a, j^e : ℕ) : ZMod 17) = 0 := by
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  push_cast at hz
  rw [← prefix17_eq_sum] at hz
  exact H3.QuadraticFinite.prefix17_ne_zero_mod4 a e ha he hz
theorem not_dvd_candidates17 {n : ℕ} (hn : 4 ≤ n) (hn4 : n%4=2) (c : ℚ)
    (hc : c=3 ∨ c=5/3 ∨ c=7/3) : ¬ quad c ∣ centeredB n := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have he : Even n := Nat.even_iff.mpr (by omega)
  have hmod : (n-1)%4=1 := by omega
  rcases hc with hc | hc | hc
  · subst c
    intro h
    have hd : (17 : ℕ) ∣ ∑ j ∈ range 5, j^(n-1) := by
      apply hensel_dvd_prefix_frac (p := 17) (by decide) hn he 3 1 5
        (by decide) (by decide) (by decide) (by decide)
      simpa using h
    exact not_dvd_prefix17 5 _ (by decide) hmod hd
  · subst c
    intro h
    have hd : (17 : ℕ) ∣ ∑ j ∈ range 6, j^(n-1) :=
      hensel_dvd_prefix_frac (p := 17) (by decide) hn he 5 3 6
        (by decide) (by decide) (by decide) (by decide) h
    exact not_dvd_prefix17 6 _ (by decide) hmod hd
  · subst c
    intro h
    have hd : (17 : ℕ) ∣ ∑ j ∈ range 7, j^(n-1) :=
      hensel_dvd_prefix_frac (p := 17) (by decide) hn he 7 3 7
        (by decide) (by decide) (by decide) (by decide) h
    exact not_dvd_prefix17 7 _ (by decide) hmod hd
end H3.QuadPadic
end

/- Proof module: H3Trace. -/
section
open Finset
open scoped BigOperators
namespace H3.QuadPadic
set_option maxHeartbeats 1500000 in
noncomputable def reciprocalTrace (q : ℚ) : ℕ → ℚ
  | 0 => 2
  | 1 => -q
  | j+2 => q * (reciprocalTrace q j - reciprocalTrace q (j+1))
variable {p : ℕ} [hp : Fact p.Prime]
set_option maxHeartbeats 1500000 in
private theorem norm_nat_le' (i : ℕ) : ‖(i : ℚ_[p])‖ ≤ 1 := by
  simpa using (Padic.norm_int_le_one (p := p) (i : ℤ))
set_option maxHeartbeats 1500000 in
private theorem sum_norm_lt' {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p])
    {r : ℝ} (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _)
      (max_lt_iff.mpr ⟨h i (Finset.mem_insert_self _ _),
        ih (fun j hj => h j (Finset.mem_insert_of_mem hj))⟩)
set_option maxHeartbeats 1500000 in
theorem reciprocalTrace_norm_pair (q : ℚ) {s : ℝ}
    (hqs : ‖(q : ℚ_[p])‖ ≤ s) (hs : s ≤ 1) (j : ℕ) :
    ‖(reciprocalTrace q (2*j) : ℚ_[p])‖ ≤ s^j ∧
    ‖(reciprocalTrace q (2*j+1) : ℚ_[p])‖ ≤ s^(j+1) := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hqs
  induction j with
  | zero =>
    constructor
    · simpa [reciprocalTrace] using (norm_nat_le' (p := p) 2)
    · simpa [reciprocalTrace] using hqs
  | succ j ih =>
    have hb : ‖(reciprocalTrace q (2*j+2) : ℚ_[p])‖ ≤ s^(j+1) := by
      rw [reciprocalTrace]
      push_cast
      rw [norm_mul, sub_eq_add_neg]
      have hmax : ‖(reciprocalTrace q (2*j) : ℚ_[p]) +
          -(reciprocalTrace q (2*j+1) : ℚ_[p])‖ ≤ s^j := by
        apply (Padic.nonarchimedean _ _).trans
        rw [norm_neg]
        refine max_le ih.1 (ih.2.trans ?_)
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hs0 _) hs
      rw [pow_succ]
      exact (mul_le_mul hqs hmax (norm_nonneg _) hs0).trans_eq (mul_comm _ _)
    have hd : ‖(reciprocalTrace q (2*j+3) : ℚ_[p])‖ ≤ s^(j+1+1) := by
      rw [show 2*j+3=(2*j+1)+2 by omega, reciprocalTrace]
      push_cast
      rw [norm_mul, sub_eq_add_neg]
      have hmax : ‖(reciprocalTrace q (2*j+1) : ℚ_[p]) +
          -(reciprocalTrace q (2*j+1+1) : ℚ_[p])‖ ≤ s^(j+1) := by
        apply (Padic.nonarchimedean _ _).trans
        rw [norm_neg]
        exact max_le ih.2 (by simpa [Nat.add_assoc] using hb)
      rw [pow_succ]
      exact (mul_le_mul hqs hmax (norm_nonneg _) hs0).trans_eq (mul_comm _ _)
    exact ⟨by simpa [mul_add] using hb, by simpa [mul_add, Nat.add_assoc] using hd⟩
set_option maxHeartbeats 1500000 in
private theorem bernoulli_norm_le_inv_prime (j : ℕ) :
    ‖(bernoulli j : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖⁻¹ := by
  have hp0 : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [← one_div, le_div_iff₀ hp0, mul_comm, ← norm_mul]
  exact bernoulli_scaled_norm_le_one j
set_option maxHeartbeats 1500000 in
private theorem bernoulli_one_norm (h3 : 3 ≤ p) :
    ‖(bernoulli 1 : ℚ_[p])‖ = 1 := by
  have hd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  rw [bernoulli_one]
  push_cast
  rw [norm_div, norm_neg, norm_one]
  have ht := (Padic.norm_natCast_eq_one_iff (n := 2)).mpr (hp.out.coprime_iff_not_dvd.mpr hd)
  norm_num at ht ⊢
  simp [ht]
set_option maxHeartbeats 1500000 in
private theorem bernoulli_two_norm (h5 : 5 ≤ p) :
    ‖(bernoulli 2 : ℚ_[p])‖ = 1 := by
  have hd : ¬ p ∣ 6 := fun h => by
    change p ∣ 2*3 at h
    rcases hp.out.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
  rw [bernoulli_two]
  push_cast
  rw [norm_inv]
  have ht := (Padic.norm_natCast_eq_one_iff (n := 6)).mpr (hp.out.coprime_iff_not_dvd.mpr hd)
  norm_num at ht ⊢
  simp [ht]
set_option maxHeartbeats 1500000 in
theorem trace_equation_false (h3 : 3 ≤ p) (m : ℕ) (q : ℚ)
    (hsmall : (5 ≤ p ∧ ‖(q : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖) ∨
      ‖(q : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖^2)
    (hEq : (2 : ℚ) + ∑ j ∈ Icc 1 m,
        (m.choose j : ℚ) * bernoulli j * reciprocalTrace q j = 0) :
    False := by
  let r : ℝ := ‖(p : ℚ_[p])‖
  have hr0 : 0 < r := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hr1 : r < 1 := Padic.norm_p_lt_one
  have hrsq : r^2 ≤ r := by rw [pow_two]; exact mul_le_of_le_one_right hr0.le hr1.le
  have hqr : ‖(q : ℚ_[p])‖ ≤ r := hsmall.elim And.right (·.trans hrsq)
  let f := fun j : ℕ => (m.choose j : ℚ_[p]) * (bernoulli j : ℚ_[p]) *
      (reciprocalTrace q j : ℚ_[p])
  have ht : ∀ j ∈ Icc 1 m, ‖f j‖ < 1 := by
    intro j hj
    have hj0 := (mem_Icc.mp hj).1
    dsimp [f]
    rw [norm_mul, norm_mul, mul_assoc]
    refine mul_lt_one_of_nonneg_of_lt_one_right (norm_nat_le' _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    by_cases hJ1 : j = 1
    · subst j
      rw [bernoulli_one_norm h3, one_mul, reciprocalTrace]
      push_cast
      rw [norm_neg]
      exact hqr.trans_lt hr1
    · by_cases hJ : Even j
      · obtain ⟨k, hk⟩ := hJ
        have hk0 : 1 ≤ k := by omega
        have e : j = 2*k := by omega
        rw [e]
        rcases hsmall with ⟨hp5, _⟩ | hsq
        · by_cases hk1 : k=1
          · subst k
            rw [bernoulli_two_norm hp5, one_mul]
            exact ((reciprocalTrace_norm_pair q hqr hr1.le 1).1).trans_lt (by simpa using hr1)
          · have hn := (reciprocalTrace_norm_pair q hqr hr1.le k).1.trans
                (pow_le_pow_of_le_one hr0.le hr1.le (show 2 ≤ k by omega))
            have hm := mul_le_mul (bernoulli_norm_le_inv_prime (p := p) (2*k)) hn
                (norm_nonneg _) (inv_nonneg.mpr hr0.le)
            change _ ≤ r⁻¹ * r^2 at hm
            have eq : r⁻¹ * r^2 = r := by field_simp
            rw [eq] at hm
            exact hm.trans_lt hr1
        · have hs1 : r^2 ≤ 1 := hrsq.trans hr1.le
          have hn := (reciprocalTrace_norm_pair q hsq hs1 k).1.trans
              (pow_le_pow_of_le_one (sq_nonneg r) hs1 hk0)
          have hm := mul_le_mul (bernoulli_norm_le_inv_prime (p := p) (2*k)) hn
              (norm_nonneg _) (inv_nonneg.mpr hr0.le)
          change _ ≤ r⁻¹ * (r^2)^1 at hm
          have eq : r⁻¹ * (r^2)^1 = r := by field_simp
          rw [eq] at hm
          exact hm.trans_lt hr1
      · rw [bernoulli_eq_zero_of_odd (Nat.not_even_iff_odd.mp hJ) (by omega)]
        simp
  have hS := sum_norm_lt' _ f zero_lt_one ht
  have hneg : ∑ j ∈ Icc 1 m, f j = -(2 : ℚ_[p]) := by
    have hh := congrArg (fun q : ℚ => (q : ℚ_[p])) hEq
    push_cast at hh
    exact eq_neg_of_add_eq_zero_left (by simpa [f, add_comm] using hh)
  rw [hneg, norm_neg] at hS
  have hpnd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hN := (Padic.norm_natCast_eq_one_iff (n := 2)).mpr
      (hp.out.coprime_iff_not_dvd.mpr hpnd)
  norm_num at hN
  rw [hN] at hS
  exact (lt_irrefl 1) hS
set_option maxHeartbeats 1500000 in
private theorem inverse_rat_norm_le_of_dvd_den (c : ℚ) (k : ℕ) (hk : 0 < k)
    (hd : p^k ∣ c.den) :
    ‖(c⁻¹ : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖^k := by
  have hpd : p ∣ c.den := (dvd_pow_self p (by omega : k ≠ 0)).trans hd
  have hpnum : p.Coprime c.num.natAbs := c.reduced.symm.of_dvd_left hpd
  have hn : ‖(c.num : ℚ_[p])‖ = 1 := by
    rw [← norm_natAbs (α := ℚ_[p])]
    exact Padic.norm_natCast_eq_one_iff.mpr hpnum
  have hc : (c : ℚ_[p]) = (c.num : ℚ_[p]) / (c.den : ℚ_[p]) := by
    have h := congrArg (fun q : ℚ => (q : ℚ_[p])) c.num_div_den
    push_cast at h
    exact h.symm
  have vv :
      ‖((c.den : ℕ) : ℚ_[p])‖ ≤ (p : ℝ)^(-k : ℤ) := by
    apply (Padic.norm_int_le_pow_iff_dvd (p := p) (c.den : ℤ) k).mpr
    exact_mod_cast hd
  rw [hc, inv_div, norm_div, hn, div_one, ← norm_pow, Padic.norm_p_pow]
  exact vv
set_option maxHeartbeats 1500000 in
theorem den_eq_one_or_three_of_trace (c : ℚ) (m : ℕ) (h2 : ¬ 2 ∣ c.den)
    (hEq : (2 : ℚ) + ∑ j ∈ Icc 1 m,
        (m.choose j : ℚ) * bernoulli j * reciprocalTrace c⁻¹ j = 0) :
    c.den = 1 ∨ c.den = 3 := by
  have prime_only (l : ℕ) (hl : l.Prime) (hd : l ∣ c.den) : l = 3 := by
    let : Fact l.Prime := ⟨hl⟩
    have h2' : l ≠ 2 := by intro h; subst l; exact h2 hd
    have hl2 := hl.two_le
    by_contra hn
    have hl5 : 5 ≤ l := by
      have h4 : l ≠ 4 := by intro h; subst l; exact (by decide : ¬ Nat.Prime 4) hl
      omega
    have hb := inverse_rat_norm_le_of_dvd_den (p := l) c 1 (by decide) (by simpa using hd)
    exact trace_equation_false (p := l) (by omega) m c⁻¹ (Or.inl ⟨hl5, by simpa using hb⟩) hEq
  have not9 : ¬ 9 ∣ c.den := by
    intro hd
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hb := inverse_rat_norm_le_of_dvd_den (p := 3) c 2 (by decide) (by simpa using hd)
    exact trace_equation_false (p := 3) (by decide) m c⁻¹ (Or.inr (by simpa using hb)) hEq
  by_cases h : c.den=1
  · exact Or.inl h
  obtain ⟨l, hl, hd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp h
  have h3 := prime_only l hl hd
  subst l
  obtain ⟨x, hx⟩ := hd
  have hx1 : x=1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro j hj hdiv
    have hddd : j ∣ c.den := by
      rw [hx]
      exact dvd_mul_of_dvd_right hdiv _
    have hj3 := prime_only j hj hddd
    subst j
    obtain ⟨y, hy⟩ := hdiv
    apply not9
    rw [hx, hy]
    exact ⟨y, by ring⟩
  right
  simpa [hx1] using hx
section AlgebraicTrace
open Polynomial
set_option maxHeartbeats 1500000 in
private theorem quad_degree (c : ℚ) : (quad c).degree = 2 := by
  unfold quad
  have h1 : ((X^2-X : ℚ[X])).degree = 2 := by
    have hi : (X : ℚ[X]).degree < (X^2 : ℚ[X]).degree := by
      rw [degree_X, degree_X_pow]
      decide
    rw [degree_sub_eq_left_of_degree_lt hi, degree_X_pow]
    rfl
  have ho : (C c : ℚ[X]).degree < (X^2-X : ℚ[X]).degree := by
    rw [h1]
    exact lt_of_le_of_lt degree_C_le (by decide : (0 : WithBot ℕ) < 2)
  rw [degree_sub_eq_left_of_degree_lt ho, h1]
set_option maxHeartbeats 1500000 in
private theorem inverse_bernoulli_sum {A : Type*} [CommRing A] [Algebra ℚ A]
    (m : ℕ) (x u : A) (hx : x*u=1) (hB : (Polynomial.bernoulli m).aeval x=0) :
    (∑ j ∈ range (m+1), algebraMap ℚ A ((m.choose j : ℚ) * _root_.bernoulli j) * u^j) = 0 := by
  have hb : (∑ j ∈ range (m+1), algebraMap ℚ A ((m.choose j : ℚ) * _root_.bernoulli j) *
      x^(m-j)) = 0 := by
    simpa only [Polynomial.bernoulli, map_sum, Polynomial.aeval_monomial, mul_comm] using hB
  have hs := congrArg (fun z : A => z*u^m) hb
  change ((∑ j ∈ range (m+1), algebraMap ℚ A ((m.choose j : ℚ) * _root_.bernoulli j) *
      x^(m-j)) * u^m) = 0*u^m at hs
  rw [Finset.sum_mul, zero_mul] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
  have hu : x^(m-j)*u^m = u^j := by
    have hm : u^m = u^(m-j)*u^j := by rw [← pow_add, Nat.sub_add_cancel hjm]
    rw [hm, ← mul_assoc, ← mul_pow, hx, one_pow, one_mul]
  rw [mul_assoc, hu]
set_option maxHeartbeats 1500000 in
private theorem reciprocalTrace_map {A : Type*} [CommRing A] [Algebra ℚ A]
    (q : ℚ) (u v : A) (hs : u+v=-(algebraMap ℚ A q)) (hp : u*v=-(algebraMap ℚ A q))
    (j : ℕ) :
    algebraMap ℚ A (reciprocalTrace q j) = u^j+v^j := by
  have hu2 : u^2 = (algebraMap ℚ A q)*(1-u) := calc
    _ = u*(u+v)-u*v := by ring
    _ = _ := by rw [hs, hp]; ring
  have hv2 : v^2 = (algebraMap ℚ A q)*(1-v) := calc
    _ = v*(u+v)-u*v := by ring
    _ = _ := by rw [hs, hp]; ring
  induction j using Nat.twoStepInduction with
  | zero =>
    change (algebraMap ℚ A) ((2:ℕ):ℚ) = _
    rw [map_natCast]; simp [one_add_one_eq_two]
  | one => simpa [reciprocalTrace] using hs.symm
  | more j ih0 ih1 =>
    rw [reciprocalTrace, map_mul, map_sub, ih0, ih1, pow_add u j 2, pow_add v j 2, hu2, hv2]
    simp only [pow_succ]
    ring
set_option maxHeartbeats 1500000 in
theorem reciprocal_trace_eq_of_dvd {m : ℕ} (hm : 1 < m) (hmOdd : Odd m)
    {c : ℚ} (hc : c ≠ 0) (hdiv : quad c ∣ centeredB m) :
    (2 : ℚ) + ∑ j ∈ Icc 1 m, (m.choose j : ℚ) * _root_.bernoulli j *
      reciprocalTrace c⁻¹ j = 0 := by
  let F := quad c
  let A := AdjoinRoot F
  let : Nontrivial A := AdjoinRoot.nontrivial F (by change (quad c).degree ≠ 0; rw [quad_degree]; decide)
  let a : A := AdjoinRoot.root F
  let b : A := 1-a
  let q : ℚ := c⁻¹
  let u : A := -(algebraMap ℚ A q)*b
  let v : A := -(algebraMap ℚ A q)*a
  have ha0 : F.aeval a = 0 := by
    change (Polynomial.aeval (AdjoinRoot.root F)) F = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hpoly (z : A) : F.aeval z = z^2 - z - algebraMap ℚ A c := by
    simp [F, quad]
  have ha1 := ha0
  rw [hpoly] at ha1
  have hab : a*b = -(algebraMap ℚ A c) := by
    dsimp [b]
    linear_combination -ha1
  have hb0 : F.aeval b = 0 := by
    rw [hpoly]
    dsimp [b]
    linear_combination ha1
  have hqc : (algebraMap ℚ A q)*(algebraMap ℚ A c)=1 := by
    rw [← map_mul, show q*c=1 from inv_mul_cancel₀ hc, map_one]
  have hau : a*u=1 := calc
    _ = -(algebraMap ℚ A q)*(a*b) := by dsimp [u]; ring
    _ = (algebraMap ℚ A q)*(algebraMap ℚ A c) := by rw [hab]; ring
    _ = _ := hqc
  have hbv : b*v=1 := calc
    _ = a*u := by dsimp [u,v]; ring
    _ = _ := hau
  have huvsum : u+v=-(algebraMap ℚ A q) := by dsimp [u,v,b]; ring
  have huvprod : u*v=-(algebraMap ℚ A q) := calc
    _ = (algebraMap ℚ A q)*(algebraMap ℚ A q)*(a*b) := by dsimp [u,v]; ring
    _ = _ := by rw [hab]; linear_combination -(algebraMap ℚ A q)*hqc
  have hB (z : A) (hz : F.aeval z=0) : (Polynomial.bernoulli m).aeval z=0 := by
    have h := map_dvd (Polynomial.aeval z) (show F ∣ centeredB m by exact hdiv)
    rw [hz, zero_dvd_iff] at h
    simpa [centeredB, bernoulli_eq_zero_of_odd hmOdd hm] using h
  have hsa := inverse_bernoulli_sum m a u hau (hB a ha0)
  have hsb := inverse_bernoulli_sum m b v hbv (hB b hb0)
  have H : ∑ j ∈ range (m+1),
      ((m.choose j : ℚ) * _root_.bernoulli j * reciprocalTrace q j) = 0 := by
    apply (algebraMap ℚ A).injective
    rw [map_sum, map_zero]
    simp_rw [map_mul, reciprocalTrace_map q u v huvsum huvprod, ← map_mul, mul_add,
      Finset.sum_add_distrib, hsa, hsb, add_zero]
  have e : Icc 1 m = Ico 1 (m+1) := by ext j; simp
  rw [Finset.sum_range_succ'] at H
  rw [e, Finset.sum_Ico_eq_sum_range]
  rw [show m+1-1=m by omega]
  simpa [q, _root_.bernoulli_zero, reciprocalTrace, add_comm] using H
set_option maxHeartbeats 1500000 in
theorem den_eq_one_or_three_of_quad_dvd {m : ℕ} (hm : 1 < m) (hmOdd : Odd m)
    {c : ℚ} (h2 : ¬ 2 ∣ c.den) (hdiv : quad c ∣ centeredB m) :
    c.den = 1 ∨ c.den = 3 := by
  by_cases hc : c=0
  · subst c
    exact Or.inl (by decide)
  · exact den_eq_one_or_three_of_trace c m h2 (reciprocal_trace_eq_of_dvd hm hmOdd hc hdiv)
end AlgebraicTrace
end H3.QuadPadic
end

/- Proof module: H3QuadraticArithmetic. -/
section
namespace H3.QuadraticArithmetic
theorem signed_unit (z : ℤ)
    (h2 : ¬ (2 : ℤ) ∣ z) (h3 : ¬ (3 : ℤ) ∣ z)
    (hp0 : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (p : ℤ) ∣ z) :
    z = 1 ∨ z = -1 := by
  have hz : z.natAbs = 1 := by
    by_contra hz'
    let p := z.natAbs.minFac
    have hp : p.Prime := Nat.minFac_prime hz'
    have hd : (p : ℤ) ∣ z := Int.natCast_dvd.mpr (Nat.minFac_dvd z.natAbs)
    have hp2 : p ≠ 2 := by
      intro e
      rw [e] at hd
      exact h2 hd
    have hp3 : p ≠ 3 := by
      intro e
      rw [e] at hd
      exact h3 hd
    have hp4 : p ≠ 4 := by
      intro e
      rw [e] at hp
      exact (by decide : ¬ Nat.Prime 4) hp
    have htwo := hp.two_le
    exact hp0 p hp (by omega) hd
  rcases Int.natAbs_eq z with h | h <;> omega
theorem classify (c : ℚ) (hden : c.den = 1 ∨ c.den = 3) (hodd : Odd c.num)
    (hmod : c.den = 1 → c.num % 3 ≠ 2)
    (hprime : ∀ p : ℕ, p.Prime → 5 ≤ p →
      ¬ (↑p : ℤ) ∣ c.num - 2 * (c.den : ℤ)) :
    c = 1 ∨ c = 3 ∨ c = 5/3 ∨ c = 7/3 := by
  let z : ℤ := c.num - 2 * (c.den : ℤ)
  have h2 : ¬ (2 : ℤ) ∣ z := by
    obtain ⟨k,hk⟩ := hodd
    rintro ⟨l,hl⟩
    dsimp [z] at hl
    omega
  have h3 : ¬ (3 : ℤ) ∣ z := by
    intro hz
    rcases hden with hden1 | hden3
    · obtain ⟨l,hl⟩ := hz
      apply hmod hden1
      dsimp [z] at hl
      rw [hden1] at hl
      omega
    · have hc : Nat.Coprime 3 c.num.natAbs := by simpa only [hden3] using c.reduced.symm
      have hnd : ¬ (3 : ℤ) ∣ c.num := by
        intro hd
        exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hc)
          (Int.natCast_dvd.mp hd)
      apply hnd
      obtain ⟨l,hl⟩ := hz
      refine ⟨l+2,?_⟩
      dsimp [z] at hl
      rw [hden3] at hl
      omega
  have h := signed_unit z h2 h3 hprime
  rcases hden with hd | hd
  · rcases h with hz | hz
    · right; left
      have hn : c.num = 3 := by dsimp [z] at hz; rw [hd] at hz; omega
      rw [← Rat.num_div_den c,hn,hd]
      norm_num
    · left
      have hn : c.num = 1 := by dsimp [z] at hz; rw [hd] at hz; omega
      rw [← Rat.num_div_den c,hn,hd]
      norm_num
  · rcases h with hz | hz
    · right; right; right
      have hn : c.num = 7 := by dsimp [z] at hz; rw [hd] at hz; omega
      rw [← Rat.num_div_den c,hn,hd]
      norm_num
    · right; right; left
      have hn : c.num = 5 := by dsimp [z] at hz; rw [hd] at hz; omega
      rw [← Rat.num_div_den c,hn,hd]
      norm_num
theorem sub_two_parts (c : ℚ) :
    (c-2).den = c.den ∧ (c-2).num = c.num - 2 * (c.den : ℤ) := by
  have hd : (c-2).den=c.den := Rat.sub_ofNat_den c 2
  refine ⟨hd,?_⟩
  have hnon : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  have hquot : ((c-2).num:ℚ)/(c.den:ℚ)=c-2 := by
    rw [← hd,Rat.num_div_den]
  have hnum : c*(c.den:ℚ)=(c.num:ℚ) :=
    ((div_eq_iff hnon).mp (Rat.num_div_den c)).symm
  have hc : ((c-2).num:ℚ) = (c.num:ℚ)-2*(c.den:ℚ) := calc
    _ = (c-2)*(c.den:ℚ) := (div_eq_iff hnon).mp hquot
    _ = _ := by rw [sub_mul,hnum]
  exact_mod_cast hc
end H3.QuadraticArithmetic
end

/- Proof module: H3Midpoint. -/
section
open Polynomial Finset
open scoped BigOperators
namespace H3.QuadPadic
set_option maxHeartbeats 1500000 in
private theorem hasse_bernoulli (m k : ℕ) :
    hasseDeriv k (Polynomial.bernoulli m) = C (m.choose k : ℚ) * Polynomial.bernoulli (m-k) := by
  ext j
  rw [hasseDeriv_coeff, coeff_C_mul, coeff_bernoulli, coeff_bernoulli]
  by_cases hkm : k ≤ m
  · by_cases hj : j+k ≤ m
    · have hj' : j ≤ m-k := by omega
      rw [if_pos hj, if_pos hj', show m-(j+k)=m-k-j by omega]
      have he := Nat.choose_mul (n := m) (k := j+k) (s := k) (by omega)
      rw [show j+k-k=j by omega] at he
      have hh := congrArg (fun z : ℕ => (z : ℚ)) he
      push_cast at hh
      linear_combination (_root_.bernoulli (m-k-j))*hh
    · rw [if_neg hj, if_neg (show ¬ j≤m-k by omega), mul_zero, mul_zero]
  · have hk' : m < k := by omega
    rw [Nat.choose_eq_zero_of_lt hk', if_neg (show ¬ j+k≤m by omega)]
    simp
set_option maxHeartbeats 1500000 in
private theorem taylor_bernoulli_sum (m : ℕ) (r : ℚ) :
    (Polynomial.bernoulli m).taylor r =
      ∑ j ∈ range (m+1), monomial j ((m.choose j : ℚ) * (Polynomial.bernoulli (m-j)).eval r) := by
  classical
  ext j
  rw [taylor_coeff, hasse_bernoulli, eval_mul, eval_C, finsetSum_coeff]
  by_cases hj : j ≤ m
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k hk hkj
      simp [coeff_monomial, hkj]
    · intro hn
      exfalso
      apply hn
      exact Finset.mem_range.mpr (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < j), Nat.cast_zero, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hne : j ≠ k := by omega
    simp [coeff_monomial, Ne.symm hne]
set_option maxHeartbeats 1500000 in
private noncomputable def halfB (k : ℕ) : ℚ :=
  (Polynomial.bernoulli k).eval (1/2)
set_option maxHeartbeats 1500000 in
private theorem halfB_eq (k : ℕ) :
    halfB k = (2 / (2 : ℚ)^k - 1) * _root_.bernoulli k := by
  have h := bernoulliFun_eval_half k
  unfold bernoulliFun at h
  rw [← eval₂_eq_eval_map] at h
  have hc : (2 : ℝ)⁻¹ = algebraMap ℚ ℝ ((1 : ℚ)/2) := by norm_num
  rw [hc, eval₂_hom] at h
  change ((halfB k : ℚ) : ℝ) = _ at h
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact h
set_option maxHeartbeats 1500000 in
private theorem halfB_odd_eq_zero {k : ℕ} (hk : Odd k) : halfB k=0 := by
  rw [halfB_eq]
  by_cases h : k=1
  · subst k
    norm_num
  · rw [bernoulli_eq_zero_of_odd hk (by
      obtain ⟨i, hi⟩ := hk
      omega), mul_zero]
set_option maxHeartbeats 1500000 in
private theorem midpoint_odd_sum_zero {m : ℕ} (hm : 1 < m) (hmOdd : Odd m)
    {c : ℚ} (hd : c+1/4 ≠ 0) (hdiv : quad c ∣ centeredB m) :
    ∑ j ∈ (range (m+1)).filter Odd,
      (m.choose j : ℚ) * halfB (m-j) * (c+1/4)^((j-1)/2) = 0 := by
  classical
  let F := quad c
  let A := AdjoinRoot F
  have hcf : F.coeff 2 = 1 := by simp [F, quad, Polynomial.coeff_X]
  have hdeg : F.degree ≠ 0 := by
    intro h
    have hz : F.coeff 2 = 0 := coeff_eq_zero_of_degree_lt (by rw [h]; decide)
    rw [hcf] at hz
    exact one_ne_zero hz
  let : Nontrivial A := AdjoinRoot.nontrivial F hdeg
  let a : A := AdjoinRoot.root F
  let z : A := a - algebraMap ℚ A (1/2)
  let d : ℚ := c+1/4
  have ha0 : F.aeval a=0 := by
    change (Polynomial.aeval (AdjoinRoot.root F)) F = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have ha1 : a^2-a-algebraMap ℚ A c=0 := by
    simpa [F, quad] using ha0
  have hhalf1 : algebraMap ℚ A (1/2) + algebraMap ℚ A (1/2) = 1 := by
    rw [← map_add]
    norm_num
  have hhalf2 : (algebraMap ℚ A (1/2))^2 = algebraMap ℚ A (1/4) := by
    rw [← map_pow]
    norm_num
  have hz2 : z^2=algebraMap ℚ A d := by
    calc
      z^2 = a^2-a+algebraMap ℚ A (1/4) := by
        dsimp [z]
        rw [← hhalf2]
        linear_combination -a*hhalf1
      _ = _ := by dsimp [d]; rw [map_add]; linear_combination ha1
  have hza : z + algebraMap ℚ A (1/2) = a := by simp [z]
  have hB : (Polynomial.bernoulli m).aeval a=0 := by
    have h := map_dvd (Polynomial.aeval a) (show F ∣ centeredB m by exact hdiv)
    rw [ha0, zero_dvd_iff] at h
    simpa [centeredB, bernoulli_eq_zero_of_odd hmOdd hm] using h
  have hTaylor : ((Polynomial.bernoulli m).taylor (1/2)).aeval z=0 := by
    rwa [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, hza]
  have hsum : ∑ j ∈ range (m+1),
      algebraMap ℚ A ((m.choose j : ℚ) * halfB (m-j)) * z^j = 0 := by
    rw [taylor_bernoulli_sum, map_sum] at hTaylor
    simpa only [aeval_monomial, halfB] using hTaylor
  have hsumOdd : ∑ j ∈ (range (m+1)).filter Odd,
      algebraMap ℚ A ((m.choose j : ℚ) * halfB (m-j)) * z^j = 0 := by
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) hsum
    intro j hj
    split_ifs with hjodd
    · rfl
    · have hEven : Even j := (Nat.not_odd_iff_even.mp hjodd)
      have hj' : j ≤ m := by have := Finset.mem_range.mp hj; omega
      have hsub := Nat.not_even_iff_odd.mp (by
        rw [Nat.even_sub hj']
        simp [hEven, Nat.not_even_iff_odd.mpr hmOdd])
      rw [halfB_odd_eq_zero hsub, mul_zero, map_zero, zero_mul]
  let s : ℚ := ∑ j ∈ (range (m+1)).filter Odd,
    (m.choose j : ℚ) * halfB (m-j) * (c+1/4)^((j-1)/2)
  have hs : z * algebraMap ℚ A s = 0 := by
    rw [show s = _ by rfl, map_sum, Finset.mul_sum, ← hsumOdd]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
    have hx : (j-1)/2 = k := by omega
    rw [hx, map_mul, map_pow, ← hz2, ← pow_mul, hk, pow_succ]
    ring
  have hzInv : (algebraMap ℚ A d⁻¹ * z) * z = 1 := by
    rw [mul_assoc, ← pow_two, hz2, ← map_mul, inv_mul_cancel₀ hd, map_one]
  have hs' := congrArg (fun w : A => (algebraMap ℚ A d⁻¹ * z) * w) hs
  change (algebraMap ℚ A d⁻¹ * z) * (z * algebraMap ℚ A s) = _ at hs'
  rw [← mul_assoc, hzInv, one_mul, mul_zero] at hs'
  change s = 0
  exact (algebraMap ℚ A).injective (hs'.trans (map_zero _).symm)
section ThreeAdic
set_option maxHeartbeats 1500000 in
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
set_option maxHeartbeats 1500000 in
private theorem norm3_lt_one : ‖(3 : ℚ_[3])‖ < 1 := by
  exact Padic.norm_p_lt_one (p := 3)
set_option maxHeartbeats 1500000 in
private theorem norm2_eq_one : ‖(2 : ℚ_[3])‖ = 1 := by
  exact (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by decide)
set_option maxHeartbeats 1500000 in
private theorem norm4_eq_one : ‖(4 : ℚ_[3])‖ = 1 := by
  exact (Padic.norm_natCast_eq_one_iff (p := 3) (n := 4)).mpr (by decide)
set_option maxHeartbeats 1500000 in
private theorem finite_sum_three_small {ι : Type*} (S : Finset ι) (f : ι → ℚ_[3])
    (h : ∀ i ∈ S, ‖f i‖ < 1) : ‖∑ i ∈ S, f i‖ < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _)
      (max_lt_iff.mpr ⟨h i (Finset.mem_insert_self _ _),
        ih (fun j hj => h j (Finset.mem_insert_of_mem hj))⟩)
set_option maxHeartbeats 1500000 in
private theorem scaled_bernoulli_three_unit {k : ℕ} (hk : 0 < k) :
    ‖(3 : ℚ_[3]) * (_root_.bernoulli (2*k) : ℚ_[3])‖=1 := by
  classical
  let S := (range (2*k+2)).filter (fun l => Nat.Prime l ∧ (l-1) ∣ 2*k)
  have h3 : 3 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨by decide, ⟨k,rfl⟩⟩⟩
  obtain ⟨a, ha⟩ := Bernoulli.vonStaudt_clausen k
  have ha' := congrArg (fun q : ℚ => (q : ℚ_[3])) ha
  push_cast at ha'
  change (a : ℚ_[3]) = (_root_.bernoulli (2*k) : ℚ_[3]) +
    ∑ l ∈ S, (1 : ℚ_[3])/l at ha'
  have hs : (3 : ℚ_[3]) * (a : ℚ_[3]) =
      (3 : ℚ_[3]) * (_root_.bernoulli (2*k) : ℚ_[3]) +
        ∑ l ∈ S, (3 : ℚ_[3])/l := by
    rw [ha', mul_add, mul_sum]
    simp only [← mul_div_assoc, mul_one]
  rw [← Finset.sum_erase_add S (fun l => (3 : ℚ_[3])/l) h3] at hs
  have h31 : (3 : ℚ_[3]) / ((3 : ℕ) : ℚ_[3])=1 := by norm_num
  rw [h31] at hs
  let v : ℚ_[3] := ∑ l ∈ S.erase 3, (3 : ℚ_[3])/l
  have hv : ‖v‖<1 := by
    apply finite_sum_three_small
    intro l hl
    obtain ⟨hl3, hlS⟩ := Finset.mem_erase.mp hl
    have hlP := (Finset.mem_filter.mp hlS).2.1
    have hd : ¬ 3 ∣ l := fun h => hl3 ((hlP.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
    rw [norm_div, Padic.norm_natCast_eq_one_iff.mpr (Nat.prime_three.coprime_iff_not_dvd.mpr hd), div_one]
    exact norm3_lt_one
  have haz : ‖(3 : ℚ_[3]) * (a : ℚ_[3])‖<1 := by
    rw [mul_comm, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (Padic.norm_int_le_one a) (norm_nonneg _) norm3_lt_one
  have hn : ‖(3 : ℚ_[3]) * (a : ℚ_[3]) - v‖<1 := by
    rw [sub_eq_add_neg]
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt_iff.mpr ⟨haz, by simpa using hv⟩)
  have hval : (3 : ℚ_[3]) * (_root_.bernoulli (2*k) : ℚ_[3]) =
      ((3 : ℚ_[3]) * (a : ℚ_[3]) - v) + (-1) := by
    dsimp [v]
    linear_combination -hs
  rw [hval, Padic.add_eq_max_of_ne, norm_neg, norm_one, max_eq_right hn.le]
  simpa using hn.ne
set_option maxHeartbeats 1500000 in
private theorem half_factor_three_norm_le (j : ℕ) :
    ‖(2 : ℚ_[3])/(2:ℚ_[3])^j-1‖≤1 := by
  rw [sub_eq_add_neg]
  apply (Padic.nonarchimedean _ _).trans
  rw [norm_neg, norm_one, norm_div, norm_pow, norm2_eq_one, one_pow, div_one, max_self]
set_option maxHeartbeats 1500000 in
private theorem half_factor_three_unit {j : ℕ} (he : Even j) :
    ‖(2 : ℚ_[3])/(2:ℚ_[3])^j-1‖=1 := by
  have hf (k : ℕ) : ‖(4 : ℚ_[3])^k-1‖<1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have eq : (4 : ℚ_[3])^(k+1)-1 = 4*((4:ℚ_[3])^k-1)+3 := by rw [pow_succ]; ring
      rw [eq]
      refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt_iff.mpr ⟨?_,norm3_lt_one⟩)
      simpa [norm_mul, norm4_eq_one] using ih
  obtain ⟨k, hk⟩ := he
  have hs : ‖(2 : ℚ_[3])^j-1‖<1 := by
    rw [hk, ← two_mul, pow_mul, show (2:ℚ_[3])^2=4 by norm_num]
    exact hf k
  have hs' : ‖(1:ℚ_[3])-(2:ℚ_[3])^j‖<1 := by rwa [norm_sub_rev]
  have ha : ‖(2:ℚ_[3])-(2:ℚ_[3])^j‖=1 := by
    have e : (2:ℚ_[3])-(2:ℚ_[3])^j = 1 + (1-(2:ℚ_[3])^j) := by ring
    rw [e, Padic.add_eq_max_of_ne, norm_one, max_eq_left hs'.le]
    simpa using (ne_of_gt hs')
  have hb : (2 : ℚ_[3])^j ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_sub_one hb, norm_div, ha, norm_pow, norm2_eq_one, one_pow, div_one]
set_option maxHeartbeats 1500000 in
private theorem scaled_half_three_norm_le (j : ℕ) :
    ‖(3 : ℚ_[3]) * (halfB j : ℚ_[3])‖ ≤ 1 := by
  rw [halfB_eq]
  push_cast
  rw [show (3 : ℚ_[3]) * _ =
    ((2 : ℚ_[3])/(2:ℚ_[3])^j-1) * (3 * (_root_.bernoulli j : ℚ_[3])) by ring, norm_mul]
  exact mul_le_one₀ (half_factor_three_norm_le j) (norm_nonneg _) (bernoulli_scaled_norm_le_one j)
set_option maxHeartbeats 1500000 in
private theorem scaled_half_three_unit {j : ℕ} (hj : 0 < j) (he : Even j) :
    ‖(3 : ℚ_[3]) * (halfB j : ℚ_[3])‖ = 1 := by
  rw [halfB_eq]
  push_cast
  rw [show (3 : ℚ_[3]) * _ =
    ((2 : ℚ_[3])/(2:ℚ_[3])^j-1) * (3 * (_root_.bernoulli j : ℚ_[3])) by ring,
    norm_mul, half_factor_three_unit he, one_mul]
  obtain ⟨k,hk⟩ := he
  rw [hk, ← two_mul]
  exact scaled_bernoulli_three_unit (by omega)
set_option maxHeartbeats 1500000 in
theorem not_dvd_integral_midpoint3 {m : ℕ} (hm : 1 < m) (hmOdd : Odd m) (hm3 : m%3=2)
    {c : ℚ} (hc : c.den=1) (hc3 : c.num%3=2) : ¬ quad c ∣ centeredB m := by
  intro hdiv
  have hi : c = (c.num : ℚ) := by
    simpa [hc] using c.num_div_den.symm
  have hd : c+1/4 ≠ 0 := by
    intro h
    have hq : (4:ℚ)*(c.num:ℚ)+1=0 := by rw [← hi]; linarith
    have hint : 4*c.num+1=0 := by exact_mod_cast hq
    omega
  have hsmall : ‖((c+1/4 : ℚ) : ℚ_[3])‖ < 1 := by
    have e : ((c+1/4 : ℚ) : ℚ_[3]) = ((4*c.num+1 : ℤ) : ℚ_[3])/4 := by
      conv_lhs => rw [hi]
      push_cast
      ring
    rw [e, norm_div, norm4_eq_one, div_one]
    exact Padic.norm_intCast_lt_one_iff.mpr (Int.dvd_iff_emod_eq_zero.mpr (by omega))
  have hEq := midpoint_odd_sum_zero hm hmOdd hd hdiv
  let S := (range (m+1)).filter Odd
  let f (j : ℕ) : ℚ_[3] :=
      (m.choose j : ℚ_[3]) * (3 * (halfB (m-j) : ℚ_[3])) * ((c+1/4 : ℚ) : ℚ_[3])^((j-1)/2)
  have hs : ∑ j ∈ S, f j = 0 := by
    have he := congrArg (fun z : ℚ => (3 : ℚ_[3])*(z : ℚ_[3])) hEq
    push_cast at he
    rw [mul_sum, mul_zero] at he
    convert he using 1
    apply sum_congr rfl
    intro j _
    dsimp [f]
    push_cast
    ring
  have hmem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩
  have hOne : ‖f 1‖=1 := by
    have hEven : Even (m-1) := (Nat.even_sub (by omega : 1 ≤ m)).mpr
      (by simp [Nat.not_even_iff_odd.mpr hmOdd])
    have hnum : ‖(m : ℚ_[3])‖=1 := Padic.norm_natCast_eq_one_iff.mpr
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega))
    dsimp [f]
    rw [Nat.choose_one_right]
    simp only [pow_zero, mul_one]
    rw [norm_mul, hnum, scaled_half_three_unit (by omega) hEven, mul_one]
  have htail : ‖∑ j ∈ S.erase 1, f j‖ < 1 := by
    apply finite_sum_three_small
    intro j hj
    obtain ⟨hjn, hjs⟩ := Finset.mem_erase.mp hj
    have hjo := (Finset.mem_filter.mp hjs).2
    have hj3 : 3 ≤ j := by obtain ⟨k,hk⟩ := hjo; omega
    have hpw : ‖((c+1/4 : ℚ) : ℚ_[3])^((j-1)/2)‖ < 1 := by
      rw [norm_pow]
      exact (pow_le_pow_of_le_one (norm_nonneg _) hsmall.le (by omega : 1 ≤ (j-1)/2)).trans_lt
        (by simpa using hsmall)
    dsimp [f]
    rw [norm_mul, norm_mul]
    refine mul_lt_one_of_nonneg_of_lt_one_right ?_ (norm_nonneg _) hpw
    apply mul_le_one₀
    · simpa using (Padic.norm_int_le_one (p := 3) (m.choose j : ℤ))
    · exact norm_nonneg _
    · exact scaled_half_three_norm_le (m-j)
  rw [← Finset.sum_erase_add S f hmem] at hs
  have hz : ∑ j ∈ S.erase 1, f j = -f 1 := eq_neg_of_add_eq_zero_left hs
  rw [hz, norm_neg, hOne] at htail
  exact (lt_irrefl 1) htail
end ThreeAdic
set_option maxHeartbeats 1500000 in
theorem quad_eq_one_of_mixed_dvd {m n : ℕ} (hm : 1 < m) (hmOdd : Odd m)
    (hm3 : m%3=2) (hn : 4 ≤ n) (hn4 : n%4=2) {c : ℚ}
    (h2 : ¬2 ∣ c.den) (hnum : Odd c.num)
    (hdivm : quad c ∣ centeredB m) (hdivn : quad c ∣ centeredB n) : c=1 := by
  have hden := den_eq_one_or_three_of_quad_dvd hm hmOdd h2 hdivm
  have hmod : c.den=1 → c.num%3≠2 := fun hi h3 =>
    not_dvd_integral_midpoint3 hm hmOdd hm3 hi h3 hdivm
  have hprime (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
      ¬ (p : ℤ) ∣ c.num-2*(c.den : ℤ) := by
    intro h
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨hdenEq, hnumEq⟩ := H3.QuadraticArithmetic.sub_two_parts c
    have hd : ¬p ∣ (c-2).den := by
      rw [hdenEq]
      rcases hden with hdc | hdc
      · simpa [hdc] using hp.ne_one
      · rw [hdc]
        intro hh
        have := Nat.le_of_dvd (by decide : 0 < 3) hh
        omega
    have hEven : Even n := Nat.even_iff.mpr (by omega)
    exact not_dvd_quad_of_prime_dvd_num_sub_two hp5 hn hEven c (hnumEq ▸ h) hd hdivn
  rcases H3.QuadraticArithmetic.classify c hden hnum hmod hprime with h | h
  · exact h
  · exact (not_dvd_candidates17 hn hn4 c h hdivn).elim
end H3.QuadPadic
end

/- Proof module: H3QuadraticFourier. -/
section
namespace H3.QuadraticFourier
open scoped Nat Real BigOperators
open Set Polynomial
theorem factorial_dominates (n : ℕ) (hn : 30 ≤ n) :
    4*8^n < (n-1)! := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h₀ : n - 1 + 1 = n := by omega
    calc
      4*8^(n+1) = (4*8^n)*8 := by rw [pow_succ, Nat.mul_assoc]
      _ < (n-1)!*8 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ (n-1)!*n := Nat.mul_le_mul_left _ (by omega)
      _ = ((n+1)-1)! := by
        rw [Nat.add_sub_cancel, ← Nat.mul_comm n, ← h₀]
        exact (Nat.factorial_succ (n-1)).symm
private theorem telescope (N : ℕ) :
    ∑ i ∈ Finset.range N, (1/((i : ℝ)+1)-1/((i : ℝ)+2)) =
      1 - 1/((N : ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    have h : (N : ℝ)+1+1 = (N : ℝ)+2 := by ring
    rw [h]
    ring
private theorem reciprocal_square_bound (i : ℕ) :
    1/((i : ℝ)+2)^2 ≤ 1/((i : ℝ)+1)-1/((i : ℝ)+2) := by
  have h1 : (0 : ℝ) < (i : ℝ)+1 := by positivity
  have h2 : (0 : ℝ) < (i : ℝ)+2 := by positivity
  have he : 1/((i : ℝ)+1)-1/((i : ℝ)+2) = 1/(((i : ℝ)+1)*((i : ℝ)+2)) := by
    field_simp [h1.ne', h2.ne']
    ring
  rw [he]
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos h1 h2) (by nlinarith)
theorem square_tail : (∑' i : ℕ, 1/((i : ℝ)+2)^2) ≤ 1 := by
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun N => ?_)
  calc
    _ ≤ ∑ i ∈ Finset.range N, (1/((i : ℝ)+1)-1/((i : ℝ)+2)) :=
      Finset.sum_le_sum (fun i _ => reciprocal_square_bound i)
    _ = 1 - 1/((N : ℝ)+1) := telescope N
    _ ≤ 1 := sub_le_self _ (by positivity)
private theorem pi_lt_four_from_zeta : π < 4 := by
  let a : ℕ → ℝ := fun n => 1/(n : ℝ)^2
  have ha : HasSum a (π^2/6) := hasSum_zeta_two
  have hsplit := ha.summable.sum_add_tsum_nat_add 2
  have he : (∑ n ∈ Finset.range 2, a n) = 1 := by norm_num [Finset.sum_range_succ,a]
  rw [he,ha.tsum_eq] at hsplit
  have htail : (∑' i : ℕ, a (i+2)) ≤ 1 := by simpa [a,Nat.cast_add] using square_tail
  nlinarith [Real.pi_pos]
private theorem inverse_pow_le_quarter_square (n : ℕ) (hn : 4 ≤ n) (i : ℕ) :
    1/((i : ℝ)+2)^n ≤ (1/4)*(1/((i : ℝ)+2)^2) := by
  let a : ℝ := (i : ℝ)+2
  have h2 : 2≤a := by dsimp [a]; exact le_add_of_nonneg_left (Nat.cast_nonneg i)
  have hp : 4*a^2 ≤ a^n := calc
    _ ≤ a^2*a^2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    _ = a^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hn
  change 1/a^n ≤ (1/4)*(1/a^2)
  calc
    _ ≤ 1/(4*a^2) := div_le_div_of_nonneg_left zero_le_one
      (by
        have ha : 0<a := by linarith
        positivity) hp
    _ = _ := by
      have ha : 0<a := by linarith
      field_simp [ha.ne']
private theorem triangle_angles (t : ℝ) (hl : 7/12<t) (hu : t<2/3) :
    Real.cos (2*π*t)<0 ∧ Real.sin (2*π*t)< -(1/2) := by
  let y := 2*π*t-π
  have hyl : π/6<y := by dsimp [y]; nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hl)]
  have hyu : y<π/3 := by dsimp [y]; nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hu)]
  have hyp : y∈Ioo (-(π/2)) (π/2) := ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hsmall : π/6 ∈ Icc (-(π/2)) (π/2) := ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hysin := Real.strictMonoOn_sin hsmall ⟨hyp.1.le,hyp.2.le⟩ hyl
  rw [Real.sin_pi_div_six] at hysin
  have hycos := Real.cos_pos_of_mem_Ioo hyp
  have he : 2*π*t=y+π := by dsimp [y]; ring
  rw [he,Real.cos_add_pi,Real.sin_add_pi]
  constructor <;> linarith
noncomputable def normalizer (n : ℕ) : ℝ := (2*π)^n / 2 / (Nat.factorial n : ℝ)
private theorem normalizer_pos (n : ℕ) : 0 < normalizer n := by
  unfold normalizer
  positivity
private theorem normalizer_small (n : ℕ) (hn : 30 ≤ n) :
    normalizer n * n < 1/4 := by
  have hp : (2*π)^n ≤ (8 : ℝ)^n :=
    pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_four_from_zeta]) _
  have hF : 4*(8 : ℝ)^n < ((n-1)! : ℝ) := by exact_mod_cast factorial_dominates n hn
  have hm : 4*(2*π)^n < ((n-1)! : ℝ) := lt_of_le_of_lt (by linarith) hF
  have hfac : (Nat.factorial n : ℝ) = (n : ℝ)*((n-1)! : ℝ) := by
    have h : n-1+1=n := by omega
    exact_mod_cast (h ▸ Nat.factorial_succ (n-1))
  have hn' : (0 : ℝ)<(n : ℝ) := by exact_mod_cast (by omega : 0<n)
  have hraw := mul_lt_mul_of_pos_left hm hn'
  unfold normalizer
  rw [div_div, div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity)).2
  rw [hfac]
  nlinarith
private theorem cos_normalized (k : ℕ) (hk : k≠0) (t : ℝ)
    (hl : 7/12<t) (hu : t<2/3) :
    1/4 ≤ normalizer (2*k)*|bernoulliFun (2*k) t-bernoulliFun (2*k) 0| := by
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  let f : ℕ → ℝ := fun j => 1/(j:ℝ)^(2*k)*(1-Real.cos (2*π*j*t))
  have hs : HasSum f ((-1:ℝ)^(k+1)*normalizer (2*k)*
      (bernoulliFun (2*k) 0-bernoulliFun (2*k) t)) := by
    have eh : f = (fun j : ℕ => 1/(j:ℝ)^(2*k)*Real.cos (2*π*j*0) -
        1/(j:ℝ)^(2*k)*Real.cos (2*π*j*t)) := by
      funext j
      dsimp [f]
      simp only [mul_zero,Real.cos_zero,mul_one]
      ring
    have ev : (-1:ℝ)^(k+1)*normalizer (2*k)*
        (bernoulliFun (2*k) 0-bernoulliFun (2*k) t) =
      (-1:ℝ)^(k+1)*(2*π)^(2*k)/2/(Nat.factorial (2*k):ℝ)*bernoulliFun (2*k) 0 -
      (-1:ℝ)^(k+1)*(2*π)^(2*k)/2/(Nat.factorial (2*k):ℝ)*bernoulliFun (2*k) t := by
      unfold normalizer
      ring
    rw [eh,ev]
    exact (hasSum_one_div_nat_pow_mul_cos hk hz).sub (hasSum_one_div_nat_pow_mul_cos hk ht)
  have hhead := hs.summable.sum_le_tsum ({1}:Finset ℕ)
    (fun j _ => (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _)) : 0≤f j))
  have hf1 : f 1 = 1-Real.cos (2*π*t) := by simp [f]
  rw [Finset.sum_singleton] at hhead
  change f 1 ≤ ∑' (i : ℕ), f i at hhead
  rw [hf1, hs.tsum_eq] at hhead
  have hq : 1/4 ≤ (-1:ℝ)^(k+1)*normalizer (2*k)*
      (bernoulliFun (2*k) 0-bernoulliFun (2*k) t) := by
    linarith [(triangle_angles t hl hu).1]
  have hq' := le_trans hq (le_abs_self _)
  simpa only [abs_mul,abs_neg_one_pow,one_mul,abs_of_pos (normalizer_pos _),abs_sub_comm] using hq'
private theorem sine_tail (n : ℕ) (hn : 4≤n) (t : ℝ)
    (h : Summable (fun j : ℕ => 1/(j:ℝ)^n*Real.sin (2*π*j*t))) :
    |∑' j : ℕ, 1/((j+2:ℕ):ℝ)^n*Real.sin (2*π*((j+2:ℕ):ℝ)*t)| ≤ 1/4 := by
  let f : ℕ → ℝ := fun j => 1/((j+2:ℕ):ℝ)^n*Real.sin (2*π*((j+2:ℕ):ℝ)*t)
  have hs : Summable f := (summable_nat_add_iff 2).2 h
  have hp (i : ℕ) : |f i| ≤ (1/4)*(1/((i:ℝ)+2)^2) := by
    have ht := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2*π*((i+2:ℕ):ℝ)*t))
      (show 0≤1/((i+2:ℕ):ℝ)^n by positivity)
    unfold f
    rw [abs_mul,abs_of_nonneg (by positivity)]
    apply (le_trans (by simpa using ht))
    simpa only [Nat.cast_add,Nat.cast_ofNat,one_div] using inverse_pow_le_quarter_square n hn i
  change |∑' j, f j| ≤ 1/4
  calc
    _ ≤ ∑' j, |f j| := by
      have hh : Summable (fun j => ‖f j‖) := by simpa only [Real.norm_eq_abs] using hs.abs
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hh
    _ ≤ _ := by
      apply Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _)
      intro N
      calc
        _ ≤ ∑ i ∈ Finset.range N, (1/4)*(1/((i:ℝ)+2)^2) :=
          Finset.sum_le_sum (fun i _ => hp i)
        _ = (1/4)*(∑ i ∈ Finset.range N,1/((i:ℝ)+2)^2) := by rw [Finset.mul_sum]
        _ ≤ (1/4)*(1-1/((N:ℝ)+1)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [← telescope N]
          exact Finset.sum_le_sum (fun i _ => reciprocal_square_bound i)
        _ ≤ 1/4 := by
          have ht : (0:ℝ) ≤ 1/((N:ℝ)+1) := by positivity
          linarith
private theorem sin_normalized (k : ℕ) (hk : k≠0) (hn : 4≤2*k+1) (t : ℝ)
    (hl : 7/12<t) (hu : t<2/3) :
    1/4 ≤ normalizer (2*k+1)*|bernoulliFun (2*k+1) t-bernoulliFun (2*k+1) 0| := by
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hz : bernoulliFun (2*k+1) 0 = 0 := by
    rw [bernoulliFun_eval_zero, _root_.bernoulli_eq_zero_of_odd (show Odd (2*k+1) from ⟨k,by omega⟩)
      (by omega), Rat.cast_zero]
  let f : ℕ → ℝ := fun j => 1/(j:ℝ)^(2*k+1)*Real.sin (2*π*j*t)
  have hs : HasSum f ((-1:ℝ)^(k+1)*normalizer (2*k+1)*bernoulliFun (2*k+1) t) :=
    by
      have ev : (-1:ℝ)^(k+1)*normalizer (2*k+1)*bernoulliFun (2*k+1) t =
          (-1:ℝ)^(k+1)*(2*π)^(2*k+1)/2/(Nat.factorial (2*k+1):ℝ)*
            bernoulliFun (2*k+1) t := by
        unfold normalizer
        ring
      rw [ev]
      exact hasSum_one_div_nat_pow_mul_sin hk ht
  have htail : |∑' j : ℕ, f (j+2)| ≤ 1/4 := sine_tail (2*k+1) hn t hs.summable
  have hsplit := hs.summable.sum_add_tsum_nat_add 2
  have hf0 : f 0=0 := by simp [f]
  have hf1 : f 1=Real.sin (2*π*t) := by simp [f]
  have he : (∑ j ∈ Finset.range 2, f j)=Real.sin (2*π*t) := by
    norm_num [Finset.sum_range_succ,hf0,hf1]
  rw [he,hs.tsum_eq] at hsplit
  have ht' : (∑' j : ℕ, f (j+2))≤1/4 := le_trans (le_abs_self _) htail
  have hsigned : (-1:ℝ)^(k+1)*normalizer (2*k+1)*bernoulliFun (2*k+1) t ≤ -(1/4) := by
    linarith [(triangle_angles t hl hu).2]
  have ha := le_trans (neg_le_neg hsigned) (neg_le_abs _)
  rw [neg_neg,abs_mul,abs_mul,abs_neg_one_pow,one_mul,abs_of_pos (normalizer_pos _)] at ha
  simpa only [hz,sub_zero] using ha
theorem Fourier_lower (n : ℕ) (hn : 30≤n) (t : ℝ) (hl : 7/12<t) (hu : t<2/3) :
    1/4 ≤ normalizer n*|bernoulliFun n t-bernoulliFun n 0| := by
  by_cases hp : n%2=0
  · have he : n=2*(n/2) := by omega
    rw [he]
    exact cos_normalized (n/2) (by omega) t hl hu
  · have he : n=2*(n/2)+1 := by omega
    rw [he]
    exact sin_normalized (n/2) (by omega) (by omega) t hl hu
private theorem bernoulli_translate (n : ℕ) (t : ℝ) :
    bernoulliFun n (1+t) = bernoulliFun n t + (n:ℝ)*t^(n-1) := by
  have h := congrArg (fun p : ℚ[X] => (Polynomial.map (algebraMap ℚ ℝ) p).eval t)
    (Polynomial.bernoulli_comp_one_add_X n)
  simpa [bernoulliFun, Polynomial.map_comp, Polynomial.eval_comp,nsmul_eq_mul] using h
theorem root_degree_le (n : ℕ) (t : ℝ) (hl : 7/12<t) (hu : t<2/3)
    (hr : bernoulliFun n (1+t)=bernoulliFun n 0) : n≤29 := by
  by_contra h
  have hn : 30≤n := by omega
  rw [bernoulli_translate] at hr
  have he : bernoulliFun n t-bernoulliFun n 0 = -(n:ℝ)*t^(n-1) := by linarith
  have ht : 0≤t := by linarith
  have hp : t^(n-1)≤1 := by
    simpa only [one_pow] using pow_le_pow_left₀ ht (show t≤1 by linarith) (n-1)
  have ha : |bernoulliFun n t-bernoulliFun n 0|≤(n:ℝ) := by
    rw [he, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (show 0≤(n:ℝ) by positivity)
  exact (not_lt_of_ge (Fourier_lower n hn t hl hu))
    ((mul_le_mul_of_nonneg_left ha (normalizer_pos _).le).trans_lt (normalizer_small n hn))
theorem quadratic_degree_le (n : ℕ)
    (hd : (Polynomial.X^2-Polynomial.X-1 : ℚ[X]) ∣
      (Polynomial.bernoulli n - Polynomial.C ((Polynomial.bernoulli n).eval 0))) :
    n≤29 := by
  let t : ℝ := (Real.sqrt 5-1)/2
  have h13 : (13:ℝ)/6<Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h7 : Real.sqrt 5<(7:ℝ)/3 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have ht : 7/12<t ∧ t<2/3 := by dsimp [t]; constructor <;> linarith
  have hroot : (Polynomial.aeval (1+t)) (Polynomial.X^2-Polynomial.X-1 : ℚ[X])=0 := by
    simp
    dsimp [t]
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]
  obtain ⟨q,hq⟩ := hd
  have hp : (Polynomial.aeval (1+t))
      (Polynomial.bernoulli n - Polynomial.C ((Polynomial.bernoulli n).eval 0))=0 := by
    rw [hq,map_mul,hroot,zero_mul]
  apply root_degree_le n t ht.1 ht.2
  rw [bernoulliFun_eval_zero]
  apply sub_eq_zero.mp
  simpa [bernoulliFun,Polynomial.eval_map_algebraMap,Polynomial.bernoulli_eval_zero] using hp
theorem quadratic_dvd_iff (n : ℕ) (hn : 3≤n) :
    (Polynomial.X^2-Polynomial.X-1 : ℚ[X]) ∣
      (Polynomial.bernoulli n - Polynomial.C ((Polynomial.bernoulli n).eval 0)) ↔
    n=10 ∨ n=11 := by
  constructor
  · intro h
    exact (H3.QuadraticFinite.quadratic_dvd_iff n hn (quadratic_degree_le n h)).mp h
  · intro h
    exact (H3.QuadraticFinite.quadratic_dvd_iff n hn (by omega)).mpr h
end H3.QuadraticFourier
end

/- Proof module: OfficialH3. -/
section
namespace H3.Assembly
open H3.Upstream H3.Source H3.Reflection H3.FinalBridge H3.Witt H3.QuadPadic
open H2Bernoulli Polynomial OMA.S_mo_490214 OMA.R_mo_490214_R1
noncomputable section
set_option maxHeartbeats 1400000 in
theorem bernoulliDiv (n : ℕ) (g : ℚ[X]) (hd : g∣(centerPoly n).map twoToRat) :
    g∣centeredB n := by
  rw [map_center,Polynomial.bernoulli_eval_zero] at hd
  change g∣C (2:ℚ)*centeredB n at hd
  obtain ⟨v,hv⟩ := hd
  refine ⟨C (1/2:ℚ)*v,?_⟩
  calc
    _ = C (1/2:ℚ)*(C (2:ℚ)*centeredB n) := by rw [←mul_assoc,←map_mul];norm_num
    _ = g*(C (1/2:ℚ)*v) := by rw [hv];ring
set_option maxHeartbeats 1400000 in
theorem noExtra (l d : ℕ) (hm5 : 5≤2*l+3) (hn : 4≤2*d)
    (hexc : ¬(2*l+3=11 ∧ 2*d=10)) (p : TwoLocal[X]) (hp : p.Monic)
    (hM : bernoulliNumeratorLocal (2*l+3)=(X*(X-1))*(p*(C (2:TwoLocal)*X-1)))
    (hR : p.map twoResidue=(X+1)^(2*l+1)+X^(2*l+1)) :
    IsCoprime (p.map twoToRat) ((centerPoly (2*d)).map twoToRat) := by
  classical
  by_contra hnc
  obtain ⟨c,gp,gq⟩ := rationalShape l d (by omega) p hp hM hR hnc
  obtain ⟨hden,hnum,hm3⟩ := metadata l d (by omega) p hp hM hR c gp gq
  let K := AlgebraicClosure (ZMod 2)
  have hn4 : (2*d)%4=2 := by
    by_contra hn4
    have he : 2*d=4*(d/2) := by omega
    obtain ⟨h,-,-,-,-,⟨a,ha⟩,hall⟩ := descent K l (2*d) p hp hM hR hnc
    obtain ⟨ha0,ha1,-,y,hya,-,hy⟩ := hall a ha
    rw [he] at hy
    exact H3.WittEven.excludesFour K (d/2) (by omega) y (hya.trans_ne ha0) (hya.trans_ne ha1) hy
  have hodd : Odd (2*l+3) := ⟨l+1,by omega⟩
  have gp' : p∣centerPoly (2*l+3) := by
    unfold centerPoly;rw [hM]
    simp only [eval_mul,eval_X,zero_mul,C_0,sub_zero]
    refine ⟨(X*(X-1))*(C (2:TwoLocal)*X-1),?_⟩
    ring
  have gM : quad c ∣ centeredB (2*l+3) :=
    bernoulliDiv _ _ (dvd_trans gp (map_dvd (mapRingHom twoToRat) gp'))
  have gN : quad c ∣ centeredB (2*d) := bernoulliDiv _ _ gq
  have hoddnum : Odd c.num := ⟨c.num/2,by omega⟩
  have hc := quad_eq_one_of_mixed_dvd (by omega) hodd hm3 hn hn4 hden hoddnum gM gN
  subst c
  have useM : (X^2-X-1 : ℚ[X])∣Polynomial.bernoulli (2*l+3)-C ((Polynomial.bernoulli (2*l+3)).eval 0) := by
    simpa only [quad,C_1,centeredB,Polynomial.bernoulli_eval_zero] using gM
  have useN : (X^2-X-1 : ℚ[X])∣Polynomial.bernoulli (2*d)-C ((Polynomial.bernoulli (2*d)).eval 0) := by
    simpa only [quad,C_1,centeredB,Polynomial.bernoulli_eval_zero] using gN
  have a := (H3.QuadraticFourier.quadratic_dvd_iff (2*l+3) (by omega)).mp useM
  have b := (H3.QuadraticFourier.quadratic_dvd_iff (2*d) (by omega)).mp useN
  omega
set_option maxHeartbeats 1400000 in
theorem byParity (e o : ℕ) (he : 3<e) (ho : 3<o) (heven : e%2=0) (hodd : o%2=1)
    (hexc : ¬(o=9 ∧ e=10)) : IsCoprime (faulhaber e/faulhaber 1) (faulhaber o/faulhaber 1) := by
  let l := (e-2)/2
  let d := (o+1)/2
  have hM' : e+1=2*l+3 := by dsimp [l];omega
  have hN' : o+1=2*d := by dsimp [d];omega
  have hOddM : Odd (2*l+3) := ⟨l+1,by omega⟩
  obtain ⟨p,hp,hM,hR⟩ := FaulhaberH2.exists_local_monic_residual (2*l+3) hOddM (by omega)
  rw [show 2*l+3-2=2*l+1 by omega] at hR
  exact restore e o l d he ho hM' hN' p hM
    (noExtra l d (by omega) (by omega) (by omega) p hp hM hR)
set_option maxHeartbeats 1400000 in
theorem mixed_checked : OMA.R_mo_490214_R1.H3 := by
  intro m n hm hmn hpar hexc
  by_cases h : m%2=0
  · exact byParity m n hm (by omega) h (by omega) (by omega)
  · exact (byParity n m (by omega) hm (by omega) (by omega) hexc).symm
end
end H3.Assembly
theorem OMA.solution : OMA.R_mo_490214_R1.H3 := H3.Assembly.mixed_checked
end
