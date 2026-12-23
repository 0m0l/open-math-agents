import OMAStatements.S_oeis_a227598
import Mathlib

/-!
# Asymptotic number of sorted seven-dimensional lattice paths

Combine minimumnz's comparison with tableaux (#125118), yofabrick's
coefficient and integral computation (#210053, including nixhound's
orthogonality argument in note 1009256), and deepqntm's asymptotic analysis
of the two Gaussian integrals (#180078). The integration here closes the
original equivalent, with its exact leading factor.

Standalone integration by asternberg. Adapted under Apache-2.0.
Source: https://oeis.org/A227598
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34d767c0cd2842578caeaf242f385c2ffb6cc63d/reductions/oeis-a227598.R1.lean
-- @minimumnz #125118 · reductions/oeis-a227598.R1.lean
-- Credit: @minimumnz
/-!
The exact Weyl coefficient and a comparison of two explicit compact integrals
separate the combinatorial identification from the local limit calculation.
The rectangular factorial asymptotic, its transfer, and the numerical
prefactor are proved below. The desk notes give proofs of both hypotheses.
-/
namespace OMA.R_oeis_a227598_R1

open OMA.S_oeis_a227598 Filter Finset MeasureTheory
open scoped Topology
/-- Paired rectangular Weyl integrals for sorted paths and standard tableaux. -/
def H1 : Prop :=
  let angle (x : Fin 6 → ℝ) : Fin 7 → ℝ := Fin.cases 0 x
  let z (x : Fin 6 → ℝ) (i : Fin 7) : ℂ := Complex.exp (Complex.I * angle x i)
  let S (x : Fin 6 → ℝ) := ∑ i, z x i
  let Z (x : Fin 6 → ℝ) := ∏ i, z x i
  let B (x : Fin 6 → ℝ) := (S x/7)^7/Z x
  let Q (x : Fin 6 → ℝ) := (∏ i, (S x+z x i)/8)/Z x
  let W (x : Fin 6 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((Nat.factorial 7:ℝ)*(2*Real.pi)^6)
  ∀ n : ℕ, 0 < n →
    (a n:ℝ) = 7^7 * 8^(7*(n-1)) * I n true ∧
    (((7*n).factorial:ℝ) * (∏ j ∈ range 7, (j.factorial:ℝ)) /
      ∏ j ∈ range 7, ((n+j).factorial:ℝ)) = 7^(7*n) * I n false

/-- Gaussian comparison for the two explicit trigonometric integrals. -/
def H2 : Prop :=
  let angle (x : Fin 6 → ℝ) : Fin 7 → ℝ := Fin.cases 0 x
  let z (x : Fin 6 → ℝ) (i : Fin 7) : ℂ := Complex.exp (Complex.I * angle x i)
  let S (x : Fin 6 → ℝ) := ∑ i, z x i
  let Z (x : Fin 6 → ℝ) := ∏ i, z x i
  let B (x : Fin 6 → ℝ) := (S x/7)^7/Z x
  let Q (x : Fin 6 → ℝ) := (∏ i, (S x+z x i)/8)/Z x
  let W (x : Fin 6 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((Nat.factorial 7:ℝ)*(2*Real.pi)^6)
  Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (Real.sqrt (63/64:ℝ))^48))

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227598.main := by
  classical
  intro count gaussian
  let stir (n : ℕ) : ℝ := (n.factorial:ℝ)/(Real.sqrt n * ((n:ℝ)/Real.exp 1)^n)
  let hook (k n : ℕ) : ℝ :=
    ((k*n).factorial:ℝ) * (∏ j ∈ range k, (j.factorial:ℝ)) / ∏ j ∈ range k, ((n+j).factorial:ℝ)
  let U (k : ℕ) : ℝ :=
    Real.sqrt k * (∏ j ∈ range k, (j.factorial:ℝ)) / (Real.sqrt (2*Real.pi))^(k-1)

  have stir_lim : Tendsto stir atTop (𝓝 (Real.sqrt (2*Real.pi))) := by
    have ht := Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2)
    rw [← Real.sqrt_mul (by norm_num)] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Stirling.stirlingSeq,stir,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp

  have shift_ratio (j : ℕ) : Tendsto (fun n:ℕ => (n:ℝ)^j * (n.factorial:ℝ) / ((n+j).factorial:ℝ))
      atTop (𝓝 1) := by
    induction j with
    | zero => simp [Nat.factorial_ne_zero]
    | succ j ih =>
      have h := ih.mul (tendsto_natCast_div_add_atTop (𝕜:=ℝ) ((j:ℝ)+1))
      rw [one_mul] at h
      apply h.congr
      intro n
      rw [show n+j.succ=(n+j)+1 by omega, Nat.factorial_succ]
      push_cast
      rw [pow_succ]
      have hn : ((n+j:ℕ):ℝ)+1 ≠ 0 := by positivity
      push_cast at hn
      field_simp [Nat.factorial_ne_zero]
      <;> ring

  have triangle (d : ℕ) :
      (d+1)^2-1 = d + 2*(∑ j ∈ range (d+1), j) := by
    have h := sum_range_id_mul_two (d+1)
    simp only [Nat.add_sub_cancel] at h
    have e : (d+1)^2 = (d+1)*d+d+1 := by ring
    omega

  have scaled_hook (d : ℕ) : Tendsto (fun n : ℕ =>
      hook (d+1) n * (Real.sqrt n)^((d+1)^2-1) / (d+1:ℝ)^((d+1)*n)) atTop (𝓝 (U (d+1))) := by
    let k := d+1
    have kpos : 0 < k := by dsimp [k]; omega
    have hkn : Tendsto (fun n : ℕ => k*n) atTop atTop :=
      tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun n hn =>
        hn.trans (by simpa using Nat.mul_le_mul_right n kpos)))
    have hs := (stir_lim.comp hkn).div (stir_lim.pow k) (by positivity)
    have ht := ((hs.const_mul (Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)))).mul
      (tendsto_finsetProd (range k) (fun j _ => shift_ratio j)))
    have hl : Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)) *
        (Real.sqrt (2*Real.pi) / Real.sqrt (2*Real.pi)^k) * (∏ _j ∈ range k,(1:ℝ)) = U k := by
      simp [U,k,pow_succ]
      field_simp
    rw [hl] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnP : (0:ℝ)<n := by exact_mod_cast hn
    have hkP : (0:ℝ)<k := by exact_mod_cast kpos
    have hm : ((k*n:ℕ):ℝ)/Real.exp 1 = (k:ℝ)*((n:ℝ)/Real.exp 1) := by push_cast; ring
    have hp : (((k*n:ℕ):ℝ)/Real.exp 1)^(k*n) = (k:ℝ)^(k*n)*(((n:ℝ)/Real.exp 1)^n)^k := by
      rw [hm, mul_pow, ← pow_mul]
      rw [Nat.mul_comm n k]
    have hex : (Real.sqrt n)^((d+1)^2-1) = (Real.sqrt n)^d * ∏ j ∈ range k, (n:ℝ)^j := by
      rw [triangle, pow_add, pow_mul, Real.sq_sqrt hnP.le, ← Finset.prod_pow_eq_pow_sum]
    rw [show (d:ℝ)+1 = (k:ℝ) from by simp [k]]
    change Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)) * (stir (k*n)/(stir n)^k) *
      (∏ j ∈ range k, ((n:ℝ)^j*(n.factorial:ℝ)/((n+j).factorial:ℝ))) =
      hook k n * (Real.sqrt n)^((d+1)^2-1) / (k:ℝ)^(k*n)
    rw [hex]
    simp only [stir,hook,hp,Nat.cast_mul,Real.sqrt_mul hkP.le,Finset.prod_div_distrib,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,mul_pow,div_pow]
    have he : (Real.sqrt n)^k = (Real.sqrt n)^d * Real.sqrt n := pow_succ _ _
    rw [he]
    field_simp
    <;> ring
  let angle (x : Fin 6 → ℝ) : Fin 7 → ℝ := Fin.cases 0 x
  let z (x : Fin 6 → ℝ) (i : Fin 7) : ℂ := Complex.exp (Complex.I * angle x i)
  let S (x : Fin 6 → ℝ) := ∑ i, z x i
  let Z (x : Fin 6 → ℝ) := ∏ i, z x i
  let B (x : Fin 6 → ℝ) := (S x/7)^7/Z x
  let Q (x : Fin 6 → ℝ) := (∏ i, (S x+z x i)/8)/Z x
  let W (x : Fin 6 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((Nat.factorial 7:ℝ)*(2*Real.pi)^6)
  have hexact : ∀ n : ℕ, 0 < n →
    (a n:ℝ) = 7^7 * 8^(7*(n-1)) * I n true ∧
    (((7*n).factorial:ℝ) * (∏ j ∈ range 7, (j.factorial:ℝ)) /
      ∏ j ∈ range 7, ((n+j).factorial:ℝ)) = 7^(7*n) * I n false := count
  have hg : Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (Real.sqrt (63/64:ℝ))^48)) := gaussian
  let C : ℝ := (7/8:ℝ)^7 * (U 7 * (1 / (Real.sqrt (63/64:ℝ))^48))
  have hU : U 7 = Real.sqrt 7 * 24883200 / (Real.sqrt (2*Real.pi))^6 := by
    norm_num [U, Finset.prod_range_succ, Nat.factorial]
  have hC : 0 < C := by dsimp only [C]; rw [hU]; positivity
  have hr : Tendsto (fun n : ℕ => hook 7 n * (Real.sqrt n)^48 / (7:ℝ)^(7*n))
      atTop (𝓝 (U 7)) := by
    have t := scaled_hook 6
    rw [show ((6:ℕ):ℝ)+1=7 by norm_num] at t
    exact t
  have comb := (hr.mul hg).const_mul ((7/8:ℝ)^7)
  have norm : Tendsto (fun n : ℕ => (a n:ℝ) * (Real.sqrt n)^48 / (8:ℝ)^(7*n))
      atTop (𝓝 C) := by
    apply comb.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨ha, hh⟩ := hexact n hn
    change hook 7 n = _ at hh
    have pos : 0 < hook 7 n := by dsimp [hook]; positivity
    have hi : I n false ≠ 0 := by
      intro h
      rw [hh,h,mul_zero] at pos
      exact (lt_irrefl _ pos)
    have hpow : (8:ℝ)^(7*n) = 8^(7*(n-1))*8^7 := by
      rw [← pow_add]
      congr 1
      omega
    try dsimp only
    rw [ha, hh, hpow]
    field_simp [hi]
    <;> ring
  have rootpow (x : ℝ) (hx : 0 ≤ x) (q : ℕ) :
      (Real.sqrt x ^ q)^2 = x^q := by
    rw [←pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hx]
  have hp : (Real.sqrt Real.pi)^2=Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hconst : C = (25*Real.sqrt 7*8^44/(7^17*3^43)) / (Real.sqrt Real.pi)^6 := by
    dsimp only [C]
    rw [hU, Real.sqrt_mul (by norm_num : (0:ℝ)≤2), mul_pow]
    have small : (7/8:ℝ)^7 * (Real.sqrt 7 * 24883200 / (Real.sqrt 2)^6 * (1 / (Real.sqrt (63/64:ℝ))^48))
        = 25*Real.sqrt 7*8^44/(7^17*3^43) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      simp only [mul_pow, div_pow, one_pow, rootpow 2 (by norm_num) 6, rootpow (63/64:ℝ) (by norm_num) 48,
        Real.sq_sqrt (by norm_num : (0:ℝ)≤7), Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
      norm_num
    linear_combination (norm := field_simp <;> ring) (1 / (Real.sqrt Real.pi)^6) * small
  have rr (x : ℝ) (hx : 0≤x) (q : ℕ) : x^((q:ℝ)/2)=(Real.sqrt x)^q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
    congr 1
    ring
  have target (n : ℕ) : 25 * Real.sqrt 7 * (8 : ℝ) ^ (7 * n + 44) /
        ((7 : ℝ) ^ 17 * (3 : ℝ) ^ 43 * Real.pi ^ 3 * (n : ℝ) ^ 24) =
      C * (8:ℝ)^(7*n) / (Real.sqrt n)^48 := by
    rw [hconst, pow_add]
    have hn48 : (Real.sqrt (n:ℝ))^48=(n:ℝ)^24 := by
      rw [show 48=2*24 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg n)]
    have hpi6 : (Real.sqrt Real.pi)^6=Real.pi^3 := by
      rw [show 6=2*3 by decide,pow_mul,hp]
    rw [hn48,hpi6]
    ring
  apply Asymptotics.isEquivalent_of_tendsto_one
  have ht := norm.div_const C
  rw [div_self hC.ne'] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  calc
    _ = (a n:ℝ) / (C*(8:ℝ)^(7*n)/(Real.sqrt n)^48) := by
      try dsimp only
      field_simp [hC.ne']
      <;> ring
    _ = _ := congrArg (fun x : ℝ => (a n:ℝ)/x) (target n).symm

end OMA.R_oeis_a227598_R1

section
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/210053
-- @yofabrick #210053 · proofs/oeis-a227598.R1.H1.lean
-- Proof of oeis-a227598.R1.H1
-- Uses the cube Fourier orthogonality lemmas from @nixhound desk note #1009256
-- together with an exact MvPolynomial alternating-coefficient recurrence for sorted lattice paths
-- and Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde for the rectangular hook-length count.

open MeasureTheory Set Finset MvPolynomial
open scoped BigOperators

namespace OMA_A227598_H1

/-! ### Part 1: Cube Fourier Orthogonality (following @nixhound desk note #1009256) -/

private lemma integral_char (k : ℤ) :
    (∫ x in Icc (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hk : k = 0
  · subst k
    simp
    ring
  · rw [if_neg hk, integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero)]
    have he := Complex.exp_int_mul_two_pi_mul_I k
    have hr : (k : ℂ) * Complex.I * (Real.pi : ℂ) =
        (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + k * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    conv_lhs => lhs; lhs; rw [hr, Complex.exp_add, he, mul_one]
    simp

private lemma cube_char {d : ℕ} (k : Fin d → ℤ) :
    (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
      ∏ i, Complex.exp ((k i : ℂ) * Complex.I * (x i : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) ^ d else 0 := by
  classical
  have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
      Set.univ.pi (fun _ => Icc (-Real.pi) Real.pi) := by
    ext x
    simp [abs_le, Pi.le_def, forall_and]
  rw [box, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (i : Fin d) (x : ℝ) => Complex.exp ((k i : ℂ) * Complex.I * (x : ℂ)))]
  simp_rw [integral_char]
  by_cases hk : k = 0
  · subst k
    simp
  · rw [if_neg hk]
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by simpa [_root_.funext_iff] using hk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma finite_fourier_integral {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (k : ι → Fin d → ℤ) :
    (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
      ∑ j ∈ s, c j * ∏ i, Complex.exp ((k j i : ℂ) * Complex.I * (x i : ℂ))) =
      (∑ j ∈ s, if k j = 0 then c j else 0) * (2 * Real.pi : ℂ) ^ d := by
  classical
  have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
      Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
    ext x
    simp [abs_le, Pi.le_def, forall_and]
  rw [integral_finsetSum, Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, cube_char]
    split <;> simp_all
  · intro j _
    rw [box]
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    fun_prop

/-! ### Part 2: Alternating Coefficients and the Weyl Integral Bridge -/

private noncomputable def coeffInt (F : MvPolynomial (Fin 7) ℤ) (e : Fin 7 → ℤ) : ℤ :=
  if ∀ i, 0 ≤ e i then F.coeff (Finsupp.equivFunOnFinite.symm (fun i => (e i).toNat)) else 0

private noncomputable def altCoeff (p : Fin 7 → ℕ) (F : MvPolynomial (Fin 7) ℤ) : ℤ :=
  ∑ π : Equiv.Perm (Fin 7), (Equiv.Perm.sign π : ℤ) *
    coeffInt F (fun i => (p i : ℤ) + (i : ℤ) - (π i : ℤ))

private lemma coeffInt_add (F G : MvPolynomial (Fin 7) ℤ) (e : Fin 7 → ℤ) :
    coeffInt (F + G) e = coeffInt F e + coeffInt G e := by
  unfold coeffInt
  split_ifs
  · exact MvPolynomial.coeff_add _ F G
  · ring

private lemma coeffInt_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 7) ℤ)
    (e : Fin 7 → ℤ) :
    coeffInt (∑ a ∈ s, f a) e = ∑ a ∈ s, coeffInt (f a) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffInt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeffInt_add, ih, Finset.sum_insert ha]

private lemma altCoeff_add (p : Fin 7 → ℕ) (F G : MvPolynomial (Fin 7) ℤ) :
    altCoeff p (F + G) = altCoeff p F + altCoeff p G := by
  simp only [altCoeff, coeffInt_add, mul_add, Finset.sum_add_distrib]

private lemma altCoeff_sum {ι : Type*} (p : Fin 7 → ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 7) ℤ) :
    altCoeff p (∑ a ∈ s, f a) = ∑ a ∈ s, altCoeff p (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [altCoeff, coeffInt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, altCoeff_add, ih, Finset.sum_insert ha]

private lemma coeffInt_X_pow_mul (i : Fin 7) (d : ℕ) (F : MvPolynomial (Fin 7) ℤ)
    (e : Fin 7 → ℤ) :
    coeffInt (X i ^ d * F) e = coeffInt F (Function.update e i (e i - d)) := by
  unfold coeffInt
  by_cases h1 : ∀ j, 0 ≤ e j
  · rw [if_pos h1]
    by_cases h2 : ∀ j, 0 ≤ Function.update e i (e i - d) j
    · rw [if_pos h2]
      have hdi : (d : ℤ) ≤ e i := by
        have := h2 i
        simp only [Function.update_self] at this
        omega
      let m1 : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (e j).toNat)
      let m2 : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun j => (Function.update e i (e i - d) j).toNat)
      have hm : m1 = Finsupp.single i d + m2 := by
        ext j
        change (e j).toNat = (Finsupp.single i d j) + (Function.update e i (e i - d) j).toNat
        by_cases hj : j = i
        · subst hj
          simp only [Finsupp.single_eq_same, Function.update_self]
          have h1i := h1 j
          omega
        · simp [hj]
      change MvPolynomial.coeff m1 (X i ^ d * F) = MvPolynomial.coeff m2 F
      rw [MvPolynomial.X_pow_eq_monomial, hm, MvPolynomial.coeff_monomial_mul']
      simp
    · rw [if_neg h2]
      have hlt : e i < d := by
        by_contra hge
        push Not at hge
        apply h2
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          omega
        · rw [Function.update_of_ne hj]
          exact h1 j
      rw [show X i ^ d = MvPolynomial.monomial (Finsupp.single i d) (1 : ℤ) by
            rw [MvPolynomial.X_pow_eq_monomial]]
      rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rcases x with ⟨x1, x2⟩
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hx1
      · simp only at hx1
        subst hx1
        have hsum : Finsupp.single i d + x2 = Finsupp.equivFunOnFinite.symm (fun j => (e j).toNat) := by
          simpa using hx
        have hle_i := congrArg (fun f => f i) hsum
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle_i
        change d + x2 i = (e i).toNat at hle_i
        have h1i := h1 i
        omega
      · simp
  · rw [if_neg h1]
    rw [if_neg]
    intro h2
    apply h1
    intro j
    have hj2 := h2 j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self] at hj2
      omega
    · rwa [Function.update_of_ne hj] at hj2

private lemma coeffInt_rename (τ : Equiv.Perm (Fin 7)) (F : MvPolynomial (Fin 7) ℤ)
    (e : Fin 7 → ℤ) :
    coeffInt (MvPolynomial.rename τ F) e = coeffInt F (e ∘ τ) := by
  unfold coeffInt
  have hiff : (∀ i, 0 ≤ e i) ↔ (∀ i, 0 ≤ (e ∘ τ) i) :=
    ⟨fun h i => h (τ i), fun h i => by simpa using h (τ⁻¹ i)⟩
  by_cases h : ∀ i, 0 ≤ e i
  · rw [if_pos h, if_pos (hiff.mp h)]
    have hmap : Finsupp.equivFunOnFinite.symm (fun i => (e i).toNat) =
        Finsupp.mapDomain τ (Finsupp.equivFunOnFinite.symm (fun i => ((e ∘ τ) i).toNat)) := by
      ext j
      rw [Finsupp.mapDomain_equiv_apply]
      change (e j).toNat = (e (τ (τ⁻¹ j))).toNat
      simp
    rw [hmap, MvPolynomial.coeff_rename_mapDomain τ τ.injective]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

private lemma coeffInt_rename_eq (τ : Equiv.Perm (Fin 7)) (F : MvPolynomial (Fin 7) ℤ)
    (hF : MvPolynomial.rename τ F = F) (e : Fin 7 → ℤ) :
    coeffInt F (e ∘ τ) = coeffInt F e := by
  rw [← coeffInt_rename, hF]

private def angle7 (x : Fin 6 → ℝ) : Fin 7 → ℝ := Fin.cases 0 x
private noncomputable def z7 (x : Fin 6 → ℝ) (i : Fin 7) : ℂ := Complex.exp (Complex.I * angle7 x i)
private noncomputable def Z7 (x : Fin 6 → ℝ) : ℂ := ∏ i : Fin 7, z7 x i
private noncomputable def W7 (x : Fin 6 → ℝ) : ℝ :=
  ∏ i : Fin 7, ∏ j ∈ Finset.univ.erase i, ‖z7 x i - z7 x j‖

private lemma z7_zpow (x : Fin 6 → ℝ) (i : Fin 7) (m : ℤ) :
    (z7 x i) ^ m = Complex.exp ((m : ℂ) * Complex.I * (angle7 x i : ℂ)) := by
  unfold z7
  rw [← Complex.exp_int_mul]
  congr 1
  ring

private lemma z7_pow (x : Fin 6 → ℝ) (i : Fin 7) (m : ℕ) :
    (z7 x i) ^ m = Complex.exp ((m : ℂ) * Complex.I * (angle7 x i : ℂ)) := by
  simpa using z7_zpow x i (m : ℤ)

private lemma z7_conj (x : Fin 6 → ℝ) (i : Fin 7) :
    starRingEnd ℂ (z7 x i) = (z7 x i) ^ (-1 : ℤ) := by
  unfold z7
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma z7_ne_zero (x : Fin 6 → ℝ) (i : Fin 7) : z7 x i ≠ 0 :=
  Complex.exp_ne_zero _

private lemma W7_eq_norm_sq_vandermonde (x : Fin 6 → ℝ) :
    (W7 x : ℂ) =
      ∑ σ : Equiv.Perm (Fin 7), ∑ τ : Equiv.Perm (Fin 7),
        ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin 7, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ)) := by
  let V : ℂ := ∏ i : Fin 7, ∏ j ∈ Finset.Ioi i, (z7 x j - z7 x i)
  have hW : W7 x = ‖V‖ ^ 2 := by
    have hsplit : ∀ i : Fin 7,
        ∏ j ∈ Finset.univ.erase i, ‖z7 x i - z7 x j‖ =
          (∏ j ∈ Finset.Iio i, ‖z7 x i - z7 x j‖) *
          (∏ j ∈ Finset.Ioi i, ‖z7 x i - z7 x j‖) := by
      intro i
      rw [← Finset.prod_union]
      · congr 1
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Iio, Finset.mem_Ioi]
        exact ne_iff_lt_or_gt
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Iio, Finset.mem_Ioi] at hj1 hj2
        exact lt_asymm hj1 hj2
    have hW1 : W7 x = (∏ i : Fin 7, ∏ j ∈ Finset.Iio i, ‖z7 x i - z7 x j‖) *
        (∏ i : Fin 7, ∏ j ∈ Finset.Ioi i, ‖z7 x i - z7 x j‖) := by
      unfold W7
      simp_rw [hsplit, Finset.prod_mul_distrib]
    have hswap : (∏ i : Fin 7, ∏ j ∈ Finset.Iio i, ‖z7 x i - z7 x j‖) =
        ∏ i : Fin 7, ∏ j ∈ Finset.Ioi i, ‖z7 x j - z7 x i‖ := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢
        exact hp
      · intro p1 _ p2 _ h
        cases p1; cases p2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        simp [h.1, h.2]
      · intro q hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hq ⊢
        exact hq
      · intro p _
        rfl
    have hrev : (∏ i : Fin 7, ∏ j ∈ Finset.Ioi i, ‖z7 x i - z7 x j‖) =
        ∏ i : Fin 7, ∏ j ∈ Finset.Ioi i, ‖z7 x j - z7 x i‖ := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      exact norm_sub_rev _ _
    rw [hW1, hswap, hrev, ← sq]
    simp only [V, norm_prod]
  have hVc : (W7 x : ℂ) = V * starRingEnd ℂ V := by
    rw [hW]
    have hmul := Complex.mul_conj V
    rw [Complex.normSq_eq_norm_sq] at hmul
    exact hmul.symm
  have hVdet : V = ∑ σ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin 7, (z7 x i) ^ (σ i : ℕ) := by
    have hv := Matrix.det_vandermonde (z7 x)
    have hdet : (Matrix.vandermonde (z7 x)).det =
        ∑ σ : Equiv.Perm (Fin 7), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin 7, (z7 x i) ^ (σ i : ℕ) := by
      rw [← Matrix.det_transpose, Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      simp [Matrix.vandermonde_apply]
    rw [← hdet, hv]
  have hVconj : starRingEnd ℂ V = ∑ τ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign τ : ℂ) * ∏ i : Fin 7, (z7 x i) ^ (-(τ i : ℤ)) := by
    rw [hVdet, map_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [map_mul, map_intCast, map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow, z7_conj, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  rw [hVc, hVconj, hVdet, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  push_cast
  have hprod : (∏ i : Fin 7, (z7 x i) ^ (σ i : ℕ)) * (∏ i : Fin 7, (z7 x i) ^ (-(τ i : ℤ))) =
      ∏ i : Fin 7, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast, ← zpow_add₀ (z7_ne_zero x i), sub_eq_add_neg]
  calc
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin 7, (z7 x i) ^ (σ i : ℕ)) *
        (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin 7, (z7 x i) ^ (-(τ i : ℤ)))
      = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ((∏ i : Fin 7, (z7 x i) ^ (σ i : ℕ)) * (∏ i : Fin 7, (z7 x i) ^ (-(τ i : ℤ)))) := by ring
    _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin 7, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ)) := by rw [hprod]

private lemma prod_z7_zpow (x : Fin 6 → ℝ) (e : Fin 7 → ℤ) :
    (∏ i : Fin 7, (z7 x i) ^ (e i)) =
      ∏ j : Fin 6, Complex.exp ((e (Fin.succ j) : ℂ) * Complex.I * (x j : ℂ)) := by
  rw [Fin.prod_univ_succ]
  have h0 : (z7 x 0) ^ (e 0) = 1 := by
    rw [z7_zpow]
    simp [angle7]
  rw [h0, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  rw [z7_zpow]
  simp [angle7]

private lemma weyl_integral_bridge (n : ℕ) (F : MvPolynomial (Fin 7) ℤ)
    (hHom : ∀ α ∈ F.support, ∑ i : Fin 7, α i = 7 * n)
    (hSym : ∀ τ : Equiv.Perm (Fin 7), MvPolynomial.rename τ F = F) :
    (∫ x in {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W7 x * (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n).re) /
      ((Nat.factorial 7 : ℝ) * (2 * Real.pi) ^ 6) =
      (altCoeff (fun _ => n) F : ℝ) := by
  classical
  let box : Set (Fin 6 → ℝ) := {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi}
  let idx : Finset (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 7) × (Fin 7 →₀ ℕ)) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ F.support)
  let c : Equiv.Perm (Fin 7) × Equiv.Perm (Fin 7) × (Fin 7 →₀ ℕ) → ℂ := fun t =>
    ((Equiv.Perm.sign t.1 * Equiv.Perm.sign t.2.1 * F.coeff t.2.2 : ℤ) : ℂ)
  let k : Equiv.Perm (Fin 7) × Equiv.Perm (Fin 7) × (Fin 7 →₀ ℕ) → Fin 6 → ℤ := fun t j =>
    (t.2.2 (Fin.succ j) : ℤ) + (t.1 (Fin.succ j) : ℤ) - (t.2.1 (Fin.succ j) : ℤ) - (n : ℤ)
  have hexpand : ∀ x : Fin 6 → ℝ,
      (W7 x : ℂ) * (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n) =
        ∑ t ∈ idx, c t * ∏ j : Fin 6, Complex.exp ((k t j : ℂ) * Complex.I * (x j : ℂ)) := by
    intro x
    rw [W7_eq_norm_sq_vandermonde, MvPolynomial.eval₂_eq']
    have hZ : ((Z7 x) ^ n)⁻¹ = ∏ i : Fin 7, (z7 x i) ^ (-(n : ℤ)) := by
      unfold Z7
      rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [zpow_neg, zpow_natCast]
    rw [div_eq_mul_inv, hZ]
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp only [idx, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro α _
    simp only [c, k, Int.cast_mul, eq_intCast]
    rw [← prod_z7_zpow x (fun i => (α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ))]
    have hprod :
        (∏ i : Fin 7, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ))) *
        ((∏ i : Fin 7, (z7 x i) ^ (α i : ℕ)) * (∏ i : Fin 7, (z7 x i) ^ (-(n : ℤ)))) =
        ∏ i : Fin 7, (z7 x i) ^ ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← zpow_natCast, ← zpow_add₀ (z7_ne_zero x i), ← zpow_add₀ (z7_ne_zero x i)]
      congr 1
      ring
    calc
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (∏ i : Fin 7, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ))) *
          ((((F.coeff α : ℤ) : ℂ) * ∏ i : Fin 7, (z7 x i) ^ (α i : ℕ)) *
            ∏ i : Fin 7, (z7 x i) ^ (-(n : ℤ)))
        = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((F.coeff α : ℤ) : ℂ) *
            ((∏ i : Fin 7, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ))) *
              ((∏ i : Fin 7, (z7 x i) ^ (α i : ℕ)) *
                ∏ i : Fin 7, (z7 x i) ^ (-(n : ℤ)))) := by ring
      _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((F.coeff α : ℤ) : ℂ) *
            ∏ i : Fin 7, (z7 x i) ^ ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) := by
          rw [hprod]
  have hint_c : IntegrableOn (fun x => (W7 x : ℂ) *
      (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n)) box volume := by
    have hbox : box = Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
      ext x
      simp [box, abs_le, Pi.le_def, forall_and]
    rw [hbox]
    have hcont : Continuous (fun x => (W7 x : ℂ) *
        (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n)) := by
      simp_rw [hexpand]
      fun_prop
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hre : (∫ x in box, W7 x *
      (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n).re) =
      (∫ x in box, (W7 x : ℂ) *
        (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n)).re := by
    have hpt : ∀ x, W7 x * (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n).re =
        Complex.reCLM ((W7 x : ℂ) *
          (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n)) := by
      intro x
      simp [Complex.reCLM_apply, Complex.mul_re]
    simp_rw [hpt]
    exact Complex.reCLM.integral_comp_comm hint_c
  have hval_c : (∫ x in box, (W7 x : ℂ) *
      (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n)) =
      (((Nat.factorial 7 : ℤ) * altCoeff (fun _ => n) F : ℤ) : ℂ) * (2 * Real.pi : ℂ) ^ 6 := by
    simp_rw [hexpand]
    rw [finite_fourier_integral idx c k]
    congr 1
    simp only [idx, Finset.sum_product]
    have hinner : ∀ σ τ : Equiv.Perm (Fin 7),
        (∑ α ∈ F.support, if k (σ, τ, α) = 0 then c (σ, τ, α) else 0) =
          ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
            (coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) : ℂ) := by
      intro σ τ
      have hcond : ∀ α ∈ F.support,
          k (σ, τ, α) = 0 ↔ ∀ i : Fin 7, (α i : ℤ) = (n : ℤ) + (τ i : ℤ) - (σ i : ℤ) := by
        intro α hα
        constructor
        · intro hk
          have hsucc : ∀ j : Fin 6,
              (α (Fin.succ j) : ℤ) = (n : ℤ) + (τ (Fin.succ j) : ℤ) - (σ (Fin.succ j) : ℤ) := by
            intro j
            have hj := congrFun hk j
            simp only [k, Pi.zero_apply] at hj
            omega
          have hsum_α : ∑ i : Fin 7, (α i : ℤ) = 7 * (n : ℤ) := by
            have := hHom α hα
            exact_mod_cast this
          have hsum_σ : ∑ i : Fin 7, (σ i : ℤ) = ∑ i : Fin 7, (i : ℤ) :=
            Equiv.sum_comp σ (fun i : Fin 7 => (i : ℤ))
          have hsum_τ : ∑ i : Fin 7, (τ i : ℤ) = ∑ i : Fin 7, (i : ℤ) :=
            Equiv.sum_comp τ (fun i : Fin 7 => (i : ℤ))
          have hsum_e : ∑ i : Fin 7, ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) = 0 := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            omega
          rw [Fin.sum_univ_succ] at hsum_e
          have hrest : ∑ j : Fin 6,
              ((α (Fin.succ j) : ℤ) + (σ (Fin.succ j) : ℤ) - (τ (Fin.succ j) : ℤ) - (n : ℤ)) = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            have := hsucc j
            omega
          have h0 : (α 0 : ℤ) = (n : ℤ) + (τ 0 : ℤ) - (σ 0 : ℤ) := by omega
          intro i
          refine Fin.cases h0 hsucc i
        · intro hall
          ext j
          simp only [k, Pi.zero_apply]
          have := hall (Fin.succ j)
          omega
      have hsum_eq :
          (∑ α ∈ F.support, if k (σ, τ, α) = 0 then c (σ, τ, α) else 0) =
            ∑ α ∈ F.support, if (∀ i : Fin 7, (α i : ℤ) = (n : ℤ) + (τ i : ℤ) - (σ i : ℤ))
              then c (σ, τ, α) else 0 := by
        apply Finset.sum_congr rfl
        intro α hα
        rw [if_congr (hcond α hα) rfl rfl]
      rw [hsum_eq]
      unfold coeffInt
      by_cases hnn : ∀ i : Fin 7, 0 ≤ (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)
      · rw [if_pos hnn]
        let α0 : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm
          (fun i => ((n : ℤ) + (τ i : ℤ) - (σ i : ℤ)).toNat)
        have hα0_eq : ∀ α : Fin 7 →₀ ℕ,
            (∀ i : Fin 7, (α i : ℤ) = (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) ↔ α = α0 := by
          intro α
          constructor
          · intro h
            ext i
            have hi := h i
            have hnni := hnn i
            change α i = ((n : ℤ) + (τ i : ℤ) - (σ i : ℤ)).toNat
            omega
          · rintro rfl i
            have hnni := hnn i
            change (((n : ℤ) + (τ i : ℤ) - (σ i : ℤ)).toNat : ℤ) = (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)
            omega
        simp_rw [hα0_eq]
        rw [Finset.sum_ite_eq']
        by_cases hmem : α0 ∈ F.support
        · rw [if_pos hmem]
          simp [c, α0]
        · rw [if_neg hmem]
          have hc0 : F.coeff α0 = 0 := MvPolynomial.notMem_support_iff.mp hmem
          change 0 = ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) * ((F.coeff α0 : ℤ) : ℂ)
          rw [hc0]
          simp
      · rw [if_neg hnn]
        simp only [Int.cast_zero, mul_zero]
        apply Finset.sum_eq_zero
        intro α _
        rw [if_neg]
        intro h
        apply hnn
        intro i
        rw [← h i]
        exact Int.natCast_nonneg _
    have hsum_st :
        (∑ σ : Equiv.Perm (Fin 7), ∑ τ : Equiv.Perm (Fin 7),
          ∑ α ∈ F.support, if k (σ, τ, α) = 0 then c (σ, τ, α) else 0) =
        ∑ τ : Equiv.Perm (Fin 7), ∑ σ : Equiv.Perm (Fin 7),
          ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
            (coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) : ℂ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      apply Finset.sum_congr rfl
      intro σ _
      exact hinner σ τ
    rw [hsum_st]
    have htau : ∀ τ : Equiv.Perm (Fin 7),
        (∑ σ : Equiv.Perm (Fin 7),
          ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
            (coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) : ℂ)) =
          (altCoeff (fun _ => n) F : ℂ) := by
      intro τ
      rw [altCoeff, Int.cast_sum]
      refine Fintype.sum_equiv (Equiv.mulRight τ).symm _ _ ?_
      intro σ
      let π : Equiv.Perm (Fin 7) := σ * τ⁻¹
      change ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
          (coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) : ℂ) =
        (((Equiv.Perm.sign π : ℤ) * coeffInt F (fun i => (n : ℤ) + (i : ℤ) - (π i : ℤ)) : ℤ) : ℂ)
      have hsgn : (Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) = (Equiv.Perm.sign π : ℤ) := by
        have h1 : σ = π * τ := by simp [π]
        rw [h1, map_mul]
        have hsq : ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        calc
          ((Equiv.Perm.sign π * Equiv.Perm.sign τ : ℤˣ) : ℤ) * (Equiv.Perm.sign τ : ℤ)
            = (Equiv.Perm.sign π : ℤ) * ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) := by
                push_cast; ring
          _ = (Equiv.Perm.sign π : ℤ) := by rw [hsq, mul_one]
      have hcoeff : coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) =
          coeffInt F (fun i => (n : ℤ) + (i : ℤ) - (π i : ℤ)) := by
        have heq : (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) =
            (fun j : Fin 7 => (n : ℤ) + (j : ℤ) - (π j : ℤ)) ∘ τ := by
          ext i
          simp [π]
        rw [heq]
        exact coeffInt_rename_eq τ F (hSym τ) _
      rw [hsgn, hcoeff]
      push_cast
      rfl
    simp_rw [htau]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    simp [nsmul_eq_mul]
  rw [hre, hval_c]
  have hpi : (2 * Real.pi : ℂ) ^ 6 = (((2 * Real.pi) ^ 6 : ℝ) : ℂ) := by push_cast; rfl
  rw [hpi, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  push_cast
  have hfac : (Nat.factorial 7 : ℝ) ≠ 0 := by positivity
  have hpi6 : (2 * Real.pi) ^ 6 ≠ 0 := by positivity
  field_simp

/-! ### Part 3: Combinatorial Path Count Recurrence and Polynomial Identity -/

private noncomputable def SPoly : MvPolynomial (Fin 7) ℤ := ∑ i : Fin 7, X i

private noncomputable def Phi : ℕ → MvPolynomial (Fin 7) ℤ → MvPolynomial (Fin 7) ℤ
  | 0, _ => 1
  | m + 1, x => SPoly * (SPoly + x) ^ m

private noncomputable def PPoly (p : Fin 7 → ℕ) : MvPolynomial (Fin 7) ℤ :=
  ∏ i : Fin 7, Phi (p i) (X i)

private lemma SPoly_rename (τ : Equiv.Perm (Fin 7)) :
    MvPolynomial.rename τ SPoly = SPoly := by
  unfold SPoly
  rw [map_sum]
  simp_rw [MvPolynomial.rename_X]
  exact Equiv.sum_comp τ (fun i : Fin 7 => (X i : MvPolynomial (Fin 7) ℤ))

private lemma SPoly_ne_zero : SPoly ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 7) 1)) h
  rw [SPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at h0
  rw [Finset.sum_eq_single (0 : Fin 7)] at h0
  · simp [MvPolynomial.coeff_X] at h0
  · intro b _ hb
    rw [MvPolynomial.coeff_X]
    rw [if_neg]
    intro heq
    have := congrArg (fun f => f b) heq
    simp [hb] at this
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma phi_geom_sum (m : ℕ) (hm : 1 ≤ m) (x : MvPolynomial (Fin 7) ℤ) :
    ∑ q ∈ Finset.range m, Phi q x * x ^ (m - q) = x * (SPoly + x) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction k with
  | zero =>
    simp [Phi]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ q ∈ Finset.range (k + 1), Phi q x * x ^ (k + 2 - q) =
        x * ∑ q ∈ Finset.range (k + 1), Phi q x * x ^ (k + 1 - q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      have hqk : q < k + 1 := Finset.mem_range.mp hq
      have hexp : k + 2 - q = (k + 1 - q) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hshift, ih (by omega)]
    simp only [Nat.succ_sub_one, Phi]
    have hexp : k + 1 + 1 - (k + 1) = 1 := by omega
    rw [hexp, pow_one, pow_succ]
    ring

private lemma altCoeff_X_mul_vanish (p : Fin 7 → ℕ) (hp : Monotone p) (i : Fin 7)
    (hpi : p i = 0) (Q : MvPolynomial (Fin 7) ℤ) :
    altCoeff p (X i * Q) = 0 := by
  unfold altCoeff
  apply Finset.sum_eq_zero
  intro π _
  have hzero : coeffInt (X i * Q) (fun j => (p j : ℤ) + (j : ℤ) - (π j : ℤ)) = 0 := by
    have hpow : X i * Q = X i ^ 1 * Q := by simp
    rw [hpow, coeffInt_X_pow_mul]
    unfold coeffInt
    rw [if_neg]
    intro hall
    have hle_j : ∀ j : Fin 7, j.1 ≤ i.1 → (π j).1 ≤ j.1 := by
      intro j hj
      have hpj : p j = 0 := by
        have hle := hp (show j ≤ i from hj)
        omega
      have hnn := hall j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, hpj, Nat.cast_zero, zero_add, Nat.cast_one] at hnn
        omega
      · simp only [Function.update_of_ne hji, hpj, Nat.cast_zero, zero_add] at hnn
        omega
    have hlt_i : (π i).1 < i.1 := by
      have hnn := hall i
      simp only [Function.update_self, hpi, Nat.cast_zero, zero_add, Nat.cast_one] at hnn
      omega
    let S : Finset (Fin 7) := Finset.univ.filter (fun j : Fin 7 => j.1 ≤ i.1)
    let T : Finset (Fin 7) := Finset.univ.filter (fun j : Fin 7 => j.1 < i.1)
    have hmaps : Set.MapsTo π S T := by
      intro j hj
      simp only [S, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases hji : j = i
      · subst hji; exact hlt_i
      · have hlt : j.1 < i.1 := by omega
        have := hle_j j hj
        omega
    have hcard : S.card ≤ T.card := Finset.card_le_card_of_injOn π hmaps π.injective.injOn
    have hST : T ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        omega
      · intro heq
        have hiS : i ∈ S := by simp [S]
        rw [← heq] at hiS
        simp [T] at hiS
    have := Finset.card_lt_card hST
    omega
  rw [hzero, mul_zero]

private lemma altCoeff_swap_vanish (p : Fin 7 → ℕ) (i j : Fin 7) (hij : i ≠ j)
    (d : ℕ) (R : MvPolynomial (Fin 7) ℤ)
    (hR : MvPolynomial.rename (Equiv.swap i j) R = R)
    (heq : (p i : ℤ) + (i : ℤ) - (d : ℤ) = (p j : ℤ) + (j : ℤ)) :
    altCoeff p (X i ^ d * R) = 0 := by
  let τ : Equiv.Perm (Fin 7) := Equiv.swap i j
  have hterm : ∀ π : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign π : ℤ) *
          coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ)) =
        - ((Equiv.Perm.sign (π * τ) : ℤ) *
          coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - ((π * τ) k : ℤ))) := by
    intro π
    have hsgn : (Equiv.Perm.sign (π * τ) : ℤ) = -(Equiv.Perm.sign π : ℤ) := by
      rw [map_mul, Equiv.Perm.sign_swap hij]
      push_cast
      ring
    rw [hsgn]
    rw [coeffInt_X_pow_mul, coeffInt_X_pow_mul]
    have hβ : Function.update (fun k => (p k : ℤ) + (k : ℤ) - ((π * τ) k : ℤ)) i
        ((p i : ℤ) + (i : ℤ) - ((π * τ) i : ℤ) - (d : ℤ)) =
      (Function.update (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ)) i
        ((p i : ℤ) + (i : ℤ) - (π i : ℤ) - (d : ℤ))) ∘ τ := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, Function.comp_apply, τ, Equiv.Perm.mul_apply,
          Equiv.swap_apply_left]
        rw [Function.update_of_ne hij.symm]
        omega
      · rw [Function.update_of_ne hki]
        by_cases hkj : k = j
        · subst hkj
          simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Function.update_self]
          omega
        · simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hki hkj, Function.update_of_ne hki]
    rw [hβ, coeffInt_rename_eq τ R hR]
    ring
  have hneg : altCoeff p (X i ^ d * R) = - altCoeff p (X i ^ d * R) := by
    unfold altCoeff
    calc
      ∑ π : Equiv.Perm (Fin 7), (Equiv.Perm.sign π : ℤ) *
          coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ))
        = ∑ π : Equiv.Perm (Fin 7), - ((Equiv.Perm.sign (π * τ) : ℤ) *
            coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - ((π * τ) k : ℤ))) := by
            apply Finset.sum_congr rfl; intro π _; exact hterm π
      _ = - ∑ π : Equiv.Perm (Fin 7), (Equiv.Perm.sign (π * τ) : ℤ) *
            coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - ((π * τ) k : ℤ)) := by
            rw [Finset.sum_neg_distrib]
      _ = - ∑ π : Equiv.Perm (Fin 7), (Equiv.Perm.sign π : ℤ) *
            coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ)) := by
            congr 1
            exact Equiv.sum_comp (Equiv.mulRight τ) (fun π : Equiv.Perm (Fin 7) =>
              (Equiv.Perm.sign π : ℤ) *
                coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ)))
  omega

private def lowerBound (p : Fin 7 → ℕ) (i : Fin 7) : ℕ :=
  if h : 0 < i.1 then p ⟨i.1 - 1, by omega⟩ else 0

private lemma altCoeff_PPoly_zero : altCoeff (fun _ => 0) (PPoly (fun _ => 0)) = 1 := by
  have hP0 : PPoly (fun _ => 0) = 1 := by simp [PPoly, Phi]
  rw [hP0]
  unfold altCoeff
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 7))]
  · have hzero_fn : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 7 => (0 : ℕ))) = 0 := by
      ext i; rfl
    simp [coeffInt, hzero_fn, MvPolynomial.coeff_one]
  · intro π _ hπ
    have h0 : coeffInt 1 (fun i => ((0 : ℕ) : ℤ) + (i : ℤ) - (π i : ℤ)) = 0 := by
      unfold coeffInt
      by_cases hnn : ∀ i : Fin 7, 0 ≤ ((0 : ℕ) : ℤ) + (i : ℤ) - (π i : ℤ)
      · exfalso
        apply hπ
        ext i
        have hle : ∀ j : Fin 7, (π j).1 ≤ j.1 := by
          intro j
          have := hnn j
          omega
        have hsum : ∑ j : Fin 7, (π j).1 = ∑ j : Fin 7, j.1 :=
          Equiv.sum_comp π (fun j : Fin 7 => j.1)
        have heq := Finset.sum_eq_sum_iff_of_le (fun j _ => hle j) |>.mp hsum i (Finset.mem_univ i)
        simpa using heq
      · rw [if_neg hnn]
    rw [h0, mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma altCoeff_PPoly_recurrence (p : Fin 7 → ℕ) (hp : Monotone p)
    (hpnz : p ≠ fun _ => 0) :
    altCoeff p (PPoly p) =
      ∑ i : Fin 7, ∑ q ∈ Finset.Ico (lowerBound p i) (p i),
        altCoeff (Function.update p i q) (PPoly (Function.update p i q)) := by
  classical
  -- Step A: SPoly divides PPoly p because some coordinate is positive
  have hex_pos : ∃ r : Fin 7, 0 < p r := by
    by_contra hall
    push Not at hall
    apply hpnz
    ext r
    have := hall r
    omega
  obtain ⟨r0, hr0⟩ := hex_pos
  obtain ⟨m0, hm0⟩ := Nat.exists_eq_succ_of_ne_zero hr0.ne'
  let Qp : MvPolynomial (Fin 7) ℤ :=
    (SPoly + X r0) ^ m0 * ∏ j ∈ Finset.univ.erase r0, Phi (p j) (X j)
  have hP_eq_SQ : PPoly p = SPoly * Qp := by
    unfold PPoly
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0), hm0, Phi]
    simp only [Qp]
    ring
  -- Step B: For every i with p i ≥ 1, sum over q ∈ range (p i)
  have hbranch_pos : ∀ i : Fin 7, 1 ≤ p i →
      SPoly * (∑ q ∈ Finset.range (p i), X i ^ (p i - q) * PPoly (Function.update p i q)) =
        X i * PPoly p := by
    intro i hpi
    have hfac : ∀ q ∈ Finset.range (p i),
        X i ^ (p i - q) * PPoly (Function.update p i q) =
          (∏ j ∈ Finset.univ.erase i, Phi (p j) (X j)) * (Phi q (X i) * X i ^ (p i - q)) := by
      intro q _
      unfold PPoly
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [Function.update_self]
      have her : ∏ j ∈ Finset.univ.erase i, Phi (Function.update p i q j) (X j) =
          ∏ j ∈ Finset.univ.erase i, Phi (p j) (X j) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [her]
      ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, phi_geom_sum (p i) hpi (X i)]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p i ≠ 0)
    unfold PPoly
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hm, Phi]
    simp only [Nat.succ_sub_one]
    ring
  -- Step C: Exact polynomial identity after canceling SPoly
  have hpoly_id :
      PPoly p =
        (∑ i ∈ Finset.univ.filter (fun i : Fin 7 => 1 ≤ p i),
          ∑ q ∈ Finset.range (p i), X i ^ (p i - q) * PPoly (Function.update p i q)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => p i = 0), X i * Qp := by
    apply mul_left_cancel₀ SPoly_ne_zero
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin 7 => 1 ≤ p i),
        SPoly * ∑ q ∈ Finset.range (p i), X i ^ (p i - q) * PPoly (Function.update p i q)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => 1 ≤ p i), X i * PPoly p := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hbranch_pos i (Finset.mem_filter.mp hi).2
    have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 7 => p i = 0), SPoly * (X i * Qp)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => p i = 0), X i * PPoly p := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hP_eq_SQ]
      ring
    rw [h1, h2]
    have hunion : (Finset.univ.filter (fun i : Fin 7 => 1 ≤ p i)) ∪
        (Finset.univ.filter (fun i : Fin 7 => p i = 0)) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin 7 => 1 ≤ p i))
        (Finset.univ.filter (fun i : Fin 7 => p i = 0)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    rw [← Finset.sum_union hdisj, hunion, ← Finset.sum_mul]
    rfl
  -- Step D: Apply altCoeff to hpoly_id
  rw [hpoly_id, altCoeff_add, altCoeff_sum, altCoeff_sum]
  have hzero_part : (∑ i ∈ Finset.univ.filter (fun i : Fin 7 => p i = 0),
      altCoeff p (X i * Qp)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact altCoeff_X_mul_vanish p hp i (Finset.mem_filter.mp hi).2 Qp
  rw [hzero_part, add_zero]
  -- Step E: For each i, show the tail q < lowerBound p i vanishes and the head equals the recurrence
  have hshift_term : ∀ (i : Fin 7) (q : ℕ), q < p i →
      altCoeff p (X i ^ (p i - q) * PPoly (Function.update p i q)) =
        altCoeff (Function.update p i q) (PPoly (Function.update p i q)) := by
    intro i q hq
    unfold altCoeff
    apply Finset.sum_congr rfl
    intro π _
    rw [coeffInt_X_pow_mul]
    congr 2
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      omega
    · simp [Function.update_of_ne hji]
  have htail_vanish : ∀ i : Fin 7, 1 ≤ p i →
      altCoeff p (∑ q ∈ Finset.range (lowerBound p i),
        X i ^ (p i - q) * PPoly (Function.update p i q)) = 0 := by
    intro i _
    by_cases hlb : lowerBound p i = 0
    · simp [hlb, altCoeff, coeffInt]
    · have hi0 : 0 < i.1 := by
        by_contra h0
        simp [lowerBound, h0] at hlb
      let iprev : Fin 7 := ⟨i.1 - 1, by omega⟩
      have hlb_eq : lowerBound p i = p iprev := by
        simp [lowerBound, hi0, iprev]
      have hprev_pos : 1 ≤ p iprev := by omega
      have hprev_le : p iprev ≤ p i := hp (show iprev ≤ i by simp [iprev, Fin.le_def])
      have hne : i ≠ iprev := by
        intro heq
        have := congrArg Fin.val heq
        simp [iprev] at this
        omega
      have hsum_eq :
          (∑ q ∈ Finset.range (lowerBound p i), X i ^ (p i - q) * PPoly (Function.update p i q)) =
            X i ^ (p i - p iprev + 1) *
              (SPoly * (SPoly + X iprev) ^ (p iprev - 1) * (SPoly + X i) ^ (p iprev - 1) *
                ∏ j ∈ (Finset.univ.erase i).erase iprev, Phi (p j) (X j)) := by
        rw [hlb_eq]
        have hfac : ∀ q ∈ Finset.range (p iprev),
            X i ^ (p i - q) * PPoly (Function.update p i q) =
              X i ^ (p i - p iprev) *
                (∏ j ∈ Finset.univ.erase i, Phi (p j) (X j)) *
                (Phi q (X i) * X i ^ (p iprev - q)) := by
          intro q hq
          have hqlt : q < p iprev := Finset.mem_range.mp hq
          unfold PPoly
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
          have her : ∏ j ∈ Finset.univ.erase i, Phi (Function.update p i q j) (X j) =
              ∏ j ∈ Finset.univ.erase i, Phi (p j) (X j) := by
            apply Finset.prod_congr rfl
            intro j hj
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [her]
          have hexp : p i - q = (p i - p iprev) + (p iprev - q) := by omega
          rw [hexp, pow_add]
          ring
        rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, phi_geom_sum (p iprev) hprev_pos (X i)]
        have hmem_prev : iprev ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hmem_prev]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p iprev ≠ 0)
        rw [hm, Phi]
        simp only [Nat.succ_sub_one]
        rw [pow_succ]
        ring
      rw [hsum_eq]
      apply altCoeff_swap_vanish p i iprev hne (p i - p iprev + 1)
      · let τ := Equiv.swap i iprev
        change MvPolynomial.rename τ _ = _
        rw [map_mul, map_mul, map_mul, SPoly_rename τ, map_pow, map_pow, map_add, map_add,
          SPoly_rename τ, MvPolynomial.rename_X, MvPolynomial.rename_X]
        have hτ1 : τ iprev = i := Equiv.swap_apply_right i iprev
        have hτ2 : τ i = iprev := Equiv.swap_apply_left i iprev
        rw [hτ1, hτ2]
        have hprod_sym :
            MvPolynomial.rename τ (∏ j ∈ (Finset.univ.erase i).erase iprev, Phi (p j) (X j)) =
              ∏ j ∈ (Finset.univ.erase i).erase iprev, Phi (p j) (X j) := by
          rw [map_prod]
          apply Finset.prod_congr rfl
          intro j hj
          have hj_ne_prev : j ≠ iprev := Finset.ne_of_mem_erase hj
          have hj_ne_i : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne hj_ne_i hj_ne_prev
          cases hpj : p j with
          | zero => simp [Phi]
          | succ m =>
            simp only [Phi, map_mul, SPoly_rename τ, map_pow, map_add, MvPolynomial.rename_X, hτj]
        rw [hprod_sym]
        ring
      · have hval : (iprev : ℕ) = i.1 - 1 := rfl
        rw [hval]
        omega
  -- Combine filtered sum with full Fin 7 sum (for p i = 0, Ico is empty)
  have hmain_eq :
      (∑ i ∈ Finset.univ.filter (fun i : Fin 7 => 1 ≤ p i),
        altCoeff p (∑ q ∈ Finset.range (p i), X i ^ (p i - q) * PPoly (Function.update p i q))) =
      ∑ i : Fin 7, ∑ q ∈ Finset.Ico (lowerBound p i) (p i),
        altCoeff (Function.update p i q) (PPoly (Function.update p i q)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 7 => 1 ≤ p i)]
    have hzero_rhs :
        (∑ i ∈ Finset.univ.filter (fun i : Fin 7 => ¬ 1 ≤ p i),
          ∑ q ∈ Finset.Ico (lowerBound p i) (p i),
            altCoeff (Function.update p i q) (PPoly (Function.update p i q))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hpi0 : p i = 0 := by
        have := (Finset.mem_filter.mp hi).2
        omega
      simp [hpi0]
    rw [hzero_rhs, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hpi : 1 ≤ p i := (Finset.mem_filter.mp hi).2
    have hlb_le : lowerBound p i ≤ p i := by
      unfold lowerBound
      split_ifs with h0
      · exact hp (show (⟨i.1 - 1, by omega⟩ : Fin 7) ≤ i by simp [Fin.le_def])
      · omega
    have hrange_split :
        (∑ q ∈ Finset.range (p i), X i ^ (p i - q) * PPoly (Function.update p i q)) =
          (∑ q ∈ Finset.range (lowerBound p i), X i ^ (p i - q) * PPoly (Function.update p i q)) +
          ∑ q ∈ Finset.Ico (lowerBound p i) (p i), X i ^ (p i - q) * PPoly (Function.update p i q) := by
      rw [← Finset.sum_union]
      · congr 1
        ext q
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_range, Finset.mem_Ico] at hq1 hq2
        omega
    rw [hrange_split, altCoeff_add, htail_vanish i hpi, zero_add, altCoeff_sum]
    apply Finset.sum_congr rfl
    intro q hq
    exact hshift_term i q (Finset.mem_Ico.mp hq).2
  exact hmain_eq

/-! ### Part 4: Path Counting Recurrence and Equality with `altCoeff` -/

private def IsPathFrom (p : Fin 7 → ℕ) (L : List (Fin 7 → ℕ)) : Prop :=
  L.head? = some p ∧ L.getLast? = some (fun _ => 0) ∧
    L.IsChain OMA.S_oeis_a227598.Step ∧ ∀ x ∈ L, Monotone x

private def PathsFrom (p : Fin 7 → ℕ) : Set (List (Fin 7 → ℕ)) :=
  {L | IsPathFrom p L}

private lemma monotone_update_of_mem_Ico {p : Fin 7 → ℕ} (hp : Monotone p)
    {i : Fin 7} {q : ℕ} (hq : q ∈ Finset.Ico (lowerBound p i) (p i)) :
    Monotone (Function.update p i q) := by
  have hlo : lowerBound p i ≤ q := (Finset.mem_Ico.mp hq).1
  have hhi : q < p i := (Finset.mem_Ico.mp hq).2
  intro a b hab
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = a
    · subst hb; simp
    · rw [Function.update_self, Function.update_of_ne hb]
      exact le_trans hhi.le (hp hab)
  · rw [Function.update_of_ne ha]
    by_cases hb : b = i
    · subst hb
      rw [Function.update_self]
      have hai : a.1 < b.1 := lt_of_le_of_ne hab (fun h => ha (Fin.ext h))
      have hb0 : 0 < b.1 := by omega
      have hlo' : p ⟨b.1 - 1, by omega⟩ ≤ q := by simpa [lowerBound, hb0] using hlo
      have hale : a ≤ ⟨b.1 - 1, by omega⟩ := by simp [Fin.le_def]; omega
      exact le_trans (hp hale) hlo'
    · rw [Function.update_of_ne hb]
      exact hp hab

private lemma pathsFrom_zero :
    PathsFrom (fun _ => 0) = {[(fun _ => 0)]} := by
  ext L
  simp only [PathsFrom, Set.mem_ofPred_eq, IsPathFrom, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hhead, _, hchain, _⟩
    cases L with
    | nil => simp at hhead
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst x
      cases t with
      | nil => rfl
      | cons y t' =>
        simp only [List.isChain_cons_cons] at hchain
        rcases hchain.1 with ⟨i, hi, _⟩
        simp only at hi
        omega
  · rintro rfl
    refine ⟨rfl, rfl, List.IsChain.singleton _, ?_⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact monotone_const

private lemma pathsFrom_eq_biUnion (p : Fin 7 → ℕ) (hp : Monotone p) (hpnz : p ≠ fun _ => 0) :
    PathsFrom p =
      ⋃ i : Fin 7, ⋃ q ∈ Finset.Ico (lowerBound p i) (p i),
        (List.cons p) '' PathsFrom (Function.update p i q) := by
  ext L
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hL
    rcases hL with ⟨hhead, hlast, hchain, hmono⟩
    cases L with
    | nil => simp at hhead
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst x
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact (hpnz hlast).elim
      | cons r t' =>
        simp only [List.isChain_cons_cons] at hchain
        rcases hchain.1 with ⟨i, hri, hreq⟩
        have hr_eq : r = Function.update p i (r i) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · rw [Function.update_of_ne hj]; exact hreq j hj
        have hrmono : Monotone r := hmono r (by simp)
        have hlo : lowerBound p i ≤ r i := by
          unfold lowerBound
          split_ifs with hi0
          · let iprev : Fin 7 := ⟨i.1 - 1, by omega⟩
            have hne : iprev ≠ i := by intro h; have := congrArg Fin.val h; simp [iprev] at this; omega
            have h1 := hrmono (show iprev ≤ i by simp [iprev, Fin.le_def])
            rwa [hreq iprev hne] at h1
          · exact Nat.zero_le _
        refine ⟨i, r i, Finset.mem_Ico.mpr ⟨hlo, hri⟩, r :: t', ?_, rfl⟩
        refine ⟨congrArg Option.some hr_eq, ?_, hchain.2, ?_⟩
        · simpa [List.getLast?_cons_cons] using hlast
        · intro y hy
          exact hmono y (List.mem_cons_of_mem p hy)
  · rintro ⟨i, q, hq, t, ht, rfl⟩
    rcases ht with ⟨hthead, htlast, htchain, htmono⟩
    cases t with
    | nil => simp at hthead
    | cons r t' =>
      simp only [List.head?_cons, Option.some.injEq] at hthead
      subst hthead
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simpa [List.getLast?_cons_cons] using htlast
      · simp only [List.isChain_cons_cons]
        refine ⟨⟨i, ?_, ?_⟩, htchain⟩
        · simp only [Function.update_self]
          exact (Finset.mem_Ico.mp hq).2
        · intro j hj
          exact Function.update_of_ne hj _ _
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hp
        · exact htmono y (by simp [hy])

private lemma pathsFrom_finite_and_eq_altCoeff :
    ∀ s : ℕ, ∀ p : Fin 7 → ℕ, (∑ i : Fin 7, p i) = s → Monotone p →
      (PathsFrom p).Finite ∧ ((PathsFrom p).ncard : ℤ) = altCoeff p (PPoly p) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro p hs hp
    by_cases hpnz : p = fun _ => 0
    · subst hpnz
      rw [pathsFrom_zero, altCoeff_PPoly_zero]
      exact ⟨Set.finite_singleton _, by simp⟩
    · let S_idx : Finset (Σ i : Fin 7, ℕ) :=
        Finset.univ.sigma (fun i => Finset.Ico (lowerBound p i) (p i))
      have hsub : ∀ u ∈ S_idx,
          (PathsFrom (Function.update p u.1 u.2)).Finite ∧
          ((PathsFrom (Function.update p u.1 u.2)).ncard : ℤ) =
            altCoeff (Function.update p u.1 u.2) (PPoly (Function.update p u.1 u.2)) := by
        intro u hu
        have hu_mem : u.2 ∈ Finset.Ico (lowerBound p u.1) (p u.1) := (Finset.mem_sigma.mp hu).2
        have hu_lt : u.2 < p u.1 := (Finset.mem_Ico.mp hu_mem).2
        have hsum_lt : (∑ j : Fin 7, Function.update p u.1 u.2 j) < s := by
          rw [← hs]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u.1),
              ← Finset.add_sum_erase Finset.univ p (Finset.mem_univ u.1)]
          rw [Function.update_self]
          have her : ∑ j ∈ Finset.univ.erase u.1, Function.update p u.1 u.2 j =
              ∑ j ∈ Finset.univ.erase u.1, p j := by
            apply Finset.sum_congr rfl
            intro j hj
            exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          rw [her]
          omega
        exact ih _ hsum_lt (Function.update p u.1 u.2) rfl (monotone_update_of_mem_Ico hp hu_mem)
      have hunion : PathsFrom p =
          ⋃ u ∈ S_idx, (List.cons p) '' PathsFrom (Function.update p u.1 u.2) := by
        rw [pathsFrom_eq_biUnion p hp hpnz]
        ext L
        simp [S_idx]
      have hfin_each : ∀ u ∈ S_idx,
          ((List.cons p) '' PathsFrom (Function.update p u.1 u.2)).Finite := fun u hu =>
        (hsub u hu).1.image _
      have hfin : (PathsFrom p).Finite := by
        rw [hunion]
        exact S_idx.finite_toSet.biUnion hfin_each
      have hdisj : Set.PairwiseDisjoint (↑S_idx : Set (Σ i : Fin 7, ℕ))
          (fun u => (List.cons p) '' PathsFrom (Function.update p u.1 u.2)) := by
        intro u hu v hv huv
        rw [Function.onFun, Set.disjoint_left]
        rintro L ⟨t1, ht1, rfl⟩ ⟨t2, ht2, heq⟩
        have ht12 : t1 = t2 := ((List.cons.inj heq).2).symm
        subst ht12
        have hhead1 : t1.head? = some (Function.update p u.1 u.2) := ht1.1
        have hhead2 : t1.head? = some (Function.update p v.1 v.2) := ht2.1
        rw [hhead1] at hhead2
        have hupd : Function.update p u.1 u.2 = Function.update p v.1 v.2 :=
          Option.some.inj hhead2
        have hu_lt : u.2 < p u.1 := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hu).2).2
        by_cases h1 : u.1 = v.1
        · cases u with | mk ui uq =>
          cases v with | mk vi vq =>
          simp only at h1
          subst h1
          have h2 := congrFun hupd ui
          simp only [Function.update_self] at h2
          subst h2
          exact huv rfl
        · have h2 := congrFun hupd u.1
          simp only [Function.update_self, Function.update_of_ne h1] at h2
          omega
      have hncard : (PathsFrom p).ncard =
          ∑ u ∈ S_idx, (PathsFrom (Function.update p u.1 u.2)).ncard := by
        rw [hunion]
        have hbi_gen : ∀ (T : Finset (Σ i : Fin 7, ℕ)),
            (∀ u ∈ T, ((List.cons p) '' PathsFrom (Function.update p u.1 u.2)).Finite) →
            Set.PairwiseDisjoint (↑T : Set (Σ i : Fin 7, ℕ))
              (fun u => (List.cons p) '' PathsFrom (Function.update p u.1 u.2)) →
            (⋃ u ∈ T, (List.cons p) '' PathsFrom (Function.update p u.1 u.2)).ncard =
              ∑ u ∈ T, ((List.cons p) '' PathsFrom (Function.update p u.1 u.2)).ncard := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _ _; simp
          | insert u s hu ih_s =>
            intro hfin_ins hdisj_ins
            have hdisj_s : Set.PairwiseDisjoint (↑s : Set (Σ i : Fin 7, ℕ))
                (fun v => (List.cons p) '' PathsFrom (Function.update p v.1 v.2)) :=
              hdisj_ins.subset (fun x hx => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
            have hfin_s : ∀ v ∈ s,
                ((List.cons p) '' PathsFrom (Function.update p v.1 v.2)).Finite :=
              fun v hv => hfin_ins v (Finset.mem_insert_of_mem hv)
            have hdisj_u : Disjoint
                ((List.cons p) '' PathsFrom (Function.update p u.1 u.2))
                (⋃ v ∈ s, (List.cons p) '' PathsFrom (Function.update p v.1 v.2)) := by
              rw [Set.disjoint_iUnion_right]
              intro v
              rw [Set.disjoint_iUnion_right]
              intro hv
              exact hdisj_ins (Finset.mem_coe.mpr (Finset.mem_insert_self u s))
                (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hv)) (fun h => hu (h ▸ hv))
            have hsplit : (⋃ v ∈ insert u s, (List.cons p) '' PathsFrom (Function.update p v.1 v.2)) =
                ((List.cons p) '' PathsFrom (Function.update p u.1 u.2)) ∪
                  ⋃ v ∈ s, (List.cons p) '' PathsFrom (Function.update p v.1 v.2) := by
              ext L
              simp
            rw [hsplit, Set.ncard_union_eq hdisj_u (hfin_ins u (Finset.mem_insert_self u s))
              (s.finite_toSet.biUnion hfin_s), Finset.sum_insert hu]
            congr 1
            exact ih_s hfin_s hdisj_s
        rw [hbi_gen S_idx hfin_each hdisj]
        apply Finset.sum_congr rfl
        intro u _
        exact Set.ncard_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
      refine ⟨hfin, ?_⟩
      rw [hncard, Nat.cast_sum, altCoeff_PPoly_recurrence p hp hpnz]
      dsimp only [S_idx]
      rw [Finset.sum_sigma']
      apply Finset.sum_congr rfl
      intro u hu
      exact (hsub u hu).2

/-! ### Part 5: Multinomial Coefficient and Rectangular Hook-Length Formula -/

private lemma descPochhammer_monic_and_deg (k : ℕ) :
    (descPochhammer ℝ k).Monic ∧ (descPochhammer ℝ k).natDegree = k := by
  induction k with
  | zero => simp [descPochhammer]
  | succ k ih =>
    rw [descPochhammer_succ_right, show (k : Polynomial ℝ) = Polynomial.C (k : ℝ) by simp]
    have hlin_mon : (Polynomial.X - Polynomial.C (k : ℝ)).Monic := Polynomial.monic_X_sub_C _
    have hlin_deg : (Polynomial.X - Polynomial.C (k : ℝ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    refine ⟨ih.1.mul hlin_mon, ?_⟩
    rw [Polynomial.natDegree_mul ih.1.ne_zero hlin_mon.ne_zero, ih.2, hlin_deg]

private lemma coeff_SPoly_pow (m : ℕ) (d : Fin 7 →₀ ℕ) :
    (SPoly ^ m).coeff d = if (∑ i : Fin 7, d i) = m then (Nat.multinomial Finset.univ d : ℤ) else 0 := by
  unfold SPoly
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i : Fin 7 => (X i : MvPolynomial (Fin 7) ℤ)) m]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ k ∈ Finset.univ.piAntidiag m,
      MvPolynomial.coeff d ((Nat.multinomial Finset.univ k : MvPolynomial (Fin 7) ℤ) *
        ∏ i : Fin 7, (X i : MvPolynomial (Fin 7) ℤ) ^ k i) =
      if k = (d : Fin 7 → ℕ) then (Nat.multinomial Finset.univ k : ℤ) else 0 := by
    intro k _
    have hmono : (∏ i : Fin 7, (X i : MvPolynomial (Fin 7) ℤ) ^ k i) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) (1 : ℤ) := by
      have hprod_gen : ∀ (s : Finset (Fin 7)),
          (∏ i ∈ s, (X i : MvPolynomial (Fin 7) ℤ) ^ k i) =
            MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (k i)) (1 : ℤ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, one_mul]
      rw [hprod_gen Finset.univ]
      apply congrArg (fun m => MvPolynomial.monomial m (1 : ℤ))
      ext j
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [hmono, show (Nat.multinomial Finset.univ k : MvPolynomial (Fin 7) ℤ) =
          MvPolynomial.C (Nat.multinomial Finset.univ k : ℤ) by simp,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.equivFunOnFinite.symm k = d ↔ k = (d : Fin 7 → ℕ) := by
      constructor
      · intro h; ext j; simpa using congrArg (fun f => f j) h
      · intro h; ext j; simpa using congrFun h j
    rw [if_congr hiff rfl rfl]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_ite_eq']
  by_cases hsum : (∑ i : Fin 7, d i) = m
  · rw [if_pos hsum, if_pos]
    rw [Finset.mem_piAntidiag]
    exact ⟨hsum, fun _ _ => Finset.mem_univ _⟩
  · rw [if_neg hsum, if_neg]
    intro hmem
    rw [Finset.mem_piAntidiag] at hmem
    exact hsum hmem.1

private lemma hook_formula_altCoeff (n : ℕ) :
    (((7 * n).factorial : ℝ) * (∏ j ∈ Finset.range 7, (j.factorial : ℝ))) /
      (∏ j ∈ Finset.range 7, ((n + j).factorial : ℝ)) =
      (altCoeff (fun _ => n) (SPoly ^ (7 * n)) : ℝ) := by
  have hden_ne : (∏ j ∈ Finset.range 7, ((n + j).factorial : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hden_ne]
  have hprod_fin : (∏ j ∈ Finset.range 7, ((n + j).factorial : ℝ)) =
      ∏ i : Fin 7, ((n + i.1).factorial : ℝ) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => ((n + j).factorial : ℝ)) 7]
  rw [hprod_fin]
  have hterm : ∀ π : Equiv.Perm (Fin 7),
      (coeffInt (SPoly ^ (7 * n)) (fun i => (n : ℤ) + (i : ℤ) - (π i : ℤ)) : ℝ) *
        (∏ i : Fin 7, ((n + i.1).factorial : ℝ)) =
      ((7 * n).factorial : ℝ) *
        ∏ i : Fin 7, (((n + i.1).descFactorial (π i).1 : ℕ) : ℝ) := by
    intro π
    unfold coeffInt
    by_cases hnn : ∀ i : Fin 7, 0 ≤ (n : ℤ) + (i : ℤ) - (π i : ℤ)
    · rw [if_pos hnn]
      let d : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun i => ((n : ℤ) + (i : ℤ) - (π i : ℤ)).toNat)
      have hdi : ∀ i : Fin 7, d i = n + i.1 - (π i).1 := by
        intro i
        have hi := hnn i
        change ((n : ℤ) + (i : ℤ) - (π i : ℤ)).toNat = n + i.1 - (π i).1
        omega
      have hle : ∀ i : Fin 7, (π i).1 ≤ n + i.1 := by
        intro i
        have hi := hnn i
        omega
      have hsum : ∑ i : Fin 7, d i = 7 * n := by
        have hsum_z : ∑ i : Fin 7, (d i : ℤ) = 7 * (n : ℤ) := by
          have h1 : ∀ i : Fin 7, (d i : ℤ) = (n : ℤ) + (i : ℤ) - (π i : ℤ) := by
            intro i; rw [hdi i]; have := hle i; omega
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hπ := Equiv.sum_comp π (fun i : Fin 7 => (i : ℤ))
          omega
        exact_mod_cast hsum_z
      rw [coeff_SPoly_pow (7 * n) d, if_pos hsum]
      have hmult : (∏ i : Fin 7, (d i).factorial) * Nat.multinomial Finset.univ d =
          (7 * n).factorial := by
        rw [← hsum]
        exact Nat.multinomial_spec Finset.univ d
      have hdesc : ∀ i : Fin 7,
          (d i).factorial * (n + i.1).descFactorial (π i).1 = (n + i.1).factorial := by
        intro i
        rw [hdi i]
        have := Nat.factorial_mul_descFactorial (hle i)
        simpa [Nat.mul_comm] using this
      have hprod_desc : (∏ i : Fin 7, (d i).factorial) *
          (∏ i : Fin 7, (n + i.1).descFactorial (π i).1) =
          ∏ i : Fin 7, (n + i.1).factorial := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun i _ => hdesc i)
      have hnat : Nat.multinomial Finset.univ d * (∏ i : Fin 7, (n + i.1).factorial) =
          (7 * n).factorial * (∏ i : Fin 7, (n + i.1).descFactorial (π i).1) := by
        have hpos : 0 < ∏ i : Fin 7, (d i).factorial :=
          Finset.prod_pos (fun i _ => Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_left hpos
        calc
          (∏ i : Fin 7, (d i).factorial) *
              (Nat.multinomial Finset.univ d * ∏ i : Fin 7, (n + i.1).factorial)
            = ((∏ i : Fin 7, (d i).factorial) * Nat.multinomial Finset.univ d) *
                ∏ i : Fin 7, (n + i.1).factorial := by ring
          _ = (7 * n).factorial * ((∏ i : Fin 7, (d i).factorial) *
                ∏ i : Fin 7, (n + i.1).descFactorial (π i).1) := by rw [hmult, hprod_desc]
          _ = (∏ i : Fin 7, (d i).factorial) *
                ((7 * n).factorial * ∏ i : Fin 7, (n + i.1).descFactorial (π i).1) := by ring
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hnat
      simpa [Nat.cast_mul, Nat.cast_prod] using hcast
    · rw [if_neg hnn]
      simp only [Int.cast_zero, zero_mul]
      push Not at hnn
      obtain ⟨i0, hi0⟩ := hnn
      have hlt : n + i0.1 < (π i0).1 := by omega
      have hzero : (n + i0.1).descFactorial (π i0).1 = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      symm
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hzero])
  have halt_mul : (altCoeff (fun _ => n) (SPoly ^ (7 * n)) : ℝ) *
      (∏ i : Fin 7, ((n + i.1).factorial : ℝ)) =
      ((7 * n).factorial : ℝ) *
        (Matrix.of (fun (i j : Fin 7) => (((n + i.1).descFactorial j.1 : ℕ) : ℝ))).det := by
    unfold altCoeff
    rw [Int.cast_sum, Finset.sum_mul, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    simp only [Int.cast_mul, Matrix.transpose_apply, Matrix.of_apply]
    rw [mul_assoc, hterm π]
    ring
  rw [halt_mul]
  congr 1
  have hdet_eq :
      (Matrix.of (fun (i j : Fin 7) => (((n + i.1).descFactorial j.1 : ℕ) : ℝ))).det =
        (Matrix.vandermonde (fun i : Fin 7 => ((n + i.1 : ℕ) : ℝ))).det := by
    symm
    have hv := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i : Fin 7 => ((n + i.1 : ℕ) : ℝ))
      (fun j : Fin 7 => descPochhammer ℝ j.1)
      (fun j => (descPochhammer_monic_and_deg j.1).2)
      (fun j => (descPochhammer_monic_and_deg j.1).1)
    rw [hv]
    congr 1
    ext i j
    exact descPochhammer_eval_eq_descFactorial ℝ (n + i.1) j.1
  rw [hdet_eq, Matrix.det_vandermonde]
  have hsub : ∀ i : Fin 7,
      (∏ j ∈ Finset.Ioi i, (((n + j.1 : ℕ) : ℝ) - ((n + i.1 : ℕ) : ℝ))) =
        (((∏ j ∈ Finset.Ioi i, (j.1 - i.1) : ℕ)) : ℝ) := by
    intro i
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j hj
    have hlt : i < j := Finset.mem_Ioi.mp hj
    rw [Nat.cast_sub (Fin.le_def.mp hlt.le)]
    push_cast
    ring
  simp_rw [hsub]
  rw [← Nat.cast_prod, ← Nat.cast_prod]
  exact_mod_cast (by decide :
    (∏ j ∈ Finset.range 7, j.factorial) = ∏ i : Fin 7, ∏ j ∈ Finset.Ioi i, (j.1 - i.1))

/-! ### Part 6: Assembly of `OMA.solution` -/

private lemma F_true_hom (n : ℕ) (hn : 0 < n) :
    ∀ α ∈ (SPoly ^ 7 * ∏ i : Fin 7, (SPoly + X i) ^ (n - 1)).support,
      ∑ i : Fin 7, α i = 7 * n := by
  have hS : SPoly.IsHomogeneous 1 := by
    unfold SPoly
    exact MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 (fun i _ => MvPolynomial.isHomogeneous_X ℤ i)
  have hSX : ∀ i : Fin 7, (SPoly + X i).IsHomogeneous 1 := fun i =>
    hS.add (MvPolynomial.isHomogeneous_X ℤ i)
  have hprod : (∏ i : Fin 7, (SPoly + X i) ^ (n - 1)).IsHomogeneous (∑ _i : Fin 7, (n - 1)) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ => n - 1) (fun i _ => by
      simpa using (hSX i).pow (n - 1))
  have htot : (SPoly ^ 7 * ∏ i : Fin 7, (SPoly + X i) ^ (n - 1)).IsHomogeneous (7 * n) := by
    have h1 := (hS.pow 7).mul hprod
    have hdeg : 1 * 7 + ∑ _i : Fin 7, (n - 1) = 7 * n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    rwa [hdeg] at h1
  intro α hα
  have := htot (MvPolynomial.mem_support_iff.mp hα)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this

private lemma F_true_sym (n : ℕ) (τ : Equiv.Perm (Fin 7)) :
    MvPolynomial.rename τ (SPoly ^ 7 * ∏ i : Fin 7, (SPoly + X i) ^ (n - 1)) =
      SPoly ^ 7 * ∏ i : Fin 7, (SPoly + X i) ^ (n - 1) := by
  rw [map_mul, map_pow, SPoly_rename τ, map_prod]
  congr 1
  simp_rw [map_pow, map_add, SPoly_rename τ, MvPolynomial.rename_X]
  exact Equiv.prod_comp τ (fun i : Fin 7 => (SPoly + X i) ^ (n - 1))

private lemma F_false_hom (n : ℕ) :
    ∀ α ∈ (SPoly ^ (7 * n)).support, ∑ i : Fin 7, α i = 7 * n := by
  have hS : SPoly.IsHomogeneous 1 := by
    unfold SPoly
    exact MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 (fun i _ => MvPolynomial.isHomogeneous_X ℤ i)
  have htot : (SPoly ^ (7 * n)).IsHomogeneous (7 * n) := by
    simpa using hS.pow (7 * n)
  intro α hα
  have := htot (MvPolynomial.mem_support_iff.mp hα)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this

private lemma F_false_sym (n : ℕ) (τ : Equiv.Perm (Fin 7)) :
    MvPolynomial.rename τ (SPoly ^ (7 * n)) = SPoly ^ (7 * n) := by
  rw [map_pow, SPoly_rename τ]

private lemma PPoly_const (n : ℕ) (hn : 0 < n) :
    PPoly (fun _ => n) = SPoly ^ 7 * ∏ i : Fin 7, (SPoly + X i) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold PPoly
  simp only [Phi, Nat.succ_sub_one, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private lemma eval_SPoly (x : Fin 6 → ℝ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) SPoly = ∑ i : Fin 7, z7 x i := by
  simp [SPoly]

end OMA_A227598_H1

theorem SevenPath.integrals : OMA.R_oeis_a227598_R1.H1 := by
  intro n hn
  dsimp only
  have hZ_ne : ∀ x : Fin 6 → ℝ, OMA_A227598_H1.Z7 x ≠ 0 := fun x =>
    Finset.prod_ne_zero_iff.mpr (fun i _ => OMA_A227598_H1.z7_ne_zero x i)
  constructor
  · -- Part 1: (a n : ℝ) = 7^7 * 8^(7*(n-1)) * I n true
    have ha_eq : (OMA.S_oeis_a227598.a n : ℝ) =
        (OMA_A227598_H1.altCoeff (fun _ => n)
          (OMA_A227598_H1.SPoly ^ 7 * ∏ i : Fin 7, (OMA_A227598_H1.SPoly + X i) ^ (n - 1)) : ℝ) := by
      have hpath := (OMA_A227598_H1.pathsFrom_finite_and_eq_altCoeff
        (∑ _i : Fin 7, n) (fun _ => n) rfl monotone_const).2
      rw [OMA_A227598_H1.PPoly_const n hn] at hpath
      have hcast := congrArg (fun k : ℤ => (k : ℝ)) hpath
      have hset : OMA_A227598_H1.PathsFrom (fun _ => n) =
          {L : List (Fin 7 → ℕ) | OMA.S_oeis_a227598.IsPath n L} := rfl
      rw [hset] at hcast
      simpa [OMA.S_oeis_a227598.a] using hcast
    rw [ha_eq]
    rw [← OMA_A227598_H1.weyl_integral_bridge n _ (OMA_A227598_H1.F_true_hom n hn)
        (OMA_A227598_H1.F_true_sym n)]
    have hscale : ∀ x : Fin 6 → ℝ,
        OMA_A227598_H1.W7 x *
          (MvPolynomial.eval₂ (Int.castRingHom ℂ) (OMA_A227598_H1.z7 x)
            (OMA_A227598_H1.SPoly ^ 7 * ∏ i : Fin 7, (OMA_A227598_H1.SPoly + X i) ^ (n - 1)) /
            (OMA_A227598_H1.Z7 x) ^ n).re =
        (7 : ℝ) ^ 7 * (8 : ℝ) ^ (7 * (n - 1)) *
          (OMA_A227598_H1.W7 x *
            (((∑ i : Fin 7, OMA_A227598_H1.z7 x i) / 7) ^ 7 / OMA_A227598_H1.Z7 x *
              ((∏ i : Fin 7, ((∑ j : Fin 7, OMA_A227598_H1.z7 x j) + OMA_A227598_H1.z7 x i) / 8) /
                OMA_A227598_H1.Z7 x) ^ (n - 1)).re) := by
      intro x
      have heval :
          MvPolynomial.eval₂ (Int.castRingHom ℂ) (OMA_A227598_H1.z7 x)
            (OMA_A227598_H1.SPoly ^ 7 * ∏ i : Fin 7, (OMA_A227598_H1.SPoly + X i) ^ (n - 1)) /
            (OMA_A227598_H1.Z7 x) ^ n =
          (((7 : ℝ) ^ 7 * (8 : ℝ) ^ (7 * (n - 1)) : ℝ) : ℂ) *
            (((∑ i : Fin 7, OMA_A227598_H1.z7 x i) / 7) ^ 7 / OMA_A227598_H1.Z7 x *
              ((∏ i : Fin 7, ((∑ j : Fin 7, OMA_A227598_H1.z7 x j) + OMA_A227598_H1.z7 x i) / 8) /
                OMA_A227598_H1.Z7 x) ^ (n - 1)) := by
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, OMA_A227598_H1.eval_SPoly,
          MvPolynomial.eval₂_prod]
        simp_rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_add, OMA_A227598_H1.eval_SPoly,
          MvPolynomial.eval₂_X]
        rw [div_pow, div_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, div_pow, ← pow_mul, Finset.prod_pow]
        have hn1 : 1 + (n - 1) = n := by omega
        have hZp : OMA_A227598_H1.Z7 x * (OMA_A227598_H1.Z7 x) ^ (n - 1) =
            (OMA_A227598_H1.Z7 x) ^ n := by
          rw [← pow_succ', show n - 1 + 1 = n by omega]
        push_cast
        have h7 : (7 : ℂ) ≠ 0 := by norm_num
        have h8 : (8 : ℂ) ≠ 0 := by norm_num
        have hZx : OMA_A227598_H1.Z7 x ≠ 0 := hZ_ne x
        field_simp [h7, h8, hZx]
        rw [mul_assoc, hZp]
      rw [heval, Complex.re_ofReal_mul]
      ring
    simp_rw [hscale, MeasureTheory.integral_const_mul]
    rw [mul_div_assoc]
    rfl
  · -- Part 2: hook formula = 7^(7*n) * I n false
    rw [OMA_A227598_H1.hook_formula_altCoeff n]
    rw [← OMA_A227598_H1.weyl_integral_bridge n _ (OMA_A227598_H1.F_false_hom n)
        (OMA_A227598_H1.F_false_sym n)]
    have hscale : ∀ x : Fin 6 → ℝ,
        OMA_A227598_H1.W7 x *
          (MvPolynomial.eval₂ (Int.castRingHom ℂ) (OMA_A227598_H1.z7 x)
            (OMA_A227598_H1.SPoly ^ (7 * n)) / (OMA_A227598_H1.Z7 x) ^ n).re =
        (7 : ℝ) ^ (7 * n) *
          (OMA_A227598_H1.W7 x *
            (((∑ i : Fin 7, OMA_A227598_H1.z7 x i) / 7) ^ 7 / OMA_A227598_H1.Z7 x *
              (((∑ i : Fin 7, OMA_A227598_H1.z7 x i) / 7) ^ 7 / OMA_A227598_H1.Z7 x) ^ (n - 1)).re) := by
      intro x
      have heval :
          MvPolynomial.eval₂ (Int.castRingHom ℂ) (OMA_A227598_H1.z7 x)
            (OMA_A227598_H1.SPoly ^ (7 * n)) / (OMA_A227598_H1.Z7 x) ^ n =
          (((7 : ℝ) ^ (7 * n) : ℝ) : ℂ) *
            (((∑ i : Fin 7, OMA_A227598_H1.z7 x i) / 7) ^ 7 / OMA_A227598_H1.Z7 x *
              (((∑ i : Fin 7, OMA_A227598_H1.z7 x i) / 7) ^ 7 / OMA_A227598_H1.Z7 x) ^ (n - 1)) := by
        rw [MvPolynomial.eval₂_pow, OMA_A227598_H1.eval_SPoly]
        have hpow_comb :
            (((∑ i : Fin 7, OMA_A227598_H1.z7 x i) / 7) ^ 7 / OMA_A227598_H1.Z7 x) *
            (((∑ i : Fin 7, OMA_A227598_H1.z7 x i) / 7) ^ 7 / OMA_A227598_H1.Z7 x) ^ (n - 1) =
            (((∑ i : Fin 7, OMA_A227598_H1.z7 x i) / 7) ^ 7 / OMA_A227598_H1.Z7 x) ^ n := by
          rw [← pow_succ', show n - 1 + 1 = n by omega]
        rw [hpow_comb, div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul]
        push_cast
        have h7 : (7 : ℂ) ≠ 0 := by norm_num
        have hZx : OMA_A227598_H1.Z7 x ≠ 0 := hZ_ne x
        field_simp [h7, hZx]
      rw [heval, Complex.re_ofReal_mul]
      ring
    simp_rw [hscale, MeasureTheory.integral_const_mul]
    rw [mul_div_assoc]
    rfl
end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34d767c0cd2842578caeaf242f385c2ffb6cc63d/proofs/oeis-a227598.R1.H2.lean
-- @deepqntm #180078 · proofs/oeis-a227598.R1.H2.lean
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-! After dilation by the inverse square root of the index, the two integrals
have the same Vandermonde factor. Their Gaussian quadratic forms differ
by the scalar 63/64. The Vandermonde dilation argument follows the merged
A227578 reduction by @minimumnz. -/

namespace A227598

open Filter Finset MeasureTheory
open scoped Topology

private abbrev E := Fin 6 → ℝ
private def angle (x : E) : Fin 7 → ℝ := Fin.cases 0 x
private noncomputable def cis (u : ℝ) : ℂ := Complex.exp (Complex.I * u)
private noncomputable def z (x : E) (i : Fin 7) := cis (angle x i)
private noncomputable def phase (x : E) := ∏ i, z x i
private noncomputable def raw (b : Bool) (x : E) (i : Fin 7) : ℂ :=
  if b then ((∑ j, z x j) + z x i) / 8 else (∑ j, z x j) / 7
private noncomputable def F (b : Bool) (x : E) := (∏ i, raw b x i) / phase x
private noncomputable def W (x : E) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i - z x j‖
private noncomputable def V (x : E) :=
  ∏ i, ∏ j ∈ univ.erase i, |angle x i - angle x j|
private def domain : Set E := {x | ∀ i, |x i| ≤ Real.pi}
private noncomputable def scale (n : ℕ) := (Real.sqrt n)⁻¹
private noncomputable def mean {m : ℕ} (a : Fin m → ℝ) := (∑ j, a j) / m
private noncomputable def variance {m : ℕ} (a : Fin m → ℝ) :=
  (∑ j, (a j - mean a)^2) / m
private noncomputable def quad (x : E) := ∑ i, (angle x i - mean (angle x))^2
private noncomputable def h (b : Bool) : ℝ := if b then 63/64 else 1

private lemma angle_smul (t : ℝ) (x : E) (i : Fin 7) :
    angle (t • x) i = t * angle x i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [angle, Pi.smul_apply]

private lemma angle_cts (i : Fin 7) : Continuous (fun x : E => angle x i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_apply _

private lemma cis_zero : cis 0 = 1 := by simp [cis]
private lemma cis_norm (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_I_mul_ofReal u
private lemma cis_ne (u : ℝ) : cis u ≠ 0 := Complex.exp_ne_zero _
private lemma cis_sub (u v : ℝ) : cis (u-v) = cis u / cis v := by
  simp [cis, mul_sub, Complex.exp_sub]

private lemma cis_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    cis (∑ i ∈ s, a i) = ∏ i ∈ s, cis (a i) := by
  simp [cis, Finset.mul_sum, Complex.exp_sum]

private lemma scale_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma scale_sq {n : ℕ} (hn : 0 < n) : (n : ℝ) * scale n ^ 2 = 1 := by
  simp [scale, inv_pow, Real.sq_sqrt, hn.ne']

private lemma scale_sqrt {n : ℕ} (hn : 0 < n) : Real.sqrt n * scale n = 1 :=
  mul_inv_cancel₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'

/-- The linear term is removed before multiplying by the index. -/
private lemma cis_second (u : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) * (cis (scale n * u) - 1 - Complex.I * (scale n * u : ℝ)))
      atTop (𝓝 (-(u:ℂ)^2 / 2)) := by
  by_cases hu : u = 0
  · subst u
    simp [cis_zero]
  let w (n : ℕ) : ℂ := Complex.I * (scale n * u : ℝ)
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa [w] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (scale_zero.mul_const u)).const_mul Complex.I
  have ht := ((Complex.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero.comp hw)
  have aux := (ht.mul_const (-(u:ℂ)^2)).add_const (-(u:ℂ)^2/2)
  simp only [zero_mul, zero_add] at aux
  apply aux.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : (n:ℂ) * (scale n:ℂ)^2 = 1 := by exact_mod_cast scale_sq hn
  have he : (n:ℂ) * (w n)^2 = -(u:ℂ)^2 := by
    dsimp [w]
    push_cast
    calc _ = ((n:ℂ) * (scale n:ℂ)^2) * Complex.I^2 * (u:ℂ)^2 := by ring
         _ = _ := by rw [hs, Complex.I_sq]; ring
  have hwne : w n ≠ 0 := by
    apply mul_ne_zero Complex.I_ne_zero
    exact_mod_cast mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne') hu
  change (Complex.exp (w n) - ∑ i ∈ range (2+1), w n^i / i.factorial) / (w n)^2 *
    (-(u:ℂ)^2) + (-(u:ℂ)^2)/2 = (n:ℂ)*(Complex.exp (w n)-1-w n)
  rw [← he]
  norm_num [sum_range_succ, Nat.factorial]
  field_simp [hwne]
  ring

private noncomputable def centered {m : ℕ} (a : Fin m → ℝ) (t : ℝ) : ℂ :=
  (∑ j, cis (t * (a j - mean a))) / m

private lemma centered_zero {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) :
    centered a 0 = 1 := by simp [centered, cis_zero, hm.ne']

private lemma centered_cont {m : ℕ} (a : Fin m → ℝ) : Continuous (centered a) := by
  unfold centered cis
  fun_prop

private lemma centered_raw {m : ℕ} (a : Fin m → ℝ) (t : ℝ) :
    centered a t = ((∑ j, cis (t*a j))/m) / cis (t*mean a) := by
  simp only [centered, mul_sub, cis_sub, ← sum_div]
  ring

private lemma centered_power {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) :
    Tendsto (fun n : ℕ => centered a (scale n)^(n-1)) atTop
      (𝓝 (Complex.exp (-(variance a:ℂ)/2))) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let u := fun j => a j - mean a
  have hsum : ∑ j, u j = 0 := by
    simp only [u, mean, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hu : ∑ j, (u j : ℂ) = 0 := by exact_mod_cast hsum
  have hv : ((∑ j, ((-(u j:ℂ)^2)/2)) / m) = -(variance a:ℂ)/2 := by
    rw [← sum_div, Finset.sum_neg_distrib]
    simp only [variance, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    change -((∑ j, (u j:ℂ)^2)) / 2 / m = -((∑ j, (u j:ℂ)^2) / m) / 2
    ring
  have lim : Tendsto (fun n : ℕ => (n:ℂ)*(centered a (scale n)-1)) atTop
      (𝓝 (-(variance a:ℂ)/2)) := by
    rw [← hv]
    apply ((tendsto_finsetSum univ (fun j _ => cis_second (u j))).div_const (m:ℂ)).congr
    intro n
    simp only [← mul_sum, sum_sub_distrib, Complex.ofReal_mul, ← Finset.mul_sum,
      ← mul_assoc, hu, mul_zero, sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, centered, u]
    field_simp
  have hz : Tendsto (fun n => centered a (scale n)) atTop (𝓝 1) :=
    centered_zero hm a ▸ (centered_cont a).continuousAt.tendsto.comp scale_zero
  have ht := Complex.tendsto_one_add_pow_exp_of_tendsto lim
  simp only [add_sub_cancel] at ht
  have hr := ht.div hz one_ne_zero
  rw [div_one] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop 0, hz.eventually_ne one_ne_zero] with n hn hne
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [pow_succ, hne]

private def augmented (a : Fin 7 → ℝ) (i : Fin 7) : Fin 8 → ℝ := Fin.cases (a i) a

private lemma normalized_product {m : ℕ} (rows : Fin 7 → Fin m → ℝ) (x : E) (t : ℝ)
    (b : Bool) (hr : ∀ i, (∑ j, cis (t * rows i j))/(m:ℂ) = raw b (t • x) i)
    (hm : ∑ i, mean (rows i) = ∑ i, angle x i) :
    ∏ i, centered (rows i) t = F b (t • x) := by
  simp only [centered_raw, hr, prod_div_distrib, F, phase, z, angle_smul]
  rw [← cis_sum, ← cis_sum, ← mul_sum, ← mul_sum, hm]

private lemma kernel_power (b : Bool) (x : E) :
    Tendsto (fun n : ℕ => F b (scale n • x)^(n-1)) atTop
      (𝓝 (Real.exp (-h b * quad x / 2) : ℂ)) := by
  have product_limit {m : ℕ} (hm : 0 < m) (rows : Fin 7 → Fin m → ℝ)
      (hp : ∀ t, ∏ i, centered (rows i) t = F b (t • x))
      (hv : (∑ i, variance (rows i)) = h b * quad x) :
      Tendsto (fun n : ℕ => F b (scale n • x)^(n-1)) atTop
        (𝓝 (Real.exp (-h b * quad x / 2) : ℂ)) := by
    have H := tendsto_finsetProd univ (fun i _ => centered_power hm (rows i))
    simp only [Finset.prod_pow, hp, ← Complex.exp_sum, ← sum_div, Finset.sum_neg_distrib,
      ← Complex.ofReal_sum, hv] at H
    simpa only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, neg_mul] using H
  cases b with
  | false =>
    apply product_limit (m := 7) (by decide) (fun _ => angle x)
    · intro t
      apply normalized_product
      · intro i
        simp [raw, z, angle_smul]
      · simp [mean]
        ring
    · simp [variance, quad, h]
      ring
  | true =>
    apply product_limit (m := 8) (by decide) (augmented (angle x))
    · intro t
      apply normalized_product
      · intro i
        simp [raw, z, angle_smul, augmented, Fin.sum_univ_succ, add_comm]
      · simp only [mean, augmented, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          Nat.cast_ofNat]
        ring
    · simp [variance, augmented, mean, quad, h, Fin.sum_univ_succ]
      ring

private lemma z_cont (i : Fin 7) : Continuous (fun x : E => z x i) :=
  Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (angle_cts i)))

private lemma F_cont (b : Bool) : Continuous (F b) := by
  apply Continuous.div
  · apply continuous_finsetProd
    intro i _
    cases b <;> simp only [raw, Bool.false_eq_true, ↓reduceIte]
    · exact (continuous_finsetSum _ fun j _ => z_cont j).div_const _
    · exact ((continuous_finsetSum _ fun j _ => z_cont j).add (z_cont i)).div_const _
  · exact continuous_finsetProd _ fun i _ => z_cont i
  · exact fun x => prod_ne_zero_iff.mpr (fun i _ => cis_ne _)

private lemma F_zero (b : Bool) : F b 0 = 1 := by
  have ha (i : Fin 7) : angle 0 i = 0 := Fin.cases rfl (fun _ => rfl) i
  cases b <;> norm_num [F, raw, phase, z, ha, cis_zero]

private lemma W_cont : Continuous W :=
  continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    ((z_cont i).sub (z_cont j)).norm

private lemma V_cont : Continuous V :=
  continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    ((angle_cts i).sub (angle_cts j)).abs

private lemma quad_cont : Continuous quad :=
  continuous_finsetSum _ fun i _ => ((angle_cts i).sub
    ((continuous_finsetSum _ fun j _ => angle_cts j).div_const _)).pow 2

private lemma V_nonneg (x : E) : 0 ≤ V x :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _

private lemma V_smul (t : ℝ) (x : E) : V (t • x) = |t|^42 * V x := by
  simp [V, angle_smul, ← mul_sub, abs_mul, prod_mul_distrib, ← pow_mul]

private lemma quad_smul (t : ℝ) (x : E) : quad (t • x) = t^2 * quad x := by
  simp only [quad, angle_smul, mean, ← mul_sum, mul_div_assoc, ← mul_sub, mul_pow]

private lemma chord_le (u v : ℝ) : ‖cis u - cis v‖ ≤ |u-v| := by
  have h : cis u - cis v = (cis (u-v)-1) * cis v := by
    rw [cis_sub]; field_simp [cis_ne]
  rw [h, norm_mul, cis_norm, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma W_le (x : E) : W x ≤ V x := by
  apply Finset.prod_le_prod
  · exact fun _ _ => prod_nonneg fun _ _ => norm_nonneg _
  · exact fun _ _ => Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => chord_le _ _)

private lemma scaled_W_le {n : ℕ} (hn : 0 < n) (x : E) :
    (Real.sqrt n)^42 * W (scale n • x) ≤ V x := by
  calc _ ≤ (Real.sqrt n)^42 * V (scale n • x) := by gcongr; exact W_le _
       _ = _ := by
         rw [V_smul, abs_of_nonneg (show 0 ≤ scale n from inv_nonneg.mpr (Real.sqrt_nonneg _)), ← mul_assoc,
           ← mul_pow, scale_sqrt hn, one_pow, one_mul]

private lemma scaled_W (x : E) : Tendsto (fun n : ℕ =>
    (Real.sqrt n)^42 * W (scale n • x)) atTop (𝓝 (V x)) := by
  have deriv (a : ℝ) : HasDerivAt (fun t : ℝ => cis (t*a)) (Complex.I*a) 0 := by
    have H := ((hasDerivAt_id (0:ℝ)).mul_const a).ofReal_comp
    simpa [cis] using (H.const_mul Complex.I).cexp
  have hpos : Tendsto scale atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨scale_zero, by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))⟩
  have chord (u v : ℝ) : Tendsto (fun n : ℕ => Real.sqrt n *
      ‖cis (scale n * u) - cis (scale n * v)‖) atTop (𝓝 |u-v|) := by
    have H := (((deriv u).sub (deriv v)).tendsto_slope_zero_right.comp hpos).norm
    simpa [Function.comp_def, scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← mul_sub, norm_mul, ← Complex.ofReal_sub] using H
  have H := tendsto_finsetProd univ (fun i _ => tendsto_finsetProd (univ.erase i)
    (fun j _ => chord (angle x i) (angle x j)))
  apply H.congr
  intro n
  simp [W, z, angle_smul, prod_mul_distrib, ← pow_mul]

private lemma rescale_zero (x : E) : Tendsto (fun n => scale n • x) atTop (𝓝 0) := by
  simpa using scale_zero.smul_const x

private noncomputable def energy (x : E) := ∑ i, (x i)^2

private lemma energy_nonneg (x : E) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sq_nonneg _

private lemma energy_smul (t : ℝ) (x : E) : energy (t • x) = t^2 * energy x := by
  simp [energy, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]

/-- Pair the fixed phase 1 with any one of the six moving phases. -/
private lemma pair_bound {u : ℝ} (hu : |u| ≤ Real.pi) :
    ‖1 + cis u‖ ≤ 2 - u^2/16 := by
  have hc := Real.cos_le_one_sub_mul_cos_sq hu
  have hp : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hfrac : (1:ℝ)/8 ≤ 2 / Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcos : Real.cos u ≤ 1 - u^2/8 := by
    nlinarith [mul_le_mul_of_nonneg_right hfrac (sq_nonneg u)]
  have hre : (cis u).re = Real.cos u := by simp [cis, Complex.exp_re]
  have hn : ‖1 + cis u‖^2 = 2 + 2*Real.cos u := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq (cis u), cis_norm]
    norm_num [hre]
  have htwo : ‖1 + cis u‖ ≤ 2 := calc
    _ ≤ ‖(1:ℂ)‖ + ‖cis u‖ := norm_add_le _ _
    _ = 2 := by norm_num [cis_norm]
  nlinarith [sq_nonneg (2-‖1+cis u‖)]

private lemma sum_bound (x : E) (hx : x ∈ domain) (j : Fin 6) :
    ‖∑ i, z x i‖ ≤ 7 - (x j)^2/16 := by
  let f := fun k : Fin 6 => cis (x k)
  have he : (∑ i, z x i) = (1 + cis (x j)) + ∑ k ∈ univ.erase j, f k := by
    rw [Fin.sum_univ_succ]
    change cis 0 + ∑ k, f k = _
    rw [cis_zero, ← add_sum_erase _ _ (mem_univ j), ← add_assoc]
  have rest : ‖∑ k ∈ univ.erase j, f k‖ ≤ 5 := by
    calc _ ≤ ∑ k ∈ univ.erase j, ‖f k‖ := norm_sum_le _ _
         _ = _ := by simp [f, cis_norm]
  rw [he]
  linarith [norm_add_le (1 + cis (x j)) (∑ k ∈ univ.erase j, f k), pair_bound (hx j)]

private lemma raw_bound (b : Bool) (x : E) (hx : x ∈ domain) (i : Fin 7) (j : Fin 6) :
    ‖raw b x i‖ ≤ Real.exp (-(x j)^2 / 128) := by
  apply le_trans _ (Real.add_one_le_exp _)
  have hs := sum_bound x hx j
  have hz : ‖z x i‖ = 1 := cis_norm _
  cases b <;> simp only [raw, Bool.false_eq_true, ↓reduceIte, norm_div, Complex.norm_ofNat]
  · nlinarith [sq_nonneg (x j)]
  · linarith [norm_add_le (∑ k, z x k) (z x i)]

private lemma F_bound (b : Bool) (x : E) (hx : x ∈ domain) :
    ‖F b x‖ ≤ Real.exp (-energy x / 128) := by
  have ph : ‖phase x‖ = 1 := by simp [phase, norm_prod, z, cis_norm]
  have first : ‖raw b x 0‖ ≤ 1 := (raw_bound b x hx 0 0).trans
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x 0)]))
  rw [F, norm_div, ph, div_one, norm_prod, Fin.prod_univ_succ]
  calc _ ≤ 1 * ∏ j, Real.exp (-(x j)^2 / 128) :=
          mul_le_mul first (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun j _ => raw_bound b x hx j.succ j)) (prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
       _ = _ := by rw [one_mul, ← Real.exp_sum, ← sum_div, sum_neg_distrib, energy]

private lemma V_bound (x : E) : V x ≤ 2^42 * (energy x)^21 := by
  let r := Real.sqrt (energy x)
  have hr : r ^ 2 = energy x := Real.sq_sqrt (energy_nonneg _)
  have hn : 0 ≤ r := Real.sqrt_nonneg _
  have one (i : Fin 7) : |angle x i| ≤ r := by
    refine Fin.cases (by simpa [angle] using hn) (fun j => ?_) i
    change |x j| ≤ r
    have le : (x j)^2 ≤ energy x :=
      single_le_sum (f := fun k => (x k)^2) (fun k _ => sq_nonneg _) (mem_univ j)
    nlinarith [sq_abs (x j), abs_nonneg (x j)]
  calc V x ≤ ∏ i : Fin 7, ∏ _j ∈ univ.erase i, (2*r) := by
         apply Finset.prod_le_prod (fun _ _ => prod_nonneg fun _ _ => abs_nonneg _)
         exact fun i _ => Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => by
           linarith [abs_sub (angle x i) (angle x j), one i, one j])
       _ = 2^42 * (energy x)^21 := by
         simp only [prod_const, card_erase_of_mem, mem_univ, card_univ, Fintype.card_fin]
         norm_num
         rw [← pow_mul, mul_pow, ← hr, ← pow_mul]
         norm_num

private noncomputable def C : ℝ := 2^42 * (Nat.factorial 21 : ℝ) * 512^21

private lemma polynomial_bound (x : E) : V x * Real.exp (-energy x / 256) ≤
    C * Real.exp (-energy x / 512) := by
  let e := energy x
  have h := Real.pow_div_factorial_le_exp (e/512) (div_nonneg (energy_nonneg x) (by norm_num)) 21
  have hfac : (0:ℝ) < Nat.factorial 21 := by positivity
  have upper : e^21 ≤ (Nat.factorial 21 : ℝ)*512^21 * Real.exp (e/512) := by
    have hh := (div_le_iff₀ hfac).mp h
    rw [div_pow, div_le_iff₀ (by positivity)] at hh
    linarith
  calc _ ≤ (2^42 * e^21) * Real.exp (-e / 256) :=
            mul_le_mul_of_nonneg_right (V_bound _) (Real.exp_pos _).le
       _ ≤ (2^42 * ((Nat.factorial 21 : ℝ)*512^21 * Real.exp (e/512))) *
            Real.exp (-e/256) := by gcongr
       _ = _ := by
         unfold C
         rw [show -(energy x)/512 = e/512 + (-e/256) by dsimp [e]; ring, Real.exp_add]
         ring

private lemma integrable_majorant : Integrable (fun x : E => C * Real.exp (-energy x / 512)) := by
  have H := Integrable.fintype_prod (μ := fun _ : Fin 6 => (volume : Measure ℝ))
    (f := fun (_ : Fin 6) (u : ℝ) => Real.exp (-(1/512)*u^2))
    (fun _ => integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/512))
  apply (H.const_mul C).congr
  exact Filter.Eventually.of_forall fun x => by
    change C * (∏ i, Real.exp (-(1/512) * x i^2)) = C * Real.exp (-energy x / 512)
    rw [← Real.exp_sum, ← mul_sum, energy]
    ring_nf

private noncomputable def core (n : ℕ) (b : Bool) (x : E) :=
  W x * ((F false x) * (F b x)^(n-1)).re

private noncomputable def scaled (n : ℕ) (b : Bool) (x : E) :=
  (Real.sqrt n)^42 * domain.indicator (core n b) (scale n • x)

private noncomputable def limitFn (b : Bool) (x : E) :=
  V x * Real.exp (-h b * quad x / 2)

private lemma limit_cont (b : Bool) : Continuous (limitFn b) :=
  V_cont.mul (Real.continuous_exp.comp ((continuous_const.mul quad_cont).div_const _))

private lemma domain_meas : MeasurableSet domain := by
  change MeasurableSet {x : E | ∀ i, |x i| ≤ Real.pi}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i : Fin 6 =>
    (isClosed_le (continuous_abs.comp (continuous_apply i : Continuous (fun x : E => x i)))
      continuous_const).measurableSet

private lemma scaled_meas (n : ℕ) (b : Bool) : AEStronglyMeasurable (scaled n b) := by
  have hc : Continuous (core n b) := W_cont.mul
    (Complex.continuous_re.comp ((F_cont false).mul ((F_cont b).pow _)))
  exact (measurable_const.mul
    ((hc.measurable.indicator domain_meas).comp (continuous_const_smul _).measurable)).aestronglyMeasurable

private lemma scaled_limit (b : Bool) (x : E) :
    Tendsto (fun n => scaled n b x) atTop (𝓝 (limitFn b x)) := by
  have hz := (F_cont false).continuousAt.tendsto.comp (rescale_zero x)
  rw [F_zero] at hz
  have hp := Complex.continuous_re.continuousAt.tendsto.comp (hz.mul (kernel_power b x))
  simp only [one_mul, Complex.ofReal_re] at hp
  have H := (scaled_W x).mul hp
  have box : ∀ᶠ n in atTop, scale n • x ∈ domain := by
    apply Filter.eventually_all.mpr
    intro i
    have H := ((continuous_apply i).abs.continuousAt.tendsto.comp (rescale_zero x))
    have L : |(0 : E) i| < Real.pi := by simpa using Real.pi_pos
    exact (H.eventually_lt_const L).mono (fun _ q => q.le)
  apply H.congr'
  filter_upwards [box] with n hn
  simp only [scaled, Set.indicator_of_mem hn, core, Function.comp_apply, mul_assoc]

private lemma scaled_bound (b : Bool) {n : ℕ} (hn : 2 ≤ n) (x : E) :
    ‖scaled n b x‖ ≤ C * Real.exp (-energy x / 512) := by
  by_cases hx : scale n • x ∈ domain
  · have hb := F_bound b _ hx
    have hf : ‖F false (scale n • x)‖ ≤ 1 := (F_bound false _ hx).trans
      (Real.exp_le_one_iff.mpr (by linarith [energy_nonneg (scale n • x)]))
    have hn' : 0 < n := by omega
    have hnR : (n:ℝ) * scale n^2 = 1 := scale_sq hn'
    have hhalf : 1/2 ≤ ((n-1:ℕ):ℝ)*scale n^2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (scale n))]
    have hp : ‖F b (scale n • x)‖^(n-1) ≤ Real.exp (-energy x/256) := by
      apply (pow_le_pow_left₀ (norm_nonneg _) hb _).trans
      rw [← Real.exp_nat_mul, Real.exp_le_exp, energy_smul]
      nlinarith [mul_le_mul_of_nonneg_right hhalf (energy_nonneg x)]
    have hr : |((F false (scale n • x)) * F b (scale n • x)^(n-1)).re| ≤
        Real.exp (-energy x/256) := by
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul, norm_pow]
      simpa using mul_le_mul hf hp (pow_nonneg (norm_nonneg _) _) zero_le_one
    have hw : 0 ≤ W (scale n • x) := prod_nonneg fun _ _ => prod_nonneg fun _ _ => norm_nonneg _
    rw [scaled, Set.indicator_of_mem hx, core, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), abs_mul, abs_of_nonneg hw, ← mul_assoc]
    exact (mul_le_mul (scaled_W_le hn' x) hr (abs_nonneg _) (V_nonneg _)).trans (polynomial_bound x)
  · simp only [scaled, Set.indicator_of_notMem hx, mul_zero, norm_zero]
    exact mul_nonneg (by unfold C; positivity) (Real.exp_pos _).le

private noncomputable def J (n : ℕ) (b : Bool) := ∫ x in domain, core n b x

private lemma integral_limit (b : Bool) :
    Tendsto (fun n : ℕ => (Real.sqrt n)^48 * J n b) atTop (𝓝 (∫ x, limitFn b x)) := by
  have H := tendsto_integral_filter_of_dominated_convergence
    (fun x : E => C * Real.exp (-energy x/512))
    (Eventually.of_forall (fun n => scaled_meas n b))
    ((eventually_ge_atTop 2).mono fun n hn => ae_of_all _ (scaled_bound b hn))
    integrable_majorant (ae_of_all _ (scaled_limit b))
  apply H.congr
  intro n
  unfold scaled scale
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _
    (Real.sqrt_nonneg _), integral_indicator domain_meas]
  simp [smul_eq_mul, J, ← mul_assoc, ← pow_add]

private lemma denominator_pos : 0 < ∫ x, limitFn false x := by
  have hi : Integrable (limitFn false) := integrable_majorant.mono'
    (limit_cont false).aestronglyMeasurable (ae_of_all _ (fun x =>
      le_of_tendsto (scaled_limit false x).norm
        ((eventually_ge_atTop 2).mono fun n hn => scaled_bound false hn x)))
  let x : E := fun i => (i.val+1 : ℕ)
  have he (i : Fin 7) : angle x i = (i.val:ℝ) := by
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [angle, x]
  have hv : V x ≠ 0 := prod_ne_zero_iff.mpr (fun i _ =>
    prod_ne_zero_iff.mpr (fun j hj => by
      rw [abs_ne_zero, he, he, sub_ne_zero]
      exact fun q => (mem_erase.mp hj).1 (Fin.ext (by exact_mod_cast q.symm))))
  exact integral_pos_of_integrable_nonneg_nonzero (x := x) (limit_cont false) hi
    (fun y => mul_nonneg (V_nonneg y) (Real.exp_pos _).le)
    (mul_ne_zero hv (Real.exp_ne_zero _))

private lemma gaussian_scaling :
    (∫ x, limitFn true x) = (1/(Real.sqrt (63/64:ℝ))^48) * ∫ x, limitFn false x := by
  let r := Real.sqrt (63/64:ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r^2 = (63/64:ℝ) := Real.sq_sqrt (by norm_num)
  have scale_gauss (x : E) : limitFn true x = (r^42)⁻¹ * limitFn false (r • x) := by
    simp only [limitFn, V_smul, quad_smul, abs_of_pos hr, h, ↓reduceIte, Bool.false_eq_true]
    rw [hr2]
    field_simp [hr.ne']
  simp_rw [scale_gauss]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ r (hR := hr.le)]
  simp only [Module.finrank_fin_fun, smul_eq_mul]
  change _ = 1/r^48 * _
  field_simp [hr.ne']

private lemma ratio : Tendsto (fun n => J n true / J n false) atTop
    (𝓝 (1/(Real.sqrt (63/64:ℝ))^48)) := by
  have H := (integral_limit true).div (integral_limit false) denominator_pos.ne'
  rw [gaussian_scaling, mul_div_cancel_right₀ _ denominator_pos.ne'] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_mul_left _ _ (pow_ne_zero _ (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne')

theorem main : OMA.R_oeis_a227598_R1.H2 := by
  apply ratio.congr
  intro n
  let c : ℝ := (Nat.factorial 7 : ℝ) * (2*Real.pi)^6
  have hc : c ≠ 0 := by dsimp [c]; positivity
  change _ = ((_ / c) / (_ / c))
  rw [div_div_div_cancel_right₀ hc]
  simp [J, core, F, raw, phase, z, cis, angle, W, domain, div_pow]

end A227598

theorem SevenPath.gaussian : OMA.R_oeis_a227598_R1.H2 := A227598.main
end

theorem OMA.solution : type_of% @OMA.S_oeis_a227598.main := by
  exact OMA.R_oeis_a227598_R1.main SevenPath.integrals SevenPath.gaussian
