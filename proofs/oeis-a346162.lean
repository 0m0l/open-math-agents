/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by @timehub-uk, statement commit aafd5be542ee9dc35558aee945d8ea47feafed37, based on Zhi-Wei Sun (arXiv:2108.07723) and OEIS A346162.
Proof adapted from @DavidS416, lefttosolve2/open-math-agents PR #160762.
Source: https://github.com/DavidS416/open-math-agents/blob/f165914e725afbc03cab7c2c068910575116cc8e/proofs/oeis-a346162.lean
Source commit: f165914e725afbc03cab7c2c068910575116cc8e
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_oeis_a346162

/-! Sun's tangent permanent, OEIS A346162.
Zhi-Wei Sun posed the two arithmetic conjectures and proved integrality of
the unnormalized permanent (arXiv:2108.07723, Theorem 1.4 and Remark 1.4).
Deyi Chen conjectured the closed formula on MathOverflow (402367, 402993).
We derive it by a Cayley determinant on odd-order roots of unity and
interpolate the inverse symmetric shift, then prove both arithmetic conclusions.
The exact Lean statement was contributed by @timehub-uk. -/

namespace SunTangent
open scoped BigOperators
theorem dyadic_sum {g : ℕ → ℤ} {c : ℤ} {q : ℕ}
    (hbase : ∀ k < q, (4:ℤ) ∣ g k-c)
    (hshift : ∀ k h e : ℕ, k+h<q → 2^e ∣ h →
      (2:ℤ)^(e+3) ∣ g (k+h)-g k) (e M : ℕ) (hm : M≤q) (hd : 2^e ∣ M) :
    (2:ℤ)^(e+2) ∣ (∑ k ∈ Finset.range M, g k) - (M:ℤ)*c := by
  induction e generalizing M with
  | zero =>
    have hh := Finset.dvd_sum (s := Finset.range M) (f := fun k => g k-c)
      (a := (4:ℤ)) (fun i hi => hbase i (lt_of_lt_of_le (Finset.mem_range.mp hi) hm))
    simpa [Finset.sum_sub_distrib] using hh
  | succ e ih =>
    obtain ⟨b,hb⟩ := hd
    let m := 2^e*b
    have hM : M=m+m := by dsimp [m]; rw [hb,pow_succ]; ring
    have hm' : m ≤ q := by omega
    have hm2 : 2^e ∣ m := ⟨b,rfl⟩
    obtain ⟨v,hv⟩ := ih m hm' hm2
    have hs := Finset.dvd_sum (s := Finset.range m) (f := fun i => g (i+m)-g i)
      (a := (2:ℤ)^(e+3)) (fun i hi => hshift i m e (by have := Finset.mem_range.mp hi; omega) hm2)
    rw [Finset.sum_sub_distrib] at hs
    obtain ⟨w,hw⟩ := hs
    use v+w
    rw [hM,Finset.sum_range_add]
    simp only [Nat.cast_add]
    have hcomm : (∑ i ∈ Finset.range m, g (m+i)) = ∑ i ∈ Finset.range m, g (i+m) := by
      apply Finset.sum_congr rfl; intro i _; rw [Nat.add_comm]
    rw [hcomm,show e+1+2=e+2+1 by omega,pow_succ]
    rw [show e+3=e+2+1 by omega,pow_succ] at hw
    linear_combination 2*hv+hw

theorem two_pow_coprime_odd (e : ℕ) {x : ℤ} (hx : Odd x) : IsCoprime ((2:ℤ)^e) x := by
  obtain ⟨k,hk⟩ := hx
  have he : IsCoprime (2:ℤ) x := ⟨-k,1,by rw [hk]; ring⟩
  exact he.pow_left

def pairedDen (k : ℕ) : ℤ := (4*(k:ℤ)+1)*(4*(k:ℤ)+3)

theorem pairedDen_odd (k : ℕ) : Odd (pairedDen k) := by
  unfold pairedDen
  exact (show Odd (4*(k:ℤ)+1) from ⟨2*k,by ring⟩).mul
    (show Odd (4*(k:ℤ)+3) from ⟨2*k+1,by ring⟩)

theorem paired_shift {q : ℕ} {P : ℤ} {g : ℕ → ℤ}
    (hg : ∀ k<q, g k * pairedDen k = P) (k h e : ℕ) (hk : k+h<q) (he : 2^e ∣ h) :
    (2:ℤ)^(e+3) ∣ g (k+h)-g k := by
  obtain ⟨v,hv⟩ := he
  have ha := hg k (by omega)
  have hb := hg (k+h) hk
  have hc := two_pow_coprime_odd (e+3) (pairedDen_odd (k+h))
  apply hc.dvd_of_dvd_mul_right
  have hdiff : pairedDen (k+h)-pairedDen k=16*(h:ℤ)*(2*(k:ℤ)+(h:ℤ)+1) := by
    simp [pairedDen]; ring
  use -2*(v:ℤ)*(2*(k:ℤ)+(h:ℤ)+1)*g k
  have hh : (h:ℤ)=(2:ℤ)^e*(v:ℤ) := by exact_mod_cast hv
  rw [pow_add]
  linear_combination hb-ha-(g k)*hdiff-16*(2*(k:ℤ)+(h:ℤ)+1)*g k*hh

end SunTangent

/-! Symmetric shifts of polynomials for the tangent permanent argument. -/

namespace SunTangent

open Polynomial

variable (K : Type*) [Field K] [CharZero K]

/-- The average of the two unit translations. -/
noncomputable def shiftAverage : K[X] →ₗ[K] K[X] :=
  (2 : K)⁻¹ • (Polynomial.taylor 1 + Polynomial.taylor (-1))

omit [CharZero K] in
theorem shiftAverage_apply (p : K[X]) :
    shiftAverage K p = (2 : K)⁻¹ • (taylor 1 p + taylor (-1) p) := rfl

omit [CharZero K] in
theorem shiftAverage_degree_le (p : K[X]) : (shiftAverage K p).degree ≤ p.degree := by
  rw [shiftAverage_apply]
  exact (degree_smul_le _ _).trans
    ((degree_add_le _ _).trans (by simp))

theorem shiftAverage_top (p : K[X]) :
    (shiftAverage K p).coeff p.natDegree = p.leadingCoeff := by
  simp only [shiftAverage_apply, coeff_smul, coeff_add, coeff_taylor_natDegree, smul_eq_mul]
  rw [← two_mul]
  field_simp

theorem shiftAverage_natDegree (p : K[X]) :
    (shiftAverage K p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · apply le_antisymm (natDegree_le_of_degree_le ((shiftAverage_degree_le K p).trans (degree_le_natDegree)))
    apply le_natDegree_of_ne_zero
    simpa [shiftAverage_top] using (leadingCoeff_ne_zero.mpr hp)

theorem shiftAverage_leadingCoeff (p : K[X]) :
    (shiftAverage K p).leadingCoeff = p.leadingCoeff := by
  rw [leadingCoeff, shiftAverage_natDegree, shiftAverage_top]

theorem shiftAverage_injective : Function.Injective (shiftAverage K) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro p hp
  rw [LinearMap.mem_ker] at hp
  apply leadingCoeff_eq_zero.mp
  rw [← shiftAverage_leadingCoeff K p, hp, leadingCoeff_zero]

theorem shiftAverage_degree (p : K[X]) : (shiftAverage K p).degree = p.degree := by
  by_cases hp : p = 0
  · simp [hp]
  · have h : shiftAverage K p ≠ 0 := fun e => hp (shiftAverage_injective K (e.trans (map_zero _).symm))
    rw [degree_eq_natDegree h, degree_eq_natDegree hp, shiftAverage_natDegree]

theorem shiftAverage_surjective : Function.Surjective (shiftAverage K) := by
  suffices ∀ d : WithBot ℕ, ∀ p : K[X], p.degree = d → ∃ q, shiftAverage K q = p by
    exact fun p => this _ p rfl
  intro d
  refine (wellFounded_lt (α := WithBot ℕ)).induction
    (C := fun e => ∀ p : K[X], p.degree = e → ∃ q, shiftAverage K q = p) d ?_
  intro d ih p hd
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  · have hsmall : (p - shiftAverage K p).degree < d := by
      rw [← hd]
      exact degree_sub_lt_left (shiftAverage_degree K p).symm hp
        (shiftAverage_leadingCoeff K p).symm
    obtain ⟨q, hq⟩ := ih _ hsmall _ rfl
    exact ⟨q + p, by rw [map_add, hq, sub_add_cancel]⟩

noncomputable def shiftEquiv : K[X] ≃ₗ[K] K[X] :=
  LinearEquiv.ofBijective (shiftAverage K) ⟨shiftAverage_injective K, shiftAverage_surjective K⟩

/-- Evaluation at zero after inverting the average. -/
noncomputable def shiftMoment : K[X] →ₗ[K] K :=
  (Polynomial.leval 0).comp (shiftEquiv K).symm.toLinearMap

theorem shiftMoment_average (p : K[X]) : shiftMoment K (shiftAverage K p) = p.eval 0 := by
  change ((shiftEquiv K).symm ((shiftEquiv K) p)).eval 0 = _
  rw [LinearEquiv.symm_apply_apply]

theorem shiftMoment_pair (p : K[X]) :
    shiftMoment K (taylor 1 p) + shiftMoment K (taylor (-1) p) = 2 * p.eval 0 := by
  have h := shiftMoment_average K p
  rw [shiftAverage_apply, map_smul, map_add, smul_eq_mul] at h
  linear_combination 2 * h

end SunTangent

/-! Evaluation of the determinant that fixes the constant in the residue argument. -/

namespace SunTangent

open Polynomial
variable (K : Type*) [Field K] [CharZero K]

noncomputable def oddProduct : ℕ → K[X]
  | 0 => 1
  | n+1 => oddProduct n * (X - C (2 * (n : K) + 1))

omit [CharZero K] in
theorem oddProduct_at_one (n : ℕ) : (oddProduct K (n+1)).eval 1 = 0 := by
  induction n with
  | zero => simp [oddProduct]
  | succ n ih =>
    rw [oddProduct, eval_mul, ih, zero_mul]

omit [CharZero K] in
theorem oddProduct_translate (n : ℕ) :
    taylor 2 (oddProduct K (n+1)) = (X + 1) * oddProduct K n := by
  induction n with
  | zero => simp [oddProduct]; norm_num [map_ofNat]; ring
  | succ n ih =>
    rw [oddProduct, taylor_mul, ih, map_sub, taylor_X, taylor_C, oddProduct]
    simp only [Nat.cast_succ, map_add, map_mul, map_ofNat, map_natCast, map_one]
    ring

omit [CharZero K] in
theorem oddProduct_difference (n : ℕ) :
    taylor 2 (oddProduct K (n+1)) =
      oddProduct K (n+1) + (2 * ((n : K)+1)) • oddProduct K n := by
  rw [oddProduct_translate, oddProduct, smul_eq_C_mul]
  simp only [map_add, map_mul, map_ofNat, map_natCast, map_one]
  ring

theorem shiftMoment_one : shiftMoment K (1 : K[X]) = 1 := by
  have h := shiftMoment_pair K (1 : K[X])
  simp only [taylor_one, C_1, eval_one] at h
  linear_combination h / 2

theorem oddProduct_moment (n : ℕ) :
    shiftMoment K (oddProduct K n) = (-1 : K)^n * n.factorial := by
  induction n with
  | zero => simp [oddProduct, shiftMoment_one]
  | succ n ih =>
    have h := shiftMoment_pair K (taylor 1 (oddProduct K (n+1)))
    rw [taylor_taylor, taylor_taylor, neg_add_cancel, taylor_zero, taylor_eval,
      zero_add, oddProduct_at_one, mul_zero] at h
    rw [show (1 : K) + 1 = 2 by ring, oddProduct_difference, map_add, map_smul,
      smul_eq_mul, ih] at h
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    linear_combination h / 2

end SunTangent

/-! Differentiation of interpolation polynomials at the row nodes for Sun's tangent permanent. -/

namespace SunTangent
open Polynomial Matrix
open scoped BigOperators

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def weight (x : ι → K) (i : ι) := Lagrange.nodalWeight Finset.univ x i

private theorem weight_times_removed (x : ι → K) (hx : Function.Injective x) (i : ι) :
    weight x i * (Lagrange.nodal (Finset.univ.erase i) x).eval (x i) = 1 := by
  rw [weight, Lagrange.nodalWeight_eq_eval_nodal_erase_inv, inv_mul_cancel₀]
  apply Lagrange.eval_nodal_not_at_node
  intro j hj
  exact fun h => (Finset.ne_of_mem_erase hj) (hx h).symm

private theorem two_removed (x : ι → K) (hx : Function.Injective x) {i j : ι}
    (hne : j ≠ i) :
    weight x i * (Lagrange.nodal ((Finset.univ.erase i).erase j) x).eval (x i) =
      (x i - x j)⁻¹ := by
  have hdiff : x i - x j ≠ 0 := sub_ne_zero.mpr (fun h => hne (hx h).symm)
  apply (mul_left_cancel₀ hdiff)
  rw [mul_inv_cancel₀ hdiff]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have h := weight_times_removed x hx i
  rw [Lagrange.nodal_eq_mul_nodal_erase hj, eval_mul, eval_sub, eval_X, eval_C] at h
  linear_combination h

private theorem weighted_deriv_same (x : ι → K) (hx : Function.Injective x) (i : ι) :
    weight x i * (Lagrange.nodal (Finset.univ.erase i) x).derivative.eval (x i) =
      ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
  rw [Lagrange.derivative_nodal, eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => two_removed x hx (Finset.ne_of_mem_erase hj)

private theorem weighted_deriv_other (x : ι → K) (hx : Function.Injective x) {i j : ι}
    (hne : j ≠ i) :
    weight x i * (Lagrange.nodal (Finset.univ.erase j) x).derivative.eval (x i) =
      (x i - x j)⁻¹ := by
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have he : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
    ext k; simp only [Finset.mem_erase]; tauto
  rw [Lagrange.eval_nodal_derivative_eval_node_eq hi, he]
  exact two_removed x hx hne

theorem derivative_at_node (x : ι → K) (hx : Function.Injective x) (p : K[X])
    (hp : p.degree < (Fintype.card ι : ℕ)) (i : ι) :
    weight x i * p.derivative.eval (x i) =
      (p.eval (x i) * weight x i) * (∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) +
      ∑ j ∈ Finset.univ.erase i, (p.eval (x j) * weight x j) * (x i - x j)⁻¹ := by
  classical
  have hi := Lagrange.eq_interpolate (s := Finset.univ) (v := x) hx.injOn (by simpa using hp)
  have hrep : p = ∑ j, C (p.eval (x j) * weight x j) * Lagrange.nodal (Finset.univ.erase j) x := by
    calc p = _ := hi
         _ = _ := by
           rw [Lagrange.interpolate_eq_sum]
           simp only [Lagrange.nodal, weight, Lagrange.nodalWeight, div_eq_mul_inv,
             Finset.prod_inv_distrib]
  have he := congrArg (fun q : K[X] => weight x i * q.derivative.eval (x i)) hrep
  simp only [derivative_sum, derivative_C_mul, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum] at he
  rw [he, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · rw [mul_left_comm, weighted_deriv_same x hx i]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_left_comm, weighted_deriv_other x hx (Finset.ne_of_mem_erase hj)]


/-- The nodal differentiation matrix with the barycentric weights conjugated out. -/
noncomputable def nodeDiff (x : ι → K) : Matrix ι ι K :=
  Matrix.of fun i j => if i = j then ∑ k ∈ Finset.univ.erase i, (x i - x k)⁻¹
                         else (x i - x j)⁻¹

noncomputable def nodeVectors {n : ℕ} (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  diagonal (weight x) * vandermonde x

theorem nodeVectors_apply {n : ℕ} (x : Fin n → K) (i r : Fin n) :
    nodeVectors x i r = weight x i * x i ^ (r : ℕ) := by
  simp [nodeVectors, diagonal_mul, vandermonde_apply]

theorem nodeVectors_nonsing {n : ℕ} (x : Fin n → K) (hx : Function.Injective x) :
    (nodeVectors x).det ≠ 0 := by
  rw [nodeVectors, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun i _ => Lagrange.nodalWeight_ne_zero hx.injOn (Finset.mem_univ i)))
    (Matrix.det_vandermonde_ne_zero_iff.mpr hx)

theorem diff_on_monomials {n : ℕ} (x : Fin n → K) (hx : Function.Injective x) (i r : Fin n) :
    (nodeDiff x * nodeVectors x) i r =
      weight x i * ((X : K[X]) ^ (r : ℕ)).derivative.eval (x i) := by
  classical
  have hp : ((X : K[X]) ^ (r : ℕ)).degree < (Fintype.card (Fin n) : ℕ) := by
    simp
  rw [derivative_at_node x hx _ hp, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [eval_pow, eval_X, nodeVectors_apply]
  congr 1
  · simp [nodeDiff, mul_comm, mul_assoc]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hn : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [nodeDiff, hn, mul_comm, mul_left_comm]

theorem times_derivative_X_pow (z : K) (r : ℕ) :
    z * ((X : K[X]) ^ r).derivative.eval z = (r : K) * z ^ r := by
  cases r with
  | zero => simp
  | succ r =>
    rw [derivative_X_pow]
    simp only [Nat.add_one_sub_one, Nat.cast_succ, eval_mul, eval_pow, eval_X,
      eval_C, pow_succ z r]
    ring

/-- The row-interaction matrix, in a form that displays its differentiation operator. -/
noncomputable def nodeOperator {n : ℕ} (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  ((n : K) - 1) • 1 - diagonal (fun i => 2 * x i) * nodeDiff x

theorem nodeOperator_modes {n : ℕ} (x : Fin n → K) (hx : Function.Injective x) :
    nodeOperator x * nodeVectors x =
      nodeVectors x * diagonal (fun r : Fin n => (n : K) - 1 - 2 * (r : K)) := by
  rw [nodeOperator, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
  ext i r
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_mul, Matrix.mul_diagonal,
    diff_on_monomials x hx, nodeVectors_apply]
  linear_combination -2 * weight x i * times_derivative_X_pow (x i) (r : ℕ)


noncomputable def cayley (u v : K) := (u + v) / (u - v)

theorem nodeOperator_off {n : ℕ} (x : Fin n → K) {i j : Fin n} (hij : i ≠ j) :
    nodeOperator x i j = -(2 * x i) / (x i - x j) := by
  simp [nodeOperator, nodeDiff, diagonal_mul, hij, div_eq_mul_inv]

theorem nodeOperator_diag {n : ℕ} (x : Fin n → K) (hx : Function.Injective x) (i : Fin n) :
    nodeOperator x i i = -(∑ j ∈ Finset.univ.erase i, cayley (x i) (x j)) := by
  classical
  have hsize : (Finset.univ.erase i).card + 1 = n := by
    simpa using Finset.card_erase_add_one (s := Finset.univ) (Finset.mem_univ i)
  have hfield : ((Finset.univ.erase i).card : K) + 1 = n := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun v : ℕ => (v : K)) hsize
  have hsum : (∑ j ∈ Finset.univ.erase i, cayley (x i) (x j)) =
      ∑ j ∈ Finset.univ.erase i, (2*x i * (x i - x j)⁻¹ - 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : x i - x j ≠ 0 :=
      sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (hx h).symm)
    dsimp [cayley]
    field_simp [hne]
    ring
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [nodeOperator, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    mul_one, diagonal_mul, nodeDiff, Matrix.of_apply, if_true, Finset.sum_const,
    nsmul_eq_mul]
  linear_combination -hfield

theorem shifted_node_det {n : ℕ} (x : Fin n → K) (hx : Function.Injective x) (t : K) :
    (nodeOperator x + diagonal (fun _ => t - (n : K))).det =
      ∏ r : Fin n, (t - 1 - 2 * (r : K)) := by
  have hm : (nodeOperator x + diagonal (fun _ => t - (n : K))) * nodeVectors x =
      nodeVectors x * diagonal (fun r : Fin n => t - 1 - 2 * (r : K)) := by
    rw [Matrix.add_mul, nodeOperator_modes x hx]
    ext i r
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.mul_diagonal, diagonal_mul]
    ring
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hd
  exact (mul_right_cancel₀ (nodeVectors_nonsing x hx)) (hd.trans (mul_comm _ _))

theorem eval_oddProduct_fin (n : ℕ) (t : K) :
    (oddProduct K n).eval t = ∏ r : Fin n, (t - 1 - 2 * (r : K)) := by
  induction n with
  | zero => simp [oddProduct]
  | succ n ih =>
    rw [oddProduct, eval_mul, ih, Fin.prod_univ_castSucc]
    simp only [eval_sub, eval_X, eval_C, Fin.val_castSucc, Fin.val_last]
    ring

theorem shifted_node_det_oddProduct {n : ℕ} (x : Fin n → K) (hx : Function.Injective x) (t : K) :
    (nodeOperator x + diagonal (fun _ => t - (n : K))).det = (oddProduct K n).eval t := by
  rw [shifted_node_det x hx, eval_oddProduct_fin]

end SunTangent

/-! A column replacement in a Cauchy matrix, via interpolation of a determinant. -/

namespace SunTangent
open Polynomial Matrix
open scoped BigOperators
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def pencil (A : Matrix ι ι K) (x b : ι → K) : K[X] :=
  ((X : K[X]) • A.map C + (diagonal b - diagonal x * A).map C).det

theorem pencil_eval (A : Matrix ι ι K) (x b : ι → K) (z : K) :
    (pencil A x b).eval z =
    (diagonal (fun j => z - x j) * A + diagonal b).det := by
  unfold pencil
  change (evalRingHom z) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (X * C (A i j) + C ((diagonal b - diagonal x * A) i j)).eval z =
    (diagonal (fun j => z - x j) * A + diagonal b) i j
  simp only [eval_add, eval_mul, eval_X, eval_C, Matrix.add_apply, Matrix.sub_apply, diagonal_mul]
  ring

theorem pencil_degree_diff (A : Matrix ι ι K) (x b : ι → K) :
    (pencil A x b - pencil A x 0).degree < (Fintype.card ι : ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro m hm
  rw [coeff_sub]
  rcases hm.eq_or_lt with h | h
  · subst m
    simp [pencil, coeff_det_X_add_C_card]
  · have H (a : ι → K) : (pencil A x a).coeff m = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_det_X_add_C_le _ _).trans_lt h)
    rw [H, H, sub_self]

theorem pencil_det_factor (A : Matrix ι ι K) (x b : ι → K)
    (z : K) (hz : ∀ i, z ≠ x i) :
    (pencil A x b).eval z =
      (∏ i, (z - x i)) * (A + diagonal (fun i => b i / (z - x i))).det := by
  rw [pencil_eval, ← Matrix.det_diagonal, ← Matrix.det_mul, Matrix.mul_add]
  congr 2
  ext i j
  by_cases h : i = j
  · subst j
    simp
    field_simp [sub_ne_zero.mpr (hz i)]
  · simp [h]

theorem pencil_eval_node {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (x b : Fin (n+1) → K) (i : Fin (n+1)) :
    (pencil A x b).eval (x i) =
      b i * (pencil (A.submatrix i.succAbove i.succAbove)
        (x ∘ i.succAbove) (b ∘ i.succAbove)).eval (x i) := by
  rw [pencil_eval, pencil_eval, Matrix.det_succ_row _ i, Finset.sum_eq_single i]
  · simp only [Matrix.add_apply, diagonal_mul, sub_self, zero_mul, Matrix.diagonal_apply_eq,
      zero_add, ← two_mul (i : ℕ), Even.neg_one_pow (even_two_mul _), one_mul]
    congr 2
    ext j k
    by_cases hjk : j = k
    · subst k; simp [diagonal_mul, Function.comp_def]
    · have hne : i.succAbove j ≠ i.succAbove k := fun e => hjk (Fin.succAbove_right_injective e)
      simp [diagonal_mul, Function.comp_def, hjk, hne]
  · intro j _ hij
    simp [diagonal_mul, hij.symm]
  · simp

theorem omitted_nodes_product {M : Type*} [CommMonoid M] {n : ℕ}
    (i : Fin (n+1)) (f : Fin (n+1) → M) :
    ∏ j ∈ Finset.univ.erase i, f j = ∏ k : Fin n, f (i.succAbove k) := by
  classical
  let g : Fin (n+1) → M := fun j => if j = i then 1 else f j
  have he : (∏ j ∈ Finset.univ.erase i, g j) = ∏ j ∈ Finset.univ.erase i, f j :=
    Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))
  have h := Fin.prod_univ_succAbove g i
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), he] at h
  simpa [g, Fin.succAbove_ne] using h

end SunTangent

namespace SunTangent
open Polynomial Matrix
open scoped BigOperators
variable {K : Type*} [Field K]

/-- A diagonal of simple fractions can be removed by evaluating principal minors at its poles. -/
theorem determinant_partial_fractions {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (x b : Fin (n+1) → K) (hx : Function.Injective x) (z : K) (hz : ∀ i, z ≠ x i) :
    (A + diagonal (fun i => b i / (z - x i))).det =
      A.det + ∑ i : Fin (n+1), b i / (z - x i) *
        (A.submatrix i.succAbove i.succAbove +
          diagonal (fun j => b (i.succAbove j) / (x i - x (i.succAbove j)))).det := by
  classical
  let den (i : Fin (n+1)) := ∏ j : Fin n, (x i - x (i.succAbove j))
  let small (i : Fin (n+1)) := (A.submatrix i.succAbove i.succAbove +
    diagonal (fun j => b (i.succAbove j) / (x i - x (i.succAbove j)))).det
  have hdiff (i : Fin (n+1)) (j : Fin n) : x i ≠ x (i.succAbove j) :=
    fun h => i.ne_succAbove j (hx h)
  have hden (i : Fin (n+1)) : den i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (hdiff i j))
  have hw (i : Fin (n+1)) : Lagrange.nodalWeight Finset.univ x i = (den i)⁻¹ := by
    rw [Lagrange.nodalWeight, ← Finset.prod_inv_distrib, omitted_nodes_product]
  have hnode (i : Fin (n+1)) :
      (pencil A x b - pencil A x 0).eval (x i) = b i * den i * small i := by
    rw [eval_sub, pencil_eval_node, pencil_eval_node,
      pencil_det_factor (A.submatrix i.succAbove i.succAbove) (x ∘ i.succAbove)
        (b ∘ i.succAbove) (x i) (fun j => hdiff i j)]
    simp [den, small, Function.comp_def, mul_assoc]
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := x)
    (f := pencil A x b - pencil A x 0) hx.injOn
    (by simpa using pencil_degree_diff A x b)
  have atz := congrArg (eval z) hinterp
  rw [Lagrange.eval_interpolate_not_at_node _ (fun i _ => hz i), Lagrange.eval_nodal,
    eval_sub, pencil_det_factor _ _ _ _ hz, pencil_det_factor _ _ _ _ hz] at atz
  have hterm (i : Fin (n+1)) : Lagrange.nodalWeight Finset.univ x i * (z-x i)⁻¹ *
      ((pencil A x b - pencil A x 0).eval (x i)) = b i / (z-x i) * small i := by
    rw [hw, hnode]
    field_simp [hden i, sub_ne_zero.mpr (hz i)]
  simp only [Pi.zero_apply, zero_div, diagonal_zero, add_zero, hterm] at atz
  let scale := ∏ i, (z-x i)
  have hn : scale ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hz i))
  change scale * _ - scale * _ = scale * _ at atz
  change _ = A.det + ∑ i, b i / (z-x i) * small i
  apply (mul_left_cancel₀ hn)
  rw [mul_add]
  linear_combination atz

end SunTangent

/-! Polynomial form of the column-replacement identity and its value when every column is infinite. -/

namespace SunTangent
open Polynomial Matrix
open scoped BigOperators
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def detPolynomial (A : Matrix ι ι K) : K[X] :=
  (diagonal (fun _ : ι => (X : K[X])) + A.map C).det

theorem detPolynomial_eval (A : Matrix ι ι K) (t : K) :
    (detPolynomial A).eval t = (diagonal (fun _ => t) + A).det := by
  unfold detPolynomial
  change (evalRingHom t) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change ((diagonal (fun _ : ι => (X : K[X])) i j) + C (A i j)).eval t =
    diagonal (fun _ => t) i j + A i j
  by_cases h : i = j
  · subst j; simp
  · simp [h]

theorem detPolynomial_infinity [Infinite K] {n : ℕ}
    (x : Fin n → K) (hx : Function.Injective x) :
    detPolynomial (nodeOperator x + diagonal (fun _ => -(n : K))) = oddProduct K n := by
  apply Polynomial.funext
  intro t
  rw [detPolynomial_eval, ← shifted_node_det_oddProduct x hx t]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
    ring
  · simp [h]

theorem detPolynomial_update [Infinite K] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (x b : Fin (n+1) → K)
    (hx : Function.Injective x) (z : K) (hz : ∀ i, z ≠ x i) :
    detPolynomial (A + diagonal (fun i => b i / (z-x i))) =
      detPolynomial A + ∑ i : Fin (n+1), (b i / (z-x i)) •
        detPolynomial (A.submatrix i.succAbove i.succAbove +
          diagonal (fun j => b (i.succAbove j) / (x i-x (i.succAbove j)))) := by
  apply Polynomial.funext
  intro t
  simp only [detPolynomial_eval, eval_add, eval_finsetSum, eval_smul, smul_eq_mul]
  rw [← add_assoc, determinant_partial_fractions _ x b hx z hz]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ext j k
  by_cases hjk : j = k
  · subst k; simp
    ring
  · have hne : i.succAbove j ≠ i.succAbove k := fun e => hjk (Fin.succAbove_right_injective e)
    simp [hjk, hne]

end SunTangent

/-! Permanent expansion at the first column, following the permutation decomposition
used for Mathlib's determinant expansion at column zero. -/
namespace SunTangent

open Equiv Matrix
open scoped BigOperators

theorem permanent_first_column {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A.permanent = ∑ i : Fin (n+1), A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  classical
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Fin.succAbove_zero, Equiv.swap_self, Equiv.coe_refl, Matrix.submatrix_apply, id_eq]
  · let M := A.submatrix i.succ.succAbove Fin.succ
    change _ = A i.succ 0 * M.permanent
    rw [← Matrix.permanent_permute_cols i.cycleRange M, Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, M, Matrix.submatrix_apply, id_eq,
      Fin.succAbove_cycleRange]

end SunTangent

/-! Removing a row node and changing one column of the Cayley permanent. -/
namespace SunTangent

open Matrix Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

theorem cayley_plus_one {u v : K} (h : u ≠ v) :
    cayley u v + 1 = -(2 * u) / (v-u) := by
  dsimp [cayley]
  field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm]
  ring

theorem node_diag_univ {n : ℕ} (x : Fin n → K) (hx : Function.Injective x) (i : Fin n) :
    nodeOperator x i i = -(∑ j, cayley (x i) (x j)) := by
  rw [nodeOperator_diag x hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp [cayley]

theorem nodeOperator_principal {n : ℕ} (x : Fin (n+1) → K) (hx : Function.Injective x)
    (i : Fin (n+1)) :
    (nodeOperator x).submatrix i.succAbove i.succAbove +
        diagonal (fun k => cayley (x (i.succAbove k)) (x i)) =
      nodeOperator (x ∘ i.succAbove) := by
  have hsub : Function.Injective (x ∘ i.succAbove) :=
    fun _ _ e => Fin.succAbove_right_injective (hx e)
  ext k l
  by_cases h : k = l
  · subst l
    rw [Matrix.add_apply, Matrix.submatrix_apply, diagonal_apply_eq, node_diag_univ x hx,
      node_diag_univ _ hsub, Fin.sum_univ_succAbove _ i]
    simp only [Function.comp_apply]
    ring
  · have hkl : i.succAbove k ≠ i.succAbove l := fun e => h (Fin.succAbove_right_injective e)
    rw [Matrix.add_apply, Matrix.submatrix_apply, diagonal_apply_ne _ h,
      add_zero, nodeOperator_off x hkl, nodeOperator_off _ h]
    rfl

theorem permanent_at_column {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (j : Fin (n+1)) :
    A.permanent = ∑ i : Fin (n+1), A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  classical
  calc A.permanent = (A.submatrix id j.cycleRange.symm).permanent :=
          (Matrix.permanent_permute_rows _ _).symm
       _ = _ := by
         rw [permanent_first_column]
         refine Finset.sum_congr rfl fun i _ => ?_
         simp only [Matrix.submatrix_apply, id_eq, Fin.cycleRange_symm_zero,
           Matrix.submatrix_submatrix, Function.comp_def, Fin.cycleRange_symm_succ]

/-- A set of finite columns; each remaining column is held at its value -1 at infinity. -/
noncomputable def columnMatrix {n : ℕ} (x y : Fin n → K) (s : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if j ∈ s then cayley (x i) (y j) else -1

noncomputable def columnOperator {n : ℕ} (x y : Fin n → K) (s : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) K :=
  nodeOperator x + diagonal (fun i => ∑ j, columnMatrix x y s i j)

noncomputable def omitColumn {n : ℕ} (s : Finset (Fin (n+1))) (j : Fin (n+1)) :
    Finset (Fin n) := Finset.univ.filter fun k => j.succAbove k ∈ s

theorem columns_delete {n : ℕ} (x y : Fin (n+1) → K) (s : Finset (Fin (n+1))) (i j : Fin (n+1)) :
    (columnMatrix x y s).submatrix i.succAbove j.succAbove =
      columnMatrix (x ∘ i.succAbove) (y ∘ j.succAbove) (omitColumn s j) := by
  ext r k
  simp [columnMatrix, omitColumn]

theorem columns_update {n : ℕ} (x y : Fin n → K) (s : Finset (Fin n)) (j : Fin n) (hj : j ∉ s)
    (hy : ∀ i, x i ≠ y j) (i : Fin n) :
    (∑ k, columnMatrix x y (insert j s) i k) =
      (∑ k, columnMatrix x y s i k) + -(2*x i) / (y j-x i) := by
  classical
  rw [← Finset.add_sum_erase _ (fun k => columnMatrix x y (insert j s) i k) (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k => columnMatrix x y s i k) (Finset.mem_univ j)]
  have he : (∑ k ∈ Finset.univ.erase j, columnMatrix x y (insert j s) i k) =
      ∑ k ∈ Finset.univ.erase j, columnMatrix x y s i k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [columnMatrix, Finset.ne_of_mem_erase hk]
  rw [he]
  simp only [columnMatrix, Matrix.of_apply, Finset.mem_insert_self, if_true, if_neg hj]
  linear_combination cayley_plus_one (hy i)


theorem omit_insert {n : ℕ} (s : Finset (Fin (n+1))) (j : Fin (n+1)) :
    omitColumn (insert j s) j = omitColumn s j := by
  ext k; simp [omitColumn, Fin.succAbove_ne]

theorem columnOperator_insert {n : ℕ} (x y : Fin n → K) (s : Finset (Fin n)) (j : Fin n)
    (hj : j ∉ s) (hy : ∀ i, x i ≠ y j) :
    columnOperator x y (insert j s) =
      columnOperator x y s + diagonal (fun i => -(2*x i)/(y j-x i)) := by
  ext i k
  by_cases h : i = k
  · subst k; simp [columnOperator, columns_update x y s j hj hy, add_assoc]
  · simp [columnOperator, h]

theorem columnOperator_remove {n : ℕ} (x y : Fin (n+1) → K) (hx : Function.Injective x)
    (s : Finset (Fin (n+1))) (i j : Fin (n+1)) (hj : j ∉ s) :
    (columnOperator x y s).submatrix i.succAbove i.succAbove +
       diagonal (fun k => -(2*x (i.succAbove k))/(x i-x (i.succAbove k))) =
      columnOperator (x ∘ i.succAbove) (y ∘ j.succAbove) (omitColumn s j) := by
  classical
  have hrow (k : Fin n) :
      (∑ l, columnMatrix x y s (i.succAbove k) l) =
        -1 + ∑ l, columnMatrix (x ∘ i.succAbove) (y ∘ j.succAbove) (omitColumn s j) k l := by
    rw [Fin.sum_univ_succAbove _ j, ← columns_delete]
    simp [columnMatrix, hj]
  have hdiff (k : Fin n) : x (i.succAbove k) ≠ x i := fun h => i.succAbove_ne k (hx h)
  ext k l
  have hnodes := congrArg (fun M : Matrix (Fin n) (Fin n) K => M k l) (nodeOperator_principal x hx i)
  by_cases h : k = l
  · subst l
    simp only [Matrix.add_apply, Matrix.submatrix_apply, diagonal_apply_eq] at hnodes
    simp only [columnOperator, Matrix.add_apply, Matrix.submatrix_apply, diagonal_apply_eq]
    rw [hrow, ← cayley_plus_one (hdiff k)]
    linear_combination hnodes
  · have hn : i.succAbove k ≠ i.succAbove l := fun e => h (Fin.succAbove_right_injective e)
    simpa [columnOperator, h, hn] using hnodes

theorem permanent_insert {n : ℕ} (x y : Fin (n+1) → K) (s : Finset (Fin (n+1))) (j : Fin (n+1))
    (hj : j ∉ s) (hy : ∀ i, x i ≠ y j) :
    (columnMatrix x y (insert j s)).permanent = (columnMatrix x y s).permanent +
      ∑ i : Fin (n+1), (-(2*x i)/(y j-x i)) *
        (columnMatrix (x ∘ i.succAbove) (y ∘ j.succAbove) (omitColumn s j)).permanent := by
  rw [permanent_at_column (columnMatrix x y (insert j s)) j,
    permanent_at_column (columnMatrix x y s) j, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [columns_delete, columns_delete, omit_insert, ← add_mul]
  congr 1
  change (if j ∈ insert j s then cayley (x i) (y j) else -1) =
    (if j ∈ s then cayley (x i) (y j) else -1) + _
  rw [if_pos (Finset.mem_insert_self _ _), if_neg hj, ← cayley_plus_one (hy i)]
  ring

theorem all_infinite_permanent {n : ℕ} (x y : Fin n → K) :
    (columnMatrix x y ∅).permanent = (-1 : K)^n * n.factorial := by
  simp [columnMatrix, Matrix.permanent, Fintype.card_perm, mul_comm]

theorem all_infinite_operator {n : ℕ} (x y : Fin n → K) :
    columnOperator x y ∅ = nodeOperator x + diagonal (fun _ => -(n : K)) := by
  simp [columnOperator, columnMatrix]

/-- Deletion of a finite column reduces the determinant and the permanent by the same amount. -/
theorem cayley_column_identity [CharZero K] :
    ∀ {n : ℕ} (x y : Fin n → K), Function.Injective x → (∀ i j, x i ≠ y j) →
      ∀ s : Finset (Fin n), (columnMatrix x y s).permanent =
        shiftMoment K (detPolynomial (columnOperator x y s)) := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy s
    rw [Matrix.permanent_isEmpty]
    simp only [detPolynomial, Matrix.det_isEmpty, shiftMoment_one]
  | succ n ih =>
    intro x y hx hy s
    induction s using Finset.induction_on with
    | empty =>
      rw [all_infinite_permanent, all_infinite_operator, detPolynomial_infinity x hx, oddProduct_moment]
    | @insert j s hj hs =>
      rw [permanent_insert x y s j hj (fun i => hy i j), columnOperator_insert x y s j hj (fun i => hy i j),
        detPolynomial_update _ x (fun k => -(2*x k)) hx (y j) (fun i => (hy i j).symm),
        map_add, map_sum, ← hs]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, columnOperator_remove x y hx s i j hj]
      have reduced := ih (x ∘ i.succAbove) (y ∘ j.succAbove)
        (fun _ _ e => Fin.succAbove_right_injective (hx e))
        (fun k l => hy (i.succAbove k) (j.succAbove l)) (omitColumn s j)
      exact congrArg (fun a : K => (-(2*x i)/(y j-x i)) * a) reduced

/-- The permanent of the Cayley kernel is a fixed linear functional of its row-interaction determinant. -/
theorem permanent_cayley [CharZero K] {n : ℕ} (x y : Fin n → K)
    (hx : Function.Injective x) (hy : ∀ i j, x i ≠ y j) :
    (Matrix.of fun i j => cayley (x i) (y j)).permanent =
      shiftMoment K (detPolynomial (nodeOperator x +
        diagonal (fun i => ∑ j, cayley (x i) (y j)))) := by
  simpa only [columnOperator, columnMatrix, Finset.mem_univ, if_true, Matrix.of_apply]
    using cayley_column_identity x y hx hy Finset.univ

end SunTangent

/-! Row sums of the Cayley kernel via logarithmic differentiation of the node polynomial. -/

namespace SunTangent
open Matrix Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inverse_difference_sum (y : ι → K) (u : K) (hy : ∀ i, u ≠ y i) :
    (∑ i, (u-y i)⁻¹) = (Lagrange.nodal Finset.univ y).derivative.eval u /
                            (Lagrange.nodal Finset.univ y).eval u := by
  classical
  have hn := Lagrange.eval_nodal_not_at_node (s := Finset.univ) (v := y) (fun i _ => hy i)
  apply (eq_div_iff hn).mpr
  rw [Finset.sum_mul, Lagrange.derivative_nodal, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ i), eval_mul, eval_sub, eval_X, eval_C]
  rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (hy i)), one_mul]

theorem cayley_row_sum (y : ι → K) (u : K) (hy : ∀ i, u ≠ y i) :
    (∑ i, cayley u (y i)) = 2*u * ((Lagrange.nodal Finset.univ y).derivative.eval u /
      (Lagrange.nodal Finset.univ y).eval u) - Fintype.card ι := by
  rw [← inverse_difference_sum y u hy, Finset.mul_sum]
  calc
    (∑ i, cayley u (y i)) = ∑ i, (2*u * (u-y i)⁻¹ - 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [cayley]
      field_simp [sub_ne_zero.mpr (hy i)]
      ring
    _ = _ := by simp [Finset.sum_sub_distrib]

/-- Removing the node -1 from the roots of T^(N+1)+1 gives this universal row sum. -/
theorem root_row_sum [CharZero K] {n : ℕ} (y : Fin n → K) (u : K)
    (hy : ∀ i, u ≠ y i) (hunit : u^(n+1) = 1) (hplus : u+1 ≠ 0)
    (hfactor : (X+1) * Lagrange.nodal Finset.univ y = (X : K[X])^(n+1)+1) :
    (∑ i, cayley u (y i)) = -(u-1)/(u+1) := by
  let P := Lagrange.nodal Finset.univ y
  have hvalue : (u+1)*P.eval u = 2 := by
    have h := congrArg (eval u) hfactor
    simpa only [eval_mul, eval_add, eval_X, eval_one, eval_pow, hunit, one_add_one_eq_two] using h
  have hd : P.eval u + (u+1)*P.derivative.eval u = ((n : K)+1)*u^n := by
    have h := congrArg (fun f : K[X] => f.derivative.eval u) hfactor
    simpa only [derivative_mul, derivative_add, derivative_X, derivative_one, add_zero,
      one_mul, derivative_X_pow, Nat.add_one_sub_one, eval_mul, eval_add, eval_one, eval_X,
      eval_C, eval_pow, Nat.cast_succ] using h
  have hP : P.eval u ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i _ => hy i)
  have hprod : u^n*u = 1 := by simpa only [pow_succ] using hunit
  rw [cayley_row_sum _ _ hy, Fintype.card_fin]
  change 2*u * (P.derivative.eval u / P.eval u) - (n : K) = -(u-1)/(u+1)
  field_simp [hP,hplus]
  linear_combination 2*u*hd - ((n:K)+1)*hvalue + 2*((n:K)+1)*hprod

end SunTangent

namespace SunTangent
open Polynomial Matrix
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {ζ : K}

def cyclicNode (ζ : K) (i : Fin (2*n)) : K := ζ^(i.val+1)

omit [CharZero K] in
theorem cyclicNode_injective (h : IsPrimitiveRoot ζ (2*n+1)) :
    Function.Injective (cyclicNode (n := n) ζ) := by
  intro i j he
  have := h.pow_inj (i := i.val+1) (j := j.val+1) (by omega) (by omega) he
  exact Fin.ext (by omega)

omit [CharZero K] in
theorem cyclicNode_pow (h : IsPrimitiveRoot ζ (2*n+1)) (i : Fin (2*n)) :
    (cyclicNode ζ i)^(2*n+1) = 1 := by
  rw [cyclicNode, ← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow]

omit [CharZero K] in
theorem cyclicNode_ne_one (h : IsPrimitiveRoot ζ (2*n+1)) (i : Fin (2*n)) :
    cyclicNode ζ i ≠ 1 := by
  intro e
  have := h.pow_inj (i := i.val+1) (j := 0) (by omega) (by omega) (by simpa [cyclicNode] using e)
  omega

theorem cyclicNode_disjoint (h : IsPrimitiveRoot ζ (2*n+1)) (i j : Fin (2*n)) :
    cyclicNode ζ i ≠ -cyclicNode ζ j := by
  intro e
  have hh := congrArg (fun z : K => z^(2*n+1)) e
  simp only [(show Odd (2*n+1) from ⟨n,rfl⟩).neg_pow, cyclicNode_pow h] at hh
  exact (by norm_num : (1:K) ≠ -1) hh

theorem cyclicNode_add_one_ne (h : IsPrimitiveRoot ζ (2*n+1)) (i : Fin (2*n)) :
    cyclicNode ζ i + 1 ≠ 0 := by
  intro e
  have hh := cyclicNode_pow h i
  rw [show cyclicNode ζ i = -1 by linear_combination e] at hh
  rw [(show Odd (2*n+1) from ⟨n,rfl⟩).neg_one_pow] at hh
  exact (by norm_num : (-1:K) ≠ 1) hh

omit [CharZero K] in theorem cyclicNode_factor (h : IsPrimitiveRoot ζ (2*n+1)) :
    (X+1)*Lagrange.nodal Finset.univ (fun i : Fin (2*n) => -cyclicNode ζ i) =
      (X : K[X])^(2*n+1)+1 := by
  classical
  have ht := X_pow_sub_C_eq_prod h (by omega) ((show Odd (2*n+1) from ⟨n,rfl⟩).neg_one_pow (α := K))
  rw [Finset.prod_range_succ'] at ht
  rw [Lagrange.nodal]
  change (X+1)*(∏ i : Fin (2*n), (X-C (-(ζ^(i.val+1))))) = _
  rw [Fin.prod_univ_eq_prod_range (fun i => (X-C (-(ζ^(i+1)))))]
  simpa only [mul_neg_one, pow_zero, map_neg, map_one, sub_neg_eq_add, mul_comm (X+1)] using ht.symm

theorem cyclicNode_prod_one_add (h : IsPrimitiveRoot ζ (2*n+1)) :
    (∏ i : Fin (2*n), (1+cyclicNode ζ i)) = 1 := by
  have ht := congrArg (eval (1:K)) (cyclicNode_factor h)
  simp [Lagrange.nodal, eval_prod] at ht
  exact ht

theorem cyclicNode_row_sum (h : IsPrimitiveRoot ζ (2*n+1)) (i : Fin (2*n)) :
    (∑ j : Fin (2*n), cayley (cyclicNode ζ i) (-cyclicNode ζ j)) =
     -(cyclicNode ζ i-1)/(cyclicNode ζ i+1) :=
  root_row_sum _ _ (cyclicNode_disjoint h i) (cyclicNode_pow h i)
    (cyclicNode_add_one_ne h i) (cyclicNode_factor h)

theorem cyclic_permanent (h : IsPrimitiveRoot ζ (2*n+1)) :
    (Matrix.of fun i j : Fin (2*n) => cayley (cyclicNode ζ i) (-cyclicNode ζ j)).permanent =
     shiftMoment K (detPolynomial (nodeOperator (cyclicNode ζ) +
       diagonal (fun i : Fin (2*n) => -(cyclicNode ζ i-1)/(cyclicNode ζ i+1)))) := by
  simpa only [cyclicNode_row_sum h] using permanent_cayley (cyclicNode ζ)
    (fun i : Fin (2*n) => -cyclicNode ζ i) (cyclicNode_injective h) (cyclicNode_disjoint h)

end SunTangent

namespace SunTangent
open Matrix Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] {N : ℕ}

def adjacentLift (K : Type*) [Field K] (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) K :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (if i.val = j.val+1 then 1 else 0)

theorem adjacentLift_det : (adjacentLift K N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [adjacentLift]
  · intro i j h
    have hj : i.val < j.val := h
    simp [adjacentLift, (show i ≠ j from ne_of_lt (show i < j from hj)), show i.val ≠ j.val+1 by omega]

theorem mul_adjacentLift_castSucc (A : Matrix (Fin (N+1)) (Fin (N+1)) K)
    (i : Fin (N+1)) (j : Fin N) :
    (A * adjacentLift K N) i j.castSucc = A i j.castSucc + A i j.succ := by
  have he (k : Fin (N+1)) : k.val=j.val+1 ↔ k=j.succ := by change k.val = j.succ.val ↔ _; exact (@Fin.ext_iff _ k j.succ).symm
  simp [Matrix.mul_apply,adjacentLift,mul_add,Finset.sum_add_distrib,he]

theorem mul_adjacentLift_last (A : Matrix (Fin (N+1)) (Fin (N+1)) K)
    (i : Fin (N+1)) : (A*adjacentLift K N) i (Fin.last N) = A i (Fin.last N) := by
  have he (k : Fin (N+1)) : k.val ≠ N+1 := by omega
  simp [Matrix.mul_apply,adjacentLift,he]

/-- The determinant of N adjacent column sums equals the sum of the N+1 ordered maximal minors. -/
theorem adjacent_column_det (V : Matrix (Fin N) (Fin (N+1)) K) :
    (Matrix.of fun (i j : Fin N) => V i j.castSucc + V i j.succ).det =
      ∑ j : Fin (N+1), (V.submatrix id j.succAbove).det := by
  classical
  let A : Matrix (Fin (N+1)) (Fin (N+1)) K :=
    Matrix.of fun i j => Fin.lastCases ((-1:K)^j.val) (fun k => V k j) i
  let L := Fin.last N
  have hA (j : Fin (N+1)) : A L j = (-1:K)^j.val := by simp [A,L]
  have hV (i : Fin N) (j : Fin (N+1)) : A i.castSucc j = V i j := by simp [A]
  have hzero (j : Fin N) : (A*adjacentLift K N) L j.castSucc = 0 := by
    rw [mul_adjacentLift_castSucc,hA,hA]; simp [pow_succ]
  have hminor : ((A*adjacentLift K N).submatrix L.succAbove L.succAbove) =
      Matrix.of fun i j : Fin N => V i j.castSucc+V i j.succ := by
    ext i j; simp [L,Matrix.submatrix_apply,mul_adjacentLift_castSucc,hV]
  have hminor' (j : Fin (N+1)) : A.submatrix L.succAbove j.succAbove = V.submatrix id j.succAbove := by
    ext i k; simp [L,Matrix.submatrix_apply,hV]
  have hl : (A*adjacentLift K N).det = (-1:K)^N *
      (Matrix.of fun i j : Fin N => V i j.castSucc+V i j.succ).det := by
    rw [Matrix.det_succ_row _ L, Fin.sum_univ_castSucc]
    simp only [hzero,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
    change (-1:K)^(N+N)*(A*adjacentLift K N) L L *
      ((A*adjacentLift K N).submatrix L.succAbove L.succAbove).det = _
    rw [hminor, mul_adjacentLift_last,hA]
    simp [← two_mul, pow_mul]
  have hr : A.det = (-1:K)^N * ∑ j : Fin (N+1), (V.submatrix id j.succAbove).det := by
    rw [Matrix.det_succ_row A L,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hminor',hA, pow_add]
    simp [L,mul_assoc, ← mul_pow]
  rw [Matrix.det_mul, adjacentLift_det, mul_one,hr] at hl
  exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:K) ≠ 0)) hl).symm

end SunTangent

namespace SunTangent
open Polynomial Matrix
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {ζ : K}

noncomputable def cyclicOperator (x : Fin (2*n) → K) :=
  nodeOperator x + diagonal (fun i => -(x i-1)/(x i+1))

noncomputable def extendedModes (x : Fin (2*n) → K) : Matrix (Fin (2*n)) (Fin (2*n+1)) K :=
  Matrix.of fun i j => weight x i * x i ^ j.val

def modeScale (n : ℕ) (t : K) (k : ℕ) : K := t + 2*(n:K) - 2*(k:K)

omit [CharZero K] in theorem scaled_cyclic_modes (t : K) (x : Fin (2*n) → K) (hx : Function.Injective x)
    (hp : ∀ i, x i+1 ≠ 0) (i r : Fin (2*n)) :
    (diagonal (fun j : Fin (2*n) => 1+x j) * ((diagonal (fun _ : Fin (2*n) => t) + cyclicOperator x) * nodeVectors x) : Matrix (Fin (2*n)) (Fin (2*n)) K) i r =
      extendedModes x i r.castSucc * modeScale n t r.castSucc.val +
      extendedModes x i r.succ * modeScale n t r.succ.val := by
  rw [diagonal_mul,cyclicOperator,Matrix.add_mul,Matrix.add_mul,nodeOperator_modes _ hx]
  simp only [Matrix.add_apply,diagonal_mul,Matrix.mul_diagonal,nodeVectors_apply,extendedModes,
    Matrix.of_apply, modeScale, Fin.val_castSucc, Fin.val_succ, pow_succ, Nat.cast_add_one,
    Nat.cast_mul]
  field_simp [hp i]; ring

omit [CharZero K] in theorem extendedModes_sum (h : IsPrimitiveRoot ζ (2*n+1)) (i : Fin (2*n)) :
    (∑ j : Fin (2*n+1), extendedModes (cyclicNode ζ) i j) = 0 := by
  rw [show (∑ j : Fin (2*n+1), extendedModes (cyclicNode ζ) i j) =
      weight (cyclicNode ζ) i * ∑ j : Fin (2*n+1), cyclicNode ζ i^j.val by
        simp [extendedModes, Finset.mul_sum]]
  rw [Fin.sum_univ_eq_sum_range (fun j => cyclicNode ζ i^j)]
  have hh := geom_sum_mul (cyclicNode ζ i) (2*n+1)
  rw [cyclicNode_pow h,sub_self] at hh
  exact mul_eq_zero_of_right _ ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (cyclicNode_ne_one h i)))

omit [CharZero K] in theorem extendedModes_minor (h : IsPrimitiveRoot ζ (2*n+1)) (j : Fin (2*n+1)) :
    ((extendedModes (cyclicNode ζ)).submatrix id j.succAbove).det =
      (-1:K)^j.val * (nodeVectors (cyclicNode (n := n) ζ)).det := by
  have hh := Matrix.submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det'
    (extendedModes (cyclicNode ζ)) (extendedModes_sum h) j (Fin.last (2*n))
  have hl : (extendedModes (cyclicNode ζ)).submatrix id (Fin.last (2*n)).succAbove =
      nodeVectors (cyclicNode ζ) := by
    ext i r; simp [extendedModes,Matrix.submatrix_apply,nodeVectors_apply]
  rw [hl,Int.negOnePow_sub] at hh
  simp [Int.negOnePow_two_mul] at hh
  change _ = ((Int.negOnePow (j.val:ℤ) : ℤˣ):ℤ) • (nodeVectors (cyclicNode (n := n) ζ)).det at hh
  simpa only [zsmul_eq_mul,Int.cast_negOnePow_natCast] using hh

/-- Finite alternating product giving the whole spectral determinant at a scalar. -/
theorem cyclic_det_eval (h : IsPrimitiveRoot ζ (2*n+1)) (t : K) :
    (detPolynomial (cyclicOperator (cyclicNode (n := n) ζ))).eval t =
      ∑ j : Fin (2*n+1), (-1:K)^j.val *
        ∏ r : Fin (2*n), modeScale n t (j.succAbove r).val := by
  classical
  let x := cyclicNode (n := n) ζ
  let V := extendedModes x
  let W : Matrix (Fin (2*n)) (Fin (2*n+1)) K := Matrix.of fun i j => V i j * modeScale n t j.val
  let D := diagonal (fun _ : Fin (2*n) => t) + cyclicOperator x
  have hm : diagonal (fun j => 1+x j) * (D*nodeVectors x) =
      Matrix.of fun i j : Fin (2*n) => W i j.castSucc + W i j.succ := by
    ext i j
    simpa only [W,V,Matrix.mul_diagonal,Matrix.of_apply] using
      scaled_cyclic_modes t x (cyclicNode_injective h) (cyclicNode_add_one_ne h) i j
  have hd := congrArg Matrix.det hm
  simp only [Matrix.det_mul,Matrix.det_diagonal,show (∏ i, (1+x i))=1 from cyclicNode_prod_one_add h,
    one_mul,adjacent_column_det] at hd
  have hminor (j : Fin (2*n+1)) : W.submatrix id j.succAbove =
      (V.submatrix id j.succAbove) * diagonal (fun r => modeScale n t (j.succAbove r).val) := by
    ext i r; simp [W,Matrix.mul_diagonal,Matrix.submatrix_apply]
  simp only [hminor,Matrix.det_mul,Matrix.det_diagonal,V,x,extendedModes_minor h] at hd
  rw [detPolynomial_eval]
  apply mul_right_cancel₀ (nodeVectors_nonsing x (cyclicNode_injective h))
  change D.det * (nodeVectors x).det = _
  rw [hd,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end SunTangent

namespace SunTangent
open Polynomial Matrix
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem prod_fin_succ_cast (m : ℕ) :
    (∏ r : Fin m, ((r.val:K)+1)) = (m.factorial:K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
    ring

theorem deleted_difference_product (N : ℕ) (j : Fin (N+1)) :
    (∏ r : Fin N, ((j.val:K)-((j.succAbove r).val:K))) =
      (-1:K)^(N-j.val)*(j.val.factorial:K)*((N-j.val).factorial:K) := by
  induction N with
  | zero => have hj : j=0 := Fin.ext (by omega); subst j; simp
  | succ m ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.val_zero,Nat.cast_zero,Fin.succAbove_zero,Fin.val_succ,Nat.cast_add_one,
        zero_sub,Nat.sub_zero,Nat.factorial_zero]
      rw [Finset.prod_neg]
      simp only [Finset.card_univ,Fintype.card_fin,prod_fin_succ_cast,zero_add,mul_one]
    · rw [Fin.prod_univ_succ]
      simp only [Fin.succ_succAbove_zero,Fin.val_zero,Nat.cast_zero,sub_zero,Fin.val_succ,
        Nat.cast_add_one,Fin.succ_succAbove_succ,add_sub_add_right_eq_sub,ih,
        Nat.succ_sub_succ_eq_sub,Nat.factorial_succ,Nat.cast_mul]
      ring

theorem cyclic_det_sample {n : ℕ} {ζ : K} (h : IsPrimitiveRoot ζ (2*n+1)) (j : Fin (2*n+1)) :
    (detPolynomial (cyclicOperator (cyclicNode (n := n) ζ))).eval (2*(j.val:K)-2*(n:K)) =
      (2:K)^(2*n)*(j.val.factorial:K)*((2*n-j.val).factorial:K) := by
  rw [cyclic_det_eval h]
  rw [Finset.sum_eq_single j]
  · have hs (k : ℕ) : modeScale n (2*(j.val:K)-2*(n:K)) k = 2*((j.val:K)-(k:K)) := by
      unfold modeScale; ring
    simp only [hs,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      deleted_difference_product]
    have hn : j.val+(2*n-j.val)=2*n := by omega
    have hsg : (-1:K)^j.val*(-1:K)^(2*n-j.val)=1 := by rw [← pow_add,hn,pow_mul]; simp
    linear_combination (2:K)^(2*n)*(j.val.factorial:K)*((2*n-j.val).factorial:K)*hsg
  · intro k _ hk
    obtain ⟨r,he⟩ := Fin.exists_succAbove_eq hk.symm
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by rw [he]; unfold modeScale; ring),mul_zero]
  · simp

end SunTangent

namespace SunTangent
open Polynomial Matrix
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {ζ : K}

noncomputable def cyclicQ (n : ℕ) (ζ : K) : K[X] :=
  detPolynomial (cyclicOperator (cyclicNode (n := n) ζ))
noncomputable def cyclicG (n : ℕ) (ζ : K) : K[X] := (shiftEquiv K).symm (cyclicQ n ζ)

omit [CharZero K] in theorem cyclicQ_degree : (cyclicQ n ζ).degree = (2*n : ℕ) := by
  let A := cyclicOperator (cyclicNode (n := n) ζ)
  have he : cyclicQ n ζ = (-A).charpoly := by
    unfold cyclicQ detPolynomial Matrix.charpoly
    congr 1
    ext i j
    simp [Matrix.charmatrix_apply,A]
  rw [he,Matrix.charpoly_degree_eq_dim,Fintype.card_fin]

theorem shifted_cyclicG : shiftAverage K (cyclicG n ζ) = cyclicQ n ζ :=
  (shiftEquiv K).apply_symm_apply _
theorem cyclicG_degree : (cyclicG n ζ).degree = (2*n : ℕ) := by
  rw [← shiftAverage_degree K,shifted_cyclicG,cyclicQ_degree]

def center (K : Type*) [Field K] (n k : ℕ) : K := 2*(k:K)-2*(n:K)

theorem cyclicQ_reflection (h : IsPrimitiveRoot ζ (2*n+1)) :
    (cyclicQ n ζ).comp (-X) = cyclicQ n ζ := by
  let node := fun j : Fin (2*n+1) => center K n j.val
  have inj : Function.Injective node := by
    intro i j he
    have : (i.val:K) = (j.val:K) := by
      change 2*(i.val:K)-2*(n:K) = 2*(j.val:K)-2*(n:K) at he
      linear_combination he/2
    exact Fin.ext (Nat.cast_injective this)
  have hdeg : (cyclicQ n ζ).degree < (Finset.univ : Finset (Fin (2*n+1))).card := by
    rw [cyclicQ_degree,Finset.card_univ,Fintype.card_fin]; exact_mod_cast Nat.lt_succ_self _
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ inj.injOn _ hdeg
  · intro i _
    have hr : i.rev.val=2*n-i.val := by change 2*n+1-(i.val+1)=_; omega
    have hi : i.val ≤ 2*n := by omega
    have hm : -(node i)=node i.rev := by
      simp only [node,center,hr,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat]
      ring
    rw [eval_comp,eval_neg,eval_X,hm]
    change (cyclicQ n ζ).eval (center K n i.rev.val) = (cyclicQ n ζ).eval (center K n i.val)
    simp only [center,cyclicQ]
    rw [cyclic_det_sample h i.rev, cyclic_det_sample h i,hr,show 2*n-(2*n-i.val)=i.val by omega]
    ring
  · apply degree_le_natDegree.trans_lt
    simpa only [natDegree_comp,natDegree_neg,natDegree_X,mul_one,Finset.card_univ,Fintype.card_fin,
      natDegree_eq_of_degree_eq_some (cyclicQ_degree (ζ := ζ) (n := n))] using
      (show ((2*n:ℕ):WithBot ℕ) < ((2*n+1:ℕ):WithBot ℕ) by exact_mod_cast Nat.lt_succ_self (2*n))

omit [CharZero K] in theorem shiftAverage_eval (p : K[X]) (x : K) :
    (shiftAverage K p).eval x = (2:K)⁻¹*(p.eval (x+1)+p.eval (x-1)) := by
  simp [shiftAverage_apply, taylor_eval, sub_eq_add_neg, mul_add]

theorem cyclicG_reflection (h : IsPrimitiveRoot ζ (2*n+1)) :
    (cyclicG n ζ).comp (-X) = cyclicG n ζ := by
  apply shiftAverage_injective K
  apply Polynomial.funext
  intro t
  have hs := congrArg (eval t) (cyclicQ_reflection h)
  simp only [eval_comp,eval_neg,eval_X] at hs
  rw [← shifted_cyclicG] at hs
  simp only [shiftAverage_eval] at hs ⊢
  simp only [eval_comp,eval_neg,eval_X]
  rw [show -(t+1) = -t-1 by ring, show -(t-1) = -t+1 by ring, add_comm ((cyclicG n ζ).eval (-t-1))]
  exact hs
end SunTangent

namespace SunTangent
open Polynomial Matrix
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {ζ : K}

def oddGrid (K : Type*) [Field K] (n k : ℕ) : K := 2*(k:K)-(2*(n:K)+1)
def gridValue (K : Type*) [Field K] (n k : ℕ) : K :=
  (2:K)^(2*n)*(k.factorial:K)*((2*n+1-k).factorial:K)/((n:K)+1)

theorem gridValue_pair (n k : ℕ) (hk : k ≤ 2*n) :
    gridValue K n k + gridValue K n (k+1) =
      2*((2:K)^(2*n)*(k.factorial:K)*((2*n-k).factorial:K)) := by
  have hn : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have he : 2*n+1-k=(2*n-k)+1 := by omega
  unfold gridValue
  rw [he,Nat.factorial_succ (2*n-k),Nat.factorial_succ k,
    show 2*n+1-(k+1)=2*n-k by omega]
  simp only [Nat.cast_mul,Nat.cast_add_one,Nat.cast_sub hk]
  field_simp [hn]; ring

theorem cyclicG_grid (h : IsPrimitiveRoot ζ (2*n+1)) (k : ℕ) (hk : k ≤ 2*n+1) :
    (cyclicG n ζ).eval (oddGrid K n k) = gridValue K n k := by
  let d := fun l => (cyclicG n ζ).eval (oddGrid K n l)-gridValue K n l
  have hnext (l : ℕ) (hl : l ≤ 2*n) : d (l+1) = -d l := by
    let j : Fin (2*n+1) := ⟨l,by omega⟩
    have hh := cyclic_det_sample h j
    change (cyclicQ n ζ).eval (center K n l) = _ at hh
    rw [← shifted_cyclicG,shiftAverage_eval] at hh
    have h1 : center K n l+1 = oddGrid K n (l+1) := by simp [center,oddGrid]; ring
    have h2 : center K n l-1 = oddGrid K n l := by unfold center oddGrid; ring
    rw [h1,h2] at hh
    dsimp [d]
    linear_combination 2*hh - gridValue_pair (K := K) n l hl
  have hpow (l : ℕ) (hl : l ≤ 2*n+1) : d l = (-1:K)^l*d 0 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [hnext l (by omega),ih (by omega),pow_succ]
      ring
  have hs := congrArg (eval (oddGrid K n 0)) (cyclicG_reflection h)
  simp only [eval_comp,eval_neg,eval_X] at hs
  have ht : -(oddGrid K n 0) = oddGrid K n (2*n+1) := by simp [oddGrid]; ring
  rw [ht] at hs
  have hv : gridValue K n (2*n+1) = gridValue K n 0 := by simp [gridValue]
  have hend : d (2*n+1)=d 0 := by simp only [d,hs,hv]
  have ha := hpow (2*n+1) le_rfl
  rw [hend,(show Odd (2*n+1) from ⟨n,rfl⟩).neg_one_pow] at ha
  have hz : d 0 = 0 := by linear_combination ha/2
  exact sub_eq_zero.mp (show d k=0 by rw [hpow k hk,hz,mul_zero])

end SunTangent

namespace SunTangent
open Polynomial Matrix
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {ζ : K}

def oddGridEquiv (n : ℕ) : (Fin (n+1) ⊕ Fin (n+1)) ≃ Fin (2*n+1+1) where
  toFun := Sum.elim (fun i => ⟨n-i.val,by omega⟩) (fun i => ⟨n+1+i.val,by omega⟩)
  invFun j := if h : j.val ≤ n then Sum.inl ⟨n-j.val,by omega⟩ else Sum.inr ⟨j.val-(n+1),by omega⟩
  left_inv := by
    rintro (i|i) <;> simp [show n-i.val ≤ n by omega,show ¬n+1+i.val ≤ n by omega]
    apply Fin.ext
    simp
    omega
  right_inv := by intro j; by_cases h : j.val ≤ n <;> simp [h] <;> apply Fin.ext <;> simp <;> omega

def oddNode (K : Type*) [Field K] (n : ℕ) (j : Fin (2*n+1+1)) : K := oddGrid K n j.val

omit [CharZero K] in theorem oddNode_left (i : Fin (n+1)) : oddNode K n (oddGridEquiv n (.inl i)) = -(2*(i.val:K)+1) := by
  change 2*((n-i.val:ℕ):K)-(2*(n:K)+1) = _
  rw [Nat.cast_sub (by omega)]; ring

omit [CharZero K] in theorem oddNode_right (i : Fin (n+1)) : oddNode K n (oddGridEquiv n (.inr i)) = 2*(i.val:K)+1 := by
  change 2*((n+1+i.val:ℕ):K)-(2*(n:K)+1) = _
  push_cast; ring

theorem oddNode_ne (j : Fin (2*n+1+1)) : (0:K) ≠ oddNode K n j := by
  obtain ⟨z,rfl⟩ := (oddGridEquiv n).surjective j
  cases z with
  | inl i =>
    rw [oddNode_left,ne_eq,zero_eq_neg]
    exact_mod_cast (show 0 ≠ 2*i.val+1 by omega)
  | inr i =>
    rw [oddNode_right]
    exact_mod_cast (show 0 ≠ 2*i.val+1 by omega)

omit [CharZero K] in theorem cast_odd_product (n : ℕ) :
    (∏ i : Fin (n+1), (2*(i.val:K)+1)) = ((2*n+1).doubleFactorial:K) := by
  rw [Fin.prod_univ_eq_prod_range (fun k => 2*(k:K)+1),Finset.prod_range_succ',
    Nat.doubleFactorial_eq_prod_odd]
  push_cast
  simp

omit [CharZero K] in theorem oddNode_nodal_zero : (Lagrange.nodal Finset.univ (oddNode K n)).eval 0 =
      (-1:K)^(n+1)*((2*n+1).doubleFactorial:K)^2 := by
  rw [Lagrange.eval_nodal, ← (oddGridEquiv n).prod_comp (fun j => (0:K)-oddNode K n j),
    Fintype.prod_sum_type]
  simp only [oddNode_left,oddNode_right,zero_sub,neg_neg,Finset.prod_neg,Finset.card_univ,
    Fintype.card_fin,cast_odd_product]
  ring

theorem oddNode_weight (j : Fin (2*n+1+1)) :
    Lagrange.nodalWeight Finset.univ (oddNode K n) j * gridValue K n j.val =
      (-1:K)^(2*n+1-j.val)/(2*((n:K)+1)) := by
  rw [Lagrange.nodalWeight,Finset.prod_inv_distrib,omitted_nodes_product]
  have hd (r : Fin (2*n+1)) : oddNode K n j - oddNode K n (j.succAbove r) =
      2*((j.val:K)-((j.succAbove r).val:K)) := by unfold oddNode oddGrid; ring
  simp only [hd,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    deleted_difference_product]
  unfold gridValue
  have hf (k : ℕ) : (k.factorial:K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hn : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hs : (-1:K)^(2*n+1-j.val)*(-1:K)^(2*n+1-j.val)=1 := by rw [← mul_pow]; simp
  rw [pow_succ (2:K) (2*n)]
  field_simp [hf,hn]
  linear_combination -hs

end SunTangent

namespace SunTangent
open Matrix Complex
open scoped BigOperators
noncomputable def sunRoot (n : ℕ) : ℂ := exp (2 * Real.pi * I / ((2*n+1 : ℕ):ℂ))

theorem sunRoot_primitive (n : ℕ) : IsPrimitiveRoot (sunRoot n) (2*n+1) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

noncomputable def sunAngle {n : ℕ} (i j : Fin (2*n)) : ℝ :=
  Real.pi * (((i:ℕ)+1:ℝ) + ((j:ℕ)+1:ℝ)) / (2*n+1)

theorem double_angle_node {n : ℕ} (i j : Fin (2*n)) :
    exp (2*(sunAngle i j : ℂ)*I) = (sunRoot n)^(i.val+1+j.val+1) := by
  rw [sunRoot, ← Complex.exp_nat_mul]
  congr 1
  simp only [sunAngle, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat, Nat.cast_add,
    Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem sun_exp_rev_mul {n : ℕ} (i j : Fin (2*n)) :
    exp (2*(sunAngle i j.rev : ℂ)*I) * cyclicNode (sunRoot n) j = cyclicNode (sunRoot n) i := by
  rw [double_angle_node, cyclicNode, cyclicNode, ← pow_add]
  have h : i.val+1+j.rev.val+1+(j.val+1) = (i.val+1)+(2*n+1) := by
    have hr : j.rev.val = 2*n-(j.val+1) := rfl
    omega
  rw [h, pow_add, (sunRoot_primitive n).pow_eq_one, mul_one]

theorem tan_double_exp (z : ℂ) (hp : exp (2*z*I)+1 ≠ 0) :
    tan z = -I * ((exp (2*z*I)-1)/(exp (2*z*I)+1)) := by
  have hh : exp (2*z*I) = exp (z*I)^2 := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  rw [hh] at hp ⊢
  rw [Complex.tan, Complex.sin, Complex.cos, neg_mul, Complex.exp_neg]
  have he := Complex.exp_ne_zero (z*I)
  have hs : exp (z*I) + (exp (z*I))⁻¹ ≠ 0 := by
    intro hz
    apply hp
    field_simp [he] at hz
    linear_combination hz
  field_simp [he, hs, hp]; ring

theorem sun_tan_rev {n : ℕ} (i j : Fin (2*n)) :
    (Real.tan (sunAngle i j.rev) : ℂ) =
      -I * cayley (cyclicNode (sunRoot n) i) (-cyclicNode (sunRoot n) j) := by
  let x := cyclicNode (sunRoot n) i
  let y := cyclicNode (sunRoot n) j
  let E := exp (2*(sunAngle i j.rev : ℂ)*I)
  have hxy : x ≠ -y := cyclicNode_disjoint (sunRoot_primitive n) i j
  have hs : x + y ≠ 0 := by intro h; apply hxy; linear_combination h
  have he : E*y=x := sun_exp_rev_mul i j
  have hp : E+1 ≠ 0 := by
    intro h
    apply hs
    linear_combination y*h-he
  rw [Complex.ofReal_tan, tan_double_exp _ hp]
  change -I*((E-1)/(E+1)) = -I*cayley x (-y)
  congr 1
  rw [cayley, sub_neg_eq_add]
  field_simp [hs,hp]
  linear_combination 2*he

theorem signed_tangent_permanent (n : ℕ) :
    (((-1)^n * Matrix.permanent (Matrix.of fun i j : Fin (2*n) =>
      Real.tan (sunAngle i j)) : ℝ) : ℂ) =
    (Matrix.of fun i j : Fin (2*n) => cayley (cyclicNode (sunRoot n) i)
      (-cyclicNode (sunRoot n) j)).permanent := by
  classical
  let A := Matrix.of fun i j : Fin (2*n) => (Real.tan (sunAngle i j) : ℂ)
  let B := Matrix.of fun i j : Fin (2*n) => cayley (cyclicNode (sunRoot n) i)
      (-cyclicNode (sunRoot n) j)
  have hc : ((Matrix.of fun i j : Fin (2*n) => Real.tan (sunAngle i j)).permanent : ℂ) =
      A.permanent := by simp [Matrix.permanent,A]
  have hr : A.submatrix id Fin.revPerm = (-I) • B := by
    ext i j
    exact sun_tan_rev i j
  have hpow : (-I)^(2*n) = (-1:ℂ)^n := by rw [pow_mul]; simp
  rw [Complex.ofReal_mul, hc, ← Matrix.permanent_permute_rows Fin.revPerm A, hr,
    Matrix.permanent_smul, Fintype.card_fin, hpow, Complex.ofReal_pow]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]
  rw [← mul_assoc, ← mul_pow]
  simp [B]

theorem sun_tangent_determinant (n : ℕ) :
    (((-1)^n * Matrix.permanent (Matrix.of fun i j : Fin (2*n) =>
      Real.tan (sunAngle i j)) : ℝ) : ℂ) =
    shiftMoment ℂ (detPolynomial (nodeOperator (cyclicNode (sunRoot n)) +
       diagonal (fun i : Fin (2*n) => -(cyclicNode (sunRoot n) i-1)/
         (cyclicNode (sunRoot n) i+1)))) :=
  (signed_tangent_permanent n).trans (cyclic_permanent (sunRoot_primitive n))

end SunTangent

namespace SunTangent
open Polynomial Matrix
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {ζ : K}

noncomputable def chenValue (K : Type*) [Field K] (n : ℕ) : K :=
  ((2*n+1).doubleFactorial:K)^2 / ((n:K)+1) *
    ∑ l : Fin (n+1), (-1:K)^l.val/(2*(l.val:K)+1)

theorem cyclicMoment_chen (h : IsPrimitiveRoot ζ (2*n+1)) :
    shiftMoment K (cyclicQ n ζ) = chenValue K n := by
  classical
  let v := oddNode K n
  let E := oddGridEquiv n
  let G := cyclicG n ζ
  let D : K := ((2*n+1).doubleFactorial:K)^2
  have hv : Function.Injective v := by
    intro i j hij
    have he : (i.val:K)=(j.val:K) := by
      change 2*(i.val:K)-(2*(n:K)+1)=2*(j.val:K)-(2*(n:K)+1) at hij
      linear_combination hij/2
    exact Fin.ext (Nat.cast_injective he)
  have hg : G.degree < (Finset.univ : Finset (Fin (2*n+1+1))).card := by
    rw [cyclicG_degree,Finset.card_univ,Fintype.card_fin]
    exact_mod_cast (show 2*n<2*n+1+1 by omega)
  have hinter := Lagrange.eq_interpolate_of_eval_eq (r := fun j : Fin (2*n+1+1) => gridValue K n j.val)
    hv.injOn hg (fun j _ => cyclicG_grid h j.val (by omega))
  change G.eval 0 = _
  rw [hinter,Lagrange.eval_interpolate_not_at_node _ (fun j _ => oddNode_ne j),
    oddNode_nodal_zero,Finset.mul_sum]
  let term := fun j : Fin (2*n+1+1) =>
    D * ((-1:K)^(n+1) * (-1:K)^(2*n+1-j.val)) /
      (2*((n:K)+1)) * (-(v j))⁻¹
  have heq (j : Fin (2*n+1+1)) :
      (-1:K)^(n+1)*D*(Lagrange.nodalWeight Finset.univ v j*(0-v j)⁻¹*gridValue K n j.val) = term j := by
    have hh := oddNode_weight (K := K) j
    dsimp [term,D,v] at *
    rw [zero_sub]
    linear_combination (-1:K)^(n+1)*((2*n+1).doubleFactorial:K)^2*(-oddNode K n j)⁻¹*hh
  change (∑ j : Fin (2*n+1+1), (-1:K)^(n+1)*D*
    (Lagrange.nodalWeight Finset.univ v j*(0-v j)⁻¹*gridValue K n j.val)) = _
  simp_rw [heq]
  rw [← E.sum_comp term,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  unfold chenValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hl : 2*n+1-(E (.inl l)).val=n+1+l.val := by change 2*n+1-(n-l.val)=_; omega
  have hr : 2*n+1-(E (.inr l)).val=n-l.val := by change 2*n+1-(n+1+l.val)=_; omega
  have hL : (-1:K)^(n+1)*(-1:K)^(n+1+l.val)=(-1:K)^l.val := by
    rw [pow_add _ (n+1),← mul_assoc,← mul_pow]; simp
  have hR : (-1:K)^(n+1)*(-1:K)^(n-l.val) = -(-1:K)^l.val := by
    have he : n+1 = l.val+(n-l.val)+1 := by omega
    rw [congrArg (fun a : ℕ => (-1:K)^a) he,pow_succ,pow_add]
    have hh : (-1:K)^(n-l.val)*(-1:K)^(n-l.val)=1 := by rw [← mul_pow]; simp
    linear_combination -((-1:K)^l.val)*hh
  change term (E (.inl l))+term (E (.inr l))=_
  dsimp only [term]
  rw [hl,hr,hL,hR,show v (E (.inl l)) = _ from oddNode_left l,
    show v (E (.inr l)) = _ from oddNode_right l]
  dsimp only [D]
  simp only [neg_neg,inv_neg, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- Deyi Chen's conjectured formula for the signed permanent of Sun's original tangent matrix. -/
theorem signed_tangent_chen (n : ℕ) :
    (-1)^n * Matrix.permanent (Matrix.of fun i j : Fin (2*n) =>
      Real.tan (sunAngle i j)) = chenValue ℝ n := by
  apply Complex.ofReal_injective
  rw [sun_tangent_determinant]
  change shiftMoment ℂ (cyclicQ n (sunRoot n)) = _
  rw [cyclicMoment_chen (sunRoot_primitive n)]
  simp [chenValue]

end SunTangent

namespace SunTangent
open scoped BigOperators
def oddFactor (j : ℕ) : ℤ := 2*(j:ℤ)+1
def oddPrefix (L : ℕ) : ℤ := ∏ j ∈ Finset.range L, oddFactor j
def numerator (n : ℕ) : ℤ := oddPrefix n * oddPrefix (n+1)
def unsignedTerm (n j : ℕ) : ℤ := oddPrefix (n+1) / oddFactor j
def intTerm (n j : ℕ) : ℤ := (-1)^j * oddPrefix n * unsignedTerm n j
def pairedTerm (n k : ℕ) : ℤ := numerator n / pairedDen k
def intSum (n : ℕ) : ℤ := ∑ j ∈ Finset.range (n+1), intTerm n j

theorem oddPrefix_succ (L : ℕ) : oddPrefix (L+1)=oddPrefix L*oddFactor L := by
  simp [oddPrefix,Finset.prod_range_succ]

theorem oddPrefix_df (n : ℕ) : oddPrefix (n+1) = ((2*n+1).doubleFactorial:ℤ) := by
  unfold oddPrefix oddFactor
  rw [Finset.prod_range_succ',Nat.doubleFactorial_eq_prod_odd]
  push_cast
  simp

theorem oddPrefix_odd (L : ℕ) : Odd (oddPrefix L) := by
  induction L with
  | zero => simp [oddPrefix]
  | succ L ih => rw [oddPrefix_succ]; exact ih.mul ⟨L,rfl⟩

theorem oddPrefix_pos (L : ℕ) : 0 < oddPrefix L := by
  apply Finset.prod_pos
  intro i _; unfold oddFactor; positivity

theorem unsignedTerm_mul {n j : ℕ} (hj : j ≤ n) :
    unsignedTerm n j * oddFactor j = oddPrefix (n+1) :=
  Int.ediv_mul_cancel (Finset.dvd_prod_of_mem oddFactor (Finset.mem_range.mpr (by omega)))

theorem term_mul {n j : ℕ} (hj : j ≤ n) :
    intTerm n j * oddFactor j = (-1)^j*numerator n := by
  unfold intTerm numerator
  rw [mul_assoc,unsignedTerm_mul hj,mul_assoc]

theorem pair_den_factor (k : ℕ) : pairedDen k = oddFactor (2*k) * oddFactor (2*k+1) := by
  simp [pairedDen,oddFactor]; ring

theorem pairedTerm_mul {n k : ℕ} (hk : 2*k+1 ≤ n) :
    pairedTerm n k * pairedDen k = numerator n := by
  apply Int.ediv_mul_cancel
  apply dvd_mul_of_dvd_right _ (oddPrefix n)
  rw [pair_den_factor]
  let s := Finset.range (n+1)
  have h0 : 2*k ∈ s := Finset.mem_range.mpr (by omega)
  have h1 : 2*k+1 ∈ s.erase (2*k) := Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr (by omega)⟩
  change _ ∣ ∏ j ∈ s, oddFactor j
  rw [← Finset.mul_prod_erase _ _ h0,← Finset.mul_prod_erase _ _ h1,← mul_assoc]
  exact dvd_mul_right _ _

theorem intTerm_pair {n k : ℕ} (hk : 2*k+1 ≤ n) :
    intTerm n (2*k)+intTerm n (2*k+1)=2*pairedTerm n k := by
  have h0 := term_mul (n := n) (j := 2*k) (by omega)
  have h1 := term_mul (n := n) (j := 2*k+1) hk
  simp only [Even.neg_one_pow (even_two_mul k),one_mul] at h0
  simp only [(show Odd (2*k+1) from ⟨k,rfl⟩).neg_one_pow,neg_one_mul] at h1
  have h2 := pairedTerm_mul hk
  have hd : oddFactor (2*k+1)-oddFactor (2*k)=2 := by simp [oddFactor]; ring
  have hne : pairedDen k ≠ 0 := by unfold pairedDen; positivity
  apply mul_right_cancel₀ hne
  rw [pair_den_factor] at h2 ⊢
  linear_combination (oddFactor (2*k+1))*h0+(oddFactor (2*k))*h1-2*h2+(numerator n)*hd

theorem sum_pairs (f : ℕ → ℤ) (q : ℕ) :
    (∑ i ∈ Finset.range (2*q), f i) = ∑ k ∈ Finset.range q, (f (2*k)+f (2*k+1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2*(q+1)=2*q+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      ih,Finset.sum_range_succ]; ring

theorem even_part_sum {n q : ℕ} (hq : 2*q ≤ n+1) :
    (∑ i ∈ Finset.range (2*q), intTerm n i) = 2*∑ k ∈ Finset.range q, pairedTerm n k := by
  rw [sum_pairs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have := Finset.mem_range.mp hk
  exact intTerm_pair (by omega)

end SunTangent

namespace SunTangent
open scoped BigOperators

theorem numerator_minus (n : ℕ) : (4:ℤ) ∣ numerator n - oddFactor n := by
  obtain ⟨k,hk⟩ := oddPrefix_odd n
  use oddFactor n*(k^2+k)
  simp only [numerator,oddPrefix_succ,hk]
  ring

theorem sign_minus_oddFactor (j : ℕ) : (4:ℤ) ∣ (-1:ℤ)^j-oddFactor j := by
  rcases Nat.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
  · subst j; use -(k:ℤ)
    rw [(show Even (k+k) from ⟨k,rfl⟩).neg_one_pow]
    simp [oddFactor]; ring
  · subst j; use -((k:ℤ)+1)
    rw [(show Odd (2*k+1) from ⟨k,rfl⟩).neg_one_pow]
    simp [oddFactor]; ring

theorem odd_length_mod {n : ℕ} (ho : Odd (n+1)) :
    (4:ℤ) ∣ intSum n-(n+1:ℤ) := by
  obtain ⟨v,hv⟩ := ho
  have hn : n=2*v := by omega
  obtain ⟨p,hp⟩ := numerator_minus n
  have hP : numerator n-1=4*(p+(v:ℤ)) := by
    have hn' : (n:ℤ)=2*(v:ℤ) := by exact_mod_cast hn
    unfold oddFactor at hp
    linear_combination hp+2*hn'
  have hbase (j : ℕ) (hj : j<n+1) : (4:ℤ) ∣ intTerm n j-1 := by
    have hc := two_pow_coprime_odd 2 (show Odd (oddFactor j) from ⟨j,rfl⟩)
    norm_num at hc
    apply hc.dvd_of_dvd_mul_right
    obtain ⟨a,ha⟩ := sign_minus_oddFactor j
    use (-1:ℤ)^j*(p+v)+a
    linear_combination term_mul (n := n) (j := j) (by omega) + ((-1:ℤ)^j)*hP+ha
  have hh := Finset.dvd_sum (s := Finset.range (n+1)) (f := fun j => intTerm n j-1)
    (a := (4:ℤ)) (fun j hj => hbase j (Finset.mem_range.mp hj))
  simpa [intSum,Finset.sum_sub_distrib] using hh

theorem pair_mod_four {n k : ℕ} (ho : Odd n) (hk : 2*k+1≤n) :
    (4:ℤ) ∣ pairedTerm n k-1 := by
  obtain ⟨v,hv⟩ := ho
  obtain ⟨p,hp⟩ := numerator_minus n
  have hP : numerator n-3=4*(p+(v:ℤ)) := by
    have hn' : (n:ℤ)=2*(v:ℤ)+1 := by exact_mod_cast hv
    unfold oddFactor at hp
    linear_combination hp+2*hn'
  have hc := two_pow_coprime_odd 2 (pairedDen_odd k)
  norm_num at hc
  apply hc.dvd_of_dvd_mul_right
  use p+v-4*(k:ℤ)*(k+1)
  have hh := pairedTerm_mul hk
  unfold pairedDen at hh ⊢
  linear_combination hh+hP

theorem twoPart_dvd {n e u : ℕ} (hu : Odd u) (hL : n+1=2^e*u) :
    (2:ℤ)^(e+2) ∣ intSum n-(n+1:ℤ) := by
  cases e with
  | zero =>
    simp only [pow_zero,one_mul] at hL
    simpa using odd_length_mod (n := n) (hL.symm ▸ hu)
  | succ e =>
    let q := 2^e*u
    have he : n+1=2*q := by dsimp [q]; rw [hL,pow_succ]; ring
    have hq : q ≠ 0 := by omega
    have ho : Odd n := ⟨q-1,by omega⟩
    have ha := dyadic_sum (q := q) (g := pairedTerm n) (c := 1)
      (fun k hk => pair_mod_four ho (by omega))
      (fun k t d hk hd => paired_shift (q := q) (g := pairedTerm n) (P := numerator n)
        (fun i hi => pairedTerm_mul (by omega)) k t d hk hd) e q le_rfl (show 2^e∣q from ⟨u,rfl⟩)
    obtain ⟨b,hb⟩ := ha
    use b
    have hsum : intSum n = 2*∑ k ∈ Finset.range q, pairedTerm n k := by
      unfold intSum
      conv_lhs => congr; rw [he]
      exact even_part_sum he.ge
    have he' : (n:ℤ)+1=2*(q:ℤ) := by exact_mod_cast he
    rw [hsum,he',show e+1+2=e+2+1 by omega,pow_succ]
    linear_combination 2*hb

theorem full_average_dvd (n : ℕ) (hn : 1≤n) :
    4*(n+1:ℤ) ∣ intSum n-(n+1:ℤ) := by
  obtain ⟨e,u,hu,hL⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero n)
  have htwo := twoPart_dvd hu hL
  have hul : u ∣ n+1 := ⟨2^e,by simpa only [Nat.mul_comm u] using hL⟩
  have hub : u ≤ n+1 := Nat.le_of_dvd (by omega) hul
  obtain ⟨r,hr⟩ := hu
  have hudvd : (u:ℤ) ∣ oddPrefix n := by
    have hmem : r ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have he' : (u:ℤ)=oddFactor r := by unfold oddFactor; exact_mod_cast hr
    rw [he']; exact Finset.dvd_prod_of_mem _ hmem
  have hus : (u:ℤ) ∣ intSum n := by
    apply Finset.dvd_sum
    intro j _
    exact (hudvd.mul_left ((-1:ℤ)^j)).mul_right _
  have huL : (u:ℤ) ∣ (n+1:ℤ) := by exact_mod_cast hul
  have huodd : Odd (u:ℤ) := ⟨r,by exact_mod_cast hr⟩
  have hd := (two_pow_coprime_odd (e+2) huodd).mul_dvd htwo (dvd_sub hus huL)
  have hLc : (n:ℤ)+1=(2:ℤ)^e*(u:ℤ) := by exact_mod_cast hL
  have heq : 4*(n+1:ℤ) = (2:ℤ)^(e+2)*(u:ℤ) := by rw [hLc,pow_add]; ring
  rw [heq]; exact hd

end SunTangent

namespace SunTangent
open scoped BigOperators

def integerH (n : ℕ) : ℤ := ∑ j ∈ Finset.range (n+1), (-1)^j * unsignedTerm n j

theorem intSum_eq_prefix (n : ℕ) : intSum n=oddPrefix n*integerH n := by
  unfold intSum integerH intTerm
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

theorem clear_chen (n : ℕ) :
    ((n:ℝ)+1)*chenValue ℝ n = (oddPrefix (n+1):ℝ)*(integerH n:ℝ) := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hd : (((2*n+1).doubleFactorial:ℕ):ℝ)=(oddPrefix (n+1):ℝ) := by exact_mod_cast (oddPrefix_df n).symm
  rw [chenValue,hd]
  rw [Fin.sum_univ_eq_sum_range (fun k => (-1:ℝ)^k/(2*(k:ℝ)+1))]
  unfold integerH
  push_cast
  have hc (v : ℝ) : ((n:ℝ)+1)*(v/((n:ℝ)+1))=v := by field_simp
  rw [← mul_assoc,hc,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have ht := unsignedTerm_mul (n := n) (j := j) (by have := Finset.mem_range.mp hj; omega)
  have he : (unsignedTerm n j:ℝ)*(2*(j:ℝ)+1)=(oddPrefix (n+1):ℝ) := by
    unfold oddFactor at ht
    exact_mod_cast ht
  have hy : 2*(j:ℝ)+1 ≠ 0 := by positivity
  field_simp [hy]
  linear_combination -(oddPrefix (n+1):ℝ)*he

theorem intSum_nonneg (n : ℕ) : 0 ≤ intSum n := by
  let q := (n+1)/2
  have hq : 2*q≤n+1 := by dsimp [q]; omega
  have hbase : 0 ≤ ∑ j ∈ Finset.range (2*q), intTerm n j := by
    rw [even_part_sum hq]
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro k _
    unfold pairedTerm
    exact Int.ediv_nonneg (mul_nonneg (oddPrefix_pos _).le (oddPrefix_pos _).le)
      (by unfold pairedDen; positivity)
  by_cases he : 2*q=n+1
  · simpa only [intSum,← he] using hbase
  · have hr : n+1=2*q+1 := by dsimp [q] at he ⊢; omega
    unfold intSum
    rw [show Finset.range (n+1)=Finset.range (2*q+1) from congrArg Finset.range hr]
    rw [Finset.sum_range_succ]
    apply add_nonneg hbase
    rw [intTerm,Even.neg_one_pow (even_two_mul q),one_mul]
    exact mul_nonneg (oddPrefix_pos _).le
      (Int.ediv_nonneg (oddPrefix_pos _).le (by unfold oddFactor; positivity))

theorem chen_arithmetic (n : ℕ) (hn : 1≤n) :
    (∃ m : ℕ, m%4=1 ∧ chenValue ℝ n=(2*n+1:ℝ)*m) ∧
    (∃ A : ℤ, chenValue ℝ n=A ∧ ((2*n+1).doubleFactorial:ℤ) ∣ (n+1:ℤ)*A) := by
  obtain ⟨b,hb⟩ := full_average_dvd n hn
  let z : ℤ := 4*b+1
  have he : intSum n=(n+1:ℤ)*z := by unfold z; linear_combination hb
  have hz : 0≤z := by
    by_contra! hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0:ℤ)<n+1) hneg
    rw [← he] at this; exact (not_lt_of_ge (intSum_nonneg n)) this
  have hm : (z.toNat:ℤ)=z := Int.toNat_of_nonneg hz
  have hmod : z.toNat%4=1 := by dsimp [z] at hm ⊢; omega
  have hcast : (intSum n:ℝ)=(n+1:ℝ)*(z.toNat:ℝ) := by
    have he' : intSum n=(n+1:ℤ)*(z.toNat:ℤ) := by rw [hm]; exact he
    exact_mod_cast he'
  have hs : (oddPrefix (n+1):ℝ)*(integerH n:ℝ)=(2*n+1:ℝ)*(intSum n:ℝ) := by
    have hs' : oddPrefix (n+1)*integerH n=oddFactor n*intSum n := by
      rw [oddPrefix_succ,intSum_eq_prefix]; ring
    unfold oddFactor at hs'; exact_mod_cast hs'
  have ha : chenValue ℝ n=(2*n+1:ℝ)*z.toNat := by
    apply mul_left_cancel₀ (show (n+1:ℝ)≠0 by positivity)
    rw [clear_chen,hs,hcast]; ring
  let A : ℤ := (2*n+1:ℤ)*z.toNat
  have hA : chenValue ℝ n=(A:ℝ) := by
    unfold A
    push_cast
    exact ha
  refine ⟨⟨z.toNat,hmod,ha⟩,A,hA,integerH n,?_⟩
  have h := clear_chen n
  rw [hA,oddPrefix_df] at h
  exact_mod_cast h

end SunTangent

theorem OMA.solution : type_of% @OMA.S_oeis_a346162.main := by
  have hf (n : ℕ) : OMA.S_oeis_a346162.a n = SunTangent.chenValue ℝ n :=
    SunTangent.signed_tangent_chen n
  constructor
  · intro n hn
    rw [hf]
    exact (SunTangent.chen_arithmetic n hn).1
  · intro n hn
    rw [hf]
    exact (SunTangent.chen_arithmetic n hn).2
