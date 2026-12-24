import OMAStatements.S_mo_296383
import Mathlib

namespace OMA_H_S
open OMA.S_mo_296383

lemma closure (K A : Type) [CommRing K] [Ring A] [Algebra K A] (D R : A) (k : ℕ) :
    (adOp (K := K) D)^[k] R ∈ Algebra.adjoin K {D, R} := by
  have hD : D ∈ Algebra.adjoin K {D, R} := Algebra.subset_adjoin (by simp)
  have hR : R ∈ Algebra.adjoin K {D, R} := Algebra.subset_adjoin (by simp)
  induction k with
  | zero => simpa using hR
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact sub_mem (mul_mem hD ih) (mul_mem ih hD)

lemma closure2 (K A : Type) [CommRing K] [Ring A] [Algebra K A] (D R : A) (p : Polynomial K) :
    adPoly D p R ∈ Algebra.adjoin K {D, R} := by
  unfold adPoly
  rw [Polynomial.sum_def]
  exact sum_mem fun k _ => Subalgebra.smul_mem _ (closure K A D R k) _

lemma indep (a b : ℤ) (h : (2 : ℝ) ^ a * (3 : ℝ) ^ b = 1) : a = 0 ∧ b = 0 := by
  have h' : (2 : ℚ) ^ a * (3 : ℚ) ^ b = 1 := by
    have : (((2 : ℚ) ^ a * (3 : ℚ) ^ b : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
      push_cast; exact h
    exact_mod_cast this
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : (2 : ℚ) ^ a ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h3 : (3 : ℚ) ^ b ≠ 0 := zpow_ne_zero _ (by norm_num)
  have e22 : padicValRat 2 (2 : ℚ) = 1 := by
    exact_mod_cast padicValRat.self (p := 2) one_lt_two
  have e33 : padicValRat 3 (3 : ℚ) = 1 := by
    exact_mod_cast padicValRat.self (p := 3) (by norm_num)
  have e23 : padicValRat 2 (3 : ℚ) = 0 := by
    have : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
    have h := padicValRat.of_nat (p := 2) (n := 3)
    rw [this] at h
    exact_mod_cast h
  have e32 : padicValRat 3 (2 : ℚ) = 0 := by
    have : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
    have h := padicValRat.of_nat (p := 3) (n := 2)
    rw [this] at h
    exact_mod_cast h
  constructor
  · have := congrArg (padicValRat 2) h'
    rw [padicValRat.mul h2 h3, padicValRat.zpow, padicValRat.zpow, e22, e23] at this
    simpa using this
  · have := congrArg (padicValRat 3) h'
    rw [padicValRat.mul h2 h3, padicValRat.zpow, padicValRat.zpow, e33, e32] at this
    simpa using this

lemma iter (K V ι : Type) [Field K] [AddCommGroup V] [Module K V]
      (D R : Module.End K V) (v : V) (e₀ : K) (S : Finset ι) (a d : ι → K) (w : ι → V)
      (hv : D v = e₀ • v) (hR : R v = ∑ j ∈ S, a j • w j)
      (hw : ∀ j ∈ S, D (w j) = (e₀ + d j) • w j) (k : ℕ) :
      ((adOp (K := K) D)^[k] R) v = ∑ j ∈ S, (d j ^ k * a j) • w j := by
  induction k with
  | zero => simpa using hR
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize (adOp (K := K) D)^[k] R = T at ih ⊢
    unfold adOp
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hv, map_smul, ih, map_sum,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul, hw j hj, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring

lemma poly (K V ι : Type) [Field K] [AddCommGroup V] [Module K V]
      (D R : Module.End K V) (v : V) (e₀ : K) (S : Finset ι) (a d : ι → K) (w : ι → V)
      (hv : D v = e₀ • v) (hR : R v = ∑ j ∈ S, a j • w j)
      (hw : ∀ j ∈ S, D (w j) = (e₀ + d j) • w j) (p : Polynomial K) :
      (adPoly D p R) v = ∑ j ∈ S, (p.eval (d j) * a j) • w j := by
  unfold adPoly
  rw [Polynomial.sum_def, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, iter K V ι D R v e₀ S a d w hv hR hw, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  simp only [mul_assoc]

lemma diff (K : Type) [Field K] (n : ℕ) (q t : K) (l : ℕ) (lam : Fin n → ℕ) (j : Fin n) :
    macEigen n q t l (addBox lam j) - macEigen n q t l lam = macDiff n q t l lam j := by
  unfold macEigen macDiff addBox
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [Function.update_self]; simp only [pow_succ, mul_pow]; ring
  · intro i _ hi; rw [Function.update_of_ne hi, sub_self]
  · simp

lemma diffd (K : Type) [Field K] (n : ℕ) (q t : K) (lam : Fin n → ℕ) (j : Fin n)
    (h : 1 ≤ lam j) (hq : q ≠ 0) :
    macEigen n q t 1 (remBox lam j) - macEigen n q t 1 lam = macDiffDown n q t lam j := by
  unfold macEigen macDiffDown remBox
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [Function.update_self]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    rw [hm, Nat.add_sub_cancel_left, pow_add, pow_one, pow_one, pow_one]
    field_simp
  · intro i _ hi; rw [Function.update_of_ne hi, sub_self]
  · simp

lemma inj (K : Type) [Field K] (n : ℕ) (q t : K) (hq : q ≠ 0) (ht : t ≠ 0)
    (hi : ∀ a b : ℤ, q ^ a * t ^ b = 1 → a = 0 ∧ b = 0) (lam : Fin n → ℕ) (i j : Fin n)
    (h : q ^ lam i * t ^ (n - 1 - i.val) = q ^ lam j * t ^ (n - 1 - j.val)) : i = j := by
  have := hi ((lam i : ℤ) - lam j) (((n - 1 - i.val : ℕ) : ℤ) - (n - 1 - j.val : ℕ)) (by
    rw [zpow_sub₀ hq, zpow_sub₀ ht, div_mul_div_comm, zpow_natCast, zpow_natCast, zpow_natCast,
      zpow_natCast, h, div_self]
    exact mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ ht))
  have := this.2
  apply Fin.ext
  omega

end OMA_H_S

open OMA.S_mo_296383 in
theorem OMA.solution : type_of% @OMA.S_mo_296383.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K A _ _ _ D R
    exact ⟨OMA_H_S.closure K A D R, OMA_H_S.closure2 K A D R⟩
  · intro K V ι _ _ _ _ D R v e₀ S a d w hv hR hw
    refine ⟨OMA_H_S.iter K V ι D R v e₀ S a d w hv hR hw,
      OMA_H_S.poly K V ι D R v e₀ S a d w hv hR hw, fun j₀ hj₀ hd => ⟨OMA_H_S.closure2 _ _ _ _ _, ?_⟩⟩
    rw [OMA_H_S.poly K V ι D R v e₀ S a d w hv hR hw, Finset.sum_eq_single j₀]
    · have : (lagrangeAt S d j₀).eval (d j₀) = 1 := by
        unfold lagrangeAt
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_one fun j hj => ?_
        rw [Finset.mem_erase] at hj
        have : d j₀ - d j ≠ 0 := sub_ne_zero.2 fun h => hj.1 (hd hj₀ hj.2 h).symm
        simp [this]
      rw [this, one_mul]
    · intro j hj hne
      have : (lagrangeAt S d j₀).eval (d j) = 0 := by
        unfold lagrangeAt
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hj⟩) (by simp)
      rw [this, zero_mul, zero_smul]
    · exact fun h => absurd hj₀ h
  · intro K _ n q t lam
    refine ⟨by simp [macEigen], fun l j => OMA_H_S.diff K n q t l lam j,
      fun j h hq => OMA_H_S.diffd K n q t lam j h hq⟩
  · intro K _ n q t lam hq ht hq1 hi
    constructor
    · intro i j h
      unfold macDiff at h
      simp only [pow_one] at h
      exact OMA_H_S.inj K n q t hq ht hi lam i j (mul_left_cancel₀ (sub_ne_zero.2 hq1) h)
    · intro i _ j _ h
      unfold macDiffDown at h
      have : q⁻¹ - 1 ≠ 0 := sub_ne_zero.2 fun h => hq1 (inv_eq_one.1 h)
      exact OMA_H_S.inj K n q t hq ht hi lam i j (mul_left_cancel₀ this h)
  · exact ⟨by norm_num, by norm_num, by norm_num, OMA_H_S.indep⟩
  · refine ⟨by simp [macDiff]; norm_num, by simp [macDiff]; norm_num, ?_⟩
    intro V _ _ D R v w₀ w₁ e₀ a₀ a₁ hv hR h0 h1
    have key : (adOp (K := ℚ) D R) v = (12 * a₀) • w₀ + (2 * a₁) • w₁ := by
      unfold adOp
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hv, map_smul, hR, map_add,
        map_smul, map_smul, h0, h1]
      module
    constructor
    · rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, key, hR]
      module
    · rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, key, hR]
      module
