import OMAStatements.S_mo_409028
import Mathlib
-- Credit: @pankajarm

namespace OMA.X135w5E
open OMA.S_mo_409028 Finset

lemma w2 (n : ℕ) : (if Even n ∧ 2 ≤ n then (-1:ℝ) ^ ((n - 2) / 2) * (n:ℝ) else 0) =
    -((n:ℂ) * Complex.I ^ n).re := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [pow_mul, Complex.I_sq]
    have e : ((((2 * m : ℕ) : ℂ)) * (-1) ^ m) = (((2 * m : ℝ) * (-1) ^ m : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.ofReal_re]
    rcases m with _ | m
    · simp
    · have : (2 * (m + 1) - 2) / 2 = m := by omega
      rw [if_pos ⟨even_two_mul _, by omega⟩, this]
      push_cast; ring
  · rw [if_neg (by rintro ⟨h, _⟩; exact (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)) h)]
    rw [pow_succ, pow_mul, Complex.I_sq]
    have e : ((((2 * m + 1 : ℕ) : ℂ)) * ((-1) ^ m * Complex.I)) =
        (((2 * m + 1 : ℝ) * (-1) ^ m : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.re_ofReal_mul]; simp

lemma w3 (n : ℕ) : (if Odd n ∧ 3 ≤ n then (-1:ℝ) ^ ((n - 3) / 2) * ((n:ℝ) - 1) else 0) =
    -(((n:ℂ) - 1) * Complex.I ^ n).im := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [if_neg (by rintro ⟨h, _⟩; exact (Nat.not_odd_iff_even.mpr (even_two_mul m)) h)]
    rw [pow_mul, Complex.I_sq]
    have e : ((((2 * m : ℕ) : ℂ)) - 1) * (-1) ^ m = (((2 * m - 1 : ℝ) * (-1) ^ m : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.ofReal_im]; simp

  · rw [pow_succ, pow_mul, Complex.I_sq]
    have e : ((((2 * m + 1 : ℕ) : ℂ)) - 1) * ((-1) ^ m * Complex.I) =
        (((2 * m : ℝ) * (-1) ^ m : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.im_ofReal_mul]
    rcases m with _ | m
    · simp
    · have : (2 * (m + 1) + 1 - 3) / 2 = m := by omega
      rw [if_pos ⟨odd_two_mul_add_one _, by omega⟩, this]
      simp; push_cast; ring

noncomputable def Pc {N : ℕ} (θ : Fin N → ℝ) (A : Finset (Fin N)) : ℂ :=
  (∏ i ∈ A, (Complex.I * (Real.sin (θ i) : ℂ))) * ∏ i ∈ Aᶜ, (Real.cos (θ i) : ℂ)

lemma Pc_eq {N : ℕ} (θ : Fin N → ℝ) (A : Finset (Fin N)) :
    Pc θ A = Complex.I ^ A.card * (P θ A : ℂ) := by
  simp [Pc, P, prod_mul_distrib, prod_const, mul_assoc]

lemma termval (t : ℝ) : -(Complex.I * (Real.sin t : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) =
    ((-(Real.sin t ^ 2) : ℝ) : ℂ) + ((-(Real.sin t * Real.cos t)) : ℝ) * Complex.I := by
  rw [show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination (Real.sin t : ℂ) ^ 2 * Complex.I_sq

lemma termim (t : ℝ) :
    (-(Complex.I * (Real.sin t : ℂ) * Complex.exp (-(t : ℂ) * Complex.I))).im = -(Real.sin t * Real.cos t) := by
  rw [termval]
  simp only [Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im]
  ring

lemma termre (t : ℝ) :
    (-(Complex.I * (Real.sin t : ℂ) * Complex.exp (-(t : ℂ) * Complex.I))).re = -(Real.sin t ^ 2) := by
  rw [termval]
  simp only [Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im]
  ring

lemma reim3 (c : ℕ) (r : ℝ) (n : ℕ) : (((c : ℂ) - 1) * Complex.I ^ n).im * r =
    ((c : ℂ) * (Complex.I ^ n * (r : ℂ)) - Complex.I ^ n * (r : ℂ)).im := by
  rw [show (c : ℂ) * (Complex.I ^ n * (r : ℂ)) - Complex.I ^ n * (r : ℂ) =
    ((c - 1) * Complex.I ^ n) * (r : ℂ) by ring, Complex.im_mul_ofReal]

lemma reim2 (c : ℕ) (r : ℝ) (n : ℕ) : ((c : ℂ) * Complex.I ^ n).re * r =
    ((c : ℂ) * (Complex.I ^ n * (r : ℂ))).re := by
  rw [← mul_assoc, Complex.re_mul_ofReal]

lemma expsum {N : ℕ} (θ : Fin N → ℝ) :
    ∏ i, (Complex.I * (Real.sin (θ i) : ℂ) + (Real.cos (θ i) : ℂ)) =
      Complex.exp ((∑ i, θ i : ℝ) * Complex.I) := by
  push_cast
  rw [Finset.sum_mul, Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.exp_mul_I]; ring

lemma F0 {N : ℕ} (θ : Fin N → ℝ) (h : ∑ i, θ i = Real.pi) : ∑ A, Pc θ A = -1 := by
  have := Finset.prod_add (fun i => Complex.I * (Real.sin (θ i) : ℂ))
    (fun i => (Real.cos (θ i) : ℂ)) univ
  rw [expsum, h, Complex.exp_pi_mul_I, powerset_univ] at this
  rw [this]
  refine sum_congr rfl fun A _ => ?_
  rw [Pc, compl_eq_univ_sdiff]

lemma F1 {N : ℕ} (θ : Fin N → ℝ) (h : ∑ i, θ i = Real.pi) :
    ∑ A, (A.card : ℂ) * Pc θ A =
      ∑ j, -(Complex.I * Real.sin (θ j) * Complex.exp (-(θ j) * Complex.I)) := by
  have step : ∀ A : Finset (Fin N), (A.card : ℂ) * Pc θ A =
      ∑ j, if j ∈ A then Pc θ A else 0 := by
    intro A; rw [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  simp_rw [step]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let a' : Fin N → ℂ := fun k => if k = j then 0 else (Real.cos (θ k) : ℂ)
  have hp := Finset.prod_add (fun i => Complex.I * (Real.sin (θ i) : ℂ)) a' univ
  rw [powerset_univ] at hp
  have lhs : ∑ A : Finset (Fin N), (if j ∈ A then Pc θ A else 0) =
      ∑ t : Finset (Fin N), (∏ i ∈ t, Complex.I * (Real.sin (θ i) : ℂ)) * ∏ i ∈ univ \ t, a' i := by
    refine sum_congr rfl fun A _ => ?_
    rw [← compl_eq_univ_sdiff]
    split_ifs with hj
    · rw [Pc]; congr 1
      refine prod_congr rfl fun k hk => ?_
      have : k ≠ j := by rintro rfl; exact (mem_compl.mp hk) hj
      simp [a', this]
    · rw [prod_eq_zero (i := j) (mem_compl.mpr hj) (by simp [a']), mul_zero]
  rw [lhs, ← hp, ← mul_prod_erase univ _ (mem_univ j)]
  simp only [a', if_pos rfl, add_zero]
  have hq : ∏ x ∈ univ.erase j, (Complex.I * (Real.sin (θ x) : ℂ) + if x = j then 0 else (Real.cos (θ x) : ℂ)) =
      ∏ x ∈ univ.erase j, Complex.exp (θ x * Complex.I) := by
    refine prod_congr rfl fun k hk => ?_
    rw [if_neg (ne_of_mem_erase hk), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hall : Complex.exp (θ j * Complex.I) * ∏ x ∈ univ.erase j, Complex.exp (θ x * Complex.I) = -1 := by
    rw [mul_prod_erase univ (fun x => Complex.exp (θ x * Complex.I)) (mem_univ j), ← Complex.exp_sum,
      ← Finset.sum_mul]
    rw [show (∑ i, (θ i : ℂ)) = ((∑ i, θ i : ℝ) : ℂ) by push_cast; rfl, h, Complex.exp_pi_mul_I]
  have hr : ∏ x ∈ univ.erase j, Complex.exp (θ x * Complex.I) = -Complex.exp (-(θ j) * Complex.I) := by
    have hne : Complex.exp (θ j * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h2 : Complex.exp (-(θ j) * Complex.I) * Complex.exp (θ j * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    calc _ = Complex.exp (-(θ j) * Complex.I) * (Complex.exp (θ j * Complex.I) *
          ∏ x ∈ univ.erase j, Complex.exp (θ x * Complex.I)) := by
            rw [← mul_assoc, h2, one_mul]
      _ = _ := by rw [hall]; ring
  rw [hq, hr]; ring

end OMA.X135w5E

open OMA.S_mo_409028 OMA.X135w5E Finset in
theorem OMA.solution : type_of% @OMA.S_mo_409028.main := by
  intro N θ h
  have h1 := F1 θ h
  have h0 := F0 θ h
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im (congrArg₂ (· - ·) h1 h0)
  simp only [Complex.re_sum, Pc_eq] at hre him
  rw [← sum_sub_distrib] at him
  constructor
  · unfold f3
    rw [sum_filter]
    have : ∀ A : Finset (Fin N), (if Odd A.card ∧ 3 ≤ A.card then
        (-1:ℝ) ^ ((A.card - 3) / 2) * ((A.card : ℝ) - 1) * P θ A else 0) =
        -((((A.card : ℂ) - 1) * Complex.I ^ A.card).im * P θ A) := by
      intro A; rw [← neg_mul, ← w3]; split_ifs <;> simp
    rw [sum_congr rfl fun A _ => this A]
    simp_rw [reim3]
    rw [sum_neg_distrib, ← Complex.im_sum, him]
    rw [Complex.sub_im, Complex.im_sum]
    simp only [termim]
    simp only [Complex.neg_im, Complex.one_im, neg_zero, sub_zero]
    rw [mul_sum, ← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [Real.sin_two_mul]; ring
  · unfold f2
    rw [sum_filter]
    have : ∀ A : Finset (Fin N), (if Even A.card ∧ 2 ≤ A.card then
        (-1:ℝ) ^ ((A.card - 2) / 2) * (A.card : ℝ) * P θ A else 0) =
        -(((A.card : ℂ) * Complex.I ^ A.card).re * P θ A) := by
      intro A; rw [← neg_mul, ← w2]; split_ifs <;> simp
    rw [sum_congr rfl fun A _ => this A]
    simp_rw [reim2]
    rw [sum_neg_distrib, hre]
    simp only [termre]
    rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_; ring
