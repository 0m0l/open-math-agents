import OMAStatements.S_mo_312163
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of `OMA.S_mo_312163.main` (MathOverflow 312163).
Credit: @yhay81
-/

open OMA.S_mo_312163

private lemma trace_mul_conjTranspose_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (M * M.conjTranspose) =
      ∑ i : Fin n, ∑ j : Fin n, M i j * star (M i j) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma mul_star_re_nonneg (z : ℂ) : 0 ≤ (z * star z).re := by
  change 0 ≤ (z * starRingEnd ℂ z).re
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  exact add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

private lemma re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma im_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma mul_star_im_zero (z : ℂ) : (z * star z).im = 0 := by
  change (z * starRingEnd ℂ z).im = 0
  simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_312163.main := by
  constructor
  · intro n A _ _ π
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f₁ f₁' f₂
      simp [tracePairing, map_add, add_mul, Matrix.trace_add]
    · intro c f₁ f₂
      simp [tracePairing, map_smul, Matrix.trace_smul]
    · intro f₁ f₂ f₂'
      simp [tracePairing, map_add, Matrix.conjTranspose_add, mul_add, Matrix.trace_add]
    · intro c f₁ f₂
      simp [tracePairing, map_smul, Matrix.conjTranspose_smul, Matrix.trace_smul]
    · intro f₁ f₂
      simp only [tracePairing]
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · intro f
      simp only [tracePairing, trace_mul_conjTranspose_eq_sum]
      constructor
      · rw [re_finset_sum]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [re_finset_sum]
        exact Finset.sum_nonneg fun j _ => mul_star_re_nonneg (π f i j)
      · rw [im_finset_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [im_finset_sum]
        exact Finset.sum_eq_zero fun j _ => mul_star_im_zero (π f i j)
  · intro n M
    constructor
    · intro htr
      rw [trace_mul_conjTranspose_eq_sum] at htr
      have hre : (∑ i : Fin n, ∑ j : Fin n, (M i j * star (M i j)).re) = 0 := by
        have h1 := congrArg Complex.re htr
        simpa [re_finset_sum] using h1
      have hi0 : ∀ i : Fin n, (∑ j : Fin n, (M i j * star (M i j)).re) = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
          Finset.sum_nonneg fun j _ => mul_star_re_nonneg (M k j)).mp hre i (Finset.mem_univ i)
      ext i j
      have hij : (M i j * star (M i j)).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
          mul_star_re_nonneg (M i k)).mp (hi0 i) j (Finset.mem_univ j)
      change (M i j * starRingEnd ℂ (M i j)).re = 0 at hij
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at hij
      have hre0 : (M i j).re = 0 := by
        have h1 : (M i j).re * (M i j).re = 0 :=
          le_antisymm (by linarith [mul_self_nonneg (M i j).im]) (mul_self_nonneg (M i j).re)
        exact mul_self_eq_zero.mp h1
      have him0 : (M i j).im = 0 := by
        have h1 : (M i j).im * (M i j).im = 0 :=
          le_antisymm (by linarith [mul_self_nonneg (M i j).re]) (mul_self_nonneg (M i j).im)
        exact mul_self_eq_zero.mp h1
      exact Complex.ext hre0 him0
    · intro h0
      rw [h0]
      simp
