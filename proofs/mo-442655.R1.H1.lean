import OMAReductions.R_mo_442655_R1
import Mathlib

open Complex (add_im add_re normSq normSq_apply sq_norm sub_im sub_re)
open Finset (mem_univ mul_sum sum_add_distrib sum_congr sum_ite_eq' sum_le_sum univ)
open Matrix (mem_unitaryGroup_iff mulVec mul_apply one_apply star_apply unitaryGroup)
open Fin (revPerm rev_injective rev_rev val val_rev)
open Real (sq_sqrt sqrt sqrt_nonneg)

open OMA.S_mo_442655 Matrix BigOperators

private theorem en_sq {n : ℕ} (x : Fin n → ℂ) : euclid x ^ 2 = ∑ i, normSq (x i) := by
  unfold euclid
  rw [EuclideanSpace.norm_sq_eq]
  simp [sq_norm]

private theorem en_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ euclid x := norm_nonneg _

private theorem pair_sq (a b : ℂ) :
    normSq (a - star b) + normSq (b + star a) =
      2 * (normSq a + normSq b) := by
  simp [normSq_apply, sub_re, sub_im, add_re, add_im]
  ring

private noncomputable def signedRev (n : ℕ) : Mat n :=
  fun i j => if j = i.rev then (if i < i.rev then 1 else -1) else 0

private theorem signedRev_mulVec {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    (signedRev n *ᵥ x) i = (if i < i.rev then 1 else -1) * x i.rev := by
  classical
  simp [mulVec, dotProduct, signedRev]

private theorem signedRev_mem (n : ℕ) : signedRev n ∈ unitaryGroup (Fin n) ℂ := by
  classical
  rw [mem_unitaryGroup_iff]
  ext i j
  rw [mul_apply]
  simp only [signedRev, star_apply, apply_ite star, star_zero]
  simp_rw [ite_mul, zero_mul]
  rw [sum_ite_eq', if_pos (mem_univ _)]
  by_cases h : i = j
  · subst j
    simp only [ite_true, one_apply, star_one, star_neg]
    split <;> simp
  · have hr : i.rev ≠ j.rev := fun e => h (rev_injective e)
    simp [h, hr]

private theorem sum_rev {n : ℕ} (f : Fin n → ℝ) : (∑ i : Fin n, f i.rev) = ∑ i, f i := by
  exact Equiv.sum_comp revPerm f

private theorem even_bound {n : ℕ} (hn : Even n) (x : Fin n → ℂ) :
    euclid (x - signedRev n *ᵥ star x) ≤ sqrt 2 * euclid x := by
  let y := x - signedRev n *ᵥ star x
  have hp (i : Fin n) : normSq (y i) + normSq (y i.rev) =
      2 * (normSq (x i) + normSq (x i.rev)) := by
    have hne : i ≠ i.rev := by
      intro e
      obtain ⟨k, hk⟩ := hn
      have he := congrArg val e
      simp [val_rev] at he
      have hi := i.isLt
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [y, Pi.sub_apply, signedRev_mulVec, rev_rev, h, not_lt.mpr h.le, sub_neg_eq_add] using pair_sq (x i) (x i.rev)
    · simpa [y, Pi.sub_apply, signedRev_mulVec, rev_rev, h, not_lt.mpr h.le, sub_neg_eq_add, add_comm] using pair_sq (x i.rev) (x i)
  have hs := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ => hp i)
  have hs' : (∑ i, normSq (y i)) + (∑ i, normSq (y i)) =
      2 * ((∑ i, normSq (x i)) + (∑ i, normSq (x i))) := by
    calc
      _ = ∑ i : Fin n, (normSq (y i) + normSq (y i.rev)) := by
        rw [sum_add_distrib, sum_rev (fun i => normSq (y i))]
      _ = ∑ i : Fin n, 2 * (normSq (x i) + normSq (x i.rev)) := hs
      _ = _ := by
        rw [← mul_sum, sum_add_distrib, sum_rev (fun i => normSq (x i))]
  have he : euclid y ^ 2 = 2 * euclid x ^ 2 := by
    rw [en_sq, en_sq]
    linarith
  change euclid y ≤ sqrt 2 * euclid x
  have hh : (sqrt 2 * euclid x)^2 = euclid y ^ 2 := by
    rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2), he]
  nlinarith [en_nonneg y, mul_nonneg (sqrt_nonneg 2) (en_nonneg x)]

private theorem odd_bound {n : ℕ} (x : Fin n → ℂ) : euclid (x - star x) ≤ 2 * euclid x := by
  have h (i : Fin n) : normSq ((x - star x) i) ≤ 4 * normSq (x i) := by
    simp [normSq_apply, sub_re, sub_im]
    nlinarith [sq_nonneg (x i).re]
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) => h i)
  rw [← mul_sum, ← en_sq, ← en_sq] at hs
  nlinarith [en_nonneg (x - star x), en_nonneg x]

theorem OMA.solution : OMA.R_mo_442655_R1.H1 := by
  intro n hn
  by_cases h : Even n
  · simp only [if_pos h]
    refine ⟨sqrt_nonneg _, 1, ⟨signedRev n, signedRev_mem n⟩, fun x => ?_⟩
    simpa using even_bound h x
  · simp only [if_neg h]
    refine ⟨by norm_num, 1, 1, fun x => ?_⟩
    simpa using odd_bound x
