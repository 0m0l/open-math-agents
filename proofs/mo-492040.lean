import OMAStatements.S_mo_492040
import Mathlib

open OMA.S_mo_492040

lemma h492_hasDeriv (w x : ℝ) :
    HasDerivAt (loss (fun x => x ^ 2) (fun x => -(x ^ 2 - 1) ^ 2) w)
      (4 * w * x * (x ^ 2 - 1) - 2 * x) x := by
  have hl : loss (fun x => x ^ 2) (fun x => -(x ^ 2 - 1) ^ 2) w =
      fun y => w * (y ^ 4 - 2 * y ^ 2 + 1) - y ^ 2 := by
    funext y
    unfold loss
    ring
  rw [hl]
  have h := ((((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 2 x).const_mul 2)).add_const 1).const_mul
    w).sub (hasDerivAt_pow 2 x)
  have h2 : HasDerivAt (fun y => w * (y ^ 4 - 2 * y ^ 2 + 1) - y ^ 2)
      (w * ((4 : ℕ) * x ^ (4 - 1) - 2 * ((2 : ℕ) * x ^ (2 - 1))) - (2 : ℕ) * x ^ (2 - 1)) x := h
  refine h2.congr_deriv ?_
  norm_num
  ring

theorem OMA.solution : type_of% @OMA.S_mo_492040.main := by
  refine ⟨fun x => x ^ 2, fun x => -(x ^ 2 - 1) ^ 2, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_id.pow 2
  · exact ((contDiff_id.pow 2).sub contDiff_const).pow 2 |>.neg
  · intro x; positivity
  · intro x; have := sq_nonneg (x ^ 2 - 1); linarith
  · refine ⟨1, by norm_num, fun y hy => ?_⟩
    have : (y ^ 2 - 1) ^ 2 = 0 := by linarith
    have h : y ^ 2 = 1 := by nlinarith [sq_nonneg (y ^ 2 - 1), pow_eq_zero_iff (n := 2) (a := y ^ 2 - 1) two_ne_zero |>.1 this]
    simp [h]
  · intro w hw z hz hmin
    have hz2 : z ^ 2 = 1 := by
      have : (z ^ 2 - 1) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (n := 2) (a := z ^ 2 - 1) two_ne_zero |>.1 this
      linarith
    have hd := hmin.hasDerivAt_eq_zero (h492_hasDeriv w z)
    rw [hz2] at hd
    have : z = 0 := by linarith
    rw [this] at hz2
    norm_num at hz2
  · intro w η x hw hη hx0 hstep
    have hconst : ∀ k, x k = 0 := by
      intro k
      induction k with
      | zero => exact hx0
      | succ k ih =>
        rw [hstep k, ih, (h492_hasDeriv (w k) 0).deriv]
        ring
    rintro ⟨z, hz, ht⟩
    have : x = fun _ => (0 : ℝ) := funext hconst
    rw [this] at ht
    have hz0 : z = 0 := tendsto_nhds_unique ht tendsto_const_nhds
    rw [hz0] at hz
    norm_num at hz
