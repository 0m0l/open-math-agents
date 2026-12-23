import OMAReductions.R_mo_453695_R1

-- Step mo-453695.R1.H2: hypothesis H2 of reduction mo-453695.R1 = the second component (under the binders L hL) of the
-- root statement OMA.S_mo_453695.main. The body below is adapted from the ACCEPTED root proof proofs/mo-453695.lean,
-- shortened to prove only the row-sum component (via the coefficient formula at j = 0); all credit to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

open Finset PowerSeries OMA.S_mo_453695 in
theorem OMA.solution : OMA.R_mo_453695_R1.H2 := by
  intro L hL n
  -- coefficient expansion of `catalanInt^(j+1)` through the binomial series substituted at `X*catalanInt`
  have E (m j : ℕ) : coeff m (catalanInt^(j+1)) =
      ∑ u ∈ range (m+1), ((j+u).choose u : ℤ)*coeff (m-u) (catalanInt^u) := by
    have hY : HasSubst (X*catalanInt) := HasSubst.X'.mul_left
    have h := congrArg (map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
    have h2 := congrArg (substAlgHom hY) (mk_add_choose_mul_one_sub_pow_eq_one ℤ j)
    simp only [map_add,map_mul,map_pow,map_sub,map_one,map_X,coe_substAlgHom, subst_X hY] at h h2
    rw [← left_inv_eq_right_inv h2 (c := catalanInt^(j+1)) (by rw [← mul_pow, show (1-X*catalanInt)*catalanInt = 1 by rw [catalanInt]; linear_combination -h, one_pow]), coeff_subst' hY,
      finsum_eq_sum_of_support_subset _ (s := range (m+1)) fun u hu => ?_]
    · refine sum_congr rfl fun u hu => ?_
      rw [coeff_mk, Nat.choose_symm_add]
      simp [mul_pow,coeff_X_pow_mul', Nat.lt_succ_iff.1 (mem_range.1 hu)]
    · contrapose! hu
      simp [mul_pow,coeff_X_pow_mul', show ¬ u ≤ m by simpa [Nat.lt_succ_iff] using hu]
  -- the triangle entries are the coefficients of the powers of the Catalan series
  have H (n : ℕ) : ∀ j, (L (n+j) j : ℤ) = coeff n (catalanInt^(j+1)) := by
    refine Nat.strong_induction_on n fun n ih j => ?_
    rcases n with _ | n
    · simp [hL.1, E]
    rw [add_right_comm, hL.2, E, sum_range_succ' _ (n+1), Nat.cast_sum]
    simp
    refine sum_congr rfl fun p hp => ?_
    rw [← ih (n-p) (by omega) p, Nat.sub_add_cancel (by simpa using hp), add_assoc]
  simpa [hL.2 n 0, catalanInt, ← Nat.cast_sum] using H (n+1) 0
