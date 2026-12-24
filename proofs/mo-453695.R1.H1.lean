import OMAReductions.R_mo_453695_R1

-- Step mo-453695.R1.H1: hypothesis H1 of reduction mo-453695.R1 = the first component (under the binders L hL) of the
-- root statement OMA.S_mo_453695.main. The body below is the ACCEPTED root proof proofs/mo-453695.lean vendored
-- verbatim, with only its final theorem renamed (OMA.solution -> oma_root_main_mo_453695); all credit to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
-- Shortened: only the first component (the triangle coefficient formula) is proved now.
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

section

open Finset PowerSeries OMA.S_mo_453695

noncomputable def Y : PowerSeries ℤ := X*catalanInt

theorem Y_hasSubst : HasSubst Y :=
  HasSubst.of_constantCoeff_zero' (by simp [Y])

theorem cat_inv : (1-Y)*catalanInt = 1 := by
  have h := congrArg (map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simp at h
  rw [Y, catalanInt]
  linear_combination -h

theorem subst_choose (j : ℕ) :
    (mk (fun u => ((j+u).choose j : ℤ))).subst Y = catalanInt^(j+1) := by
  have h := congrArg (substAlgHom Y_hasSubst) (mk_add_choose_mul_one_sub_pow_eq_one ℤ j)
  simp only [map_mul, map_pow, map_sub, map_one, coe_substAlgHom, subst_X Y_hasSubst] at h
  exact left_inv_eq_right_inv h (by rw [← mul_pow, cat_inv, one_pow])

theorem coeff_expand' (m j : ℕ) :
    coeff m (catalanInt^(j+1)) =
      ∑ u ∈ range (m+1), ((j+u).choose u : ℤ)*coeff (m-u) (catalanInt^u) := by
  rw [← subst_choose, coeff_subst' Y_hasSubst, finsum_eq_sum_of_support_subset (s := range (m+1))]
  · exact sum_congr rfl fun u hu => by
      rw [coeff_mk, Nat.choose_symm_add]
      simp [Y, mul_pow, coeff_X_pow_mul', mem_range_succ_iff.1 hu]
  · intro u
    simp [Y, mul_pow, coeff_X_pow_mul']
    omega

theorem OMA.solution : OMA.R_mo_453695_R1.H1 := by
  refine fun L hL n => Nat.strong_induction_on n fun n ih j => ?_
  rcases n with _ | n
  · simp [hL.1, coeff_expand']
  rw [coeff_expand', sum_range_succ', show n+1+j=n+j+1 by omega, hL.2, Nat.cast_sum]
  simp
  exact sum_congr rfl fun p hp => by
    simp [← ih (n-p) (by omega) p, Nat.sub_add_cancel (mem_range_succ_iff.1 hp), add_assoc]

end
