import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R2
import Mathlib

/-!
# Linear growth for primitive Dirichlet characters
The character sum over a complete period vanishes. The remaining terms
give a uniform bound, hence a majorant by a constant times t^(-3/2)
for the Mellin integral on [1,∞). This gives the required linear growth.

For the analytic continuation we adapt the argument of @deepqntm in
https://github.com/lefttosolve2/open-math-agents/blob/13608a0254bbf8b6da92269bea8b02eb36506722/reductions/ERH.extended_riemann_hypothesis.R1.H2.R1.lean#L37-L82
to bounded partial sums. Target reduction by @zxcipo753 (#286878).
-/

namespace DirichletAbelBound

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

theorem character_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (B : ℝ) (hB : 0 ≤ B)
    (hpartial : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ B)
    (z : ℂ) (hz : 1 / 2 < z.re) :
    ‖χ.LFunction z‖ ≤ (2 * B) * (1 + ‖z‖) := by
  let a : ℕ → ℂ := fun k ↦ χ k
  let A (t : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k
  let F (s : ℂ) : ℂ := s * mellin A (-s)
  have hsmall {x : ℝ} (hx : x < 1) : A x = 0 := by simp [A, Nat.floor_eq_zero.mpr hx]
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) := by
    apply IsBigO.of_bound B
    exact .of_forall fun n ↦ by simpa [a] using hpartial n
  have hM (s : ℂ) : mellin A (-s) =
      ∫ t : ℝ in Ioi 1, A t * (t : ℂ) ^ (-(s + 1)) := by
    unfold mellin
    simp only [smul_eq_mul, mul_comm _ (A _), show -s - 1 = -(s + 1) by ring]
    rw [← integral_Ici_eq_integral_Ioi (f := fun t : ℝ ↦ A t * (t : ℂ) ^ (-(s + 1))) (x := 1)]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ici (1 : ℝ) ⊆ Ioi 0 from fun _ hx ↦ Set.mem_Ioi.mpr ((by norm_num : (0 : ℝ) < 1).trans_le (Set.mem_Ici.mp hx)))
    intro x hx
    rw [hsmall (lt_of_not_ge hx.2), zero_mul]
  let U := {s : ℂ | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hF : DifferentiableOn ℂ F U := by
    intro s hs
    have htop : A =O[atTop] fun x : ℝ ↦ x ^ (-(0 : ℝ)) := by
      apply IsBigO.of_bound B
      exact .of_forall fun x ↦ by simpa [A, a] using hpartial ⌊x⌋₊
    have hloc : LocallyIntegrableOn A (Ioi 0) := by
      have h := locallyIntegrableOn_mul_sum_Icc a (m := 1) (a := (0 : ℝ)) le_rfl
        (locallyIntegrableOn_const (1 : ℂ))
      simpa only [A, one_mul] using h.mono_set Ioi_subset_Ici_self
    let b := -s.re - 1
    have hbot : A =O[𝓝[>] 0] fun x : ℝ ↦ x ^ (-b) := by
      apply (isBigO_zero (fun x : ℝ ↦ x ^ (-b)) _).congr' _ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
      exact (hsmall hx.2).symm
    have hm := mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := b) (s := -s)
      hloc htop (by simpa [U] using hs) hbot (by dsimp [b]; simp)
    exact (differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)).differentiableWithinAt
  have hpc : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reLm.isLinear (0 : ℝ)).isPreconnected
  have heq : EqOn χ.LFunction F U := by
    apply ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (hF.analyticOnNhd hU) hpc (show (2 : ℂ) ∈ U by norm_num [U])
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
    change 1 < s.re at hs
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    change LSeries a s = s * mellin A (-s)
    rw [hM, LSeries_eq_mul_integral a le_rfl (zero_lt_one.trans hs) (χ.LSeriesSummable_of_one_lt_re hs) hO]
  rw [heq (show z ∈ U from lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hz)]
  change ‖z * mellin A (-z)‖ ≤ _
  rw [norm_mul, hM]
  have hInt : IntegrableOn (fun t : ℝ ↦ B * t ^ (-(3/2 : ℝ))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
  have hi : ‖∫ t : ℝ in Ioi 1, A t * (t : ℂ) ^ (-(z + 1))‖ ≤
      ∫ t : ℝ in Ioi 1, B * t ^ (-(3/2 : ℝ)) := by
    apply norm_integral_le_of_norm_le hInt
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht1)]
    apply mul_le_mul (hpartial ⌊t⌋₊) _ (by positivity) hB
    apply Real.rpow_le_rpow_of_exponent_le ht1.le
    simp only [neg_re, add_re, one_re]
    linarith
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one] at hi
  conv_rhs at hi => norm_num
  nlinarith [mul_le_mul_of_nonneg_left hi (norm_nonneg z)]

end DirichletAbelBound

open Finset

private lemma primitive_ne_principal {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (h : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at h
  omega

private lemma char_sums {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖∑ k ∈ Icc 1 n, χ k‖ ≤ B := by
  have full : (∑ k ∈ range q, χ k) = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hχ]
    refine sum_bij (fun k _ => (k : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (by intros; rfl)
    · intro i hi j hj h
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
        ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val h
    · intro a _
      exact ⟨a.val, mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
  have bound (m : ℕ) : ‖∑ k ∈ range m, χ k‖ ≤ (q : ℝ) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : q ≤ m
      · have hq := NeZero.pos q
        specialize ih (m - q) (by omega)
        conv_lhs => rw [← Nat.add_sub_of_le hm, sum_range_add, full]
        simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using ih
      · calc
          _ ≤ ∑ _k ∈ range m, (1 : ℝ) := (norm_sum_le _ _).trans
            (sum_le_sum fun k _ => χ.norm_le_one k)
          _ = (m : ℝ) := by simp
          _ ≤ q := by exact_mod_cast le_of_not_ge hm
  refine ⟨(q : ℝ) + 1, by positivity, fun n => ?_⟩
  have h := bound (n + 1)
  rw [Nat.range_succ_eq_Icc_zero, ← sum_Ioc_add_eq_sum_Icc n.zero_le] at h
  rw [show Icc 1 n = Ioc 0 n from Icc_succ_left_eq_Ioc _ _]
  have h2 := (norm_sub_le _ _).trans (add_le_add h (χ.norm_le_one (↑(0 : ℕ) : ZMod q)))
  simpa only [add_sub_cancel_right] using h2

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R2.H1 := by
  intro q inst hq χ h
  have hχ := primitive_ne_principal hq χ h
  obtain ⟨B, hB, hs⟩ := char_sums χ hχ
  exact ⟨2 * B, by positivity, DirichletAbelBound.character_bound χ hχ B hB hs⟩
