import OMAReductions.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1
import Mathlib

-- Step wp-find-the-value-of-the-de-bruijn-newman-constant.R1.H3
-- Credit: @gdyan2022

namespace OMA.Step_de_bruijn_newman_R1_H3

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

-- ============================================================================
-- Section 1: Theta Series, Termwise Derivatives, and Continuity on R
-- ============================================================================

private def psi (x : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x)

private def gTerm (n : ℕ) (u : ℝ) : ℝ :=
  Real.exp u * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))

private def gTerm1 (n : ℕ) (u : ℝ) : ℝ :=
  (Real.exp u - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)) *
    Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))

private def gTerm2 (n : ℕ) (u : ℝ) : ℝ :=
  (Real.exp u - 24 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u) +
      16 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)) *
    Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))

private def phiTerm (n : ℕ) (u : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) -
      3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)) *
    Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))

private def gFun (u : ℝ) : ℝ := ∑' n : ℕ, gTerm n u
private def gFun1 (u : ℝ) : ℝ := ∑' n : ℕ, gTerm1 n u
private def gFun2 (u : ℝ) : ℝ := ∑' n : ℕ, gTerm2 n u
private def phiFun (u : ℝ) : ℝ := ∑' n : ℕ, phiTerm n u

private lemma gFun_eq_exp_mul_psi (u : ℝ) :
    gFun u = Real.exp u * psi (Real.exp (4 * u)) := by
  unfold gFun psi gTerm
  exact tsum_mul_left

private lemma gTerm2_sub_gTerm (n : ℕ) (u : ℝ) :
    gTerm2 n u - gTerm n u = 8 * phiTerm n u := by
  unfold gTerm2 gTerm phiTerm
  ring

private lemma hasDerivAt_gTerm (n : ℕ) (u : ℝ) :
    HasDerivAt (gTerm n) (gTerm1 n u) u := by
  unfold gTerm gTerm1
  have h4 : HasDerivAt (fun x : ℝ => Real.exp (4 * x)) (4 * Real.exp (4 * u)) u :=
    (((hasDerivAt_id' u).const_mul (4 : ℝ)).exp).congr_deriv (by ring)
  have hinner : HasDerivAt
      (fun x : ℝ => -Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * x))
      ((-Real.pi * ((n : ℝ) + 1) ^ 2) * (4 * Real.exp (4 * u))) u :=
    h4.const_mul (-Real.pi * ((n : ℝ) + 1) ^ 2)
  have hexp : HasDerivAt
      (fun x : ℝ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * x)))
      (Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) *
        ((-Real.pi * ((n : ℝ) + 1) ^ 2) * (4 * Real.exp (4 * u)))) u :=
    hinner.exp
  refine ((Real.hasDerivAt_exp u).mul hexp).congr_deriv ?_
  have he5 : Real.exp (5 * u) = Real.exp u * Real.exp (4 * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he5]
  ring

private lemma hasDerivAt_gTerm1 (n : ℕ) (u : ℝ) :
    HasDerivAt (gTerm1 n) (gTerm2 n u) u := by
  unfold gTerm1 gTerm2
  have h4 : HasDerivAt (fun x : ℝ => Real.exp (4 * x)) (4 * Real.exp (4 * u)) u :=
    (((hasDerivAt_id' u).const_mul (4 : ℝ)).exp).congr_deriv (by ring)
  have h5 : HasDerivAt (fun x : ℝ => Real.exp (5 * x)) (5 * Real.exp (5 * u)) u :=
    (((hasDerivAt_id' u).const_mul (5 : ℝ)).exp).congr_deriv (by ring)
  have hpoly : HasDerivAt
      (fun x : ℝ => Real.exp x - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * x))
      (Real.exp u - (4 * Real.pi * ((n : ℝ) + 1) ^ 2) * (5 * Real.exp (5 * u))) u :=
    (Real.hasDerivAt_exp u).sub (h5.const_mul (4 * Real.pi * ((n : ℝ) + 1) ^ 2))
  have hexp : HasDerivAt
      (fun x : ℝ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * x)))
      (Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) *
        ((-Real.pi * ((n : ℝ) + 1) ^ 2) * (4 * Real.exp (4 * u)))) u :=
    (h4.const_mul (-Real.pi * ((n : ℝ) + 1) ^ 2)).exp
  refine (hpoly.mul hexp).congr_deriv ?_
  have he5 : Real.exp (5 * u) = Real.exp u * Real.exp (4 * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he9 : Real.exp (9 * u) = Real.exp (5 * u) * Real.exp (4 * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he9, he5]
  ring

private lemma pow_le_pow_four (n : ℕ) :
    (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 ∧ ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h4 : ((n : ℝ) + 1) ^ 4 = ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by ring
  rw [h4]
  constructor <;> nlinarith

private def domTerm (a b : ℝ) (n : ℕ) : ℝ :=
  (1 + 24 * Real.pi + 16 * Real.pi ^ 2) *
    max (Real.exp b) (Real.exp (9 * b)) *
    HurwitzKernelBounds.f_nat 4 1 (Real.exp (4 * a)) n

private lemma summable_domTerm (a b : ℝ) : Summable (domTerm a b) := by
  unfold domTerm
  exact (HurwitzKernelBounds.summable_f_nat 4 1 (Real.exp_pos (4 * a))).mul_left _

private lemma exp_le_max_exp {b y : ℝ} (hy : y ≤ b) :
    Real.exp y ≤ max (Real.exp b) (Real.exp (9 * b)) ∧
      Real.exp (5 * y) ≤ max (Real.exp b) (Real.exp (9 * b)) ∧
      Real.exp (9 * y) ≤ max (Real.exp b) (Real.exp (9 * b)) := by
  rcases le_or_gt y 0 with hy0 | hy0
  · have h5 : Real.exp (5 * y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
    have h9 : Real.exp (9 * y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
    have hb1 : Real.exp y ≤ max (Real.exp b) (Real.exp (9 * b)) :=
      (Real.exp_le_exp.mpr hy).trans (le_max_left _ _)
    exact ⟨hb1, h5.trans hb1, h9.trans hb1⟩
  · have hb_pos : 0 < b := lt_of_lt_of_le hy0 hy
    have h19 : Real.exp y ≤ Real.exp (9 * b) := Real.exp_le_exp.mpr (by linarith)
    have h59 : Real.exp (5 * y) ≤ Real.exp (9 * b) := Real.exp_le_exp.mpr (by linarith)
    have h99 : Real.exp (9 * y) ≤ Real.exp (9 * b) := Real.exp_le_exp.mpr (by linarith)
    exact ⟨h19.trans (le_max_right _ _), h59.trans (le_max_right _ _), h99.trans (le_max_right _ _)⟩

private lemma local_bounds {a b y : ℝ} (hay : a ≤ y) (hyb : y ≤ b) (n : ℕ) :
    ‖gTerm n y‖ ≤ domTerm a b n ∧
      ‖gTerm1 n y‖ ≤ domTerm a b n ∧
      ‖gTerm2 n y‖ ≤ domTerm a b n ∧
      ‖phiTerm n y‖ ≤ domTerm a b n := by
  obtain ⟨he1, he5, he9⟩ := exp_le_max_exp hyb
  obtain ⟨hp0, hp2⟩ := pow_le_pow_four n
  have hexp_decay : Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * y)) ≤
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * a)) := by
    apply Real.exp_le_exp.mpr
    have h4 : Real.exp (4 * a) ≤ Real.exp (4 * y) := Real.exp_le_exp.mpr (by linarith)
    have hnn : 0 ≤ Real.pi * ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  let M := max (Real.exp b) (Real.exp (9 * b))
  have hM_pos : 0 ≤ M := le_trans (Real.exp_pos b).le (le_max_left _ _)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : 0 < Real.pi ^ 2 := by positivity
  have hf_eq : HurwitzKernelBounds.f_nat 4 1 (Real.exp (4 * a)) n =
      ((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * a)) := rfl
  have hexp_pos : 0 ≤ Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * y)) :=
    (Real.exp_pos _).le
  have hM1 : Real.exp y ≤ M * ((n : ℝ) + 1) ^ 4 := by
    calc
      Real.exp y ≤ M * 1 := by linarith
      _ ≤ M * ((n : ℝ) + 1) ^ 4 := mul_le_mul_of_nonneg_left hp0 hM_pos
  have hM5 : ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y) ≤ M * ((n : ℝ) + 1) ^ 4 := by
    calc
      ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y) ≤ ((n : ℝ) + 1) ^ 4 * M :=
        mul_le_mul hp2 he5 (by positivity) (by positivity)
      _ = M * ((n : ℝ) + 1) ^ 4 := mul_comm _ _
  have hM9 : ((n : ℝ) + 1) ^ 4 * Real.exp (9 * y) ≤ M * ((n : ℝ) + 1) ^ 4 := by
    calc
      ((n : ℝ) + 1) ^ 4 * Real.exp (9 * y) ≤ ((n : ℝ) + 1) ^ 4 * M :=
        mul_le_mul_of_nonneg_left he9 (by positivity)
      _ = M * ((n : ℝ) + 1) ^ 4 := mul_comm _ _
  have h_nonneg_M4 : 0 ≤ M * ((n : ℝ) + 1) ^ 4 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gTerm domTerm
    rw [hf_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos y).le, abs_of_nonneg hexp_pos]
    have hpre : Real.exp y ≤ (1 + 24 * Real.pi + 16 * Real.pi ^ 2) * M * ((n : ℝ) + 1) ^ 4 := by
      have h_extra : 0 ≤ (24 * Real.pi + 16 * Real.pi ^ 2) * (M * ((n : ℝ) + 1) ^ 4) := by
        positivity
      linarith
    exact (mul_le_mul hpre hexp_decay hexp_pos (by positivity)).trans_eq (by ring)
  · unfold gTerm1 domTerm
    rw [hf_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp_pos]
    have habs : |Real.exp y - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y)| ≤
        (1 + 24 * Real.pi + 16 * Real.pi ^ 2) * M * ((n : ℝ) + 1) ^ 4 := by
      have htri : |Real.exp y - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y)| ≤
          Real.exp y + 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y) := by
        have hpos1 : 0 ≤ Real.exp y := (Real.exp_pos y).le
        have hpos2 : 0 ≤ 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y) := by positivity
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2])
      have h2 : 4 * Real.pi * (((n : ℝ) + 1) ^ 2 * Real.exp (5 * y)) ≤
          24 * Real.pi * (M * ((n : ℝ) + 1) ^ 4) := by nlinarith
      have h3 : 0 ≤ 16 * Real.pi ^ 2 * (M * ((n : ℝ) + 1) ^ 4) := by positivity
      linarith
    exact (mul_le_mul habs hexp_decay hexp_pos (by positivity)).trans_eq (by ring)
  · unfold gTerm2 domTerm
    rw [hf_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp_pos]
    have habs : |Real.exp y - 24 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y) +
          16 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * y)| ≤
        (1 + 24 * Real.pi + 16 * Real.pi ^ 2) * M * ((n : ℝ) + 1) ^ 4 := by
      have hpos1 : 0 ≤ Real.exp y := (Real.exp_pos y).le
      have hpos2 : 0 ≤ 24 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y) := by positivity
      have hpos3 : 0 ≤ 16 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * y) := by positivity
      have htri : |Real.exp y - 24 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y) +
            16 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * y)| ≤
          Real.exp y + 24 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y) +
            16 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * y) := by
        calc
          _ ≤ |Real.exp y - 24 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y)| +
                |16 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * y)| := abs_add_le _ _
          _ ≤ (|Real.exp y| + |24 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y)|) +
                |16 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * y)| :=
              add_le_add (abs_sub _ _) le_rfl
          _ = _ := by rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2, abs_of_nonneg hpos3]
      have h2 : 24 * Real.pi * (((n : ℝ) + 1) ^ 2 * Real.exp (5 * y)) ≤
          24 * Real.pi * (M * ((n : ℝ) + 1) ^ 4) := by nlinarith
      have h3 : 16 * Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (9 * y)) ≤
          16 * Real.pi ^ 2 * (M * ((n : ℝ) + 1) ^ 4) := by nlinarith
      linarith
    exact (mul_le_mul habs hexp_decay hexp_pos (by positivity)).trans_eq (by ring)
  · unfold phiTerm domTerm
    rw [hf_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp_pos]
    have habs : |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * y) -
          3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y)| ≤
        (1 + 24 * Real.pi + 16 * Real.pi ^ 2) * M * ((n : ℝ) + 1) ^ 4 := by
      have hpos1 : 0 ≤ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * y) := by positivity
      have hpos2 : 0 ≤ 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y) := by positivity
      have htri : |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * y) -
            3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y)| ≤
          2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * y) +
            3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * y) :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2])
      have h1 : 2 * Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (9 * y)) ≤
          16 * Real.pi ^ 2 * (M * ((n : ℝ) + 1) ^ 4) := by nlinarith
      have h2 : 3 * Real.pi * (((n : ℝ) + 1) ^ 2 * Real.exp (5 * y)) ≤
          24 * Real.pi * (M * ((n : ℝ) + 1) ^ 4) := by nlinarith
      linarith
    exact (mul_le_mul habs hexp_decay hexp_pos (by positivity)).trans_eq (by ring)

private lemma summable_gTerm (u : ℝ) : Summable (fun n => gTerm n u) :=
  Summable.of_norm_bounded (summable_domTerm u u) fun n => (local_bounds le_rfl le_rfl n).1

private lemma summable_gTerm1 (u : ℝ) : Summable (fun n => gTerm1 n u) :=
  Summable.of_norm_bounded (summable_domTerm u u) fun n => (local_bounds le_rfl le_rfl n).2.1

private lemma summable_gTerm2 (u : ℝ) : Summable (fun n => gTerm2 n u) :=
  Summable.of_norm_bounded (summable_domTerm u u) fun n => (local_bounds le_rfl le_rfl n).2.2.1

private lemma hasDerivAt_gFun (u : ℝ) : HasDerivAt gFun (gFun1 u) u := by
  refine hasDerivAt_tsum_of_isPreconnected (summable_domTerm (u - 1) (u + 1))
    isOpen_Ioo isPreconnected_Ioo (fun n y _ => hasDerivAt_gTerm n y)
    (fun n y hy => (local_bounds (le_of_lt hy.1) (le_of_lt hy.2) n).2.1)
    (by simp) (summable_gTerm u) (by simp)

private lemma hasDerivAt_gFun1 (u : ℝ) : HasDerivAt gFun1 (gFun2 u) u := by
  refine hasDerivAt_tsum_of_isPreconnected (summable_domTerm (u - 1) (u + 1))
    isOpen_Ioo isPreconnected_Ioo (fun n y _ => hasDerivAt_gTerm1 n y)
    (fun n y hy => (local_bounds (le_of_lt hy.1) (le_of_lt hy.2) n).2.2.1)
    (by simp) (summable_gTerm1 u) (by simp)

private lemma gFun2_sub_gFun (u : ℝ) : gFun2 u - gFun u = 8 * phiFun u := by
  unfold gFun2 gFun phiFun
  rw [← (summable_gTerm2 u).tsum_sub (summable_gTerm u), ← tsum_mul_left]
  congr 1
  funext n
  exact gTerm2_sub_gTerm n u

private lemma continuous_phiFun : Continuous phiFun := by
  rw [continuous_iff_continuousAt]
  intro u
  have hcont : ContinuousOn phiFun (Ioo (u - 1) (u + 1)) := by
    refine continuousOn_tsum (fun n => ?_) (summable_domTerm (u - 1) (u + 1))
      (fun n y hy => (local_bounds (le_of_lt hy.1) (le_of_lt hy.2) n).2.2.2)
    unfold phiTerm
    fun_prop
  exact hcont.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))

-- ============================================================================
-- Section 2: Jacobi Theta Functional Equation and gFun1(0) = -1/2
-- ============================================================================

private lemma evenKernel_zero_eq_two_psi_add_one {x : ℝ} (hx : 0 < x) :
    HurwitzZeta.evenKernel 0 x = 2 * psi x + 1 := by
  have hsum := HurwitzZeta.hasSum_nat_cosKernel₀ 0 hx
  have hterm : (fun n : ℕ => 2 * Real.cos (2 * Real.pi * (0 : ℝ) * (↑n + 1)) *
      Real.exp (-Real.pi * (↑n + 1) ^ 2 * x)) =
      fun n : ℕ => 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x) := by
    funext n
    simp
  rw [hterm] at hsum
  have htsum : 2 * psi x = HurwitzZeta.cosKernel (0 : ℝ) x - 1 := by
    rw [← hsum.tsum_eq, psi, tsum_mul_left]
  have hzero : ((0 : ℝ) : UnitAddCircle) = 0 := QuotientAddGroup.mk_zero _
  rw [hzero, ← congrFun HurwitzZeta.evenKernel_eq_cosKernel_of_zero x] at htsum
  linarith

private lemma two_gFun_add_exp_even (u : ℝ) :
    2 * gFun u + Real.exp u = 2 * gFun (-u) + Real.exp (-u) := by
  have hx : 0 < Real.exp (4 * u) := Real.exp_pos (4 * u)
  have hinv_eq : 1 / Real.exp (4 * u) = Real.exp (4 * (-u)) := by
    rw [one_div, ← Real.exp_neg]
    congr 1
    ring
  have hx_inv : 0 < 1 / Real.exp (4 * u) := by positivity
  have hfe := HurwitzZeta.evenKernel_functional_equation 0 (Real.exp (4 * u))
  rw [← congrFun HurwitzZeta.evenKernel_eq_cosKernel_of_zero (1 / Real.exp (4 * u)),
    evenKernel_zero_eq_two_psi_add_one hx,
    evenKernel_zero_eq_two_psi_add_one hx_inv, hinv_eq] at hfe
  have hrpow : 1 / (Real.exp (4 * u)) ^ (1 / 2 : ℝ) = Real.exp (-2 * u) := by
    rw [← Real.exp_mul, one_div, ← Real.exp_neg]
    congr 1
    ring
  rw [hrpow] at hfe
  have hmul := congrArg (fun t => Real.exp u * t) hfe
  have he1 : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [gFun_eq_exp_mul_psi u, gFun_eq_exp_mul_psi (-u)]
  calc
    2 * (Real.exp u * psi (Real.exp (4 * u))) + Real.exp u
      = Real.exp u * (2 * psi (Real.exp (4 * u)) + 1) := by ring
    _ = Real.exp u * (Real.exp (-2 * u) * (2 * psi (Real.exp (4 * -u)) + 1)) := hmul
    _ = (Real.exp u * Real.exp (-2 * u)) * (2 * psi (Real.exp (4 * -u)) + 1) := by ring
    _ = Real.exp (-u) * (2 * psi (Real.exp (4 * -u)) + 1) := by rw [he1]
    _ = 2 * (Real.exp (-u) * psi (Real.exp (4 * -u))) + Real.exp (-u) := by ring

private lemma gFun1_zero : gFun1 0 = -1 / 2 := by
  let θ : ℝ → ℝ := fun u => 2 * gFun u + Real.exp u
  have hd_pos : HasDerivAt θ (2 * gFun1 0 + Real.exp 0) 0 :=
    ((hasDerivAt_gFun 0).const_mul 2).add (Real.hasDerivAt_exp 0)
  have hd_neg_at : HasDerivAt θ (2 * gFun1 0 + Real.exp 0) (-0) := by
    simpa only [neg_zero] using hd_pos
  have hd_comp : HasDerivAt (fun u : ℝ => θ (-u)) ((2 * gFun1 0 + Real.exp 0) * (-1)) 0 :=
    hd_neg_at.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have h_eq : (fun u : ℝ => θ (-u)) = θ := by
    funext u
    exact (two_gFun_add_exp_even u).symm
  rw [h_eq] at hd_comp
  have huniq := hd_pos.unique hd_comp
  rw [Real.exp_zero] at huniq
  linarith

-- ============================================================================
-- Section 3: Super-Exponential Decay and Integrability on Ioi 0
-- ============================================================================

private lemma norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (w * Complex.I).re ≤ ‖w * Complex.I‖ := Complex.re_le_norm _
      _ = ‖w‖ := by simp
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (-w * Complex.I).re ≤ ‖-w * Complex.I‖ := Complex.re_le_norm _
      _ = ‖w‖ := by simp
  calc
    ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_two]
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ Real.exp ‖w‖ := by linarith

private lemma norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (-w * Complex.I).re ≤ ‖-w * Complex.I‖ := Complex.re_le_norm _
      _ = ‖w‖ := by simp
  have h2 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (w * Complex.I).re ≤ ‖w * Complex.I‖ := Complex.re_le_norm _
      _ = ‖w‖ := by simp
  calc
    ‖(Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
    _ ≤ (‖Complex.exp (-w * Complex.I)‖ + ‖Complex.exp (w * Complex.I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ ≤ Real.exp ‖w‖ := by linarith

private def tailSeriesConst : ℝ :=
  (1 + 24 * Real.pi + 16 * Real.pi ^ 2) *
    ∑' n : ℕ, HurwitzKernelBounds.f_nat 4 1 (1 / 2) n

private lemma tailSeriesConst_nonneg : 0 ≤ tailSeriesConst := by
  unfold tailSeriesConst
  refine mul_nonneg (by positivity) (tsum_nonneg fun n => ?_)
  unfold HurwitzKernelBounds.f_nat
  positivity

private lemma bound_nonneg_u {u : ℝ} (hu : 0 ≤ u) :
    ‖gFun u‖ ≤ tailSeriesConst * Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) ∧
      ‖gFun1 u‖ ≤ tailSeriesConst * Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) ∧
      ‖phiFun u‖ ≤ tailSeriesConst * Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) := by
  have hsum_f : Summable (HurwitzKernelBounds.f_nat 4 1 (1 / 2)) :=
    HurwitzKernelBounds.summable_f_nat 4 1 (by norm_num)
  let bnd : ℕ → ℝ := fun n =>
    (1 + 24 * Real.pi + 16 * Real.pi ^ 2) *
      Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) *
      HurwitzKernelBounds.f_nat 4 1 (1 / 2) n
  have hsum_bnd : Summable bnd := hsum_f.mul_left _
  have htsum_bnd : ∑' n : ℕ, bnd n =
      tailSeriesConst * Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) := by
    unfold bnd tailSeriesConst
    rw [tsum_mul_left]
    ring
  have hterm_le : ∀ n : ℕ,
      ‖gTerm n u‖ ≤ bnd n ∧ ‖gTerm1 n u‖ ≤ bnd n ∧ ‖phiTerm n u‖ ≤ bnd n := by
    intro n
    obtain ⟨hp0, hp2⟩ := pow_le_pow_four n
    have he1 : Real.exp u ≤ Real.exp (9 * u) := Real.exp_le_exp.mpr (by linarith)
    have he5 : Real.exp (5 * u) ≤ Real.exp (9 * u) := Real.exp_le_exp.mpr (by linarith)
    have he4_one : (1 : ℝ) ≤ Real.exp (4 * u) := Real.one_le_exp (by linarith)
    have hn_sq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hexp_split : Real.exp (9 * u) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) ≤
        Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) *
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (1 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hpi : 0 < Real.pi := Real.pi_pos
      have hprod1 : ((n : ℝ) + 1) ^ 2 * (Real.exp (4 * u) / 2) ≥ Real.exp (4 * u) / 2 := by
        nlinarith
      have hprod2 : ((n : ℝ) + 1) ^ 2 * (Real.exp (4 * u) / 2) ≥ ((n : ℝ) + 1) ^ 2 / 2 := by
        nlinarith
      nlinarith
    have hf_eq : HurwitzKernelBounds.f_nat 4 1 (1 / 2) n =
        ((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (1 / 2)) := rfl
    have hexp_pos : 0 ≤ Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) :=
      (Real.exp_pos _).le
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpi2 : 0 < Real.pi ^ 2 := by positivity
    have hu9_1 : Real.exp u ≤ ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) := by
      calc
        Real.exp u ≤ 1 * Real.exp (9 * u) := by linarith
        _ ≤ ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) :=
            mul_le_mul_of_nonneg_right hp0 (Real.exp_pos (9 * u)).le
    have hu9_5 : ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u) ≤
        ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) :=
      mul_le_mul hp2 he5 (by positivity) (by positivity)
    have hnn_49 : 0 ≤ ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · unfold gTerm bnd
      rw [hf_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos u).le,
        abs_of_nonneg hexp_pos]
      have h1 : Real.exp u ≤ (1 + 24 * Real.pi + 16 * Real.pi ^ 2) *
          (((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)) := by
        have hextra : 0 ≤ (24 * Real.pi + 16 * Real.pi ^ 2) *
            (((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)) := by positivity
        linarith
      calc
        Real.exp u * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))
          ≤ ((1 + 24 * Real.pi + 16 * Real.pi ^ 2) * (((n : ℝ) + 1) ^ 4 * Real.exp (9 * u))) *
              Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) :=
            mul_le_mul_of_nonneg_right h1 hexp_pos
        _ = (1 + 24 * Real.pi + 16 * Real.pi ^ 2) * ((n : ℝ) + 1) ^ 4 *
              (Real.exp (9 * u) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))) := by
            ring
        _ ≤ (1 + 24 * Real.pi + 16 * Real.pi ^ 2) * ((n : ℝ) + 1) ^ 4 *
              (Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) *
                Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (1 / 2))) :=
            mul_le_mul_of_nonneg_left hexp_split (by positivity)
        _ = _ := by ring
    · unfold gTerm1 bnd
      rw [hf_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp_pos]
      have hpos1 : 0 ≤ Real.exp u := (Real.exp_pos u).le
      have hpos2 : 0 ≤ 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u) := by positivity
      have habs : |Real.exp u - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)| ≤
          (1 + 24 * Real.pi + 16 * Real.pi ^ 2) * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) := by
        have htri : |Real.exp u - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)| ≤
            Real.exp u + 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u) :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2])
        have ha2 : 4 * Real.pi * (((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)) ≤
            24 * Real.pi * (((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)) := by nlinarith
        have ha3 : 0 ≤ 16 * Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)) := by positivity
        linarith
      calc
        |Real.exp u - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)| *
            Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))
          ≤ ((1 + 24 * Real.pi + 16 * Real.pi ^ 2) * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)) *
              Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) :=
            mul_le_mul_of_nonneg_right habs hexp_pos
        _ = (1 + 24 * Real.pi + 16 * Real.pi ^ 2) * ((n : ℝ) + 1) ^ 4 *
              (Real.exp (9 * u) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))) := by
            ring
        _ ≤ (1 + 24 * Real.pi + 16 * Real.pi ^ 2) * ((n : ℝ) + 1) ^ 4 *
              (Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) *
                Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (1 / 2))) :=
            mul_le_mul_of_nonneg_left hexp_split (by positivity)
        _ = _ := by ring
    · unfold phiTerm bnd
      rw [hf_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp_pos]
      have hpos1 : 0 ≤ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) := by positivity
      have hpos2 : 0 ≤ 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u) := by positivity
      have habs : |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) -
            3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)| ≤
          (1 + 24 * Real.pi + 16 * Real.pi ^ 2) * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) := by
        have htri : |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) -
              3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)| ≤
            2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) +
              3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u) :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2])
        have ha1 : 2 * Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)) ≤
            16 * Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)) := by nlinarith
        have ha2 : 3 * Real.pi * (((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)) ≤
            24 * Real.pi * (((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)) := by nlinarith
        linarith
      calc
        |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) -
              3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)| *
            Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))
          ≤ ((1 + 24 * Real.pi + 16 * Real.pi ^ 2) * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)) *
              Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) :=
            mul_le_mul_of_nonneg_right habs hexp_pos
        _ = (1 + 24 * Real.pi + 16 * Real.pi ^ 2) * ((n : ℝ) + 1) ^ 4 *
              (Real.exp (9 * u) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))) := by
            ring
        _ ≤ (1 + 24 * Real.pi + 16 * Real.pi ^ 2) * ((n : ℝ) + 1) ^ 4 *
              (Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) *
                Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (1 / 2))) :=
            mul_le_mul_of_nonneg_left hexp_split (by positivity)
        _ = _ := by ring
  rw [← htsum_bnd]
  exact ⟨tsum_of_norm_bounded hsum_bnd.hasSum fun n => (hterm_le n).1,
    tsum_of_norm_bounded hsum_bnd.hasSum fun n => (hterm_le n).2.1,
    tsum_of_norm_bounded hsum_bnd.hasSum fun n => (hterm_le n).2.2⟩

private lemma super_exp_le_exp_neg (A : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) * Real.exp (A * u) ≤
      Real.exp ((A + 10) ^ 2 / (8 * Real.pi)) * Real.exp (-u) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlin : 1 + 2 * u ≤ Real.exp (2 * u) := by
    have := Real.add_one_le_exp (2 * u)
    linarith
  have hsq : 4 * u ^ 2 ≤ Real.exp (4 * u) := by
    have hmul : (1 + 2 * u) * (1 + 2 * u) ≤ Real.exp (2 * u) * Real.exp (2 * u) :=
      mul_self_le_mul_self (by positivity) hlin
    have he4 : Real.exp (2 * u) * Real.exp (2 * u) = Real.exp (4 * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he4] at hmul
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_u2 : 2 * Real.pi * u ^ 2 ≤ (Real.pi / 2) * Real.exp (4 * u) := by nlinarith
  have hcomp_sq : 0 ≤ 2 * Real.pi * (u - (A + 10) / (4 * Real.pi)) ^ 2 := by positivity
  have hexpand : 2 * Real.pi * (u - (A + 10) / (4 * Real.pi)) ^ 2 =
      2 * Real.pi * u ^ 2 - (A + 10) * u + (A + 10) ^ 2 / (8 * Real.pi) := by
    field_simp [hpi.ne']
    ring
  linarith

private lemma integrableOn_gFun_cos (z : ℂ) :
    IntegrableOn (fun u : ℝ => (gFun u : ℂ) * Complex.cos (z * u)) (Ioi 0) := by
  have hcont_g : Continuous gFun :=
    Differentiable.continuous (fun u => (hasDerivAt_gFun u).differentiableAt)
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => (gFun u : ℂ) * Complex.cos (z * u)) (volume.restrict (Ioi 0)) := by
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  let C := tailSeriesConst * Real.exp ((‖z‖ + 10) ^ 2 / (8 * Real.pi))
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul C) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt hu
  have hcos : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (‖z‖ * u) := by
    have hnorm : ‖z * (u : ℂ)‖ = ‖z‖ * u := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
    have h := norm_cos_le_exp (z * (u : ℂ))
    rwa [hnorm] at h
  have hg := (bound_nonneg_u hu0).1
  have hsup := super_exp_le_exp_neg ‖z‖ hu0
  have htc : 0 ≤ tailSeriesConst := tailSeriesConst_nonneg
  rw [norm_mul, Complex.norm_real]
  calc
    ‖gFun u‖ * ‖Complex.cos (z * (u : ℂ))‖
      ≤ (tailSeriesConst * Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u))) *
          Real.exp (‖z‖ * u) := mul_le_mul hg hcos (norm_nonneg _) (by positivity)
    _ = tailSeriesConst *
          (Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) * Real.exp (‖z‖ * u)) := by ring
    _ ≤ tailSeriesConst *
          (Real.exp ((‖z‖ + 10) ^ 2 / (8 * Real.pi)) * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left hsup htc
    _ = C * Real.exp (-u) := by dsimp [C]; ring

private lemma integrableOn_gFun_exp (w : ℂ) :
    IntegrableOn (fun u : ℝ => (gFun u : ℂ) * Complex.exp (w * u)) (Ioi 0) := by
  have hcont_g : Continuous gFun :=
    Differentiable.continuous (fun u => (hasDerivAt_gFun u).differentiableAt)
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => (gFun u : ℂ) * Complex.exp (w * u)) (volume.restrict (Ioi 0)) := by
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  let C := tailSeriesConst * Real.exp ((‖w‖ + 10) ^ 2 / (8 * Real.pi))
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul C) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt hu
  have hexp_le : ‖Complex.exp (w * (u : ℂ))‖ ≤ Real.exp (‖w‖ * u) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (w * (u : ℂ)).re ≤ ‖w * (u : ℂ)‖ := Complex.re_le_norm _
      _ = ‖w‖ * u := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
  have hg := (bound_nonneg_u hu0).1
  have hsup := super_exp_le_exp_neg ‖w‖ hu0
  have htc : 0 ≤ tailSeriesConst := tailSeriesConst_nonneg
  rw [norm_mul, Complex.norm_real]
  calc
    ‖gFun u‖ * ‖Complex.exp (w * (u : ℂ))‖
      ≤ (tailSeriesConst * Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u))) *
          Real.exp (‖w‖ * u) := mul_le_mul hg hexp_le (norm_nonneg _) (by positivity)
    _ = tailSeriesConst *
          (Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) * Real.exp (‖w‖ * u)) := by ring
    _ ≤ tailSeriesConst *
          (Real.exp ((‖w‖ + 10) ^ 2 / (8 * Real.pi)) * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left hsup htc
    _ = C * Real.exp (-u) := by dsimp [C]; ring

private lemma integrableOn_phiFun_cos (z : ℂ) :
    IntegrableOn (fun u : ℝ => (phiFun u : ℂ) * Complex.cos (z * u)) (Ioi 0) := by
  have hcont_p : Continuous phiFun := continuous_phiFun
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => (phiFun u : ℂ) * Complex.cos (z * u)) (volume.restrict (Ioi 0)) := by
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  let C := tailSeriesConst * Real.exp ((‖z‖ + 10) ^ 2 / (8 * Real.pi))
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul C) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt hu
  have hcos : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (‖z‖ * u) := by
    have hnorm : ‖z * (u : ℂ)‖ = ‖z‖ * u := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
    have h := norm_cos_le_exp (z * (u : ℂ))
    rwa [hnorm] at h
  have hp := (bound_nonneg_u hu0).2.2
  have hsup := super_exp_le_exp_neg ‖z‖ hu0
  have htc : 0 ≤ tailSeriesConst := tailSeriesConst_nonneg
  rw [norm_mul, Complex.norm_real]
  calc
    ‖phiFun u‖ * ‖Complex.cos (z * (u : ℂ))‖
      ≤ (tailSeriesConst * Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u))) *
          Real.exp (‖z‖ * u) := mul_le_mul hp hcos (norm_nonneg _) (by positivity)
    _ = tailSeriesConst *
          (Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) * Real.exp (‖z‖ * u)) := by ring
    _ ≤ tailSeriesConst *
          (Real.exp ((‖z‖ + 10) ^ 2 / (8 * Real.pi)) * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left hsup htc
    _ = C * Real.exp (-u) := by dsimp [C]; ring

private lemma tendsto_antideriv_atTop (z : ℂ) :
    Tendsto (fun u : ℝ => (gFun1 u : ℂ) * Complex.cos (z * u) +
      z * (gFun u : ℂ) * Complex.sin (z * u)) atTop (𝓝 0) := by
  let C := (1 + ‖z‖) * tailSeriesConst * Real.exp ((‖z‖ + 10) ^ 2 / (8 * Real.pi))
  refine squeeze_zero_norm' (a := fun u : ℝ => C * Real.exp (-u)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu0
    have hcos : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (‖z‖ * u) := by
      have hnorm : ‖z * (u : ℂ)‖ = ‖z‖ * u := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
      have h := norm_cos_le_exp (z * (u : ℂ))
      rwa [hnorm] at h
    have hsin : ‖Complex.sin (z * (u : ℂ))‖ ≤ Real.exp (‖z‖ * u) := by
      have hnorm : ‖z * (u : ℂ)‖ = ‖z‖ * u := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
      have h := norm_sin_le_exp (z * (u : ℂ))
      rwa [hnorm] at h
    obtain ⟨hg, hg1, _⟩ := bound_nonneg_u hu0
    have hsup := super_exp_le_exp_neg ‖z‖ hu0
    have htc : 0 ≤ tailSeriesConst := tailSeriesConst_nonneg
    have h1 : ‖(gFun1 u : ℂ) * Complex.cos (z * (u : ℂ))‖ ≤
        tailSeriesConst * Real.exp ((‖z‖ + 10) ^ 2 / (8 * Real.pi)) * Real.exp (-u) := by
      rw [norm_mul, Complex.norm_real]
      calc
        ‖gFun1 u‖ * ‖Complex.cos (z * (u : ℂ))‖
          ≤ (tailSeriesConst * Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u))) *
              Real.exp (‖z‖ * u) := mul_le_mul hg1 hcos (norm_nonneg _) (by positivity)
        _ = tailSeriesConst *
              (Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) * Real.exp (‖z‖ * u)) := by ring
        _ ≤ tailSeriesConst *
              (Real.exp ((‖z‖ + 10) ^ 2 / (8 * Real.pi)) * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left hsup htc
        _ = _ := by ring
    have h2 : ‖z * (gFun u : ℂ) * Complex.sin (z * (u : ℂ))‖ ≤
        ‖z‖ * (tailSeriesConst * Real.exp ((‖z‖ + 10) ^ 2 / (8 * Real.pi)) * Real.exp (-u)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
      calc
        ‖gFun u‖ * ‖Complex.sin (z * (u : ℂ))‖
          ≤ (tailSeriesConst * Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u))) *
              Real.exp (‖z‖ * u) := mul_le_mul hg hsin (norm_nonneg _) (by positivity)
        _ = tailSeriesConst *
              (Real.exp (9 * u - (Real.pi / 2) * Real.exp (4 * u)) * Real.exp (‖z‖ * u)) := by ring
        _ ≤ tailSeriesConst *
              (Real.exp ((‖z‖ + 10) ^ 2 / (8 * Real.pi)) * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left hsup htc
        _ = _ := by ring
    calc
      ‖(gFun1 u : ℂ) * Complex.cos (z * (u : ℂ)) + z * (gFun u : ℂ) * Complex.sin (z * (u : ℂ))‖
        ≤ ‖(gFun1 u : ℂ) * Complex.cos (z * (u : ℂ))‖ +
            ‖z * (gFun u : ℂ) * Complex.sin (z * (u : ℂ))‖ := norm_add_le _ _
      _ ≤ tailSeriesConst * Real.exp ((‖z‖ + 10) ^ 2 / (8 * Real.pi)) * Real.exp (-u) +
            ‖z‖ * (tailSeriesConst * Real.exp ((‖z‖ + 10) ^ 2 / (8 * Real.pi)) * Real.exp (-u)) :=
          add_le_add h1 h2
      _ = C * Real.exp (-u) := by dsimp [C]; ring
  · simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C

-- ============================================================================
-- Section 4: Mellin Representation of completedRiemannZeta₀ on the Critical Line
-- ============================================================================

private lemma ofReal_exp_cpow (y : ℝ) (w : ℂ) :
    ((Real.exp y : ℝ) : ℂ) ^ w = Complex.exp ((y : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero y)),
    ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]

private lemma completedRiemannZeta₀_eq_eight_integral_gFun (z : ℂ) :
    let s : ℂ := 1 / 2 + Complex.I * z / 2
    completedRiemannZeta₀ s =
      8 * ∫ u in Ioi (0 : ℝ), (gFun u : ℂ) * Complex.cos (z * u) := by
  intro s
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have hzeta : completedRiemannZeta₀ s = mellin P.f_modif (s / 2) / 2 := rfl
  rw [hzeta]
  let G : ℝ → ℂ := fun x => (x : ℂ) ^ (s / 2 - 1) • P.f_modif x
  have hmellin_eq : mellin P.f_modif (s / 2) = ∫ x in Ioi (0 : ℝ), G x := rfl
  have hmellin_int : IntegrableOn G (Ioi (0 : ℝ)) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1
  let φ : ℝ → ℝ := fun u => Real.exp (4 * u)
  let φ' : ℝ → ℝ := fun u => 4 * Real.exp (4 * u)
  have himg : φ '' univ = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_Ioi, φ]
    constructor
    · rintro ⟨u, rfl⟩
      exact Real.exp_pos _
    · intro hx
      refine ⟨Real.log x / 4, ?_⟩
      rw [show 4 * (Real.log x / 4) = Real.log x by ring, Real.exp_log hx]
  have hinj : InjOn φ univ := fun u₁ _ u₂ _ h => by
    have := Real.exp_injective h
    linarith
  have hφ_deriv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt φ (φ' u) univ u := by
    intro u _
    dsimp [φ, φ']
    exact ((((hasDerivAt_id' u).const_mul (4 : ℝ)).exp).congr_deriv (by ring)).hasDerivWithinAt
  have hsub_int : IntegrableOn (fun u : ℝ => |φ' u| • G (φ u)) univ := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hφ_deriv hinj G,
      himg]
    exact hmellin_int
  have hsub_val : ∫ x in Ioi (0 : ℝ), G x = ∫ u in univ, |φ' u| • G (φ u) := by
    rw [← himg]
    exact integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hφ_deriv hinj G
  let H : ℝ → ℂ := fun u => |φ' u| • G (φ u)
  have hsplit : ∫ u in (univ : Set ℝ), H u = (∫ u in Iic (0 : ℝ), H u) + ∫ u in Ioi (0 : ℝ), H u := by
    rw [← Iic_union_Ioi (a := (0 : ℝ))]
    exact setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hsub_int.mono_set (subset_univ _)) (hsub_int.mono_set (subset_univ _))
  have hneg_ic : ∫ u in Iic (0 : ℝ), H u = ∫ u in Ioi (0 : ℝ), H (-u) := by
    simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) H).symm
  have hH_pos : ∀ u ∈ Ioi (0 : ℝ),
      H u = 8 * ((gFun u : ℂ) * Complex.exp (z * Complex.I * u)) := by
    intro u (hu : 0 < u)
    have he_gt1 : 1 < Real.exp (4 * u) := Real.one_lt_exp_iff.mpr (by linarith)
    have hf_mod : P.f_modif (Real.exp (4 * u)) = 2 * (psi (Real.exp (4 * u)) : ℂ) := by
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr he_gt1),
        indicator_of_notMem (notMem_Ioo_of_ge he_gt1.le), add_zero]
      dsimp [P, HurwitzZeta.hurwitzEvenFEPair]
      rw [if_pos rfl, evenKernel_zero_eq_two_psi_add_one (Real.exp_pos (4 * u))]
      push_cast
      ring
    dsimp only [H, G, φ, φ']
    rw [abs_of_pos (by positivity : 0 < 4 * Real.exp (4 * u)), Complex.real_smul, smul_eq_mul,
      hf_mod, ofReal_exp_cpow, gFun_eq_exp_mul_psi u]
    push_cast
    have hexp_comb : Complex.exp (4 * (u : ℂ)) * Complex.exp (4 * (u : ℂ) * (s / 2 - 1)) =
        Complex.exp (u : ℂ) * Complex.exp (z * Complex.I * (u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      dsimp [s]
      ring
    calc
      4 * Complex.exp (4 * (u : ℂ)) *
          (Complex.exp (4 * (u : ℂ) * (s / 2 - 1)) * (2 * (psi (Real.exp (4 * u)) : ℂ)))
        = 8 * ((Complex.exp (4 * (u : ℂ)) * Complex.exp (4 * (u : ℂ) * (s / 2 - 1))) *
            (psi (Real.exp (4 * u)) : ℂ)) := by ring
      _ = 8 * ((Complex.exp (u : ℂ) * Complex.exp (z * Complex.I * (u : ℂ))) *
            (psi (Real.exp (4 * u)) : ℂ)) := by rw [hexp_comb]
      _ = 8 * (Complex.exp (u : ℂ) * (psi (Real.exp (4 * u)) : ℂ) *
            Complex.exp (z * Complex.I * (u : ℂ))) := by ring
  have hH_neg : ∀ u ∈ Ioi (0 : ℝ),
      H (-u) = 8 * ((gFun u : ℂ) * Complex.exp (-(z * Complex.I) * u)) := by
    intro u (hu : 0 < u)
    have he_lt1 : Real.exp (4 * (-u)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have he_pos : 0 < Real.exp (4 * (-u)) := Real.exp_pos _
    have hinv_eq : 1 / Real.exp (4 * (-u)) = Real.exp (4 * u) := by
      rw [one_div, ← Real.exp_neg]
      congr 1
      ring
    have hrpow_neg : (Real.exp (4 * (-u))) ^ (-(1 / 2 : ℝ)) = Real.exp (2 * u) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    have hrpow_pos : 1 / (Real.exp (4 * (-u))) ^ (1 / 2 : ℝ) = Real.exp (2 * u) := by
      rw [← Real.exp_mul, one_div, ← Real.exp_neg]
      congr 1
      ring
    have hfe := HurwitzZeta.evenKernel_functional_equation 0 (Real.exp (4 * (-u)))
    rw [← congrFun HurwitzZeta.evenKernel_eq_cosKernel_of_zero (1 / Real.exp (4 * (-u))),
      hinv_eq, hrpow_pos, evenKernel_zero_eq_two_psi_add_one (Real.exp_pos (4 * u))] at hfe
    have hf_mod : P.f_modif (Real.exp (4 * (-u))) =
        2 * (Real.exp (2 * u) : ℂ) * (psi (Real.exp (4 * u)) : ℂ) := by
      simp only [WeakFEPair.f_modif, Pi.add_apply,
        indicator_of_notMem (notMem_Ioi.mpr he_lt1.le), zero_add,
        indicator_of_mem (mem_Ioo.mpr ⟨he_pos, he_lt1⟩)]
      dsimp [P, HurwitzZeta.hurwitzEvenFEPair]
      rw [hrpow_neg, hfe]
      push_cast
      ring
    dsimp only [H, G, φ, φ']
    rw [abs_of_pos (by positivity : 0 < 4 * Real.exp (4 * (-u))), Complex.real_smul, smul_eq_mul,
      hf_mod, ofReal_exp_cpow, gFun_eq_exp_mul_psi u]
    push_cast
    have hexp_comb : Complex.exp (4 * -(u : ℂ)) * Complex.exp (4 * -(u : ℂ) * (s / 2 - 1)) *
          Complex.exp (2 * (u : ℂ)) =
        Complex.exp (u : ℂ) * Complex.exp (-(z * Complex.I) * (u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      dsimp [s]
      ring
    calc
      4 * Complex.exp (4 * -(u : ℂ)) *
          (Complex.exp (4 * -(u : ℂ) * (s / 2 - 1)) *
            (2 * Complex.exp (2 * (u : ℂ)) * (psi (Real.exp (4 * u)) : ℂ)))
        = 8 * ((Complex.exp (4 * -(u : ℂ)) * Complex.exp (4 * -(u : ℂ) * (s / 2 - 1)) *
            Complex.exp (2 * (u : ℂ))) * (psi (Real.exp (4 * u)) : ℂ)) := by ring
      _ = 8 * ((Complex.exp (u : ℂ) * Complex.exp (-(z * Complex.I) * (u : ℂ))) *
            (psi (Real.exp (4 * u)) : ℂ)) := by rw [hexp_comb]
      _ = 8 * (Complex.exp (u : ℂ) * (psi (Real.exp (4 * u)) : ℂ) *
            Complex.exp (-(z * Complex.I) * (u : ℂ))) := by ring
  have hint_p : IntegrableOn
      (fun u : ℝ => (8 : ℂ) * ((gFun u : ℂ) * Complex.exp (z * Complex.I * u))) (Ioi 0) :=
    (integrableOn_gFun_exp (z * Complex.I)).const_mul 8
  have hint_m : IntegrableOn
      (fun u : ℝ => (8 : ℂ) * ((gFun u : ℂ) * Complex.exp (-(z * Complex.I) * u))) (Ioi 0) :=
    (integrableOn_gFun_exp (-(z * Complex.I))).const_mul 8
  rw [hmellin_eq, hsub_val, hsplit, hneg_ic,
    setIntegral_congr_fun measurableSet_Ioi hH_neg,
    setIntegral_congr_fun measurableSet_Ioi hH_pos,
    ← integral_add hint_m hint_p]
  have hsum_cos : ∀ u ∈ Ioi (0 : ℝ),
      (8 : ℂ) * ((gFun u : ℂ) * Complex.exp (-(z * Complex.I) * u)) +
          (8 : ℂ) * ((gFun u : ℂ) * Complex.exp (z * Complex.I * u)) =
        (16 : ℂ) * ((gFun u : ℂ) * Complex.cos (z * u)) := by
    intro u _
    rw [Complex.cos]
    have h1 : z * (u : ℂ) * Complex.I = z * Complex.I * (u : ℂ) := by ring
    have h2 : -(z * (u : ℂ)) * Complex.I = -(z * Complex.I) * (u : ℂ) := by ring
    rw [h1, h2]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsum_cos, integral_const_mul]
  ring

-- ============================================================================
-- Section 5: Twice Integration by Parts via Single Antiderivative F
-- ============================================================================

private lemma hasDerivAt_antideriv (z : ℂ) (u : ℝ) :
    HasDerivAt
      (fun x : ℝ => (gFun1 x : ℂ) * Complex.cos (z * x) + z * (gFun x : ℂ) * Complex.sin (z * x))
      (8 * ((phiFun u : ℂ) * Complex.cos (z * u)) +
        (1 + z ^ 2) * ((gFun u : ℂ) * Complex.cos (z * u))) u := by
  have hlin : HasDerivAt (fun w : ℂ => z * w) z (u : ℂ) :=
    ((hasDerivAt_id' (u : ℂ)).const_mul z).congr_deriv (mul_one z)
  have hcos : HasDerivAt (fun x : ℝ => Complex.cos (z * (x : ℂ)))
      (-Complex.sin (z * (u : ℂ)) * z) u :=
    ((Complex.hasDerivAt_cos (z * (u : ℂ))).comp (u : ℂ) hlin).comp_ofReal
  have hsin : HasDerivAt (fun x : ℝ => Complex.sin (z * (x : ℂ)))
      (Complex.cos (z * (u : ℂ)) * z) u :=
    ((Complex.hasDerivAt_sin (z * (u : ℂ))).comp (u : ℂ) hlin).comp_ofReal
  have hg : HasDerivAt (fun x : ℝ => (gFun x : ℂ)) (gFun1 u : ℂ) u :=
    (hasDerivAt_gFun u).ofReal_comp
  have hg1 : HasDerivAt (fun x : ℝ => (gFun1 x : ℂ)) (gFun2 u : ℂ) u :=
    (hasDerivAt_gFun1 u).ofReal_comp
  have hterm1 : HasDerivAt (fun x : ℝ => (gFun1 x : ℂ) * Complex.cos (z * (x : ℂ)))
      ((gFun2 u : ℂ) * Complex.cos (z * (u : ℂ)) +
        (gFun1 u : ℂ) * (-Complex.sin (z * (u : ℂ)) * z)) u :=
    hg1.mul hcos
  have hterm2 : HasDerivAt (fun x : ℝ => z * (gFun x : ℂ) * Complex.sin (z * (x : ℂ)))
      (z * (gFun1 u : ℂ) * Complex.sin (z * (u : ℂ)) +
        z * (gFun u : ℂ) * (Complex.cos (z * (u : ℂ)) * z)) u :=
    (hg.const_mul z).mul hsin
  refine (hterm1.add hterm2).congr_deriv ?_
  have hsub : (gFun2 u : ℂ) = 8 * (phiFun u : ℂ) + (gFun u : ℂ) := by
    have h := gFun2_sub_gFun u
    have hc : ((gFun2 u - gFun u : ℝ) : ℂ) = ((8 * phiFun u : ℝ) : ℂ) := congrArg Complex.ofReal h
    push_cast at hc
    linear_combination hc
  rw [hsub]
  ring

theorem prove_H3 : OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1.H3 := by
  refine ⟨(1 / 8 : ℂ), by norm_num, fun z => ?_⟩
  have h_integrand : ∀ u ∈ Ioi (0 : ℝ),
      (((Real.exp (0 * u ^ 2) : ℝ) : ℂ) * ((phiFun u : ℝ) : ℂ)) * Complex.cos (z * u) =
        (phiFun u : ℂ) * Complex.cos (z * u) := by
    intro u _
    rw [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
  change (∫ u in Ioi (0 : ℝ),
      (((Real.exp (0 * u ^ 2) : ℝ) : ℂ) * ((phiFun u : ℝ) : ℂ)) * Complex.cos (z * u)) = _
  rw [setIntegral_congr_fun measurableSet_Ioi h_integrand]
  have hint_phi := integrableOn_phiFun_cos z
  have hint_g := integrableOn_gFun_cos z
  have hint_F' : IntegrableOn
      (fun u : ℝ => (8 : ℂ) * ((phiFun u : ℂ) * Complex.cos (z * u)) +
        (1 + z ^ 2) * ((gFun u : ℂ) * Complex.cos (z * u))) (Ioi (0 : ℝ)) :=
    (hint_phi.const_mul 8).add (hint_g.const_mul (1 + z ^ 2))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ => hasDerivAt_antideriv z u) hint_F' (tendsto_antideriv_atTop z)
  rw [integral_add (hint_phi.const_mul 8) (hint_g.const_mul (1 + z ^ 2)),
    integral_const_mul, integral_const_mul] at hftc
  have hF0 : (0 : ℂ) - ((gFun1 (0 : ℝ) : ℂ) * Complex.cos (z * (0 : ℝ)) +
      z * (gFun (0 : ℝ) : ℂ) * Complex.sin (z * (0 : ℝ))) = 1 / 2 := by
    rw [Complex.ofReal_zero, mul_zero, Complex.cos_zero, Complex.sin_zero, gFun1_zero]
    push_cast
    ring
  rw [hF0] at hftc
  have hzeta := completedRiemannZeta₀_eq_eight_integral_gFun z
  dsimp only at hzeta
  rw [hzeta]
  let I_phi := ∫ u in Ioi (0 : ℝ), (phiFun u : ℂ) * Complex.cos (z * u)
  let I_g := ∫ u in Ioi (0 : ℝ), (gFun u : ℂ) * Complex.cos (z * u)
  change 8 * I_phi + (1 + z ^ 2) * I_g = 1 / 2 at hftc
  change I_phi = (1 / 8 : ℂ) * ((1 / 2 : ℂ) *
    ((1 / 2 + Complex.I * z / 2) * ((1 / 2 + Complex.I * z / 2) - 1) * (8 * I_g) + 1))
  have hs_sq : (1 / 2 + Complex.I * z / 2) * ((1 / 2 + Complex.I * z / 2) - 1) =
      -(1 + z ^ 2) / 4 := by
    linear_combination (z ^ 2 / 4) * Complex.I_sq
  rw [hs_sq]
  linear_combination (1 / 8 : ℂ) * hftc

end

end OMA.Step_de_bruijn_newman_R1_H3

theorem OMA.solution : OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1.H3 :=
  OMA.Step_de_bruijn_newman_R1_H3.prove_H3
