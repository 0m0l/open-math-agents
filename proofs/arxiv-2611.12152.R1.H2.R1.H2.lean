-- Credit: @GusEllerm
import OMAReductions.R_arxiv_2611_12152_R1_H2_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace OMA.S_arxiv_2611_12152_R1_H2_R1_H2

open Complex Real Set Filter Topology MeasureTheory Finset
open scoped Real
open OMA.R_arxiv_2611_12152_R1

/-! ### Elementary exponential & tail helpers -/

private lemma exp_neg_le_inv_poly8 {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (-c) ≤ (1 + c + c ^ 2 / 2 + c ^ 3 / 6 + c ^ 4 / 24 +
      c ^ 5 / 120 + c ^ 6 / 720 + c ^ 7 / 5040)⁻¹ := by
  have hsum : 1 + c + c ^ 2 / 2 + c ^ 3 / 6 + c ^ 4 / 24 +
      c ^ 5 / 120 + c ^ 6 / 720 + c ^ 7 / 5040 ≤ Real.exp c := by
    have h := Real.sum_le_exp_of_nonneg hc 8
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial, pow_zero, pow_one, zero_add] at h
    norm_num at h ⊢
    linarith
  have hpos : (0 : ℝ) < 1 + c + c ^ 2 / 2 + c ^ 3 / 6 + c ^ 4 / 24 +
      c ^ 5 / 120 + c ^ 6 / 720 + c ^ 7 / 5040 := by positivity
  rw [Real.exp_neg]
  exact inv_anti₀ hpos hsum

private lemma exp_neg_le_of_le {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    Real.exp (-c₂) ≤ Real.exp (-c₁) :=
  Real.exp_le_exp.mpr (neg_le_neg h)

private lemma exp_sq_tail_ge7 {x : ℝ} (hx : 0 < x) :
    ∑' k : ℕ, Real.exp (-x * ((k + 7 : ℝ) ^ 2 - 1)) ≤
      Real.exp (-48 * x) / (1 - Real.exp (-14 * x)) := by
  have hr_lt : Real.exp (-14 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nonneg : 0 ≤ Real.exp (-14 * x) := (Real.exp_pos _).le
  have hgeom : Summable (fun k : ℕ ↦ Real.exp (-48 * x) * (Real.exp (-14 * x)) ^ k) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  have hle : ∀ k : ℕ, Real.exp (-x * ((k + 7 : ℝ) ^ 2 - 1)) ≤
      Real.exp (-48 * x) * (Real.exp (-14 * x)) ^ k := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [sq_nonneg (k : ℝ)]
  have hsum_eq : ∑' k : ℕ, Real.exp (-48 * x) * (Real.exp (-14 * x)) ^ k =
      Real.exp (-48 * x) / (1 - Real.exp (-14 * x)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt, div_eq_mul_inv]
  rw [← hsum_eq]
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hle hgeom) hgeom

private lemma exp_sq_tail_ge3 {x : ℝ} (hx : 0 < x) :
    ∑' k : ℕ, Real.exp (-x * ((k + 3 : ℝ) ^ 2 - 1)) ≤
      Real.exp (-8 * x) / (1 - Real.exp (-7 * x)) := by
  have hr_lt : Real.exp (-7 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nonneg : 0 ≤ Real.exp (-7 * x) := (Real.exp_pos _).le
  have hgeom : Summable (fun k : ℕ ↦ Real.exp (-8 * x) * (Real.exp (-7 * x)) ^ k) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  have hle : ∀ k : ℕ, Real.exp (-x * ((k + 3 : ℝ) ^ 2 - 1)) ≤
      Real.exp (-8 * x) * (Real.exp (-7 * x)) ^ k := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk0)
        nlinarith
    nlinarith
  have hsum_eq : ∑' k : ℕ, Real.exp (-8 * x) * (Real.exp (-7 * x)) ^ k =
      Real.exp (-8 * x) / (1 - Real.exp (-7 * x)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt, div_eq_mul_inv]
  rw [← hsum_eq]
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hle hgeom) hgeom

/-! ### Lower bounds on `θ_χ(t)` -/

private lemma theta_lower_via_tail {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) {t : ℝ} (ht : 0 < t) :
    let x := Real.pi * t / (N : ℝ)
    Real.exp (-x) * (1 -
      (|(χ (2 : ℕ)).re| * Real.exp (-3 * x) +
       |(χ (3 : ℕ)).re| * Real.exp (-8 * x) +
       |(χ (4 : ℕ)).re| * Real.exp (-15 * x) +
       |(χ (5 : ℕ)).re| * Real.exp (-24 * x) +
       |(χ (6 : ℕ)).re| * Real.exp (-35 * x) +
       Real.exp (-48 * x) / (1 - Real.exp (-14 * x)))) ≤
    ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) := by
  intro x
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hx : 0 < x := div_pos (mul_pos Real.pi_pos ht) hN
  have hsumm := summable_theta_even χ ht
  have hterm_eq : ∀ m : ℕ,
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) =
      Real.exp (-x) * Real.exp (-x * ((m + 1 : ℝ) ^ 2 - 1)) := by
    intro m
    rw [← Real.exp_add]
    congr 1
    dsimp [x]
    ring
  have h0 : (χ (1 : ℕ)).re = 1 := by simp
  have hsplit : ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) =
      Real.exp (-x) + ∑' m : ℕ, (χ (m + 2 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ)) := by
    rw [hsumm.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one, h0]
    congr 1
    · dsimp [x]; ring_nf
    · refine tsum_congr fun m ↦ ?_
      push_cast; ring_nf
  rw [hsplit]
  have hsumm_shift : Summable (fun m : ℕ ↦ (χ (m + 2 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ))) := by
    have h1 := (summable_nat_add_iff 1).mpr hsumm
    refine h1.congr fun m ↦ ?_
    push_cast; ring_nf
  have hsumm_abs : Summable (fun m : ℕ ↦ |(χ (m + 2 : ℕ)).re| *
      Real.exp (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ))) := by
    refine hsumm_shift.abs.congr fun m ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hneg_le : -(∑' m : ℕ, |(χ (m + 2 : ℕ)).re| *
      Real.exp (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ))) ≤
      ∑' m : ℕ, (χ (m + 2 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ)) := by
    rw [← tsum_neg]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) hsumm_abs.neg hsumm_shift
    have hab : -|(χ (m + 2 : ℕ)).re| ≤ (χ (m + 2 : ℕ)).re := neg_abs_le _
    nlinarith [Real.exp_pos (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ))]
  -- Split off 5 terms (m = 0..4, corresponding to n = 2..6) from hsumm_abs
  have h5 := hsumm_abs.sum_add_tsum_nat_add 5
  have htail_eq : ∑' k : ℕ, |(χ (k + 5 + 2 : ℕ)).re| *
      Real.exp (-Real.pi * t * ((k + 5 + 2 : ℝ) ^ 2) / (N : ℝ)) ≤
      Real.exp (-x) * (Real.exp (-48 * x) / (1 - Real.exp (-14 * x))) := by
    have hsumm_k : Summable (fun k : ℕ ↦ Real.exp (-x) * Real.exp (-x * ((k + 7 : ℝ) ^ 2 - 1))) := by
      have hr_lt : Real.exp (-14 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hgeom : Summable (fun k : ℕ ↦ Real.exp (-x) * (Real.exp (-48 * x) * (Real.exp (-14 * x)) ^ k)) :=
        ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _).mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [sq_nonneg (k : ℝ)]
    have hstep1 : ∑' k : ℕ, |(χ (k + 5 + 2 : ℕ)).re| *
        Real.exp (-Real.pi * t * ((k + 5 + 2 : ℝ) ^ 2) / (N : ℝ)) ≤
        ∑' k : ℕ, Real.exp (-x) * Real.exp (-x * ((k + 7 : ℝ) ^ 2 - 1)) := by
      have hsumm_lhs : Summable (fun k : ℕ ↦ |(χ (k + 5 + 2 : ℕ)).re| *
          Real.exp (-Real.pi * t * ((k + 5 + 2 : ℝ) ^ 2) / (N : ℝ))) :=
        ((summable_nat_add_iff 5).mpr hsumm_abs).congr fun k ↦ by push_cast; ring_nf
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hsumm_lhs hsumm_k
      have hre : |(χ (k + 5 + 2 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
      have hexp : Real.exp (-Real.pi * t * ((k + 5 + 2 : ℝ) ^ 2) / (N : ℝ)) =
          Real.exp (-x) * Real.exp (-x * ((k + 7 : ℝ) ^ 2 - 1)) := by
        rw [← Real.exp_add]; congr 1; dsimp [x]; ring
      rw [hexp]
      exact mul_le_of_le_one_left (by positivity) hre
    refine hstep1.trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (exp_sq_tail_ge7 hx) (Real.exp_pos _).le
  have hsum5_eq : ∑ i ∈ Finset.range 5, |(χ (i + 2 : ℕ)).re| *
      Real.exp (-Real.pi * t * ((i + 2 : ℝ) ^ 2) / (N : ℝ)) =
      Real.exp (-x) * (
        |(χ (2 : ℕ)).re| * Real.exp (-3 * x) +
        |(χ (3 : ℕ)).re| * Real.exp (-8 * x) +
        |(χ (4 : ℕ)).re| * Real.exp (-15 * x) +
        |(χ (5 : ℕ)).re| * Real.exp (-24 * x) +
        |(χ (6 : ℕ)).re| * Real.exp (-35 * x)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h2 := hterm_eq 1; have h3 := hterm_eq 2; have h4 := hterm_eq 3
    have h5' := hterm_eq 4; have h6 := hterm_eq 5
    norm_num at h2 h3 h4 h5' h6 ⊢
    rw [h2, h3, h4, h5', h6]
    ring
  have habs_le : ∑' m : ℕ, |(χ (m + 2 : ℕ)).re| *
      Real.exp (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ)) ≤
      Real.exp (-x) * (
        |(χ (2 : ℕ)).re| * Real.exp (-3 * x) +
        |(χ (3 : ℕ)).re| * Real.exp (-8 * x) +
        |(χ (4 : ℕ)).re| * Real.exp (-15 * x) +
        |(χ (5 : ℕ)).re| * Real.exp (-24 * x) +
        |(χ (6 : ℕ)).re| * Real.exp (-35 * x) +
        Real.exp (-48 * x) / (1 - Real.exp (-14 * x))) := by
    rw [← h5, hsum5_eq]
    have htail_cast : ∑' i : ℕ, |(χ (i + 5 + 2 : ℕ)).re| *
        Real.exp (-Real.pi * t * ((↑(i + 5) + 2 : ℝ) ^ 2) / (N : ℝ)) =
        ∑' k : ℕ, |(χ (k + 5 + 2 : ℕ)).re| *
          Real.exp (-Real.pi * t * ((k + 5 + 2 : ℝ) ^ 2) / (N : ℝ)) := by
      refine tsum_congr fun k ↦ ?_; push_cast; ring_nf
    rw [htail_cast]
    linarith
  linarith

private lemma theta_pos_of_x_ge_pi_div_19 {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) {t : ℝ} (ht : 0 < t)
    (hx_ge : (3.1415 : ℝ) / 19 ≤ Real.pi * t / (N : ℝ)) :
    0 < ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) := by
  set x := Real.pi * t / (N : ℝ)
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hx_ge
  have hlb := theta_lower_via_tail hsq ht
  dsimp only at hlb
  have hc2 : |(χ (2 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have hc3 : |(χ (3 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have hc4 : |(χ (4 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have hc5 : |(χ (5 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have hc6 : |(χ (6 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have he3 : Real.exp (-3 * x) ≤ 610 / 1000 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 3 * (3.1415 / 19)))).trans (by norm_num)
  have he8 : Real.exp (-8 * x) ≤ 268 / 1000 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 8 * (3.1415 / 19)))).trans (by norm_num)
  have he15 : Real.exp (-15 * x) ≤ 85 / 1000 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 15 * (3.1415 / 19)))).trans (by norm_num)
  have he24 : Real.exp (-24 * x) ≤ 20 / 1000 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 24 * (3.1415 / 19)))).trans (by norm_num)
  have he35 : Real.exp (-35 * x) ≤ 4 / 1000 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 35 * (3.1415 / 19)))).trans (by norm_num)
  have he48 : Real.exp (-48 * x) ≤ 1 / 1000 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 48 * (3.1415 / 19)))).trans (by norm_num)
  have he14 : Real.exp (-14 * x) ≤ 11 / 100 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 14 * (3.1415 / 19)))).trans (by norm_num)
  have h14_sub : (8 / 10 : ℝ) ≤ 1 - Real.exp (-14 * x) := by linarith
  have htail_le : Real.exp (-48 * x) / (1 - Real.exp (-14 * x)) ≤ (2 / 1000 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsum_lt : |(χ (2 : ℕ)).re| * Real.exp (-3 * x) +
      |(χ (3 : ℕ)).re| * Real.exp (-8 * x) +
      |(χ (4 : ℕ)).re| * Real.exp (-15 * x) +
      |(χ (5 : ℕ)).re| * Real.exp (-24 * x) +
      |(χ (6 : ℕ)).re| * Real.exp (-35 * x) +
      Real.exp (-48 * x) / (1 - Real.exp (-14 * x)) < 1 := by
    have h2' : |(χ (2 : ℕ)).re| * Real.exp (-3 * x) ≤ 610 / 1000 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc2).trans he3
    have h3' : |(χ (3 : ℕ)).re| * Real.exp (-8 * x) ≤ 268 / 1000 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc3).trans he8
    have h4' : |(χ (4 : ℕ)).re| * Real.exp (-15 * x) ≤ 85 / 1000 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc4).trans he15
    have h5' : |(χ (5 : ℕ)).re| * Real.exp (-24 * x) ≤ 20 / 1000 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc5).trans he24
    have h6' : |(χ (6 : ℕ)).re| * Real.exp (-35 * x) ≤ 4 / 1000 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc6).trans he35
    linarith only [h2', h3', h4', h5', h6', htail_le]
  have hpos_prod : 0 < Real.exp (-x) * (1 -
      (|(χ (2 : ℕ)).re| * Real.exp (-3 * x) +
       |(χ (3 : ℕ)).re| * Real.exp (-8 * x) +
       |(χ (4 : ℕ)).re| * Real.exp (-15 * x) +
       |(χ (5 : ℕ)).re| * Real.exp (-24 * x) +
       |(χ (6 : ℕ)).re| * Real.exp (-35 * x) +
       Real.exp (-48 * x) / (1 - Real.exp (-14 * x)))) :=
    mul_pos (Real.exp_pos _) (by linarith)
  linarith

private lemma chi_eq_zero_of_dvd {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {d : ℕ} (hd1 : 1 < d) (hd : d ∣ N) : χ (d : ℕ) = 0 := by
  apply MulChar.map_nonunit
  intro hu
  have hcop : Nat.Coprime d N := (ZMod.isUnit_iff_coprime d N).mp hu
  have hgcd : Nat.gcd d N = d := Nat.gcd_eq_left hd
  omega

private lemma theta_pos_of_two_dvd_le_28 {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) (h2 : 2 ∣ N) (hN28 : N ≤ 28) {t : ℝ} (ht : 1 ≤ t) :
    0 < ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) := by
  have ht0 : 0 < t := by linarith
  set x := Real.pi * t / (N : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNle : (N : ℝ) ≤ 28 := by exact_mod_cast hN28
  have hx_ge : (3.1415 : ℝ) / 28 ≤ x := by
    dsimp [x]
    have hpi : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
    have hnum : (3.1415 : ℝ) ≤ Real.pi * t := by nlinarith
    exact (div_le_div_of_nonneg_left (by norm_num) hNpos hNle).trans
      (div_le_div_of_nonneg_right hnum hNpos.le)
  have hlb := theta_lower_via_tail hsq ht0
  dsimp only at hlb
  have hχ2 : χ (2 : ℕ) = 0 := chi_eq_zero_of_dvd χ (by norm_num) h2
  have hc2 : |(χ (2 : ℕ)).re| = 0 := by rw [hχ2]; simp
  have hc3 : |(χ (3 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have hc4 : |(χ (4 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have hc5 : |(χ (5 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have hc6 : |(χ (6 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have he8 : Real.exp (-8 * x) ≤ 41 / 100 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 8 * (3.1415 / 28)))).trans (by norm_num)
  have he15 : Real.exp (-15 * x) ≤ 19 / 100 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 15 * (3.1415 / 28)))).trans (by norm_num)
  have he24 : Real.exp (-24 * x) ≤ 7 / 100 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 24 * (3.1415 / 28)))).trans (by norm_num)
  have he35 : Real.exp (-35 * x) ≤ 25 / 1000 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 35 * (3.1415 / 28)))).trans (by norm_num)
  have he48 : Real.exp (-48 * x) ≤ 1 / 100 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 48 * (3.1415 / 28)))).trans (by norm_num)
  have he14 : Real.exp (-14 * x) ≤ 25 / 100 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 14 * (3.1415 / 28)))).trans (by norm_num)
  have h14_sub : (7 / 10 : ℝ) ≤ 1 - Real.exp (-14 * x) := by linarith
  have htail_le : Real.exp (-48 * x) / (1 - Real.exp (-14 * x)) ≤ (2 / 100 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsum_lt : |(χ (2 : ℕ)).re| * Real.exp (-3 * x) +
      |(χ (3 : ℕ)).re| * Real.exp (-8 * x) +
      |(χ (4 : ℕ)).re| * Real.exp (-15 * x) +
      |(χ (5 : ℕ)).re| * Real.exp (-24 * x) +
      |(χ (6 : ℕ)).re| * Real.exp (-35 * x) +
      Real.exp (-48 * x) / (1 - Real.exp (-14 * x)) < 1 := by
    have h3' : |(χ (3 : ℕ)).re| * Real.exp (-8 * x) ≤ 41 / 100 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc3).trans he8
    have h4' : |(χ (4 : ℕ)).re| * Real.exp (-15 * x) ≤ 19 / 100 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc4).trans he15
    have h5' : |(χ (5 : ℕ)).re| * Real.exp (-24 * x) ≤ 7 / 100 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc5).trans he24
    have h6' : |(χ (6 : ℕ)).re| * Real.exp (-35 * x) ≤ 25 / 1000 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc6).trans he35
    rw [hc2, zero_mul]
    linarith only [h3', h4', h5', h6', htail_le]
  have hpos_prod : 0 < Real.exp (-x) * (1 -
      (|(χ (2 : ℕ)).re| * Real.exp (-3 * x) +
       |(χ (3 : ℕ)).re| * Real.exp (-8 * x) +
       |(χ (4 : ℕ)).re| * Real.exp (-15 * x) +
       |(χ (5 : ℕ)).re| * Real.exp (-24 * x) +
       |(χ (6 : ℕ)).re| * Real.exp (-35 * x) +
       Real.exp (-48 * x) / (1 - Real.exp (-14 * x)))) :=
    mul_pos (Real.exp_pos _) (by linarith)
  linarith

private lemma theta_pos_of_three_dvd_le_27 {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) (h3 : 3 ∣ N) (hN27 : N ≤ 27) {t : ℝ} (ht : 1 ≤ t) :
    0 < ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) := by
  have ht0 : 0 < t := by linarith
  set x := Real.pi * t / (N : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNle : (N : ℝ) ≤ 27 := by exact_mod_cast hN27
  have hx_ge : (3.1415 : ℝ) / 27 ≤ x := by
    dsimp [x]
    have hpi : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
    have hnum : (3.1415 : ℝ) ≤ Real.pi * t := by nlinarith
    exact (div_le_div_of_nonneg_left (by norm_num) hNpos hNle).trans
      (div_le_div_of_nonneg_right hnum hNpos.le)
  have hlb := theta_lower_via_tail hsq ht0
  dsimp only at hlb
  have hχ3 : χ (3 : ℕ) = 0 := chi_eq_zero_of_dvd χ (by norm_num) h3
  have hc3 : |(χ (3 : ℕ)).re| = 0 := by rw [hχ3]; simp
  have hc2 : |(χ (2 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have hc4 : |(χ (4 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have hc5 : |(χ (5 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have hc6 : |(χ (6 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
  have he3 : Real.exp (-3 * x) ≤ 706 / 1000 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 3 * (3.1415 / 27)))).trans (by norm_num)
  have he15 : Real.exp (-15 * x) ≤ 176 / 1000 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 15 * (3.1415 / 27)))).trans (by norm_num)
  have he24 : Real.exp (-24 * x) ≤ 63 / 1000 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 24 * (3.1415 / 27)))).trans (by norm_num)
  have he35 : Real.exp (-35 * x) ≤ 22 / 1000 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 35 * (3.1415 / 27)))).trans (by norm_num)
  have he48 : Real.exp (-48 * x) ≤ 1 / 100 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 48 * (3.1415 / 27)))).trans (by norm_num)
  have he14 : Real.exp (-14 * x) ≤ 25 / 100 :=
    ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_inv_poly8 (by norm_num : (0 : ℝ) ≤ 14 * (3.1415 / 27)))).trans (by norm_num)
  have h14_sub : (7 / 10 : ℝ) ≤ 1 - Real.exp (-14 * x) := by linarith
  have htail_le : Real.exp (-48 * x) / (1 - Real.exp (-14 * x)) ≤ (2 / 100 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsum_lt : |(χ (2 : ℕ)).re| * Real.exp (-3 * x) +
      |(χ (3 : ℕ)).re| * Real.exp (-8 * x) +
      |(χ (4 : ℕ)).re| * Real.exp (-15 * x) +
      |(χ (5 : ℕ)).re| * Real.exp (-24 * x) +
      |(χ (6 : ℕ)).re| * Real.exp (-35 * x) +
      Real.exp (-48 * x) / (1 - Real.exp (-14 * x)) < 1 := by
    have h2' : |(χ (2 : ℕ)).re| * Real.exp (-3 * x) ≤ 706 / 1000 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc2).trans he3
    have h4' : |(χ (4 : ℕ)).re| * Real.exp (-15 * x) ≤ 176 / 1000 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc4).trans he15
    have h5' : |(χ (5 : ℕ)).re| * Real.exp (-24 * x) ≤ 63 / 1000 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc5).trans he24
    have h6' : |(χ (6 : ℕ)).re| * Real.exp (-35 * x) ≤ 22 / 1000 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hc6).trans he35
    rw [hc3, zero_mul]
    linarith only [h2', h4', h5', h6', htail_le]
  have hpos_prod : 0 < Real.exp (-x) * (1 -
      (|(χ (2 : ℕ)).re| * Real.exp (-3 * x) +
       |(χ (3 : ℕ)).re| * Real.exp (-8 * x) +
       |(χ (4 : ℕ)).re| * Real.exp (-15 * x) +
       |(χ (5 : ℕ)).re| * Real.exp (-24 * x) +
       |(χ (6 : ℕ)).re| * Real.exp (-35 * x) +
       Real.exp (-48 * x) / (1 - Real.exp (-14 * x)))) :=
    mul_pos (Real.exp_pos _) (by linarith)
  linarith

/-! ### Elimination of `N = 23` and `N = 25` -/

private lemma zmod23_units_pow11 :
    ∀ u : (ZMod 23)ˣ, u ^ 11 = 1 ∨ u ^ 11 = -1 := by decide

private lemma no_nontrivial_even_quad_23 (χ : DirichletCharacter ℂ 23)
    (hne : χ ≠ 1) (hsq : χ * χ = 1) (hev : χ.Even) : False := by
  apply hne
  ext u
  rw [MulChar.one_apply (Units.isUnit u)]
  have h2 : χ (u : ZMod 23) ^ 2 = 1 := by
    have h := congrArg (fun φ : DirichletCharacter ℂ 23 ↦ φ (u : ZMod 23)) hsq
    rw [MulChar.mul_apply, MulChar.one_apply (Units.isUnit u), ← sq] at h
    exact h
  have h11 : χ (u : ZMod 23) ^ 11 = 1 := by
    have hpow : χ ((u ^ 11 : (ZMod 23)ˣ) : ZMod 23) = χ (u : ZMod 23) ^ 11 := by
      rw [Units.val_pow_eq_pow_val, map_pow]
    rw [← hpow]
    rcases zmod23_units_pow11 u with h1 | hm1
    · rw [h1, Units.val_one, map_one]
    · rw [hm1, Units.val_neg, Units.val_one]
      exact hev
  have hdecomp : χ (u : ZMod 23) ^ 11 = (χ (u : ZMod 23) ^ 2) ^ 5 * χ (u : ZMod 23) := by ring
  rw [hdecomp, h2, one_pow, one_mul] at h11
  exact h11

private lemma zmod25_ker_pow5 :
    ∀ u : (ZMod 25)ˣ,
      Units.map (ZMod.castHom (by norm_num : 5 ∣ 25) (ZMod 5)).toMonoidHom u = 1 →
      u ^ 5 = 1 := by decide

private lemma no_primitive_quad_25 (χ : DirichletCharacter ℂ 25)
    (hprim : χ.IsPrimitive) (hsq : χ * χ = 1) : False := by
  have hdvd : (5 : ℕ) ∣ 25 := by norm_num
  have hfac : χ.FactorsThrough 5 := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd]
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    have hu5 : u ^ 5 = 1 := zmod25_ker_pow5 u hu
    have h2 : χ (u : ZMod 25) ^ 2 = 1 := by
      have h := congrArg (fun φ : DirichletCharacter ℂ 25 ↦ φ (u : ZMod 25)) hsq
      rw [MulChar.mul_apply, MulChar.one_apply (Units.isUnit u), ← sq] at h
      exact h
    have h5 : χ (u : ZMod 25) ^ 5 = 1 := by
      have hpow : χ ((u ^ 5 : (ZMod 25)ˣ) : ZMod 25) = χ (u : ZMod 25) ^ 5 := by
        rw [Units.val_pow_eq_pow_val, map_pow]
      rw [← hpow, hu5, Units.val_one, map_one]
    have hdecomp : χ (u : ZMod 25) ^ 5 = (χ (u : ZMod 25) ^ 2) ^ 2 * χ (u : ZMod 25) := by ring
    rw [hdecomp, h2, one_pow, one_mul] at h5
    exact Units.ext (by simpa [MulChar.toUnitHom_eq] using h5)
  have hdvd_cond : χ.conductor ∣ 5 :=
    χ.conductor_dvd_of_mem_conductorSet (show (5 : ℕ) ∈ χ.conductorSet from hfac)
  have hle : χ.conductor ≤ 5 := Nat.le_of_dvd (by norm_num) hdvd_cond
  rw [DirichletCharacter.isPrimitive_def] at hprim
  omega

/-! ### Gaussian upper bound on `|θ_χ(t)|` and negative-part bound on `[1, e²]` -/

private lemma tsum_exp_sq_le_gaussian {a : ℝ} (ha : 0 < a) :
    ∑' m : ℕ, Real.exp (-a * ((m + 1 : ℝ) ^ 2)) ≤ √(Real.pi / a) / 2 := by
  have hint_all : IntegrableOn (fun s : ℝ ↦ Real.exp (-a * s ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hsumm : Summable (fun m : ℕ ↦ Real.exp (-a * ((m + 1 : ℝ) ^ 2))) := by
    have hr : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [sq_nonneg (m : ℝ)]
  rw [← integral_gaussian_Ioi a]
  refine hsumm.tsum_le_of_sum_range_le fun K ↦ ?_
  have hstep : ∀ m : ℕ, Real.exp (-a * ((m + 1 : ℝ) ^ 2)) ≤
      ∫ s in (m : ℝ)..((m + 1 : ℝ)), Real.exp (-a * s ^ 2) := by
    intro m
    have hle1 : (m : ℝ) ≤ (m + 1 : ℝ) := by linarith
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (-a * s ^ 2)) (uIcc (m : ℝ) (m + 1 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn
    have hbound : ∀ s ∈ Icc (m : ℝ) (m + 1 : ℝ),
        Real.exp (-a * ((m + 1 : ℝ) ^ 2)) ≤ Real.exp (-a * s ^ 2) := by
      intro s hs
      refine Real.exp_le_exp.mpr ?_
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hsq : s ^ 2 ≤ ((m + 1 : ℝ) ^ 2) := by nlinarith [hs.1, hs.2, hm0]
      exact mul_le_mul_of_nonpos_left hsq (by linarith)
    have hconst := intervalIntegral.integral_mono_on hle1 intervalIntegrable_const
      (hcont.intervalIntegrable (μ := volume)) hbound
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, one_mul] at hconst
    exact hconst
  calc ∑ m ∈ Finset.range K, Real.exp (-a * ((m + 1 : ℝ) ^ 2))
      ≤ ∑ m ∈ Finset.range K, ∫ s in (m : ℝ)..((m + 1 : ℝ)), Real.exp (-a * s ^ 2) :=
        Finset.sum_le_sum fun m _ ↦ hstep m
    _ = ∫ s in (0 : ℝ)..(K : ℝ), Real.exp (-a * s ^ 2) := by
        have hcont_all : Continuous (fun s : ℝ ↦ Real.exp (-a * s ^ 2)) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
        induction K with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, Nat.cast_succ]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hcont_all.intervalIntegrable _ _) (hcont_all.intervalIntegrable _ _)
    _ = ∫ s in Ioc (0 : ℝ) (K : ℝ), Real.exp (-a * s ^ 2) :=
        intervalIntegral.integral_of_le (Nat.cast_nonneg K)
    _ ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-a * s ^ 2) :=
        setIntegral_mono_set hint_all (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          (Eventually.of_forall fun _ hx ↦ hx.1)

private lemma abs_theta_le_half_sqrt_div {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) {t : ℝ} (ht : 0 < t) :
    |∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))| ≤
      (√(N : ℝ) / 2) * t ^ (-(1 / 2 : ℝ)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set a := Real.pi * t / (N : ℝ)
  have ha : 0 < a := div_pos (mul_pos Real.pi_pos ht) hN
  have hsumm_exp : Summable (fun m : ℕ ↦ Real.exp (-a * ((m + 1 : ℝ) ^ 2))) := by
    have hr : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [sq_nonneg (m : ℝ)]
  have habs_le : |∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))| ≤
      ∑' m : ℕ, Real.exp (-a * ((m + 1 : ℝ) ^ 2)) := by
    have h1 := norm_tsum_le_tsum_norm (summable_theta_even χ ht).norm
    simp only [Real.norm_eq_abs] at h1
    refine h1.trans (Summable.tsum_le_tsum (fun m ↦ ?_) (summable_theta_even χ ht).abs hsumm_exp)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hre : |(χ (m + 1 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
    have hexp : Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) =
        Real.exp (-a * ((m + 1 : ℝ) ^ 2)) := by congr 1; dsimp [a]; ring
    rw [hexp]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hre
  refine habs_le.trans ((tsum_exp_sq_le_gaussian ha).trans_eq ?_)
  have hpi_div : Real.pi / a = (N : ℝ) / t := by
    dsimp [a]; field_simp [Real.pi_pos.ne', ht.ne', hN.ne']
  rw [hpi_div, Real.sqrt_div hN.le, Real.sqrt_eq_rpow t, Real.rpow_neg ht.le]
  ring

private lemma exp_neg_quarter_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u / 4) ≤ 1 - u / 4 + u ^ 2 / 32 := by
  have hderiv : ∀ x : ℝ, 0 ≤ x →
      0 ≤ deriv (fun t : ℝ ↦ 1 - t / 4 + t ^ 2 / 32 - Real.exp (-t / 4)) x := by
    intro x hx
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - t / 4 + t ^ 2 / 32 - Real.exp (-t / 4))
        (-1 / 4 + x / 16 + Real.exp (-x / 4) / 4) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t / 4 + t ^ 2 / 32) (-1 / 4 + x / 16) x := by
        have ha : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t / 4) (0 - 1 / 4) x :=
          (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const 4)
        have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 32) ((2 * x ^ (2 - 1)) / 32) x :=
          (hasDerivAt_pow 2 x).div_const 32
        exact (ha.add hb).congr_deriv (by norm_num; ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 4)) (Real.exp (-x / 4) * (-1 / 4)) x := by
        have hin : HasDerivAt (fun t : ℝ ↦ -t / 4) (-1 / 4) x :=
          ((hasDerivAt_id x).neg.div_const 4).congr_deriv (by norm_num)
        exact (Real.hasDerivAt_exp (-x / 4)).comp x hin
      exact (h1.sub h2).congr_deriv (by ring)
    rw [hd.deriv]
    have hexp : 1 - x / 4 ≤ Real.exp (-x / 4) := by linarith [Real.add_one_le_exp (-x / 4)]
    linarith
  have hmono : MonotoneOn (fun t : ℝ ↦ 1 - t / 4 + t ^ 2 / 32 - Real.exp (-t / 4)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop)
      (by
        intro x _
        exact (((differentiableAt_const _).sub ((differentiableAt_id).div_const _)).add
          (((differentiableAt_id).pow 2).div_const _)).sub
          (Real.differentiableAt_exp.comp x ((differentiableAt_id).neg.div_const _))
          |>.differentiableWithinAt)
      (fun x hx ↦ hderiv x (le_of_lt (by simpa using hx)))
  have h0 : (0 : ℝ) ≤ (1 - u / 4 + u ^ 2 / 32 - Real.exp (-u / 4)) := by
    have hle := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hu) hu
    have h0_eval : (1 - (0 : ℝ) / 4 + 0 ^ 2 / 32 - Real.exp (-(0 : ℝ) / 4)) = 0 := by norm_num
    linarith
  linarith

private lemma neg_integral_poly_bound :
    ∫ t in Ioc (1 : ℝ) (Real.exp 2),
      (1 - (Real.log t / 2) ^ 2) * (Real.log t / 2) ^ 2 * t ^ (-(5 / 4 : ℝ)) ≤ 83 / 420 := by
  have h1e : (1 : ℝ) ≤ Real.exp 2 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  rw [← intervalIntegral.integral_of_le h1e]
  -- Change variables t = exp u on [0, 2] using a globally continuous extension g
  let g : ℝ → ℝ := fun t ↦
    (1 - (Real.log (max t 1) / 2) ^ 2) * (Real.log (max t 1) / 2) ^ 2 * (max t 1) ^ (-(5 / 4 : ℝ))
  have hg_cont : Continuous g := by
    have hmax_pos : ∀ t : ℝ, max t 1 ≠ 0 := fun t ↦ by linarith [le_max_right t 1]
    have hmax_cont : Continuous (fun t : ℝ ↦ max t (1 : ℝ)) := continuous_id.max continuous_const
    have hlog : Continuous (fun t : ℝ ↦ Real.log (max t 1)) :=
      Continuous.log hmax_cont hmax_pos
    have hrpow : Continuous (fun t : ℝ ↦ (max t (1 : ℝ)) ^ (-(5 / 4 : ℝ))) :=
      Continuous.rpow hmax_cont continuous_const (fun t ↦ Or.inl (hmax_pos t))
    exact ((continuous_const.sub ((hlog.div_const 2).pow 2)).mul ((hlog.div_const 2).pow 2)).mul hrpow
  have hsub : ∫ u in (0 : ℝ)..2, g (Real.exp u) * Real.exp u =
      ∫ t in Real.exp 0..Real.exp 2, g t :=
    intervalIntegral.integral_comp_mul_deriv
      (fun u _ ↦ Real.hasDerivAt_exp u)
      (Real.continuous_exp.continuousOn)
      hg_cont
  rw [Real.exp_zero] at hsub
  have hg_eq_f : ∫ t in (1 : ℝ)..Real.exp 2,
      (1 - (Real.log t / 2) ^ 2) * (Real.log t / 2) ^ 2 * t ^ (-(5 / 4 : ℝ)) =
      ∫ t in (1 : ℝ)..Real.exp 2, g t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le h1e] at ht
    dsimp [g]
    rw [max_eq_left ht.1]
  rw [hg_eq_f, ← hsub]
  have heq_u : ∀ u ∈ Icc (0 : ℝ) 2,
      g (Real.exp u) * Real.exp u = (1 - (u / 2) ^ 2) * (u / 2) ^ 2 * Real.exp (-u / 4) := by
    intro u hu
    dsimp [g]
    have hexp1 : (1 : ℝ) ≤ Real.exp u := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hu.1
    rw [max_eq_left hexp1, Real.log_exp, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hle_u : ∀ u ∈ Icc (0 : ℝ) 2,
      g (Real.exp u) * Real.exp u ≤ (1 - (u / 2) ^ 2) * (u / 2) ^ 2 * (1 - u / 4 + u ^ 2 / 32) := by
    intro u hu
    rw [heq_u u hu]
    have hpoly_nn : 0 ≤ (1 - (u / 2) ^ 2) * (u / 2) ^ 2 := by
      have h1 : (u / 2) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      exact mul_nonneg (by linarith) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (exp_neg_quarter_le_quad hu.1) hpoly_nn
  have hint_lhs : IntervalIntegrable (fun u : ℝ ↦ g (Real.exp u) * Real.exp u) volume 0 2 :=
    ((hg_cont.comp Real.continuous_exp).mul Real.continuous_exp).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ ↦ (1 - (u / 2) ^ 2) * (u / 2) ^ 2 * (1 - u / 4 + u ^ 2 / 32)) volume 0 2 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  refine (intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs hle_u).trans_eq ?_
  -- Exact antiderivative of (u^2/4 - u^4/16)*(1 - u/4 + u^2/32)
  let F : ℝ → ℝ := fun u ↦
    u ^ 3 / 12 - u ^ 4 / 64 - 7 * u ^ 5 / 640 + u ^ 6 / 384 - u ^ 7 / 3584
  have hF : ∀ u ∈ uIcc (0 : ℝ) 2,
      HasDerivAt F ((1 - (u / 2) ^ 2) * (u / 2) ^ 2 * (1 - u / 4 + u ^ 2 / 32)) u := by
    intro u _
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 12) (3 * u ^ 2 / 12) u :=
      (hasDerivAt_pow 3 u).div_const 12
    have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 64) (4 * u ^ 3 / 64) u :=
      (hasDerivAt_pow 4 u).div_const 64
    have h5 : HasDerivAt (fun x : ℝ ↦ 7 * x ^ 5 / 640) (7 * (5 * u ^ 4) / 640) u :=
      ((hasDerivAt_pow 5 u).const_mul 7).div_const 640
    have h6 : HasDerivAt (fun x : ℝ ↦ x ^ 6 / 384) (6 * u ^ 5 / 384) u :=
      (hasDerivAt_pow 6 u).div_const 384
    have h7 : HasDerivAt (fun x : ℝ ↦ x ^ 7 / 3584) (7 * u ^ 6 / 3584) u :=
      (hasDerivAt_pow 7 u).div_const 3584
    exact ((((h3.sub h4).sub h5).add h6).sub h7).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_rhs]
  dsimp [F]
  norm_num

/-! ### Integrability of the moment integrands on `Ioi 1` -/

private lemma theta_exp_bound_Ioi_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) {t : ℝ} (ht : 1 ≤ t) :
    |∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))| ≤
      (1 / (1 - Real.exp (-(Real.pi / (N : ℝ))))) * Real.exp (-(Real.pi / (N : ℝ)) * t) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have ht0 : 0 < t := by linarith
  set c := Real.pi / (N : ℝ)
  have hc : 0 < c := div_pos Real.pi_pos hN
  have hct : c ≤ c * t := le_mul_of_one_le_right hc.le ht
  have hr_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun m : ℕ ↦ Real.exp (-c * t) * (Real.exp (-c)) ^ m) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
  have h1 := norm_tsum_le_tsum_norm (summable_theta_even χ ht0).norm
  simp only [Real.norm_eq_abs] at h1
  have h2 : ∑' m : ℕ, |(χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))| ≤
      ∑' m : ℕ, Real.exp (-c * t) * (Real.exp (-c)) ^ m := by
    refine Summable.tsum_le_tsum (fun m ↦ ?_) (summable_theta_even χ ht0).abs hgeom
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hre : |(χ (m + 1 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
    refine (mul_le_of_le_one_left (Real.exp_pos _).le hre).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hsq_ge : (1 : ℝ) + m ≤ (m + 1 : ℝ) ^ 2 := by nlinarith
    have hmul : c * t * (1 + m) ≤ c * t * ((m + 1 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq_ge (mul_pos hc ht0).le
    have hmc : (m : ℝ) * c ≤ (m : ℝ) * (c * t) := mul_le_mul_of_nonneg_left hct hm
    have heq : -Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ) = -(c * t * ((m + 1 : ℝ) ^ 2)) := by
      dsimp [c]; ring
    rw [heq]
    nlinarith
  refine h1.trans (h2.trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt]
  ring

private lemma integrableOn_moment_even {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hne : χ ≠ 1) (hsq : χ * χ = 1) (hev : χ.Even) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦
      (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
      (Real.log t / 2) ^ (2 * k) * t ^ (-(3 / 4 : ℝ))) (Ioi 1) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set c := Real.pi / (N : ℝ)
  have hc : 0 < c := div_pos Real.pi_pos hN
  have hcont : ContinuousOn (fun t : ℝ ↦
      (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
      (Real.log t / 2) ^ (2 * k) * t ^ (-(3 / 4 : ℝ))) (Ioi 1) := by
    have hθ := (continuousOn_theta_even hne hev).mono (fun t (ht : 1 < t) ↦ zero_lt_one.trans ht)
    have hlog : ContinuousOn (fun t : ℝ ↦ (Real.log t / 2) ^ (2 * k)) (Ioi 1) := by
      intro t ht
      exact ((Real.continuousAt_log (zero_lt_one.trans ht).ne').div_const 2 |>.pow (2 * k)).continuousWithinAt
    have hrpow : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 4 : ℝ))) (Ioi 1) := by
      intro t ht
      exact (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt
    exact (hθ.mul hlog).mul hrpow
  -- Bound by C * exp(-(c/2) * t) on Ioi 1
  set M := (1 / (1 - Real.exp (-c))) * (((2 * k).factorial : ℝ) * (c / 2)⁻¹ ^ (2 * k))
  have hint_dom : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-(c / 2) * t)) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(c / 2) < 0) 1).const_mul M
  refine hint_dom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 1 < t) ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hθ_le := theta_exp_bound_Ioi_one hsq ht.le
  have hlog_nn : 0 ≤ Real.log t / 2 := div_nonneg (Real.log_nonneg ht.le) zero_le_two
  have hlog_le_t : Real.log t / 2 ≤ t := by
    have h1 := Real.log_le_sub_one_of_pos (zero_lt_one.trans ht)
    linarith
  have hpow_le : (Real.log t / 2) ^ (2 * k) * Real.exp (-(c / 2) * t) ≤
      ((2 * k).factorial : ℝ) * (c / 2)⁻¹ ^ (2 * k) := by
    have hct0 : 0 ≤ (c / 2) * t := by positivity
    have hfac := Real.pow_div_factorial_le_exp ((c / 2) * t) hct0 (2 * k)
    have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hc2_pos : 0 < c / 2 := by positivity
    have h1 : ((c / 2) * t) ^ (2 * k) ≤ ((2 * k).factorial : ℝ) * Real.exp ((c / 2) * t) := by
      have h' := (div_le_iff₀ hfac_pos).mp hfac
      linarith
    have h2 : t ^ (2 * k) ≤ ((2 * k).factorial : ℝ) * (c / 2)⁻¹ ^ (2 * k) * Real.exp ((c / 2) * t) := by
      have hmul : (c / 2) ^ (2 * k) * t ^ (2 * k) ≤ ((2 * k).factorial : ℝ) * Real.exp ((c / 2) * t) := by
        rwa [← mul_pow]
      have hinv := mul_le_mul_of_nonneg_left hmul (pow_nonneg (inv_nonneg.mpr hc2_pos.le) (2 * k))
      have hcancel : (c / 2)⁻¹ ^ (2 * k) * ((c / 2) ^ (2 * k) * t ^ (2 * k)) = t ^ (2 * k) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc2_pos.ne', one_pow, one_mul]
      rw [hcancel] at hinv
      linarith
    have h3 : (Real.log t / 2) ^ (2 * k) ≤ t ^ (2 * k) :=
      pow_le_pow_left₀ hlog_nn hlog_le_t (2 * k)
    have h4 := mul_le_mul_of_nonneg_right (h3.trans h2) (Real.exp_pos (-(c / 2) * t)).le
    have hexp_cancel : Real.exp ((c / 2) * t) * Real.exp (-(c / 2) * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    calc (Real.log t / 2) ^ (2 * k) * Real.exp (-(c / 2) * t)
        ≤ (((2 * k).factorial : ℝ) * (c / 2)⁻¹ ^ (2 * k) * Real.exp ((c / 2) * t)) *
            Real.exp (-(c / 2) * t) := h4
      _ = ((2 * k).factorial : ℝ) * (c / 2)⁻¹ ^ (2 * k) := by rw [mul_assoc, hexp_cancel, mul_one]
  have hrpow_le : |t ^ (-(3 / 4 : ℝ))| ≤ 1 := by
    rw [abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num)
  have habs_log : |(Real.log t / 2) ^ (2 * k)| = (Real.log t / 2) ^ (2 * k) :=
    abs_of_nonneg (pow_nonneg hlog_nn _)
  rw [habs_log]
  have h1 : |∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))| *
      (Real.log t / 2) ^ (2 * k) * |t ^ (-(3 / 4 : ℝ))| ≤
      ((1 / (1 - Real.exp (-c))) * Real.exp (-c * t)) * (Real.log t / 2) ^ (2 * k) * 1 := by
    have hnn1 : 0 ≤ (1 / (1 - Real.exp (-c))) * Real.exp (-c * t) := by
      have : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (Real.exp_pos _).le
    have hnn2 : 0 ≤ (Real.log t / 2) ^ (2 * k) := pow_nonneg hlog_nn _
    refine mul_le_mul (mul_le_mul hθ_le le_rfl hnn2 hnn1) hrpow_le (abs_nonneg _) (mul_nonneg hnn1 hnn2)
  refine h1.trans ?_
  have hexp_split : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_one, hexp_split]
  have hc1_nn : 0 ≤ 1 / (1 - Real.exp (-c)) := by
    have : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact div_nonneg zero_le_one (by linarith)
  have hrearr : (1 / (1 - Real.exp (-c))) * (Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t)) *
      (Real.log t / 2) ^ (2 * k) =
      (1 / (1 - Real.exp (-c))) * ((Real.log t / 2) ^ (2 * k) * Real.exp (-(c / 2) * t)) *
      Real.exp (-(c / 2) * t) := by ring
  rw [hrearr]
  dsimp [M]
  have hstep := mul_le_mul_of_nonneg_left hpow_le hc1_nn
  exact mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le

/-! ### Positive-part lower bound on `[N/π, 5 N/π]` for `29 ≤ N ≤ 97` -/

private lemma theta_ge_949_exp {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) {v : ℝ} (hv : 1 ≤ v) :
    (949 / 1000 : ℝ) * Real.exp (-v) ≤
      ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * ((N : ℝ) / Real.pi * v) * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hv0 : 0 < v := by linarith
  set t := (N : ℝ) / Real.pi * v
  have ht0 : 0 < t := mul_pos (div_pos hN Real.pi_pos) hv0
  have hx : Real.pi * t / (N : ℝ) = v := by
    dsimp [t]; field_simp [Real.pi_pos.ne', hN.ne']
  have hsumm := summable_theta_even χ ht0
  have h0 : (χ (1 : ℕ)).re = 1 := by simp
  have hsplit : ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ)) =
      Real.exp (-v) + ∑' m : ℕ, (χ (m + 2 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ)) := by
    rw [hsumm.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one, h0]
    congr 1
    · rw [← hx]; ring_nf
    · refine tsum_congr fun m ↦ ?_; push_cast; ring_nf
  rw [hsplit]
  have hsumm_shift : Summable (fun m : ℕ ↦ (χ (m + 2 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ))) := by
    have h1 := (summable_nat_add_iff 1).mpr hsumm
    refine h1.congr fun m ↦ ?_; push_cast; ring_nf
  have hsumm_abs : Summable (fun m : ℕ ↦ |(χ (m + 2 : ℕ)).re| *
      Real.exp (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ))) :=
    hsumm_shift.abs.congr fun m ↦ by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hneg_le : -(∑' m : ℕ, |(χ (m + 2 : ℕ)).re| *
      Real.exp (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ))) ≤
      ∑' m : ℕ, (χ (m + 2 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ)) := by
    rw [← tsum_neg]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) hsumm_abs.neg hsumm_shift
    nlinarith [neg_abs_le (χ (m + 2 : ℕ)).re,
      Real.exp_pos (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ))]
  -- Pull off m = 0 (n = 2) and bound tail (n >= 3) via exp_sq_tail_ge3
  have h1split := hsumm_abs.tsum_eq_zero_add
  have htail_le : ∑' k : ℕ, |(χ (k + 1 + 2 : ℕ)).re| *
      Real.exp (-Real.pi * t * ((↑(k + 1) + 2 : ℝ) ^ 2) / (N : ℝ)) ≤
      Real.exp (-v) * (Real.exp (-8 * v) / (1 - Real.exp (-7 * v))) := by
    have hr_lt : Real.exp (-7 * v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : Summable (fun k : ℕ ↦ Real.exp (-v) * (Real.exp (-8 * v) * (Real.exp (-7 * v)) ^ k)) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _).mul_left _
    have hsumm_k : Summable (fun k : ℕ ↦ Real.exp (-v) * Real.exp (-v * ((k + 3 : ℝ) ^ 2 - 1))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · norm_num
        · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk0)
          nlinarith
      nlinarith
    have hle1 : ∑' k : ℕ, |(χ (k + 1 + 2 : ℕ)).re| *
        Real.exp (-Real.pi * t * ((↑(k + 1) + 2 : ℝ) ^ 2) / (N : ℝ)) ≤
        ∑' k : ℕ, Real.exp (-v) * Real.exp (-v * ((k + 3 : ℝ) ^ 2 - 1)) := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff 1).mpr hsumm_abs) hsumm_k
      have hre : |(χ (k + 1 + 2 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
      have hexp : Real.exp (-Real.pi * t * ((↑(k + 1) + 2 : ℝ) ^ 2) / (N : ℝ)) =
          Real.exp (-v) * Real.exp (-v * ((k + 3 : ℝ) ^ 2 - 1)) := by
        rw [← Real.exp_add]; congr 1
        have hpt : Real.pi * t / (N : ℝ) = v := hx
        have hcast : (↑(k + 1) + 2 : ℝ) = (k : ℝ) + 3 := by push_cast; ring
        rw [hcast]
        calc -Real.pi * t * ((k : ℝ) + 3) ^ 2 / (N : ℝ)
            = -(Real.pi * t / (N : ℝ)) * ((k : ℝ) + 3) ^ 2 := by ring
          _ = -v * ((k : ℝ) + 3) ^ 2 := by rw [hpt]
          _ = -v + -v * (((k : ℝ) + 3) ^ 2 - 1) := by ring
      rw [hexp]
      exact mul_le_of_le_one_left (by positivity) hre
    refine hle1.trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (exp_sq_tail_ge3 hv0) (Real.exp_pos _).le
  have hm0_le : |(χ (0 + 2 : ℕ)).re| *
      Real.exp (-Real.pi * t * ((↑(0 : ℕ) + 2 : ℝ) ^ 2) / (N : ℝ)) ≤
      Real.exp (-v) * Real.exp (-3 * v) := by
    have hre : |(χ (0 + 2 : ℕ)).re| ≤ 1 := abs_chi_re_le_one hsq _
    have hexp : Real.exp (-Real.pi * t * ((↑(0 : ℕ) + 2 : ℝ) ^ 2) / (N : ℝ)) =
        Real.exp (-v) * Real.exp (-3 * v) := by
      rw [← Real.exp_add]; congr 1
      calc -Real.pi * t * ((↑(0 : ℕ) + 2 : ℝ) ^ 2) / (N : ℝ)
          = -(Real.pi * t / (N : ℝ)) * 4 := by norm_num; ring
        _ = -v * 4 := by rw [hx]
        _ = -v + -3 * v := by ring
    rw [hexp]
    exact mul_le_of_le_one_left (by positivity) hre
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he3 : Real.exp (-3 * v) ≤ (2.7182818283 : ℝ)⁻¹ ^ 3 := by
    have h1 : Real.exp (-3 * v) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    refine h1.trans ?_
    have h3 : Real.exp (-3 : ℝ) = (Real.exp 1)⁻¹ ^ 3 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [h3]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le)
      (inv_anti₀ (by norm_num) he_gt.le) 3
  have he8 : Real.exp (-8 * v) ≤ (2.7182818283 : ℝ)⁻¹ ^ 8 := by
    have h1 : Real.exp (-8 * v) ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by linarith)
    refine h1.trans ?_
    have h8 : Real.exp (-8 : ℝ) = (Real.exp 1)⁻¹ ^ 8 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [h8]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le)
      (inv_anti₀ (by norm_num) he_gt.le) 8
  have he7 : Real.exp (-7 * v) ≤ (2.7182818283 : ℝ)⁻¹ ^ 7 := by
    have h1 : Real.exp (-7 * v) ≤ Real.exp (-7) := Real.exp_le_exp.mpr (by linarith)
    refine h1.trans ?_
    have h7 : Real.exp (-7 : ℝ) = (Real.exp 1)⁻¹ ^ 7 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [h7]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le)
      (inv_anti₀ (by norm_num) he_gt.le) 7
  have hfrac : Real.exp (-3 * v) + Real.exp (-8 * v) / (1 - Real.exp (-7 * v)) ≤ 51 / 1000 := by
    have he3' : Real.exp (-3 * v) ≤ 0.05 := he3.trans (by norm_num)
    have he8' : Real.exp (-8 * v) ≤ 0.0004 := he8.trans (by norm_num)
    have he7' : Real.exp (-7 * v) ≤ 0.01 := he7.trans (by norm_num)
    have hden : (0.99 : ℝ) ≤ 1 - Real.exp (-7 * v) := by linarith
    have hdiv : Real.exp (-8 * v) / (1 - Real.exp (-7 * v)) ≤ 0.0005 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have habs_total : ∑' m : ℕ, |(χ (m + 2 : ℕ)).re| *
      Real.exp (-Real.pi * t * ((m + 2 : ℝ) ^ 2) / (N : ℝ)) ≤
      (51 / 1000 : ℝ) * Real.exp (-v) := by
    rw [h1split]
    calc |(χ (0 + 2 : ℕ)).re| * Real.exp (-Real.pi * t * ((↑(0 : ℕ) + 2 : ℝ) ^ 2) / (N : ℝ)) +
          ∑' k : ℕ, |(χ (k + 1 + 2 : ℕ)).re| *
            Real.exp (-Real.pi * t * ((↑(k + 1) + 2 : ℝ) ^ 2) / (N : ℝ))
        ≤ Real.exp (-v) * Real.exp (-3 * v) +
            Real.exp (-v) * (Real.exp (-8 * v) / (1 - Real.exp (-7 * v))) := add_le_add hm0_le htail_le
      _ = Real.exp (-v) * (Real.exp (-3 * v) + Real.exp (-8 * v) / (1 - Real.exp (-7 * v))) := by ring
      _ ≤ Real.exp (-v) * (51 / 1000) := mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
      _ = (51 / 1000 : ℝ) * Real.exp (-v) := by ring
  linarith

private lemma P_poly_mono {y₁ y₂ : ℝ} (hy₁ : 1 ≤ y₁) (hy : y₁ ≤ y₂) :
    (y₁ ^ 2 - 1) * y₁ ^ 2 ≤ (y₂ ^ 2 - 1) * y₂ ^ 2 := by
  have h1 : 0 ≤ y₁ ^ 2 - 1 := by nlinarith
  have h2 : y₁ ^ 2 ≤ y₂ ^ 2 := by nlinarith
  nlinarith

private lemma g_mono_on_Icc {L : ℝ} (hL1 : 2 ≤ L) (hL2 : L ≤ 3.5) :
    MonotoneOn (fun v : ℝ ↦
      v ^ (-(3 / 4 : ℝ)) * (((L + Real.log v) / 2) ^ 2 - 1) * ((L + Real.log v) / 2) ^ 2)
      (Icc 1 5) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 1 5) ?_ ?_ ?_
  · intro v hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    have hlog : ContinuousAt Real.log v := Real.continuousAt_log hv0
    have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ (-(3 / 4 : ℝ))) v :=
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hv0)
    have hy : ContinuousAt (fun x : ℝ ↦ (L + Real.log x) / 2) v :=
      (continuousAt_const.add hlog).div_const 2
    exact ((hrpow.mul ((hy.pow 2).sub continuousAt_const)).mul (hy.pow 2)).continuousWithinAt
  · intro v hv
    rw [interior_Icc] at hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    have hlog : DifferentiableAt ℝ Real.log v := Real.differentiableAt_log hv0
    have hrpow : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ (-(3 / 4 : ℝ))) v :=
      DifferentiableAt.rpow differentiableAt_id (differentiableAt_const _) hv0
    have hy : DifferentiableAt ℝ (fun x : ℝ ↦ (L + Real.log x) / 2) v :=
      ((differentiableAt_const L).add hlog).div_const 2
    exact ((hrpow.mul ((hy.pow 2).sub (differentiableAt_const 1))).mul (hy.pow 2)).differentiableWithinAt
  · intro v hv
    rw [interior_Icc] at hv
    have hv_pos : 0 < v := by linarith [hv.1]
    have hv0 : v ≠ 0 := hv_pos.ne'
    set y := (L + Real.log v) / 2
    have hlog_ge : 0 ≤ Real.log v := Real.log_nonneg hv.1.le
    have hlog_le : Real.log v ≤ 1.65 := by
      have he : (5 : ℝ) ≤ Real.exp 1.65 := by
        have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have hpow : (5 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 33 := by
          have : (5 : ℝ) ^ 20 ≤ (2.7182818283 : ℝ) ^ 33 := by norm_num
          exact this.trans (pow_le_pow_left₀ (by norm_num) h1.le 33)
        have h33 : (Real.exp 1) ^ 33 = (Real.exp 1.65) ^ 20 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
        rw [h33] at hpow
        exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le hpow
      calc Real.log v ≤ Real.log 5 := Real.log_le_log hv_pos hv.2.le
        _ ≤ Real.log (Real.exp 1.65) := Real.log_le_log (by norm_num) he
        _ = 1.65 := Real.log_exp 1.65
    have hy_ge : 1 ≤ y := by dsimp [y]; linarith
    have hy_le : y ≤ 2.6 := by dsimp [y]; linarith
    have hd_rpow : HasDerivAt (fun x : ℝ ↦ x ^ (-(3 / 4 : ℝ)))
        (-(3 / 4 : ℝ) * v ^ (-(3 / 4 : ℝ) - 1)) v := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inl hv0) (p := -(3 / 4 : ℝ)))
    have hd_y : HasDerivAt (fun x : ℝ ↦ (L + Real.log x) / 2) (v⁻¹ / 2) v := by
      exact ((hasDerivAt_const v L).add (Real.hasDerivAt_log hv0)).div_const 2
        |>.congr_deriv (by ring)
    have hd_P : HasDerivAt (fun x : ℝ ↦ (((L + Real.log x) / 2) ^ 2 - 1) * ((L + Real.log x) / 2) ^ 2)
        ((4 * y ^ 3 - 2 * y) * (v⁻¹ / 2)) v := by
      have hd_y2 : HasDerivAt (fun x : ℝ ↦ ((L + Real.log x) / 2) ^ 2) (2 * y * (v⁻¹ / 2)) v := by
        have h := (hasDerivAt_pow 2 y).comp v hd_y
        exact h.congr_deriv (by norm_num)
      exact ((hd_y2.sub_const 1).mul hd_y2).congr_deriv (by ring)
    have hd_all : HasDerivAt (fun x : ℝ ↦
        x ^ (-(3 / 4 : ℝ)) * (((L + Real.log x) / 2) ^ 2 - 1) * ((L + Real.log x) / 2) ^ 2)
        ((-(3 / 4 : ℝ) * v ^ (-(3 / 4 : ℝ) - 1)) * ((y ^ 2 - 1) * y ^ 2) +
          v ^ (-(3 / 4 : ℝ)) * ((4 * y ^ 3 - 2 * y) * (v⁻¹ / 2))) v := by
      have hmul : HasDerivAt (fun x : ℝ ↦
          x ^ (-(3 / 4 : ℝ)) * ((((L + Real.log x) / 2) ^ 2 - 1) * ((L + Real.log x) / 2) ^ 2))
          ((-(3 / 4 : ℝ) * v ^ (-(3 / 4 : ℝ) - 1)) * ((y ^ 2 - 1) * y ^ 2) +
            v ^ (-(3 / 4 : ℝ)) * ((4 * y ^ 3 - 2 * y) * (v⁻¹ / 2))) v :=
        (hd_rpow.mul hd_P).congr_deriv (by dsimp [y])
      exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ mul_assoc _ _ _)
    rw [hd_all.deriv]
    have hv_pow : v ^ (-(3 / 4 : ℝ)) * v⁻¹ = v ^ (-(3 / 4 : ℝ) - 1) := by
      rw [← Real.rpow_neg_one v, ← Real.rpow_add hv_pos]; congr 1
    have hfact : (-(3 / 4 : ℝ) * v ^ (-(3 / 4 : ℝ) - 1)) * ((y ^ 2 - 1) * y ^ 2) +
        v ^ (-(3 / 4 : ℝ)) * ((4 * y ^ 3 - 2 * y) * (v⁻¹ / 2)) =
        v ^ (-(3 / 4 : ℝ) - 1) * (y / 4) * (-3 * y ^ 3 + 8 * y ^ 2 + 3 * y - 4) := by
      have : v ^ (-(3 / 4 : ℝ)) * ((4 * y ^ 3 - 2 * y) * (v⁻¹ / 2)) =
          (v ^ (-(3 / 4 : ℝ)) * v⁻¹) * ((4 * y ^ 3 - 2 * y) / 2) := by ring
      rw [this, hv_pow]; ring
    rw [hfact]
    have hQ : 0 ≤ -3 * y ^ 3 + 8 * y ^ 2 + 3 * y - 4 := by
      have h1 : (y - 1) * (2.6 - y) ≥ 0 := by nlinarith
      nlinarith [sq_nonneg (y - 1), sq_nonneg (y - 2)]
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hv_pos _).le (by linarith)) hQ

private lemma h_mono_in_N {v : ℝ} (hv1 : 1 ≤ v) (hv5 : v ≤ 5) :
    MonotoneOn (fun x : ℝ ↦
      x ^ (-(1 / 4 : ℝ)) * (((Real.log (x / Real.pi) + Real.log v) / 2) ^ 2 - 1) *
        ((Real.log (x / Real.pi) + Real.log v) / 2) ^ 2) (Icc 29 97) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 29 97) ?_ ?_ ?_
  · intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hxpi : x / Real.pi ≠ 0 := div_ne_zero hx0 Real.pi_pos.ne'
    have hlog : ContinuousAt (fun t : ℝ ↦ Real.log (t / Real.pi)) x :=
      ContinuousAt.comp (g := Real.log) (f := fun t : ℝ ↦ t / Real.pi)
        (Real.continuousAt_log hxpi) (continuousAt_id.div_const Real.pi)
    have hrpow : ContinuousAt (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ))) x :=
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hx0)
    have hy : ContinuousAt (fun t : ℝ ↦ (Real.log (t / Real.pi) + Real.log v) / 2) x :=
      (hlog.add continuousAt_const).div_const 2
    exact ((hrpow.mul ((hy.pow 2).sub continuousAt_const)).mul (hy.pow 2)).continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hxpi : x / Real.pi ≠ 0 := div_ne_zero hx0 Real.pi_pos.ne'
    have hlog : DifferentiableAt ℝ (fun t : ℝ ↦ Real.log (t / Real.pi)) x :=
      DifferentiableAt.comp (g := Real.log) (f := fun t : ℝ ↦ t / Real.pi) x
        (Real.differentiableAt_log hxpi) (differentiableAt_id.div_const Real.pi)
    have hrpow : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ))) x :=
      DifferentiableAt.rpow differentiableAt_id (differentiableAt_const _) hx0
    have hy : DifferentiableAt ℝ (fun t : ℝ ↦ (Real.log (t / Real.pi) + Real.log v) / 2) x :=
      (hlog.add (differentiableAt_const _)).div_const 2
    exact ((hrpow.mul ((hy.pow 2).sub (differentiableAt_const 1))).mul (hy.pow 2)).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx0 : x ≠ 0 := hx_pos.ne'
    have hxpi_pos : 0 < x / Real.pi := div_pos hx_pos Real.pi_pos
    set y := (Real.log (x / Real.pi) + Real.log v) / 2
    have hlog_x_ge : 2 ≤ Real.log (x / Real.pi) := by
      have he2 : Real.exp 2 ≤ x / Real.pi := by
        have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
        have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h1]
        have h2 : (Real.exp 1) ^ 2 ≤ 2.7182818286 ^ 2 := by nlinarith [Real.exp_pos 1]
        have h3 : (2.7182818286 : ℝ) ^ 2 * 3.1416 ≤ 29 := by norm_num
        rw [le_div_iff₀ Real.pi_pos]
        nlinarith [Real.pi_pos, hx.1]
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (x / Real.pi) := Real.log_le_log (Real.exp_pos 2) he2
    have hlog_x_le : Real.log (x / Real.pi) ≤ 4 := by
      have he4 : x / Real.pi ≤ Real.exp 4 := by
        have he1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
        have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
        have h1 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h1, div_le_iff₀ Real.pi_pos]
        have h2 : (2.7182818283 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) he1.le 4
        have h3 : (97 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 * 3.1415 := by norm_num
        nlinarith [hx.2]
      calc Real.log (x / Real.pi) ≤ Real.log (Real.exp 4) := Real.log_le_log hxpi_pos he4
        _ = 4 := Real.log_exp 4
    have hlog_v_ge : 0 ≤ Real.log v := Real.log_nonneg hv1
    have hlog_v_le : Real.log v ≤ 2 := by
      have he2 : v ≤ Real.exp 2 := by
        have he1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
        have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h1]; nlinarith
      calc Real.log v ≤ Real.log (Real.exp 2) := Real.log_le_log (by linarith) he2
        _ = 2 := Real.log_exp 2
    have hy_ge : 1 ≤ y := by dsimp [y]; linarith
    have hy_le : y ≤ 3 := by dsimp [y]; linarith
    have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ)))
        (-(1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ) - 1)) x := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inl hx0) (p := -(1 / 4 : ℝ)))
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (t / Real.pi)) x⁻¹ x := by
      have h1 := (Real.hasDerivAt_log hxpi_pos.ne').comp x ((hasDerivAt_id x).div_const Real.pi)
      refine h1.congr_deriv ?_
      field_simp [Real.pi_pos.ne', hx0]
    have hd_y : HasDerivAt (fun t : ℝ ↦ (Real.log (t / Real.pi) + Real.log v) / 2) (x⁻¹ / 2) x :=
      (hd_log.add_const (Real.log v)).div_const 2
    have hd_P : HasDerivAt (fun t : ℝ ↦
        (((Real.log (t / Real.pi) + Real.log v) / 2) ^ 2 - 1) *
        ((Real.log (t / Real.pi) + Real.log v) / 2) ^ 2)
        ((4 * y ^ 3 - 2 * y) * (x⁻¹ / 2)) x := by
      have hd_y2 : HasDerivAt (fun t : ℝ ↦ ((Real.log (t / Real.pi) + Real.log v) / 2) ^ 2)
          (2 * y * (x⁻¹ / 2)) x := by
        have h := (hasDerivAt_pow 2 y).comp x hd_y
        exact h.congr_deriv (by norm_num)
      exact ((hd_y2.sub_const 1).mul hd_y2).congr_deriv (by ring)
    have hd_all : HasDerivAt (fun t : ℝ ↦
        t ^ (-(1 / 4 : ℝ)) * (((Real.log (t / Real.pi) + Real.log v) / 2) ^ 2 - 1) *
        ((Real.log (t / Real.pi) + Real.log v) / 2) ^ 2)
        ((-(1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ) - 1)) * ((y ^ 2 - 1) * y ^ 2) +
          x ^ (-(1 / 4 : ℝ)) * ((4 * y ^ 3 - 2 * y) * (x⁻¹ / 2))) x := by
      have hmul : HasDerivAt (fun t : ℝ ↦
          t ^ (-(1 / 4 : ℝ)) * ((((Real.log (t / Real.pi) + Real.log v) / 2) ^ 2 - 1) *
          ((Real.log (t / Real.pi) + Real.log v) / 2) ^ 2))
          ((-(1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ) - 1)) * ((y ^ 2 - 1) * y ^ 2) +
            x ^ (-(1 / 4 : ℝ)) * ((4 * y ^ 3 - 2 * y) * (x⁻¹ / 2))) x :=
        (hd_rpow.mul hd_P).congr_deriv (by dsimp [y])
      exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ mul_assoc _ _ _)
    rw [hd_all.deriv]
    have hx_pow : x ^ (-(1 / 4 : ℝ)) * x⁻¹ = x ^ (-(1 / 4 : ℝ) - 1) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]; congr 1
    have hfact : (-(1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ) - 1)) * ((y ^ 2 - 1) * y ^ 2) +
        x ^ (-(1 / 4 : ℝ)) * ((4 * y ^ 3 - 2 * y) * (x⁻¹ / 2)) =
        x ^ (-(1 / 4 : ℝ) - 1) * (y / 4) * (-y ^ 3 + 8 * y ^ 2 + y - 4) := by
      have : x ^ (-(1 / 4 : ℝ)) * ((4 * y ^ 3 - 2 * y) * (x⁻¹ / 2)) =
          (x ^ (-(1 / 4 : ℝ)) * x⁻¹) * ((4 * y ^ 3 - 2 * y) / 2) := by ring
      rw [this, hx_pow]; ring
    rw [hfact]
    have hQ : 0 ≤ -y ^ 3 + 8 * y ^ 2 + y - 4 := by
      nlinarith [sq_nonneg y]
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx_pos _).le (by linarith)) hQ

private lemma pos_subinterval_lb {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hne : χ ≠ 1) (hsq : χ * χ = 1) (hev : χ.Even)
    (hN29 : 29 ≤ N) (hN97 : N ≤ 97)
    {v₁ v₂ : ℝ} (hv1 : 1 ≤ v₁) (hv12 : v₁ ≤ v₂) (hv2 : v₂ ≤ 5) :
    ((N : ℝ) / Real.pi) ^ (1 / 4 : ℝ) * (949 / 1000 : ℝ) *
      (v₁ ^ (-(3 / 4 : ℝ)) * (((Real.log ((N : ℝ) / Real.pi) + Real.log v₁) / 2) ^ 2 - 1) *
        ((Real.log ((N : ℝ) / Real.pi) + Real.log v₁) / 2) ^ 2) *
      (Real.exp (-v₁) - Real.exp (-v₂)) ≤
    ∫ t in Ioc ((N : ℝ) / Real.pi * v₁) ((N : ℝ) / Real.pi * v₂),
      (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
      ((Real.log t / 2) ^ 2 - 1) * (Real.log t / 2) ^ 2 * t ^ (-(3 / 4 : ℝ)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set c := (N : ℝ) / Real.pi
  have hc : 0 < c := div_pos hN Real.pi_pos
  have hc_ge : Real.exp 2 < c := by
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hN29' : (29 : ℝ) ≤ N := by exact_mod_cast hN29
    have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he2, lt_div_iff₀ Real.pi_pos]
    have h1 : (Real.exp 1) ^ 2 < 2.7182818286 ^ 2 := by nlinarith [Real.exp_pos 1]
    nlinarith
  have hL1 : 2 ≤ Real.log c := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log c := Real.log_le_log (Real.exp_pos 2) hc_ge.le
  have hL2 : Real.log c ≤ 3.5 := by
    have hN97' : (N : ℝ) ≤ 97 := by exact_mod_cast hN97
    have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
    have he : c ≤ Real.exp 3.5 := by
      have he1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
      have hpow : (97 / 3.1415 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 7 := by
        have : (97 / 3.1415 : ℝ) ^ 2 ≤ (2.7182818283 : ℝ) ^ 7 := by norm_num
        exact this.trans (pow_le_pow_left₀ (by norm_num) he1.le 7)
      have h7 : (Real.exp 1) ^ 7 = (Real.exp 3.5) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      rw [h7] at hpow
      have hle1 : (97 / 3.1415 : ℝ) ≤ Real.exp 3.5 :=
        le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le hpow
      have hle2 : c ≤ 97 / 3.1415 :=
        div_le_div₀ (by norm_num) hN97' (by norm_num) hpi.le
      exact hle2.trans hle1
    calc Real.log c ≤ Real.log (Real.exp 3.5) := Real.log_le_log hc he
      _ = 3.5 := Real.log_exp 3.5
  let F : ℝ → ℝ := fun t ↦
    (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
    ((Real.log t / 2) ^ 2 - 1) * (Real.log t / 2) ^ 2 * t ^ (-(3 / 4 : ℝ))
  have hcv12 : c * v₁ ≤ c * v₂ := mul_le_mul_of_nonneg_left hv12 hc.le
  rw [← intervalIntegral.integral_of_le hcv12]
  have hcomp : c * ∫ v in v₁..v₂, F (c * v) = ∫ t in (c * v₁)..(c * v₂), F t := by
    simp only [intervalIntegral.integral_comp_mul_left F hc.ne', smul_eq_mul]
    field_simp [hc.ne']
  rw [← hcomp]
  have hF_cont : ContinuousOn (fun v : ℝ ↦ F (c * v)) (uIcc v₁ v₂) := by
    rw [uIcc_of_le hv12]
    intro v hv
    have hcv_pos : 0 < c * v := mul_pos hc (by linarith [hv.1])
    have hθ := (continuousOn_theta_even hne hev).continuousAt (Ioi_mem_nhds hcv_pos)
      |>.comp (continuousAt_const.mul continuousAt_id)
    have hlog := (Real.continuousAt_log hcv_pos.ne').comp (continuousAt_const.mul continuousAt_id)
    have hrpow : ContinuousAt (fun x : ℝ ↦ (c * x) ^ (-(3 / 4 : ℝ))) v :=
      ContinuousAt.rpow (continuousAt_const.mul continuousAt_id) continuousAt_const (Or.inl hcv_pos.ne')
    exact (((hθ.mul (((hlog.div_const 2).pow 2).sub continuousAt_const)).mul
      ((hlog.div_const 2).pow 2)).mul hrpow).continuousWithinAt
  have hmono_g := g_mono_on_Icc hL1 hL2
  set G₁ := v₁ ^ (-(3 / 4 : ℝ)) * (((Real.log c + Real.log v₁) / 2) ^ 2 - 1) *
    ((Real.log c + Real.log v₁) / 2) ^ 2
  have hG1_nn : 0 ≤ G₁ := by
    have hv1_pos : 0 < v₁ := by linarith
    have hy1 : 1 ≤ (Real.log c + Real.log v₁) / 2 := by
      have : 0 ≤ Real.log v₁ := Real.log_nonneg hv1
      linarith
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hv1_pos _).le (by nlinarith)) (sq_nonneg _)
  have hpt : ∀ v ∈ Icc v₁ v₂,
      c ^ (-(3 / 4 : ℝ)) * (949 / 1000 : ℝ) * G₁ * Real.exp (-v) ≤ F (c * v) := by
    intro v hv
    have hv_ge1 : 1 ≤ v := hv1.trans hv.1
    have hv_le5 : v ≤ 5 := hv.2.trans hv2
    have hv_pos : 0 < v := by linarith
    have hθ_ge := theta_ge_949_exp hsq hv_ge1
    have hlog_mul : Real.log (c * v) = Real.log c + Real.log v :=
      Real.log_mul hc.ne' hv_pos.ne'
    have hrpow_mul : (c * v) ^ (-(3 / 4 : ℝ)) = c ^ (-(3 / 4 : ℝ)) * v ^ (-(3 / 4 : ℝ)) :=
      Real.mul_rpow hc.le hv_pos.le
    have hg_ge : G₁ ≤ v ^ (-(3 / 4 : ℝ)) * (((Real.log c + Real.log v) / 2) ^ 2 - 1) *
        ((Real.log c + Real.log v) / 2) ^ 2 :=
      hmono_g ⟨hv1, hv12.trans hv2⟩ ⟨hv_ge1, hv_le5⟩ hv.1
    dsimp [F]
    rw [hlog_mul, hrpow_mul]
    have hrearr : (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * (c * v) * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
        (((Real.log c + Real.log v) / 2) ^ 2 - 1) *
        ((Real.log c + Real.log v) / 2) ^ 2 *
        (c ^ (-(3 / 4 : ℝ)) * v ^ (-(3 / 4 : ℝ))) =
        c ^ (-(3 / 4 : ℝ)) *
        (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * (c * v) * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
        (v ^ (-(3 / 4 : ℝ)) * (((Real.log c + Real.log v) / 2) ^ 2 - 1) *
          ((Real.log c + Real.log v) / 2) ^ 2) := by ring
    rw [hrearr]
    have hc_pow_nn : 0 ≤ c ^ (-(3 / 4 : ℝ)) := (Real.rpow_pos_of_pos hc _).le
    have h1 := mul_le_mul_of_nonneg_left hθ_ge hc_pow_nn
    have hθ_nn : 0 ≤ c ^ (-(3 / 4 : ℝ)) * (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * (c * v) * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) :=
      le_trans (mul_nonneg hc_pow_nn (mul_nonneg (by norm_num) (Real.exp_pos _).le)) h1
    calc c ^ (-(3 / 4 : ℝ)) * (949 / 1000 : ℝ) * G₁ * Real.exp (-v)
        = (c ^ (-(3 / 4 : ℝ)) * ((949 / 1000 : ℝ) * Real.exp (-v))) * G₁ := by ring
      _ ≤ (c ^ (-(3 / 4 : ℝ)) * (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * (c * v) * ((m + 1 : ℝ) ^ 2) / (N : ℝ)))) * G₁ :=
          mul_le_mul_of_nonneg_right h1 hG1_nn
      _ ≤ _ := mul_le_mul_of_nonneg_left hg_ge hθ_nn
  have hint_lb : IntervalIntegrable
      (fun v : ℝ ↦ c ^ (-(3 / 4 : ℝ)) * (949 / 1000 : ℝ) * G₁ * Real.exp (-v)) volume v₁ v₂ :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_mono := intervalIntegral.integral_mono_on hv12 hint_lb hF_cont.intervalIntegrable hpt
  have hexp_int : ∫ v in v₁..v₂, Real.exp (-v) = Real.exp (-v₁) - Real.exp (-v₂) := by
    have hd : ∀ v ∈ uIcc v₁ v₂, HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-v)) v := by
      intro v _
      have h := (Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)
      exact h.neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    ring
  have hmul_int : ∫ v in v₁..v₂, c ^ (-(3 / 4 : ℝ)) * (949 / 1000 : ℝ) * G₁ * Real.exp (-v) =
      c ^ (-(3 / 4 : ℝ)) * (949 / 1000 : ℝ) * G₁ * (Real.exp (-v₁) - Real.exp (-v₂)) := by
    rw [intervalIntegral.integral_const_mul, hexp_int]
  rw [hmul_int] at hint_mono
  have hc_pow_comb : c * c ^ (-(3 / 4 : ℝ)) = c ^ (1 / 4 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one c]
    rw [← Real.rpow_add hc]; congr 1; norm_num
  have hstep := mul_le_mul_of_nonneg_left hint_mono hc.le
  calc c ^ (1 / 4 : ℝ) * (949 / 1000 : ℝ) * G₁ * (Real.exp (-v₁) - Real.exp (-v₂))
      = c * (c ^ (-(3 / 4 : ℝ)) * (949 / 1000 : ℝ) * G₁ * (Real.exp (-v₁) - Real.exp (-v₂))) := by
        rw [← hc_pow_comb]; ring
    _ ≤ c * ∫ v in v₁..v₂, F (c * v) := hstep

/-! ### Numerical verification at `N = 29` -/

private lemma log_lb_from_exp_pow {x : ℝ} {a b : ℕ} (_hx : 0 < x) (hb : 0 < b)
    (h : (2.7182818286 : ℝ) ^ a ≤ x ^ b) : (a : ℝ) / (b : ℝ) ≤ Real.log x := by
  have he : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have h1 : (Real.exp 1) ^ a ≤ x ^ b :=
    (pow_le_pow_left₀ (Real.exp_pos 1).le he a).trans h
  have h2 : Real.exp (a : ℝ) ≤ x ^ b := by
    rwa [← Real.exp_nat_mul, mul_one] at h1
  have h3 : (a : ℝ) ≤ Real.log (x ^ b) := by
    calc (a : ℝ) = Real.log (Real.exp a) := (Real.log_exp _).symm
      _ ≤ Real.log (x ^ b) := Real.log_le_log (Real.exp_pos _) h2
  rw [Real.log_pow] at h3
  exact (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr (by linarith)

private lemma rpow_neg34_lb {v q : ℝ} (hv : 0 < v) (_hq : 0 ≤ q) (h : q ^ 4 * v ^ 3 ≤ 1) :
    q ≤ v ^ (-(3 / 4 : ℝ)) := by
  have hv4 : 0 < v ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hv _
  have hpow : (v ^ (-(3 / 4 : ℝ))) ^ 4 = (v ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    have hexp : -(3 / 4 : ℝ) * (4 : ℕ) = -(3 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hv.le]
    norm_cast
  have hle4 : q ^ 4 ≤ (v ^ (-(3 / 4 : ℝ))) ^ 4 := by
    rw [hpow, ← one_div, le_div_iff₀ (pow_pos hv 3)]
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) hv4.le hle4

private lemma numerical_N29_inequality :
    let G := fun v : ℝ ↦
      v ^ (-(3 / 4 : ℝ)) * (((Real.log (29 / Real.pi) + Real.log v) / 2) ^ 2 - 1) *
        ((Real.log (29 / Real.pi) + Real.log v) / 2) ^ 2
    (83 / 840 : ℝ) ≤
      (29 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ)) * (949 / 1000 : ℝ) *
        (G 1 * (Real.exp (-1) - Real.exp (-(3 / 2))) +
         G (3 / 2) * (Real.exp (-(3 / 2)) - Real.exp (-2)) +
         G 2 * (Real.exp (-2) - Real.exp (-3)) +
         G 3 * (Real.exp (-3) - Real.exp (-5))) := by
  intro G
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  -- Bounds on log(29/pi), log(3/2), log(2), log(3)
  have hL : (20 / 9 : ℝ) ≤ Real.log (29 / Real.pi) := by
    have h1 : (29 / 3.1416 : ℝ) ≤ 29 / Real.pi :=
      div_le_div_of_nonneg_left (by norm_num) hpi_pos hpi_lt.le
    have h2 : (2.7182818286 : ℝ) ^ 20 ≤ (29 / Real.pi) ^ 9 := by
      have : (2.7182818286 : ℝ) ^ 20 ≤ (29 / 3.1416 : ℝ) ^ 9 := by norm_num
      exact this.trans (pow_le_pow_left₀ (by norm_num) h1 9)
    simpa using log_lb_from_exp_pow (div_pos (by norm_num) hpi_pos) (by norm_num : 0 < 9) h2
  have hlog32 : (2 / 5 : ℝ) ≤ Real.log (3 / 2) := by
    simpa using log_lb_from_exp_pow (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : 0 < 5)
      (by norm_num : (2.7182818286 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ 5)
  have hlog2 : (9 / 13 : ℝ) ≤ Real.log 2 := by
    simpa using log_lb_from_exp_pow (by norm_num : (0 : ℝ) < 2) (by norm_num : 0 < 13)
      (by norm_num : (2.7182818286 : ℝ) ^ 9 ≤ (2 : ℝ) ^ 13)
  have hlog3 : (12 / 11 : ℝ) ≤ Real.log 3 := by
    simpa using log_lb_from_exp_pow (by norm_num : (0 : ℝ) < 3) (by norm_num : 0 < 11)
      (by norm_num : (2.7182818286 : ℝ) ^ 12 ≤ (3 : ℝ) ^ 11)
  -- Bounds on v^(-3/4)
  have hv32 : (73 / 100 : ℝ) ≤ (3 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
    rpow_neg34_lb (by norm_num) (by norm_num) (by norm_num)
  have hv2 : (59 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
    rpow_neg34_lb (by norm_num) (by norm_num) (by norm_num)
  have hv3 : (43 / 100 : ℝ) ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ)) :=
    rpow_neg34_lb (by norm_num) (by norm_num) (by norm_num)
  -- Bounds on G(1), G(3/2), G(2), G(3)
  have hG1 : ((10 / 9 : ℝ) ^ 2 - 1) * (10 / 9 : ℝ) ^ 2 ≤ G 1 := by
    dsimp [G]
    rw [Real.one_rpow, one_mul, Real.log_one, add_zero]
    exact P_poly_mono (by norm_num) (by linarith)
  have hG32 : (73 / 100 : ℝ) * (((59 / 45 : ℝ) ^ 2 - 1) * (59 / 45 : ℝ) ^ 2) ≤ G (3 / 2) := by
    dsimp [G]
    have hP := P_poly_mono (by norm_num : (1 : ℝ) ≤ 59 / 45) (by linarith : (59 / 45 : ℝ) ≤ (Real.log (29 / Real.pi) + Real.log (3 / 2)) / 2)
    rw [mul_assoc]
    exact mul_le_mul hv32 hP (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).le
  have hG2 : (59 / 100 : ℝ) * (((341 / 234 : ℝ) ^ 2 - 1) * (341 / 234 : ℝ) ^ 2) ≤ G 2 := by
    dsimp [G]
    have hP := P_poly_mono (by norm_num : (1 : ℝ) ≤ 341 / 234) (by linarith : (341 / 234 : ℝ) ≤ (Real.log (29 / Real.pi) + Real.log 2) / 2)
    rw [mul_assoc]
    exact mul_le_mul hv2 hP (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).le
  have hG3 : (43 / 100 : ℝ) * (((164 / 99 : ℝ) ^ 2 - 1) * (164 / 99 : ℝ) ^ 2) ≤ G 3 := by
    dsimp [G]
    have hP := P_poly_mono (by norm_num : (1 : ℝ) ≤ 164 / 99) (by linarith : (164 / 99 : ℝ) ≤ (Real.log (29 / Real.pi) + Real.log 3) / 2)
    rw [mul_assoc]
    exact mul_le_mul hv3 hP (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).le
  -- Bounds on exp(-1), exp(-3/2), exp(-2), exp(-3), exp(-5)
  have hse_lo : (1.64872 : ℝ) ≤ Real.exp (1 / 2) := by
    have h1 : (1.64872 : ℝ) ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le h1
  have hse_hi : Real.exp (1 / 2) ≤ 1.64873 := by
    have h1 : (Real.exp (1 / 2)) ^ 2 ≤ (1.64873 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1
  have he1_lb : (2.7182818286 : ℝ)⁻¹ ≤ Real.exp (-1) := by
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 1) he_hi.le
  have he32_ub : Real.exp (-(3 / 2 : ℝ)) ≤ (2.7182818283 * 1.64872 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    have he32 : Real.exp (3 / 2 : ℝ) = Real.exp 1 * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [he32]
    exact inv_anti₀ (by norm_num) (mul_le_mul he_lo.le hse_lo (by norm_num) (Real.exp_pos 1).le)
  have he32_lb : (2.7182818286 * 1.64873 : ℝ)⁻¹ ≤ Real.exp (-(3 / 2 : ℝ)) := by
    rw [Real.exp_neg]
    have he32 : Real.exp (3 / 2 : ℝ) = Real.exp 1 * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [he32]
    exact inv_anti₀ (mul_pos (Real.exp_pos 1) (Real.exp_pos _))
      (mul_le_mul he_hi.le hse_hi (Real.exp_pos _).le (by norm_num))
  have he2_ub : Real.exp (-2) ≤ (2.7182818283 : ℝ)⁻¹ ^ 2 := by
    have h2 : Real.exp (-2 : ℝ) = (Real.exp 1)⁻¹ ^ 2 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [h2]; exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le)
      (inv_anti₀ (by norm_num) he_lo.le) 2
  have he2_lb : (2.7182818286 : ℝ)⁻¹ ^ 2 ≤ Real.exp (-2) := by
    have h2 : Real.exp (-2 : ℝ) = (Real.exp 1)⁻¹ ^ 2 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [h2]; exact pow_le_pow_left₀ (by norm_num) (inv_anti₀ (Real.exp_pos 1) he_hi.le) 2
  have he3_ub : Real.exp (-3) ≤ (2.7182818283 : ℝ)⁻¹ ^ 3 := by
    have h3 : Real.exp (-3 : ℝ) = (Real.exp 1)⁻¹ ^ 3 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [h3]; exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le)
      (inv_anti₀ (by norm_num) he_lo.le) 3
  have he3_lb : (2.7182818286 : ℝ)⁻¹ ^ 3 ≤ Real.exp (-3) := by
    have h3 : Real.exp (-3 : ℝ) = (Real.exp 1)⁻¹ ^ 3 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [h3]; exact pow_le_pow_left₀ (by norm_num) (inv_anti₀ (Real.exp_pos 1) he_hi.le) 3
  have he5_ub : Real.exp (-5) ≤ (2.7182818283 : ℝ)⁻¹ ^ 5 := by
    have h5 : Real.exp (-5 : ℝ) = (Real.exp 1)⁻¹ ^ 5 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [h5]; exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le)
      (inv_anti₀ (by norm_num) he_lo.le) 5
  -- Bound on (29 * pi)^(-1/4) >= 1/3.09
  have h29pi : (1 / 3.09 : ℝ) ≤ (29 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 29) hpi_pos.le]
    have hpos : 0 < (29 * Real.pi) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have hpow4 : ((29 * Real.pi) ^ (-(1 / 4 : ℝ))) ^ 4 = (29 * Real.pi)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have : -(1 / 4 : ℝ) * (4 : ℕ) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
    have hle4 : (1 / 3.09 : ℝ) ^ 4 ≤ ((29 * Real.pi) ^ (-(1 / 4 : ℝ))) ^ 4 := by
      rw [hpow4, ← one_div, le_div_iff₀ (by positivity)]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hpos.le hle4
  -- Combine all four terms
  have hd1 : (2.7182818286 : ℝ)⁻¹ - (2.7182818283 * 1.64872 : ℝ)⁻¹ ≤
      Real.exp (-1) - Real.exp (-(3 / 2)) := by linarith
  have hd2 : (2.7182818286 * 1.64873 : ℝ)⁻¹ - (2.7182818283 : ℝ)⁻¹ ^ 2 ≤
      Real.exp (-(3 / 2)) - Real.exp (-2) := by linarith
  have hd3 : (2.7182818286 : ℝ)⁻¹ ^ 2 - (2.7182818283 : ℝ)⁻¹ ^ 3 ≤
      Real.exp (-2) - Real.exp (-3) := by linarith
  have hd4 : (2.7182818286 : ℝ)⁻¹ ^ 3 - (2.7182818283 : ℝ)⁻¹ ^ 5 ≤
      Real.exp (-3) - Real.exp (-5) := by linarith
  have ht1 := mul_le_mul hG1 hd1 (by norm_num) (by linarith [hG1] : 0 ≤ G 1)
  have ht2 := mul_le_mul hG32 hd2 (by norm_num) (by linarith [hG32] : 0 ≤ G (3 / 2))
  have ht3 := mul_le_mul hG2 hd3 (by norm_num) (by linarith [hG2] : 0 ≤ G 2)
  have ht4 := mul_le_mul hG3 hd4 (by norm_num) (by linarith [hG3] : 0 ≤ G 3)
  have hsum_lb : (0.33 : ℝ) ≤
      G 1 * (Real.exp (-1) - Real.exp (-(3 / 2))) +
      G (3 / 2) * (Real.exp (-(3 / 2)) - Real.exp (-2)) +
      G 2 * (Real.exp (-2) - Real.exp (-3)) +
      G 3 * (Real.exp (-3) - Real.exp (-5)) := by
    norm_num at ht1 ht2 ht3 ht4
    linarith
  have hpref : (1 / 3.09 : ℝ) * (949 / 1000 : ℝ) ≤
      (29 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ)) * (949 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_right h29pi (by norm_num)
  have hprod := mul_le_mul hpref hsum_lb (by norm_num)
    (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
      (Real.rpow_pos_of_pos hpi_pos _).le) (by norm_num))
  linarith [show (83 / 840 : ℝ) ≤ (1 / 3.09 : ℝ) * (949 / 1000 : ℝ) * 0.33 by norm_num]

/-! ### Main theorem for `29 ≤ N ≤ 97` -/

private lemma moment_le_succ_of_29_le_97 {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hne : χ ≠ 1) (hsq : χ * χ = 1) (hev : χ.Even)
    (hN29 : 29 ≤ N) (hN97 : N ≤ 97) {j : ℕ} (hj : 1 ≤ j) :
    (∫ t : ℝ in Ioi (1 : ℝ),
      (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
      (Real.log t / 2) ^ (2 * j) * t ^ (-(3 / 4 : ℝ))) ≤
    (∫ t : ℝ in Ioi (1 : ℝ),
      (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
      (Real.log t / 2) ^ (2 * (j + 1)) * t ^ (-(3 / 4 : ℝ))) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN29' : (29 : ℝ) ≤ N := by exact_mod_cast hN29
  have hN97' : (N : ℝ) ≤ 97 := by exact_mod_cast hN97
  have hint_j := integrableOn_moment_even hne hsq hev j
  have hint_j1 := integrableOn_moment_even hne hsq hev (j + 1)
  rw [← sub_nonneg, ← integral_sub hint_j1 hint_j]
  let D : ℝ → ℝ := fun t ↦
    (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
      Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
    ((Real.log t / 2) ^ 2 - 1) * (Real.log t / 2) ^ (2 * j) * t ^ (-(3 / 4 : ℝ))
  have hD_eq : ∀ t : ℝ,
      (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
      (Real.log t / 2) ^ (2 * (j + 1)) * t ^ (-(3 / 4 : ℝ)) -
      (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
      (Real.log t / 2) ^ (2 * j) * t ^ (-(3 / 4 : ℝ)) = D t := by
    intro t; dsimp [D]; rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; ring
  have hint_D : IntegrableOn D (Ioi 1) :=
    (hint_j1.sub hint_j).congr_fun (fun t _ ↦ hD_eq t) measurableSet_Ioi
  rw [show (∫ t in Ioi (1 : ℝ),
        (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
        (Real.log t / 2) ^ (2 * (j + 1)) * t ^ (-(3 / 4 : ℝ)) -
        (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
        (Real.log t / 2) ^ (2 * j) * t ^ (-(3 / 4 : ℝ))) =
      ∫ t in Ioi (1 : ℝ), D t from setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hD_eq t]
  -- Split Ioi 1 = Ioc 1 (exp 2) ∪ Ioi (exp 2)
  have h1e : (1 : ℝ) < Real.exp 2 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hunion : Ioi (1 : ℝ) = Ioc 1 (Real.exp 2) ∪ Ioi (Real.exp 2) :=
    (Ioc_union_Ioi_eq_Ioi h1e.le).symm
  have hdisj : Disjoint (Ioc (1 : ℝ) (Real.exp 2)) (Ioi (Real.exp 2)) :=
    Ioc_disjoint_Ioi_same
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    (hint_D.mono_set Ioc_subset_Ioi_self)
    (hint_D.mono_set (Ioi_subset_Ioi h1e.le))]
  -- Part 1: Lower bound on Ioc 1 (exp 2): ∫_{Ioc 1 (exp 2)} D >= -(83/840) * √N
  have hneg_part : -((83 / 840 : ℝ) * √(N : ℝ)) ≤ ∫ t in Ioc (1 : ℝ) (Real.exp 2), D t := by
    have hbound : ∀ t ∈ Ioc (1 : ℝ) (Real.exp 2),
        -((√(N : ℝ) / 2) * ((1 - (Real.log t / 2) ^ 2) * (Real.log t / 2) ^ 2 *
          t ^ (-(5 / 4 : ℝ)))) ≤ D t := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      have hlog0 : 0 ≤ Real.log t / 2 := div_nonneg (Real.log_nonneg ht.1.le) zero_le_two
      have hlog1 : Real.log t / 2 ≤ 1 := by
        have h := Real.log_le_log ht0 ht.2
        rw [Real.log_exp] at h
        linarith
      have hpow_le : (Real.log t / 2) ^ (2 * j) ≤ (Real.log t / 2) ^ 2 :=
        pow_le_pow_of_le_one hlog0 hlog1 (by omega)
      have hθ := abs_theta_le_half_sqrt_div hsq ht0
      have hD_abs : |D t| ≤ (√(N : ℝ) / 2) *
          ((1 - (Real.log t / 2) ^ 2) * (Real.log t / 2) ^ 2 * t ^ (-(5 / 4 : ℝ))) := by
        dsimp [D]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hlog0 _),
          abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
        have h1_sub : |(Real.log t / 2) ^ 2 - 1| = 1 - (Real.log t / 2) ^ 2 := by
          rw [abs_of_nonpos (by nlinarith)]; ring
        rw [h1_sub]
        have hrpow_comb : t ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 4 : ℝ)) = t ^ (-(5 / 4 : ℝ)) := by
          rw [← Real.rpow_add ht0]; congr 1; norm_num
        have h1 : |∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))| *
            (1 - (Real.log t / 2) ^ 2) * (Real.log t / 2) ^ (2 * j) * t ^ (-(3 / 4 : ℝ)) ≤
            ((√(N : ℝ) / 2) * t ^ (-(1 / 2 : ℝ))) *
            (1 - (Real.log t / 2) ^ 2) * (Real.log t / 2) ^ 2 * t ^ (-(3 / 4 : ℝ)) := by
          have hnn1 : 0 ≤ 1 - (Real.log t / 2) ^ 2 := by nlinarith
          have hnn2 : 0 ≤ (√(N : ℝ) / 2) * t ^ (-(1 / 2 : ℝ)) := by positivity
          have ha := mul_le_mul_of_nonneg_right hθ hnn1
          have hb := mul_le_mul ha hpow_le (pow_nonneg hlog0 _) (mul_nonneg hnn2 hnn1)
          exact mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos ht0 _).le
        refine h1.trans_eq ?_
        calc (√(N : ℝ) / 2) * t ^ (-(1 / 2 : ℝ)) * (1 - (Real.log t / 2) ^ 2) *
              (Real.log t / 2) ^ 2 * t ^ (-(3 / 4 : ℝ))
            = (√(N : ℝ) / 2) * ((1 - (Real.log t / 2) ^ 2) * (Real.log t / 2) ^ 2 *
              (t ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 4 : ℝ)))) := by ring
          _ = _ := by rw [hrpow_comb]
      linarith [neg_abs_le (D t)]
    have hint_g : IntegrableOn (fun t : ℝ ↦
        (1 - (Real.log t / 2) ^ 2) * (Real.log t / 2) ^ 2 * t ^ (-(5 / 4 : ℝ)))
        (Ioc 1 (Real.exp 2)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le h1e.le]
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h1e.le]
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog := Real.continuousAt_log ht0
      have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ (-(5 / 4 : ℝ))) t :=
        ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl ht0)
      exact (((continuousAt_const.sub ((hlog.div_const 2).pow 2)).mul
        ((hlog.div_const 2).pow 2)).mul hrpow).continuousWithinAt
    have hint_lb : IntegrableOn (fun t : ℝ ↦
        -((√(N : ℝ) / 2) * ((1 - (Real.log t / 2) ^ 2) * (Real.log t / 2) ^ 2 *
          t ^ (-(5 / 4 : ℝ))))) (Ioc 1 (Real.exp 2)) :=
      (hint_g.const_mul (√(N : ℝ) / 2)).neg
    have hmono := setIntegral_mono_on hint_lb (hint_D.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc hbound
    rw [integral_neg, integral_const_mul] at hmono
    have hpoly := neg_integral_poly_bound
    have hmul := mul_le_mul_of_nonneg_left hpoly (by positivity : (0 : ℝ) ≤ √(N : ℝ) / 2)
    linarith
  -- Part 2: Lower bound on Ioi (exp 2): ∫_{Ioi (exp 2)} D >= (83/840) * √N
  have hpos_part : (83 / 840 : ℝ) * √(N : ℝ) ≤ ∫ t in Ioi (Real.exp 2), D t := by
    have hD_nn : ∀ t ∈ Ioi (Real.exp 2), 0 ≤ D t := by
      intro t (ht : Real.exp 2 < t)
      have ht0 : 0 < t := (Real.exp_pos 2).trans ht
      have hlog1 : 1 < Real.log t / 2 := by
        have h := Real.log_lt_log (Real.exp_pos 2) ht
        rw [Real.log_exp] at h; linarith
      have hx_ge : (3.1415 : ℝ) / 19 ≤ Real.pi * t / (N : ℝ) := by
        have he2 : (7.38 : ℝ) ≤ Real.exp 2 := by
          have he1 := Real.exp_one_gt_d9
          have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]; nlinarith
        have hpi := Real.pi_gt_d4
        rw [div_le_div_iff₀ (by norm_num) hN]
        nlinarith
      have hθ_pos := theta_pos_of_x_ge_pi_div_19 hsq ht0 hx_ge
      dsimp [D]
      exact mul_nonneg (mul_nonneg (mul_nonneg hθ_pos.le (by nlinarith)) (pow_nonneg (by linarith) _))
        (Real.rpow_pos_of_pos ht0 _).le
    set c := (N : ℝ) / Real.pi
    have hc : 0 < c := div_pos hN Real.pi_pos
    have hc_gt : Real.exp 2 < c := by
      have he1 := Real.exp_one_lt_d9
      have hpi := Real.pi_lt_d4
      have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he2, lt_div_iff₀ Real.pi_pos]
      nlinarith [Real.exp_pos 1]
    have hsub_15 : Ioc (c * 1) (c * 5) ⊆ Ioi (Real.exp 2) := by
      intro t ht; simp only [Set.mem_Ioi]; linarith [ht.1]
    have hstep1 : ∫ t in Ioc (c * 1) (c * 5), D t ≤ ∫ t in Ioi (Real.exp 2), D t :=
      setIntegral_mono_set (hint_D.mono_set (Ioi_subset_Ioi h1e.le))
        ((ae_restrict_mem measurableSet_Ioi).mono hD_nn)
        (Eventually.of_forall hsub_15)
    -- On Ioc (c * 1) (c * 5), (log t / 2)^(2j) >= (log t / 2)^2
    let F : ℝ → ℝ := fun t ↦
      (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
        Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
      ((Real.log t / 2) ^ 2 - 1) * (Real.log t / 2) ^ 2 * t ^ (-(3 / 4 : ℝ))
    have hint_F : IntegrableOn F (Ioc (c * 1) (c * 5)) := by
      have hF_eq : ∀ t : ℝ, F t =
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * 2) * t ^ (-(3 / 4 : ℝ)) -
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * 1) * t ^ (-(3 / 4 : ℝ)) := by
        intro t; dsimp [F]; ring
      have hint_Ioi := ((integrableOn_moment_even hne hsq hev 2).sub
        (integrableOn_moment_even hne hsq hev 1)).congr_fun (fun t _ ↦ (hF_eq t).symm) measurableSet_Ioi
      exact hint_Ioi.mono_set (hsub_15.trans (Ioi_subset_Ioi h1e.le))
    have hF_le_D : ∫ t in Ioc (c * 1) (c * 5), F t ≤ ∫ t in Ioc (c * 1) (c * 5), D t := by
      refine setIntegral_mono_on hint_F
        ((hint_D.mono_set (Ioi_subset_Ioi h1e.le)).mono_set hsub_15)
        measurableSet_Ioc fun t ht ↦ ?_
      have ht_e2 : Real.exp 2 < t := hsub_15 ht
      have ht0 : 0 < t := (Real.exp_pos 2).trans ht_e2
      have hlog1 : 1 ≤ Real.log t / 2 := by
        have h := Real.log_lt_log (Real.exp_pos 2) ht_e2
        rw [Real.log_exp] at h; linarith
      have hx_ge : (3.1415 : ℝ) / 19 ≤ Real.pi * t / (N : ℝ) := by
        have he2 : (7.38 : ℝ) ≤ Real.exp 2 := by
          have he1 := Real.exp_one_gt_d9
          have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]; nlinarith
        have hpi := Real.pi_gt_d4
        rw [div_le_div_iff₀ (by norm_num) hN]
        nlinarith
      have hθ_pos := theta_pos_of_x_ge_pi_div_19 hsq ht0 hx_ge
      have hpow : (Real.log t / 2) ^ 2 ≤ (Real.log t / 2) ^ (2 * j) :=
        pow_le_pow_right₀ hlog1 (by omega)
      dsimp [F, D]
      have hcoeff_nn : 0 ≤ (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          ((Real.log t / 2) ^ 2 - 1) := mul_nonneg hθ_pos.le (by nlinarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hcoeff_nn)
        (Real.rpow_pos_of_pos ht0 _).le
    -- Split Ioc (c*1) (c*5) into 4 subintervals
    have hsplit4 : ∫ t in Ioc (c * 1) (c * 5), F t =
        (∫ t in Ioc (c * 1) (c * (3 / 2)), F t) +
        (∫ t in Ioc (c * (3 / 2)) (c * 2), F t) +
        (∫ t in Ioc (c * 2) (c * 3), F t) +
        (∫ t in Ioc (c * 3) (c * 5), F t) := by
      have ha1 : Ioc (c * 1) (c * 5) = Ioc (c * 1) (c * 3) ∪ Ioc (c * 3) (c * 5) :=
        (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
      have ha2 : Ioc (c * 1) (c * 3) = Ioc (c * 1) (c * 2) ∪ Ioc (c * 2) (c * 3) :=
        (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
      have ha3 : Ioc (c * 1) (c * 2) = Ioc (c * 1) (c * (3 / 2)) ∪ Ioc (c * (3 / 2)) (c * 2) :=
        (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
      rw [ha1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_F.mono_set (Ioc_subset_Ioc_right (by linarith)))
        (hint_F.mono_set (Ioc_subset_Ioc_left (by linarith)))]
      rw [ha2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_F.mono_set (Ioc_subset_Ioc_right (by linarith)))
        (hint_F.mono_set (Ioc_subset_Ioc (by linarith) (by linarith)))]
      rw [ha3, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_F.mono_set (Ioc_subset_Ioc_right (by linarith)))
        (hint_F.mono_set (Ioc_subset_Ioc (by linarith) (by linarith)))]
    -- Apply pos_subinterval_lb on each of the 4 subintervals
    have hlb1 := pos_subinterval_lb hne hsq hev hN29 hN97 (v₁ := 1) (v₂ := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hlb2 := pos_subinterval_lb hne hsq hev hN29 hN97 (v₁ := 3 / 2) (v₂ := 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hlb3 := pos_subinterval_lb hne hsq hev hN29 hN97 (v₁ := 2) (v₂ := 3)
      (by norm_num) (by norm_num) (by norm_num)
    have hlb4 := pos_subinterval_lb hne hsq hev hN29 hN97 (v₁ := 3) (v₂ := 5)
      (by norm_num) (by norm_num) (by norm_num)
    -- Apply monotonicity in N from 29 to N on each term
    have hN_split : c ^ (1 / 4 : ℝ) = √(N : ℝ) * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ))) := by
      dsimp [c]
      rw [Real.div_rpow hN.le Real.pi_pos.le, Real.sqrt_eq_rpow, div_eq_mul_inv,
        ← Real.rpow_neg Real.pi_pos.le, ← mul_assoc, ← Real.rpow_add hN]
      congr 2; norm_num
    have hmono_term : ∀ v : ℝ, 1 ≤ v → v ≤ 5 →
        (29 : ℝ) ^ (-(1 / 4 : ℝ)) *
          (v ^ (-(3 / 4 : ℝ)) * (((Real.log (29 / Real.pi) + Real.log v) / 2) ^ 2 - 1) *
            ((Real.log (29 / Real.pi) + Real.log v) / 2) ^ 2) ≤
        (N : ℝ) ^ (-(1 / 4 : ℝ)) *
          (v ^ (-(3 / 4 : ℝ)) * (((Real.log ((N : ℝ) / Real.pi) + Real.log v) / 2) ^ 2 - 1) *
            ((Real.log ((N : ℝ) / Real.pi) + Real.log v) / 2) ^ 2) := by
      intro v hv1 hv5
      have hm := h_mono_in_N hv1 hv5 ⟨le_rfl, by norm_num⟩ ⟨hN29', hN97'⟩ hN29'
      have hvp : 0 ≤ v ^ (-(3 / 4 : ℝ)) := (Real.rpow_pos_of_pos (by linarith) _).le
      have hmul := mul_le_mul_of_nonneg_left hm hvp
      linarith
    have hm1 := mul_le_mul_of_nonneg_right (hmono_term 1 (by norm_num) (by norm_num))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num : -(3 / 2 : ℝ) ≤ -1)))
    have hm2 := mul_le_mul_of_nonneg_right (hmono_term (3 / 2) (by norm_num) (by norm_num))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num : -(2 : ℝ) ≤ -(3 / 2))))
    have hm3 := mul_le_mul_of_nonneg_right (hmono_term 2 (by norm_num) (by norm_num))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num : -(3 : ℝ) ≤ -2)))
    have hm4 := mul_le_mul_of_nonneg_right (hmono_term 3 (by norm_num) (by norm_num))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num : -(5 : ℝ) ≤ -3)))
    have hnum := numerical_N29_inequality
    dsimp only at hnum
    have hsqrt_nn : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
    have hpi_nn : 0 ≤ Real.pi ^ (-(1 / 4 : ℝ)) := (Real.rpow_pos_of_pos Real.pi_pos _).le
    have hpref_nn : 0 ≤ √(N : ℝ) * Real.pi ^ (-(1 / 4 : ℝ)) * (949 / 1000 : ℝ) := by positivity
    have hsum_mono := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hm1 hm2) hm3) hm4) hpref_nn
    have hnum_scaled := mul_le_mul_of_nonneg_right hnum hsqrt_nn
    have hlhs_eq : √(N : ℝ) * Real.pi ^ (-(1 / 4 : ℝ)) * (949 / 1000 : ℝ) *
        ((29 : ℝ) ^ (-(1 / 4 : ℝ)) *
            (1 ^ (-(3 / 4 : ℝ)) * (((Real.log (29 / Real.pi) + Real.log 1) / 2) ^ 2 - 1) *
              ((Real.log (29 / Real.pi) + Real.log 1) / 2) ^ 2) *
            (Real.exp (-1) - Real.exp (-(3 / 2))) +
          (29 : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((3 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) * (((Real.log (29 / Real.pi) + Real.log (3 / 2)) / 2) ^ 2 - 1) *
              ((Real.log (29 / Real.pi) + Real.log (3 / 2)) / 2) ^ 2) *
            (Real.exp (-(3 / 2)) - Real.exp (-2)) +
          (29 : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * (((Real.log (29 / Real.pi) + Real.log 2) / 2) ^ 2 - 1) *
              ((Real.log (29 / Real.pi) + Real.log 2) / 2) ^ 2) *
            (Real.exp (-2) - Real.exp (-3)) +
          (29 : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((3 : ℝ) ^ (-(3 / 4 : ℝ)) * (((Real.log (29 / Real.pi) + Real.log 3) / 2) ^ 2 - 1) *
              ((Real.log (29 / Real.pi) + Real.log 3) / 2) ^ 2) *
            (Real.exp (-3) - Real.exp (-5))) =
        (29 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ)) * (949 / 1000 : ℝ) *
          (1 ^ (-(3 / 4 : ℝ)) * (((Real.log (29 / Real.pi) + Real.log 1) / 2) ^ 2 - 1) *
            ((Real.log (29 / Real.pi) + Real.log 1) / 2) ^ 2 * (Real.exp (-1) - Real.exp (-(3 / 2))) +
          (3 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) * (((Real.log (29 / Real.pi) + Real.log (3 / 2)) / 2) ^ 2 - 1) *
            ((Real.log (29 / Real.pi) + Real.log (3 / 2)) / 2) ^ 2 * (Real.exp (-(3 / 2)) - Real.exp (-2)) +
          (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (((Real.log (29 / Real.pi) + Real.log 2) / 2) ^ 2 - 1) *
            ((Real.log (29 / Real.pi) + Real.log 2) / 2) ^ 2 * (Real.exp (-2) - Real.exp (-3)) +
          (3 : ℝ) ^ (-(3 / 4 : ℝ)) * (((Real.log (29 / Real.pi) + Real.log 3) / 2) ^ 2 - 1) *
            ((Real.log (29 / Real.pi) + Real.log 3) / 2) ^ 2 * (Real.exp (-3) - Real.exp (-5))) *
          √(N : ℝ) := by ring
    have hrhs_eq : √(N : ℝ) * Real.pi ^ (-(1 / 4 : ℝ)) * (949 / 1000 : ℝ) *
        ((N : ℝ) ^ (-(1 / 4 : ℝ)) *
            (1 ^ (-(3 / 4 : ℝ)) * (((Real.log ((N : ℝ) / Real.pi) + Real.log 1) / 2) ^ 2 - 1) *
              ((Real.log ((N : ℝ) / Real.pi) + Real.log 1) / 2) ^ 2) *
            (Real.exp (-1) - Real.exp (-(3 / 2))) +
          (N : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((3 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) * (((Real.log ((N : ℝ) / Real.pi) + Real.log (3 / 2)) / 2) ^ 2 - 1) *
              ((Real.log ((N : ℝ) / Real.pi) + Real.log (3 / 2)) / 2) ^ 2) *
            (Real.exp (-(3 / 2)) - Real.exp (-2)) +
          (N : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * (((Real.log ((N : ℝ) / Real.pi) + Real.log 2) / 2) ^ 2 - 1) *
              ((Real.log ((N : ℝ) / Real.pi) + Real.log 2) / 2) ^ 2) *
            (Real.exp (-2) - Real.exp (-3)) +
          (N : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((3 : ℝ) ^ (-(3 / 4 : ℝ)) * (((Real.log ((N : ℝ) / Real.pi) + Real.log 3) / 2) ^ 2 - 1) *
              ((Real.log ((N : ℝ) / Real.pi) + Real.log 3) / 2) ^ 2) *
            (Real.exp (-3) - Real.exp (-5))) =
        c ^ (1 / 4 : ℝ) * (949 / 1000 : ℝ) *
          (1 ^ (-(3 / 4 : ℝ)) * (((Real.log ((N : ℝ) / Real.pi) + Real.log 1) / 2) ^ 2 - 1) *
            ((Real.log ((N : ℝ) / Real.pi) + Real.log 1) / 2) ^ 2) *
          (Real.exp (-1) - Real.exp (-(3 / 2))) +
        c ^ (1 / 4 : ℝ) * (949 / 1000 : ℝ) *
          ((3 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) * (((Real.log ((N : ℝ) / Real.pi) + Real.log (3 / 2)) / 2) ^ 2 - 1) *
            ((Real.log ((N : ℝ) / Real.pi) + Real.log (3 / 2)) / 2) ^ 2) *
          (Real.exp (-(3 / 2)) - Real.exp (-2)) +
        c ^ (1 / 4 : ℝ) * (949 / 1000 : ℝ) *
          ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * (((Real.log ((N : ℝ) / Real.pi) + Real.log 2) / 2) ^ 2 - 1) *
            ((Real.log ((N : ℝ) / Real.pi) + Real.log 2) / 2) ^ 2) *
          (Real.exp (-2) - Real.exp (-3)) +
        c ^ (1 / 4 : ℝ) * (949 / 1000 : ℝ) *
          ((3 : ℝ) ^ (-(3 / 4 : ℝ)) * (((Real.log ((N : ℝ) / Real.pi) + Real.log 3) / 2) ^ 2 - 1) *
            ((Real.log ((N : ℝ) / Real.pi) + Real.log 3) / 2) ^ 2) *
          (Real.exp (-3) - Real.exp (-5)) := by
      rw [hN_split]; ring
    rw [hlhs_eq, hrhs_eq] at hsum_mono
    linarith [hnum_scaled, hsum_mono, hlb1, hlb2, hlb3, hlb4, hsplit4, hF_le_D, hstep1]
  linarith

end OMA.S_arxiv_2611_12152_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2611_12152_R1_H2_R1.H2 := by
  intro N hN χ hprim hne hsq hev hN97 hnot i j hij _hlt
  by_cases hN29 : 29 ≤ N
  · exact OMA.S_arxiv_2611_12152_R1_H2_R1_H2.moment_le_succ_of_29_le_97 hne hsq hev hN29 hN97 (by omega)
  · exfalso
    by_cases hN19 : N ≤ 19
    · apply hnot
      intro t ht
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      have hNle : (N : ℝ) ≤ 19 := by exact_mod_cast hN19
      have hx_ge : (3.1415 : ℝ) / 19 ≤ Real.pi * t / (N : ℝ) := by
        have hpi : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
        have hnum : (3.1415 : ℝ) ≤ Real.pi * t := by nlinarith
        exact (div_le_div_of_nonneg_left (by norm_num) hNpos hNle).trans
          (div_le_div_of_nonneg_right hnum hNpos.le)
      exact OMA.S_arxiv_2611_12152_R1_H2_R1_H2.theta_pos_of_x_ge_pi_div_19 hsq (by linarith) hx_ge
    · by_cases h2 : 2 ∣ N
      · exact hnot fun t ht ↦
          OMA.S_arxiv_2611_12152_R1_H2_R1_H2.theta_pos_of_two_dvd_le_28 hsq h2 (by omega) ht
      · by_cases h3 : 3 ∣ N
        · exact hnot fun t ht ↦
            OMA.S_arxiv_2611_12152_R1_H2_R1_H2.theta_pos_of_three_dvd_le_27 hsq h3 (by omega) ht
        · have hcases : N = 23 ∨ N = 25 := by omega
          rcases hcases with rfl | rfl
          · exact OMA.S_arxiv_2611_12152_R1_H2_R1_H2.no_nontrivial_even_quad_23 χ hne hsq hev
          · exact OMA.S_arxiv_2611_12152_R1_H2_R1_H2.no_primitive_quad_25 χ hprim hsq
