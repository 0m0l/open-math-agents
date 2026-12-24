import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Two-part decomposition of the Mellin zero-detection contour-shift bound `R2.H2.R2.H1.R1.H2.R1.H2` (same statement and proof as `R1.H1.R1.H3.R1.H2.R1`).

Decomposes `OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1.H2` into:
1. `H1`: Cahen-Mellin contour shift of the truncated damped Mollified Dirichlet polynomial
   of length `N = 2 ^ (Nat.log 2 ⌊T^(1/2) * (log T)^2⌋₊ + 1)` from `Re(w) = 2` to `Re(z + w) = 1/2`
   restricted to `|u| ≤ 2 * T`.
2. `H2`: Uniform vertical strip bound for `Gamma((1/2 - σ) + I * u)` on `σ ∈ [q, 1]` together
   with `o(1)` decay of the weighted tail integral over `(log T)^2 ≤ |u| ≤ 2 * T`.

In `main`, Moebius cancellation kills all terms `1 < n ≤ 2^j₀`, the dyadic detector hypothesis
bounds the blocks `2^j₀ < n ≤ N`, giving `2/5 ≤ ‖S_N(z)‖`, and `H1` + `H2` close the bound.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1

open Complex Filter Set MeasureTheory Asymptotics Finset
open scoped BigOperators Topology ArithmeticFunction.Moebius

private lemma continuous_mollifiedZeta_h2 (X : ℕ) :
    Continuous (fun t : ℝ =>
      ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) *
        (∑ d ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius d : ℂ) *
            (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))))‖) := by
  refine Continuous.norm (Continuous.mul ?_ ?_)
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    refine (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
  · refine continuous_finsetSum _ fun d hd => ?_
    have hd0 : (d : ℂ) ≠ 0 := by
      have hd1 := (Finset.mem_Icc.mp hd).1
      exact_mod_cast (by omega : d ≠ 0)
    exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hd0))

private lemma continuous_gamma_strip {σ : ℝ} (hσ1 : (1 / 2 : ℝ) < σ) (hσ2 : σ ≤ 1) :
    Continuous (fun u : ℝ => ‖Complex.Gamma ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))‖) := by
  refine Continuous.norm ?_
  refine continuous_iff_continuousAt.mpr fun u => ?_
  refine (Complex.differentiableAt_Gamma _ ?_).continuousAt.comp (by fun_prop)
  intro m hm
  have hre := congrArg Complex.re hm
  have hreL : ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ)).re = 1 / 2 - σ := by simp
  have hreR : (-(m : ℂ)).re = -(m : ℝ) := by simp
  rw [hreL, hreR] at hre
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rcases eq_or_lt_of_le hm0 with h0 | hpos
  · linarith
  · have hm1 : (1 : ℕ) ≤ m := by
      by_contra hlt
      have hmz : m = 0 := by omega
      subst hmz
      simp at hpos
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith

private lemma eventually_log_sq_le_two_self :
    ∀ᶠ T : ℝ in atTop, (Real.log T) ^ 2 ≤ 2 * T := by
  have hLittle := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hLittle.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with T hLog hT1
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hT1),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hLog
  calc
    (Real.log T) ^ 2 ≤ (T ^ (1 / 2 : ℝ)) ^ 2 := by
      exact pow_le_pow_left₀ (Real.log_nonneg hT1) hLog 2
    _ = T ^ ((1 / 2 : ℝ) * 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    _ = T := by norm_num
    _ ≤ 2 * T := by linarith

private lemma eventually_log_sq_le_rpow_quarter :
    ∀ᶠ T : ℝ in atTop, (Real.log T) ^ 2 ≤ T ^ (1 / 4 : ℝ) := by
  have hLittle := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)
  filter_upwards [hLittle.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with T hLog hT1
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hT1),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hLog
  calc
    (Real.log T) ^ 2 ≤ (T ^ (1 / 8 : ℝ)) ^ 2 := by
      exact pow_le_pow_left₀ (Real.log_nonneg hT1) hLog 2
    _ = T ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; norm_num

private lemma dyadic_biUnion_Ioc {j₀ j₁ : ℕ} (hj : j₀ ≤ j₁) :
    (Finset.Icc j₀ j₁).biUnion (fun j => Finset.Ioc (2 ^ j) (2 * 2 ^ j)) =
      Finset.Ioc (2 ^ j₀) (2 ^ (j₁ + 1)) := by
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨j, ⟨hj0, hj1⟩, hnlo, hnhi⟩
    have hpow0 : 2 ^ j₀ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj0
    have hpow1 : 2 * 2 ^ j ≤ 2 ^ (j₁ + 1) := by
      have : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
      rw [this]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hj1)
    exact ⟨lt_of_le_of_lt hpow0 hnlo, le_trans hnhi hpow1⟩
  · rintro ⟨hnlo, hnhi⟩
    let S := (Finset.Icc j₀ j₁).filter (fun j => 2 ^ j < n)
    have hSnon : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hj⟩, hnlo⟩⟩
    let j := S.max' hSnon
    have hjMem := Finset.mem_filter.mp (Finset.max'_mem S hSnon)
    have hjIcc := Finset.mem_Icc.mp hjMem.1
    refine ⟨j, hjIcc, hjMem.2, ?_⟩
    rcases eq_or_lt_of_le hjIcc.2 with hjeq | hjlt
    · rw [show 2 * 2 ^ j = 2 ^ (j + 1) by ring, show j = j₁ from hjeq]
      exact hnhi
    · have hnot : j + 1 ∉ S := fun hmem =>
        absurd (Finset.le_max' S (j + 1) hmem) (by omega)
      have hj1Icc : j + 1 ∈ Finset.Icc j₀ j₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle : n ≤ 2 ^ (j + 1) := by
        by_contra hgt
        push Not at hgt
        exact hnot (Finset.mem_filter.mpr ⟨hj1Icc, hgt⟩)
      simpa [pow_succ'] using hle

private lemma dyadic_pairwiseDisjoint (j₀ j₁ : ℕ) :
    (Finset.Icc j₀ j₁ : Set ℕ).PairwiseDisjoint (fun j => Finset.Ioc (2 ^ j) (2 * 2 ^ j)) := by
  intro i _ j _ hij
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro n hni hnj
  rw [Finset.mem_Ioc] at hni hnj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hpow : 2 * 2 ^ i ≤ 2 ^ j := by
      have : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ']
      rw [this]
      exact Nat.pow_le_pow_right (by norm_num) hlt
    omega
  · have hpow : 2 * 2 ^ j ≤ 2 ^ i := by
      have : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
      rw [this]
      exact Nat.pow_le_pow_right (by norm_num) hlt
    omega

private lemma sum_moebius_divisors_eq_zero {n : ℕ} (hn1 : 1 < n) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) = 0 := by
  have hZ : (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) = 0 := by
    have h1 := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h1
    simpa [ArithmeticFunction.one_apply, Nat.ne_of_gt hn1] using h1
  exact_mod_cast hZ

/-- Cahen-Mellin contour-shift bound onto `u ∈ [-2 * T, 2 * T]` on `Re(s) = 1/2`. -/
def H1 : Prop :=
  ∀ q : ℚ, 1 / 2 < q → q ≤ 7 / 10 →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ z : ℂ,
      riemannZeta z = 0 →
      (q : ℝ) ≤ z.re → z.re ≤ 1 →
      (2 : ℝ) ^ k < z.im → z.im ≤ (2 : ℝ) ^ (k + 1) →
      ‖∑ n ∈ Finset.Icc (1 : ℕ)
          (2 ^ (Nat.log 2 ⌊((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * (Real.log ((2 : ℝ) ^ k)) ^ 2⌋₊ + 1)),
        ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)),
          (ArithmeticFunction.moebius d : ℂ)) *
          (Real.exp (-(n : ℝ) / ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) : ℂ)) *
        (n : ℂ) ^ (-z)‖ ≤
        1 / 10 + C * ((2 : ℝ) ^ k) ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
          ∫ u in (-2 * (2 : ℝ) ^ k)..(2 * (2 : ℝ) ^ k),
            ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((z.im + u : ℝ) : ℂ)) *
              (∑ d ∈ Finset.Icc 1 ⌊2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)⌋₊,
                (ArithmeticFunction.moebius d : ℂ) *
                  (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * ((z.im + u : ℝ) : ℂ))))‖ *
              ‖Complex.Gamma ((1 / 2 : ℂ) - (z.re : ℂ) + Complex.I * (u : ℂ))‖

/-- Uniform vertical strip bound on `Gamma((1/2 - σ) + iu)` for `σ ∈ [q, 1]` and
exponentially small tail integral over `(log T)^2 ≤ |u| ≤ 2 * T`. -/
def H2 : Prop :=
  ∀ q : ℚ, 1 / 2 < q → q ≤ 7 / 10 →
    (∃ C : ℝ, 0 < C ∧ ∀ σ u : ℝ, (q : ℝ) ≤ σ → σ ≤ 1 →
      ‖Complex.Gamma ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))‖ ≤ C) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ σ γ : ℝ,
      (q : ℝ) ≤ σ → σ ≤ 1 →
      (2 : ℝ) ^ k < γ → γ ≤ (2 : ℝ) ^ (k + 1) →
      ((2 : ℝ) ^ k) ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
        ((∫ u in (-2 * (2 : ℝ) ^ k)..(-(Real.log ((2 : ℝ) ^ k)) ^ 2),
          ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((γ + u : ℝ) : ℂ)) *
            (∑ d ∈ Finset.Icc 1 ⌊2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)⌋₊,
              (ArithmeticFunction.moebius d : ℂ) *
                (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * ((γ + u : ℝ) : ℂ))))‖ *
            ‖Complex.Gamma ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))‖) +
        (∫ u in ((Real.log ((2 : ℝ) ^ k)) ^ 2)..(2 * (2 : ℝ) ^ k),
          ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((γ + u : ℝ) : ℂ)) *
            (∑ d ∈ Finset.Icc 1 ⌊2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)⌋₊,
              (ArithmeticFunction.moebius d : ℂ) *
                (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * ((γ + u : ℝ) : ℂ))))‖ *
            ‖Complex.Gamma ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))‖)) ≤ ε)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1.H2 := by
  intro hMellinShift hGammaTail q hqLo hqHi
  have hqLoR : (1 / 2 : ℝ) < (q : ℝ) := by simpa using (Rat.cast_lt (K := ℝ)).mpr hqLo
  have hqHiR : (q : ℝ) ≤ 7 / 10 := by simpa using (Rat.cast_le (K := ℝ)).mpr hqHi
  obtain ⟨C₁, hC₁, K₁, hShift⟩ := hMellinShift q hqLo hqHi
  obtain ⟨⟨C₂, hC₂, hGamUnif⟩, hTail⟩ := hGammaTail q hqLo hqHi
  obtain ⟨K₂, hTailBnd⟩ := hTail (1 / (10 * C₁)) (by positivity)
  obtain ⟨TLog2, hTLog2⟩ := eventually_atTop.mp eventually_log_sq_le_two_self
  obtain ⟨TLogQ, hTLogQ⟩ := eventually_atTop.mp eventually_log_sq_le_rpow_quarter
  let Tmin : ℝ := max (max TLog2 TLogQ) (Real.exp 4)
  obtain ⟨Kmin, hKmin⟩ := pow_unbounded_of_one_lt Tmin (by norm_num : (1 : ℝ) < 2)
  refine ⟨5 * C₁ * C₂, by positivity, max (max K₁ K₂) (max Kmin 100), fun k hk z hzZero hqz hz1 hzImLo hzImHi hBlocks => ?_⟩
  let T : ℝ := (2 : ℝ) ^ k
  have hk1 : K₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk2 : K₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hkMin : Kmin ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk100 : 100 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hTKmin : Tmin ≤ T := hKmin.le.trans (pow_le_pow_right₀ (by norm_num) hkMin)
  have hTTLog2 : TLog2 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hTKmin)
  have hTTLogQ : TLogQ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hTKmin)
  have hTExp4 : Real.exp 4 ≤ T := (le_max_right _ _).trans hTKmin
  have hLog4 : 4 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 4) hTExp4
  have hLogPos : 0 < Real.log T := by linarith
  have hT20 : (2 : ℝ) ^ 100 ≤ T := pow_le_pow_right₀ (by norm_num) hk100
  have hTpos : 0 < T := by positivity
  have hTone : 1 ≤ T := by linarith
  let L : ℝ := (Real.log T) ^ 2
  have hL2T : L ≤ 2 * T := hTLog2 T hTTLog2
  have hLQ : L ≤ T ^ (1 / 4 : ℝ) := hTLogQ T hTTLogQ
  have hT50 : T ^ (1 / 2 : ℝ) ≥ 2 ^ 50 := by
    have hpow : (2 : ℝ) ^ 50 = ((2 : ℝ) ^ 100) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; norm_num
    rw [hpow]
    exact Real.rpow_le_rpow (by positivity) hT20 (by norm_num)
  have hT100 : 2 ≤ T ^ (1 / 100 : ℝ) := by
    have hpow : (2 : ℝ) = ((2 : ℝ) ^ 100) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow]
    exact Real.rpow_le_rpow (by positivity) hT20 (by norm_num)
  have hL1 : 1 ≤ L := by dsimp [L]; nlinarith
  have hYLPos : 1 ≤ T ^ (1 / 2 : ℝ) * L := by nlinarith
  let m : ℕ := ⌊T ^ (1 / 2 : ℝ) * L⌋₊
  have hm1 : 1 ≤ m := Nat.floor_pos.mpr hYLPos
  let j₁ : ℕ := Nat.log 2 m
  have hj1LeM : 2 ^ j₁ ≤ m := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hj1LeR : (2 : ℝ) ^ j₁ ≤ T ^ (1 / 2 : ℝ) * L := by
    have hmLe : (m : ℝ) ≤ T ^ (1 / 2 : ℝ) * L := Nat.floor_le (by positivity)
    exact le_trans (by exact_mod_cast hj1LeM) hmLe
  have hj1HiR : T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j₁ := by
    have hmLt : T ^ (1 / 2 : ℝ) * L < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmPow : m < 2 ^ (j₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hYLlt : T ^ (1 / 2 : ℝ) * L < (2 : ℝ) ^ (j₁ + 1) := by
      have hmPowR : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (j₁ + 1) := by exact_mod_cast hmPow
      linarith
    have hHalf : (2 : ℝ) * T ^ (1 / 100 : ℝ) ≤ T ^ (1 / 2 : ℝ) * L := by
      have h100le : T ^ (1 / 100 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hTone (by norm_num)
      have h16 : (16 : ℝ) ≤ L := by dsimp [L]; nlinarith
      nlinarith
    have hlt2 : (2 : ℝ) * T ^ (1 / 100 : ℝ) < (2 : ℝ) * (2 : ℝ) ^ j₁ := by
      calc
        (2 : ℝ) * T ^ (1 / 100 : ℝ) ≤ T ^ (1 / 2 : ℝ) * L := hHalf
        _ < (2 : ℝ) ^ (j₁ + 1) := hYLlt
        _ = 2 * (2 : ℝ) ^ j₁ := by rw [pow_succ']
    linarith
  let SJ := (Finset.range (j₁ + 1)).filter (fun j => T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j)
  have hSJnon : SJ.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hj1HiR⟩⟩
  let j₀ : ℕ := SJ.min' hSJnon
  have hj₀Mem := Finset.mem_filter.mp (Finset.min'_mem SJ hSJnon)
  have hj₀Le : j₀ ≤ j₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀Mem.1)
  have hj₀Lo : T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j₀ := hj₀Mem.2
  have hj₀Ne0 : j₀ ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hj₀Lo
    linarith
  have hj₀PrevNot : j₀ - 1 ∉ SJ := fun hmem =>
    absurd (Finset.min'_le SJ (j₀ - 1) hmem) (by omega)
  have hj₀PrevLt : (2 : ℝ) ^ (j₀ - 1) < T ^ (1 / 100 : ℝ) := by
    by_contra hge
    push Not at hge
    exact hj₀PrevNot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩)
  have hj₀Bound : (2 : ℝ) ^ j₀ < 2 * T ^ (1 / 100 : ℝ) := by
    have hpow : (2 : ℝ) ^ j₀ = 2 * (2 : ℝ) ^ (j₀ - 1) := by
      have : j₀ = (j₀ - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpow]
    linarith
  let detC : ℕ → ℂ := fun n =>
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
      (ArithmeticFunction.moebius d : ℂ)) *
      (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)
  let N : ℕ := 2 ^ (j₁ + 1)
  have h1leN : 1 ≤ N := Nat.one_le_pow _ _ (by norm_num)
  have hj0Pow1 : 1 ≤ 2 ^ j₀ := Nat.one_le_pow _ _ (by norm_num)
  have hIccSplit : Finset.Icc 1 N =
      Finset.Icc 1 (2 ^ j₀) ∪ (Finset.Icc j₀ j₁).biUnion (fun j => Finset.Ioc (2 ^ j) (2 * 2 ^ j)) := by
    rw [dyadic_biUnion_Ioc hj₀Le]
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · intro ⟨hn1, hnN⟩
      rcases le_or_gt n (2 ^ j₀) with hle | hgt
      · exact Or.inl ⟨hn1, hle⟩
      · exact Or.inr ⟨hgt, hnN⟩
    · rintro (⟨hn1, hle⟩ | ⟨hgt, hnN⟩)
      · exact ⟨hn1, le_trans hle (Nat.pow_le_pow_right (by norm_num) (by omega : j₀ ≤ j₁ + 1))⟩
      · exact ⟨by omega, hnN⟩
  have hDisjInit : Disjoint (Finset.Icc 1 (2 ^ j₀))
      ((Finset.Icc j₀ j₁).biUnion (fun j => Finset.Ioc (2 ^ j) (2 * 2 ^ j))) := by
    rw [dyadic_biUnion_Ioc hj₀Le, Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_Icc] at hn1
    rw [Finset.mem_Ioc] at hn2
    omega
  have hInitSplit : Finset.Icc 1 (2 ^ j₀) = insert 1 (Finset.Icc 2 (2 ^ j₀)) := by
    ext n
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hDet1 : detC 1 * (1 : ℂ) ^ (-z) = (Real.exp (-1 / T ^ (1 / 2 : ℝ)) : ℂ) := by
    have h1le : (1 : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ) := by linarith
    dsimp [detC]
    simp only [Nat.divisors_one, Finset.filter_singleton, if_pos h1le, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one,
      Complex.one_cpow, mul_one, neg_div]
  have hDetZero : ∀ n ∈ Finset.Icc 2 (2 ^ j₀), detC n * (n : ℂ) ^ (-z) = 0 := by
    intro n hn
    have hnIcc := Finset.mem_Icc.mp hn
    have hFilt : n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)) = n.divisors := by
      rw [Finset.filter_eq_self]
      intro d hd
      have hdn : d ≤ n := Nat.le_of_dvd (by omega : 0 < n) (Nat.dvd_of_mem_divisors hd)
      have hdR : (d : ℝ) ≤ (2 : ℝ) ^ j₀ := by exact_mod_cast le_trans hdn hnIcc.2
      exact le_trans hdR hj₀Bound.le
    dsimp [detC]
    rw [hFilt, sum_moebius_divisors_eq_zero hnIcc.1, zero_mul, zero_mul]
  have hSumEq :
      ∑ n ∈ Finset.Icc 1 N, detC n * (n : ℂ) ^ (-z) =
        (Real.exp (-1 / T ^ (1 / 2 : ℝ)) : ℂ) +
          ∑ j ∈ Finset.Icc j₀ j₁, ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), detC n * (n : ℂ) ^ (-z) := by
    rw [hIccSplit, Finset.sum_union hDisjInit, hInitSplit,
      Finset.sum_insert (by simp), Nat.cast_one, hDet1, Finset.sum_eq_zero hDetZero, add_zero,
      Finset.sum_biUnion (dyadic_pairwiseDisjoint j₀ j₁)]
  have hBlockSumNorm :
      ‖∑ j ∈ Finset.Icc j₀ j₁, ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), detC n * (n : ℂ) ^ (-z)‖ ≤
        1 / 2 := by
    have hEach : ∀ j ∈ Finset.Icc j₀ j₁,
        ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), detC n * (n : ℂ) ^ (-z)‖ ≤ 1 / (3 * Real.log T) := by
      intro j hj
      have hjIcc := Finset.mem_Icc.mp hj
      have hLo : T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j :=
        le_trans hj₀Lo (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hjIcc.1)
      have hHi : (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * L :=
        le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hjIcc.2) hj1LeR
      exact (hBlocks j hLo hHi).le
    have hCardLe : (Finset.Icc j₀ j₁).card ≤ j₁ + 1 := by
      rw [Nat.card_Icc]
      omega
    have hJ1Size : 2 * ((j₁ : ℝ) + 1) ≤ 3 * Real.log T := by
      have hPow34 : (2 : ℝ) ^ j₁ ≤ T ^ (3 / 4 : ℝ) := by
        have hMul : T ^ (1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) = T ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hTpos]
          congr 1; norm_num
        calc
          (2 : ℝ) ^ j₁ ≤ T ^ (1 / 2 : ℝ) * L := hj1LeR
          _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) := by
              exact mul_le_mul_of_nonneg_left hLQ (by positivity)
          _ = T ^ (3 / 4 : ℝ) := hMul
      have hLogPow : Real.log ((2 : ℝ) ^ j₁) ≤ Real.log (T ^ (3 / 4 : ℝ)) :=
        Real.log_le_log (by positivity) hPow34
      rw [Real.log_pow, Real.log_rpow hTpos] at hLogPow
      have hLog2 : (69 / 100 : ℝ) < Real.log 2 := by
        linarith [Real.log_two_gt_d9]
      have hj1Log : (j₁ : ℝ) * (69 / 100 : ℝ) ≤ (3 / 4 : ℝ) * Real.log T := by
        have hnonneg : (0 : ℝ) ≤ (j₁ : ℝ) := Nat.cast_nonneg _
        nlinarith
      nlinarith
    calc
      ‖∑ j ∈ Finset.Icc j₀ j₁, ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), detC n * (n : ℂ) ^ (-z)‖
          ≤ ∑ j ∈ Finset.Icc j₀ j₁, ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), detC n * (n : ℂ) ^ (-z)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc j₀ j₁, (1 / (3 * Real.log T)) := Finset.sum_le_sum hEach
      _ = ((Finset.Icc j₀ j₁).card : ℝ) * (1 / (3 * Real.log T)) := by simp
      _ ≤ ((j₁ : ℝ) + 1) * (1 / (3 * Real.log T)) := by
          gcongr
          exact_mod_cast hCardLe
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
  have hMainExp : (9 / 10 : ℝ) ≤ ‖(Real.exp (-1 / T ^ (1 / 2 : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    have h1 := Real.add_one_le_exp (-1 / T ^ (1 / 2 : ℝ))
    have hY16 : (16 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by linarith
    have hInv : -(1 / 16 : ℝ) ≤ -1 / T ^ (1 / 2 : ℝ) := by
      rw [neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by norm_num) hY16
    linarith
  have hLHS : (2 / 5 : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 N, detC n * (n : ℂ) ^ (-z)‖ := by
    rw [hSumEq]
    have hRev := norm_sub_norm_le
      (Real.exp (-1 / T ^ (1 / 2 : ℝ)) : ℂ)
      (-(∑ j ∈ Finset.Icc j₀ j₁, ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), detC n * (n : ℂ) ^ (-z)))
    rw [sub_neg_eq_add, norm_neg] at hRev
    linarith
  have hShiftZ := hShift k hk1 z hzZero hqz hz1 hzImLo hzImHi
  let F : ℝ → ℝ := fun t =>
    ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) *
      (∑ d ∈ Finset.Icc 1 ⌊2 * T ^ (1 / 100 : ℝ)⌋₊,
        (ArithmeticFunction.moebius d : ℂ) *
          (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))))‖
  let G : ℝ → ℝ := fun u =>
    ‖Complex.Gamma ((1 / 2 : ℂ) - (z.re : ℂ) + Complex.I * (u : ℂ))‖
  have hContFG : Continuous (fun u : ℝ => F (z.im + u) * G u) := by
    refine Continuous.mul ((continuous_mollifiedZeta_h2 _).comp (by fun_prop)) ?_
    exact continuous_gamma_strip (lt_of_lt_of_le hqLoR hqz) hz1
  have hIntMid : Continuous (fun u : ℝ => F (z.im + u)) :=
    (continuous_mollifiedZeta_h2 _).comp (by fun_prop)
  have hIntAll : IntervalIntegrable (fun u : ℝ => F (z.im + u) * G u) volume (-2 * T) (2 * T) :=
    hContFG.intervalIntegrable _ _
  have hInt1 : IntervalIntegrable (fun u : ℝ => F (z.im + u) * G u) volume (-2 * T) (-L) :=
    hContFG.intervalIntegrable _ _
  have hInt2 : IntervalIntegrable (fun u : ℝ => F (z.im + u) * G u) volume (-L) L :=
    hContFG.intervalIntegrable _ _
  have hInt3 : IntervalIntegrable (fun u : ℝ => F (z.im + u) * G u) volume L (2 * T) :=
    hContFG.intervalIntegrable _ _
  have hIntSplit1 :
      ∫ u in (-2 * T)..(2 * T), F (z.im + u) * G u =
        (∫ u in (-2 * T)..(-L), F (z.im + u) * G u) +
          (∫ u in (-L)..(2 * T), F (z.im + u) * G u) :=
    (intervalIntegral.integral_add_adjacent_intervals hInt1 (hContFG.intervalIntegrable _ _)).symm
  have hIntSplit2 :
      ∫ u in (-L)..(2 * T), F (z.im + u) * G u =
        (∫ u in (-L)..L, F (z.im + u) * G u) +
          (∫ u in L..(2 * T), F (z.im + u) * G u) :=
    (intervalIntegral.integral_add_adjacent_intervals hInt2 hInt3).symm
  have hIntMidBnd :
      ∫ u in (-L)..L, F (z.im + u) * G u ≤
        C₂ * ∫ u in (-L)..L, F (z.im + u) := by
    calc
      ∫ u in (-L)..L, F (z.im + u) * G u
          ≤ ∫ u in (-L)..L, C₂ * F (z.im + u) := by
            refine intervalIntegral.integral_mono_on (by linarith : -L ≤ L) hInt2
              (hIntMid.const_mul C₂ |>.intervalIntegrable _ _) fun u _ => ?_
            calc
              F (z.im + u) * G u ≤ F (z.im + u) * C₂ :=
                mul_le_mul_of_nonneg_left (hGamUnif z.re u hqz hz1) (norm_nonneg _)
              _ = C₂ * F (z.im + u) := mul_comm _ _
      _ = C₂ * ∫ u in (-L)..L, F (z.im + u) := intervalIntegral.integral_const_mul _ _
  have hChangeVar :
      ∫ u in (-L)..L, F (z.im + u) = ∫ t in (z.im - L)..(z.im + L), F t := by
    rw [intervalIntegral.integral_comp_add_left F z.im]
    ring_nf
  have hTailNow := hTailBnd k hk2 z.re z.im hqz hz1 hzImLo hzImHi
  have hShift' : (2 / 5 : ℝ) ≤
      1 / 10 + C₁ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
        ((∫ u in (-2 * T)..(-L), F (z.im + u) * G u) +
          (∫ u in L..(2 * T), F (z.im + u) * G u)) +
        C₁ * C₂ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
          ∫ t in (z.im - L)..(z.im + L), F t := by
    have hEqInt :
        ∫ u in (-2 * T)..(2 * T), F (z.im + u) * G u =
          ((∫ u in (-2 * T)..(-L), F (z.im + u) * G u) +
            (∫ u in L..(2 * T), F (z.im + u) * G u)) +
            ∫ u in (-L)..L, F (z.im + u) * G u := by
      rw [hIntSplit1, hIntSplit2]
      ring
    have hMainStep := hLHS.trans hShiftZ
    dsimp [F, G] at hEqInt hIntMidBnd hChangeVar
    rw [hEqInt] at hMainStep
    have hPosC : 0 ≤ C₁ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) := by positivity
    calc
      (2 / 5 : ℝ) ≤
          1 / 10 + C₁ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
            (((∫ u in (-2 * T)..(-L), F (z.im + u) * G u) +
              (∫ u in L..(2 * T), F (z.im + u) * G u)) +
              ∫ u in (-L)..L, F (z.im + u) * G u) := hMainStep
      _ ≤ 1 / 10 + C₁ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
            (((∫ u in (-2 * T)..(-L), F (z.im + u) * G u) +
              (∫ u in L..(2 * T), F (z.im + u) * G u)) +
              C₂ * ∫ u in (-L)..L, F (z.im + u)) := by
            gcongr
      _ = 1 / 10 + C₁ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
            ((∫ u in (-2 * T)..(-L), F (z.im + u) * G u) +
              (∫ u in L..(2 * T), F (z.im + u) * G u)) +
            C₁ * C₂ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
              ∫ u in (-L)..L, F (z.im + u) := by ring
      _ = _ := by rw [hChangeVar]
  have hTailMul :
      C₁ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
        ((∫ u in (-2 * T)..(-L), F (z.im + u) * G u) +
          (∫ u in L..(2 * T), F (z.im + u) * G u)) ≤ 1 / 10 := by
    calc
      C₁ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
          ((∫ u in (-2 * T)..(-L), F (z.im + u) * G u) +
            (∫ u in L..(2 * T), F (z.im + u) * G u))
          ≤ C₁ * (1 / (10 * C₁)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hTailNow hC₁.le
      _ = 1 / 10 := by
            field_simp [hC₁.ne']
  have hFifth :
      1 / 5 ≤ C₁ * C₂ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
        ∫ t in (z.im - L)..(z.im + L), F t := by
    linarith
  have hScaled :
      (5 : ℝ) * (1 / 5) ≤ 5 * (C₁ * C₂ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
        ∫ t in (z.im - L)..(z.im + L), F t) := by
    linarith
  have hFin : (1 : ℝ) ≤ (5 * C₁ * C₂) * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
      ∫ t in (z.im - L)..(z.im + L), F t := by
    linarith
  exact hFin

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1
