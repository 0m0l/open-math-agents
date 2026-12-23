import OMAReductions.R_mo_297054_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Reduction of Krzyz conjecture at `n = 5` (`mo-297054.R1.H1.R1.H2`) to Schur parameters

This file reduces the fifth-coefficient Krzyz inequality `|f^(5)(0)/5!| ≤ 2/e` for holomorphic
nonvanishing functions `f : 𝔻 → 𝔻 \ {0}` to a purely algebraic inequality in the real parameter
`t = -Re(log f(0)) > 0` and the first four Schur parameters `(y0, y1, y2, y3)` with `0 ≤ y0 ≤ 1`
and `‖y1‖, ‖y2‖, ‖y3‖ ≤ 1`.

All complex analysis is proved here:
- Reduction from `‖f 0‖ ≤ 1` to `‖f 0‖ < 1` by radial scaling `r • f`, `r → 1⁻`.
- Rotation `z ↦ u * z` (`‖u‖ = 1`) making `G 0 = ‖G 0‖ ∈ [0, 1]` real and nonnegative.
- Exact 5th-order Taylor expansion of `f = exp L` with `L - a = z G (L - a + σ)` (`σ = -2t`).
- Four-step Schur algorithm on `r • G` (`0 < r < 1`) keeping all intermediate disks strictly inside
  the unit disk (`r ↦ 2r / (1 + r^2) < 1`), exact elimination of the fifth Schur parameter `y4`,
  and passage to the limit `r → 1⁻`.

What remains:
- `H1`: the exterior `t`-range (`t ≤ 11/10 ∨ 4 ≤ t`), where moduli-dominant bounds suffice.
- `H2`: the compact multiphase core (`11/10 < t ∧ t < 4`), corresponding to Samaris (2003).
-/

namespace OMA.R_mo_297054_R1_H1_R1_H2_R1

open Metric Complex
open OMA.R_mo_297054_R1 (holo_log mobius_le)
open OMA.R_mo_297054_R1_H1_R1 (lim_one)

/-- Exterior `t`-range (`t ≤ 11/10` or `4 ≤ t`) of the 4-parameter Schur bound for `n = 5`. -/
def H1 : Prop :=
  ∀ (t y0 : ℝ) (y1 y2 y3 : ℂ), 0 < t → (t ≤ 11 / 10 ∨ 4 ≤ t) →
    0 ≤ y0 → y0 ≤ 1 → ‖y1‖ ≤ 1 → ‖y2‖ ≤ 1 → ‖y3‖ ≤ 1 →
    let s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
    let s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
    let s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
    let c0 : ℂ := (y0 : ℂ)
    let c1 : ℂ := starRingEnd ℂ y1
    let c2 : ℂ := starRingEnd ℂ y2
    let h2_1 := s2 * y3
    let h2_2 := -(c2 * y3 * h2_1)
    let h1_1 := s1 * y2
    let h1_2 := s1 * h2_1 - c1 * y2 * h1_1
    let h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
    let g0 : ℂ := (y0 : ℂ)
    let g1 := s0 * y1
    let g2 := s0 * h1_1 - c0 * y1 * g1
    let g3 := s0 * h1_2 - c0 * (y1 * g2 + h1_1 * g1)
    let g4 := s0 * h1_3 - c0 * (y1 * g3 + h1_1 * g2 + h1_2 * g1)
    let S := g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5
    t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S‖) ≤
      Real.exp (t - 1)

/-- Compact multiphase core (`11/10 < t < 4`) of the 4-parameter Schur bound for `n = 5`. -/
def H2 : Prop :=
  ∀ (t y0 : ℝ) (y1 y2 y3 : ℂ), 11 / 10 < t → t < 4 →
    0 ≤ y0 → y0 ≤ 1 → ‖y1‖ ≤ 1 → ‖y2‖ ≤ 1 → ‖y3‖ ≤ 1 →
    let s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
    let s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
    let s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
    let c0 : ℂ := (y0 : ℂ)
    let c1 : ℂ := starRingEnd ℂ y1
    let c2 : ℂ := starRingEnd ℂ y2
    let h2_1 := s2 * y3
    let h2_2 := -(c2 * y3 * h2_1)
    let h1_1 := s1 * y2
    let h1_2 := s1 * h2_1 - c1 * y2 * h1_1
    let h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
    let g0 : ℂ := (y0 : ℂ)
    let g1 := s0 * y1
    let g2 := s0 * h1_1 - c0 * y1 * g1
    let g3 := s0 * h1_2 - c0 * (y1 * g2 + h1_1 * g1)
    let g4 := s0 * h1_3 - c0 * (y1 * g3 + h1_1 * g2 + h1_2 * g1)
    let S := g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5
    t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S‖) ≤
      Real.exp (t - 1)

section Helpers

private lemma contDiffAt_of_diffOn {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1)) (n : ℕ) :
    ContDiffAt ℂ n u 0 :=
  ((hu.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)).contDiffAt.of_le le_top

private lemma eqOn_iteratedDeriv {u v : ℂ → ℂ} (h : Set.EqOn u v (ball (0 : ℂ) 1)) (n : ℕ) :
    iteratedDeriv n u 0 = iteratedDeriv n v 0 := by
  have hev : u =ᶠ[nhds (0 : ℂ)] v :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds (mem_ball_self one_pos), h⟩
  exact hev.iteratedDeriv_eq n

private lemma iteratedDeriv_const_pos (c : ℂ) : ∀ n : ℕ, 0 < n →
    iteratedDeriv n (fun _ : ℂ => c) 0 = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iteratedDeriv_succ']
  have hd : deriv (fun _ : ℂ => c) = fun _ => (0 : ℂ) := by ext z; exact deriv_const z c
  rw [hd]
  clear hn
  induction k with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have h0 : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) := by ext z; exact deriv_const z 0
    rw [h0]
    exact ih

private lemma iteratedDeriv_sub_const_pos (f : ℂ → ℂ) (c : ℂ) (k : ℕ) :
    iteratedDeriv (k + 1) (fun z => f z - c) 0 = iteratedDeriv (k + 1) f 0 := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have hd : deriv (fun z => f z - c) = deriv f := by ext z; exact deriv_sub_const c
  rw [hd]

private lemma iteratedDeriv_add_const_pos (f : ℂ → ℂ) (c : ℂ) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (fun z => f z + c) 0 = iteratedDeriv n f 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have hd : deriv (fun z => f z + c) = deriv f := by ext z; exact deriv_add_const c
  rw [hd]

private lemma taylor_mul {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1))
    (hv : DifferentiableOn ℂ v (ball 0 1)) (n : ℕ) :
    iteratedDeriv n (fun z => u z * v z) 0 / (n.factorial : ℂ) =
      ∑ i ∈ Finset.range (n + 1),
        (iteratedDeriv i u 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (n - i) v 0 / ((n - i).factorial : ℂ)) := by
  change iteratedDeriv n (u * v) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul (contDiffAt_of_diffOn hu n) (contDiffAt_of_diffOn hv n), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcho : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hfni : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - i)
  field_simp [hfn, hfi, hfni]
  linear_combination iteratedDeriv i u 0 * iteratedDeriv (n - i) v 0 * hcho

private lemma taylor_z_mul {u v : ℂ → ℂ} (hv : DifferentiableOn ℂ v (ball 0 1))
    (h : Set.EqOn u (fun z => z * v z) (ball (0 : ℂ) 1)) (n : ℕ) :
    iteratedDeriv (n + 1) u 0 / ((n + 1).factorial : ℂ) =
      iteratedDeriv n v 0 / (n.factorial : ℂ) := by
  rw [eqOn_iteratedDeriv h (n + 1)]
  have hid : DifferentiableOn ℂ (fun z : ℂ => z) (ball 0 1) := differentiableOn_id
  rw [taylor_mul hid hv (n + 1)]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : iteratedDeriv 0 (fun z : ℂ => z) 0 = 0 := by simp
  have h1 : iteratedDeriv 1 (fun z : ℂ => z) 0 = 1 := by simp [iteratedDeriv_one]
  have hge2 : ∀ k : ℕ, iteratedDeriv (k + 2) (fun z : ℂ => z) 0 = 0 := by
    intro k
    rw [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ']
    have hd : deriv (fun z : ℂ => z) = fun _ => (1 : ℂ) := by ext z; simp
    rw [hd]
    exact iteratedDeriv_const_pos 1 (k + 1) (Nat.succ_pos k)
  have hrest : ∑ x ∈ Finset.range n,
      (iteratedDeriv (x + 1 + 1) (fun z : ℂ => z) 0 / ((x + 1 + 1).factorial : ℂ)) *
        (iteratedDeriv (n + 1 - (x + 1 + 1)) v 0 / ((n + 1 - (x + 1 + 1)).factorial : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [show x + 1 + 1 = x + 2 by omega, hge2 x]
    simp
  rw [hrest, h0, h1]
  simp

private lemma mob_strict_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {c w : ℂ}
    (hc : ‖c‖ ≤ r) (hw : ‖w‖ ≤ r) :
    1 - starRingEnd ℂ c * w ≠ 0 ∧
      ‖(w - c) / (1 - starRingEnd ℂ c * w)‖ ≤ 2 * r / (1 + r ^ 2) := by
  have hcw : ‖starRingEnd ℂ c * w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg c, norm_nonneg w]
  have hne : 1 - starRingEnd ℂ c * w ≠ 0 := by
    intro h
    have : (1 : ℂ) = starRingEnd ℂ c * w := sub_eq_zero.mp h
    have := congrArg norm this
    simp only [norm_one] at this
    linarith
  refine ⟨hne, ?_⟩
  rw [norm_div]
  have hden_pos : 0 < ‖1 - starRingEnd ℂ c * w‖ := norm_pos_iff.mpr hne
  have hR_pos : 0 < 1 + r ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_pos hR_pos]
  have hsq : ‖1 - starRingEnd ℂ c * w‖ ^ 2 - ‖w - c‖ ^ 2 =
      (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hden_le : ‖1 - starRingEnd ℂ c * w‖ ≤ 1 + r ^ 2 := by
    calc ‖1 - starRingEnd ℂ c * w‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ c * w‖ := norm_sub_le _ _
      _ = 1 + ‖c‖ * ‖w‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
      _ ≤ 1 + r ^ 2 := by nlinarith [norm_nonneg c, norm_nonneg w]
  have hprod : (1 - r ^ 2) ^ 2 ≤ (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    have h1 : 1 - r ^ 2 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
    have h2 : 1 - r ^ 2 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith
    nlinarith
  have hmain : (1 + r ^ 2) ^ 2 * ‖w - c‖ ^ 2 ≤ (2 * r) ^ 2 * ‖1 - starRingEnd ℂ c * w‖ ^ 2 := by
    have hden_sq : ‖1 - starRingEnd ℂ c * w‖ ^ 2 ≤ (1 + r ^ 2) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le hden_le 2
    nlinarith
  have hlhs : 0 ≤ ‖w - c‖ * (1 + r ^ 2) := by positivity
  have hrhs : 0 ≤ 2 * r * ‖1 - starRingEnd ℂ c * w‖ := by positivity
  nlinarith [sq_nonneg (‖w - c‖ * (1 + r ^ 2) - 2 * r * ‖1 - starRingEnd ℂ c * w‖)]

/-- One step of the Schur algorithm on a strictly bounded holomorphic function on the unit disk. -/
private lemma schur_step (H : ℂ → ℂ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hHb : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ r) :
    ∃ H' : ℂ → ℂ, DifferentiableOn ℂ H' (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖H' z‖ ≤ 2 * r / (1 + r ^ 2)) ∧
      Set.EqOn (fun z => H z - H 0)
        (fun z => z * (H' z * (1 - starRingEnd ℂ (H 0) * H z))) (ball (0 : ℂ) 1) := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  set y := H 0
  have hy : ‖y‖ ≤ r := hHb 0 m0
  set R : ℝ := 2 * r / (1 + r ^ 2)
  set M : ℂ → ℂ := fun z => (H z - y) / (1 - starRingEnd ℂ y * H z)
  have hne : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ y * H z ≠ 0 :=
    fun z hz => (mob_strict_bound hr0 hr1 hy (hHb z hz)).1
  have hMd : DifferentiableOn ℂ M (ball 0 1) :=
    (hH.sub_const y).div ((differentiableOn_const 1).sub ((differentiableOn_const _).mul hH)) hne
  have hM0 : M 0 = 0 := by simp [M, y]
  have hmaps : Set.MapsTo M (ball 0 1) (closedBall (M 0) R) := by
    intro z hz
    rw [hM0, mem_closedBall, dist_zero_right]
    exact (mob_strict_bound hr0 hr1 hy (hHb z hz)).2
  refine ⟨dslope M 0, (Complex.differentiableOn_dslope hD).2 hMd, ?_, ?_⟩
  · intro z hz
    have h := Complex.norm_dslope_le_div_of_mapsTo_ball hMd hmaps hz
    simpa using h
  · intro z hz
    have hsub := sub_smul_dslope M 0 z
    rw [hM0, sub_zero, sub_zero, smul_eq_mul] at hsub
    have hmz : M z = z * dslope M 0 z := hsub.symm
    have hmul := congrArg (fun w => w * (1 - starRingEnd ℂ y * H z)) hmz
    dsimp only [M] at hmul
    rw [div_mul_cancel₀ _ (hne z hz)] at hmul
    dsimp only
    rw [hmul]
    ring

private lemma schur_taylor_step {H H' : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hH' : DifferentiableOn ℂ H' (ball 0 1))
    (hid : Set.EqOn (fun z => H z - H 0)
      (fun z => z * (H' z * (1 - starRingEnd ℂ (H 0) * H z))) (ball (0 : ℂ) 1))
    (k : ℕ) :
    iteratedDeriv (k + 1) H 0 / ((k + 1).factorial : ℂ) =
      (((1 - ‖H 0‖ ^ 2 : ℝ) : ℂ)) * (iteratedDeriv k H' 0 / (k.factorial : ℂ)) -
        starRingEnd ℂ (H 0) * ∑ i ∈ Finset.range k,
          (iteratedDeriv i H' 0 / (i.factorial : ℂ)) *
            (iteratedDeriv (k - i) H 0 / ((k - i).factorial : ℂ)) := by
  have hsub : iteratedDeriv (k + 1) (fun z => H z - H 0) 0 = iteratedDeriv (k + 1) H 0 :=
    iteratedDeriv_sub_const_pos H (H 0) k
  have hQ : DifferentiableOn ℂ (fun z => 1 - starRingEnd ℂ (H 0) * H z) (ball 0 1) :=
    (differentiableOn_const 1).sub ((differentiableOn_const _).mul hH)
  have hPQ : DifferentiableOn ℂ (fun z => H' z * (1 - starRingEnd ℂ (H 0) * H z)) (ball 0 1) :=
    hH'.mul hQ
  have h1 := taylor_z_mul hPQ hid k
  rw [hsub] at h1
  rw [h1, taylor_mul hH' hQ k, Finset.sum_range_succ]
  have hQ0 : iteratedDeriv 0 (fun z => 1 - starRingEnd ℂ (H 0) * H z) 0 =
      ((1 - ‖H 0‖ ^ 2 : ℝ) : ℂ) := by
    simp only [iteratedDeriv_zero]
    rw [Complex.conj_mul']
    push_cast; ring
  have hQpos : ∀ m : ℕ, 0 < m →
      iteratedDeriv m (fun z => 1 - starRingEnd ℂ (H 0) * H z) 0 =
        -starRingEnd ℂ (H 0) * iteratedDeriv m H 0 := by
    intro m hm
    have hconst : iteratedDeriv m (fun _ : ℂ => (1 : ℂ)) 0 = 0 :=
      iteratedDeriv_const_pos 1 m hm
    change iteratedDeriv m ((fun _ : ℂ => (1 : ℂ)) - (fun z => starRingEnd ℂ (H 0) * H z)) 0 = _
    rw [iteratedDeriv_sub (contDiffAt_const (c := (1 : ℂ)))
      ((contDiffAt_const (c := starRingEnd ℂ (H 0))).mul (contDiffAt_of_diffOn hH m))]
    rw [hconst, zero_sub, iteratedDeriv_const_mul_field (starRingEnd ℂ (H 0)) H]
    ring
  have hsum : ∑ i ∈ Finset.range k,
      (iteratedDeriv i H' 0 / (i.factorial : ℂ)) *
        (iteratedDeriv (k - i) (fun z => 1 - starRingEnd ℂ (H 0) * H z) 0 /
          ((k - i).factorial : ℂ)) =
      -(starRingEnd ℂ (H 0) * ∑ i ∈ Finset.range k,
        (iteratedDeriv i H' 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (k - i) H 0 / ((k - i).factorial : ℂ))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [hQpos (k - i) (by omega)]
    ring
  rw [hsum, Nat.sub_self, hQ0]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one]
  ring

private lemma radius_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < 2 * r / (1 + r ^ 2) ∧ 2 * r / (1 + r ^ 2) < 1 := by
  have hden : 0 < 1 + r ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hden]
  nlinarith [sq_nonneg (1 - r)]

/-- Four-step Schur bound for a strictly bounded holomorphic function `H0` with real nonnegative `H0 0`. -/
private lemma schur_four_bound (h1 : H1) (h2 : H2) (t r : ℝ) (ht0 : 0 < t) (hr0 : 0 < r) (hr1 : r < 1)
    (H0 : ℂ → ℂ) (hH0d : DifferentiableOn ℂ H0 (ball 0 1))
    (hH0b : ∀ z ∈ ball (0 : ℂ) 1, ‖H0 z‖ ≤ r)
    (y0 : ℝ) (hy0_nonneg : 0 ≤ y0) (hy0_eq : H0 0 = (y0 : ℂ)) :
    let g0 := iteratedDeriv 0 H0 0 / (Nat.factorial 0 : ℂ)
    let g1 := iteratedDeriv 1 H0 0 / (Nat.factorial 1 : ℂ)
    let g2 := iteratedDeriv 2 H0 0 / (Nat.factorial 2 : ℂ)
    let g3 := iteratedDeriv 3 H0 0 / (Nat.factorial 3 : ℂ)
    let g4 := iteratedDeriv 4 H0 0 / (Nat.factorial 4 : ℂ)
    t * ‖g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5‖ ≤
      Real.exp (t - 1) := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨H1', hH1d, hH1b, hid0⟩ := schur_step H0 r hr0 hr1 hH0d hH0b
  obtain ⟨hr10, hr11⟩ := radius_lt_one hr0 hr1
  obtain ⟨H2', hH2d, hH2b, hid1⟩ := schur_step H1' _ hr10 hr11 hH1d hH1b
  obtain ⟨hr20, hr21⟩ := radius_lt_one hr10 hr11
  obtain ⟨H3', hH3d, hH3b, hid2⟩ := schur_step H2' _ hr20 hr21 hH2d hH2b
  obtain ⟨hr30, hr31⟩ := radius_lt_one hr20 hr21
  obtain ⟨H4', hH4d, hH4b, hid3⟩ := schur_step H3' _ hr30 hr31 hH3d hH3b
  obtain ⟨_, hr41⟩ := radius_lt_one hr30 hr31
  have hy0_le : y0 ≤ 1 := by
    have : ‖H0 0‖ ≤ r := hH0b 0 m0
    rw [hy0_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0_nonneg] at this
    linarith
  set y1 := H1' 0
  set y2 := H2' 0
  set y3 := H3' 0
  set y4 := H4' 0
  have hy1_le : ‖y1‖ ≤ 1 := (hH1b 0 m0).trans hr11.le
  have hy2_le : ‖y2‖ ≤ 1 := (hH2b 0 m0).trans hr21.le
  have hy3_le : ‖y3‖ ≤ 1 := (hH3b 0 m0).trans hr31.le
  have hy4_le : ‖y4‖ ≤ 1 := (hH4b 0 m0).trans hr41.le
  have hH0_norm : ‖H0 0‖ = y0 := by
    rw [hy0_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0_nonneg]
  have hH0_conj : starRingEnd ℂ (H0 0) = (y0 : ℂ) := by
    rw [hy0_eq, Complex.conj_ofReal]
  set g0 := iteratedDeriv 0 H0 0 / (Nat.factorial 0 : ℂ)
  set g1 := iteratedDeriv 1 H0 0 / (Nat.factorial 1 : ℂ)
  set g2 := iteratedDeriv 2 H0 0 / (Nat.factorial 2 : ℂ)
  set g3 := iteratedDeriv 3 H0 0 / (Nat.factorial 3 : ℂ)
  set g4 := iteratedDeriv 4 H0 0 / (Nat.factorial 4 : ℂ)
  set s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
  set s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
  set s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
  set s3 : ℂ := ((1 - ‖y3‖ ^ 2 : ℝ) : ℂ)
  set c0 : ℂ := (y0 : ℂ)
  set c1 : ℂ := starRingEnd ℂ y1
  set c2 : ℂ := starRingEnd ℂ y2
  have kh3_1 : iteratedDeriv 1 H3' 0 / (Nat.factorial 1 : ℂ) = s3 * y4 := by
    have h := schur_taylor_step hH3d hH4d hid3 0
    simpa [s3, y3, y4] using h
  have kh2_1 : iteratedDeriv 1 H2' 0 / (Nat.factorial 1 : ℂ) = s2 * y3 := by
    have h := schur_taylor_step hH2d hH3d hid2 0
    simpa [s2, y2, y3] using h
  have kh2_2 : iteratedDeriv 2 H2' 0 / (Nat.factorial 2 : ℂ) =
      s2 * (s3 * y4) - c2 * y3 * (s2 * y3) := by
    have h := schur_taylor_step hH2d hH3d hid2 1
    rw [Finset.sum_range_one] at h
    simp only [Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [kh3_1, kh2_1] at h
    dsimp only [s2, c2, y2, y3] at h ⊢
    rw [h]; ring
  have kh1_1 : iteratedDeriv 1 H1' 0 / (Nat.factorial 1 : ℂ) = s1 * y2 := by
    have h := schur_taylor_step hH1d hH2d hid1 0
    simpa [s1, y1, y2] using h
  have kh1_2 : iteratedDeriv 2 H1' 0 / (Nat.factorial 2 : ℂ) =
      s1 * (s2 * y3) - c1 * y2 * (s1 * y2) := by
    have h := schur_taylor_step hH1d hH2d hid1 1
    rw [Finset.sum_range_one] at h
    simp only [Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [kh2_1, kh1_1] at h
    dsimp only [s1, c1, y1, y2] at h ⊢
    rw [h]; ring
  have kh1_3 : iteratedDeriv 3 H1' 0 / (Nat.factorial 3 : ℂ) =
      s1 * (s2 * (s3 * y4) - c2 * y3 * (s2 * y3)) -
        c1 * (y2 * (s1 * (s2 * y3) - c1 * y2 * (s1 * y2)) + (s2 * y3) * (s1 * y2)) := by
    have h := schur_taylor_step hH1d hH2d hid1 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [show 2 - 1 = 1 by rfl, Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at h
    rw [kh2_2, kh2_1, kh1_2, kh1_1] at h
    dsimp only [s1, c1, y1, y2] at h ⊢
    rw [h]
  have kg0 : g0 = (y0 : ℂ) := by simp [g0, hy0_eq, c0]
  have kg1 : g1 = s0 * y1 := by
    have h := schur_taylor_step hH0d hH1d hid0 0
    simpa [g1, s0, hH0_norm, y1] using h
  have kg2 : g2 = s0 * (s1 * y2) - c0 * y1 * g1 := by
    have h := schur_taylor_step hH0d hH1d hid0 1
    rw [Finset.sum_range_one] at h
    simp only [Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [hH0_norm, hH0_conj, kh1_1] at h
    change g2 = _ at h
    dsimp only [s0, c0, y1, g1] at h ⊢
    rw [h]; ring
  have kg3 : g3 = s0 * (s1 * (s2 * y3) - c1 * y2 * (s1 * y2)) - c0 * (y1 * g2 + (s1 * y2) * g1) := by
    have h := schur_taylor_step hH0d hH1d hid0 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [show 2 - 1 = 1 by rfl, Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at h
    rw [hH0_norm, hH0_conj, kh1_2, kh1_1] at h
    change g3 = _ at h
    dsimp only [s0, c0, y1, g2, g1] at h ⊢
    rw [h]
  have kg4 : g4 = s0 * (s1 * (s2 * (s3 * y4) - c2 * y3 * (s2 * y3)) -
        c1 * (y2 * (s1 * (s2 * y3) - c1 * y2 * (s1 * y2)) + (s2 * y3) * (s1 * y2))) -
      c0 * (y1 * g3 + (s1 * y2) * g2 + (s1 * (s2 * y3) - c1 * y2 * (s1 * y2)) * g1) := by
    have h := schur_taylor_step hH0d hH1d hid0 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [show 3 - 2 = 1 by rfl, show 3 - 1 = 2 by rfl, Nat.sub_zero, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [hH0_norm, hH0_conj, kh1_3, kh1_2, kh1_1] at h
    change g4 = _ at h
    dsimp only [s0, c0, y1, g3, g2, g1] at h ⊢
    rw [h]
  set h2_1 := s2 * y3
  set h2_2 := -(c2 * y3 * h2_1)
  set h1_1 := s1 * y2
  set h1_2 := s1 * h2_1 - c1 * y2 * h1_1
  set h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
  set g0' : ℂ := (y0 : ℂ)
  set g1' := s0 * y1
  set g2' := s0 * h1_1 - c0 * y1 * g1'
  set g3' := s0 * h1_2 - c0 * (y1 * g2' + h1_1 * g1')
  set g4' := s0 * h1_3 - c0 * (y1 * g3' + h1_1 * g2' + h1_2 * g1')
  set S' := g4' +
    ((2 * (1 - t) : ℝ) : ℂ) * (g0' * g3' + g1' * g2') +
    ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0' ^ 2 * g2' + g0' * g1' ^ 2) +
    ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0' ^ 3 * g1') +
    ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0' ^ 5
  have hbound :
      t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S'‖) ≤
        Real.exp (t - 1) := by
    by_cases ht_ext : t ≤ 11 / 10 ∨ 4 ≤ t
    · exact h1 t y0 y1 y2 y3 ht0 ht_ext hy0_nonneg hy0_le hy1_le hy2_le hy3_le
    · push Not at ht_ext
      exact h2 t y0 y1 y2 y3 ht_ext.1 ht_ext.2 hy0_nonneg hy0_le hy1_le hy2_le hy3_le
  have hg0' : g0 = g0' := kg0
  have hg1' : g1 = g1' := kg1
  have hg2' : g2 = g2' := by rw [kg2, hg1']
  have hg3' : g3 = g3' := by rw [kg3, hg2', hg1']
  have hg4' : g4 = s0 * s1 * s2 * s3 * y4 + g4' := by
    rw [kg4, hg3', hg2', hg1']
    dsimp only [g4', h1_3, h1_2, h1_1, h2_2, h2_1]
    ring
  have hsplit : g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5 =
      s0 * s1 * s2 * s3 * y4 + S' := by
    rw [hg4', hg3', hg2', hg1', hg0']
    dsimp only [S']
    ring
  dsimp only
  rw [hsplit]
  have hnn0 : 0 ≤ 1 - y0 ^ 2 := by nlinarith
  have hnn1 : 0 ≤ 1 - ‖y1‖ ^ 2 := by nlinarith [norm_nonneg y1]
  have hnn2 : 0 ≤ 1 - ‖y2‖ ^ 2 := by nlinarith [norm_nonneg y2]
  have hnn3 : 0 ≤ 1 - ‖y3‖ ^ 2 := by nlinarith [norm_nonneg y3]
  have htri : ‖s0 * s1 * s2 * s3 * y4 + S'‖ ≤
      (1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S'‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    simp only [s0, s1, s2, s3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn0,
      abs_of_nonneg hnn1, abs_of_nonneg hnn2, abs_of_nonneg hnn3]
    have hprod_nn : 0 ≤ (1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) := by
      positivity
    exact mul_le_of_le_one_right hprod_nn hy4_le
  exact (mul_le_mul_of_nonneg_left htri ht0.le).trans hbound

/-- Reduction of the strict `n = 5` Krzyz inequality (with real nonnegative `G 0`) to `H1` and `H2`. -/
private lemma krzyz_five_strict_rot (h1 : H1) (h2 : H2) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1) (h0 : ‖g 0‖ < 1)
    (hGreal : ∀ L : ℂ → ℂ, L 0 = Complex.log (g 0) →
      (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt L (deriv g z / g z) z) →
      (dslope (fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))) 0 0).im = 0 ∧
      0 ≤ (dslope (fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))) 0 0).re) :
    ‖iteratedDeriv 5 g 0 / (Nat.factorial 5 : ℂ)‖ ≤ 2 / Real.exp 1 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  obtain ⟨L, hL0, hL, hexp⟩ := holo_log g hg (fun z hz => (hb z hz).1)
  have hg0 : g 0 ≠ 0 := (hb 0 m0).1
  have hre : ∀ z ∈ ball (0 : ℂ) 1, (L z).re ≤ 0 := by
    intro z hz
    have h := (hb z hz).2
    rw [hexp z hz, Complex.norm_exp] at h
    exact Real.exp_le_one_iff.mp h
  set a := L 0
  have hare : a.re = Real.log ‖g 0‖ := by rw [hL0, Complex.log_re]
  have hpos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0
  have ha : a.re < 0 := by rw [hare]; exact Real.log_neg hpos h0
  set σ := a + starRingEnd ℂ a
  have hden : ∀ z ∈ ball (0 : ℂ) 1, L z + starRingEnd ℂ a ≠ 0 := by
    intro z hz h
    have := congrArg Complex.re h
    simp at this
    linarith [hre z hz]
  set F : ℂ → ℂ := fun z => (L z - a) / (L z + starRingEnd ℂ a)
  have hFd : DifferentiableOn ℂ F (ball 0 1) := by
    intro z hz
    exact (((hL z hz).sub_const a).div ((hL z hz).add_const _)
      (hden z hz)).differentiableAt.differentiableWithinAt
  have hF0 : F 0 = 0 := by simp [F, a]
  have hmaps : Set.MapsTo F (ball 0 1) (closedBall (F 0) 1) := by
    intro z hz
    rw [hF0, mem_closedBall, dist_zero_right]
    exact mobius_le a (L z) ha (hre z hz)
  set G : ℂ → ℂ := dslope F 0
  have hGd : DifferentiableOn ℂ G (ball 0 1) := (Complex.differentiableOn_dslope hD).2 hFd
  have hGb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := by
    intro z hz
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hFd hmaps hz
    simpa using this
  have hG0_im_re : (G 0).im = 0 ∧ 0 ≤ (G 0).re := hGreal L hL0 hL
  have hG0_eq : G 0 = ((G 0).re : ℂ) := Complex.ext rfl (by simpa using hG0_im_re.1)
  have hG0_nonneg : 0 ≤ (G 0).re := hG0_im_re.2
  have hLd : DifferentiableOn ℂ L (ball 0 1) :=
    fun z hz => (hL z hz).differentiableAt.differentiableWithinAt
  set M : ℂ → ℂ := fun z => L z - a
  have hMd : DifferentiableOn ℂ M (ball 0 1) := hLd.sub_const a
  set N : ℂ → ℂ := fun z => M z + σ
  have hNd : DifferentiableOn ℂ N (ball 0 1) := hMd.add_const σ
  have hGNd : DifferentiableOn ℂ (fun z => G z * N z) (ball 0 1) := hGd.mul hNd
  have hidM : Set.EqOn M (fun z => z * (G z * N z)) (ball (0 : ℂ) 1) := by
    intro z hz
    have hsub := sub_smul_dslope F 0 z
    rw [hF0, sub_zero, sub_zero, smul_eq_mul] at hsub
    have hFG : F z = z * G z := hsub.symm
    have e : M z + σ = L z + starRingEnd ℂ a := by simp only [M, σ]; ring
    dsimp only [N]
    rw [e, ← mul_assoc, ← hFG]
    dsimp only [F, M]
    rw [div_mul_cancel₀ _ (hden z hz)]
  have hM0 : M 0 = 0 := by simp [M, a]
  have hN0 : N 0 = σ := by simp [N, hM0]
  have hNpos : ∀ k : ℕ, 0 < k → iteratedDeriv k N 0 = iteratedDeriv k M 0 := fun k hk =>
    iteratedDeriv_add_const_pos M σ hk
  set g0 := iteratedDeriv 0 G 0 / (Nat.factorial 0 : ℂ)
  set g1 := iteratedDeriv 1 G 0 / (Nat.factorial 1 : ℂ)
  set g2 := iteratedDeriv 2 G 0 / (Nat.factorial 2 : ℂ)
  set g3 := iteratedDeriv 3 G 0 / (Nat.factorial 3 : ℂ)
  set g4 := iteratedDeriv 4 G 0 / (Nat.factorial 4 : ℂ)
  set m1 := iteratedDeriv 1 M 0 / (Nat.factorial 1 : ℂ)
  set m2 := iteratedDeriv 2 M 0 / (Nat.factorial 2 : ℂ)
  set m3 := iteratedDeriv 3 M 0 / (Nat.factorial 3 : ℂ)
  set m4 := iteratedDeriv 4 M 0 / (Nat.factorial 4 : ℂ)
  set m5 := iteratedDeriv 5 M 0 / (Nat.factorial 5 : ℂ)
  have hm1 : m1 = g0 * σ := by
    have h := taylor_z_mul hGNd hidM 0
    rw [taylor_mul hGd hNd 0] at h
    simpa [m1, g0, hN0] using h
  have hm2 : m2 = g1 * σ + g0 * m1 := by
    have h := taylor_z_mul hGNd hidM 1
    rw [taylor_mul hGd hNd 1, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [m2, m1, g0, g1, hN0, hNpos 1 one_pos, add_comm] using h
  have hm3 : m3 = g2 * σ + g1 * m1 + g0 * m2 := by
    have h := taylor_z_mul hGNd hidM 2
    rw [taylor_mul hGd hNd 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, Nat.sub_zero, iteratedDeriv_zero, hN0,
      hNpos 1 one_pos, hNpos 2 two_pos, Nat.factorial_zero, Nat.cast_one, div_one] at h
    change m3 = _ at h
    dsimp only [g0, g1, g2, m1, m2] at h ⊢
    rw [h]; simp only [iteratedDeriv_zero]; ring
  have hm4 : m4 = g3 * σ + g2 * m1 + g1 * m2 + g0 * m3 := by
    have h := taylor_z_mul hGNd hidM 3
    rw [taylor_mul hGd hNd 3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, show 3 - 2 = 1 by rfl, show 3 - 1 = 2 by rfl, Nat.sub_zero,
      iteratedDeriv_zero, hN0, hNpos 1 one_pos, hNpos 2 two_pos, hNpos 3 (by omega),
      Nat.factorial_zero, Nat.cast_one, div_one] at h
    change m4 = _ at h
    dsimp only [g0, g1, g2, g3, m1, m2, m3] at h ⊢
    rw [h]; simp only [iteratedDeriv_zero]; ring
  have hm5 : m5 = g4 * σ + g3 * m1 + g2 * m2 + g1 * m3 + g0 * m4 := by
    have h := taylor_z_mul hGNd hidM 4
    rw [taylor_mul hGd hNd 4, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, show 4 - 3 = 1 by rfl, show 4 - 2 = 2 by rfl, show 4 - 1 = 3 by rfl,
      Nat.sub_zero, iteratedDeriv_zero, hN0, hNpos 1 one_pos, hNpos 2 two_pos,
      hNpos 3 (by omega), hNpos 4 (by omega), Nat.factorial_zero, Nat.cast_one, div_one] at h
    change m5 = _ at h
    dsimp only [g0, g1, g2, g3, g4, m1, m2, m3, m4] at h ⊢
    rw [h]; simp only [iteratedDeriv_zero]; ring
  have hgexp : Set.EqOn g (fun z => Complex.exp (L z)) (ball (0 : ℂ) 1) := fun z hz => hexp z hz
  have hM1d : DifferentiableOn ℂ (deriv M) (ball 0 1) := hMd.deriv isOpen_ball
  have hg' : Set.EqOn (deriv g) (fun z => g z * deriv M z) (ball (0 : ℂ) 1) := by
    intro z hz
    have hL' : deriv L z = deriv M z := (deriv_sub_const a).symm
    have hdg := ((hL z hz).cexp).deriv
    have hdg2 : deriv g z = deriv (fun w => Complex.exp (L w)) z :=
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball 0 1, isOpen_ball.mem_nhds hz, hgexp⟩).deriv_eq
    rw [hdg2, hdg, ← hexp z hz, ← (hL z hz).deriv, hL']
  have hshift : ∀ k : ℕ, iteratedDeriv (k + 1) g 0 = iteratedDeriv k (deriv g) 0 := fun _ => by
    rw [iteratedDeriv_succ']
  have hMshift : ∀ k : ℕ, iteratedDeriv (k + 1) M 0 = iteratedDeriv k (deriv M) 0 := fun _ => by
    rw [iteratedDeriv_succ']
  set a0 := iteratedDeriv 0 g 0 / (Nat.factorial 0 : ℂ)
  set a1 := iteratedDeriv 1 g 0 / (Nat.factorial 1 : ℂ)
  set a2 := iteratedDeriv 2 g 0 / (Nat.factorial 2 : ℂ)
  set a3 := iteratedDeriv 3 g 0 / (Nat.factorial 3 : ℂ)
  set a4 := iteratedDeriv 4 g 0 / (Nat.factorial 4 : ℂ)
  set a5 := iteratedDeriv 5 g 0 / (Nat.factorial 5 : ℂ)
  have ha_rec : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℂ) * (iteratedDeriv (k + 1) g 0 / ((k + 1).factorial : ℂ)) =
        ∑ i ∈ Finset.range (k + 1),
          (iteratedDeriv i g 0 / (i.factorial : ℂ)) *
            (((k - i + 1 : ℕ) : ℂ) *
              (iteratedDeriv (k - i + 1) M 0 / ((k - i + 1).factorial : ℂ))) := by
    intro k
    have hfac : ((k + 1 : ℕ) : ℂ) * (iteratedDeriv (k + 1) g 0 / ((k + 1).factorial : ℂ)) =
        iteratedDeriv k (deriv g) 0 / (k.factorial : ℂ) := by
      rw [hshift k, Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hfk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      field_simp [hk1, hfk]
    rw [hfac, eqOn_iteratedDeriv hg' k, taylor_mul hg hM1d k]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← hMshift (k - i), Nat.factorial_succ, Nat.cast_mul]
    have h1' : ((k - i + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k - i)
    have h2' : ((k - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - i)
    field_simp [h1', h2']
  have ha1 : a1 = a0 * m1 := by
    have h := ha_rec 0
    rw [Finset.sum_range_one] at h
    simpa [a1, a0, m1] using h
  have ha2 : 2 * a2 = a0 * (2 * m2) + a1 * m1 := by
    have h := ha_rec 1
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [a2, a1, a0, m2, m1] using h
  have ha3 : 3 * a3 = a0 * (3 * m3) + a1 * (2 * m2) + a2 * m1 := by
    have h := ha_rec 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [a3, a2, a1, a0, m3, m2, m1] using h
  have ha4 : 4 * a4 = a0 * (4 * m4) + a1 * (3 * m3) + a2 * (2 * m2) + a3 * m1 := by
    have h := ha_rec 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    simpa [a4, a3, a2, a1, a0, m4, m3, m2, m1] using h
  have ha5 : 5 * a5 = a0 * (5 * m5) + a1 * (4 * m4) + a2 * (3 * m3) + a3 * (2 * m2) + a4 * m1 := by
    have h := ha_rec 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [a5, a4, a3, a2, a1, a0, m5, m4, m3, m2, m1] using h
  set t : ℝ := -a.re
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hσt : σ = ((-2 * t : ℝ) : ℂ) := by
    have h1' : σ = ((2 * a.re : ℝ) : ℂ) := Complex.add_conj a
    rw [h1']; dsimp [t]; push_cast; ring
  have ha0_eq : a0 = g 0 := by simp [a0]
  have ha5_eq : a5 = g 0 * ((-2 * t : ℝ) : ℂ) *
      (g4 +
        ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
        ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
        ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
        ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5) := by
    have hpoly : 5 * a5 = 5 * (a0 * σ *
        (g4 +
          (2 + σ) * (g0 * g3 + g1 * g2) +
          (3 + 3 * σ + σ ^ 2 / 2) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
          (4 + 6 * σ + 2 * σ ^ 2 + σ ^ 3 / 6) * (g0 ^ 3 * g1) +
          (1 + 2 * σ + σ ^ 2 + σ ^ 3 / 6 + σ ^ 4 / 120) * g0 ^ 5)) := by
      have ha2' : a2 = a0 * m2 + a1 * m1 / 2 := by linear_combination ha2 / 2
      have ha3' : a3 = a0 * m3 + a1 * (2 * m2) / 3 + a2 * m1 / 3 := by linear_combination ha3 / 3
      have ha4' : a4 = a0 * m4 + a1 * (3 * m3) / 4 + a2 * (2 * m2) / 4 + a3 * m1 / 4 := by
        linear_combination ha4 / 4
      rw [ha5, ha4', ha3', ha2', ha1, hm5, hm4, hm3, hm2, hm1]
      ring
    have h5 : a5 = a0 * σ *
        (g4 +
          (2 + σ) * (g0 * g3 + g1 * g2) +
          (3 + 3 * σ + σ ^ 2 / 2) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
          (4 + 6 * σ + 2 * σ ^ 2 + σ ^ 3 / 6) * (g0 ^ 3 * g1) +
          (1 + 2 * σ + σ ^ 2 + σ ^ 3 / 6 + σ ^ 4 / 120) * g0 ^ 5) := by
      linear_combination hpoly / 5
    rw [h5, ha0_eq, hσt]
    push_cast
    ring
  have hS_rad : ∀ r : ℝ, 0 < r → r < 1 →
      t * ‖(r : ℂ) * g4 +
        ((2 * (1 - t) : ℝ) : ℂ) * (((r : ℂ) * g0) * ((r : ℂ) * g3) + ((r : ℂ) * g1) * ((r : ℂ) * g2)) +
        ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (((r : ℂ) * g0) ^ 2 * ((r : ℂ) * g2) + ((r : ℂ) * g0) * ((r : ℂ) * g1) ^ 2) +
        ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (((r : ℂ) * g0) ^ 3 * ((r : ℂ) * g1)) +
        ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * ((r : ℂ) * g0) ^ 5‖ ≤
      Real.exp (t - 1) := by
    intro r hr0 hr1
    set H0 : ℂ → ℂ := fun z => (r : ℂ) * G z
    have hH0d : DifferentiableOn ℂ H0 (ball 0 1) := hGd.const_mul (r : ℂ)
    have hH0b : ∀ z ∈ ball (0 : ℂ) 1, ‖H0 z‖ ≤ r := by
      intro z hz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [hGb z hz, norm_nonneg (G z)]
    have hscale : ∀ k : ℕ, iteratedDeriv k H0 0 / (k.factorial : ℂ) =
        (r : ℂ) * (iteratedDeriv k G 0 / (k.factorial : ℂ)) := by
      intro k
      dsimp [H0]
      rw [iteratedDeriv_const_mul_field (r : ℂ) G]
      ring
    have h4 := schur_four_bound h1 h2 t r ht0 hr0 hr1 H0 hH0d hH0b (r * (G 0).re)
      (mul_nonneg hr0.le hG0_nonneg) (by dsimp [H0]; rw [hG0_eq]; simp)
    dsimp only at h4
    rw [hscale 0, hscale 1, hscale 2, hscale 3, hscale 4] at h4
    exact h4
  have hS_lim := lim_one
    (fun r : ℝ => t * ‖(r : ℂ) * g4 +
        ((2 * (1 - t) : ℝ) : ℂ) * (((r : ℂ) * g0) * ((r : ℂ) * g3) + ((r : ℂ) * g1) * ((r : ℂ) * g2)) +
        ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (((r : ℂ) * g0) ^ 2 * ((r : ℂ) * g2) + ((r : ℂ) * g0) * ((r : ℂ) * g1) ^ 2) +
        ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (((r : ℂ) * g0) ^ 3 * ((r : ℂ) * g1)) +
        ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * ((r : ℂ) * g0) ^ 5‖)
    (fun _ : ℝ => Real.exp (t - 1))
    (by fun_prop) (by fun_prop) hS_rad
  simp only [Complex.ofReal_one, one_mul] at hS_lim
  have hg0e : ‖g 0‖ = Real.exp (-t) := by dsimp [t]; rw [neg_neg, hare, Real.exp_log hpos]
  change ‖a5‖ ≤ 2 / Real.exp 1
  rw [ha5_eq, norm_mul, norm_mul, hg0e, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by linarith : -2 * t < 0)]
  have hexp_id : Real.exp (-t) * Real.exp (t - 1) = 1 / Real.exp 1 := by
    rw [← Real.exp_add, show -t + (t - 1) = -1 by ring, Real.exp_neg, one_div]
  calc Real.exp (-t) * -(-2 * t) * ‖g4 +
          ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
          ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
          ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
          ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5‖
      = 2 * Real.exp (-t) * (t * ‖g4 +
          ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
          ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
          ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
          ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5‖) := by ring
    _ ≤ 2 * Real.exp (-t) * Real.exp (t - 1) := by gcongr
    _ = 2 / Real.exp 1 := by rw [mul_assoc, hexp_id]; ring

private lemma iteratedDeriv_comp_mul (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ∀ z ∈ ball (0 : ℂ) 1, iteratedDeriv n (fun w => f (u * w)) z = u ^ n * iteratedDeriv n f (u * z) := by
  induction n generalizing f with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have hmap : Set.MapsTo (fun w : ℂ => u * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro w hw
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, hu, one_mul]; exact hw
    have hderiv_eq : Set.EqOn (deriv (fun w => f (u * w))) (fun w => u * deriv f (u * w)) (ball (0 : ℂ) 1) := by
      intro w hw
      have hfat : DifferentiableAt ℂ f (u * w) :=
        (hf (u * w) (hmap hw)).differentiableAt (isOpen_ball.mem_nhds (hmap hw))
      have hmul : HasDerivAt (fun t : ℂ => u * t) u w := by
        simpa using (hasDerivAt_id w).const_mul u
      have h1' : HasDerivAt (fun t => f (u * t)) (deriv f (u * w) * u) w :=
        hfat.hasDerivAt.comp w hmul
      rw [h1'.deriv]; ring
    have hev : deriv (fun w => f (u * w)) =ᶠ[nhds z] (fun w => u * deriv f (u * w)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds hz, hderiv_eq⟩
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k,
      iteratedDeriv_const_mul_field u (fun w => deriv f (u * w)),
      ih (deriv f) (hf.deriv isOpen_ball) z hz, iteratedDeriv_succ', pow_succ]
    ring

/-- Remove the real-nonnegative `G 0` assumption by rotating the argument `z ↦ u * z`. -/
private lemma krzyz_five_strict (h1 : H1) (h2 : H2) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1) (h0 : ‖g 0‖ < 1) :
    ‖iteratedDeriv 5 g 0 / (Nat.factorial 5 : ℂ)‖ ≤ 2 / Real.exp 1 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  obtain ⟨L0, hL00, hL0d, _⟩ := holo_log g hg (fun z hz => (hb z hz).1)
  set F0 : ℂ → ℂ := fun z => (L0 z - L0 0) / (L0 z + starRingEnd ℂ (L0 0))
  set w0 : ℂ := dslope F0 0 0
  set u : ℂ := if w0 = 0 then 1 else starRingEnd ℂ w0 / (‖w0‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    split_ifs with hw
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr hw), div_self (norm_pos_iff.mpr hw).ne']
  set g_rot : ℂ → ℂ := fun z => g (u * z)
  have hmap_u : Set.MapsTo (fun z : ℂ => u * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, hu_norm, one_mul]; exact hz
  have hgd : DifferentiableOn ℂ g_rot (ball 0 1) :=
    hg.comp ((differentiableOn_const u).mul differentiableOn_id) hmap_u
  have hgb : ∀ z ∈ ball (0 : ℂ) 1, g_rot z ≠ 0 ∧ ‖g_rot z‖ ≤ 1 :=
    fun z hz => hb (u * z) (hmap_u hz)
  have hg0 : ‖g_rot 0‖ < 1 := by simpa [g_rot] using h0
  have hrot_real : ∀ L : ℂ → ℂ, L 0 = Complex.log (g_rot 0) →
      (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt L (deriv g_rot z / g_rot z) z) →
      (dslope (fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))) 0 0).im = 0 ∧
      0 ≤ (dslope (fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))) 0 0).re := by
    intro L hL0 hLd
    have hL_eq : ∀ z ∈ ball (0 : ℂ) 1, L z = L0 (u * z) := by
      have hdiff : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun w => L w - L0 (u * w)) 0 z := by
        intro z hz
        have hcomp : HasDerivAt (fun w => L0 (u * w)) ((deriv g (u * z) / g (u * z)) * u) z := by
          have h1' := hL0d (u * z) (hmap_u hz)
          have h2' : HasDerivAt (fun w : ℂ => u * w) u z := by
            simpa using (hasDerivAt_id z).const_mul u
          exact h1'.comp z h2'
        have hdg_rot : deriv g_rot z = u * deriv g (u * z) := by
          have hg_at : DifferentiableAt ℂ g (u * z) :=
            (hg (u * z) (hmap_u hz)).differentiableAt (isOpen_ball.mem_nhds (hmap_u hz))
          have hmul : HasDerivAt (fun w : ℂ => u * w) u z := by
            simpa using (hasDerivAt_id z).const_mul u
          have h1' : HasDerivAt g_rot (deriv g (u * z) * u) z :=
            hg_at.hasDerivAt.comp z hmul
          rw [h1'.deriv]; ring
        have hsub := (hLd z hz).sub hcomp
        exact hsub.congr_deriv (by rw [hdg_rot]; dsimp only [g_rot]; ring)
      intro z hz
      have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (fun w hw => (hdiff w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hdiff w hw).deriv) hz m0
      simp only [mul_zero] at this
      have h0eq : L 0 = L0 0 := by rw [hL0, hL00]; simp [g_rot]
      linear_combination this + h0eq
    set F_rot : ℂ → ℂ := fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))
    have hF_eq : Set.EqOn F_rot (fun z => F0 (u * z)) (ball (0 : ℂ) 1) := by
      intro z hz
      dsimp only [F_rot, F0]
      rw [hL_eq z hz, hL_eq 0 m0, mul_zero]
    have hd_rot : dslope F_rot 0 0 = u * w0 := by
      rw [dslope_same, (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball 0 1, hD, hF_eq⟩).deriv_eq]
      have hF0d : DifferentiableAt ℂ F0 0 := by
        have hden0 : L0 0 + starRingEnd ℂ (L0 0) ≠ 0 := by
          have ha0 : (L0 0).re < 0 := by
            rw [hL00, Complex.log_re]
            exact Real.log_neg (norm_pos_iff.mpr (hb 0 m0).1) h0
          intro h
          have := congrArg Complex.re h
          simp at this
          linarith
        exact (((hL0d 0 m0).sub_const (L0 0)).div ((hL0d 0 m0).add_const _) hden0).differentiableAt
      have hu0 : HasDerivAt (fun z : ℂ => u * z) u (0 : ℂ) := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
      have hF0d' : HasDerivAt F0 (deriv F0 0) (u * 0) := by simpa using hF0d.hasDerivAt
      have hcomp : HasDerivAt (fun z => F0 (u * z)) (deriv F0 0 * u) (0 : ℂ) :=
        hF0d'.comp (0 : ℂ) hu0
      rw [hcomp.deriv, ← dslope_same]
      dsimp [w0]; ring
    rw [hd_rot]
    dsimp [u]
    split_ifs with hw
    · simp [hw]
    · have hmul : starRingEnd ℂ w0 / (‖w0‖ : ℂ) * w0 = (‖w0‖ : ℂ) := by
        rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff (by exact_mod_cast (norm_pos_iff.mpr hw).ne')]
        ring
      rw [hmul]
      exact ⟨by simp, norm_nonneg w0⟩
  have hmain := krzyz_five_strict_rot h1 h2 g_rot hgd hgb hg0 hrot_real
  have hder : iteratedDeriv 5 g_rot 0 = u ^ 5 * iteratedDeriv 5 g 0 := by
    have := iteratedDeriv_comp_mul 5 u hu_norm g hg 0 m0
    simpa [g_rot] using this
  rw [hder, mul_div_assoc, norm_mul, norm_pow, hu_norm, one_pow, one_mul] at hmain
  exact hmain

end Helpers

theorem main : H1 → H2 → OMA.R_mo_297054_R1_H1_R1.H2 := by
  intro h1 h2 f hf hb
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ r : ℝ, 0 < r → r < 1 →
      r * ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ ≤ 2 / Real.exp 1 := by
    intro r hr0 hr1
    set g : ℂ → ℂ := fun z => (r : ℂ) * f z
    have hgd : DifferentiableOn ℂ g (ball 0 1) := hf.const_mul _
    have hgb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1 := by
      intro z hz
      refine ⟨mul_ne_zero (by exact_mod_cast hr0.ne') (hb z hz).1, ?_⟩
      dsimp [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [(hb z hz).2, norm_nonneg (f z)]
    have hg0 : ‖g 0‖ < 1 := by
      dsimp [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [(hb 0 m0).2, norm_nonneg (f 0)]
    have hder : iteratedDeriv 5 g 0 = (r : ℂ) * iteratedDeriv 5 f 0 :=
      iteratedDeriv_const_mul_field (r : ℂ) f
    have h := krzyz_five_strict h1 h2 g hgd hgb hg0
    rw [hder, mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at h
    exact h
  have hlim := lim_one (fun r => r * ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖)
    (fun _ => 2 / Real.exp 1) (by fun_prop) (by fun_prop) key
  simpa using hlim

end OMA.R_mo_297054_R1_H1_R1_H2_R1


namespace OMACombCase1


-- Source of the Schur recurrence and target expression: merged reduction
-- reductions/mo-297054.R1.H1.R1.H2.R1.lean (Apache-2.0).
-- The five-state energy identity bounds the coefficient polynomial on the unit circle.

namespace Fifth

open Complex

private noncomputable def gap (a : ℂ) : ℝ := 1 - ‖a‖ ^ 2

private lemma gap_nonneg {a : ℂ} (h : ‖a‖ ≤ 1) : 0 ≤ gap a := by
  dsimp [gap]
  nlinarith [norm_nonneg a]

private lemma split_energy (a x y : ℂ) :
    ‖a * x + (gap a : ℂ) * y‖ ^ 2 + gap a * ‖x - starRingEnd ℂ a * y‖ ^ 2 =
      ‖x‖ ^ 2 + gap a * ‖y‖ ^ 2 := by
  simp only [gap, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma split_extra (a x y : ℂ) (k : ℝ) :
    ‖a * x + (gap a : ℂ) * y‖ ^ 2 + gap a * (‖x - starRingEnd ℂ a * y‖ ^ 2 + k) =
      ‖x‖ ^ 2 + gap a * (‖y‖ ^ 2 + k) := by
  linear_combination split_energy a x y

private structure V where
  x : ℂ
  y : ℂ
  z : ℂ
  u : ℂ
  w : ℂ

private noncomputable def energy (a b c d : ℂ) (p : V) : ℝ :=
  ‖p.x‖ ^ 2 + gap a * (‖p.y‖ ^ 2 + gap b * (‖p.z‖ ^ 2 +
    gap c * (‖p.u‖ ^ 2 + gap d * ‖p.w‖ ^ 2)))

private noncomputable def step (a b c d e v : ℂ) (p : V) : V :=
  let x := p.x - starRingEnd ℂ a * p.y
  let y := x - starRingEnd ℂ b * p.z
  let z := y - starRingEnd ℂ c * p.u
  let u := z - starRingEnd ℂ d * p.w
  ⟨v * (a * p.x + (gap a : ℂ) * p.y), b * x + (gap b : ℂ) * p.z,
    c * y + (gap c : ℂ) * p.u, d * z + (gap d : ℂ) * p.w, e * u⟩

private lemma conserved (a b c d e v : ℂ) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (p : V) :
    energy a b c d (step a b c d e v p) = energy a b c d p := by
  dsimp only [energy, step]
  rw [norm_mul v, hv, one_mul, norm_mul e, he, one_mul,
    split_energy, split_extra, split_extra, split_extra]

private noncomputable def initial : V := ⟨1, 0, 0, 0, 0⟩

private lemma iterate_bound (a b c d e v : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖((step a b c d e v)^[n] initial).x‖ ≤ 1 := by
  have h (k : ℕ) : energy a b c d ((step a b c d e v)^[k] initial) = 1 := by
    induction k with
    | zero => simp [energy, initial]
    | succ k ih => rwa [Function.iterate_succ_apply', conserved a b c d e v he hv]
  have ha' := gap_nonneg ha
  have hb' := gap_nonneg hb
  have hc' := gap_nonneg hc
  have hd' := gap_nonneg hd
  have hrest (p : V) : 0 ≤ gap a * (‖p.y‖ ^ 2 + gap b * (‖p.z‖ ^ 2 +
      gap c * (‖p.u‖ ^ 2 + gap d * ‖p.w‖ ^ 2))) := by positivity
  have hn := h n
  dsimp only [energy] at hn
  nlinarith [hrest ((step a b c d e v)^[n] initial)]

private noncomputable def val (A B C D E v : ℂ) := A + v * (B + v * (C + v * (D + v * E)))

private def coeffTest (x y z u w : ℝ) : Prop :=
  ∀ p q r s : ℝ, p^2 + q^2 = 1 → r^2 + s^2 = 1 →
    r*x + (r*p-s*q)*y + (r*(p^2-q^2)-s*(2*p*q))*z +
    (r*(p^3-3*p*q^2)-s*(3*p^2*q-q^3))*u +
    (r*(p^4-6*p^2*q^2+q^4)-s*(4*p^3*q-4*p*q^3))*w ≤ 1

private lemma re_test (A B C D E : ℂ)
    (h : ∀ v : ℂ, ‖v‖ = 1 → ‖val A B C D E v‖ ≤ 1) (m : ℂ) (hm : ‖m‖ = 1) :
    coeffTest (m*A).re (m*B).re (m*C).re (m*D).re (m*E).re := by
  intro p q r s hv hu
  let v : ℂ := ⟨p,q⟩
  let u : ℂ := ⟨r,s⟩
  have hv' : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa only [v, sq] using hv
    nlinarith [norm_nonneg v]
  have hu' : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa only [u, sq] using hu
    nlinarith [norm_nonneg u]
  have hh (i j : ℂ) (hi : ‖i‖ = 1) (hj : ‖j‖ = 1) :
      (j * m * val A B C D E i).re ≤ 1 := by
    apply le_trans (Complex.re_le_norm _)
    simpa only [norm_mul, hj, hm, one_mul] using h i hi
  have h₁ := hh v u hv' hu'
  have h₂ := hh (starRingEnd ℂ v) (starRingEnd ℂ u)
    ((Complex.norm_conj _).trans hv') ((Complex.norm_conj _).trans hu')
  simp only [val, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, v, u] at h₁ h₂ ⊢
  linear_combination (h₁ + h₂) / 2

private lemma phase (z : ℂ) : ∃ m : ℂ, ‖m‖ = 1 ∧ (m*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨starRingEnd ℂ z / (‖z‖ : ℂ), ?_, ?_⟩
  · simp [hp.ne']
  · rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ z), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    norm_cast
    field_simp

private noncomputable def functional (t x y z u w : ℝ) : ℝ := x + (1-t)*y +
    (1-2*t+2*t^2/3)*z + (1-3*t+2*t^2-t^3/3)*u +
    (1-4*t+4*t^2-4*t^3/3+2*t^4/15)*w

private def bound (t : ℝ) : Prop :=
  ∀ x y z u w : ℝ, coeffTest x y z u w →
    t * functional t x y z u w ≤ Real.exp (t-1)

private noncomputable def tay (v : ℝ) : ℝ :=
  1 + v + v^2/2 + v^3/6 + v^4/24 + v^5/120

private lemma tay_exp {v : ℝ} (hv : 0 ≤ v) : tay v ≤ Real.exp v := by
  have h := Real.sum_le_exp_of_nonneg hv 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  dsimp [tay]
  linarith only [h]


set_option maxHeartbeats 3000000 in
private lemma geometry (t y0 : ℝ) (y1 y2 y3 : ℂ) (htest : bound t)
    (ha : 0 ≤ y0) (ha' : y0 ≤ 1) (hb : ‖y1‖ ≤ 1) (hc : ‖y2‖ ≤ 1) (hd : ‖y3‖ ≤ 1) :
    let s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
    let s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
    let s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
    let c0 : ℂ := (y0 : ℂ)
    let c1 : ℂ := starRingEnd ℂ y1
    let c2 : ℂ := starRingEnd ℂ y2
    let h2_1 := s2 * y3
    let h2_2 := -(c2 * y3 * h2_1)
    let h1_1 := s1 * y2
    let h1_2 := s1 * h2_1 - c1 * y2 * h1_1
    let h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
    let g0 : ℂ := (y0 : ℂ)
    let g1 := s0 * y1
    let g2 := s0 * h1_1 - c0 * y1 * g1
    let g3 := s0 * h1_2 - c0 * (y1 * g2 + h1_1 * g1)
    let g4 := s0 * h1_3 - c0 * (y1 * g3 + h1_1 * g2 + h1_2 * g1)
    let S := g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5
    t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S‖) ≤
      Real.exp (t - 1) := by
  intro s0 s1 s2 c0 c1 c2 h2_1 h2_2 h1_1 h1_2 h1_3 g0 g1 g2 g3 g4 S
  let R := (1-y0^2)*(1-‖y1‖^2)*(1-‖y2‖^2)*(1-‖y3‖^2)
  obtain ⟨m, hm, hmS⟩ := phase S
  let e := starRingEnd ℂ m
  have he : ‖e‖ = 1 := (Complex.norm_conj _).trans hm
  have hme : m * e = 1 := by simp [e, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm]
  let A := (R : ℂ) * e + g4
  let B := 2 * (g0 * g3 + g1 * g2)
  let C := 3 * (g0^2 * g2 + g0 * g1^2)
  let D := 4 * (g0^3 * g1)
  let E := g0^5
  have haC : ‖(y0 : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg ha] using ha'
  have hval (v : ℂ) (hv : ‖v‖ = 1) : ‖val A B C D E v‖ ≤ 1 := by
    have h := iterate_bound (y0 : ℂ) y1 y2 y3 e v haC hb hc hd he hv 5
    have hid : ((step (y0 : ℂ) y1 y2 y3 e v)^[5] initial).x = v * val A B C D E v := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, step, initial,
        A, B, C, D, E, R, val, gap, s0, s1, s2, c0, c1, c2, h2_1, h2_2, h1_1, h1_2, h1_3, g0, g1, g2, g3, g4,
        Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_mul]
      ring
    rwa [hid, norm_mul, hv, one_mul] at h
  have h := htest _ _ _ _ _ (re_test A B C D E hval m hm)
  have hid : functional t (m*A).re (m*B).re (m*C).re (m*D).re (m*E).re =
      R + (m*S).re := by
    have hA : m*A = (R : ℂ) + m*g4 := by
      dsimp only [A]
      linear_combination (R : ℂ) * hme
    rw [hA]
    simp only [functional, B, C, D, E, S, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rwa [hid, hmS] at h


-- Each test below takes the average of two conjugate circle evaluations.
section CircleTests
variable {x y z u w : ℝ} (h : coeffTest x y z u w)
include h

private lemma atom0 : 0*x + (12/13)*y + (120/169)*z + (-828/2197)*u + (-28560/28561)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) 0 (-1) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom1 : 0*x + (-3/5)*y + (24/25)*z + (-117/125)*u + (336/625)*w ≤ 1 := by
  have h₀ := h (-4/5) (3/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom2 : 0*x + (-4/5)*y + (24/25)*z + (-44/125)*u + (-336/625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom3 : 0*x + (-21/29)*y + (840/841)*z + (-15939/24389)*u + (-68880/707281)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom4 : 1*x + (-1)*y + 1*z + (-1)*u + 1*w ≤ 1 := by
  have h₀ := h (-1) 0 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom5 : 1*x + 0*y + (-1)*z + 0*u + 1*w ≤ 1 := by
  have h₀ := h 0 1 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom6 : 1*x + 1*y + 1*z + 1*u + 1*w ≤ 1 := by
  have h₀ := h 1 0 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom7 : 1*x + (-4/5)*y + (7/25)*z + (44/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (-4/5) (3/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom8 : 1*x + (-3/5)*y + (-7/25)*z + (117/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom9 : 1*x + (3/5)*y + (-7/25)*z + (-117/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom10 : 1*x + (4/5)*y + (7/25)*z + (-44/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (4/5) (3/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom11 : 1*x + (5/13)*y + (-119/169)*z + (-2035/2197)*u + (-239/28561)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom12 : (4/5)*x + (12/13)*y + (116/845)*z + (-43044/54925)*u + (-3331004/3570125)*w ≤ 1 := by
  have h₀ := h (33/65) (56/65) (4/5) (-3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom13 : (-5/13)*x + (220/221)*y + (-2075/3757)*z + (-30380/63869)*u + (1085755/1085773)*w ≤ 1 := by
  have h₀ := h (-8/17) (15/17) (-5/13) (-12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom14 : (-5/13)*x + (-33/65)*y + (323/325)*z + (-1113/1625)*u + (-1397/8125)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (-5/13) (12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom15 : (-5/13)*x + (-21/221)*y + (2075/3757)*z + (-56181/63869)*u + (1085755/1085773)*w ≤ 1 := by
  have h₀ := h (-15/17) (8/17) (-5/13) (12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom16 : (-5/13)*x + (-220/221)*y + (-2075/3757)*z + (30380/63869)*u + (1085755/1085773)*w ≤ 1 := by
  have h₀ := h (8/17) (15/17) (-5/13) (12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom17 : (5/13)*x + (220/221)*y + (2075/3757)*z + (-30380/63869)*u + (-1085755/1085773)*w ≤ 1 := by
  have h₀ := h (8/17) (15/17) (5/13) (-12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom18 : (5/13)*x + (-352/377)*y + (9875/10933)*z + (-98968/317057)*u + (-4346155/9194653)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) (5/13) (12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom19 : (12/13)*x + (152/377)*y + (-3708/10933)*z + (-283568/317057)*u + (-8791428/9194653)*w ≤ 1 := by
  have h₀ := h (21/29) (20/29) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom20 : (-8/17)*x + (-155/493)*y + (12928/14297)*z + (-386765/414613)*u + (4598152/12023777)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) (-8/17) (15/17) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom21 : (15/17)*x + (240/289)*y + (-495/4913)*z + (-77280/83521)*u + (-1093425/1419857)*w ≤ 1 := by
  have h₀ := h (8/17) (15/17) (15/17) (-8/17) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom22 : (15/17)*x + (416/425)*y + (10593/10625)*z + (248464/265625)*u + (5305647/6640625)*w ≤ 1 := by
  have h₀ := h (24/25) (7/25) (15/17) (-8/17) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom23 : (15/17)*x + (455/697)*y + (-17025/28577)*z + (-1071305/1171657)*u + (9335535/48037937)*w ≤ 1 := by
  have h₀ := h (9/41) (40/41) (15/17) (-8/17) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom24 : (-7/25)*x + (-3/5)*y + 1*z + (-3/5)*u + (-7/25)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (-7/25) (24/25) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom25 : (-7/25)*x + (-333/725)*y + (19873/21025)*z + (-554613/609725)*u + (6580553/17682025)*w ≤ 1 := by
  have h₀ := h (-21/29) (20/29) (-7/25) (24/25) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom26 : (-7/25)*x + (-357/1325)*y + (51793/70225)*z + (-3658557/3721925)*u + (183783593/197262025)*w ≤ 1 := by
  have h₀ := h (-45/53) (28/53) (-7/25) (24/25) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom27 : (7/25)*x + (-644/725)*y + (19873/21025)*z + (-253316/609725)*u + (-6580553/17682025)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) (7/25) (24/25) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom28 : (21/29)*x + (-17/145)*y + (-627/725)*z + (-3337/3625)*u + (-4347/18125)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) (21/29) (20/29) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom29 : (-9/41)*x + (-528/697)*y + (11049/11849)*z + (-24192/201433)*u + (-2806089/3424361)*w ≤ 1 := by
  have h₀ := h (-8/17) (15/17) (-9/41) (40/41) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom30 : (9/41)*x + (-187/205)*y + (897/1025)*z + (-707/5125)*u + (-18183/25625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (9/41) (40/41) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom31 : (9/41)*x + (-1020/1189)*y + (33231/34481)*z + (-471420/999949)*u + (-9090471/28998521)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) (9/41) (40/41) (by norm_num) (by norm_num)
  linarith only [h₀]

end CircleTests

-- Bernstein coefficients on finite intervals and Taylor coefficients on the final ray.

set_option maxHeartbeats 1500000 in
private lemma interval0 (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ (11/10)) : bound t := by
  intro x y z u w h
  have c0 : 1*x + 1*y + 1*z + 1*u + 1*w ≤ 1 := by
    linarith only [atom6 h]
  have c1 : 1*x + (29/40)*y + (9/20)*z + (7/40)*u + (-1/10)*w ≤ 1 := by
    linarith only [atom6 h, atom7 h, atom8 h, atom9 h, atom10 h]
  have c2 : 1*x + (9/20)*y + (31/900)*z + (-37/150)*u + (-59/150)*w ≤ 1 := by
    linarith only [atom4 h, atom5 h, atom7 h, atom9 h, atom10 h]
  have c3 : 1*x + (7/40)*y + (-37/150)*z + (-4511/12000)*u + (-971/3000)*w ≤ 1 := by
    linarith only [atom4 h, atom5 h, atom8 h, atom9 h, atom10 h]
  have c4 : 1*x + (-1/10)*y + (-59/150)*z + (-971/3000)*u + (-10459/75000)*w ≤ 1 := by
    linarith only [atom4 h, atom5 h, atom7 h, atom9 h, atom11 h]
  have hl : 0 ≤ t-0 := sub_nonneg.mpr ht₀
  have hr : 0 ≤ (11/10)-t := sub_nonneg.mpr ht₁
  have hb : functional t x y z u w ≤ 1 := by
    dsimp only [functional]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (10000/14641) * (t-0)^0 * ((11/10)-t)^4)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (40000/14641) * (t-0)^1 * ((11/10)-t)^3)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (60000/14641) * (t-0)^2 * ((11/10)-t)^2)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (40000/14641) * (t-0)^3 * ((11/10)-t)^1)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (10000/14641) * (t-0)^4 * ((11/10)-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4
  exact (mul_le_of_le_one_right ht₀ hb).trans (by linarith [Real.add_one_le_exp (t-1)])

set_option maxHeartbeats 1500000 in
private lemma interval1 (t : ℝ) (ht₀ : 4 ≤ t) (ht₁ : t ≤ 9) : bound t := by
  intro x y z u w h
  have c0 : 4*x + (-12)*y + (44/3)*z + (-4/3)*u + (-44/5)*w ≤ (251069/12500) := by
    linarith only [atom6 h, atom18 h, atom22 h, atom29 h, atom30 h]
  have c1 : 5*x + (-19)*y + (95/3)*z + (-41/3)*u + (-277/15)*w ≤ (251069/6250) := by
    linarith only [atom0 h, atom2 h, atom17 h, atom27 h, atom31 h]
  have c2 : 6*x + (-57/2)*y + (191/3)*z + (-107/2)*u + (-124/5)*w ≤ (4268173/50000) := by
    linarith only [atom3 h, atom12 h, atom14 h, atom19 h, atom24 h]
  have c3 : 7*x + (-81/2)*y + 119*z + (-325/2)*u + (111/5)*w ≤ (14813071/75000) := by
    linarith only [atom1 h, atom9 h, atom20 h, atom21 h, atom25 h]
  have c4 : 8*x + (-55)*y + 206*z + (-424)*u + (1696/5)*w ≤ (251069/480) := by
    linarith only [atom4 h, atom11 h, atom23 h, atom26 h, atom28 h]
  have c5 : 9*x + (-72)*y + 333*z + (-963)*u + (8631/5)*w ≤ (275422693/150000) := by
    linarith only [atom4 h, atom5 h, atom6 h, atom15 h, atom16 h]
  have hl : 0 ≤ t-4 := sub_nonneg.mpr ht₀
  have hr : 0 ≤ 9-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (251069/12500) * tay (t-4) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (1/3125) * (t-4)^0 * (9-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (1/625) * (t-4)^1 * (9-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (2/625) * (t-4)^2 * (9-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (2/625) * (t-4)^3 * (9-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (1/625) * (t-4)^4 * (9-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ (1/3125) * (t-4)^5 * (9-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((251069/12500) : ℝ) ≤ Real.exp (4-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (251069/12500)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-4)+(4-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval2 (t : ℝ) (ht₀ : 9 ≤ t) : bound t := by
  intro x y z u w h
  have c0 : 9*x + (-72)*y + 333*z + (-963)*u + (8631/5)*w ≤ (146475781/50000) := by
    linarith only [atom4 h, atom5 h, atom6 h, atom15 h, atom16 h]
  have c1 : 1*x + (-17)*y + 127*z + (-539)*u + 1387*w ≤ (146475781/50000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have c2 : 0*x + (-1)*y + 16*z + (-111)*u + 428*w ≤ (146475781/100000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have c3 : 0*x + 0*y + (2/3)*z + (-10)*u + 64*w ≤ (146475781/300000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have c4 : 0*x + 0*y + 0*z + (-1/3)*u + (14/3)*w ≤ (146475781/1200000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have c5 : 0*x + 0*y + 0*z + 0*u + (2/15)*w ≤ (146475781/6000000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have hl : 0 ≤ t-9 := sub_nonneg.mpr ht₀
  have hb : t * functional t x y z u w ≤ (146475781/50000) * tay (t-9) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (t-9)^0)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (t-9)^1)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (t-9)^2)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (t-9)^3)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (t-9)^4)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ (t-9)^5)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((146475781/50000) : ℝ) ≤ Real.exp (9-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (146475781/50000)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-9)+(9-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

end Fifth

open Fifth

theorem mo_297054_R1_H1_R1_H2_case1Proof : OMA.R_mo_297054_R1_H1_R1_H2_R1.H1 := by
  intro t y0 y1 y2 y3 ht htr ha ha' hb hc hd
  apply geometry t y0 y1 y2 y3 _ ha ha' hb hc hd
  rcases htr with h | h
  · exact interval0 t ht.le h
  · rcases le_total t 9 with h9 | h9
    · exact interval1 t h h9
    · exact interval2 t h9

end OMACombCase1


namespace OMACombCase2


-- Source of the Schur recurrence and target expression: merged reduction
-- reductions/mo-297054.R1.H1.R1.H2.R1.lean (Apache-2.0).
-- The five-state energy identity bounds the coefficient polynomial on the unit circle.

namespace Fifth

open Complex

private noncomputable def gap (a : ℂ) : ℝ := 1 - ‖a‖ ^ 2

private lemma gap_nonneg {a : ℂ} (h : ‖a‖ ≤ 1) : 0 ≤ gap a := by
  dsimp [gap]
  nlinarith [norm_nonneg a]

private lemma split_energy (a x y : ℂ) :
    ‖a * x + (gap a : ℂ) * y‖ ^ 2 + gap a * ‖x - starRingEnd ℂ a * y‖ ^ 2 =
      ‖x‖ ^ 2 + gap a * ‖y‖ ^ 2 := by
  simp only [gap, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma split_extra (a x y : ℂ) (k : ℝ) :
    ‖a * x + (gap a : ℂ) * y‖ ^ 2 + gap a * (‖x - starRingEnd ℂ a * y‖ ^ 2 + k) =
      ‖x‖ ^ 2 + gap a * (‖y‖ ^ 2 + k) := by
  linear_combination split_energy a x y

private structure V where
  x : ℂ
  y : ℂ
  z : ℂ
  u : ℂ
  w : ℂ

private noncomputable def energy (a b c d : ℂ) (p : V) : ℝ :=
  ‖p.x‖ ^ 2 + gap a * (‖p.y‖ ^ 2 + gap b * (‖p.z‖ ^ 2 +
    gap c * (‖p.u‖ ^ 2 + gap d * ‖p.w‖ ^ 2)))

private noncomputable def step (a b c d e v : ℂ) (p : V) : V :=
  let x := p.x - starRingEnd ℂ a * p.y
  let y := x - starRingEnd ℂ b * p.z
  let z := y - starRingEnd ℂ c * p.u
  let u := z - starRingEnd ℂ d * p.w
  ⟨v * (a * p.x + (gap a : ℂ) * p.y), b * x + (gap b : ℂ) * p.z,
    c * y + (gap c : ℂ) * p.u, d * z + (gap d : ℂ) * p.w, e * u⟩

private lemma conserved (a b c d e v : ℂ) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (p : V) :
    energy a b c d (step a b c d e v p) = energy a b c d p := by
  dsimp only [energy, step]
  rw [norm_mul v, hv, one_mul, norm_mul e, he, one_mul,
    split_energy, split_extra, split_extra, split_extra]

private noncomputable def initial : V := ⟨1, 0, 0, 0, 0⟩

private lemma iterate_bound (a b c d e v : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖((step a b c d e v)^[n] initial).x‖ ≤ 1 := by
  have h (k : ℕ) : energy a b c d ((step a b c d e v)^[k] initial) = 1 := by
    induction k with
    | zero => simp [energy, initial]
    | succ k ih => rwa [Function.iterate_succ_apply', conserved a b c d e v he hv]
  have ha' := gap_nonneg ha
  have hb' := gap_nonneg hb
  have hc' := gap_nonneg hc
  have hd' := gap_nonneg hd
  have hrest (p : V) : 0 ≤ gap a * (‖p.y‖ ^ 2 + gap b * (‖p.z‖ ^ 2 +
      gap c * (‖p.u‖ ^ 2 + gap d * ‖p.w‖ ^ 2))) := by positivity
  have hn := h n
  dsimp only [energy] at hn
  nlinarith [hrest ((step a b c d e v)^[n] initial)]

private noncomputable def val (A B C D E v : ℂ) := A + v * (B + v * (C + v * (D + v * E)))

private def coeffTest (x y z u w : ℝ) : Prop :=
  ∀ p q r s : ℝ, p^2 + q^2 = 1 → r^2 + s^2 = 1 →
    r*x + (r*p-s*q)*y + (r*(p^2-q^2)-s*(2*p*q))*z +
    (r*(p^3-3*p*q^2)-s*(3*p^2*q-q^3))*u +
    (r*(p^4-6*p^2*q^2+q^4)-s*(4*p^3*q-4*p*q^3))*w ≤ 1

private lemma re_test (A B C D E : ℂ)
    (h : ∀ v : ℂ, ‖v‖ = 1 → ‖val A B C D E v‖ ≤ 1) (m : ℂ) (hm : ‖m‖ = 1) :
    coeffTest (m*A).re (m*B).re (m*C).re (m*D).re (m*E).re := by
  intro p q r s hv hu
  let v : ℂ := ⟨p,q⟩
  let u : ℂ := ⟨r,s⟩
  have hv' : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa only [v, sq] using hv
    nlinarith [norm_nonneg v]
  have hu' : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa only [u, sq] using hu
    nlinarith [norm_nonneg u]
  have hh (i j : ℂ) (hi : ‖i‖ = 1) (hj : ‖j‖ = 1) :
      (j * m * val A B C D E i).re ≤ 1 := by
    apply le_trans (Complex.re_le_norm _)
    simpa only [norm_mul, hj, hm, one_mul] using h i hi
  have h₁ := hh v u hv' hu'
  have h₂ := hh (starRingEnd ℂ v) (starRingEnd ℂ u)
    ((Complex.norm_conj _).trans hv') ((Complex.norm_conj _).trans hu')
  simp only [val, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, v, u] at h₁ h₂ ⊢
  linear_combination (h₁ + h₂) / 2

private lemma phase (z : ℂ) : ∃ m : ℂ, ‖m‖ = 1 ∧ (m*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨starRingEnd ℂ z / (‖z‖ : ℂ), ?_, ?_⟩
  · simp [hp.ne']
  · rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ z), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    norm_cast
    field_simp

private noncomputable def functional (t x y z u w : ℝ) : ℝ := x + (1-t)*y +
    (1-2*t+2*t^2/3)*z + (1-3*t+2*t^2-t^3/3)*u +
    (1-4*t+4*t^2-4*t^3/3+2*t^4/15)*w

private def bound (t : ℝ) : Prop :=
  ∀ x y z u w : ℝ, coeffTest x y z u w →
    t * functional t x y z u w ≤ Real.exp (t-1)

private noncomputable def tay (v : ℝ) : ℝ :=
  1 + v + v^2/2 + v^3/6 + v^4/24 + v^5/120

private lemma tay_exp {v : ℝ} (hv : 0 ≤ v) : tay v ≤ Real.exp v := by
  have h := Real.sum_le_exp_of_nonneg hv 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  dsimp [tay]
  linarith only [h]


set_option maxHeartbeats 3000000 in
private lemma geometry (t y0 : ℝ) (y1 y2 y3 : ℂ) (htest : bound t)
    (ha : 0 ≤ y0) (ha' : y0 ≤ 1) (hb : ‖y1‖ ≤ 1) (hc : ‖y2‖ ≤ 1) (hd : ‖y3‖ ≤ 1) :
    let s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
    let s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
    let s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
    let c0 : ℂ := (y0 : ℂ)
    let c1 : ℂ := starRingEnd ℂ y1
    let c2 : ℂ := starRingEnd ℂ y2
    let h2_1 := s2 * y3
    let h2_2 := -(c2 * y3 * h2_1)
    let h1_1 := s1 * y2
    let h1_2 := s1 * h2_1 - c1 * y2 * h1_1
    let h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
    let g0 : ℂ := (y0 : ℂ)
    let g1 := s0 * y1
    let g2 := s0 * h1_1 - c0 * y1 * g1
    let g3 := s0 * h1_2 - c0 * (y1 * g2 + h1_1 * g1)
    let g4 := s0 * h1_3 - c0 * (y1 * g3 + h1_1 * g2 + h1_2 * g1)
    let S := g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5
    t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S‖) ≤
      Real.exp (t - 1) := by
  intro s0 s1 s2 c0 c1 c2 h2_1 h2_2 h1_1 h1_2 h1_3 g0 g1 g2 g3 g4 S
  let R := (1-y0^2)*(1-‖y1‖^2)*(1-‖y2‖^2)*(1-‖y3‖^2)
  obtain ⟨m, hm, hmS⟩ := phase S
  let e := starRingEnd ℂ m
  have he : ‖e‖ = 1 := (Complex.norm_conj _).trans hm
  have hme : m * e = 1 := by simp [e, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm]
  let A := (R : ℂ) * e + g4
  let B := 2 * (g0 * g3 + g1 * g2)
  let C := 3 * (g0^2 * g2 + g0 * g1^2)
  let D := 4 * (g0^3 * g1)
  let E := g0^5
  have haC : ‖(y0 : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg ha] using ha'
  have hval (v : ℂ) (hv : ‖v‖ = 1) : ‖val A B C D E v‖ ≤ 1 := by
    have h := iterate_bound (y0 : ℂ) y1 y2 y3 e v haC hb hc hd he hv 5
    have hid : ((step (y0 : ℂ) y1 y2 y3 e v)^[5] initial).x = v * val A B C D E v := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, step, initial,
        A, B, C, D, E, R, val, gap, s0, s1, s2, c0, c1, c2, h2_1, h2_2, h1_1, h1_2, h1_3, g0, g1, g2, g3, g4,
        Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_mul]
      ring
    rwa [hid, norm_mul, hv, one_mul] at h
  have h := htest _ _ _ _ _ (re_test A B C D E hval m hm)
  have hid : functional t (m*A).re (m*B).re (m*C).re (m*D).re (m*E).re =
      R + (m*S).re := by
    have hA : m*A = (R : ℂ) + m*g4 := by
      dsimp only [A]
      linear_combination (R : ℂ) * hme
    rw [hA]
    simp only [functional, B, C, D, E, S, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rwa [hid, hmS] at h


-- Each test below takes the average of two conjugate circle evaluations.
section CircleTests
variable {x y z u w : ℝ} (h : coeffTest x y z u w)
include h

private lemma atom0 : 0*x + (-1)*y + 0*z + 1*u + 0*w ≤ 1 := by
  have h₀ := h 0 1 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom1 : 0*x + (-4/5)*y + (24/25)*z + (-44/125)*u + (-336/625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom2 : 0*x + (-4/5)*y + (-24/25)*z + (-44/125)*u + (336/625)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom3 : 0*x + (-3/5)*y + (-24/25)*z + (-117/125)*u + (-336/625)*w ≤ 1 := by
  have h₀ := h (4/5) (3/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom4 : 1*x + (-1)*y + 1*z + (-1)*u + 1*w ≤ 1 := by
  have h₀ := h (-1) 0 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom5 : 1*x + 0*y + (-1)*z + 0*u + 1*w ≤ 1 := by
  have h₀ := h 0 1 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom6 : 1*x + 1*y + 1*z + 1*u + 1*w ≤ 1 := by
  have h₀ := h 1 0 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom7 : 1*x + (-4/5)*y + (7/25)*z + (44/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (-4/5) (3/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom8 : 1*x + (-3/5)*y + (-7/25)*z + (117/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom9 : 1*x + (3/5)*y + (-7/25)*z + (-117/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom10 : 1*x + (-12/13)*y + (119/169)*z + (-828/2197)*u + (-239/28561)*w ≤ 1 := by
  have h₀ := h (-12/13) (5/13) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom11 : 1*x + (5/13)*y + (-119/169)*z + (-2035/2197)*u + (-239/28561)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom12 : 1*x + (-15/17)*y + (161/289)*z + (-495/4913)*u + (-31679/83521)*w ≤ 1 := by
  have h₀ := h (-15/17) (8/17) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom13 : 1*x + (7/25)*y + (-527/625)*z + (-11753/15625)*u + (164833/390625)*w ≤ 1 := by
  have h₀ := h (7/25) (24/25) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom14 : (-4/5)*x + (-3/5)*y + (4/5)*z + (3/5)*u + (-4/5)*w ≤ 1 := by
  have h₀ := h 0 1 (-4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom15 : (-3/5)*x + (-4/5)*y + (3/5)*z + (4/5)*u + (-3/5)*w ≤ 1 := by
  have h₀ := h 0 1 (-3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom16 : (3/5)*x + (-4/5)*y + (-3/5)*z + (4/5)*u + (3/5)*w ≤ 1 := by
  have h₀ := h 0 1 (3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom17 : (3/5)*x + (-1)*y + (3/5)*z + (7/25)*u + (-117/125)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom18 : (3/5)*x + (-7/25)*y + (-117/125)*z + (-527/625)*u + (-237/3125)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) (3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom19 : (3/5)*x + (-33/65)*y + (-837/845)*z + (-2793/10985)*u + (113523/142805)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) (3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom20 : (4/5)*x + (-3/5)*y + (-4/5)*z + (3/5)*u + (4/5)*w ≤ 1 := by
  have h₀ := h 0 1 (4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom21 : (4/5)*x + (-1)*y + (4/5)*z + (-7/25)*u + (-44/125)*w ≤ 1 := by
  have h₀ := h (-4/5) (3/5) (4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom22 : (4/5)*x + (-24/25)*y + (44/125)*z + (336/625)*u + (-3116/3125)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom23 : (4/5)*x + (-16/65)*y + (-836/845)*z + (-5656/10985)*u + (84724/142805)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) (4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom24 : (12/13)*x + (-5/13)*y + (-12/13)*z + (5/13)*u + (12/13)*w ≤ 1 := by
  have h₀ := h 0 1 (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom25 : (12/13)*x + (-56/65)*y + (36/325)*z + (1184/1625)*u + (-8004/8125)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom26 : (12/13)*x + (-120/169)*y + (-828/2197)*z + (28560/28561)*u + (-145668/371293)*w ≤ 1 := by
  have h₀ := h (-5/13) (12/13) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom27 : (12/13)*x + 0*y + (-12/13)*z + (-120/169)*u + (828/2197)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom28 : (12/13)*x + (21/221)*y + (-3132/3757)*z + (-56181/63869)*u + (6252/1085773)*w ≤ 1 := by
  have h₀ := h (8/17) (15/17) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

end CircleTests

-- Bernstein coefficients on finite intervals and Taylor coefficients on the final ray.

set_option maxHeartbeats 1500000 in
private lemma interval0 (t : ℝ) (ht₀ : (11/10) ≤ t) (ht₁ : t ≤ (5/4)) : bound t := by
  intro x y z u w h
  have c0 : (11/10)*x + (-11/100)*y + (-649/1500)*z + (-10681/30000)*u + (-115049/750000)*w ≤ (110517/100000) := by
    linarith only [atom4 h, atom5 h, atom7 h, atom9 h, atom11 h]
  have c1 : (113/100)*x + (-73/500)*y + (-6931/15000)*z + (-53921/150000)*u + (-40643/300000)*w ≤ (11383251/10000000) := by
    linarith only [atom5 h, atom7 h, atom10 h, atom11 h, atom27 h]
  have c2 : (29/25)*x + (-737/4000)*y + (-29461/60000)*z + (-43231/120000)*u + (-13757/120000)*w ≤ (938178813/800000000) := by
    linarith only [atom7 h, atom8 h, atom13 h, atom27 h, atom28 h]
  have c3 : (119/100)*x + (-899/4000)*y + (-12463/24000)*z + (-8597/24000)*u + (-4367/48000)*w ≤ (19334838633/16000000000) := by
    linarith only [atom5 h, atom7 h, atom8 h, atom13 h, atom27 h]
  have c4 : (61/50)*x + (-107/400)*y + (-41/75)*z + (-6781/19200)*u + (-1241/19200)*w ≤ (797122318839/640000000000) := by
    linarith only [atom5 h, atom7 h, atom8 h, atom13 h, atom27 h]
  have c5 : (5/4)*x + (-5/16)*y + (-55/96)*z + (-265/768)*u + (-55/1536)*w ≤ (16435511451777/12800000000000) := by
    linarith only [atom5 h, atom7 h, atom12 h, atom13 h, atom27 h]
  have hl : 0 ≤ t-(11/10) := sub_nonneg.mpr ht₀
  have hr : 0 ≤ (5/4)-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (110517/100000) * tay (t-(11/10)) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (3200000/243) * (t-(11/10))^0 * ((5/4)-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (16000000/243) * (t-(11/10))^1 * ((5/4)-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (32000000/243) * (t-(11/10))^2 * ((5/4)-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (32000000/243) * (t-(11/10))^3 * ((5/4)-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (16000000/243) * (t-(11/10))^4 * ((5/4)-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ (3200000/243) * (t-(11/10))^5 * ((5/4)-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((110517/100000) : ℝ) ≤ Real.exp ((11/10)-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (11/10)-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (110517/100000)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-(11/10))+((11/10)-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval1 (t : ℝ) (ht₀ : (5/4) ≤ t) (ht₁ : t ≤ (3/2)) : bound t := by
  intro x y z u w h
  have c0 : (5/4)*x + (-5/16)*y + (-55/96)*z + (-265/768)*u + (-55/1536)*w ≤ (64201/50000) := by
    linarith only [atom5 h, atom7 h, atom12 h, atom13 h, atom27 h]
  have c1 : (13/10)*x + (-31/80)*y + (-37/60)*z + (-1273/3840)*u + (47/3840)*w ≤ (1348221/1000000) := by
    linarith only [atom5 h, atom7 h, atom10 h, atom11 h, atom27 h]
  have c2 : (27/20)*x + (-15/32)*y + (-631/960)*z + (-99/320)*u + (43/640)*w ≤ (22662953/16000000) := by
    linarith only [atom5 h, atom7 h, atom10 h, atom24 h, atom27 h]
  have c3 : (7/5)*x + (-89/160)*y + (-111/160)*z + (-89/320)*u + (41/320)*w ≤ (285887053/192000000) := by
    linarith only [atom7 h, atom10 h, atom23 h, atom24 h, atom27 h]
  have c4 : (29/20)*x + (-13/20)*y + (-29/40)*z + (-19/80)*u + (31/160)*w ≤ (801934691/512000000) := by
    linarith only [atom7 h, atom10 h, atom23 h, atom24 h, atom27 h]
  have c5 : (3/2)*x + (-3/4)*y + (-3/4)*z + (-3/16)*u + (21/80)*w ≤ (10129697981/6144000000) := by
    linarith only [atom7 h, atom10 h, atom23 h, atom24 h, atom27 h]
  have hl : 0 ≤ t-(5/4) := sub_nonneg.mpr ht₀
  have hr : 0 ≤ (3/2)-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (64201/50000) * tay (t-(5/4)) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ 1024 * (t-(5/4))^0 * ((3/2)-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 5120 * (t-(5/4))^1 * ((3/2)-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 10240 * (t-(5/4))^2 * ((3/2)-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 10240 * (t-(5/4))^3 * ((3/2)-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ 5120 * (t-(5/4))^4 * ((3/2)-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ 1024 * (t-(5/4))^5 * ((3/2)-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((64201/50000) : ℝ) ≤ Real.exp ((5/4)-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (5/4)-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (64201/50000)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-(5/4))+((5/4)-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval2 (t : ℝ) (ht₀ : (3/2) ≤ t) (ht₁ : t ≤ 2) : bound t := by
  intro x y z u w h
  have c0 : (3/2)*x + (-3/4)*y + (-3/4)*z + (-3/16)*u + (21/80)*w ≤ (20609/12500) := by
    linarith only [atom7 h, atom10 h, atom23 h, atom24 h, atom27 h]
  have c1 : (8/5)*x + (-19/20)*y + (-4/5)*z + (-7/80)*u + (2/5)*w ≤ (226699/125000) := by
    linarith only [atom10 h, atom23 h, atom24 h, atom25 h, atom26 h]
  have c2 : (17/10)*x + (-47/40)*y + (-33/40)*z + (1/20)*u + (11/20)*w ≤ (1999073/1000000) := by
    linarith only [atom10 h, atom19 h, atom23 h, atom24 h, atom26 h]
  have c3 : (9/5)*x + (-57/40)*y + (-49/60)*z + (9/40)*u + (7/10)*w ≤ (13251587/6000000) := by
    linarith only [atom3 h, atom4 h, atom7 h, atom18 h, atom20 h]
  have c4 : (19/10)*x + (-17/10)*y + (-23/30)*z + (13/30)*u + (5/6)*w ≤ (58715041/24000000) := by
    linarith only [atom2 h, atom3 h, atom4 h, atom7 h, atom20 h]
  have c5 : 2*x + (-2)*y + (-2/3)*z + (2/3)*u + (14/15)*w ≤ (130475579/48000000) := by
    linarith only [atom2 h, atom4 h, atom7 h, atom20 h, atom22 h]
  have hl : 0 ≤ t-(3/2) := sub_nonneg.mpr ht₀
  have hr : 0 ≤ 2-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (20609/12500) * tay (t-(3/2)) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ 32 * (t-(3/2))^0 * (2-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 160 * (t-(3/2))^1 * (2-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 320 * (t-(3/2))^2 * (2-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 320 * (t-(3/2))^3 * (2-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ 160 * (t-(3/2))^4 * (2-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ 32 * (t-(3/2))^5 * (2-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((20609/12500) : ℝ) ≤ Real.exp ((3/2)-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (3/2)-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (20609/12500)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-(3/2))+((3/2)-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval3 (t : ℝ) (ht₀ : 2 ≤ t) (ht₁ : t ≤ (5/2)) : bound t := by
  intro x y z u w h
  have c0 : 2*x + (-2)*y + (-2/3)*z + (2/3)*u + (14/15)*w ≤ (67957/25000) := by
    linarith only [atom2 h, atom4 h, atom7 h, atom20 h, atom22 h]
  have c1 : (21/10)*x + (-23/10)*y + (-17/30)*z + (9/10)*u + (31/30)*w ≤ (747527/250000) := by
    linarith only [atom2 h, atom4 h, atom16 h, atom20 h, atom22 h]
  have c2 : (11/5)*x + (-21/8)*y + (-5/12)*z + (139/120)*u + (11/10)*w ≤ (6591829/2000000) := by
    linarith only [atom2 h, atom4 h, atom16 h, atom20 h, atom22 h]
  have c3 : (23/10)*x + (-119/40)*y + (-5/24)*z + (43/30)*u + (67/60)*w ≤ (43696351/12000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have c4 : (12/5)*x + (-67/20)*y + (1/15)*z + (137/80)*u + (16/15)*w ≤ (193609493/48000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have c5 : (5/2)*x + (-15/4)*y + (5/12)*z + (95/48)*u + (15/16)*w ≤ (430235767/96000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have hl : 0 ≤ t-2 := sub_nonneg.mpr ht₀
  have hr : 0 ≤ (5/2)-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (67957/25000) * tay (t-2) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ 32 * (t-2)^0 * ((5/2)-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 160 * (t-2)^1 * ((5/2)-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 320 * (t-2)^2 * ((5/2)-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 320 * (t-2)^3 * ((5/2)-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ 160 * (t-2)^4 * ((5/2)-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ 32 * (t-2)^5 * ((5/2)-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((67957/25000) : ℝ) ≤ Real.exp (2-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (67957/25000)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-2)+(2-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval4 (t : ℝ) (ht₀ : (5/2) ≤ t) (ht₁ : t ≤ 4) : bound t := by
  intro x y z u w h
  have c0 : (5/2)*x + (-15/4)*y + (5/12)*z + (95/48)*u + (15/16)*w ≤ (56021/12500) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have c1 : (14/5)*x + (-99/20)*y + (22/15)*z + (667/240)*u + (11/20)*w ≤ (728273/125000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have c2 : (31/10)*x + (-51/8)*y + (383/120)*z + (52/15)*u + (-11/20)*w ≤ (7674877/1000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom15 h, atom17 h]
  have c3 : (17/5)*x + (-321/40)*y + (349/60)*z + (431/120)*u + (-27/10)*w ≤ (20559707/2000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom15 h, atom17 h]
  have c4 : (37/10)*x + (-99/10)*y + (287/30)*z + (71/30)*u + (-59/10)*w ≤ (112658231/8000000) := by
    linarith only [atom6 h, atom14 h, atom15 h, atom17 h, atom21 h]
  have c5 : 4*x + (-12)*y + (44/3)*z + (-4/3)*u + (-44/5)*w ≤ (319935931/16000000) := by
    linarith only [atom1 h, atom6 h, atom17 h]
  have hl : 0 ≤ t-(5/2) := sub_nonneg.mpr ht₀
  have hr : 0 ≤ 4-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (56021/12500) * tay (t-(5/2)) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (32/243) * (t-(5/2))^0 * (4-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (160/243) * (t-(5/2))^1 * (4-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (320/243) * (t-(5/2))^2 * (4-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (320/243) * (t-(5/2))^3 * (4-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (160/243) * (t-(5/2))^4 * (4-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ (32/243) * (t-(5/2))^5 * (4-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((56021/12500) : ℝ) ≤ Real.exp ((5/2)-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (5/2)-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (56021/12500)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-(5/2))+((5/2)-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

end Fifth

open Fifth

theorem mo_297054_R1_H1_R1_H2_case2Proof : OMA.R_mo_297054_R1_H1_R1_H2_R1.H2 := by
  intro t y0 y1 y2 y3 ht ht' ha ha' hb hc hd
  apply geometry t y0 y1 y2 y3 _ ha ha' hb hc hd
  have lo := ht.le
  rcases le_total t ((5/4) : ℝ) with hi | lo
  · exact interval0 t lo hi
  rcases le_total t ((3/2) : ℝ) with hi | lo
  · exact interval1 t lo hi
  rcases le_total t (2 : ℝ) with hi | lo
  · exact interval2 t lo hi
  rcases le_total t ((5/2) : ℝ) with hi | lo
  · exact interval3 t lo hi
  exact interval4 t lo ht'.le

end OMACombCase2


theorem OMA.solution : OMA.R_mo_297054_R1_H1_R1.H2 :=
  OMA.R_mo_297054_R1_H1_R1_H2_R1.main OMACombCase1.mo_297054_R1_H1_R1_H2_case1Proof OMACombCase2.mo_297054_R1_H1_R1_H2_case2Proof
