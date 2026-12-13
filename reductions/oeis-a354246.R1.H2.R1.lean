import OMAReductions.R_oeis_a354246_R1

/-!
# Laguerre coefficients and the sign changes of A354246

With `z = 2*x/π` and `t = z^2`, the even generating function has the
form `H(t) * exp(-2*t/(1-t))/(1-t)`. Near `z=1`, the singular
terms in the logarithm of `H` cancel because
`-z/(1-z) + 2*z^2/(1-z^2) = -z/(1+z)`. Evenness gives the
same cancellation at `z=-1`. Thus `H` is analytic for `|t| < 9` and
`H(1) = 4 * exp(-1/2) / π`. Its Taylor coefficients have an absolutely
summable first moment.

The Laguerre generating function supplies the convolution in the first
hypothesis. The second hypothesis is the fixed-argument Fejér estimate at
2 (DLMF 18.15.14), for the ordinary Laguerre coefficients and their first
differences. The first difference at index `n ≥ 1` is
`L_n^(-1)(2) = -(2/n)*L_(n-1)^(1)(2)`.
-/

-- Credit: @jknollm

namespace OMA.R_oeis_a354246_R1_H2_R1

open OMA.S_oeis_a354246

open Filter Topology

private noncomputable def weight (β : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+2)^β

private theorem div_shift_limit (k : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2)) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  have hd : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := (k:ℝ))).div_atTop hd).const_add 1
  rw [add_zero] at h
  refine h.congr (fun n => ?_)
  simp only [Nat.add_sub_cancel, Nat.cast_add]
  field_simp
  ring

private theorem scaled_bound {β C : ℝ} {f u : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ C)
    (hlim : Tendsto (fun n => weight β n * u n - f n) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ n, |f n| ≤ M) ∧ ∀ n, |weight β n * u n| ≤ M := by
  have habs : Tendsto (fun n => |weight β n*u n-f n|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_abs.tendsto (0:ℝ)).comp hlim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (habs.eventually_lt_const (by norm_num : (0:ℝ)<1))
  let S := ∑ j ∈ Finset.range N, |weight β j * u j|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hf 0)
  refine ⟨C+1+S, by linarith, fun n => (hf n).trans (by linarith), ?_⟩
  intro n
  by_cases hn : N ≤ n
  · have hsmall := hN n hn
    calc
      |weight β n * u n| = |(weight β n * u n - f n) + f n| := by ring_nf
      _ ≤ |weight β n*u n-f n| + |f n| := abs_add_le _ _
      _ ≤ C+1+S := by linarith [hf n]
  · have hS' : |weight β n*u n| ≤ S := by
      exact Finset.single_le_sum (f := fun j : ℕ => |weight β j * u j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : n < N))
    linarith

private theorem scale_product {β : ℝ} (n k : ℕ) :
    weight β n =
      (((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2))^β * weight β (n-k) := by
  have hd : 0 < ((n-k:ℕ):ℝ)+2 := by positivity
  unfold weight
  rw [← Real.mul_rpow (by positivity) hd.le, div_mul_cancel₀ _ hd.ne']

private theorem scale_upper {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) {n k : ℕ}
    (hk : k ≤ n) : (((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2))^β ≤ (k:ℝ)+1 := by
  have hk' : (n:ℝ) = ((n-k:ℕ):ℝ)+k := by rw [Nat.cast_sub hk]; ring
  have hden : 0 < ((n-k:ℕ):ℝ)+2 := by positivity
  have hnon : 0 ≤ (k:ℝ)*((n-k:ℕ):ℝ) := by positivity
  have hdiv : ((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2) ≤ (k:ℝ)+1 := by
    rw [div_le_iff₀ hden, hk']
    nlinarith
  exact (Real.rpow_le_rpow (by positivity) hdiv hβ).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ (k:ℝ)+1) hβ')

theorem convolution_tendsto {β C : ℝ} {f u h : ℕ → ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hf : ∀ n, |f n| ≤ C)
    (hslow : ∀ k, Tendsto (fun n : ℕ => f (n-k)-f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n => weight β n*u n-f n) atTop (𝓝 0))
    (hs : Summable (fun k : ℕ => |h k| * ((k:ℝ)+1))) :
    Tendsto (fun n : ℕ =>
      weight β n * (∑ k ∈ Finset.range (n+1), h k * u (n-k)) - (∑' k, h k) * f n)
      atTop (𝓝 0) := by
  obtain ⟨M,hM,hfb,hub⟩ := scaled_bound hf hlim
  let term (n k : ℕ) : ℝ := if k ≤ n then weight β n*u (n-k) else 0
  have hterm (k : ℕ) : Tendsto (fun n => term n k - f n) atTop (𝓝 0) := by
    let R (n : ℕ) := (((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2))^β
    have hr : Tendsto R atTop (𝓝 1) := by
      simpa [R, Function.comp_def] using (Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)).tendsto.comp
        (div_shift_limit k)
    have he := hlim.comp (tendsto_sub_atTop_nat k)
    have h₁ : Tendsto (fun n : ℕ => R n * (weight β (n-k)*u (n-k)-f (n-k)))
        atTop (𝓝 0) := by simpa [Function.comp_def] using hr.mul he
    have hm : Tendsto (fun n => |R n-1| * M) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => R n-1) atTop (𝓝 0) := by
        simpa using hr.sub (tendsto_const_nhds (x := (1:ℝ)))
      simpa [Function.comp_def] using ((continuous_abs.tendsto (0:ℝ)).comp h0).mul (tendsto_const_nhds (x := M))
    have h₂ : Tendsto (fun n : ℕ => (R n-1)*f (n-k)) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ hm
      intro n
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hfb _) (abs_nonneg _)
    have ht := (h₁.add h₂).add (hslow k)
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [term, if_pos hn]
    rw [scale_product (β := β) n k]
    change _ = R n * weight β (n-k) * u (n-k) - f n
    ring
  have h_bound (n k : ℕ) : |term n k - f n| ≤ ((k:ℝ)+1)*(2*M) := by
    have h1 : |term n k| ≤ ((k:ℝ)+1)*M := by
      by_cases hk : k ≤ n
      · simp only [term, if_pos hk]
        rw [scale_product (β := β) n k, mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (scale_upper hβ hβ' hk) (hub _) (abs_nonneg _) (by positivity)
      · simp only [term, if_neg hk, abs_zero]
        exact mul_nonneg (by positivity) hM
    have hkM : 0 ≤ (k:ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM
    calc
      |term n k - f n| ≤ |term n k| + |f n| := by simpa [sub_eq_add_neg] using abs_add_le (term n k) (-f n)
      _ ≤ ((k:ℝ)+1)*M + M := add_le_add h1 (hfb n)
      _ ≤ _ := by nlinarith
  have H : Tendsto (fun n => ∑' k, h k * (term n k - f n)) atTop (𝓝 0) := by
    have H' := tendsto_tsum_of_dominated_convergence
      (f := fun n k => h k * (term n k-f n)) (g := fun _ => (0:ℝ)) (hs.mul_right (2*M))
      (fun k => by simpa using (tendsto_const_nhds (x := h k)).mul (hterm k))
      (Eventually.of_forall (fun n k => by
        rw [Real.norm_eq_abs, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h_bound n k) (abs_nonneg _)))
    simpa using H'
  have hh : Summable h := by
    refine hs.of_norm_bounded fun k => ?_
    rw [Real.norm_eq_abs]
    have h0 : 0 ≤ |h k| * (k:ℝ) := by positivity
    nlinarith
  refine H.congr fun n => ?_
  have hzero (k : ℕ) (hk : k ∉ Finset.range (n+1)) : h k * term n k = 0 := by
    simp [term, show ¬ k ≤ n by simpa [Finset.mem_range] using hk]
  have hh' : Summable (fun k : ℕ => h k * term n k) :=
    summable_of_ne_finset_zero (s := Finset.range (n+1)) hzero
  simp_rw [mul_sub]
  rw [hh'.tsum_sub (hh.mul_right (f n)), tsum_mul_right, tsum_eq_sum hzero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp [term, hk']
  ring

open Filter Topology Real

private noncomputable def phase (n : ℕ) : ℝ := √(8*((n:ℝ)+2)) + π/4 - π/2

theorem phase_shift (k : ℕ) :
    Tendsto (fun n : ℕ => phase (n-k) - phase n) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  have hs : Tendsto (fun n : ℕ => √(8*((n:ℝ)+2))) atTop atTop := by
    have hc : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using tendsto_sqrt_atTop.comp (hc.const_mul_atTop (by norm_num : (0:ℝ)<8))
  have hden : Tendsto (fun n : ℕ => √(8*((n:ℝ)+2)) + √(8*((n:ℝ)+k+2))) atTop atTop := by
    apply tendsto_atTop_mono _ hs
    intro n
    exact le_add_of_nonneg_right (sqrt_nonneg _)
  have h := (tendsto_const_nhds (x := -8*(k:ℝ))).div_atTop hden
  refine h.congr (fun n => ?_)
  simp only [Nat.add_sub_cancel, Nat.cast_add, phase]
  let r : ℝ := √(8*((n:ℝ)+2))
  let s : ℝ := √(8*((n:ℝ)+k+2))
  change -8*(k:ℝ)/(r+s) = (r+π/4-π/2) - (s+π/4-π/2)
  have hr : 0 < r := sqrt_pos.2 (by positivity)
  have hs' : 0 ≤ s := sqrt_nonneg _
  have hr2 : r^2 = 8*((n:ℝ)+2) := sq_sqrt (by positivity)
  have hs2 : s^2 = 8*((n:ℝ)+k+2) := sq_sqrt (by positivity)
  apply (div_eq_iff (show r+s ≠ 0 by linarith)).2
  nlinarith

theorem phase_cos_shift (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => c*cos (phase (n-k)) - c*cos (phase n)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => |c| * |phase (n-k)-phase n|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := |c|)).mul ((continuous_abs.tendsto (0:ℝ)).comp (phase_shift k))
  refine squeeze_zero_norm (fun n => ?_) hl
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) (abs_nonneg _)

theorem phase_sin_shift (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => c*sin (phase (n-k)) - c*sin (phase n)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => |c| * |phase (n-k)-phase n|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := |c|)).mul ((continuous_abs.tendsto (0:ℝ)).comp (phase_shift k))
  refine squeeze_zero_norm (fun n => ?_) hl
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) (abs_nonneg _)

private noncomputable def laguerreZero (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (-2:ℝ)^j / (j.factorial:ℝ)

private noncomputable def firstDiff (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | n+1 => u (n+1) - u n

private noncomputable def coeff (n : ℕ) : ℝ :=
  A (n+1) * ((π/2)^(2*n) / ((2*n).factorial:ℝ))

private theorem convolution_firstDiff (h u : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1+1), h k * firstDiff u (n+1-k)) =
      (∑ k ∈ Finset.range (n+1+1), h k * u (n+1-k)) -
        (∑ k ∈ Finset.range (n+1), h k * u (n-k)) := by
  rw [Finset.sum_range_succ (fun k => h k * firstDiff u (n+1-k)) (n+1),
    Finset.sum_range_succ (fun k => h k * u (n+1-k)) (n+1)]
  have hEq : (∑ k ∈ Finset.range (n+1), h k * firstDiff u (n+1-k)) =
      ∑ k ∈ Finset.range (n+1), (h k * u (n+1-k) - h k * u (n-k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hsub : n+1-k=(n-k)+1 := by have := Finset.mem_range.mp hk; omega
    rw [hsub, firstDiff, mul_sub]
  rw [hEq, Finset.sum_sub_distrib, Nat.sub_self, firstDiff]
  ring

/-- Convolution with the Taylor coefficients of the analytic factor. -/
def H1 : Prop :=
  ∃ h : ℕ → ℝ, Summable (fun k : ℕ => |h k| * ((k:ℝ)+1)) ∧ 0 < ∑' k, h k ∧
    ∀ n : ℕ, coeff n = ∑ k ∈ Finset.range (n+1), h k * laguerreZero (n-k)

/-- The fixed-argument Laguerre estimates for the phase and its first difference. -/
def H2 : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    Tendsto (fun n : ℕ => weight (1/4) n * laguerreZero n - c*cos (phase n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => weight (3/4) n * firstDiff laguerreZero n + d*sin (phase n)) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_oeis_a354246_R1.H2 := by
  rintro ⟨h,hs,hpos,hcoeff⟩ ⟨c,d,hc,hd,hl0,hl1⟩
  have hbound0 (n : ℕ) : |c*cos (phase n)| ≤ c := by
    rw [abs_mul, abs_of_nonneg hc.le]
    simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one (phase n)) hc.le
  have hbound1 (n : ℕ) : |-d*sin (phase n)| ≤ d := by
    rw [abs_mul, abs_neg, abs_of_nonneg hd.le]
    simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (phase n)) hd.le
  have h0 := convolution_tendsto (h := h) (by norm_num : (0:ℝ)≤1/4)
    (by norm_num : (1/4:ℝ)≤1) hbound0 (phase_cos_shift c) hl0 hs
  have hl1' : Tendsto (fun n : ℕ => weight (3/4) n * firstDiff laguerreZero n - (-d)*sin (phase n))
      atTop (𝓝 0) := by simpa only [neg_mul, sub_neg_eq_add] using hl1
  have h1 := convolution_tendsto (h := h) (by norm_num : (0:ℝ)≤3/4)
    (by norm_num : (3/4:ℝ)≤1) hbound1 (phase_sin_shift (-d)) hl1' hs
  unfold OMA.R_oeis_a354246_R1.H2
  dsimp only
  refine ⟨(∑' k, h k)*c, (∑' k, h k)*d, mul_pos hpos hc, mul_pos hpos hd, ?_, ?_⟩
  · apply (tendsto_add_atTop_iff_nat 2).mp
    refine h0.congr (fun n => ?_)
    rw [← hcoeff, weight, coeff, phase, mul_assoc]
    simp [Nat.cast_add, show n+2-1=n+1 by omega]
  · apply (tendsto_add_atTop_iff_nat 2).mp
    apply h1.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : n-1+1=n := by omega
    have hdiff := convolution_firstDiff h laguerreZero (n-1)
    rw [hn'] at hdiff
    have hprev := hcoeff (n-1)
    rw [hn'] at hprev
    rw [hdiff, ← hcoeff n, ← hprev, coeff, coeff, weight, phase]
    simp [Nat.cast_add,show n+2-1=n+1 by omega,show n+1-1=n by omega,
      show n+1-2=n-1 by omega, show n-1+1=n by omega] <;> ring

end OMA.R_oeis_a354246_R1_H2_R1
